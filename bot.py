import os
import io
import time
import html
import json
import asyncio
import hashlib
import logging
import re
from datetime import datetime, timezone
from urllib.parse import urljoin, urlparse, quote, unquote

import requests
import urllib3
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
import pypdfium2 as pdfium

from bs4 import BeautifulSoup
from PIL import Image

from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup, KeyboardButton, ReplyKeyboardMarkup
from telegram.ext import (
    Application,
    CommandHandler,
    CallbackQueryHandler,
    MessageHandler,
    ContextTypes,
    filters,
)

BOT_TOKEN = os.getenv("BOT_TOKEN", "")
OWNER_ID = int(os.getenv("OWNER_ID", "8316491103"))

URL = "https://bpsc.bihar.gov.in/whats-new/"
BPSSC_URL = "https://bpssc.bihar.gov.in/Default.htm"

CHECK_INTERVAL = 180
REQUEST_TIMEOUT = 20

HEADERS = {"User-Agent": "Mozilla/5.0"}

DATA_FILE = "/data/app/Storage"

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(message)s"
)
log = logging.getLogger("BPSC-BOT")


def load_data():
    if os.path.exists(DATA_FILE):
        try:
            with open(DATA_FILE, "r") as f:
                data = json.load(f)
                data.setdefault("subscribers", [])
                return data
        except Exception:
            pass
    return {"sent_notices": {}, "channels": {}, "initialized": False}


def save_data(data):
    try:
        with open(DATA_FILE, "w") as f:
            json.dump(data, f, indent=2)
        return True
    except Exception as e:
        log.error("Local save error: %s", e)
        return False


def notice_hash(link):
    return hashlib.md5(link.encode()).hexdigest()


def check_sent(h):
    data = load_data()
    return h in data["sent_notices"]


def mark_sent(h):
    data = load_data()
    data["sent_notices"][h] = {"sent": True, "timestamp": int(time.time())}
    return save_data(data)


def get_channels():
    data = load_data()
    return data.get("channels", {})


def add_channel(ch_id):
    data = load_data()
    ch_key = hashlib.md5(ch_id.encode()).hexdigest()
    data["channels"][ch_key] = ch_id
    return save_data(data)


def get_subscribers():
    return list(dict.fromkeys(
        str(uid) for uid in load_data().get("subscribers", [])
    ))


def get_status_message():
    data = load_data()
    last_check = data.get("last_check_time")
    previous = (
        time.strftime("%d %b %Y, %I:%M %p", time.localtime(last_check))
        if last_check else "Not checked yet"
    )
    return (
        "🟢 <b>Bot Status: Online</b>\n"
        "⏱ <b>Interval:</b> 3 Minutes\n"
        f"🕒 <b>Previous Check Time:</b> {previous}\n"
        f"👥 <b>Bot Subscribers:</b> {len(get_subscribers())}"
    )


def is_subscribed(user_id):
    return str(user_id) in get_subscribers()


def subscribe_user(user_id):
    data = load_data()
    subscribers = [str(x) for x in data.get("subscribers", [])]
    if str(user_id) not in subscribers:
        subscribers.append(str(user_id))
    data["subscribers"] = subscribers
    return save_data(data)


def unsubscribe_user(user_id):
    data = load_data()
    data["subscribers"] = [
        str(x) for x in data.get("subscribers", [])
        if str(x) != str(user_id)
    ]
    return save_data(data)


def is_initialized():
    data = load_data()
    return data.get("initialized", False)


def set_initialized():
    data = load_data()
    data["initialized"] = True
    return save_data(data)


def parse_notice_date(value):
    """Return a sortable timestamp from a date string, or None if absent."""
    if not value:
        return None

    text = str(value).strip()

    # Some API responses encode Unix timestamps as strings.
    if re.fullmatch(r"\d{10,13}", text):
        numeric = int(text)
        return float(numeric / 1000 if numeric > 10**12 else numeric)

    formats = (
        "%d-%m-%Y", "%d/%m/%Y", "%d.%m.%Y",
        "%Y-%m-%d", "%Y/%m/%d",
        "%B %d, %Y", "%b %d, %Y",
        "%d %B %Y", "%d %b %Y",
    )
    for fmt in formats:
        try:
            return datetime.strptime(text, fmt).replace(tzinfo=timezone.utc).timestamp()
        except ValueError:
            pass

    # Handle ISO timestamps returned by SSC (including a trailing Z).
    try:
        normalized = text.replace("Z", "+00:00")
        parsed = datetime.fromisoformat(normalized)
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=timezone.utc)
        return parsed.timestamp()
    except ValueError:
        return None


def find_date_in_text(value):
    """Extract a publication date from visible text."""
    text = str(value or "").strip()
    patterns = (
        r"\b\d{1,2}[-/.]\d{1,2}[-/.]\d{4}\b",
        r"\b\d{4}[-/]\d{1,2}[-/]\d{1,2}\b",
        r"\b(?:January|February|March|April|May|June|July|August|September|October|November|December)\s+\d{1,2},?\s+\d{4}\b",
        r"\b\d{1,2}\s+(?:January|February|March|April|May|June|July|August|September|October|November|December)\s+\d{4}\b",
    )
    for pattern in patterns:
        match = re.search(pattern, text, re.IGNORECASE)
        if match:
            stamp = parse_notice_date(match.group(0))
            if stamp is not None:
                return stamp, match.group(0)
    return None, ""


def find_date_in_element(element):
    """Look for a date close to a link, without using the whole page/table date."""
    current = element
    for _ in range(5):
        if current is None:
            break
        stamp, date_text = find_date_in_text(current.get_text(" ", strip=True))
        if stamp is not None:
            return stamp, date_text
        current = current.parent
    return None, ""


def find_date_in_bpsc_url(url):
    """BPSC PDF filenames often contain their publication date as YYYYMMDD."""
    match = re.search(r"(?:BPSC[-_])?(20\d{2})(\d{2})(\d{2})", unquote(str(url)))
    if not match:
        return None, ""
    date_text = f"{match.group(3)}-{match.group(2)}-{match.group(1)}"
    return parse_notice_date(date_text), date_text


def scrape_bpssc_page(soup, page_url, notices, seen):
    """Collect BPSSC PDF notices even when the page omits a readable date."""
    added = 0

    # Prefer the exact table row: Date / Subject / PDF link belong together.
    for row in soup.select("tr"):
        row_text = row.get_text(" ", strip=True)
        stamp, date_text = find_date_in_text(row_text)
        cells = row.find_all(["td", "th"])
        row_title = cells[1].get_text(" ", strip=True) if len(cells) > 1 else row_text

        for anchor in row.select("a[href]"):
            href = anchor.get("href", "").strip()
            link = urljoin(page_url, href)
            if not urlparse(link).path.lower().endswith(".pdf"):
                continue

            title = anchor.get_text(" ", strip=True)
            if not title or title.lower() in {"image", "pdf", "view", "download"}:
                title = row_title
            if not title:
                title = unquote(urlparse(link).path.rsplit("/", 1)[-1]) or "BPSSC Notice"
            if add_notice(notices, seen, "BPSSC", title, link, stamp, date_text):
                added += 1

    # Also collect PDFs outside tables; date is optional, filename is the fallback title.
    for anchor in soup.select("a[href]"):
        # Table anchors were already processed using their exact row date.
        if anchor.find_parent("tr") is not None:
            continue
        href = anchor.get("href", "").strip()
        link = urljoin(page_url, href)
        if not urlparse(link).path.lower().endswith(".pdf"):
            continue
        title = anchor.get_text(" ", strip=True)
        stamp, date_text = find_date_in_element(anchor)
        if not title or title.lower() in {"image", "pdf", "view", "download"}:
            title = unquote(urlparse(link).path.rsplit("/", 1)[-1]) or "BPSSC Notice"
        if add_notice(notices, seen, "BPSSC", title, link, stamp, date_text):
            added += 1

    return added

def add_notice(notices, seen, source, title, link, date_stamp=None, date_text=""):
    if not link:
        return False
    if link in seen:
        # A notice first found on an undated page may later appear in a dated archive.
        for existing in notices:
            if existing.get("link") == link:
                if date_stamp is not None and (
                    existing.get("date") is None or date_stamp > existing.get("date", 0)
                ):
                    existing["date"] = date_stamp
                    existing["date_text"] = date_text
                return False
        return False
    seen.add(link)
    notices.append({
        "subject": f"[{source}] {title}",
        "link": link,
        "source": source,
        "date": date_stamp,
        "date_text": date_text,
    })
    return True


def scrape_bpsc_archive(notices, seen):
    """Read BPSC's dated notice archive and collect PDFs from recent posts."""
    archive_url = "https://bpsc.bihar.gov.in/notification-category/notices/"
    try:
        response = requests.get(
            archive_url, headers=HEADERS, timeout=REQUEST_TIMEOUT
        )
        response.raise_for_status()
        soup = BeautifulSoup(response.text, "html.parser")

        post_links = []
        seen_posts = set()
        for anchor in soup.select("a[href]"):
            label = anchor.get_text(" ", strip=True).lower()
            if "continue reading" not in label:
                continue
            post_url = urljoin(archive_url, anchor["href"])
            if post_url in seen_posts:
                continue
            seen_posts.add(post_url)
            stamp, date_text = find_date_in_element(anchor)
            if stamp is None:
                # Try the nearest card/article text; keep the post even if no date exists.
                card = anchor.find_parent(["article", "li", "div"])
                if card is not None:
                    stamp, date_text = find_date_in_text(card.get_text(" ", strip=True))
            post_links.append((stamp, date_text, post_url))

        post_links.sort(key=lambda item: item[0] or 0, reverse=True)
        for stamp, date_text, post_url in post_links[:15]:
            try:
                post_response = requests.get(
                    post_url, headers=HEADERS, timeout=REQUEST_TIMEOUT
                )
                post_response.raise_for_status()
                post_soup = BeautifulSoup(post_response.text, "html.parser")
                heading = post_soup.find(["h1", "h2"])
                post_title = heading.get_text(" ", strip=True) if heading else "BPSC Notice"

                for anchor in post_soup.select("a[href]"):
                    pdf_link = urljoin(post_url, anchor["href"].strip())
                    if urlparse(pdf_link).path.lower().endswith(".pdf"):
                        title = anchor.get_text(" ", strip=True)
                        if not title or title.lower() in {"pdf", "download", "view", "click here"}:
                            title = post_title
                        add_notice(notices, seen, "BPSC", title, pdf_link, stamp, date_text)
            except Exception as exc:
                log.warning("BPSC archive post error (%s): %s", post_url, exc)

        log.info("BPSC dated archive: collected %s PDF notices", sum(1 for n in notices if n.get("source") == "BPSC"))
    except Exception as exc:
        log.exception("BPSC archive scrape error: %s", exc)


def scrape_notices():
    notices = []
    seen = set()

    bpssc_pages = [
        "https://bpssc.bihar.gov.in/Notices.htm",
        "https://bpssc.bihar.gov.in/Default.htm",
        "https://bpssc.bihar.gov.in/A-PER.htm",
        "https://bpssc.bihar.gov.in/A-BFS.htm",
        "https://bpssc.bihar.gov.in/A-HG.htm",
        "https://bpssc.bihar.gov.in/A-HDP.htm",
        "https://bpssc.bihar.gov.in/A-TRANS.htm",
        "https://bpssc.bihar.gov.in/A-EFC.htm",
        "https://bpssc.bihar.gov.in/A-MISC.htm",
    ]

    pages = [("BPSC", URL)]
    pages.extend(("BPSSC", page) for page in bpssc_pages)

    for source, source_url in pages:
        try:
            # BPSSC currently serves an expired TLS certificate. Keep normal
            # certificate verification for BPSC; bypass it only for BPSSC pages.
            response = requests.get(
                source_url,
                headers=HEADERS,
                timeout=REQUEST_TIMEOUT,
                verify=(source != "BPSSC"),
            )
            response.raise_for_status()
            soup = BeautifulSoup(response.text, "html.parser")
            source_count = 0

            if source == "BPSSC":
                source_count = scrape_bpssc_page(
                    soup, source_url, notices, seen
                )
            else:
                for a in soup.select("a[href]"):
                    title = a.get_text(" ", strip=True)
                    link = urljoin(source_url, a["href"].strip())
                    if not urlparse(link).path.lower().endswith(".pdf"):
                        continue
                    if not title or title.lower() in {"pdf", "download", "view", "click here"}:
                        title = unquote(urlparse(link).path.rsplit("/", 1)[-1]) or "BPSC Notice"
                    stamp, date_text = find_date_in_element(a)
                    if source == "BPSC" and stamp is None:
                        stamp, date_text = find_date_in_bpsc_url(link)
                    if add_notice(notices, seen, source, title, link, stamp, date_text):
                        source_count += 1

            log.info(
                "%s page %s: Found %s new PDF notices.",
                source, source_url, source_count
            )
        except Exception as exc:
            # A failing BPSSC page must not prevent the other boards from loading.
            log.exception("%s Scrape Error (%s): %s", source, source_url, exc)
            continue

    # BPSC's dated archive supplies publication dates missing from What's New.
    scrape_bpsc_archive(notices, seen)

    # SSC API already returns newest-first using createdAt; save that date too.
    try:
        ssc_url = "https://ssc.gov.in/api/general-website/portal/notice-boards"
        params = {
            "page": 1,
            "limit": 10,
            "contentType": "notice-boards",
            "key": "createdAt",
            "order": "DESC",
            "isAttachment": "true",
            "language": "english",
            "attributes": "id,headline,examId,contentType,redirectUrl,startDate,endDate,language,createdAt",
        }
        response = requests.get(
            ssc_url, params=params, headers=HEADERS, timeout=REQUEST_TIMEOUT
        )
        response.raise_for_status()
        payload = response.json()
        if str(payload.get("statusCode")) != "200":
            raise ValueError(f"SSC API error: {payload.get('statusMessage')}")

        for item in payload.get("data", []):
            title = (item.get("headline") or "").strip()
            created = item.get("createdAt")
            stamp = parse_notice_date(created)
            if stamp is None and isinstance(created, (int, float)):
                stamp = float(created) / 1000 if created > 10**12 else float(created)
            if isinstance(created, (int, float)) and stamp is not None:
                date_text = datetime.fromtimestamp(stamp, timezone.utc).strftime("%d-%m-%Y")
            else:
                date_text = str(created or "")

            for attachment in item.get("attachments", []):
                filename = (attachment.get("fileName") or "").strip()
                file_type = (attachment.get("type") or "").lower()
                if not filename or not (
                    file_type == "application/pdf" or filename.lower().endswith(".pdf")
                ):
                    continue
                link = (
                    "https://ssc.gov.in/api/attachment/uploads/masterData/"
                    "NoticeBoards/" + quote(filename)
                )
                add_notice(notices, seen, "SSC", title or filename, link, stamp, date_text)

        log.info("SSC Notice Board: Found %s PDF notices.", sum(1 for n in notices if n.get("source") == "SSC"))
    except Exception as exc:
        log.exception("SSC Scrape Error: %s", exc)

    return notices



def telegram_post(method, data=None, files=None):
    api_url = f"https://api.telegram.org/bot{BOT_TOKEN}/{method}"
    chat_id = str((data or {}).get("chat_id", ""))
    try:
        r = requests.post(api_url, data=data, files=files, timeout=60)
        result = r.json()
        if not result.get("ok"):
            description = str(result.get("description", "")).lower()
            log.error("Telegram %s Error: %s", method, result)

            blocked_errors = (
                "bot was blocked by the user",
                "user is deactivated",
                "chat not found",
                "bot can't initiate conversation with a user",
            )
            if any(err in description for err in blocked_errors):
                return "blocked"
            return False
        return True
    except Exception as e:
        log.error("Telegram %s Error: %s", method, e)
        return False


def send_photo(chat_id, image_bytes, caption=None):
    data = {"chat_id": chat_id}
    if caption:
        data["caption"] = caption
        data["parse_mode"] = "HTML"
    return telegram_post(
        "sendPhoto",
        data=data,
        files={"photo": ("notice.png", image_bytes, "image/png")}
    )


def record_notice_delivery(notice_id, chat_id):
    data = load_data()
    deliveries = data.setdefault("delivered_notices", {})
    delivered = deliveries.setdefault(notice_id, [])
    chat_id = str(chat_id)

    if chat_id not in delivered:
        delivered.append(chat_id)

    return save_data(data)


def get_notice_deliveries(notice_id):
    return set(
        str(x) for x in
        load_data().get("delivered_notices", {}).get(notice_id, [])
    )


def process_and_send_pdf(link, subject, chat_ids):
    notice_id = notice_hash(link)
    initial_subscribers = set(get_subscribers())

    try:
        response = requests.get(link, headers=HEADERS, timeout=30)
        response.raise_for_status()
        pdf_bytes = response.content

        if not pdf_bytes.startswith(b"%PDF"):
            raise ValueError("Not a valid PDF")

        pdf = pdfium.PdfDocument(pdf_bytes)
        try:
            num_pages = len(pdf)
            if num_pages < 1:
                raise ValueError("Empty PDF")

            caption = (
                f'<a href="{html.escape(link, quote=True)}">'
                f'{html.escape(subject)}</a>'
            )

            images = []
            if num_pages <= 2:
                for page_num in range(num_pages):
                    page = pdf[page_num]
                    bitmap = page.render(scale=1.5)
                    pil_image = bitmap.to_pil()
                    buf = io.BytesIO()
                    pil_image.save(buf, format="PNG")
                    images.append(buf.getvalue())
                    pil_image.close()

            for chat_id in chat_ids:
                chat_id = str(chat_id)

                if chat_id in get_notice_deliveries(notice_id):
                    continue

                if num_pages > 2:
                    # Keep the original PDF filename from the official URL.
                    pdf_filename = unquote(os.path.basename(urlparse(link).path))
                    if not pdf_filename or not pdf_filename.lower().endswith(".pdf"):
                        source = subject.split("]", 1)[0].lstrip("[").strip() or "Notice"
                        pdf_filename = f"{source}_Notice.pdf"

                    result = telegram_post(
                        "sendDocument",
                        data={
                            "chat_id": chat_id,
                            "caption": caption,
                            "parse_mode": "HTML"
                        },
                        files={
                            "document": (
                                pdf_filename,
                                pdf_bytes,
                                "application/pdf"
                            )
                        }
                    )
                else:
                    result = True
                    for idx, image_bytes in enumerate(images):
                        img_caption = caption if idx == 0 else None
                        page_result = send_photo(
                            chat_id, image_bytes, img_caption
                        )
                        if page_result is not True:
                            result = page_result
                            break

                if result is True:
                    if not record_notice_delivery(notice_id, chat_id):
                        log.error("Could not save delivery for %s", chat_id)

                elif result == "blocked" and chat_id in initial_subscribers:
                    unsubscribe_user(chat_id)
                    record_notice_delivery(notice_id, chat_id)
                    log.info("Removed blocked subscriber: %s", chat_id)

                else:
                    log.warning(
                        "Delivery pending for %s; will retry next cycle.",
                        chat_id
                    )

            delivered = get_notice_deliveries(notice_id)
            return all(str(chat_id) in delivered for chat_id in chat_ids)

        finally:
            pdf.close()

    except Exception as e:
        log.exception("PDF Processing Error: %s", e)
        return False


def check_notices_sync():
    data = load_data()
    data["last_check_time"] = int(time.time())
    save_data(data)
    log.info("Checking BPSC and BPSSC websites...")

    notices = scrape_notices()
    if notices is None:
        log.error("Website check failed.")
        return

    log.info("Total Notices Found: %s", len(notices))

    channels = get_channels()
    chat_ids = [str(OWNER_ID)]

    for ch_id in channels.values():
        if ch_id and str(ch_id) not in chat_ids:
            chat_ids.append(str(ch_id))

    for user_id in get_subscribers():
        if user_id not in chat_ids:
            chat_ids.append(user_id)

    log.info("Notice recipients: %s", len(chat_ids))
    data = load_data()

    if not is_initialized():
        log.info("First run: Creating notice baseline.")
        for notice in notices:
            mark_sent(notice_hash(notice["link"]))

        set_initialized()

        data = load_data()
        data["bpssc_initialized"] = True
        save_data(data)

        log.info("Baseline created. No old notices sent.")
        return

    # BPSSC first-time baseline: old BPSSC notices will not be broadcast.
    data = load_data()
    if not data.get("bpssc_initialized", False):
        log.info("Creating BPSSC baseline. Old notices will not be sent.")

        for notice in notices:
            if notice.get("source") == "BPSSC":
                mark_sent(notice_hash(notice["link"]))

        data = load_data()
        data["bpssc_initialized"] = True
        save_data(data)

        log.info("BPSSC baseline created.")

    # SSC first-time baseline: do not broadcast previously published notices.
    data = load_data()
    if not data.get("ssc_initialized", False):
        log.info("Creating SSC baseline. Old SSC notices will not be sent.")

        for notice in notices:
            if notice.get("source") == "SSC":
                mark_sent(notice_hash(notice["link"]))

        data = load_data()
        data["ssc_initialized"] = True
        save_data(data)

        log.info("SSC baseline created.")


    new_count = 0

    for notice in notices:
        h = notice_hash(notice["link"])

        if check_sent(h):
            continue

        log.info("New Notice: %s", notice["subject"])

        success = process_and_send_pdf(
            notice["link"], notice["subject"], chat_ids
        )

        if success:
            if mark_sent(h):
                new_count += 1
                log.info("Notice sent to all targets.")
            else:
                log.error("Sent but local save failed.")
        else:
            log.error("Delivery failed. Will retry next cycle.")

        time.sleep(2)

    log.info("New Notices Sent: %s", new_count)

async def check_notices_job(context: ContextTypes.DEFAULT_TYPE):
    await asyncio.to_thread(check_notices_sync)


def is_owner(update):
    return (
        update.effective_user is not None
        and update.effective_user.id == OWNER_ID
    )


async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not update.message:
        return

    rows = [
        [
            KeyboardButton("⚡ Ping", style="success"),
            KeyboardButton("➕ Add Channel/Group", style="primary")
        ],
        [KeyboardButton("📅 Previous Notice", style="danger")],
        [KeyboardButton("🔔 Subscribe To Notice Notification", style="success")]
    ]

    keyboard = ReplyKeyboardMarkup(
        rows,
        resize_keyboard=True,
        is_persistent=True
    )

    await update.message.reply_text(
        "🤖 <b>BPSC Notice Bot</b>\n\n"
        "Neeche se option chunein.\n"
        "🔔 Subscribe karke BPSC, BPSSC aur SSC ke naye notices paayein.",
        parse_mode="HTML",
        reply_markup=keyboard
    )


async def button_handler(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    if query.data == "ping":
        if is_owner(update):
            await query.message.reply_text(
                get_status_message(),
                parse_mode="HTML"
            )
        else:
            await query.message.reply_text(
                "🟢 <b>Bot Status: Online</b>",
                parse_mode="HTML"
            )

    elif query.data in ("previous_bpsc", "previous_bpssc", "previous_ssc"):
        source = {
            "previous_bpsc": "BPSC",
            "previous_bpssc": "BPSSC",
            "previous_ssc": "SSC",
        }[query.data]

        await query.message.reply_text(
            f"⏳ Fetching latest 5 {source} notices..."
        )

        notices = await asyncio.to_thread(scrape_notices)
        # Do not discard a real PDF notice only because its page has no parseable date.
        selected = [
            n for n in (notices or [])
            if n.get("source") == source and n.get("link")
        ]
        selected.sort(
            key=lambda n: (n.get("date") is not None, n.get("date") or 0),
            reverse=True,
        )
        selected = selected[:5]

        if not selected:
            await query.message.reply_text(
                f"No previous {source} notices found."
            )
            return

        for notice in selected:
            title = html.escape(notice["subject"])
            link = html.escape(notice["link"], quote=True)
            date_value = notice.get("date_text") or "Date not available"
            date_line = f"📅 <b>Date:</b> {html.escape(date_value)}\n\n"
            await query.message.reply_text(
                f"{date_line}<b>{title}</b>\n\n"
                f'<a href="{link}">Open Official PDF</a>',
                parse_mode="HTML",
                disable_web_page_preview=True
            )


async def handle_message(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    message = update.message
    if not message or not message.text:
        return
    text = message.text.strip()

    if is_owner(update) and ctx.user_data.get("waiting_for_channel"):
        import re

        ctx.user_data["waiting_for_channel"] = False

        if not (
            re.fullmatch(r"@[A-Za-z0-9_]{5,32}", text)
            or re.fullmatch(r"-100[0-9]{10,}", text)
        ):
            await message.reply_text(
                "❌ Invalid Channel/Group ID.\n"
                "Only valid @username or -100 Chat ID accepted."
            )
            return

        try:
            chat = await ctx.bot.get_chat(text)

            if chat.type not in ("channel", "group", "supergroup"):
                await message.reply_text(
                    "❌ This is not a Telegram Channel or Group."
                )
                return

            member = await ctx.bot.get_chat_member(chat.id, ctx.bot.id)

            if chat.type == "channel":
                if member.status not in ("administrator", "creator"):
                    await message.reply_text(
                        "❌ Bot must be an admin in this channel."
                    )
                    return
                if not getattr(member, "can_post_messages", True):
                    await message.reply_text(
                        "❌ Bot does not have permission to post."
                    )
                    return
            elif member.status not in ("member", "administrator", "creator"):
                await message.reply_text(
                    "❌ Bot must be a member of this group."
                )
                return

            chat_id = str(chat.id)

            if add_channel(chat_id):
                await message.reply_text(
                    f"✅ Verified and added successfully!\n"
                    f"Name: {chat.title}\n"
                    f"ID: `{chat_id}`",
                    parse_mode="Markdown"
                )
            else:
                await message.reply_text("❌ Error saving channel.")

        except Exception as e:
            log.warning("Channel validation failed: %s", e)
            await message.reply_text(
                "❌ Channel/Group verify nahi hua.\n"
                "Check ID, bot membership and permissions."
            )
        return

    if text == "🔔 Subscribe To Notice Notification":
        user_id = update.effective_user.id

        if is_subscribed(user_id):
            if unsubscribe_user(user_id):
                await message.reply_text(
                    "🔕 Notice notifications se unsubscribe ho gaye."
                )
            else:
                await message.reply_text("❌ Unsubscribe save nahi hua.")
        else:
            if subscribe_user(user_id):
                await message.reply_text(
                    "✅ Successfully subscribed!\n\n"
                    "Ab BPSC, BPSSC aur SSC ke naye notices "
                    "isi bot par milenge.\n"
                    "Unsubscribe karne ke liye isi button ko dobara dabayein."
                )
            else:
                await message.reply_text("❌ Subscription save nahi hua.")
        return

    if text == "⚡ Ping":
        if is_owner(update):
            await message.reply_text(
                get_status_message(),
                parse_mode="HTML"
            )
        else:
            await message.reply_text(
                "🟢 <b>Bot Status: Online</b>",
                parse_mode="HTML"
            )

    elif text == "➕ Add Channel/Group":
        if not is_owner(update):
            await message.reply_text(
                "⛔ Sorry! This feature is only available to the Bot Owner.\n\n"
                "Contact owner 👉 @Shaiillesh"
            )
            return
        ctx.user_data["waiting_for_channel"] = True
        await message.reply_text(
            "Channel/Group ID bhejein (@mychannel ya -100xxxxxxxxxx):"
        )

    elif text == "📅 Previous Notice":
        keyboard = InlineKeyboardMarkup([
            [
                InlineKeyboardButton("BPSC", callback_data="previous_bpsc"),
                InlineKeyboardButton("BPSSC", callback_data="previous_bpssc"),
            ],
            [
                InlineKeyboardButton("SSC", callback_data="previous_ssc"),
            ],
        ])
        await message.reply_text(
            "📅 <b>Previous Notice</b>\n\nSelect Notice Board:",
            parse_mode="HTML",
            reply_markup=keyboard
        )


def main():
    if not BOT_TOKEN:
        raise RuntimeError("BOT_TOKEN missing.")
    app = Application.builder().token(BOT_TOKEN).build()
    app.add_handler(CommandHandler("start", start))
    app.add_handler(CallbackQueryHandler(button_handler))
    app.add_handler(
        MessageHandler(filters.TEXT & ~filters.COMMAND, handle_message)
    )
    if app.job_queue is None:
        raise RuntimeError("Install python-telegram-bot[job-queue]")
    app.job_queue.run_repeating(
        check_notices_job,
        interval=CHECK_INTERVAL,
        first=10
    )
    log.info("BPSC Bot is running...")
    app.run_polling()


if __name__ == "__main__":
    main()
