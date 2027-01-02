#!/usr/bin/env python3
"""
Authenticator Bot (multi-user)
==============================
A Telegram bot that works like Google/Microsoft Authenticator:
stores TOTP secret keys (encrypted) and shows 6-digit codes on demand.
Anyone can use it; each user's accounts are private to that user.

How it works
------------
- There is NO /add command and NO lock/unlock. Just send the bot a TOTP
  secret key (Base32, spaces/hyphens OK) or an otpauth:// URL and it is
  added automatically; its code is shown immediately. The message with
  the key is deleted from the chat right after the bot reads it.
- Sending a PHOTO of a TOTP QR code (otpauth://...) also works: the
  bot decodes it, adds the account, deletes the photo message and
  shows the code. Image files sent as documents work too.
- /accounts (or /otp with no name) shows ALL accounts' current codes
  together in one auto-refreshing message, with buttons to open one
  account's big code view.

Security model
--------------
- Open to everyone: any Telegram user can use the bot. Every account
  row carries its owner's Telegram user ID and every query is scoped
  to the requesting user, so one user can never see, delete or restore
  over another user's accounts. Names are unique per user.
- There is no password lock: the bot is always ready. That means
  ANYONE who gets into your Telegram account can get your codes.
  Protect the Telegram account itself (strong password + two-step
  verification).
- Honest limit: the person running the server controls ENCRYPTION_KEY
  and the database, so they technically could decrypt stored secrets.
  Users must trust the operator.
- TOTP secrets are encrypted at rest in SQLite with Fernet (AES-128-CBC
  + HMAC-SHA256). The Fernet key is derived at startup from the
  ENCRYPTION_KEY environment variable with PBKDF2-HMAC-SHA256
  (600,000 iterations) and a random per-database salt. If you change
  ENCRYPTION_KEY later, previously saved secrets become unreadable.
- Secret keys and OTP codes are never written to logs.
- Temporary Email: each user gets disposable Kuku.lu addresses
  (unlimited Kuku accounts per user, one current at a time,
  cookies + Login ID/Password Fernet-encrypted); mail and
  OTP codes are forwarded only to that user. Receive-only.
- /gmail: each user can connect up to 10 of their OWN Gmails
  (Google App Passwords, stored Fernet-encrypted) and verification
  codes from those inboxes are forwarded only to that user. Each
  Gmail can be removed/reconnected individually. App passwords and
  forwarded codes are never logged.
- Messages in which you send a secret key are deleted from the chat as
  soon as the bot has read them.

Config (environment variables only, never hard-code secrets):
    BOT_TOKEN       Telegram bot token from @BotFather
    OWNER_ID        Telegram user ID of the bot owner. Used to migrate
                    accounts saved by the old single-user version, and
                    required for the owner-only /stats, /users and
                    /broadcast commands. If unset, those commands are
                    unavailable.
    ENCRYPTION_KEY  Any long random string (16+ characters). Keep it
                    secret and never change it after adding accounts,
                    or old secrets become unreadable.
    BOT_USERNAME    Bot username without @ (website Telegram login).
    PORT            Website port (Railway sets this automatically).
    RAILWAY_API_TOKEN
                    Optional Railway account/workspace API token.
                    Owner-only Admin Setup -> Railway Credit uses
                    it to show remaining credit and current usage.
                    Keep it only in Railway Variables, never in chat.
    RENDER_API_KEY  Optional Render API key. Owner-only Admin
                    Setup -> Render Usage uses it to show this
                    month's outbound bandwidth usage/limit % and
                    service plan/status. Keep it only in Render
                    Environment Variables, never in chat.
    DB_PATH         SQLite file path (default ./authenticator.db).
                    On Railway mount a volume at /data and set
                    DB_PATH=/data/authenticator.db
"""

from __future__ import annotations

import asyncio
import base64
import email
import functools
import imaplib
import hashlib
import hmac
import html
import io
import itertools
import json
import logging
import os
import re
import secrets
import socket
import sqlite3
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from contextlib import asynccontextmanager
import time
from datetime import datetime, timezone, timedelta
from email import policy as email_policy
from email.parser import BytesParser
from email.utils import parseaddr, parsedate_to_datetime
from types import SimpleNamespace
from urllib.parse import parse_qs, quote, unquote, urlparse

import pyotp
import aiohttp
from aiohttp import web
import segno
import zxingcpp
from PIL import Image
from cryptography.fernet import Fernet, InvalidToken
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC
from telegram import (
    BotCommand,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputFile,
    KeyboardButton,
    ReplyKeyboardMarkup,
    Update,
)
try:
    from telegram import CopyTextButton
except ImportError:  # very old python-telegram-bot: no copy buttons
    CopyTextButton = None
from telegram.constants import ChatAction, ParseMode
from telegram.error import BadRequest, TelegramError
from telegram.ext import (
    Application,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    ConversationHandler,
    MessageHandler,
    TypeHandler,
    filters,
)

# --------------------------------------------------------------------------
# Config
# --------------------------------------------------------------------------

BOT_TOKEN = os.environ.get("BOT_TOKEN", "").strip()
OWNER_ID_RAW = os.environ.get("OWNER_ID", "").strip()
ENCRYPTION_KEY = os.environ.get("ENCRYPTION_KEY", "")
DB_PATH = os.environ.get("DB_PATH", "./authenticator.db").strip() or "./authenticator.db"
BOT_USERNAME = os.environ.get("BOT_USERNAME", "").strip().lstrip("@")
# Optional, owner-only Admin Setup -> Railway Credit. Read at
# call time too (fetch_railway_credit) so tests/redeploys with a
# fresh env see it; never logged or shown in chat.
RAILWAY_API_TOKEN = (
    os.environ.get("RAILWAY_API_TOKEN", "").strip()
    or os.environ.get("RAILWAY_TOKEN", "").strip())
RAILWAY_GRAPHQL_URL = "https://backboard.railway.com/graphql/v2"
# Optional, owner-only Admin Setup -> Render Usage. Read at
# call time too (fetch_render_usage); never logged/shown.
RENDER_API_KEY = os.environ.get("RENDER_API_KEY", "").strip()
RENDER_API_BASE = "https://api.render.com/v1"
# Render free/Hobby included amounts (calendar month, per
# workspace). Bandwidth is readable via the metrics API;
# free instance hours / build minutes are dashboard-only
# (Billing -> Monthly Included Usage), no public API field.
RENDER_FREE_INSTANCE_HOURS = 750
RENDER_FREE_BANDWIDTH_BYTES = 5_000_000_000  # 5 GB Hobby
RENDER_FREE_BUILD_MINUTES = 500
# Shown as the contact in About; env can override the default.
OWNER_USERNAME = (
    os.environ.get("OWNER_USERNAME", "SalauddinZz")
    .strip().lstrip("@") or "SalauddinZz"
)
try:
    PORT = int(os.environ.get("PORT", "8080"))
except ValueError:
    PORT = 8080

OTP_EDIT_INTERVAL_SECONDS = 5         # refresh countdown every 5 s
# Latest-1 permanent retention (owner rule): the last
# Authenticator code, the last email OTP (Gmail/Temporary
# Email), the last plain email/mail notification and the last
# option/menu each stay with NO timer until a newer message in
# the SAME category replaces it. Authenticator and email OTP
# are SEPARATE slots: neither deletes the other. Sensitive
# screens/files below keep 2 min.
CODE_MESSAGE_TTL_SECONDS = None       # last code/OTP: permanent latest-1
MESSAGE_TTL_SECONDS = 2 * 60          # other/sensitive bot messages: 2 min
MENU_MESSAGE_TTL_SECONDS = None       # last option/menu: permanent latest-1
EXPORT_QR_TTL_SECONDS = 2 * 60        # export QR photos auto-delete after 2 min
OTP_DISPLAY_MAX_SECONDS = None        # authenticator code view refreshes
                                      # until replaced/deleted
PBKDF2_ITERATIONS = 600_000
BACKUP_FORMAT = "telegram-authenticator-backup"
BACKUP_VERSION = 1
MAX_NAME_LENGTH = 40                  # auto/otpauth names
MAX_RENAME_LENGTH = 50                # /rename names
PENDING_TTL_SECONDS = 5 * 60          # rename/search/broadcast prompt expiry
MAX_ACCOUNTS_PER_USER = 100            # abuse guard, per Telegram user
QR_DECODE_MAX_SIDE = 1200             # downscale photos before QR decode
GMAIL_IMAP_HOST = "imap.gmail.com"
GMAIL_POLL_SECONDS = 1                # lightweight UID check racing IDLE
                                      # (0.5s polling risked Gmail IMAP
                                      # throttling; IDLE is the instant path)
GMAIL_IDLE_SECONDS = 5 * 60           # re-IDLE this often (Gmail drops ~29 min)
GMAIL_IMAP_TIMEOUT = 5                # connect/login timeout: a hung
                                      # reconnect must fail fast and retry,
                                      # not stall OTPs for many seconds
GMAIL_POLL_TIMEOUT = 3                # poll search/fetch socket timeout:
                                      # a dead connection must fail in
                                      # seconds, not stall OTPs ~40s
GMAIL_FETCH_MAX_MESSAGES = 3          # newest mails per fetch batch:
                                      # fewer bodies before the OTP
GMAIL_MAX_FAILURES = 3                # pause account after this many auth failures
GMAIL_FETCH_TEXT_CAP = 16384          # first fetch: headers + 16KB body (code near top)
GMAIL_FETCH_TEXT_CAP_BIG = 49152      # fallback fetch if no code in first 16KB
MAX_GMAIL_PER_USER = 10               # connected Gmails per Telegram user
DOT_BATCH_SIZE = 100                  # dot variations created at a time
DOT_PER_PAGE = 10                     # dot variations shown per page
DOT_SESSION_TTL_SECONDS = None        # dot list = option/menu: permanent latest-1
DOT_OTP_WAIT_SECONDS = 10 * 60        # copy -> OTP wait before Unused
LOGIN_PASS_LENGTH = 8
# User Pass: no expiry — valid until used once, then consumed.
LOGIN_PASS_MAX_ATTEMPTS = 5
LOGIN_PASS_LOCK_SECONDS = 10 * 60
_LOGIN_PASS_ALPHABET = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"

# Navigation rule: NO Back button anywhere — 🏠 Home only
# (enforced centrally in send_reply/edit_reply/_temp_show/
# _dot_show, so no screen can forget; pagination ⬅️ Prev is not
# a Back button and stays). Messages with no inline option
# carry the persistent bottom reply keyboard instead. Home
# always returns to the welcome message with the bottom
# keyboard re-sent. OTP, plain-email and option/menu messages
# are independent permanent latest-1 slots: Home/navigation
# never deletes or edits the last Authenticator code, email
# OTP or last email, and Authenticator/email OTP never
# delete each other.
HOME_CALLBACK = "menu:home"
MAIN_MENU_CALLBACK = "temp:main"
# Both callbacks land on the welcome/main menu, so a button using
# either one IS the Home button, whatever its label says.
HOME_CALLBACKS = frozenset({HOME_CALLBACK, MAIN_MENU_CALLBACK})


def home_button() -> InlineKeyboardButton:
    return InlineKeyboardButton("🏠 Home", callback_data=HOME_CALLBACK)


def _is_home_button(button) -> bool:
    return getattr(button, "callback_data", None) in HOME_CALLBACKS


def _is_back_button(button) -> bool:
    """A Back/navigation-up button (⬅️ ...), except pagination
    ⬅️ Prev which stays. ❌ Cancel is an action, not Back."""
    text = getattr(button, "text", "") or ""
    return text.startswith("⬅️") and "Prev" not in text


def back_home_row(back_label: str, back_callback: str) -> list:
    """Legacy helper: Back buttons are gone, Home only."""
    return [home_button()]


def with_home_button(markup):
    """Strip every Back button, guarantee single 🏠 Home."""
    return ensure_back_home(markup)


def back_button(callback: str = MAIN_MENU_CALLBACK) -> InlineKeyboardButton:
    """Legacy helper: Back buttons are gone, Home only."""
    return home_button()


def ensure_back_home(markup):
    """Remove every Back button (⬅️ ..., pagination Prev kept)
    and every duplicate Home, then put one 🏠 Home as the last
    row. No-op for non-inline markups."""
    if not isinstance(markup, InlineKeyboardMarkup):
        return markup
    rows = []
    for row in markup.inline_keyboard:
        new_row = [b for b in row
                   if not _is_back_button(b)
                   and not _is_home_button(b)]
        if new_row:
            rows.append(new_row)
    rows.append([home_button()])
    return InlineKeyboardMarkup(rows)


def back_home_keyboard() -> InlineKeyboardMarkup:
    """Navigation for a screen/prompt with no inline option of
    its own: Home only (there is no Back button)."""
    return InlineKeyboardMarkup([[home_button()]])


def _is_deeper_keyboard(markup) -> bool:
    """No deeper Back screens any more: Home only everywhere."""
    return False

# Optional: only for migrating pre-multi-user accounts (see docstring).
try:
    OWNER_ID: int | None = int(OWNER_ID_RAW) if OWNER_ID_RAW else None
except ValueError:
    OWNER_ID = None  # main() reports the error and exits

logging.basicConfig(
    format="%(asctime)s %(levelname)s %(name)s: %(message)s",
    level=logging.INFO,
)
log = logging.getLogger("authenticator-bot")
# httpx logs request URLs, which contain the bot token — silence it.
logging.getLogger("httpx").setLevel(logging.WARNING)
logging.getLogger("telegram").setLevel(logging.WARNING)

# Conversation states
RESTORE_FILE = 20


# --------------------------------------------------------------------------
# Crypto / secret helpers
# --------------------------------------------------------------------------

def derive_fernet(key_material: str, salt: bytes) -> Fernet:
    """Derive a Fernet instance from ENCRYPTION_KEY + salt (PBKDF2)."""
    kdf = PBKDF2HMAC(
        algorithm=hashes.SHA256(),
        length=32,
        salt=salt,
        iterations=PBKDF2_ITERATIONS,
    )
    key = base64.urlsafe_b64encode(kdf.derive(key_material.encode("utf-8")))
    return Fernet(key)


def normalize_secret(raw: str) -> str | None:
    """
    Normalize and validate a Base32 TOTP secret.
    Accepts secrets with spaces/hyphens and lower-case, and full
    otpauth:// URLs (the secret= parameter is extracted).
    Returns the cleaned secret, or None if invalid.
    """
    text = raw.strip()
    if text.lower().startswith("otpauth://"):
        match = re.search(r"[?&]secret=([A-Za-z2-7=\s-]+)", text)
        if not match:
            return None
        text = match.group(1)
    elif re.search(r"[\s-]", text):
        # Grouped form must look like a key ("abcd efgh ijkl ..."):
        # groups of 4. This stops ordinary sentences being taken as keys,
        # which matters because any plain text is checked as a secret.
        groups = re.split(r"[\s-]+", text.strip(" -"))
        if len(groups) < 2 or any(
            len(g) != 4 for g in groups[:-1]
        ) or not (1 <= len(groups[-1]) <= 4):
            return None
    cleaned = re.sub(r"[\s-]", "", text).upper().rstrip("=")
    # Real TOTP secrets are at least 16 Base32 characters (80 bits);
    # shorter strings are almost certainly ordinary text.
    if len(cleaned) < 16 or not re.fullmatch(r"[A-Z2-7]+", cleaned):
        return None
    # Base32 length must be valid once re-padded.
    padded = cleaned + "=" * ((8 - len(cleaned) % 8) % 8)
    try:
        base64.b32decode(padded)
        pyotp.TOTP(cleaned).now()  # must actually generate a code
    except Exception:
        return None
    return cleaned


def otpauth_name(raw: str) -> str | None:
    """Account name from an otpauth:// URL's label/issuer, if present."""
    text = raw.strip()
    if not text.lower().startswith("otpauth://"):
        return None
    parsed = urlparse(text)
    # Path is /totp/<label> or /hotp/<label>; label may be Issuer:account.
    label = unquote(parsed.path.lstrip("/").split("/", 1)[-1]).strip()
    issuer = (parse_qs(parsed.query).get("issuer") or [""])[0].strip()
    name = label or issuer
    if not name:
        return None
    # "Issuer:account" -> "Issuer (account)" for readability.
    if ":" in name:
        head, _, tail = name.partition(":")
        if head.strip() and tail.strip():
            if issuer and head.strip().lower() == issuer.lower():
                name = tail.strip()  # label already carries the issuer
            else:
                name = f"{head.strip()} ({tail.strip()})"
    return name[:MAX_NAME_LENGTH].strip() or None


def otpauth_parts(raw: str) -> tuple[str | None, str | None]:
    """(issuer/Project, label/account) from an otpauth:// URL."""
    text = (raw or "").strip()
    if not text.lower().startswith("otpauth://"):
        return None, None
    parsed = urlparse(text)
    label = unquote(parsed.path.lstrip("/").split("/", 1)[-1]).strip()
    issuer = (parse_qs(parsed.query).get("issuer") or [""])[0].strip()
    account = label
    if ":" in label:
        head, _, tail = label.partition(":")
        if head.strip() and tail.strip():
            if not issuer:
                issuer = head.strip()
            account = tail.strip()
    return (issuer or None), (account or None)


_COMBINE_EMAIL_RE = re.compile(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}")


def extract_email(text: str | None) -> str | None:
    match = _COMBINE_EMAIL_RE.search(text or "")
    return match.group(0).strip(".,;:()[]<>").lower() if match else None


def combine_email_key(email: str | None) -> str:
    """Match key for an email: Gmail dots/+tags ignored, so a dot
    variation matches its original Gmail and vice versa."""
    email = (email or "").strip().lower()
    if "@" not in email:
        return email
    local, _, domain = email.partition("@")
    local = local.split("+", 1)[0]
    if domain in ("gmail.com", "googlemail.com"):
        local = local.replace(".", "")
        domain = "gmail.com"
    return f"{local}@{domain}"


def clean_project_name(raw: str | None) -> str | None:
    """Display name for a Project (LBank, MEXC, ...), or None."""
    text = re.sub(r"\s+", " ", (raw or "")).strip(" .,:;|/-")
    if not text:
        return None
    # Sender display names sometimes carry a Japanese label.
    text = re.sub(r"^(送信元|差出人)\s*[:：]\s*", "", text).strip()
    if "@" in text:
        domain = text.rsplit("@", 1)[-1].strip(" <>").lower()
        root = domain.split(".")[0] if domain else ""
        if root in ("gmail", "googlemail", "yahoo", "outlook",
                    "hotmail", "icloud", "mail", "email", "noreply",
                    "no-reply", "notifications", "notification"):
            return None
        text = root
    text = re.sub(r"\.(com|io|net|org|xyz|app|co)$", "", text,
                  flags=re.I).strip()
    if not text or text.lower() in (
            "unknown", "verification", "verification code", "otp",
            "no reply", "noreply", "notification", "notifications"):
        return None
    return text[:60]


def combine_project_key(project: str | None) -> str:
    return re.sub(r"[^a-z0-9]+", "", (project or "").lower())


def combine_project_hash(project: str | None) -> str:
    import hashlib
    return hashlib.sha1(
        combine_project_key(project).encode()).hexdigest()[:16]


def project_from_mail(sender: str | None,
                      subject: str | None = None) -> str | None:
    """Project name from a mail sender/subject (LBank, MEXC...)."""
    sender_text = (sender or "").strip()
    # "LBank <no-reply@lbank.com>" / plain display name first.
    display = sender_text.split("<", 1)[0].strip(" \"")
    project = clean_project_name(display)
    if project and "@" not in display:
        return project
    email = extract_email(sender_text)
    if email:
        project = clean_project_name(email)
        if project:
            return project
    subj = (subject or "").strip()
    for pattern in (r"welcome to\s+([A-Za-z0-9][\w .&\-]{1,40})",
                    r"^([A-Za-z0-9][\w .&\-]{1,40}?)\s+"
                    r"(?:verification|otp|code|login|security)\b"):
        match = re.search(pattern, subj, flags=re.I)
        if match:
            project = clean_project_name(
                match.group(1).strip(" !.,:;"))
            if project:
                return project
    return None


def totp_now(secret: str) -> tuple[str, int]:
    """Return (6-digit code, seconds remaining in the 30 s window)."""
    totp = pyotp.TOTP(secret, digits=6, interval=30)  # SHA1 by default
    now = time.time()  # Unix epoch == UTC based
    remaining = 30 - int(now % 30)
    return totp.now(), remaining


# --------------------------------------------------------------------------
# Database
# --------------------------------------------------------------------------

class Database:
    def __init__(self, path: str, owner_id: int | None = None):
        parent = os.path.dirname(os.path.abspath(path))
        os.makedirs(parent, exist_ok=True)
        self.conn = sqlite3.connect(path, check_same_thread=False)
        self.conn.row_factory = sqlite3.Row
        # Speed on the Railway volume: WAL + NORMAL sync avoids an
        # fsync stall on every small commit (touch_user, session
        # saves, OTP rows) while staying crash-safe enough for a
        # bot database; busy_timeout rides out brief writer locks
        # from the poller threads instead of erroring.
        for pragma in ("journal_mode=WAL", "synchronous=NORMAL",
                       "busy_timeout=5000", "cache_size=-8000",
                       "temp_store=MEMORY"):
            try:
                self.conn.execute(f"PRAGMA {pragma}")
            except sqlite3.Error:
                pass
        self._init_schema(owner_id)

    def _init_schema(self, owner_id: int | None) -> None:
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS meta (
                key   TEXT PRIMARY KEY,
                value TEXT NOT NULL
            )
            """
        )
        exists = self.conn.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='accounts'"
        ).fetchone()
        if exists is None:
            self._create_accounts_table()
        else:
            columns = {
                r["name"]
                for r in self.conn.execute("PRAGMA table_info(accounts)")
            }
            if "user_id" not in columns:
                # Pre-multi-user DB: rebuild so the old UNIQUE(name)
                # becomes UNIQUE(user_id, name); existing rows go to
                # OWNER_ID if set, else stay user_id NULL (inaccessible).
                self.conn.execute(
                    "ALTER TABLE accounts RENAME TO accounts_old_single_user"
                )
                self._create_accounts_table()
                created = "created_at" if "created_at" in columns else "''"
                self.conn.execute(
                    "INSERT INTO accounts(user_id, name, secret_enc, created_at) "
                    f"SELECT ?, name, secret_enc, {created} "
                    "FROM accounts_old_single_user",
                    (owner_id,),
                )
                self.conn.execute("DROP TABLE accounts_old_single_user")
                log.info("Migrated accounts table to multi-user schema.")
            elif owner_id is not None:
                # Rows left unassigned by an earlier migration.
                self.conn.execute(
                    "UPDATE accounts SET user_id = ? WHERE user_id IS NULL",
                    (owner_id,),
                )
        # created_at may be missing on very old DBs.
        columns = {
            r["name"] for r in self.conn.execute("PRAGMA table_info(accounts)")
        }
        if "created_at" not in columns:
            self.conn.execute(
                "ALTER TABLE accounts ADD COLUMN created_at TEXT NOT NULL DEFAULT ''"
            )
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS users (
                user_id    INTEGER PRIMARY KEY,
                first_name TEXT,
                username   TEXT,
                first_seen TEXT NOT NULL,
                last_seen  TEXT NOT NULL
            )
            """
        )
        # first_name/username may be missing on DBs from before /users.
        user_columns = {
            r["name"] for r in self.conn.execute("PRAGMA table_info(users)")
        }
        for column in ("first_name", "username"):
            if column not in user_columns:
                self.conn.execute(
                    f"ALTER TABLE users ADD COLUMN {column} TEXT")
        # Per-user Gmail connections for verification-code forwarding.
        # enc_app_password is Fernet-encrypted; up to
        # MAX_GMAIL_PER_USER Gmails per user, PK (user_id, email).
        self._migrate_gmail_accounts()
        # Temporary Email (Kuku.lu): unlimited accounts per user (cookies
        # Fernet-encrypted), their addresses, and received mail.
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS temp_sessions (
                user_id     INTEGER PRIMARY KEY,
                enc_cookies BLOB NOT NULL,
                csrf        TEXT,
                status      TEXT NOT NULL DEFAULT 'active',
                created_at  TEXT NOT NULL,
                updated_at  TEXT NOT NULL DEFAULT ''
            )
            """
        )
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS temp_emails (
                id         INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id    INTEGER NOT NULL,
                email      TEXT NOT NULL COLLATE NOCASE,
                created_at TEXT NOT NULL,
                status     TEXT NOT NULL DEFAULT 'active',
                UNIQUE(user_id, email)
            )
            """
        )
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS temp_messages (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id     INTEGER NOT NULL,
                email       TEXT,
                kuku_num    TEXT NOT NULL,
                kuku_key    TEXT,
                sender      TEXT,
                subject     TEXT,
                body        TEXT,
                otp         TEXT,
                received_at TEXT,
                notified    INTEGER NOT NULL DEFAULT 1,
                UNIQUE(user_id, kuku_num)
            )
            """
        )
        # notified: 0 = saved (e.g. seen via Inbox) but the push
        # notification has not been sent yet. Existing rows default
        # to 1 so old mail is never re-pushed after this upgrade.
        temp_msg_columns = {
            r["name"] for r in self.conn.execute(
                "PRAGMA table_info(temp_messages)")
        }
        if "notified" not in temp_msg_columns:
            self.conn.execute(
                "ALTER TABLE temp_messages ADD COLUMN "
                "notified INTEGER NOT NULL DEFAULT 1")
        # Multiple Temporary Email accounts per user (unlimited):
        # temp_accounts holds every Kuku session the user ever
        # created (soft-deleted ones stay for Admin), one current.
        self._migrate_temp_accounts()
        # Per-user temp-email check speed: instant_check=1 polls
        # every second, 0 polls every 60 seconds. Default ON
        # (1s) for every user with no saved choice; tap Instant
        # Check to turn OFF. A saved OFF choice is kept.
        # A saved choice is never changed by the default.
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS temp_settings (
                user_id       INTEGER PRIMARY KEY,
                instant_check INTEGER NOT NULL DEFAULT 1,
                updated_at    TEXT NOT NULL DEFAULT ''
            )
            """)
        # One-time User Pass passwords for the bot Lock: owner
        # generates (/genpass), user enters once -> consumed and
        # that user is unlocked permanently until the owner
        # resets (/resetpass). Only the hash is stored. The Lock
        # on/off flag itself lives in meta (bot_lock, default OFF).
        # (Table names keep the old login_gate_* spelling so
        # existing permanent unlocks survive the upgrade.)
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS login_passcodes (
                id         INTEGER PRIMARY KEY AUTOINCREMENT,
                pass_hash  TEXT NOT NULL,
                created_at REAL NOT NULL,
                expires_at REAL NOT NULL,
                used_at    REAL,
                used_by    INTEGER
            )
            """)
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS login_gate_unlocked (
                user_id     INTEGER PRIMARY KEY,
                unlocked_at REAL NOT NULL
            )
            """)
        # Gmail Dot Generator: original Gmails a user generated
        # variations from, and the variations themselves with
        # Used/Unused (copied) tracking. Per user, like everything.
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS dot_originals (
                id             INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id        INTEGER NOT NULL,
                original_email TEXT NOT NULL COLLATE NOCASE,
                base_local     TEXT NOT NULL,
                domain         TEXT NOT NULL,
                created_at     TEXT NOT NULL,
                UNIQUE(user_id, base_local, domain)
            )
            """)
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS dot_variations (
                id          INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id     INTEGER NOT NULL,
                original_id INTEGER NOT NULL,
                email       TEXT NOT NULL COLLATE NOCASE,
                seq         INTEGER NOT NULL,
                used        INTEGER NOT NULL DEFAULT 0,
                copied_at   TEXT,
                otp_confirmed INTEGER NOT NULL DEFAULT 1,
                created_at  TEXT NOT NULL,
                UNIQUE(original_id, email)
            )
            """)
        # Migration: otp_confirmed=1 default keeps pre-existing Used
        # rows Used; only a fresh Copy sets it 0 (pending OTP).
        cols = [r[1] for r in self.conn.execute(
            "PRAGMA table_info(dot_variations)")]
        if "otp_confirmed" not in cols:
            self.conn.execute(
                "ALTER TABLE dot_variations ADD COLUMN "
                "otp_confirmed INTEGER NOT NULL DEFAULT 1")
        # Gmail OTP history per recipient address: which dot
        # mail got which code (Dot Generator -> Gmail -> Inbox).
        # Only the newest rows per user are kept (pruned on insert).
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS gmail_otp_history (
                id           INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id      INTEGER NOT NULL,
                source_email TEXT NOT NULL,
                recipient    TEXT NOT NULL,
                sender       TEXT,
                subject      TEXT,
                code         TEXT NOT NULL,
                gmail_uid    INTEGER,
                original_id  INTEGER,
                received_at  TEXT NOT NULL,
                UNIQUE(user_id, source_email, gmail_uid)
            )
            """)
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS login_gate_attempts (
                user_id      INTEGER PRIMARY KEY,
                fails        INTEGER NOT NULL DEFAULT 0,
                locked_until REAL NOT NULL DEFAULT 0
            )
            """)
        # Admin activity log (owner-only Admin Email Management).
        # detail never holds passwords/secrets/OTPs.
        # Hot-path indexes: the 1s temp poll looks up owed mail
        # and the Gmail supervisor/history run constantly; without
        # these they scan growing tables on the event loop.
        for index_sql in (
                "CREATE INDEX IF NOT EXISTS idx_temp_messages_owed "
                "ON temp_messages(user_id, notified, id)",
                "CREATE INDEX IF NOT EXISTS idx_temp_messages_user_id "
                "ON temp_messages(user_id, id DESC)",
                "CREATE INDEX IF NOT EXISTS idx_gmail_otp_history_user "
                "ON gmail_otp_history(user_id, id DESC)",
                "CREATE INDEX IF NOT EXISTS idx_temp_emails_user "
                "ON temp_emails(user_id, status)",
                # Authenticator taps/list refresh look accounts up
                # by user on the event loop; on a 0.25 vCPU host a
                # table scan there is felt as a late code.
                "CREATE INDEX IF NOT EXISTS idx_accounts_user "
                "ON accounts(user_id, name)"):
            try:
                self.conn.execute(index_sql)
            except sqlite3.Error:
                pass
        # Combine: emails the user copied/used (Temporary Email,
        # Dot Generator, Gmail) and, once a matching Authenticator
        # account is added, the email + Authenticator together
        # under its Project name (LBank, MEXC, ...).
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS combine_emails (
                id           INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id      INTEGER NOT NULL,
                email        TEXT NOT NULL,
                email_key    TEXT NOT NULL,
                source       TEXT NOT NULL DEFAULT '',
                project      TEXT NOT NULL DEFAULT '',
                project_key  TEXT NOT NULL DEFAULT '',
                last_used_at TEXT NOT NULL,
                UNIQUE(user_id, email_key, project_key)
            )
            """)
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS combine_links (
                id           INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id      INTEGER NOT NULL,
                project      TEXT NOT NULL,
                project_key  TEXT NOT NULL,
                project_hash TEXT NOT NULL,
                email        TEXT NOT NULL,
                email_key    TEXT NOT NULL,
                account_id   INTEGER NOT NULL,
                account_name TEXT NOT NULL DEFAULT '',
                created_at   TEXT NOT NULL,
                updated_at   TEXT NOT NULL DEFAULT '',
                UNIQUE(user_id, account_id),
                UNIQUE(user_id, project_key, email_key)
            )
            """)
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS admin_activity_log (
                id             INTEGER PRIMARY KEY AUTOINCREMENT,
                admin_id       INTEGER NOT NULL,
                action         TEXT NOT NULL,
                target_user_id INTEGER,
                detail         TEXT NOT NULL DEFAULT '',
                created_at     TEXT NOT NULL
            )
            """)
        self.conn.commit()

    def _create_gmail_table(self, name: str = "gmail_accounts") -> None:
        self.conn.execute(
            f"""
            CREATE TABLE IF NOT EXISTS {name} (
                user_id          INTEGER NOT NULL,
                email            TEXT NOT NULL COLLATE NOCASE,
                enc_app_password BLOB NOT NULL,
                last_uid         INTEGER NOT NULL DEFAULT 0,
                fail_count       INTEGER NOT NULL DEFAULT 0,
                paused           INTEGER NOT NULL DEFAULT 0,
                created_at       TEXT NOT NULL,
                PRIMARY KEY (user_id, email)
            )
            """
        )

    def _migrate_gmail_accounts(self) -> None:
        """Old schema had user_id as sole PK (one Gmail per user).
        Rebuild with PK (user_id, email), preserving every row."""
        info = self.conn.execute(
            "PRAGMA table_info(gmail_accounts)").fetchall()
        if not info:
            self._create_gmail_table()
            return
        pk_cols = [r["name"] for r in sorted(
            (r for r in info if r["pk"]), key=lambda r: r["pk"])]
        if pk_cols == ["user_id", "email"]:
            return
        self.conn.execute("DROP TABLE IF EXISTS gmail_accounts_new")
        self._create_gmail_table("gmail_accounts_new")
        self.conn.execute(
            "INSERT OR IGNORE INTO gmail_accounts_new(user_id, email, "
            "enc_app_password, last_uid, fail_count, paused, created_at) "
            "SELECT user_id, email, enc_app_password, last_uid, "
            "fail_count, paused, created_at FROM gmail_accounts")
        self.conn.execute("DROP TABLE gmail_accounts")
        self.conn.execute(
            "ALTER TABLE gmail_accounts_new RENAME TO gmail_accounts")

    def _create_accounts_table(self) -> None:
        self.conn.execute(
            """
            CREATE TABLE accounts (
                id         INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id    INTEGER,
                name       TEXT NOT NULL COLLATE NOCASE,
                secret_enc BLOB NOT NULL,
                created_at TEXT NOT NULL,
                UNIQUE(user_id, name)
            )
            """
        )

    # -- meta -------------------------------------------------------------
    def get_meta(self, key: str) -> str | None:
        row = self.conn.execute(
            "SELECT value FROM meta WHERE key = ?", (key,)
        ).fetchone()
        return row["value"] if row else None

    def set_meta(self, key: str, value: str) -> None:
        self.conn.execute(
            "INSERT INTO meta(key, value) VALUES(?, ?) "
            "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            (key, value),
        )
        self.conn.commit()

    # -- accounts (every query scoped to one Telegram user) ---------------
    def add_account(self, user_id: int, name: str, secret_enc: bytes) -> bool:
        try:
            self.conn.execute(
                "INSERT INTO accounts(user_id, name, secret_enc, created_at) "
                "VALUES(?, ?, ?, ?)",
                (user_id, name, secret_enc,
                 datetime.now(timezone.utc).isoformat()),
            )
            self.conn.commit()
            return True
        except sqlite3.IntegrityError:
            return False

    def count_accounts(self, user_id: int) -> int:
        row = self.conn.execute(
            "SELECT COUNT(*) AS n FROM accounts WHERE user_id = ?", (user_id,)
        ).fetchone()
        return row["n"]

    def list_accounts(self, user_id: int) -> list[str]:
        rows = self.conn.execute(
            "SELECT name FROM accounts WHERE user_id = ? "
            "ORDER BY name COLLATE NOCASE",
            (user_id,),
        ).fetchall()
        return [r["name"] for r in rows]

    def get_account(self, user_id: int, name: str) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT id, name, secret_enc FROM accounts "
            "WHERE user_id = ? AND name = ? COLLATE NOCASE",
            (user_id, name),
        ).fetchone()

    def delete_account(self, user_id: int, name: str) -> bool:
        self.conn.execute(
            "DELETE FROM combine_links WHERE user_id = ? AND "
            "account_id IN (SELECT id FROM accounts WHERE user_id = ? "
            "AND name = ? COLLATE NOCASE)", (user_id, user_id, name))
        cur = self.conn.execute(
            "DELETE FROM accounts WHERE user_id = ? AND name = ? COLLATE NOCASE",
            (user_id, name),
        )
        self.conn.commit()
        return cur.rowcount > 0

    def all_accounts(self, user_id: int) -> list[sqlite3.Row]:
        return self.conn.execute(
            "SELECT id, name, secret_enc FROM accounts WHERE user_id = ? "
            "ORDER BY name COLLATE NOCASE",
            (user_id,),
        ).fetchall()

    def get_account_by_id(self, user_id: int, account_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT id, name, secret_enc FROM accounts "
            "WHERE user_id = ? AND id = ?",
            (user_id, account_id),
        ).fetchone()

    def rename_account(self, user_id: int, account_id: int, new_name: str) -> bool:
        try:
            cur = self.conn.execute(
                "UPDATE accounts SET name = ? WHERE user_id = ? AND id = ?",
                (new_name, user_id, account_id),
            )
            self.conn.execute(
                "UPDATE combine_links SET account_name = ? "
                "WHERE user_id = ? AND account_id = ?",
                (new_name, user_id, account_id))
            self.conn.commit()
            return cur.rowcount > 0
        except sqlite3.IntegrityError:
            self.conn.rollback()
            return False

    def search_accounts(self, user_id: int, query: str) -> list[sqlite3.Row]:
        # Escape LIKE wildcards so %/_ in the query match literally.
        esc = query.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
        return self.conn.execute(
            "SELECT id, name, secret_enc FROM accounts WHERE user_id = ? "
            "AND name LIKE ? ESCAPE '\\' COLLATE NOCASE "
            "ORDER BY name COLLATE NOCASE",
            (user_id, f"%{esc}%"),
        ).fetchall()

    def delete_account_by_id(self, user_id: int, account_id: int) -> bool:
        self.conn.execute(
            "DELETE FROM combine_links WHERE user_id = ? "
            "AND account_id = ?", (user_id, account_id))
        cur = self.conn.execute(
            "DELETE FROM accounts WHERE user_id = ? AND id = ?",
            (user_id, account_id),
        )
        self.conn.commit()
        return cur.rowcount > 0

    def delete_all_accounts(self, user_id: int) -> int:
        self.conn.execute(
            "DELETE FROM combine_links WHERE user_id = ?", (user_id,))
        cur = self.conn.execute(
            "DELETE FROM accounts WHERE user_id = ?", (user_id,))
        self.conn.commit()
        return cur.rowcount

    # -- Combine (email + Authenticator by Project) ----------------------
    def track_combine_email(self, user_id: int, email: str,
                            source: str = "",
                            project: str | None = None) -> None:
        email = (email or "").strip().lower()
        if "@" not in email:
            return
        project = clean_project_name(project) or ""
        now = datetime.now(timezone.utc).isoformat()
        self.conn.execute(
            "INSERT INTO combine_emails(user_id, email, email_key, "
            "source, project, project_key, last_used_at) "
            "VALUES(?, ?, ?, ?, ?, ?, ?) "
            "ON CONFLICT(user_id, email_key, project_key) DO UPDATE SET "
            "email = excluded.email, "
            "source = CASE WHEN excluded.source != '' "
            "THEN excluded.source ELSE combine_emails.source END, "
            "last_used_at = excluded.last_used_at",
            (user_id, email, combine_email_key(email), source or "",
             project, combine_project_key(project), now))
        if project:
            # A link made before the Project was known ("Other")
            # moves under the real Project once mail names it.
            self.conn.execute(
                "UPDATE combine_links SET project = ?, project_key = ?, "
                "project_hash = ?, updated_at = ? WHERE user_id = ? "
                "AND email_key = ? AND project_key = 'other'",
                (project, combine_project_key(project),
                 combine_project_hash(project), now, user_id,
                 combine_email_key(email)))
        self.conn.commit()

    def list_combine_emails(self, user_id: int) -> list[sqlite3.Row]:
        return self.conn.execute(
            "SELECT * FROM combine_emails WHERE user_id = ? "
            "ORDER BY last_used_at DESC, id DESC", (user_id,)).fetchall()

    def upsert_combine_link(self, user_id: int, project: str,
                            email: str, account_id: int,
                            account_name: str) -> None:
        project = clean_project_name(project) or "Other"
        email = (email or "").strip().lower()
        now = datetime.now(timezone.utc).isoformat()
        # One Authenticator account combines with one email/Project;
        # re-linking replaces its old row instead of duplicating.
        self.conn.execute(
            "DELETE FROM combine_links WHERE user_id = ? AND "
            "(account_id = ? OR (project_key = ? AND email_key = ?))",
            (user_id, account_id, combine_project_key(project),
             combine_email_key(email)))
        self.conn.execute(
            "INSERT INTO combine_links(user_id, project, project_key, "
            "project_hash, email, email_key, account_id, account_name, "
            "created_at, updated_at) VALUES(?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (user_id, project, combine_project_key(project),
             combine_project_hash(project), email,
             combine_email_key(email), account_id, account_name,
             now, now))
        self.conn.commit()

    def list_combine_projects(self, user_id: int) -> list[sqlite3.Row]:
        """One row per Project with email/Authenticator counts.
        Links whose Authenticator account was deleted drop out."""
        return self.conn.execute(
            "SELECT l.project, l.project_key, l.project_hash, "
            "COUNT(DISTINCT l.email_key) AS emails, "
            "COUNT(DISTINCT l.account_id) AS authenticators, "
            "MAX(l.updated_at) AS updated_at "
            "FROM combine_links l JOIN accounts a "
            "ON a.id = l.account_id AND a.user_id = l.user_id "
            "WHERE l.user_id = ? "
            "GROUP BY l.project_key "
            "ORDER BY updated_at DESC, l.project COLLATE NOCASE",
            (user_id,)).fetchall()

    def list_combine_entries(self, user_id: int,
                             project_hash: str) -> list[sqlite3.Row]:
        return self.conn.execute(
            "SELECT l.*, a.name AS live_name, a.secret_enc "
            "FROM combine_links l JOIN accounts a "
            "ON a.id = l.account_id AND a.user_id = l.user_id "
            "WHERE l.user_id = ? AND l.project_hash = ? "
            "ORDER BY l.email COLLATE NOCASE, a.name COLLATE NOCASE",
            (user_id, project_hash)).fetchall()

    def combine_link_for_account(self, user_id: int,
                                 account_id: int):
        return self.conn.execute(
            "SELECT * FROM combine_links WHERE user_id = ? "
            "AND account_id = ?", (user_id, account_id)).fetchone()

    # -- users / admin ------------------------------------------------------
    def touch_user(self, user_id: int, first_name: str | None = None,
                   username: str | None = None) -> None:
        now = datetime.now(timezone.utc).isoformat()
        self.conn.execute(
            "INSERT INTO users(user_id, first_name, username, "
            "first_seen, last_seen) VALUES(?, ?, ?, ?, ?) "
            "ON CONFLICT(user_id) DO UPDATE SET "
            "first_name = COALESCE(excluded.first_name, users.first_name), "
            "username = COALESCE(excluded.username, users.username), "
            "last_seen = excluded.last_seen",
            (user_id, first_name, username, now, now),
        )
        self.conn.commit()

    def list_users(self, limit: int = 50) -> tuple[list[sqlite3.Row], int]:
        """Latest users with saved-account COUNTS only (never names,
        secrets or codes), plus the total user count."""
        rows = self.conn.execute(
            "SELECT ids.user_id AS user_id, u.first_name AS first_name, "
            "u.username AS username, u.last_seen AS last_seen, "
            "COUNT(a.id) AS account_count "
            "FROM (SELECT user_id FROM users "
            "      UNION SELECT user_id FROM accounts "
            "      WHERE user_id IS NOT NULL) AS ids "
            "LEFT JOIN users u ON u.user_id = ids.user_id "
            "LEFT JOIN accounts a ON a.user_id = ids.user_id "
            "GROUP BY ids.user_id "
            "ORDER BY u.last_seen IS NULL, u.last_seen DESC, ids.user_id "
            "LIMIT ?",
            (limit,),
        ).fetchall()
        return rows, len(self.all_user_ids())

    def all_user_ids(self) -> list[int]:
        rows = self.conn.execute(
            "SELECT user_id FROM users "
            "UNION SELECT user_id FROM accounts WHERE user_id IS NOT NULL"
        ).fetchall()
        return [r["user_id"] for r in rows]

    # -- admin email management (owner only; callers check) --------------
    def log_admin(self, admin_id: int, action: str,
                  target_user_id: int | None = None,
                  detail: str = "") -> None:
        """Admin activity log. detail must never contain a
        password, secret or OTP (email address / counts only)."""
        self.conn.execute(
            "INSERT INTO admin_activity_log(admin_id, action, "
            "target_user_id, detail, created_at) VALUES(?, ?, ?, ?, ?)",
            (admin_id, action, target_user_id, detail[:200],
             datetime.now(timezone.utc).isoformat()))
        self.conn.commit()

    def list_admin_log(self, limit: int = 20) -> list[sqlite3.Row]:
        return self.conn.execute(
            "SELECT * FROM admin_activity_log ORDER BY id DESC "
            "LIMIT ?", (limit,)).fetchall()

    _ADMIN_EMAIL_USER_SELECT = (
        "SELECT ids.user_id AS user_id, u.first_name AS first_name, "
        "u.username AS username, u.last_seen AS last_seen, "
        "(SELECT a.status FROM temp_accounts a WHERE "
        " a.user_id = ids.user_id AND a.is_current = 1 "
        " AND a.status != 'deleted' LIMIT 1) AS session_status, "
        "(SELECT COUNT(*) FROM temp_accounts a WHERE "
        " a.user_id = ids.user_id) AS temp_account_count, "
        "(SELECT COUNT(*) FROM temp_accounts a WHERE "
        " a.user_id = ids.user_id AND a.status = 'deleted') "
        " AS deleted_temp_accounts, "
        "(SELECT COUNT(*) FROM temp_emails e WHERE e.user_id = "
        " ids.user_id AND e.status = 'active') AS active_emails, "
        "(SELECT COUNT(*) FROM temp_emails e WHERE e.user_id = "
        " ids.user_id AND e.status = 'deleted') AS deleted_emails, "
        "(SELECT COUNT(*) FROM temp_messages m WHERE m.user_id = "
        " ids.user_id) AS message_count "
        "FROM (SELECT user_id FROM users "
        "      UNION SELECT user_id FROM temp_emails "
        "      UNION SELECT user_id FROM temp_accounts "
        "      UNION SELECT user_id FROM temp_sessions) AS ids "
        "LEFT JOIN users u ON u.user_id = ids.user_id ")

    def admin_list_email_users(self, limit: int = 10,
                               offset: int = 0,
                               ) -> tuple[list[sqlite3.Row], int]:
        rows = self.conn.execute(
            self._ADMIN_EMAIL_USER_SELECT
            + "ORDER BY active_emails DESC, u.last_seen IS NULL, "
              "u.last_seen DESC, ids.user_id LIMIT ? OFFSET ?",
            (limit, offset)).fetchall()
        total = self.conn.execute(
            "SELECT COUNT(*) AS n FROM (SELECT user_id FROM users "
            "UNION SELECT user_id FROM temp_emails "
            "UNION SELECT user_id FROM temp_accounts "
            "UNION SELECT user_id FROM temp_sessions)").fetchone()["n"]
        return rows, total

    def admin_search_email_users(self, query: str,
                                 limit: int = 10,
                                 ) -> list[sqlite3.Row]:
        """Search by Telegram ID, username, name or temp email."""
        q = query.strip().lstrip("@")
        like = f"%{q}%"
        return self.conn.execute(
            self._ADMIN_EMAIL_USER_SELECT
            + "WHERE CAST(ids.user_id AS TEXT) LIKE ? "
              "OR u.username LIKE ? COLLATE NOCASE "
              "OR u.first_name LIKE ? COLLATE NOCASE "
              "OR EXISTS (SELECT 1 FROM temp_emails e WHERE "
              "  e.user_id = ids.user_id AND e.email LIKE ? "
              "  COLLATE NOCASE) "
              "OR EXISTS (SELECT 1 FROM temp_accounts a WHERE "
              "  a.user_id = ids.user_id AND a.name LIKE ? "
              "  COLLATE NOCASE) "
              "ORDER BY active_emails DESC, ids.user_id LIMIT ?",
            (like, like, like, like, like, limit)).fetchall()

    def admin_get_email_user(self, user_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            self._ADMIN_EMAIL_USER_SELECT + "WHERE ids.user_id = ?",
            (user_id,)).fetchone()

    def admin_list_user_emails(self, user_id: int,
                               ) -> list[sqlite3.Row]:
        """All of one user's temp addresses incl. Deleted, with
        stored-message count and latest mail time per address."""
        return self.conn.execute(
            "SELECT e.*, a.name AS account_name, "
            "a.status AS account_status, "
            "(SELECT COUNT(*) FROM temp_messages m WHERE "
            " m.user_id = e.user_id AND m.email = e.email "
            " COLLATE NOCASE) AS message_count, "
            "(SELECT MAX(m.received_at) FROM temp_messages m WHERE "
            " m.user_id = e.user_id AND m.email = e.email "
            " COLLATE NOCASE) AS latest_at "
            "FROM temp_emails e "
            "LEFT JOIN temp_accounts a ON a.id = e.account_id "
            "WHERE e.user_id = ? "
            "ORDER BY e.status = 'deleted', e.created_at, e.id",
            (user_id,)).fetchall()

    def admin_get_temp_email(self, email_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT e.*, u.first_name AS first_name, "
            "u.username AS username FROM temp_emails e "
            "LEFT JOIN users u ON u.user_id = e.user_id "
            "WHERE e.id = ?", (email_id,)).fetchone()

    def admin_inbox_details(self, user_id: int, email_addr: str,
                            limit: int = 5,
                            ) -> tuple[int, int, list[sqlite3.Row]]:
        """(stored count, OTP count, latest rows) for one address."""
        agg = self.conn.execute(
            "SELECT COUNT(*) AS n, "
            "COALESCE(SUM(otp IS NOT NULL AND otp != ''), 0) AS otps "
            "FROM temp_messages WHERE user_id = ? AND email = ? "
            "COLLATE NOCASE", (user_id, email_addr)).fetchone()
        rows = self.conn.execute(
            "SELECT * FROM temp_messages WHERE user_id = ? "
            "AND email = ? COLLATE NOCASE ORDER BY id DESC LIMIT ?",
            (user_id, email_addr, limit)).fetchall()
        return agg["n"], agg["otps"], rows

    def admin_delete_temp_email(self, email_id: int) -> bool:
        cur = self.conn.execute(
            "UPDATE temp_emails SET status = 'deleted' "
            "WHERE id = ? AND status = 'active'", (email_id,))
        self.conn.commit()
        return cur.rowcount > 0

    # -- admin authenticator management (owner only; callers check) --
    # Reads come straight from the DB, so a banned/deleted/
    # inaccessible original Telegram account makes no difference.
    _ADMIN_AUTH_USER_SELECT = (
        "SELECT ids.user_id AS user_id, u.first_name AS first_name, "
        "u.username AS username, u.last_seen AS last_seen, "
        "(SELECT COUNT(*) FROM accounts a WHERE a.user_id = "
        " ids.user_id) AS account_count "
        "FROM (SELECT user_id FROM users "
        "      UNION SELECT user_id FROM accounts "
        "      WHERE user_id IS NOT NULL) AS ids "
        "LEFT JOIN users u ON u.user_id = ids.user_id ")

    def admin_list_auth_users(self, limit: int = 10,
                              offset: int = 0,
                              ) -> tuple[list[sqlite3.Row], int]:
        rows = self.conn.execute(
            self._ADMIN_AUTH_USER_SELECT
            + "ORDER BY account_count DESC, u.last_seen IS NULL, "
              "u.last_seen DESC, ids.user_id LIMIT ? OFFSET ?",
            (limit, offset)).fetchall()
        total = self.conn.execute(
            "SELECT COUNT(*) AS n FROM (SELECT user_id FROM users "
            "UNION SELECT user_id FROM accounts "
            "WHERE user_id IS NOT NULL)").fetchone()["n"]
        return rows, total

    def admin_search_auth_users(self, query: str,
                                limit: int = 10,
                                ) -> list[sqlite3.Row]:
        """Search by Telegram ID, username or name."""
        q = query.strip().lstrip("@")
        like = f"%{q}%"
        return self.conn.execute(
            self._ADMIN_AUTH_USER_SELECT
            + "WHERE CAST(ids.user_id AS TEXT) LIKE ? "
              "OR u.username LIKE ? COLLATE NOCASE "
              "OR u.first_name LIKE ? COLLATE NOCASE "
              "ORDER BY account_count DESC, ids.user_id LIMIT ?",
            (like, like, like, limit)).fetchall()

    def admin_get_auth_user(self, user_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            self._ADMIN_AUTH_USER_SELECT + "WHERE ids.user_id = ?",
            (user_id,)).fetchone()

    # -- admin gmail management (owner only; callers check) -----------
    _ADMIN_GMAIL_USER_SELECT = (
        "SELECT ids.user_id AS user_id, u.first_name AS first_name, "
        "u.username AS username, u.last_seen AS last_seen, "
        "(SELECT COUNT(*) FROM gmail_accounts g WHERE g.user_id = "
        " ids.user_id) AS gmail_count, "
        "(SELECT COUNT(*) FROM gmail_accounts g WHERE g.user_id = "
        " ids.user_id AND g.paused = 1) AS paused_count "
        "FROM (SELECT user_id FROM users "
        "      UNION SELECT user_id FROM gmail_accounts) AS ids "
        "LEFT JOIN users u ON u.user_id = ids.user_id ")

    def admin_list_gmail_users(self, limit: int = 10,
                               offset: int = 0,
                               ) -> tuple[list[sqlite3.Row], int]:
        rows = self.conn.execute(
            self._ADMIN_GMAIL_USER_SELECT
            + "ORDER BY gmail_count DESC, u.last_seen IS NULL, "
              "u.last_seen DESC, ids.user_id LIMIT ? OFFSET ?",
            (limit, offset)).fetchall()
        total = self.conn.execute(
            "SELECT COUNT(*) AS n FROM (SELECT user_id FROM users "
            "UNION SELECT user_id FROM gmail_accounts)"
        ).fetchone()["n"]
        return rows, total

    def admin_get_gmail_user(self, user_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            self._ADMIN_GMAIL_USER_SELECT + "WHERE ids.user_id = ?",
            (user_id,)).fetchone()

    # -- Gmail connections (up to 10 per user, scoped to that user) -----
    def get_gmail(self, user_id: int,
                  email_addr: str | None = None) -> sqlite3.Row | None:
        if email_addr is None:
            return self.conn.execute(
                "SELECT rowid AS rid, * FROM gmail_accounts "
                "WHERE user_id = ? ORDER BY email COLLATE NOCASE",
                (user_id,)).fetchone()
        return self.conn.execute(
            "SELECT rowid AS rid, * FROM gmail_accounts "
            "WHERE user_id = ? AND email = ? COLLATE NOCASE",
            (user_id, email_addr)).fetchone()

    def get_gmail_by_rid(self, user_id: int, rid: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT rowid AS rid, * FROM gmail_accounts "
            "WHERE user_id = ? AND rowid = ?", (user_id, rid)).fetchone()

    def list_user_gmails(self, user_id: int) -> list[sqlite3.Row]:
        return self.conn.execute(
            "SELECT rowid AS rid, * FROM gmail_accounts "
            "WHERE user_id = ? ORDER BY email COLLATE NOCASE",
            (user_id,)).fetchall()

    def count_gmails(self, user_id: int) -> int:
        return self.conn.execute(
            "SELECT COUNT(*) AS n FROM gmail_accounts WHERE user_id = ?",
            (user_id,)).fetchone()["n"]

    def set_gmail(self, user_id: int, email_addr: str,
                  enc_app_password: bytes, last_uid: int) -> None:
        """Insert, or update password/health if this user already
        connected the same email (duplicate = reconnect)."""
        self.conn.execute(
            "INSERT INTO gmail_accounts(user_id, email, enc_app_password, "
            "last_uid, fail_count, paused, created_at) "
            "VALUES(?, ?, ?, ?, 0, 0, ?) "
            "ON CONFLICT(user_id, email) DO UPDATE SET "
            "enc_app_password = excluded.enc_app_password, "
            "last_uid = excluded.last_uid, fail_count = 0, paused = 0, "
            "created_at = excluded.created_at",
            (user_id, email_addr, enc_app_password, last_uid,
             datetime.now(timezone.utc).isoformat()),
        )
        self.conn.commit()

    def delete_gmail(self, user_id: int,
                     email_addr: str | None = None) -> bool:
        if email_addr is None:
            cur = self.conn.execute(
                "DELETE FROM gmail_accounts WHERE user_id = ?", (user_id,))
        else:
            cur = self.conn.execute(
                "DELETE FROM gmail_accounts WHERE user_id = ? "
                "AND email = ? COLLATE NOCASE", (user_id, email_addr))
        self.conn.commit()
        return cur.rowcount > 0

    def delete_gmail_by_rid(self, user_id: int, rid: int) -> str | None:
        row = self.get_gmail_by_rid(user_id, rid)
        if row is None:
            return None
        self.conn.execute(
            "DELETE FROM gmail_accounts WHERE user_id = ? AND rowid = ?",
            (user_id, rid))
        self.conn.commit()
        return row["email"]

    def list_gmail_accounts(self) -> list[sqlite3.Row]:
        return self.conn.execute(
            "SELECT rowid AS rid, * FROM gmail_accounts "
            "WHERE paused = 0").fetchall()

    def list_gmail_worker_rows(self) -> list[sqlite3.Row]:
        """Light rows for the 0.25s supervisor reconcile: only
        what it needs (owner, address, credential fingerprint),
        not every column of every Gmail four times a second."""
        return self.conn.execute(
            "SELECT user_id, email, enc_app_password "
            "FROM gmail_accounts WHERE paused = 0").fetchall()

    def update_gmail_uid(self, user_id: int, email_addr: str,
                         last_uid: int) -> None:
        self.conn.execute(
            "UPDATE gmail_accounts SET last_uid = ? "
            "WHERE user_id = ? AND email = ? COLLATE NOCASE",
            (last_uid, user_id, email_addr))
        self.conn.commit()

    def set_gmail_health(self, user_id: int, email_addr: str,
                         fail_count: int, paused: bool) -> None:
        self.conn.execute(
            "UPDATE gmail_accounts SET fail_count = ?, paused = ? "
            "WHERE user_id = ? AND email = ? COLLATE NOCASE",
            (fail_count, 1 if paused else 0, user_id, email_addr))
        self.conn.commit()

    # -- Temporary Email accounts (unlimited per user) ---------------
    # Each account is one Kuku session. Exactly one non-deleted
    # account is current (is_current=1); New/Custom/My Emails use
    # it, while the poller checks every active account so mail to
    # an old account still arrives. User delete is SOFT: the row
    # (cookies + encrypted Login ID/Password) stays with
    # status='deleted' so Admin User Email Accounts keeps every
    # account ever created, with its ID/Password. temp_sessions
    # is kept as a mirror of the current account for old code.
    def _migrate_temp_accounts(self) -> None:
        self.conn.execute(
            """
            CREATE TABLE IF NOT EXISTS temp_accounts (
                id               INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id          INTEGER NOT NULL,
                name             TEXT NOT NULL DEFAULT 'Account 1',
                enc_cookies      BLOB NOT NULL,
                csrf             TEXT,
                status           TEXT NOT NULL DEFAULT 'active',
                is_current       INTEGER NOT NULL DEFAULT 0,
                enc_login_id     BLOB,
                enc_login_password BLOB,
                created_at       TEXT NOT NULL,
                updated_at       TEXT NOT NULL DEFAULT '',
                deleted_at       TEXT
            )
            """)
        for table in ("temp_emails", "temp_messages"):
            cols = {r["name"] for r in self.conn.execute(
                f"PRAGMA table_info({table})")}
            if "account_id" not in cols:
                self.conn.execute(
                    f"ALTER TABLE {table} ADD COLUMN "
                    "account_id INTEGER NOT NULL DEFAULT 0")
        # Old UNIQUE(user_id, email) / UNIQUE(user_id, kuku_num)
        # would collide across accounts; rebuild scoped by
        # account_id, preserving every row.
        def _table_sql(name):
            row = self.conn.execute(
                "SELECT sql FROM sqlite_master WHERE type='table' "
                "AND name = ?", (name,)).fetchone()
            return row["sql"] if row else ""
        if "UNIQUE(user_id, email)" in _table_sql("temp_emails"):
            self.conn.execute(
                "CREATE TABLE temp_emails_new ("
                "id INTEGER PRIMARY KEY AUTOINCREMENT, "
                "user_id INTEGER NOT NULL, "
                "account_id INTEGER NOT NULL DEFAULT 0, "
                "email TEXT NOT NULL COLLATE NOCASE, "
                "created_at TEXT NOT NULL, "
                "status TEXT NOT NULL DEFAULT 'active', "
                "UNIQUE(user_id, account_id, email))")
            self.conn.execute(
                "INSERT OR IGNORE INTO temp_emails_new"
                "(id, user_id, account_id, email, created_at, status) "
                "SELECT id, user_id, account_id, email, created_at, "
                "status FROM temp_emails")
            self.conn.execute("DROP TABLE temp_emails")
            self.conn.execute(
                "ALTER TABLE temp_emails_new RENAME TO temp_emails")
        if "UNIQUE(user_id, kuku_num)" in _table_sql("temp_messages"):
            self.conn.execute(
                "CREATE TABLE temp_messages_new ("
                "id INTEGER PRIMARY KEY AUTOINCREMENT, "
                "user_id INTEGER NOT NULL, "
                "account_id INTEGER NOT NULL DEFAULT 0, "
                "email TEXT, kuku_num TEXT NOT NULL, kuku_key TEXT, "
                "sender TEXT, subject TEXT, body TEXT, otp TEXT, "
                "received_at TEXT, "
                "notified INTEGER NOT NULL DEFAULT 1, "
                "UNIQUE(user_id, account_id, kuku_num))")
            self.conn.execute(
                "INSERT OR IGNORE INTO temp_messages_new"
                "(id, user_id, account_id, email, kuku_num, "
                "kuku_key, sender, subject, body, otp, received_at, "
                "notified) SELECT id, user_id, account_id, email, "
                "kuku_num, kuku_key, sender, subject, body, otp, "
                "received_at, notified FROM temp_messages")
            self.conn.execute("DROP TABLE temp_messages")
            self.conn.execute(
                "ALTER TABLE temp_messages_new "
                "RENAME TO temp_messages")
        # Migrate the old one-session-per-user rows: each becomes
        # that user's current "Account 1", owning their existing
        # addresses and mail.
        legacy = self.conn.execute(
            "SELECT * FROM temp_sessions s WHERE NOT EXISTS "
            "(SELECT 1 FROM temp_accounts a "
            " WHERE a.user_id = s.user_id)").fetchall()
        for row in legacy:
            cur = self.conn.execute(
                "INSERT INTO temp_accounts(user_id, name, "
                "enc_cookies, csrf, status, is_current, "
                "created_at, updated_at) "
                "VALUES(?, 'Account 1', ?, ?, ?, 1, ?, ?)",
                (row["user_id"], row["enc_cookies"], row["csrf"],
                 row["status"], row["created_at"],
                 row["updated_at"] or row["created_at"]))
            acct_id = cur.lastrowid
            for table in ("temp_emails", "temp_messages"):
                self.conn.execute(
                    f"UPDATE {table} SET account_id = ? "
                    "WHERE user_id = ? AND account_id = 0",
                    (acct_id, row["user_id"]))
        self.conn.commit()

    def _mirror_temp_session(self, user_id: int) -> None:
        row = self.get_current_temp_account(user_id)
        if row is None:
            self.conn.execute(
                "DELETE FROM temp_sessions WHERE user_id = ?",
                (user_id,))
            return
        self.conn.execute(
            "INSERT INTO temp_sessions(user_id, enc_cookies, csrf, "
            "status, created_at, updated_at) VALUES(?, ?, ?, ?, ?, ?) "
            "ON CONFLICT(user_id) DO UPDATE SET "
            "enc_cookies = excluded.enc_cookies, "
            "csrf = excluded.csrf, status = excluded.status, "
            "updated_at = excluded.updated_at",
            (user_id, row["enc_cookies"], row["csrf"], row["status"],
             row["created_at"], row["updated_at"]))

    def get_current_temp_account(
            self, user_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT a.*, "
            "(SELECT COUNT(*) FROM temp_emails e "
            " WHERE e.account_id = a.id AND e.status = 'active') "
            "AS email_count FROM temp_accounts a "
            "WHERE a.user_id = ? AND a.is_current = 1 "
            "AND a.status != 'deleted' ORDER BY a.id LIMIT 1",
            (user_id,)).fetchone()

    def list_temp_accounts(self, user_id: int,
                           include_deleted: bool = False,
                           ) -> list[sqlite3.Row]:
        """User's accounts oldest first, with active-address
        counts. Deleted ones only for Admin (include_deleted)."""
        where = "" if include_deleted else "AND a.status != 'deleted' "
        return self.conn.execute(
            "SELECT a.*, "
            "(SELECT COUNT(*) FROM temp_emails e "
            " WHERE e.account_id = a.id AND e.status = 'active') "
            "AS email_count, "
            "(SELECT COUNT(*) FROM temp_emails e "
            " WHERE e.account_id = a.id AND e.status = 'deleted') "
            "AS deleted_email_count "
            "FROM temp_accounts a WHERE a.user_id = ? "
            + where + "ORDER BY a.id", (user_id,)).fetchall()

    def get_temp_account(self, user_id: int,
                         account_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT a.*, "
            "(SELECT COUNT(*) FROM temp_emails e "
            " WHERE e.account_id = a.id AND e.status = 'active') "
            "AS email_count FROM temp_accounts a "
            "WHERE a.user_id = ? AND a.id = ?",
            (user_id, account_id)).fetchone()

    def create_temp_account(self, user_id: int, enc_cookies: bytes,
                            csrf: str, status: str = "active",
                            make_current: bool = True) -> int:
        """New unlimited account; becomes current by default.
        Orphan addresses/mail (account_id=0, from before any
        session existed) are claimed by the first account."""
        now = datetime.now(timezone.utc).isoformat()
        count = self.conn.execute(
            "SELECT COUNT(*) AS n FROM temp_accounts "
            "WHERE user_id = ?", (user_id,)).fetchone()["n"]
        if make_current:
            self.conn.execute(
                "UPDATE temp_accounts SET is_current = 0 "
                "WHERE user_id = ?", (user_id,))
        cur = self.conn.execute(
            "INSERT INTO temp_accounts(user_id, name, enc_cookies, "
            "csrf, status, is_current, created_at, updated_at) "
            "VALUES(?, ?, ?, ?, ?, ?, ?, ?)",
            (user_id, f"Account {count + 1}", enc_cookies, csrf,
             status, 1 if make_current else 0, now, now))
        acct_id = cur.lastrowid
        if count == 0:
            for table in ("temp_emails", "temp_messages"):
                self.conn.execute(
                    f"UPDATE {table} SET account_id = ? "
                    "WHERE user_id = ? AND account_id = 0",
                    (acct_id, user_id))
        self._mirror_temp_session(user_id)
        self.conn.commit()
        return acct_id

    def switch_temp_account(self, user_id: int,
                            account_id: int) -> bool:
        row = self.get_temp_account(user_id, account_id)
        if row is None or row["status"] == "deleted":
            return False
        self.conn.execute(
            "UPDATE temp_accounts SET is_current = 0 "
            "WHERE user_id = ?", (user_id,))
        self.conn.execute(
            "UPDATE temp_accounts SET is_current = 1, "
            "updated_at = ? WHERE user_id = ? AND id = ?",
            (datetime.now(timezone.utc).isoformat(),
             user_id, account_id))
        self._mirror_temp_session(user_id)
        self.conn.commit()
        return True

    def rename_temp_account(self, user_id: int, account_id: int,
                            name: str) -> bool:
        cur = self.conn.execute(
            "UPDATE temp_accounts SET name = ?, updated_at = ? "
            "WHERE user_id = ? AND id = ? AND status != 'deleted'",
            (name, datetime.now(timezone.utc).isoformat(),
             user_id, account_id))
        self.conn.commit()
        return cur.rowcount > 0

    def delete_temp_account(self, user_id: int,
                            account_id: int) -> bool:
        """SOFT delete: hidden from the user, addresses removed
        from their lists, but the account row + encrypted
        Login ID/Password stay for Admin. If it was current,
        the next remaining account becomes current."""
        row = self.get_temp_account(user_id, account_id)
        if row is None or row["status"] == "deleted":
            return False
        now = datetime.now(timezone.utc).isoformat()
        was_current = bool(row["is_current"])
        self.conn.execute(
            "UPDATE temp_accounts SET status = 'deleted', "
            "is_current = 0, deleted_at = ?, updated_at = ? "
            "WHERE user_id = ? AND id = ?",
            (now, now, user_id, account_id))
        self.conn.execute(
            "UPDATE temp_emails SET status = 'deleted' "
            "WHERE user_id = ? AND account_id = ? "
            "AND status = 'active'", (user_id, account_id))
        if was_current:
            nxt = self.conn.execute(
                "SELECT id FROM temp_accounts WHERE user_id = ? "
                "AND status != 'deleted' ORDER BY id LIMIT 1",
                (user_id,)).fetchone()
            if nxt is not None:
                self.conn.execute(
                    "UPDATE temp_accounts SET is_current = 1 "
                    "WHERE id = ?", (nxt["id"],))
        self._mirror_temp_session(user_id)
        self.conn.commit()
        return True

    def set_temp_account_credentials(self, account_id: int,
                                     enc_login_id: bytes,
                                     enc_login_password: bytes,
                                     ) -> None:
        self.conn.execute(
            "UPDATE temp_accounts SET enc_login_id = ?, "
            "enc_login_password = ?, updated_at = ? WHERE id = ?",
            (enc_login_id, enc_login_password,
             datetime.now(timezone.utc).isoformat(), account_id))
        self.conn.commit()

    def get_temp_session(self, user_id: int,
                         account_id: int | None = None,
                         ) -> sqlite3.Row | None:
        """Current account's session (or one account by id, incl.
        deleted for Admin credential fetch)."""
        if account_id is not None:
            return self.get_temp_account(user_id, account_id)
        return self.get_current_temp_account(user_id)

    def set_temp_session(self, user_id: int, enc_cookies: bytes,
                         csrf: str, status: str = "active",
                         account_id: int | None = None) -> int:
        """Save cookies/csrf for the current (or given) account,
        creating the first account when none exists. Returns
        the account id."""
        now = datetime.now(timezone.utc).isoformat()
        row = (self.get_temp_account(user_id, account_id)
               if account_id is not None
               else self.get_current_temp_account(user_id))
        if row is None:
            return self.create_temp_account(
                user_id, enc_cookies, csrf, status)
        self.conn.execute(
            "UPDATE temp_accounts SET enc_cookies = ?, csrf = ?, "
            "status = CASE WHEN status = 'deleted' THEN status "
            "ELSE ? END, updated_at = ? "
            "WHERE user_id = ? AND id = ?",
            (enc_cookies, csrf, status, now, user_id, row["id"]))
        self._mirror_temp_session(user_id)
        self.conn.commit()
        return row["id"]

    def set_temp_session_status(self, user_id: int, status: str,
                                account_id: int | None = None,
                                ) -> None:
        if account_id is not None:
            self.conn.execute(
                "UPDATE temp_accounts SET status = ?, "
                "updated_at = ? WHERE user_id = ? AND id = ? "
                "AND status != 'deleted'",
                (status, datetime.now(timezone.utc).isoformat(),
                 user_id, account_id))
        else:
            self.conn.execute(
                "UPDATE temp_accounts SET status = ?, "
                "updated_at = ? WHERE user_id = ? "
                "AND is_current = 1 AND status != 'deleted'",
                (status, datetime.now(timezone.utc).isoformat(),
                 user_id))
        self._mirror_temp_session(user_id)
        self.conn.commit()

    def delete_temp_session(self, user_id: int) -> None:
        # Legacy name: soft-delete the current account (Admin
        # keeps it); never hard-deletes account history.
        row = self.get_current_temp_account(user_id)
        if row is not None:
            self.delete_temp_account(user_id, row["id"])

    def list_active_temp_sessions(self) -> list[sqlite3.Row]:
        """Accounts to poll: every ACTIVE account (current or
        old) owning >=1 saved address, so mail to any of the
        user's accounts still arrives. instant_check rides
        along (default ON) so the poller needs no extra query."""
        return self.conn.execute(
            "SELECT a.user_id, a.id AS account_id, "
            "COALESCE(t.instant_check, 1) AS instant_check "
            "FROM temp_accounts a "
            "LEFT JOIN temp_settings t ON t.user_id = a.user_id "
            "WHERE a.status = 'active' "
            "AND EXISTS (SELECT 1 FROM temp_emails e "
            "            WHERE e.account_id = a.id "
            "            AND e.status = 'active')").fetchall()

    def get_temp_instant_check(self, user_id: int) -> bool:
        """True = check every second (the default for every
        user with no saved choice), False = 60s."""
        row = self.conn.execute(
            "SELECT instant_check FROM temp_settings "
            "WHERE user_id = ?", (user_id,)).fetchone()
        return True if row is None else bool(row["instant_check"])

    def set_temp_instant_check(self, user_id: int,
                               instant: bool) -> bool:
        self.conn.execute(
            "INSERT INTO temp_settings(user_id, instant_check, "
            "updated_at) VALUES(?, ?, ?) "
            "ON CONFLICT(user_id) DO UPDATE SET "
            "instant_check = excluded.instant_check, "
            "updated_at = excluded.updated_at",
            (user_id, 1 if instant else 0,
             datetime.now(timezone.utc).isoformat()))
        self.conn.commit()
        return instant

    def toggle_temp_instant_check(self, user_id: int) -> bool:
        return self.set_temp_instant_check(
            user_id, not self.get_temp_instant_check(user_id))

    # -- Bot Lock + one-time User Pass -----------------------------
    def get_bot_lock(self) -> bool:
        return self.get_meta("bot_lock") == "1"

    def set_bot_lock(self, on: bool) -> bool:
        self.set_meta("bot_lock", "1" if on else "0")
        return on

    def toggle_bot_lock(self) -> bool:
        return self.set_bot_lock(not self.get_bot_lock())

    def create_login_passcode(self, pass_hash: str) -> None:
        # No expiry: valid until used once. expires_at kept for
        # schema compatibility, set far in the future.
        now = time.time()
        self.conn.execute(
            "INSERT INTO login_passcodes(pass_hash, created_at, "
            "expires_at) VALUES(?, ?, ?)",
            (pass_hash, now, now + 100 * 365 * 24 * 60 * 60))
        self.conn.commit()

    def consume_login_passcode(self, pass_hash: str,
                               user_id: int) -> bool:
        """Atomically use one matching unused passcode (no expiry;
        once used it is consumed)."""
        now = time.time()
        cur = self.conn.execute(
            "UPDATE login_passcodes SET used_at = ?, used_by = ? "
            "WHERE id = (SELECT id FROM login_passcodes "
            "WHERE pass_hash = ? AND used_at IS NULL "
            "ORDER BY id LIMIT 1)",
            (now, user_id, pass_hash))
        self.conn.commit()
        return cur.rowcount > 0

    def is_login_unlocked(self, user_id: int) -> bool:
        return self.conn.execute(
            "SELECT 1 FROM login_gate_unlocked WHERE user_id = ?",
            (user_id,)).fetchone() is not None

    def set_login_unlocked(self, user_id: int) -> None:
        self.conn.execute(
            "INSERT INTO login_gate_unlocked(user_id, unlocked_at) "
            "VALUES(?, ?) ON CONFLICT(user_id) DO UPDATE SET "
            "unlocked_at = excluded.unlocked_at",
            (user_id, time.time()))
        self.conn.commit()

    def reset_login_unlock(self, user_id: int | None = None) -> int:
        """Lock again: one user, or all when user_id is None.
        Also invalidates unused passcodes so a reset user needs a
        fresh /genpass password. Returns users re-locked."""
        if user_id is None:
            cur = self.conn.execute(
                "DELETE FROM login_gate_unlocked")
            self.conn.execute(
                "DELETE FROM login_passcodes WHERE used_at IS NULL")
        else:
            cur = self.conn.execute(
                "DELETE FROM login_gate_unlocked WHERE user_id = ?",
                (user_id,))
        self.conn.commit()
        return cur.rowcount

    def login_gate_locked(self, user_id: int) -> bool:
        row = self.conn.execute(
            "SELECT locked_until FROM login_gate_attempts "
            "WHERE user_id = ?", (user_id,)).fetchone()
        return row is not None and row["locked_until"] > time.time()

    def login_gate_fail(self, user_id: int) -> bool:
        """Record a wrong attempt; True if now locked out."""
        row = self.conn.execute(
            "SELECT fails, locked_until FROM login_gate_attempts "
            "WHERE user_id = ?", (user_id,)).fetchone()
        fails = (row["fails"] if row else 0) + 1
        locked = (time.time() + LOGIN_PASS_LOCK_SECONDS
                  if fails >= LOGIN_PASS_MAX_ATTEMPTS else 0)
        self.conn.execute(
            "INSERT INTO login_gate_attempts(user_id, fails, "
            "locked_until) VALUES(?, ?, ?) "
            "ON CONFLICT(user_id) DO UPDATE SET "
            "fails = excluded.fails, "
            "locked_until = excluded.locked_until",
            (user_id, 0 if locked else fails, locked))
        self.conn.commit()
        return bool(locked)

    def login_gate_reset(self, user_id: int) -> None:
        self.conn.execute(
            "DELETE FROM login_gate_attempts WHERE user_id = ?",
            (user_id,))
        self.conn.commit()

    def _current_account_id(self, user_id: int) -> int:
        row = self.get_current_temp_account(user_id)
        return row["id"] if row is not None else 0

    def count_temp_emails(self, user_id: int,
                          account_id: int | None = None) -> int:
        # Default: current account only (menu / "N total").
        # No current account yet: count orphan addresses.
        if account_id is None:
            account_id = self._current_account_id(user_id)
            if account_id == 0:
                return self.conn.execute(
                    "SELECT COUNT(*) AS n FROM temp_emails "
                    "WHERE user_id = ? AND status = 'active'",
                    (user_id,)).fetchone()["n"]
        return self.conn.execute(
            "SELECT COUNT(*) AS n FROM temp_emails WHERE user_id = ? "
            "AND account_id = ? AND status = 'active'",
            (user_id, account_id)).fetchone()["n"]

    def add_temp_email(self, user_id: int, email_addr: str,
                       account_id: int | None = None) -> bool:
        # Re-adding a previously deleted address in the same
        # account reactivates its row (keeps history); an
        # already-active address there returns False.
        if account_id is None:
            account_id = self._current_account_id(user_id)
        now = datetime.now(timezone.utc).isoformat()
        cur = self.conn.execute(
            "INSERT INTO temp_emails(user_id, account_id, email, "
            "created_at, status) VALUES(?, ?, ?, ?, 'active') "
            "ON CONFLICT(user_id, account_id, email) DO UPDATE SET "
            "status = 'active', created_at = excluded.created_at "
            "WHERE temp_emails.status != 'active'",
            (user_id, account_id, email_addr.lower(), now))
        self.conn.commit()
        return cur.rowcount > 0

    def list_temp_emails(self, user_id: int,
                         account_id: int | None = None,
                         all_accounts: bool = False,
                         ) -> list[sqlite3.Row]:
        # Default: current account's addresses (My Emails).
        # all_accounts: every non-deleted account (mail push /
        # Combine backfill). No current account: orphans/all.
        if all_accounts:
            return self.conn.execute(
                "SELECT e.* FROM temp_emails e "
                "LEFT JOIN temp_accounts a ON a.id = e.account_id "
                "WHERE e.user_id = ? AND e.status = 'active' "
                "AND (a.id IS NULL OR a.status != 'deleted') "
                "ORDER BY e.created_at, e.id",
                (user_id,)).fetchall()
        if account_id is None:
            account_id = self._current_account_id(user_id)
            if account_id == 0:
                return self.conn.execute(
                    "SELECT * FROM temp_emails WHERE user_id = ? "
                    "AND status = 'active' "
                    "ORDER BY created_at, id", (user_id,)).fetchall()
        return self.conn.execute(
            "SELECT * FROM temp_emails WHERE user_id = ? "
            "AND account_id = ? AND status = 'active' "
            "ORDER BY created_at, id",
            (user_id, account_id)).fetchall()

    def get_temp_email(self, user_id: int,
                       email_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT e.* FROM temp_emails e "
            "LEFT JOIN temp_accounts a ON a.id = e.account_id "
            "WHERE e.user_id = ? AND e.id = ? "
            "AND e.status = 'active' "
            "AND (a.id IS NULL OR a.status != 'deleted')",
            (user_id, email_id)).fetchone()

    def delete_temp_email(self, user_id: int, email_id: int) -> bool:
        # Messages are kept (dedupe + OTP History); the inbox view
        # only shows mail for addresses that still exist.
        # Soft delete: row stays with status='deleted' so the admin
        # panel can show Deleted status; user views filter it out.
        cur = self.conn.execute(
            "UPDATE temp_emails SET status = 'deleted' "
            "WHERE user_id = ? AND id = ? AND status = 'active'",
            (user_id, email_id))
        self.conn.commit()
        return cur.rowcount > 0

    def delete_all_temp_emails(self, user_id: int,
                               account_id: int | None = None) -> int:
        if account_id is None:
            account_id = self._current_account_id(user_id)
        if account_id == 0:
            cur = self.conn.execute(
                "UPDATE temp_emails SET status = 'deleted' "
                "WHERE user_id = ? AND status = 'active'", (user_id,))
        else:
            cur = self.conn.execute(
                "UPDATE temp_emails SET status = 'deleted' "
                "WHERE user_id = ? AND account_id = ? "
                "AND status = 'active'", (user_id, account_id))
        self.conn.commit()
        return cur.rowcount

    def commit(self) -> None:
        self.conn.commit()

    def add_temp_message(self, user_id: int, email_addr: str,
                         kuku_num: str, kuku_key: str, sender: str,
                         subject: str, body: str, otp: str | None,
                         received_at: str,
                         notified: bool = False,
                         commit: bool = True,
                         account_id: int | None = None) -> int | None:
        """Insert one message; None if (user_id, kuku_num) exists.

        notified=False (default) means the push notification is
        still owed — e.g. the mail was first saved by an Inbox
        view. Baseline syncs pass notified=True for old mail."""
        if account_id is None:
            account_id = self._current_account_id(user_id)
        try:
            cur = self.conn.execute(
                "INSERT INTO temp_messages(user_id, account_id, "
                "email, kuku_num, kuku_key, sender, subject, body, "
                "otp, received_at, notified) "
                "VALUES(?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                (user_id, account_id, email_addr, kuku_num, kuku_key,
                 sender, subject, body, otp, received_at,
                 1 if notified else 0))
            if commit:
                self.conn.commit()
            return cur.lastrowid
        except sqlite3.IntegrityError:
            return None

    def get_temp_message(self, user_id: int,
                         message_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT * FROM temp_messages WHERE user_id = ? AND id = ?",
            (user_id, message_id)).fetchone()

    def get_temp_message_by_num(self, user_id: int,
                                kuku_num: str) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT * FROM temp_messages "
            "WHERE user_id = ? AND kuku_num = ?",
            (user_id, kuku_num)).fetchone()

    def get_temp_messages_by_nums(
            self, user_id: int,
            kuku_nums: list[str],
            account_id: int | None = None) -> dict[str, sqlite3.Row]:
        """{kuku_num: row} for many nums in ONE query. The 1s poll
        used to run one SELECT per inbox entry (up to 50 sync
        SQLite round trips on the event loop every second)."""
        if not kuku_nums:
            return {}
        marks = ",".join("?" * len(kuku_nums))
        if account_id is None:
            account_id = self._current_account_id(user_id)
        rows = self.conn.execute(
            f"SELECT * FROM temp_messages WHERE user_id = ? "
            f"AND account_id = ? AND kuku_num IN ({marks})",
            (user_id, account_id, *kuku_nums)).fetchall()
        return {row["kuku_num"]: row for row in rows}

    def mark_temp_message_notified(self, user_id: int,
                                   message_id: int) -> None:
        self.conn.execute(
            "UPDATE temp_messages SET notified = 1 "
            "WHERE user_id = ? AND id = ?", (user_id, message_id))
        self.conn.commit()

    def list_unnotified_temp_messages(
            self, user_id: int, limit: int = 50,
            account_id: int | None = None) -> list[sqlite3.Row]:
        if account_id is None:
            return self.conn.execute(
                "SELECT * FROM temp_messages WHERE user_id = ? "
                "AND notified = 0 ORDER BY id LIMIT ?",
                (user_id, limit)).fetchall()
        return self.conn.execute(
            "SELECT * FROM temp_messages WHERE user_id = ? "
            "AND account_id = ? AND notified = 0 "
            "ORDER BY id LIMIT ?",
            (user_id, account_id, limit)).fetchall()

    # List views never show the mail body (Read fetches it by
    # id), so list queries skip body/kuku_key: SELECT * pulled
    # up to 20 KB of body per row into every Inbox/History/PWA
    # refresh on the event loop.
    _TEMP_MESSAGE_LIST_COLUMNS = (
        "id, user_id, account_id, email, kuku_num, sender, "
        "subject, otp, received_at, notified")

    def list_temp_messages(self, user_id: int,
                           email: str | None = None,
                           limit: int = 20) -> list[sqlite3.Row]:
        cols = self._TEMP_MESSAGE_LIST_COLUMNS
        if email is not None:
            return self.conn.execute(
                f"SELECT {cols} FROM temp_messages "
                "WHERE user_id = ? "
                "AND email = ? COLLATE NOCASE ORDER BY id DESC LIMIT ?",
                (user_id, email, limit)).fetchall()
        cols_m = ", ".join(f"m.{c.strip()}"
                           for c in cols.split(","))
        return self.conn.execute(
            f"SELECT {cols_m} FROM temp_messages m "
            "WHERE m.user_id = ? AND "
            "EXISTS (SELECT 1 FROM temp_emails e "
            "LEFT JOIN temp_accounts a ON a.id = e.account_id "
            "WHERE e.user_id = m.user_id "
            "AND e.email = m.email COLLATE NOCASE "
            "AND e.status = 'active' "
            "AND (a.id IS NULL OR a.status != 'deleted')) "
            "ORDER BY m.id DESC LIMIT ?", (user_id, limit)).fetchall()

    def list_temp_otp_history(self, user_id: int,
                              limit: int = 20) -> list[sqlite3.Row]:
        return self.conn.execute(
            f"SELECT {self._TEMP_MESSAGE_LIST_COLUMNS} "
            "FROM temp_messages WHERE user_id = ? "
            "AND otp IS NOT NULL AND otp != '' "
            "ORDER BY id DESC LIMIT ?", (user_id, limit)).fetchall()

    def update_temp_message_body(self, user_id: int, message_id: int,
                                 body: str, otp: str | None) -> None:
        self.conn.execute(
            "UPDATE temp_messages SET body = ?, otp = ? "
            "WHERE user_id = ? AND id = ?",
            (body, otp, user_id, message_id))
        self.conn.commit()

    # -- Gmail Dot Generator (scoped to one Telegram user) ---------------
    def get_or_create_dot_original(self, user_id: int,
                                   original_email: str,
                                   base_local: str,
                                   domain: str) -> sqlite3.Row:
        self.conn.execute(
            "INSERT OR IGNORE INTO dot_originals(user_id, "
            "original_email, base_local, domain, created_at) "
            "VALUES(?, ?, ?, ?, ?)",
            (user_id, original_email, base_local, domain,
             datetime.now(timezone.utc).isoformat()))
        self.conn.commit()
        return self.conn.execute(
            "SELECT * FROM dot_originals WHERE user_id = ? "
            "AND base_local = ? AND domain = ?",
            (user_id, base_local, domain)).fetchone()

    def list_dot_originals(self, user_id: int) -> list[sqlite3.Row]:
        return self.conn.execute(
            "SELECT o.*, "
            "COUNT(v.id) AS total, "
            "COALESCE(SUM(v.used), 0) AS used_count "
            "FROM dot_originals o "
            "LEFT JOIN dot_variations v ON v.original_id = o.id "
            "WHERE o.user_id = ? GROUP BY o.id ORDER BY o.id",
            (user_id,)).fetchall()

    def get_dot_original(self, user_id: int,
                         original_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT * FROM dot_originals WHERE user_id = ? AND id = ?",
            (user_id, original_id)).fetchone()

    def count_dot_variations(self, user_id: int, original_id: int,
                             used: bool | None = None) -> int:
        if used is None:
            row = self.conn.execute(
                "SELECT COUNT(*) AS n FROM dot_variations "
                "WHERE user_id = ? AND original_id = ?",
                (user_id, original_id)).fetchone()
        else:
            row = self.conn.execute(
                "SELECT COUNT(*) AS n FROM dot_variations "
                "WHERE user_id = ? AND original_id = ? AND used = ?",
                (user_id, original_id, 1 if used else 0)).fetchone()
        return row["n"]

    def add_dot_variations(self, user_id: int, original_id: int,
                           emails: list[str],
                           start_seq: int) -> int:
        now = datetime.now(timezone.utc).isoformat()
        added = 0
        for i, email_addr in enumerate(emails):
            cur = self.conn.execute(
                "INSERT OR IGNORE INTO dot_variations(user_id, "
                "original_id, email, seq, used, created_at) "
                "VALUES(?, ?, ?, ?, 0, ?)",
                (user_id, original_id, email_addr,
                 start_seq + i + 1, now))
            added += cur.rowcount
        self.conn.commit()
        return added

    def list_dot_variations(self, user_id: int, original_id: int,
                            used: bool, offset: int,
                            limit: int) -> list[sqlite3.Row]:
        order = ("COALESCE(copied_at, created_at), seq" if used
                 else "seq")
        return self.conn.execute(
            "SELECT * FROM dot_variations WHERE user_id = ? "
            "AND original_id = ? AND used = ? "
            f"ORDER BY {order} LIMIT ? OFFSET ?",
            (user_id, original_id, 1 if used else 0,
             limit, offset)).fetchall()

    def get_dot_variation(self, user_id: int,
                          variation_id: int) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT * FROM dot_variations WHERE user_id = ? AND id = ?",
            (user_id, variation_id)).fetchone()

    def set_dot_variation_used(self, user_id: int, variation_id: int,
                               used: bool) -> sqlite3.Row | None:
        copied_at = None
        if used:
            # Strictly increasing timestamp: the Used list must be
            # in exact copy order (Copy 3 then Copy 7 -> 1st, 2nd),
            # even for rapid taps within the same microsecond.
            now = datetime.now(timezone.utc)
            row = self.conn.execute(
                "SELECT MAX(copied_at) AS m FROM dot_variations "
                "WHERE user_id = ?", (user_id,)).fetchone()
            if row and row["m"]:
                try:
                    last = datetime.fromisoformat(row["m"])
                    if last >= now:
                        now = last + timedelta(microseconds=1)
                except ValueError:
                    pass
            copied_at = now.isoformat()
        self.conn.execute(
            "UPDATE dot_variations SET used = ?, copied_at = ?, "
            "otp_confirmed = ? WHERE user_id = ? AND id = ?",
            (1 if used else 0, copied_at,
             0 if used else 1, user_id, variation_id))
        self.conn.commit()
        return self.get_dot_variation(user_id, variation_id)

    def confirm_dot_variation_otp(self, user_id: int,
                                  recipient: str) -> bool:
        """A Gmail OTP arrived To a dot variation: mark it Used
        permanently (otp_confirmed, so the 10-minute revert never
        touches it). Works whether the variation was pending
        (copied via Copy N, waiting for its OTP) or still Unused,
        and however late the OTP arrives."""
        if not recipient:
            return False
        cur = self.conn.execute(
            "UPDATE dot_variations SET used = 1, otp_confirmed = 1, "
            "copied_at = COALESCE(copied_at, ?) "
            "WHERE user_id = ? AND email = ? COLLATE NOCASE "
            "AND NOT (used = 1 AND otp_confirmed = 1)",
            (datetime.now(timezone.utc).isoformat(),
             user_id, recipient.strip()))
        self.conn.commit()
        if cur.rowcount > 0:
            return True
        # Already Used+confirmed (repeat OTP): still a match.
        row = self.conn.execute(
            "SELECT 1 FROM dot_variations WHERE user_id = ? "
            "AND email = ? COLLATE NOCASE AND used = 1",
            (user_id, recipient.strip())).fetchone()
        return row is not None

    def record_gmail_otp(self, user_id: int, source_email: str,
                         recipient: str, sender: str, subject: str,
                         code: str, gmail_uid=None,
                         received_at: str | None = None) -> None:
        """Save one forwarded Gmail code against the exact
        recipient (dot) address, so Dot Generator -> that Gmail
        -> Inbox can show which dot mail got which code."""
        recipient = (recipient or source_email or "").strip()
        if not recipient or not code:
            return
        original_id = None
        row = self.conn.execute(
            "SELECT original_id FROM dot_variations "
            "WHERE user_id = ? AND email = ? COLLATE NOCASE",
            (user_id, recipient)).fetchone()
        if row is not None:
            original_id = row["original_id"]
        else:
            parsed = normalize_dot_gmail(recipient)
            if parsed is not None:
                _orig, base, domain = parsed
                row = self.conn.execute(
                    "SELECT id FROM dot_originals WHERE user_id = ? "
                    "AND base_local = ? AND domain = ?",
                    (user_id, base, domain)).fetchone()
                if row is not None:
                    original_id = row["id"]
        self.conn.execute(
            "INSERT OR IGNORE INTO gmail_otp_history(user_id, "
            "source_email, recipient, sender, subject, code, "
            "gmail_uid, original_id, received_at) "
            "VALUES(?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (user_id, source_email, recipient, sender, subject,
             code, gmail_uid, original_id,
             received_at or datetime.now(timezone.utc).isoformat()))
        # Keep only the newest 200 codes per user.
        self.conn.execute(
            "DELETE FROM gmail_otp_history WHERE user_id = ? AND id "
            "NOT IN (SELECT id FROM gmail_otp_history "
            "WHERE user_id = ? ORDER BY id DESC LIMIT 200)",
            (user_id, user_id))
        self.conn.commit()

    def list_gmail_otp_history(self, user_id: int,
                               limit: int = 30) -> list[sqlite3.Row]:
        """All forwarded Gmail codes for this user, newest first
        (the app Inbox merges these with Temporary Email codes)."""
        return self.conn.execute(
            "SELECT * FROM gmail_otp_history WHERE user_id = ? "
            "ORDER BY id DESC LIMIT ?", (user_id, limit)).fetchall()

    def list_dot_inbox(self, user_id: int, original_id: int,
                       offset: int = 0,
                       limit: int = 10) -> list[sqlite3.Row]:
        """Codes received To this original's dot variations (or
        the original address itself), newest first."""
        return self.conn.execute(
            "SELECT h.* FROM gmail_otp_history h "
            "WHERE h.user_id = ? AND (h.original_id = ? OR "
            "EXISTS (SELECT 1 FROM dot_variations v "
            "WHERE v.original_id = ? AND v.user_id = h.user_id "
            "AND v.email = h.recipient COLLATE NOCASE) OR "
            "h.recipient = (SELECT original_email FROM dot_originals "
            "WHERE id = ? AND user_id = ?) COLLATE NOCASE) "
            "ORDER BY h.id DESC LIMIT ? OFFSET ?",
            (user_id, original_id, original_id, original_id,
             user_id, limit, offset)).fetchall()

    def count_dot_inbox(self, user_id: int, original_id: int) -> int:
        row = self.conn.execute(
            "SELECT COUNT(*) AS n FROM gmail_otp_history h "
            "WHERE h.user_id = ? AND (h.original_id = ? OR "
            "EXISTS (SELECT 1 FROM dot_variations v "
            "WHERE v.original_id = ? AND v.user_id = h.user_id "
            "AND v.email = h.recipient COLLATE NOCASE) OR "
            "h.recipient = (SELECT original_email FROM dot_originals "
            "WHERE id = ? AND user_id = ?) COLLATE NOCASE)",
            (user_id, original_id, original_id, original_id,
             user_id)).fetchone()
        return row["n"]

    def revert_expired_dot_variations(self) -> int:
        """Copied >10 min ago with no OTP To that variation:
        back to Unused. Returns how many reverted."""
        cutoff = (datetime.now(timezone.utc)
                  - timedelta(seconds=DOT_OTP_WAIT_SECONDS)).isoformat()
        cur = self.conn.execute(
            "UPDATE dot_variations SET used = 0, copied_at = NULL, "
            "otp_confirmed = 1 WHERE used = 1 "
            "AND otp_confirmed = 0 AND copied_at IS NOT NULL "
            "AND copied_at < ?", (cutoff,))
        self.conn.commit()
        return cur.rowcount

    def stats(self) -> dict:
        today = datetime.now(timezone.utc).date().isoformat()
        return {
            "users": len(self.all_user_ids()),
            "accounts": self.conn.execute(
                "SELECT COUNT(*) AS n FROM accounts WHERE user_id IS NOT NULL"
            ).fetchone()["n"],
            "added_today": self.conn.execute(
                "SELECT COUNT(*) AS n FROM accounts WHERE created_at LIKE ?",
                (today + "%",),
            ).fetchone()["n"],
        }


# --------------------------------------------------------------------------
# Bot state
# --------------------------------------------------------------------------

class BotState:
    """Database + encryption key (derived once at startup) + refresh tasks."""

    def __init__(self, db: Database, fernet: Fernet):
        self.db = db
        self.fernet = fernet
        # Telegram Application, set in post_init: lets web/PWA
        # actions (e.g. Refresh Inbox) push an OTP to Telegram
        # immediately instead of leaving it for the next poll.
        self.app = None
        self.otp_tasks: dict[int, asyncio.Task] = {}  # chat_id -> refresh task
        self.code_views: dict[int, int] = {}  # chat_id -> active code message_id
        self.delete_tasks: dict[tuple[int, int], asyncio.Task] = {}
        # user_id -> (kind, data, expiry_monotonic); kind is
        # 'rename' (data=account id), 'search' or 'broadcast'.
        self.pending: dict[int, tuple[str, object, float]] = {}
        # (user_id, email_lower) -> monotonic retry time, per Gmail
        self.gmail_retry_after: dict[tuple[int, str], float] = {}
        # (user_id, email_lower) -> monotonic time of last recorded
        # auth failure (IDLE+poll both failing must count once)
        self.gmail_auth_fail_at: dict[tuple[int, str], float] = {}
        # user_id -> message_ids of the LAST Authenticator code
        # view, oldest first; only the latest 1 is kept,
        # permanently (no timer) until the next Authenticator
        # code view replaces it.
        self.authenticator_messages: dict[int, list[int]] = {}
        # Back-compat alias: otp_messages = Authenticator slot.
        self.otp_messages = self.authenticator_messages
        # user_id -> message_ids of the LAST email OTP (Gmail
        # code or Temporary Email OTP — one email-OTP slot,
        # SEPARATE from Authenticator: an email OTP never
        # deletes the Authenticator code and vice versa).
        self.email_otp_messages: dict[int, list[int]] = {}
        self.gmail_code_messages = self.email_otp_messages
        self.temp_otp_messages = self.email_otp_messages
        # user_id -> message_ids of the LAST plain email/mail
        # notification (no OTP in it): permanent latest-1, its
        # own category, replaced only by the next plain mail.
        self.mail_messages: dict[int, list[int]] = {}
        # user_id -> (chat_id, message_id) of menu/welcome messages,
        # oldest first; only the latest 1 is kept visible.
        self.menu_messages: dict[int, list[tuple[int, int]]] = {}
        # user_id -> (chat_id, message_id) of the welcome message
        # carrying the persistent bottom reply keyboard. Kept in
        # its OWN latest-1 slot: a menu/prompt screen must never
        # delete it, or the bottom keyboard disappears with it
        # (user report: after Gmail connect no menu, /start needed).
        self.welcome_messages: dict[int, list[tuple[int, int]]] = {}
        # (user_id, email_lower) -> lock serialising IDLE/poll batches
        self.gmail_locks: dict[tuple[int, str], asyncio.Lock] = {}
        # user_id -> lock serialising Dot Generator taps: with
        # concurrent updates, rapid Copy taps raced their list
        # edits and a stale edit could land last, showing the
        # copied variation back in Unused (Copy 8/10 "not working").
        self.dot_locks: dict[int, asyncio.Lock] = {}
        # user_id -> lock serialising welcome (Home//start):
        # rapid taps must not race two welcome sends past each
        # other and pile duplicate welcomes in the chat.
        self.main_menu_locks: dict[int, asyncio.Lock] = {}
        # Temporary Email: per-ACCOUNT locks/backoff, keyed
        # (user_id, account_id); account_id 0 is the per-user
        # menu/admin lock. One slow account (or a menu action
        # on the current account) must never stall the 1s poll
        # of the user's other accounts — with a single per-user
        # lock, N accounts polled N times slower.
        self.temp_locks: dict[tuple[int, int], asyncio.Lock] = {}
        self.temp_retry_after: dict[tuple[int, int], float] = {}
        self.temp_failures: dict[tuple[int, int], int] = {}
        # Authenticator secrets decrypted once per ciphertext:
        # the all-codes view + 5s refresh used to Fernet-decrypt
        # every account on the event loop every refresh.
        self._decrypt_cache: dict[bytes, str] = {}
        # Fire-and-forget bookkeeping tasks (kept referenced so
        # they cannot be GC'd mid-run).
        self.background_tasks: set[asyncio.Task] = set()
        # (user_id, temp_message_id) currently being pushed outside
        # the per-user lock, so the next 1s poll cannot push the
        # same owed mail a second time while Telegram is sending.
        self.temp_notifying: set[tuple[int, int]] = set()
        # user_id -> (monotonic, first_name, username) of the last
        # touch_user DB write, throttled in track_user.
        self.touch_cache: dict[int, tuple] = {}
        # user_id -> monotonic time of the last Combined ACC
        # backfill. Backfill re-tracks every old email/message
        # (a commit per row); running it on every Combined tab
        # open / backup stalled the event loop — and the OTP
        # pollers sharing it — for seconds. New emails/accounts
        # are tracked when they are created, so backfill only
        # needs to pick up pre-Combine data occasionally.
        self.combine_backfill_at: dict[int, float] = {}

    def set_pending(self, uid: int, kind: str, data=None) -> None:
        self.pending[uid] = (kind, data, time.monotonic() + PENDING_TTL_SECONDS)

    def get_pending(self, uid: int) -> tuple[str, object] | None:
        entry = self.pending.get(uid)
        if entry is None:
            return None
        kind, data, expiry = entry
        if time.monotonic() > expiry:
            self.pending.pop(uid, None)
            return None
        return kind, data

    def clear_pending(self, uid: int) -> None:
        self.pending.pop(uid, None)

    def decrypt(self, secret_enc: bytes) -> str | None:
        try:
            return self.fernet.decrypt(secret_enc).decode("utf-8")
        except InvalidToken:
            return None

    def decrypt_cached(self, secret_enc: bytes) -> str | None:
        """decrypt() with a per-ciphertext cache, for Authenticator
        secrets shown/refreshed repeatedly. App Passwords, cookies
        and Login ID/Password keep using plain decrypt()."""
        key = bytes(secret_enc)
        hit = self._decrypt_cache.get(key)
        if hit is not None:
            return hit
        value = self.decrypt(key)
        if value is not None:
            if len(self._decrypt_cache) > 10000:
                self._decrypt_cache.clear()
            self._decrypt_cache[key] = value
        return value

    def spawn_background(self, coro) -> asyncio.Task:
        """Run bookkeeping after the user already has their code,
        so DB/history/Combined-ACC writes never sit between an
        arriving OTP and the next one."""
        task = asyncio.create_task(coro)
        self.background_tasks.add(task)
        task.add_done_callback(self.background_tasks.discard)
        return task

    def find_by_secret(self, user_id: int, secret: str) -> str | None:
        """Name of the existing account holding this exact secret, if any."""
        for row in self.db.all_accounts(user_id):
            if self.decrypt_cached(row["secret_enc"]) == secret:
                return row["name"]
        return None

    def unique_name(self, user_id: int, desired: str) -> str:
        """desired, or desired 2 / desired 3 ... if the name is taken."""
        if self.db.get_account(user_id, desired) is None:
            return desired
        for n in range(2, 1000):
            candidate = f"{desired} {n}"[:MAX_NAME_LENGTH]
            if self.db.get_account(user_id, candidate) is None:
                return candidate
        return desired  # practically unreachable

    def auto_name(self, user_id: int) -> str:
        """Next free 'Account N' name."""
        n = 1
        while self.db.get_account(user_id, f"Account {n}") is not None:
            n += 1
        return f"Account {n}"

    # -- Combine: email + Authenticator together by Project --------------
    def track_email_used(self, user_id: int, email: str | None,
                         source: str = "",
                         project: str | None = None) -> None:
        """Remember an email the user copied/used (Temporary Email,
        Dot Generator or Gmail), with its Project when mail from
        that Project arrives to it. If a matching Authenticator
        account already exists, combine them right away."""
        email = extract_email(email or "") or (email or "").strip().lower()
        if "@" not in email:
            return
        try:
            self.db.track_combine_email(user_id, email, source, project)
            self._combine_link_existing_accounts(user_id, email, project)
        except Exception:
            log.exception("Combine email tracking failed")

    def _combine_link_existing_accounts(self, user_id: int, email: str,
                                        project: str | None) -> None:
        email_key = combine_email_key(email)
        local_key = re.sub(r"[^a-z0-9]+", "",
                           email.split("@", 1)[0].lower())
        project_key = combine_project_key(project)
        for row in self.db.all_accounts(user_id):
            if self.db.combine_link_for_account(user_id, row["id"]):
                continue
            name = row["name"] or ""
            name_email = extract_email(name)
            name_key = combine_project_key(name)
            matched = bool(
                (name_email
                 and combine_email_key(name_email) == email_key)
                or (local_key and len(local_key) >= 4
                    and name_key == local_key)
                or (project_key and name_key == project_key))
            if not matched:
                continue
            link_project = (clean_project_name(project)
                            or clean_project_name(
                                name.split("(", 1)[0]) or "Other")
            # Project-only match: one email per Project/account —
            # do not steal an email already combined in this Project.
            entries = self.db.list_combine_entries(
                user_id, combine_project_hash(link_project))
            if any(e["email_key"] == email_key for e in entries):
                continue
            self.db.upsert_combine_link(
                user_id, link_project, email, row["id"], name)
            return

    def link_account_combine(self, user_id: int, account_name: str,
                             issuer: str | None = None,
                             label: str | None = None) -> None:
        """Authenticator just added: if its email/name matches an
        email copied/used earlier (or its Project matches mail
        that arrived to a tracked email), save email +
        Authenticator together under the Project."""
        try:
            row = self.db.get_account(user_id, account_name)
            if row is None:
                return
            email = (extract_email(label or "")
                     or extract_email(account_name))
            project = clean_project_name(issuer)
            if not project:
                for text in (label or "", account_name):
                    if "(" in text:
                        project = clean_project_name(
                            text.split("(", 1)[0])
                    elif ":" in text and extract_email(
                            text.split(":", 1)[1]):
                        project = clean_project_name(
                            text.split(":", 1)[0])
                    if project:
                        break
            tracked = self.db.list_combine_emails(user_id)
            if email:
                key = combine_email_key(email)
                hit = next((r for r in tracked
                            if r["email_key"] == key), None)
                if hit is not None:
                    email = hit["email"]
                    project = project or clean_project_name(
                        hit["project"])
                self.db.track_combine_email(
                    user_id, email, "authenticator", project)
            if not email:
                # Name/username match: label "salauddinxz" against
                # a tracked salauddinxz@... address.
                token = re.sub(r"[^a-z0-9]+", "",
                               (label or account_name).lower())
                if len(token) >= 4:
                    hit = next(
                        (r for r in tracked
                         if re.sub(r"[^a-z0-9]+", "",
                                   r["email"].split("@", 1)[0]
                                   .lower()) == token), None)
                    if hit is not None:
                        email = hit["email"]
                        project = project or clean_project_name(
                            hit["project"])
            if not email and project:
                # Project match: latest tracked email that got mail
                # from this Project and is not combined yet.
                pkey = combine_project_key(project)
                entries = self.db.list_combine_entries(
                    user_id, combine_project_hash(project))
                used_keys = {e["email_key"] for e in entries}
                hit = next((r for r in tracked
                            if r["project_key"] == pkey
                            and r["email_key"] not in used_keys),
                           None)
                if hit is not None:
                    email = hit["email"]
            if not email:
                return
            if not project:
                # Account name itself is the Project (e.g. "LBank"),
                # unless the name is just the email/username.
                candidate = clean_project_name(
                    account_name.split("(", 1)[0])
                if candidate and not extract_email(candidate) and \
                        combine_project_key(candidate) != re.sub(
                            r"[^a-z0-9]+", "",
                            email.split("@", 1)[0].lower()):
                    project = candidate
            self.db.upsert_combine_link(
                user_id, project or "Other", email,
                row["id"], row["name"])
        except Exception:
            log.exception("Combine account linking failed")

    def combine_backfill(self, user_id: int,
                         force: bool = False) -> None:
        """Pick up emails/accounts from before Combine existed:
        temp addresses, used dot variations, connected Gmails,
        mail history (Project from sender) and Authenticator
        account names.

        Throttled to once a minute per user: this re-tracks
        hundreds of rows with a commit each, and the PWA
        Combined tab / backup called it on every open, which
        blocked the shared event loop and made email codes
        arrive late. Anything created after Combine existed is
        tracked at creation time, so nothing is lost."""
        now = time.monotonic()
        if not force and now - self.combine_backfill_at.get(
                user_id, 0.0) < 60:
            return
        self.combine_backfill_at[user_id] = now
        try:
            for row in self.db.list_temp_emails(
                    user_id, all_accounts=True):
                self.db.track_combine_email(
                    user_id, row["email"], "temp")
            for row in self.db.list_user_gmails(user_id):
                self.db.track_combine_email(
                    user_id, row["email"], "gmail")
            for orig in self.db.list_dot_originals(user_id):
                self.db.track_combine_email(
                    user_id, orig["original_email"], "gmail")
                for var in self.db.list_dot_variations(
                        user_id, orig["id"], used=True, offset=0, limit=1000):
                    self.db.track_combine_email(
                        user_id, var["email"], "dot")
            for row in self.db.list_temp_messages(user_id, limit=200):
                if row["email"]:
                    self.db.track_combine_email(
                        user_id, row["email"], "temp",
                        project_from_mail(row["sender"],
                                          row["subject"]))
            history = self.db.conn.execute(
                "SELECT recipient, sender, subject FROM "
                "gmail_otp_history WHERE user_id = ? "
                "ORDER BY id DESC LIMIT 200", (user_id,)).fetchall()
            for row in history:
                if row["recipient"]:
                    self.db.track_combine_email(
                        user_id, row["recipient"], "gmail",
                        project_from_mail(row["sender"],
                                          row["subject"]))
            for row in self.db.all_accounts(user_id):
                if not self.db.combine_link_for_account(
                        user_id, row["id"]):
                    self.link_account_combine(user_id, row["name"])
        except Exception:
            log.exception("Combine backfill failed")

    def add_named_secret(self, user_id: int, desired_name: str,
                         secret: str) -> str:
        """Add an already-validated secret under a desired name.
        Returns 'added', 'duplicate' or 'limit'."""
        if self.find_by_secret(user_id, secret) is not None:
            return "duplicate"
        if self.db.count_accounts(user_id) >= MAX_ACCOUNTS_PER_USER:
            return "limit"
        name = self.unique_name(user_id, desired_name[:MAX_NAME_LENGTH])
        encrypted = self.fernet.encrypt(secret.encode("utf-8"))
        if not self.db.add_account(user_id, name, encrypted):
            name = self.auto_name(user_id)
            if not self.db.add_account(user_id, name, encrypted):
                return "duplicate"
        self.link_account_combine(user_id, name,
                                  label=desired_name)
        return "added"

    def add_secret(self, user_id: int, raw: str) -> tuple[str, str | None, str | None]:
        """
        Auto-add a secret sent as plain text.
        Returns (status, account_name, secret); status is one of
        'added', 'duplicate', 'invalid', 'limit'. The secret is returned
        so the caller can show the code without re-reading/decrypting.
        """
        secret = normalize_secret(raw)
        if secret is None:
            return "invalid", None, None
        existing = self.find_by_secret(user_id, secret)
        if existing is not None:
            return "duplicate", existing, secret
        if self.db.count_accounts(user_id) >= MAX_ACCOUNTS_PER_USER:
            return "limit", None, None
        desired = otpauth_name(raw)
        name = (self.unique_name(user_id, desired) if desired
                else self.auto_name(user_id))
        encrypted = self.fernet.encrypt(secret.encode("utf-8"))
        if not self.db.add_account(user_id, name, encrypted):
            # Name raced/taken: fall back to an auto name.
            name = self.auto_name(user_id)
            if not self.db.add_account(user_id, name, encrypted):
                return "invalid", None, None
        issuer, label = otpauth_parts(raw)
        self.link_account_combine(user_id, name, issuer=issuer,
                                  label=label)
        return "added", name, secret


def init_state() -> BotState:
    """Open the DB and derive the encryption key from ENCRYPTION_KEY."""
    db = Database(DB_PATH, owner_id=OWNER_ID)
    if db.get_meta("salt") is None:
        salt = os.urandom(16)
        fernet = derive_fernet(ENCRYPTION_KEY, salt)
        db.set_meta("salt", base64.b64encode(salt).decode())
        db.set_meta(
            "verifier", base64.b64encode(fernet.encrypt(b"ok")).decode()
        )
        log.info("New database initialized at %s", DB_PATH)
        return BotState(db, fernet)
    salt = base64.b64decode(db.get_meta("salt"))
    fernet = derive_fernet(ENCRYPTION_KEY, salt)
    verifier = db.get_meta("verifier")
    if verifier is not None:
        try:
            ok = fernet.decrypt(base64.b64decode(verifier)) == b"ok"
        except InvalidToken:
            ok = False
        if not ok:
            log.error(
                "ENCRYPTION_KEY does not match this database. Previously "
                "saved secrets will be unreadable. Restore the original "
                "ENCRYPTION_KEY, or delete the database to start fresh."
            )
    return BotState(db, fernet)


# --------------------------------------------------------------------------
# Access control helpers
# --------------------------------------------------------------------------

def user_id(update: Update) -> int:
    """Telegram ID of the requesting user; all data is scoped to it."""
    return update.effective_user.id


def state(context: ContextTypes.DEFAULT_TYPE) -> BotState:
    return context.application.bot_data["state"]


def is_owner(uid: int) -> bool:
    return OWNER_ID is not None and uid == OWNER_ID


async def track_user(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Remember every user who interacts (for /stats, /users and
    /broadcast). Registered in handler group -1 so it runs first."""
    if update.effective_user is not None:
        try:
            user = update.effective_user
            st = state(context)
            now = time.monotonic()
            cached = st.touch_cache.get(user.id)
            # A DB commit on EVERY update (every tap) stalls the
            # handler behind it; last_seen only needs minute
            # accuracy. Write at most once a minute per user, and
            # immediately when their name/username changes.
            if cached is not None and now - cached[0] < 60 \
                    and cached[1] == user.first_name \
                    and cached[2] == user.username:
                return
            st.touch_cache[user.id] = (now, user.first_name,
                                       user.username)
            st.db.touch_user(user.id, first_name=user.first_name,
                             username=user.username)
        except Exception:
            log.exception("touch_user failed")


def send_typing(update: Update, context) -> None:
    """Show 'typing…' immediately so the user sees the bot is working.
    Fire-and-forget: never delays the real work."""
    msg = update.effective_message
    if msg is None:
        return

    async def _typing() -> None:
        try:
            await context.bot.send_chat_action(
                chat_id=msg.chat_id, action=ChatAction.TYPING)
        except TelegramError:
            pass

    asyncio.create_task(_typing())


async def delete_message_quietly(update: Update, context) -> None:
    msg = update.effective_message
    if msg is None:
        return
    try:
        await context.bot.delete_message(chat_id=msg.chat_id, message_id=msg.message_id)
    except Exception:
        pass  # Telegram refused / already deleted; never crash over cleanup


def delete_message_in_background(update: Update, context) -> None:
    """Delete the triggering message without making the user wait
    for that extra Telegram round-trip after the reply is sent."""
    asyncio.create_task(delete_message_quietly(update, context))


def answer_callback_in_background(query, text: str | None = None) -> None:
    """Answer a callback tap without delaying the actual menu
    edit/send behind that round-trip."""
    async def _answer() -> None:
        try:
            await query.answer(text)
        except Exception:
            pass
    asyncio.create_task(_answer())


def delete_trigger_after(handler):
    """Run a handler, then delete the user's own message that
    triggered it (command or reply-keyboard tap) so the chat stays
    clean like the bot's auto-deleting messages. Deletion happens
    after handling, so replies are sent first; if Telegram refuses
    the delete it is ignored silently."""
    @functools.wraps(handler)
    async def wrapped(update: Update, context):
        try:
            return await handler(update, context)
        finally:
            delete_message_in_background(update, context)
    return wrapped


async def on_unknown_command(update: Update,
                             context: ContextTypes.DEFAULT_TYPE):
    """Unknown /command: no reply, just clean up the message
    (wrapped with delete_trigger_after at registration)."""
    return None


# --------------------------------------------------------------------------
# Retention: latest-1 PERMANENT (no timer) per category — last
# Authenticator code, last email OTP (Gmail/Temporary Email,
# separate slot: neither deletes the other), last plain
# email/mail notification, last option/menu/prompt.
# A newer message in the same category deletes the previous one
# immediately; categories never evict each other. Sensitive
# screens/files (Login ID/Password, App Password/User Pass,
# backup, export QR) and every other bot message still
# auto-delete after 2 minutes. The /start welcome has no timed
# auto-delete and keeps its own latest-1 slot. When a sensitive
# menu screen expires, the welcome is re-sent carrying the
# persistent bottom reply keyboard.
# Refresh loops stop when their
# message is deleted, when
# accounts are deleted, or when a new code view opens in the chat.
# --------------------------------------------------------------------------

async def _auto_delete(context, chat_id: int, message_id: int,
                       delay: float) -> None:
    st = state(context)
    try:
        await asyncio.sleep(delay)
    except asyncio.CancelledError:
        return
    # If this is the active code view, stop its refresh loop first.
    if st.code_views.get(chat_id) == message_id:
        st.code_views.pop(chat_id, None)
        task = st.otp_tasks.pop(chat_id, None)
        if task is not None:
            task.cancel()
    # Was this a tracked menu/option/prompt message? If it
    # idle-expires, the welcome + persistent bottom reply keyboard
    # is re-sent below so the bottom menu line never disappears.
    menu_uid = next(
        (uid for uid, tracked in st.menu_messages.items()
         if (chat_id, message_id) in tracked), None)
    deleted = False
    try:
        await context.bot.delete_message(chat_id=chat_id,
                                         message_id=message_id)
        deleted = True
    except TelegramError:
        pass  # already deleted; fine
    finally:
        if st.delete_tasks.get((chat_id, message_id)) is asyncio.current_task():
            st.delete_tasks.pop((chat_id, message_id), None)
        # If it was a tracked OTP/mail message, forget it.
        for slot, tracked_by_user in (
                ("authotp", st.authenticator_messages),
                ("emailotp", st.email_otp_messages),
                ("mail", st.mail_messages)):
            tracked = tracked_by_user.get(chat_id)
            if tracked and message_id in tracked:
                tracked.remove(message_id)
                if not tracked:
                    tracked_by_user.pop(chat_id, None)
            _forget_persisted_menu_message(
                context, chat_id, (chat_id, message_id), slot)
        # Same for a tracked menu/welcome message (keyed by user,
        # whose chat may differ from the user ID).
        for tracked_uid, tracked in list(st.menu_messages.items()):
            if (chat_id, message_id) in tracked:
                tracked.remove((chat_id, message_id))
                if not tracked:
                    st.menu_messages.pop(tracked_uid, None)
    if deleted and menu_uid is not None and delay > 0:
        # Menu idle-expired: bring back the welcome carrying the
        # persistent bottom reply keyboard (no timed delete on
        # the welcome; latest-1 menu retention still applies).
        try:
            sent = await context.bot.send_message(
                chat_id=chat_id, text=HELP_TEXT,
                parse_mode=ParseMode.HTML,
                reply_markup=main_reply_keyboard(menu_uid))
        except TelegramError:
            pass
        else:
            await track_menu_message(
                context, menu_uid, sent.chat_id, sent.message_id,
                welcome=True)


def cancel_scheduled_delete(context, chat_id: int,
                            message_id: int) -> None:
    """Cancel any pending auto-delete (message became permanent,
    e.g. a sensitive screen edited into a menu/OTP screen)."""
    task = state(context).delete_tasks.pop((chat_id, message_id), None)
    if task is not None:
        task.cancel()


def schedule_delete(context, chat_id: int, message_id: int,
                    delay: float = MESSAGE_TTL_SECONDS) -> None:
    """(Re)schedule auto-deletion of one bot message.
    delay=None means permanent: cancel any pending delete."""
    if delay is None:
        cancel_scheduled_delete(context, chat_id, message_id)
        return
    st = state(context)
    key = (chat_id, message_id)
    old = st.delete_tasks.pop(key, None)
    if old is not None:
        old.cancel()
    st.delete_tasks[key] = asyncio.create_task(
        _auto_delete(context, chat_id, message_id, delay))


OTP_MESSAGES_KEPT = 1
MAIL_MESSAGES_KEPT = 1
GMAIL_CODE_MESSAGES_KEPT = OTP_MESSAGES_KEPT
TEMP_OTP_MESSAGES_KEPT = OTP_MESSAGES_KEPT
MENU_MESSAGES_KEPT = 1


async def _delete_quietly(context, chat_id: int,
                          message_id: int) -> None:
    try:
        await context.bot.delete_message(chat_id=chat_id,
                                         message_id=message_id)
    except Exception:
        pass  # already gone / refused; cleanup only


def _track_latest_now(context, tracked_by_user: dict,
                      user_id: int, message_id: int,
                      kept: int, slot: str | None = None) -> None:
    """Keep only the latest `kept` tracked messages per user,
    permanently (no timer): when a newer one in the same
    category arrives, the previous one is deleted immediately.
    The slot is persisted in the DB (like menu/welcome) so a
    restart/redeploy cannot orphan the previous OTP/mail and
    pile a second one under it. Evicting an Authenticator code
    view also stops its refresh loop."""
    if user_id is None or message_id is None:
        return
    st = state(context)
    tracked = tracked_by_user.setdefault(user_id, [])
    if slot is not None:
        persisted = _persisted_menu_message(context, user_id, slot)
        if persisted is not None and persisted[1] not in tracked:
            tracked.insert(0, persisted[1])
    if message_id in tracked:
        tracked.remove(message_id)
    tracked.append(message_id)
    while len(tracked) > kept:
        oldest = tracked.pop(0)
        cancel_scheduled_delete(context, user_id, oldest)
        if st.code_views.get(user_id) == oldest:
            st.code_views.pop(user_id, None)
            task = st.otp_tasks.pop(user_id, None)
            if task is not None:
                task.cancel()
        # Background: the new message is already visible;
        # deleting the previous one must not delay the handler.
        asyncio.create_task(_delete_quietly(context, user_id, oldest))
    if not tracked:
        tracked_by_user.pop(user_id, None)
    elif slot is not None:
        _save_persisted_menu_message(
            context, user_id, (user_id, tracked[-1]), slot)


async def _track_latest_messages(context, tracked_by_user: dict,
                                 user_id: int, message_id: int,
                                 kept: int,
                                 slot: str | None = None) -> None:
    _track_latest_now(context, tracked_by_user, user_id,
                      message_id, kept, slot)


async def track_authenticator_message(context, user_id: int,
                                      message_id: int) -> None:
    """Permanent latest-1 for the last Authenticator code view.
    Its OWN slot: an email OTP never deletes it, and it never
    deletes the last email OTP."""
    _track_latest_now(context,
                      state(context).authenticator_messages,
                      user_id, message_id, OTP_MESSAGES_KEPT,
                      "authotp")


async def track_otp_message(context, user_id: int,
                            message_id: int) -> None:
    """Back-compat name: Authenticator code slot."""
    await track_authenticator_message(context, user_id,
                                      message_id)


async def track_email_otp_message(context, user_id: int,
                                  message_id: int) -> None:
    """Permanent latest-1 for the last email OTP (Gmail or
    Temporary Email). Its OWN slot, separate from the
    Authenticator code: neither deletes the other."""
    _track_latest_now(context, state(context).email_otp_messages,
                      user_id, message_id, OTP_MESSAGES_KEPT,
                      "emailotp")


async def track_gmail_code_message(context, user_id: int,
                                   message_id: int) -> None:
    """Gmail code = last email OTP (separate from Authenticator)."""
    await track_email_otp_message(context, user_id, message_id)


async def track_temp_otp_message(context, user_id: int,
                                 message_id: int) -> None:
    """Temporary Email OTP = last email OTP (separate slot)."""
    await track_email_otp_message(context, user_id, message_id)


async def track_mail_message(context, user_id: int,
                             message_id: int) -> None:
    """Permanent latest-1 for the last plain email/mail
    notification (no OTP in it); replaced only by next mail."""
    _track_latest_now(context, state(context).mail_messages,
                      user_id, message_id, MAIL_MESSAGES_KEPT, "mail")


def _update_user_id(update: Update) -> int | None:
    user = getattr(update, "effective_user", None)
    if user is not None:
        return user.id
    chat = getattr(update, "effective_chat", None)
    return chat.id if chat is not None else None


def _persisted_menu_message(context, uid: int, slot: str = "menu"):
    """Last menu/welcome (chat_id, message_id) saved in the DB.
    In-memory tracking alone loses the previous welcome on every
    bot restart/redeploy, so repeated Home//start piled a
    fresh welcome under the orphaned old one. Persisting it lets
    the next menu delete that old welcome even after a restart."""
    try:
        raw = state(context).db.get_meta(f"{slot}_msg:{uid}")
    except Exception:
        return None
    if not raw:
        return None
    try:
        chat_id, message_id = raw.split(":", 1)
        return int(chat_id), int(message_id)
    except (ValueError, AttributeError):
        return None


def _save_persisted_menu_message(context, uid: int, key,
                                 slot: str = "menu") -> None:
    try:
        state(context).db.set_meta(
            f"{slot}_msg:{uid}", f"{key[0]}:{key[1]}")
    except Exception:
        pass  # retention still works in-memory for this run


def _forget_persisted_menu_message(context, uid: int, key,
                                   slot: str = "menu") -> None:
    if _persisted_menu_message(context, uid, slot) == key:
        try:
            state(context).db.set_meta(f"{slot}_msg:{uid}", "")
        except Exception:
            pass


async def track_menu_message(context, uid: int, chat_id: int,
                             message_id: int,
                             welcome: bool = False) -> None:
    """Latest-1 retention for menu/welcome messages (Authenticator,
    Temporary Email, Gmail, Dot Generator, About, Admin Setup,
    /start welcome):
    a new menu message deletes the previous one immediately,
    per user (only one menu visible at a time), including a
    welcome left over from before a bot restart (persisted in
    the DB). Editing an already-tracked menu moves it to
    latest. OTP/mail messages have their own separate
    permanent latest-1 slots and never count here. Menu/
    option/prompt messages have NO timed auto-delete: the
    last option stays until the next option replaces it
    (sensitive screens shown in this slot keep their own
    explicit 2-minute ttl)."""
    if uid is None or message_id is None:
        return
    st = state(context)
    slot = "welcome" if welcome else "menu"
    tracked_by_user = (st.welcome_messages if welcome
                       else st.menu_messages)
    tracked = tracked_by_user.setdefault(uid, [])
    persisted = _persisted_menu_message(context, uid, slot)
    if persisted is not None and persisted not in tracked:
        tracked.insert(0, persisted)
    key = (chat_id, message_id)
    if key in tracked:
        tracked.remove(key)
    tracked.append(key)
    while len(tracked) > MENU_MESSAGES_KEPT:
        old_chat_id, old_message_id = tracked.pop(0)
        task = st.delete_tasks.pop((old_chat_id, old_message_id), None)
        if task is not None:
            task.cancel()
        # Background: the new menu is already sent; removing the
        # previous one must not add a round-trip to the tap.
        asyncio.create_task(
            _delete_quietly(context, old_chat_id, old_message_id))
    if not tracked:
        tracked_by_user.pop(uid, None)
    else:
        _save_persisted_menu_message(context, uid, tracked[-1], slot)


def refresh_menu_message_order(context, uid: int, chat_id: int,
                               message_id: int) -> None:
    """An edit to an already-tracked menu message makes it the
    latest one (submenus edit the same message). Untracked
    messages are not added."""
    if uid is None:
        return
    tracked = state(context).menu_messages.get(uid)
    key = (chat_id, message_id)
    if tracked and key in tracked:
        tracked.remove(key)
        tracked.append(key)


def _is_otp_or_mail_message(context, uid: int, chat_id: int,
                            message_id: int) -> bool:
    """True if this message is the tracked last OTP or last
    plain email (in-memory or persisted across a restart).
    Those slots are independent: navigation/Home/menu flows
    must never delete or edit them — only a newer OTP/email
    in the same slot replaces them."""
    st = state(context)
    if message_id in (st.authenticator_messages.get(chat_id)
                      or []):
        return True
    if message_id in (st.email_otp_messages.get(chat_id) or []):
        return True
    if message_id in (st.mail_messages.get(chat_id) or []):
        return True
    # "otp" is the pre-split legacy slot: still protect that
    # message from navigation (its category is unknown after a
    # restart, so neither new slot may delete it).
    for slot in ("authotp", "emailotp", "otp", "mail"):
        if _persisted_menu_message(context, uid, slot) == \
                (chat_id, message_id):
            return True
        if chat_id != uid and _persisted_menu_message(
                context, chat_id, slot) == (chat_id, message_id):
            return True
    return False


async def delete_menu_message(context, uid: int, chat_id: int,
                              message_id: int) -> None:
    """Delete one menu message now and forget it (e.g. the old
    Temporary Email menu when a New Email result arrives below
    it as a fresh message). Never deletes the last OTP/email:
    those slots are independent of the menu/option slot."""
    if _is_otp_or_mail_message(context, uid, chat_id, message_id):
        return
    st = state(context)
    for slot, tracked_by_user in (("menu", st.menu_messages),
                                  ("welcome", st.welcome_messages)):
        tracked = tracked_by_user.get(uid)
        if tracked and (chat_id, message_id) in tracked:
            tracked.remove((chat_id, message_id))
            if not tracked:
                tracked_by_user.pop(uid, None)
        _forget_persisted_menu_message(
            context, uid, (chat_id, message_id), slot)
    task = st.delete_tasks.pop((chat_id, message_id), None)
    if task is not None:
        task.cancel()
    try:
        await context.bot.delete_message(chat_id=chat_id,
                                         message_id=message_id)
    except Exception:
        pass  # already gone / refused; the result is already sent


async def clear_menu_screen(context, uid: int) -> None:
    """Delete the tracked menu/prompt screen (not the welcome):
    Home//start replaces it with the welcome + bottom keyboard."""
    tracked = list(state(context).menu_messages.get(uid) or [])
    persisted = _persisted_menu_message(context, uid)
    if persisted is not None and persisted not in tracked:
        tracked.append(persisted)
    for chat_id, message_id in tracked:
        await delete_menu_message(context, uid, chat_id, message_id)


_DEFAULT_TTL = object()  # ttl not passed: menu/prompt permanent
                         # latest-1, other bot messages 2 min


def _resolve_ttl(ttl, menu: bool, prompt: bool):
    if ttl is _DEFAULT_TTL:
        return None if (menu or prompt) else MESSAGE_TTL_SECONDS
    return ttl


def _navigation_markup(kwargs: dict, uid, menu: bool = False,
                       prompt: bool = False,
                       edit: bool = False) -> dict:
    """Navigation on every message, enforced in one place:
    inline keyboard -> every Back button stripped, single
    🏠 Home guaranteed; no markup on a
    menu/prompt screen (or any edit, which cannot carry a reply
    keyboard) -> inline Home only; no markup on a plain
    message/notification/result -> the persistent bottom reply
    keyboard, so the bottom menu is always there where there is
    no inline option. An explicit reply keyboard (welcome,
    Gmail connected, unlocked) is left untouched."""
    markup = kwargs.get("reply_markup")
    if isinstance(markup, InlineKeyboardMarkup):
        kwargs["reply_markup"] = ensure_back_home(markup)
    elif markup is None or edit:
        if edit or menu or prompt:
            kwargs["reply_markup"] = back_home_keyboard()
        else:
            kwargs["reply_markup"] = main_reply_keyboard(uid)
    return kwargs


async def send_reply(update: Update, context, text: str,
                     ttl=_DEFAULT_TTL,
                     menu: bool = False, prompt: bool = False,
                     **kwargs):
    """Reply, then auto-delete after ttl seconds (ttl=None: no
    timed delete). Default ttl: menu/prompt messages are
    permanent latest-1 (no timer), other bot messages 2 minutes.
    menu=True (or prompt=True for input prompts like "send your
    Gmail address / App Password") also applies latest-1
    retention: the new prompt/menu deletes the previous
    prompt/menu immediately, so prompts never pile up."""
    ttl = _resolve_ttl(ttl, menu, prompt)
    kwargs = _navigation_markup(kwargs, _update_user_id(update),
                                menu=menu, prompt=prompt)
    message = await update.effective_message.reply_text(text, **kwargs)
    schedule_delete(context, message.chat_id, message.message_id, ttl)
    if menu or prompt:
        # A message carrying the bottom reply keyboard is the
        # welcome slot; inline screens/prompts are the menu slot.
        # They never evict each other, so the bottom keyboard
        # survives every menu/prompt/connected flow.
        await track_menu_message(
            context, _update_user_id(update), message.chat_id,
            message.message_id,
            welcome=isinstance(kwargs.get("reply_markup"),
                               ReplyKeyboardMarkup))
    return message


async def send_prompt(update: Update, context, text: str, **kwargs):
    """Input prompt reply ("send your Gmail address / App
    Password / new name ..."): latest-1 retention, so a new
    prompt deletes the previous prompt/menu immediately and
    prompts never pile up in the chat."""
    return await send_reply(update, context, text, prompt=True,
                            **kwargs)


async def send_photo_reply(update: Update, context,
                           ttl: float | None = EXPORT_QR_TTL_SECONDS,
                           menu: bool = False, **kwargs):
    """Photo reply, auto-deleted after ttl (ttl=None: no timed
    delete). menu=True also applies latest-1 menu retention."""
    kwargs = _navigation_markup(kwargs, _update_user_id(update),
                                menu=menu)
    message = await update.effective_message.reply_photo(**kwargs)
    schedule_delete(context, message.chat_id, message.message_id, ttl)
    if menu:
        await track_menu_message(
            context, _update_user_id(update), message.chat_id,
            message.message_id,
            welcome=isinstance(kwargs.get("reply_markup"),
                               ReplyKeyboardMarkup))
    return message


async def send_document_reply(update: Update, context,
                              ttl: float = MESSAGE_TTL_SECONDS, **kwargs):
    kwargs = _navigation_markup(kwargs, _update_user_id(update))
    message = await update.effective_message.reply_document(**kwargs)
    schedule_delete(context, message.chat_id, message.message_id, ttl)
    return message


async def edit_reply(update: Update, context, text: str,
                     ttl=_DEFAULT_TTL,
                     menu: bool = False, prompt: bool = False,
                     **kwargs):
    """Edit the button's message; it auto-deletes ttl after the
    edit (ttl=None: no timed delete, and any pending delete for
    this message is cancelled). Default ttl: menu/prompt (or an
    already-tracked menu message) is permanent latest-1, other
    messages 2 minutes. menu=True tracks it for latest-1 menu
    retention; editing an already-tracked menu always makes it
    the latest."""
    query = update.callback_query
    # Independent slots: a tap on the last OTP/email message
    # (Read/Inbox/Home/...) must not edit it away — the new
    # screen goes below as a fresh message, OTP/email stays.
    qmsg = getattr(query, "message", None)
    if qmsg is not None and _is_otp_or_mail_message(
            context, _update_user_id(update),
            qmsg.chat_id, qmsg.message_id):
        return await send_reply(update, context, text, ttl=ttl,
                                menu=menu, prompt=prompt, **kwargs)
    kwargs = _navigation_markup(kwargs, _update_user_id(update),
                                menu=menu, prompt=prompt, edit=True)
    result = await query.edit_message_text(text, **kwargs)
    message = result if hasattr(result, "message_id") else query.message
    if message is not None:
        if ttl is _DEFAULT_TTL and not (menu or prompt):
            tracked = state(context).menu_messages.get(
                _update_user_id(update)) or []
            if (message.chat_id, message.message_id) in tracked:
                menu = True  # tap on a menu/option screen
        ttl = _resolve_ttl(ttl, menu, prompt)
        schedule_delete(context, message.chat_id,
                        message.message_id, ttl)
        if menu or prompt:
            await track_menu_message(
                context, _update_user_id(update),
                message.chat_id, message.message_id)
        else:
            refresh_menu_message_order(
                context, _update_user_id(update),
                message.chat_id, message.message_id)
    return result


async def stop_code_view(context, chat_id: int) -> None:
    """Stop refreshing and immediately delete the chat's code view
    (e.g. after /delete or /deleteall, so no stale codes keep showing)."""
    st = state(context)
    task = st.otp_tasks.pop(chat_id, None)
    if task is not None:
        task.cancel()
    message_id = st.code_views.pop(chat_id, None)
    if message_id is None:
        return
    cancel_scheduled_delete(context, chat_id, message_id)
    tracked = st.authenticator_messages.get(chat_id)
    if tracked and message_id in tracked:
        tracked.remove(message_id)
        if not tracked:
            st.authenticator_messages.pop(chat_id, None)
    _forget_persisted_menu_message(
        context, chat_id, (chat_id, message_id), "authotp")
    try:
        await context.bot.delete_message(chat_id=chat_id,
                                         message_id=message_id)
    except TelegramError:
        pass


# --------------------------------------------------------------------------
# Gmail verification-code forwarding (per user)
#
# Each user connects THEIR OWN Gmail with a Google App Password; the
# bot polls that inbox over IMAP and forwards verification codes only
# to that user. App passwords are Fernet-encrypted at rest (same key
# as TOTP secrets) and never logged or shown back. Codes are never
# logged either.
# --------------------------------------------------------------------------

GMAIL_INSTRUCTIONS = (
    "📩 <b>Gmail OTP</b>\n"
    "━━━━━━━━━━━━━━━━━━\n"
    f"Connect up to {MAX_GMAIL_PER_USER} Gmails and get every "
    "verification code here instantly — private, only to you.\n\n"
    "Tap <b>Add Gmail</b>, then send your Gmail address and "
    "App Password.\n"
    "Setup: Google Account → Security → 2-Step Verification → "
    "<b>App passwords</b>.\n\n"
    "⚠️ <b>App Password only</b> — never your real password. "
    "Stored encrypted; remove anytime."
)

# Any sender/service: LBank is just one example. Hints cover common
# code-email wording in several languages.
_VERIFICATION_HINTS = (
    "verification", "verify", "otp", "one-time", "one time",
    "security code", "confirmation code", "confirm", "lbank",
    "login code", "sign-in code", "sign in code", "withdraw",
    "authenticator", "authentication", "authenticate", "bind",
    "passcode", "2fa", "two-factor", "two factor", "security alert",
    "verification code", "password reset", "reset your password",
    "验证码", "验证", "校验码", "动态码", "安全码", "確認コード",
    "認証コード", "인증번호", "인증 코드", "código", "codigo",
    "verifica", "vérification", "bestätigungscode", "sicherheitscode",
    "doğrulama", "код подтверждения", "код", "pin code",
)

# Strong code context: enough on its own, even in a receipt-looking mail.
_STRONG_CODE_HINTS = (
    "verification code", "security code", "confirmation code",
    "one-time", "one time", "otp", "passcode", "验证码", "校验码",
    "动态码", "認証コード", "인증번호", "código de verificación",
    "code is", "your code", "login code", "sign-in code",
)

# Mail that usually carries order/receipt numbers, not login codes.
_NON_CODE_HINTS = (
    "receipt", "invoice", "order confirmation", "your order",
    "shipped", "delivered", "payment received", "payment successful",
    "transaction successful", "statement", "newsletter", "unsubscribe",
)

_EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")


def _strip_html(text: str) -> str:
    text = text or ""
    # Kuku sometimes returns the mail HTML escaped once (or twice):
    # &lt;div style="color:#000000;gap:4px"&gt;. Unescape only when
    # escaped tags are actually present, so a plain-text "&lt;code&gt;"
    # in a message is not mistaken for markup.
    for _ in range(3):
        if not re.search(
                r"&lt;\s*/?\s*(?:div|span|p|a|table|thead|tbody|tr|td|th|"
                r"style|script|br|html|body|font|b|strong|i|em|u|ul|ol|li|"
                r"h[1-6]|img|input|button|form|section|article|header|"
                r"footer|main|nav|small|sup|sub|code|pre|blockquote|hr|"
                r"meta|link|title|head)\b[^&]*?&gt;", text, re.I):
            break
        decoded = html.unescape(text)
        if decoded == text:
            break
        text = decoded
    text = re.sub(r"(?is)<!--.*?-->", " ", text)
    text = re.sub(r"(?is)<(script|style).*?</\1>", " ", text)
    # Keep <name@example.com> addresses: they are not tags.
    text = re.sub(r"<\s*([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+"
                  r"\.[A-Za-z]{2,})\s*>", r" \1 ", text)
    text = re.sub(r"(?is)<br\s*/?>", "\n", text)
    text = re.sub(r"(?is)</(?:p|div|tr|li|h[1-6])>", "\n", text)
    text = re.sub(r"(?s)<[^>]+>", " ", text)
    return html.unescape(text)


_CSS_PROPERTIES = (
    "gap|row-gap|column-gap|color|background|background-color|"
    "font|font-size|font-family|font-weight|font-style|line-height|"
    "letter-spacing|margin|margin-top|margin-bottom|margin-left|"
    "margin-right|padding|padding-top|padding-bottom|padding-left|"
    "padding-right|width|height|max-width|min-width|max-height|"
    "min-height|display|flex|flex-direction|flex-wrap|align-items|"
    "align-content|justify-content|border|border-radius|border-color|"
    "border-width|border-style|text-align|vertical-align|position|"
    "top|left|right|bottom|overflow|opacity|box-shadow|grid|"
    "grid-template-columns|grid-template-rows|white-space|word-break|"
    "text-decoration|text-transform|cursor|visibility|z-index|float|"
    "clear|box-sizing|outline|transform|transition|animation|"
    "object-fit|pointer-events|user-select|list-style")
_CSS_DECLARATION_RE = re.compile(
    rf"(?i)(?<![\w-])(?:{_CSS_PROPERTIES})\s*:\s*[^;\n{{}}]+;?")
_CSS_FRAGMENT_RE = re.compile(
    rf"(?i)^(?:{_CSS_PROPERTIES})\s*:\s*[^;\n{{}}]+;?$")


def _is_css_fragment(text: str) -> bool:
    """True for a lone CSS declaration/value (gap:4px, #000000,
    16px) that leaked out of mail HTML — never a sender/subject."""
    value = re.sub(r"\s+", " ", (text or "")).strip(" \t\"'<>;{}")
    if not value:
        return False
    return bool(
        _CSS_FRAGMENT_RE.fullmatch(value)
        or re.fullmatch(r"#[0-9a-fA-F]{3,8}", value)
        or re.fullmatch(r"\d+(?:\.\d+)?(?:px|em|rem|pt|%|vh|vw|vmin|vmax)",
                        value)
        or re.fullmatch(r"rgba?\([^)]*\)", value, re.I))


def _strip_css_fragments(text: str) -> str:
    """Remove CSS that leaked into extracted mail text: style
    blocks, declarations (color:#000000; gap:4px), hex colours and
    dimensions. Without this the OTP extractor happily returned
    the CSS colour 000000 instead of the real code."""
    text = text or ""
    text = re.sub(r"(?s)/\*.*?\*/", " ", text)
    # Leftover style="..." attributes from truncated/escaped tags.
    text = re.sub(r"""(?is)\bstyle\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>]+)""",
                  " ", text)
    # { property: value; ... } rule blocks (only when they really
    # look like CSS, so a code written as {123456} survives).
    text = re.sub(
        r"(?s)\{[^{}]*:[^{}]*\}",
        lambda m: " " if _CSS_DECLARATION_RE.search(m.group(0))
        else m.group(0), text)
    text = _CSS_DECLARATION_RE.sub(" ", text)
    text = re.sub(r"#[0-9a-fA-F]{3,8}\b", " ", text)       # hex colours
    text = re.sub(r"(?i)\brgba?\([^)]*\)", " ", text)
    text = re.sub(r"(?i)\burl\([^)]*\)", " ", text)
    text = re.sub(
        r"(?i)\b\d+(?:\.\d+)?(?:px|em|rem|pt|vh|vw|vmin|vmax)\b",
        " ", text)
    return text


# JavaScript leaked from the inbox page itself (not the mail):
# entry blocks carry a delete-link handler like
# $('#link_cancelDeleteMail_12345678').on('click', function(){...})
# and the segment slicing in parse_kuku_inbox can cut it away from
# its <script> tags, so _strip_html never removes it and the raw
# fragment was picked as the subject (screenshot 2027-01-02).
_JS_FRAGMENT_RE = re.compile(
    r"\$\s*\(\s*['\"][^'\"]*['\"]\s*\)"
    r"|link_(?:cancelDeleteMail|maildata|deleteMail)_\d+"
    r"|\.\s*(?:on|click|bind|addEventListener)\s*\("
    r"|\bfunction\s*\([^)]*\)\s*\{"
    r"|\b(?:document|window)\s*\.\s*\w+\s*\("
    r"|\bopenMailData\s*\(",
    re.I)


def _is_js_fragment(text: str) -> bool:
    """True for a leaked JavaScript fragment — never a
    subject/sender."""
    return bool(_JS_FRAGMENT_RE.search(text or ""))


def _strip_js_fragments(text: str) -> str:
    """Remove leaked page JavaScript (jQuery handlers, delete-link
    ids) from extracted mail text, so it is never shown as the
    subject and its id digits are never taken as an OTP."""
    text = text or ""
    if not _is_js_fragment(text):
        return text
    # Whole jQuery chain: $('#id').on('click', function(){ ... });
    text = re.sub(
        r"(?s)\$\s*\(\s*['\"][^'\"]*['\"]\s*\)"
        r"(?:\s*\.\s*\w+\s*\((?:[^()]|\([^()]*\))*\))*\s*;?",
        " ", text)
    text = re.sub(
        r"(?i)\blink_(?:cancelDeleteMail|maildata|deleteMail)_\d+\b",
        " ", text)
    text = re.sub(r"(?i)\bopenMailData\s*\([^)]*\)\s*;?", " ", text)
    # Leftover handler pieces: .on('click', function() { return ... }
    text = re.sub(
        r"(?is)\.\s*(?:on|click|bind|addEventListener)\s*\([^)]*\)?",
        " ", text)
    text = re.sub(r"(?i)\bfunction\s*\([^)]*\)\s*\{?", " ", text)
    text = re.sub(
        r"(?i)\b(?:document|window)\s*\.\s*\w+\s*\([^)]*\)", " ", text)
    return text


def _clean_email_text(text: str) -> str:
    text = _strip_js_fragments(
        _strip_css_fragments(_strip_html(text or "")))
    text = re.sub(r"https?://\S+", " ", text)          # URLs (ids in links)
    text = re.sub(r"\b\d{9,}\b", " ", text)            # long ids/numbers
    return re.sub(r"[ \t]+", " ", text)


def looks_like_verification(sender: str, subject: str, body: str) -> bool:
    """Any sender: forward only mail with a plausible code in a
    code-suggesting context, or a standalone prominent digit block.
    Newsletters/receipts without code context are skipped."""
    haystack = f"{sender}\n{subject}\n{body}".lower()
    # Note: the poller only forwards when a code is actually
    # extracted, so this gate can stay generous on wording.
    if any(hint in haystack for hint in _STRONG_CODE_HINTS):
        return True
    if any(hint in haystack for hint in _NON_CODE_HINTS):
        return False  # receipt/newsletter numbers are not login codes
    if any(hint in haystack for hint in _VERIFICATION_HINTS):
        return True
    # A bare "code" mention plus a digit group is also a signal.
    if "code" in haystack and re.search(r"\b\d{4,8}\b", haystack):
        return True
    # Standalone prominent digit block (own line) in subject/body.
    return re.search(r"(?m)^\s*\d{4,8}\s*$",
                     f"{subject}\n{body}") is not None


def _code_candidate_ok(code: str, text: str, start: int, end: int) -> bool:
    """Reject years, amounts and date fragments masquerading as codes."""
    before = text[max(0, start - 24):start]
    after = text[end:end + 12]
    if set(code) == {"0"}:
        return False  # 000000 placeholder / CSS colour, never a code
    if re.search(r"[$€£¥#]\s*$", before):
        return False  # amount, or hex colour like #000000
    if re.search(rf"(?i)(?:{_CSS_PROPERTIES})\s*:\s*#?$", before):
        return False  # CSS declaration value, e.g. gap:4px / color:000
    if re.match(r"(?i)(?:px|em|rem|pt|%|vh|vw)\b", after):
        return False  # CSS dimension, not a code
    if re.match(r"\s*(usdt|usd|btc|eth|bnb|\$|€|£)", after, re.I):
        return False
    if re.match(r"[./-]\d", after) or re.search(r"\d[./-]$", before):
        return False  # part of a date like 30/12/2026
    # Copyright/footer context is never a code: a Welcome mail's
    # "© 2015-2026 LBank. All rights reserved" used to extract
    # 2015 and replace the real OTP seconds later.
    wide_before = text[max(0, start - 60):start]
    wide_after = text[end:end + 60]
    if (len(code) == 4 and 1900 <= int(code) <= 2099 and (
            re.search(r"(©|\(c\)|copyright|all rights reserved)"
                  r"[^\n]{0,40}$", wide_before, re.I)
            or re.match(r"\s*[-–—]\s*(?:19|20)\d{2}\b", wide_after)
            or re.search(r"(?:19|20)\d{2}\s*[-–—]\s*$", wide_before)
            or re.match(r"[^\n]{0,40}(copyright|all rights reserved)",
                        wide_after, re.I))):
        return False
    if len(code) == 4 and 1900 <= int(code) <= 2099:
        # A year (2015, 2026, ...), unless explicitly labelled as
        # a code nearby: "code is 2015" / "2015 is your code".
        if not (re.search(r"(code|otp|pin|passcode)\D{0,15}$",
                          before, re.I)
                or re.match(r"\s+(?:is\s+)?(?:your\s+)?"
                            r"(?:verification|security|confirmation|"
                            r"one[- ]?time|otp|code|pin)\b",
                            wide_after, re.I)):
            return False
    return True


def extract_verification_code(subject: str, body: str) -> str | None:
    """Best 4-8 digit verification code in subject/body, or None."""
    text = _clean_email_text(f"{subject}\n{body}")
    # Alphanumeric codes (e.g. A1B2C3) only with explicit code context,
    # so order/tracking IDs in other mail are not forwarded.
    for match in re.finditer(
            r"(?:verification|security|confirmation|one[- ]?time|login|"
            r"sign[- ]?in|otp|passcode|code|验证码|認証コード|인증번호)"
            r"(?:\s+code)?\s*(?:is|:|：|=|-)?\s*"
            r"\[?([A-Za-z0-9]{4,10})\]?",
            text, re.I):
        candidate = match.group(1)
        if (any(c.isdigit() for c in candidate)
                and any(c.isalpha() for c in candidate)
                and set(candidate) != {"0"}
                and not re.search(r"#\s*$",
                                  text[max(0, match.start(1) - 4):
                                       match.start(1)])
                and candidate.lower() not in (
                    "code", "your", "this", "with", "from")):
            return candidate.upper()
    patterns = [
        # "verification code: 123456", "code is 123456", "OTP 123456"
        r"(?:verification|security|confirmation|one[- ]?time|login|"
        r"sign[- ]?in|withdraw\w*|authenticator|authentication|otp|"
        r"passcode|code|验证码|校验码|动态码|認証コード|인증번호|"
        r"código|код)"
        r"(?:\s+code)?\s*(?:is|:|：|=|-)?\s*\[?(\d{4,8})\]?",
        # "123456 is your verification code"
        r"\b(\d{4,8})\b\s+(?:is\s+)?(?:your\s+)?"
        r"(?:verification|security|confirmation|one[- ]?time|otp|code)",
        # grouped code near a keyword: "code: 123 456"
        r"(?:code|otp)\s*(?:is|:|：|=)?\s*(\d{3})\s(\d{3})\b",
        # code alone on its own line (common in exchange emails)
        r"(?m)^\s*(\d{4,8})\s*$",
        # any 6-digit number (most common code length)
        r"\b(\d{6})\b",
        # any remaining 4-8 digit number
        r"\b(\d{4,8})\b",
    ]
    for pattern in patterns:
        for match in re.finditer(pattern, text, re.I):
            groups = [g for g in match.groups() if g]
            code = "".join(groups)
            if _code_candidate_ok(code, text, match.start(1),
                                   match.end(len(groups))):
                return code
    return None


def parse_email_message(raw: bytes) -> dict:
    """Sender, subject, recipient and plain-text body of one email."""
    msg = BytesParser(policy=email_policy.default).parsebytes(raw)
    sender = str(msg.get("From", "") or "")
    subject = str(msg.get("Subject", "") or "")
    # Recipient matters: dotted-variant addresses land in one inbox.
    recipient = ""
    candidates = []
    for header in ("To", "Delivered-To", "X-Original-To"):
        value = str(msg.get(header, "") or "")
        addr = parseaddr(value)[1]
        if addr:
            candidates.append(addr)
    if candidates:
        # Prefer the dotted variant if headers disagree (To may
        # show the plain address while Delivered-To keeps dots):
        # Dot Generator Used-marking matches this exact address.
        recipient = next(
            (a for a in candidates if "." in a.split("@")[0]),
            candidates[0])
    body = ""
    if msg.is_multipart():
        plain, rich = [], []
        for part in msg.walk():
            ctype = part.get_content_type()
            if ctype not in ("text/plain", "text/html"):
                continue
            try:
                content = part.get_content()
            except Exception:
                continue
            (plain if ctype == "text/plain" else rich).append(content)
        body = "\n".join(plain) if plain else _strip_html("\n".join(rich))
    else:
        try:
            content = msg.get_content()
        except Exception:
            payload = msg.get_payload(decode=True) or b""
            content = payload.decode("utf-8", "replace")
        body = (_strip_html(content)
                if msg.get_content_type() == "text/html" else content)
    return {"sender": sender, "subject": subject,
            "recipient": recipient, "body": body or "",
            "date": str(msg.get("Date", "") or "")}


def _imap_connect(email_addr: str, app_password: str,
                  sock_timeout: float | None = None):
    conn = imaplib.IMAP4_SSL(GMAIL_IMAP_HOST, 993,
                             timeout=GMAIL_IMAP_TIMEOUT)
    try:
        # Small IMAP commands must not wait on Nagle/delayed-ACK.
        conn.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        conn.sock.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
        for opt, val in (("TCP_KEEPIDLE", 60), ("TCP_KEEPINTVL", 15),
                         ("TCP_KEEPCNT", 4)):
            if hasattr(socket, opt):
                conn.sock.setsockopt(socket.IPPROTO_TCP,
                                     getattr(socket, opt), val)
    except Exception:
        pass
    conn.login(email_addr, app_password)
    conn.select("INBOX", readonly=True)
    if sock_timeout is not None:
        try:
            conn.sock.settimeout(sock_timeout)
        except Exception:
            pass
    return conn


def _max_uid(conn) -> int:
    # FETCH * (UID): highest message only. SEARCH ALL downloaded
    # every UID in a big inbox on each connect/validate.
    try:
        _typ, data = conn.uid("fetch", "*", "(UID)")
        uids = [int(m) for item in (data or [])
                for m in re.findall(rb"UID (\d+)",
                                    item if isinstance(item, bytes)
                                    else (item[0] if item else b""))]
        if uids:
            return max(uids)
    except Exception:
        pass
    _typ, data = conn.uid("search", None, "ALL")
    uids = [int(u) for u in (data[0].split() if data and data[0] else [])]
    return max(uids) if uids else 0


def gmail_validate(email_addr: str, app_password: str) -> int:
    """IMAP-login check (sync; run in executor). Returns the current
    max UID so old mail is never forwarded after connecting."""
    conn = _imap_connect(email_addr, app_password)
    try:
        return _max_uid(conn)
    finally:
        try:
            conn.logout()
        except Exception:
            pass


GMAIL_EXECUTOR = ThreadPoolExecutor(max_workers=128,
                                    thread_name_prefix="gmail-imap")


def _fetch_range(conn, uid_range: str, cap: int) -> dict[int, dict]:
    """One round trip: headers + first `cap` bytes of body per mail."""
    _typ, fetched = conn.uid(
        "fetch", uid_range,
        "(UID BODY.PEEK[HEADER.FIELDS (FROM SUBJECT TO DELIVERED-TO "
        "X-ORIGINAL-TO DATE CONTENT-TYPE CONTENT-TRANSFER-ENCODING "
        "MIME-VERSION)] BODY.PEEK[TEXT]<0.%d>)" % cap)
    by_uid: dict[int, dict] = {}
    current = None
    for item in fetched or []:
        if isinstance(item, tuple) and len(item) > 1:
            meta = item[0] if isinstance(item[0], (bytes, bytearray)) else b""
            m = re.search(rb"UID (\d+)", meta)
            if m:
                current = int(m.group(1))
                by_uid.setdefault(current, {})
            if current is None:
                continue
            if b"HEADER" in meta.upper():
                by_uid[current]["headers"] = item[1]
            elif b"TEXT" in meta.upper():
                by_uid[current]["text"] = item[1]
        elif isinstance(item, (bytes, bytearray)) and item.strip() == b")":
            current = None
    return by_uid


def _parse_fetched(uid: int, parts: dict) -> dict | None:
    raw = (parts.get("headers") or b"") + b"\r\n" + (parts.get("text") or b"")
    if not raw.strip():
        return None
    msg = parse_email_message(raw)
    msg["_uid"] = uid
    msg["_text_len"] = len(parts.get("text") or b"")
    return msg


def _search_new_uids(conn, last_uid: int) -> list[int]:
    """UIDs newer than last_uid, via UID FETCH probe — NOT SEARCH.

    Gmail SEARCH on a long-lived connection can serve a stale /
    index-lagged view (new mail visible in the Gmail app but not
    in SEARCH for tens of seconds: the reported ~40s OTP delay
    while Temp Email was instant). UID FETCH (last+1):* (UID) is
    a direct mailbox probe with metadata only; range semantics
    return the highest message when nothing is newer, filtered
    out below. No NOOP first: it was an extra round trip on every
    1s poll, and the FETCH probe itself flushes untagged updates."""
    if last_uid <= 0:
        _typ, data = conn.uid("search", None, "ALL")
        return sorted(int(u) for u in
                      (data[0].split() if data and data[0] else []))
    _typ, data = conn.uid("fetch", f"{last_uid + 1}:*", "(UID)")
    uids = set()
    for item in data or []:
        meta = item if isinstance(item, (bytes, bytearray)) else \
            (item[0] if item else b"")
        for m in re.findall(rb"UID (\d+)", meta or b""):
            if int(m) > last_uid:
                uids.add(int(m))
    return sorted(uids)


def _fetch_new_from_conn(conn, last_uid: int,
                         uids: list[int] | None = None,
                         ) -> tuple[int, list[dict]]:
    """New messages since last_uid on an open IMAP connection.

    Headers + first 16KB of body only — never full RFC822. Only
    the newest few mails are fetched: fetching "UID n:*" after a
    busy inbox burst downloaded every new mail (16KB each) before
    the OTP could be forwarded, which read as a long delay. If a
    verification-looking mail yields no code and the body was
    truncated, refetch just that mail with 48KB."""
    if uids is None:
        uids = _search_new_uids(conn, last_uid)
    uids = [u for u in uids if u > last_uid][-GMAIL_FETCH_MAX_MESSAGES:]
    if not uids:
        return last_uid, []
    by_uid = _fetch_range(
        conn, ",".join(str(u) for u in uids), GMAIL_FETCH_TEXT_CAP)
    messages = []
    new_last = max(last_uid, uids[-1])
    for uid in sorted(by_uid):
        if uid <= last_uid:
            continue
        new_last = max(new_last, uid)
        msg = _parse_fetched(uid, by_uid[uid])
        if msg is None:
            continue
        if (msg["_text_len"] >= GMAIL_FETCH_TEXT_CAP - 1024
                and looks_like_verification(
                    msg["sender"], msg["subject"], msg["body"])
                and not extract_verification_code(
                    msg["subject"], msg["body"])):
            try:
                big = _fetch_range(conn, str(uid),
                                   GMAIL_FETCH_TEXT_CAP_BIG)
                bigger = _parse_fetched(uid, big.get(uid, {}))
                if bigger is not None:
                    msg = bigger
            except Exception:
                pass  # keep the 16KB version
        messages.append(msg)
    return new_last, messages


def gmail_fetch_new(email_addr: str, app_password: str,
                    last_uid: int) -> tuple[int, list[dict]]:
    """New messages since last_uid (sync; run in executor).
    Returns (new_last_uid, parsed messages)."""
    conn = _imap_connect(email_addr, app_password)
    try:
        return _fetch_new_from_conn(conn, last_uid)
    finally:
        try:
            conn.logout()
        except Exception:
            pass


class GmailIdleUnsupported(Exception):
    """Server has no IMAP IDLE, or rejected the IDLE command."""


def _idle_wait(conn, stop_event: threading.Event) -> bool:
    """One IDLE round (sync). True if server signalled new mail,
    False on timeout/stop. Raises GmailIdleUnsupported if IDLE is
    rejected, OSError/imaplib errors if the connection drops."""
    tag = conn._new_tag().decode("ascii")
    conn.send(f"{tag} IDLE\r\n".encode("ascii"))
    line = conn.readline()
    if not line.startswith(b"+"):
        raise GmailIdleUnsupported(line[:80].decode("utf-8", "replace"))
    notified = False
    sock = getattr(conn, "sock", None)
    if sock is not None:
        try:
            sock.settimeout(GMAIL_IDLE_SECONDS + 30)
        except Exception:
            pass
    try:
        deadline = time.monotonic() + GMAIL_IDLE_SECONDS
        while not stop_event.is_set():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                break
            if sock is not None:
                try:
                    sock.settimeout(remaining + 5)
                except Exception:
                    pass
            try:
                line = conn.readline()
            except (TimeoutError, OSError):
                if stop_event.is_set():
                    break
                # Socket timeout with no data: treat as IDLE expiry.
                break
            if not line:
                raise ConnectionError("IMAP connection closed in IDLE")
            upper = line.upper()
            if b"EXISTS" in upper or b"RECENT" in upper:
                notified = True
                break
            # Other untagged updates (EXPUNGE/FETCH/OK): keep waiting.
    finally:
        if sock is not None:
            try:
                sock.settimeout(GMAIL_POLL_TIMEOUT + 5)
            except Exception:
                pass
    # End IDLE and consume the tagged completion. Short timeout:
    # a slow DONE must not stall the fetch/re-IDLE cycle for the
    # full poll timeout — on failure the caller reconnects in 1s
    # and the poll path keeps covering meanwhile.
    if sock is not None:
        try:
            sock.settimeout(2)
        except Exception:
            pass
    try:
        conn.send(b"DONE\r\n")
        while True:
            line = conn.readline()
            if not line:
                raise ConnectionError("IMAP connection closed ending IDLE")
            if line.startswith(tag.encode("ascii")):
                break
    except (OSError, imaplib.IMAP4.error):
        if stop_event.is_set():
            return False
        raise
    return notified


def _shared_uid_get(shared_uid: dict | None, fallback: int) -> int:
    """Highest UID either racing path (IDLE/poll) has already
    fetched for this Gmail. Without sharing, the losing path
    re-fetched the same mail body before dedupe, wasting Gmail
    IMAP quota/latency on every OTP."""
    if not shared_uid:
        return fallback
    with shared_uid["lock"]:
        return max(fallback, shared_uid["value"])


def _shared_uid_update(shared_uid: dict | None, value: int) -> None:
    if not shared_uid:
        return
    with shared_uid["lock"]:
        if value > shared_uid["value"]:
            shared_uid["value"] = value


def _fetch_new_locked(conn, last_uid: int,
                      shared_uid: dict | None,
                      uids: list[int] | None = None,
                      ) -> tuple[int, list[dict]]:
    """Fetch new mail under the per-account fetch lock.

    IDLE and the 1s poll race: shared_uid was only updated AFTER
    a fetch finished, so both paths regularly downloaded the same
    bodies at once — double IMAP load on Gmail's per-account
    quota, which throttles and delays the next OTP. Serialising
    the fetch means the losing path waits, then sees the updated
    shared UID and returns empty without touching the network."""
    if not shared_uid:
        return _fetch_new_from_conn(conn, last_uid, uids=uids)
    with shared_uid["lock"]:
        fetch_lock = shared_uid.setdefault(
            "fetch_lock", threading.Lock())
    with fetch_lock:
        last_uid = _shared_uid_get(shared_uid, last_uid)
        if uids is not None:
            uids = [u for u in uids if u > last_uid]
            if not uids:
                return last_uid, []
        new_last, messages = _fetch_new_from_conn(
            conn, last_uid, uids=uids)
        _shared_uid_update(shared_uid, new_last)
        return new_last, messages


def gmail_idle_session(email_addr: str, app_password: str,
                       last_uid: int, emit, stop_event: threading.Event,
                       holder: dict,
                       shared_uid: dict | None = None) -> None:
    """Long-lived IMAP IDLE session for ONE Gmail (sync; executor).

    emit(new_last_uid, messages) is called (from this thread) whenever
    new mail is fetched; the caller bridges it to the event loop.
    Returns when stop_event is set. Raises GmailIdleUnsupported if the
    server cannot IDLE, imaplib.IMAP4.error on auth failure, OSError
    on connection drop (caller reconnects with backoff)."""
    conn = _imap_connect(email_addr, app_password)
    holder["conn"] = conn
    try:
        caps = getattr(conn, "capabilities", ()) or ()
        if "IDLE" not in caps:
            raise GmailIdleUnsupported("IDLE not in capabilities")
        # Catch anything that arrived while we were disconnected.
        last_uid, messages = _fetch_new_locked(
            conn, last_uid, shared_uid)
        emit(last_uid, messages)
        log.info("Gmail IDLE connected, listening (last_uid=%s)", last_uid)
        while not stop_event.is_set():
            notified = _idle_wait(conn, stop_event)
            if stop_event.is_set():
                break
            t_notify = time.monotonic()
            if notified:
                log.info("Gmail IDLE notification received")
            # Fetch on notification AND on plain timeout (missed
            # notifications / re-IDLE cycle). Skip anything the
            # poll path already fetched meanwhile.
            last_uid, messages = _fetch_new_locked(
                conn, last_uid, shared_uid)
            fetch_ms = (time.monotonic() - t_notify) * 1000
            if messages:
                log.info("Gmail fetch done: %d message(s) in %.0f ms",
                         len(messages), fetch_ms)
            emit(last_uid, messages, t_notify)
    finally:
        holder.pop("conn", None)
        try:
            conn.logout()
        except Exception:
            pass


def gmail_poll_session(email_addr: str, app_password: str,
                       last_uid: int, emit,
                       stop_event: threading.Event, holder: dict,
                       shared_uid: dict | None = None) -> None:
    """Lightweight 1-second UID check on its own connection, racing
    IDLE — whichever path sees new mail first forwards it; the
    caller deduplicates by UID so nothing is sent twice. Only a
    UID SEARCH runs each round; bodies fetch only when new mail
    exists. Raises imaplib.IMAP4.error on auth failure, OSError on
    connection drop (caller reconnects)."""
    conn = _imap_connect(email_addr, app_password,
                         sock_timeout=GMAIL_POLL_TIMEOUT)
    holder["conn"] = conn
    try:
        while not stop_event.is_set():
            round_start = time.monotonic()
            last_uid = _shared_uid_get(shared_uid, last_uid)
            uids = _search_new_uids(conn, last_uid)
            # IDLE may have fetched these while SEARCH ran.
            last_uid = _shared_uid_get(shared_uid, last_uid)
            uids = [u for u in uids if u > last_uid]
            if uids:
                t_seen = time.monotonic()
                last_uid, messages = _fetch_new_locked(
                    conn, last_uid, shared_uid, uids=uids)
                if messages:
                    log.info(
                        "Gmail poll check saw %d new message(s) "
                        "(probe %.0fms, fetch %.0fms)",
                        len(messages),
                        (t_seen - round_start) * 1000,
                        (time.monotonic() - t_seen) * 1000)
                emit(last_uid, messages, t_seen)
            elif time.monotonic() - round_start > 2:
                # Slow empty probe = Gmail IMAP latency/throttle,
                # visible in Railway logs instead of guesswork.
                log.info("Gmail poll probe slow: %.1fs",
                         time.monotonic() - round_start)
            # 1s between checks, counting the search time itself.
            stop_event.wait(max(
                0.0, GMAIL_POLL_SECONDS
                - (time.monotonic() - round_start)))
    finally:
        holder.pop("conn", None)
        try:
            conn.logout()
        except Exception:
            pass


def gmail_keyboard(rows: list) -> InlineKeyboardMarkup:
    """Add / Dot Generator / Remove Gmail / How to Use, then a
    Reconnect button per connected Gmail. Removing is NOT a
    per-email row here: 🗑 Remove Gmail (above How to Use) opens
    the list of connected Gmails and the tapped one is removed."""
    kb = [[InlineKeyboardButton(
        f"➕ Add Gmail ({len(rows)}/{MAX_GMAIL_PER_USER})",
        callback_data="gmail:connect")],
        [InlineKeyboardButton("🔵 Dot Generator",
                              callback_data="dot:menu")],
        [InlineKeyboardButton("🗑 Remove Gmail",
                              callback_data="gmail:removelist")],
        [howto_button("gmail")]]
    for row in rows:
        kb.append([InlineKeyboardButton(
            f"🔄 {row['email']}",
            callback_data=f"gmail:reconnect:{row['rid']}")])
    # Home only: a Back here would go to the same welcome.
    kb.append([home_button()])
    return InlineKeyboardMarkup(kb)


def gmail_remove_keyboard(rows: list) -> InlineKeyboardMarkup:
    """Connected Gmails line by line; tap one to remove it."""
    kb = [[InlineKeyboardButton(
        f"🗑 {row['email']}"[:60],
        callback_data=f"gmail:remove:{row['rid']}")]
        for row in rows]
    kb.append(back_home_row("⬅️ Gmail Menu", "menu:gmail"))
    return InlineKeyboardMarkup(kb)


def _gmail_remove_text(rows: list) -> str:
    if not rows:
        return ("🗑 <b>Remove Gmail</b>\n\n"
                "No Gmail is connected.")
    lines = ["🗑 <b>Remove Gmail</b>", "",
             f"<b>Connected Gmails ({len(rows)}/"
             f"{MAX_GMAIL_PER_USER}):</b>"]
    for i, row in enumerate(rows, 1):
        status = "⏸ paused" if row["paused"] else "✅ connected"
        lines.append(f"{i}. <b>{html.escape(row['email'])}</b>"
                     f" — {status}")
    lines.append("\nTap a Gmail below to remove it. Its codes "
                 "will no longer be forwarded; your other Gmails "
                 "keep working.")
    return "\n".join(lines)


def _gmail_status_text(rows: list) -> str:
    if not rows:
        return GMAIL_INSTRUCTIONS + "\n\n<b>Status:</b> not connected."
    lines = [GMAIL_INSTRUCTIONS,
             f"\n\n<b>Connected Gmails ({len(rows)}/"
             f"{MAX_GMAIL_PER_USER}):</b>"]
    for i, row in enumerate(rows, 1):
        status = ("⏸ paused (login failed — tap its 🔄 button to "
                  "reconnect)" if row["paused"] else "✅ connected")
        lines.append(f"{i}. <b>{html.escape(row['email'])}</b> — {status}")
    return "\n".join(lines)


async def _show_gmail(update, context) -> None:
    rows = state(context).db.list_user_gmails(user_id(update))
    await send_reply(update, context, _gmail_status_text(rows),
                     parse_mode=ParseMode.HTML, menu=True,
                     reply_markup=gmail_keyboard(rows))


async def cmd_gmail(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    uid = user_id(update)
    db = state(context).db
    args = list(context.args or [])
    if args and args[0].lower() == "remove":
        if len(args) >= 2:
            email_addr = args[1].strip().lower()
            removed = db.delete_gmail(uid, email_addr)
            if removed:
                state(context).gmail_retry_after.pop((uid, email_addr), None)
            await send_reply(update, context,
                f"🗑 Removed <b>{html.escape(email_addr)}</b>. Its codes "
                "will no longer be forwarded; your other Gmails keep "
                "working." if removed else
                f"No connected Gmail matches {html.escape(email_addr)}.",
                parse_mode=ParseMode.HTML)
            return
        rows = db.list_user_gmails(uid)
        if not rows:
            await send_reply(update, context, "No Gmail is connected.")
        elif len(rows) == 1:
            db.delete_gmail(uid, rows[0]["email"])
            await send_reply(update, context,
                "🗑 Gmail removed. Codes will no longer be forwarded.")
        else:
            await send_reply(update, context,
                _gmail_remove_text(rows), menu=True,
                parse_mode=ParseMode.HTML,
                reply_markup=gmail_remove_keyboard(rows))
        return
    await _show_gmail(update, context)


async def on_gmail_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    uid = user_id(update)
    st = state(context)
    parts = query.data.split(":")
    action = parts[1] if len(parts) > 1 else ""
    if action == "removelist":
        rows = st.db.list_user_gmails(uid)
        try:
            await edit_reply(
                update, context, _gmail_remove_text(rows), menu=True,
                parse_mode=ParseMode.HTML,
                reply_markup=gmail_remove_keyboard(rows))
        except BadRequest:
            await send_reply(
                update, context, _gmail_remove_text(rows), menu=True,
                parse_mode=ParseMode.HTML,
                reply_markup=gmail_remove_keyboard(rows))
        return
    if action in ("remove", "reconnect") and len(parts) == 3:
        try:
            rid = int(parts[2])
        except ValueError:
            return
        if action == "remove":
            email_addr = st.db.delete_gmail_by_rid(uid, rid)
            if email_addr:
                st.gmail_retry_after.pop((uid, email_addr.lower()), None)
            rows = st.db.list_user_gmails(uid)
            banner = (
                f"🗑 Removed <b>{html.escape(email_addr)}</b>. Its "
                "codes will no longer be forwarded; your other "
                "Gmails keep working.\n\n" if email_addr else
                "That Gmail is not connected anymore.\n\n")
            try:
                await edit_reply(
                    update, context,
                    banner + _gmail_status_text(rows), menu=True,
                    parse_mode=ParseMode.HTML,
                    reply_markup=gmail_keyboard(rows))
            except BadRequest:
                await send_reply(
                    update, context,
                    banner + _gmail_status_text(rows), menu=True,
                    parse_mode=ParseMode.HTML,
                    reply_markup=gmail_keyboard(rows))
            return
        row = st.db.get_gmail_by_rid(uid, rid)
        if row is None:
            await send_reply(update, context,
                             "That Gmail is not connected anymore.")
            return
        st.set_pending(uid, "gmail_password", row["email"].lower())
        await send_prompt(update, context,
            f"🔄 Reconnecting <b>{html.escape(row['email'])}</b>\n"
            "Send its 16-character <b>App Password</b> (spaces are OK). "
            "Your message will be deleted right away. Or /cancel.",
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup(
                [back_home_row("⬅️ Back", "menu:gmail")]))
        return
    # Add a new Gmail.
    if st.db.count_gmails(uid) >= MAX_GMAIL_PER_USER:
        await send_reply(update, context,
            f"⚠️ Limit reached: {MAX_GMAIL_PER_USER} Gmails per user. "
            "Remove one first (🗑 Remove Gmail in /gmail), "
            "then add another.")
        return
    st.set_pending(uid, "gmail_email")
    await send_prompt(update, context,
        "📧 Send the Gmail address to add (or /cancel).",
        reply_markup=InlineKeyboardMarkup(
            [back_home_row("⬅️ Back", "menu:gmail")]))


async def finish_gmail_email(update: Update, context, raw: str) -> None:
    uid = user_id(update)
    st = state(context)
    asyncio.create_task(delete_message_quietly(update, context))
    address = raw.strip().lower()
    if not _EMAIL_RE.match(address):
        st.set_pending(uid, "gmail_email")
        await send_prompt(update, context,
            "That does not look like an email address. "
            "Send your Gmail address, or /cancel.",
        reply_markup=InlineKeyboardMarkup(
            [back_home_row("⬅️ Back", "menu:gmail")]))
        return
    if (st.db.get_gmail(uid, address) is None
            and st.db.count_gmails(uid) >= MAX_GMAIL_PER_USER):
        await send_reply(update, context,
            f"⚠️ Limit reached: {MAX_GMAIL_PER_USER} Gmails per user. "
            "Remove one first (🗑 Remove Gmail in /gmail), "
            "then add another.")
        return
    st.set_pending(uid, "gmail_password", address)
    await send_prompt(update, context,
        f"🔑 Now send the 16-character <b>App Password</b> for "
        f"<b>{html.escape(address)}</b> (spaces are OK). Your message "
        "will be deleted right away. Or /cancel.",
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup(
            [back_home_row("⬅️ Back", "menu:gmail")]))


async def finish_gmail_password(update: Update, context,
                                address: str, raw: str) -> None:
    uid = user_id(update)
    st = state(context)
    address = address.strip().lower()
    # Delete the password message immediately, in parallel.
    asyncio.create_task(delete_message_quietly(update, context))
    app_password = re.sub(r"\s+", "", raw.strip())
    if len(app_password) != 16 or not app_password.isalpha():
        await send_reply(update, context,
            "❌ That is not a 16-character App Password. Nothing was "
            "saved. Create one at Google Account → Security → "
            "App passwords, then try /gmail again.",
            menu=True, reply_markup=InlineKeyboardMarkup(
                [back_home_row("⬅️ Back", "menu:gmail")]))
        return
    is_new = st.db.get_gmail(uid, address) is None
    if is_new and st.db.count_gmails(uid) >= MAX_GMAIL_PER_USER:
        await send_reply(update, context,
            f"⚠️ Limit reached: {MAX_GMAIL_PER_USER} Gmails per user. "
            "Remove one first (🗑 Remove Gmail in /gmail), "
            "then add another.")
        return
    send_typing(update, context)
    loop = asyncio.get_running_loop()
    try:
        max_uid = await asyncio.wait_for(
            loop.run_in_executor(
                GMAIL_EXECUTOR, gmail_validate, address, app_password),
            timeout=GMAIL_IMAP_TIMEOUT + 10)
    except Exception:
        await send_reply(update, context,
            "❌ Gmail login failed. Check the address and App "
            "Password (2-Step Verification must be on), then try "
            "/gmail again. Nothing was saved.",
            menu=True, reply_markup=InlineKeyboardMarkup(
                [back_home_row("⬅️ Back", "menu:gmail")]))
        return
    st.db.set_gmail(uid, address, st.fernet.encrypt(
        app_password.encode("utf-8")), max_uid)
    st.gmail_retry_after.pop((uid, address), None)
    st.track_email_used(uid, address, "gmail")
    count = st.db.count_gmails(uid)
    # Connected message carries the persistent bottom keyboard
    # (welcome slot, no timed delete), then the Gmail menu is
    # shown automatically below it (menu slot: deletes the App
    # Password prompt). No /start needed to get the menu back.
    await send_reply(update, context,
        f"✅ Gmail {'connected' if is_new else 'reconnected'}: "
        f"<b>{html.escape(address)}</b> ({count}/{MAX_GMAIL_PER_USER})\n"
        "New verification codes will be forwarded here, only to "
        "you. Old emails are not forwarded.\n\n"
        "Use the menu buttons below.",
        ttl=None, menu=True, parse_mode=ParseMode.HTML,
        reply_markup=main_reply_keyboard(uid))
    await _show_gmail(update, context)


# --------------------------------------------------------------------------
# Gmail Dot Generator (inside the Gmail menu, below Add Gmail)
#
# Gmail ignores dots in the local part, so e.lec.troverse@gmail.com
# and electroverse@gmail.com are the same inbox. From one original
# Gmail the bot creates batches of 100 unique dot variations (dots
# only between characters — never leading, trailing or doubled),
# saved per user with Used/Unused tracking. Telegram copy_text /
# <code> taps give the bot NO callback, so a pure one-tap copy can
# never mark Used or refill the list. Copy flow therefore is:
# 📋 Copy N (callback) marks that variation Used at once and the
# list re-renders with the next variation filling the page, with
# a native copy_text button at the top carrying the EXACT dotted
# address (plus the address as <code> in the banner) — one tap on
# that copies reliably in the client. Unused lines are plain text
# so there is no copy path that bypasses Used marking. If a Gmail
# OTP arrives To the variation it stays Used permanently; if no
# OTP arrives within 10 minutes it returns to Unused. The
# list/session message auto-deletes
# after 5 minutes, refreshed on every tap, so it stays while the
# user works through the list and a code arrives.
# --------------------------------------------------------------------------

_DOT_GMAIL_RE = re.compile(
    r"^([a-z0-9._%+-]+)@(gmail\.com|googlemail\.com)$")


def normalize_dot_gmail(raw: str) -> tuple[str, str, str] | None:
    """(original, base_local, domain) for a Gmail address, or None.

    Existing dots and any +tag are stripped from the base, so
    generating from a dotted variant gives the same variations as
    from the plain address."""
    text = raw.strip().lower()
    match = _DOT_GMAIL_RE.match(text)
    if not match:
        return None
    local, domain = match.group(1), match.group(2)
    base = local.split("+", 1)[0].replace(".", "")
    if len(base) < 2 or not base.isalnum():
        return None
    return text, base, domain


def dot_variation_total(base: str) -> int:
    """How many dotted variations exist (the plain no-dot address
    itself is not counted as a variation)."""
    if len(base) < 2:
        return 0
    return (1 << (len(base) - 1)) - 1


def generate_dot_variations(base: str, domain: str, offset: int = 0,
                            count: int = DOT_BATCH_SIZE) -> list[str]:
    """Variations[offset:offset+count] in a stable order: fewest
    dots first, then dot positions left to right. Lazy, so a long
    local part never enumerates its whole (huge) combination set."""
    out: list[str] = []
    seen = 0
    gaps_total = len(base) - 1
    for k in range(1, gaps_total + 1):
        for gaps in itertools.combinations(range(gaps_total), k):
            if seen < offset:
                seen += 1
                continue
            gap_set = set(gaps)
            local = "".join(
                ch + ("." if i in gap_set else "")
                for i, ch in enumerate(base))
            out.append(f"{local}@{domain}")
            if len(out) >= count:
                return out
    return out


def _create_dot_batch(st: BotState, uid: int, orig) -> int:
    """Create the next batch of up to 100 variations for one
    original (continuing where the last batch stopped). Returns
    how many were added; 0 means every variation already exists."""
    existing = st.db.count_dot_variations(uid, orig["id"])
    emails = generate_dot_variations(
        orig["base_local"], orig["domain"],
        offset=existing, count=DOT_BATCH_SIZE)
    if not emails:
        return 0
    return st.db.add_dot_variations(uid, orig["id"], emails, existing)


async def _dot_show(update: Update, context, text: str,
                    keyboard: InlineKeyboardMarkup,
                    edit: bool = True):
    """Dot Generator screen in the same message when possible;
    option/menu category: permanent latest-1, no timer, until
    the next option/menu replaces it."""
    keyboard = ensure_back_home(keyboard)
    if edit and update.callback_query is not None:
        try:
            return await edit_reply(
                update, context, text, ttl=DOT_SESSION_TTL_SECONDS,
                menu=True, parse_mode=ParseMode.HTML,
                reply_markup=keyboard)
        except BadRequest:
            pass  # e.g. message not modified / too old: send fresh
    return await send_reply(
        update, context, text, ttl=DOT_SESSION_TTL_SECONDS,
        menu=True, parse_mode=ParseMode.HTML, reply_markup=keyboard)


def _dot_menu_keyboard(rows: list, page: int = 0) -> InlineKeyboardMarkup:
    """Create Dot, then every created original Gmail line by
    line (no separate My Emails screen): tap a Gmail for its
    Used / Unused / Inbox."""
    pages = max(1, (len(rows) + DOT_PER_PAGE - 1) // DOT_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    start = page * DOT_PER_PAGE
    kb = [[InlineKeyboardButton("➕ Create Dot",
                                callback_data="dot:create")]]
    for i, row in enumerate(rows[start:start + DOT_PER_PAGE],
                            start + 1):
        kb.append([InlineKeyboardButton(
            f"{i}. {row['original_email']}"[:60],
            callback_data=f"dot:orig:{row['id']}")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev", callback_data=f"dot:menu:{page - 1}"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton(
            "Next ➡️", callback_data=f"dot:menu:{page + 1}"))
    if nav:
        kb.append(nav)
    kb.append([InlineKeyboardButton(
        "⬅️ Gmail Menu", callback_data="dot:gmail")])
    return InlineKeyboardMarkup(kb)


async def show_dot_menu(update: Update, context,
                        edit: bool = True, page: int = 0) -> None:
    st = state(context)
    uid = user_id(update)
    rows = st.db.list_dot_originals(uid)
    pages = max(1, (len(rows) + DOT_PER_PAGE - 1) // DOT_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    start = page * DOT_PER_PAGE
    lines = [
        "🔵 <b>Dot Generator</b>",
        "━━━━━━━━━━━━━━━━━━",
        "Gmail ignores dots, so every dotted version of your "
        "address lands in the same inbox.",
        "",
        "Tap <b>Create Dot</b> and send your Gmail — "
        f"{DOT_BATCH_SIZE} variations are created at a time. "
        "Tap <b>📋 Copy N</b> — it moves to <b>Used</b>, the next "
        "variation fills the list, and a 📋 Copy button appears "
        "at the top to copy the exact address in one tap. If its "
        "OTP arrives it stays Used; if no OTP arrives within "
        "10 minutes, it returns to Unused.",
    ]
    if rows:
        lines += ["", f"📬 <b>Your Gmails ({len(rows)}"
                  + (f", page {page + 1}/{pages}" if pages > 1
                     else "") + ")</b>", ""]
        for i, row in enumerate(rows[start:start + DOT_PER_PAGE],
                                start + 1):
            unused = row["total"] - row["used_count"]
            lines.append(
                f"{i}. {html.escape(row['original_email'])}\n"
                f"    {row['total']} created • "
                f"{row['used_count']} used • {unused} unused")
        lines.append("\nTap a Gmail below for its Used / "
                     "Unused list and Inbox (which dot mail got "
                     "which code).")
    else:
        lines += ["", "No dot emails yet. Tap ➕ Create Dot to "
                  f"make your first {DOT_BATCH_SIZE}."]
    await _dot_show(update, context, "\n".join(lines),
                    _dot_menu_keyboard(rows, page), edit=edit)


async def show_dot_my_emails(update: Update, context,
                             page: int = 0) -> None:
    """Back-compat for old dot:my buttons: the created Gmails
    now live line by line in the Dot Generator menu itself."""
    await show_dot_menu(update, context, page=page)


async def show_dot_original(update: Update, context,
                            original_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    orig = st.db.get_dot_original(uid, original_id)
    if orig is None:
        await show_dot_my_emails(update, context)
        return
    used = st.db.count_dot_variations(uid, original_id, used=True)
    unused = st.db.count_dot_variations(uid, original_id, used=False)
    inbox_total = st.db.count_dot_inbox(uid, original_id)
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton(
            f"✅ Used ({used})",
            callback_data=f"dot:list:{original_id}:1:0"),
         InlineKeyboardButton(
            f"🆕 Unused ({unused})",
            callback_data=f"dot:list:{original_id}:0:0")],
        [InlineKeyboardButton(
            f"📥 Inbox ({inbox_total})",
            callback_data=f"dot:inbox:{original_id}:0")],
        [InlineKeyboardButton("⬅️ Dot Generator",
                              callback_data="dot:menu")],
    ])
    await _dot_show(
        update, context,
        f"🔵 {html.escape(orig['original_email'])}\n\n"
        f"<b>{used + unused}</b> variations created • "
        f"<b>{used}</b> used • <b>{unused}</b> unused\n\n"
        "Tap <b>Unused</b> to copy fresh ones, <b>Used</b> "
        "to see the ones already copied, or <b>📥 Inbox</b> "
        "to see which dot mail got which code.",
        keyboard)


async def show_dot_list(update: Update, context, original_id: int,
                        used: bool, page: int = 0,
                        banner: str | None = None,
                        edit: bool = True,
                        copy_email: str | None = None) -> None:
    st = state(context)
    uid = user_id(update)
    orig = st.db.get_dot_original(uid, original_id)
    if orig is None:
        await show_dot_my_emails(update, context)
        return
    total = st.db.count_dot_variations(uid, original_id, used=used)
    pages = max(1, (total + DOT_PER_PAGE - 1) // DOT_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    rows = st.db.list_dot_variations(
        uid, original_id, used, page * DOT_PER_PAGE, DOT_PER_PAGE)
    title = "✅ Used" if used else "🆕 Unused"
    lines = []
    if banner:
        lines += [banner, ""]
    lines.append(
        f"{title} <b>({total}"
        + (f", page {page + 1}/{pages}" if pages > 1 else "")
        + ")</b>")
    # Plain text, NOT <code>: the original/main address must never
    # be the tap-to-copy target — only the exact dotted variation
    # in the banner (and its copy_text button) may be copied.
    lines.append(f"Original: {html.escape(orig['original_email'])}")
    lines.append("")
    buttons = []
    if copy_email:
        # Top copy button after Copy N marked a variation Used:
        # native copy_text with the EXACT dotted address, one tap
        # copies it reliably in the Telegram client.
        buttons.append([_copy_button(
            f"📋 Copy: {copy_email}", copy_email)])
    if not rows:
        lines.append(
            "Nothing here yet — copied variations will appear "
            "in Used." if used else
            "All variations are used. Create another "
            f"{DOT_BATCH_SIZE} below.")
    item_buttons = []
    for i, row in enumerate(rows, page * DOT_PER_PAGE + 1):
        if used:
            # Already Used: <code> tap-to-copy is fine here.
            lines.append(
                f"{i}. <code>{html.escape(row['email'])}</code>")
            item_buttons.append(InlineKeyboardButton(
                f"↩️ Unused {i}",
                callback_data=f"dot:unuse:{row['id']}:{page}"))
        else:
            # Unused lines are PLAIN text (no <code>): the only
            # copy path is 📋 Copy N, a callback that marks the
            # variation Used immediately and re-renders this page
            # so the next variation fills the list, then shows a
            # native copy_text button at the top with the exact
            # address. A direct copy_text/<code> tap gives the
            # bot no callback, so it could never mark Used.
            lines.append(f"{i}. {html.escape(row['email'])}")
            item_buttons.append(InlineKeyboardButton(
                f"📋 Copy {i}",
                callback_data=f"dot:copy:{row['id']}:{page}"))
    # Compact: two item buttons per row (Copy 1 | Copy 2, ...)
    # instead of one full-width row each.
    for j in range(0, len(item_buttons), 2):
        buttons.append(item_buttons[j:j + 2])
    if not used and rows:
        lines.append("\nTap 📋 Copy N — it moves to Used and the "
                     "next variation fills this list. Then tap the "
                     "📋 Copy button at the top to copy the exact "
                     "address. OTP arrives = stays Used; no OTP in "
                     "10 minutes = back to Unused.")
    if used or not rows:
        buttons.append([InlineKeyboardButton(
            f"➕ Create Another {DOT_BATCH_SIZE}",
            callback_data=f"dot:more:{original_id}")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev",
            callback_data=f"dot:list:{original_id}:{1 if used else 0}"
                          f":{page - 1}"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton(
            "Next ➡️",
            callback_data=f"dot:list:{original_id}:{1 if used else 0}"
                          f":{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([
        InlineKeyboardButton("⬅️ Used / Unused",
                             callback_data=f"dot:orig:{original_id}"),
        InlineKeyboardButton("🔵 Dot Generator",
                             callback_data="dot:menu"),
    ])
    await _dot_show(update, context, "\n".join(lines),
                    InlineKeyboardMarkup(buttons), edit=edit)


async def show_dot_inbox(update: Update, context,
                         original_id: int, page: int = 0) -> None:
    """Which dot mail got which code for this Gmail, newest
    first (stored per recipient when the code was forwarded)."""
    st = state(context)
    uid = user_id(update)
    orig = st.db.get_dot_original(uid, original_id)
    if orig is None:
        await show_dot_menu(update, context)
        return
    total = st.db.count_dot_inbox(uid, original_id)
    pages = max(1, (total + DOT_PER_PAGE - 1) // DOT_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    rows = st.db.list_dot_inbox(
        uid, original_id, page * DOT_PER_PAGE, DOT_PER_PAGE)
    lines = [f"📥 <b>Inbox</b> — "
             f"{html.escape(orig['original_email'])}",
             f"<b>{total}</b> code(s) received"
             + (f", page {page + 1}/{pages}" if pages > 1 else ""),
             ""]
    if not rows:
        lines.append("No codes yet. When a verification code "
                     "arrives to one of this Gmail's dot "
                     "addresses, it will show here — which dot "
                     "mail got which code.")
    for i, row in enumerate(rows, page * DOT_PER_PAGE + 1):
        sender = (parseaddr(row["sender"] or "")[0]
                  or row["sender"] or "")
        title = (row["subject"] or sender or "").strip()[:60]
        when = (row["received_at"] or "")[:16].replace("T", " ")
        lines.append(
            f"{i}. <code>{html.escape(row['code'])}</code> — "
            f"{html.escape(row['recipient'])}")
        detail = " • ".join(x for x in (title, when) if x)
        if detail:
            lines.append(f"    {html.escape(detail)}")
    buttons = []
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev",
            callback_data=f"dot:inbox:{original_id}:{page - 1}"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton(
            "Next ➡️",
            callback_data=f"dot:inbox:{original_id}:{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([
        InlineKeyboardButton("⬅️ Used / Unused",
                             callback_data=f"dot:orig:{original_id}"),
        InlineKeyboardButton("🔵 Dot Generator",
                             callback_data="dot:menu"),
    ])
    await _dot_show(update, context, "\n".join(lines),
                    InlineKeyboardMarkup(buttons))


async def finish_dot_email(update: Update, context, raw: str) -> None:
    uid = user_id(update)
    st = state(context)
    asyncio.create_task(delete_message_quietly(update, context))
    parsed = normalize_dot_gmail(raw)
    if parsed is None:
        st.set_pending(uid, "dot_email")
        await send_reply(
            update, context, ttl=DOT_SESSION_TTL_SECONDS, menu=True,
            text="That is not a Gmail address. Send your original "
                 "Gmail (name@gmail.com), or /cancel.")
        return
    original, base, domain = parsed
    orig = st.db.get_or_create_dot_original(uid, original, base, domain)
    st.track_email_used(uid, original, "gmail")
    added = _create_dot_batch(st, uid, orig)
    total_possible = dot_variation_total(base)
    if added == 0:
        await show_dot_list(
            update, context, orig["id"], used=False, edit=False,
            banner=(f"⚠️ All {total_possible} possible variations "
                    f"of {html.escape(original)} "
                    "already exist — no new ones to create."))
        return
    await show_dot_list(
        update, context, orig["id"], used=False, edit=False,
        banner=(f"✅ <b>{added} dot variations created</b> for "
                f"{html.escape(original)}."))


async def on_dot_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    # Serialise per user: copy/unuse/list taps must apply and
    # refresh the list one at a time, in tap order.
    lock = state(context).dot_locks.setdefault(
        user_id(update), asyncio.Lock())
    async with lock:
        await _on_dot_button_locked(update, context)


async def _on_dot_button_locked(update: Update,
                                context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    uid = user_id(update)
    st = state(context)
    parts = (query.data or "").split(":")
    action = parts[1] if len(parts) > 1 else ""

    def _int(index: int) -> int | None:
        try:
            return int(parts[index])
        except (IndexError, ValueError):
            return None

    if action == "copy" and _int(2) is not None:
        existing = st.db.get_dot_variation(uid, _int(2))
        if existing is None:
            answer_callback_in_background(query, "Not found")
            await show_dot_my_emails(update, context)
            return
        already = bool(existing["used"])
        # Stale/double tap: do not re-mark (that reset the
        # 10-minute OTP timer and produced an identical edit,
        # which Telegram rejects, spawning a duplicate list).
        row = (existing if already else
               st.db.set_dot_variation_used(uid, _int(2), True))
        st.track_email_used(uid, row["email"], "dot")
        answer_callback_in_background(
            query, "Already Used ✅" if already else
            "Marked Used ✅ Tap the 📋 Copy button at the top")
        await show_dot_list(
            update, context, row["original_id"], used=False,
            page=_int(3) or 0, copy_email=row["email"],
            banner=(("✅ <b>Already Used:</b>\n"
                     if already else
                     "✅ <b>Marked Used:</b>\n")
                    + f"<code>{html.escape(row['email'])}</code>\n"
                    "👇 Tap the <b>📋 Copy</b> button below — "
                    "one tap copies exactly this dotted address. "
                    "It is now in <b>Used</b> and the next "
                    "variation filled the list. OTP arrives = "
                    "stays Used; no OTP in 10 minutes = back to "
                    "Unused."))
        return
    answer_callback_in_background(query)
    if action == "menu":
        await show_dot_menu(update, context, page=_int(2) or 0)
    elif action == "inbox" and _int(2) is not None:
        await show_dot_inbox(update, context, _int(2),
                             page=_int(3) or 0)
    elif action == "gmail":
        rows = st.db.list_user_gmails(uid)
        try:
            await edit_reply(
                update, context, _gmail_status_text(rows), menu=True,
                parse_mode=ParseMode.HTML,
                reply_markup=gmail_keyboard(rows))
        except BadRequest:
            await _show_gmail(update, context)
    elif action == "create":
        st.set_pending(uid, "dot_email")
        await _dot_show(
            update, context,
            "🔵 <b>Create Dot</b>\n\n"
            "Send your original Gmail address "
            "(name@gmail.com), or /cancel.\n"
            f"{DOT_BATCH_SIZE} dot variations will be created.",
            InlineKeyboardMarkup([[InlineKeyboardButton(
                "⬅️ Dot Generator", callback_data="dot:menu")]]))
    elif action == "my":
        await show_dot_my_emails(update, context, page=_int(2) or 0)
    elif action == "orig" and _int(2) is not None:
        await show_dot_original(update, context, _int(2))
    elif action == "list" and _int(2) is not None:
        await show_dot_list(update, context, _int(2),
                            used=(_int(3) == 1), page=_int(4) or 0)
    elif action == "unuse" and _int(2) is not None:
        existing = st.db.get_dot_variation(uid, _int(2))
        if existing is None:
            await show_dot_my_emails(update, context)
            return
        row = (existing if not existing["used"] else
               st.db.set_dot_variation_used(uid, _int(2), False))
        await show_dot_list(
            update, context, row["original_id"], used=True,
            page=_int(3) or 0, copy_email=row["email"],
            banner=("↩️ Moved back to Unused:\n"
                    f"<code>{html.escape(row['email'])}</code>"))
    elif action == "more" and _int(2) is not None:
        orig = st.db.get_dot_original(uid, _int(2))
        if orig is None:
            await show_dot_my_emails(update, context)
            return
        added = _create_dot_batch(st, uid, orig)
        if added == 0:
            total_possible = dot_variation_total(orig["base_local"])
            await show_dot_list(
                update, context, orig["id"], used=True,
                banner=(f"⚠️ All {total_possible} possible "
                        "variations already exist — no new ones "
                        "to create."))
        else:
            await show_dot_list(
                update, context, orig["id"], used=False,
                banner=(f"✅ <b>{added} more variations "
                        "created.</b>"))
    else:
        await show_dot_menu(update, context)



async def dot_otp_revert_poller(app: Application) -> None:
    """Every 30s: copied dot variations with no OTP To them
    within 10 minutes go back to Unused."""
    st: BotState = app.bot_data["state"]
    while True:
        try:
            n = st.db.revert_expired_dot_variations()
            if n:
                log.info("Dot variations reverted to Unused: %d", n)
        except Exception:
            log.exception("Dot revert check failed")
        await asyncio.sleep(30)


async def forward_gmail_messages(app: Application, uid: int,
                                 source_email: str,
                                 messages: list[dict]) -> None:
    """Forward extracted codes from ONE of a user's Gmails to that
    user only. Permanent latest-1 as the last email OTP
    (Gmail/Temporary Email slot, separate from the
    Authenticator code, no timer).

    Send first, bookkeeping after: the newest code goes to
    Telegram before any DB history/dot-confirm writes, so nothing
    sits between the code arriving and the user seeing it."""
    context = SimpleNamespace(application=app, bot=app.bot)
    # Newest first, and only the newest code in the batch is sent:
    # sending every code in a burst one-by-one over Telegram made
    # the code the user actually needs arrive last (latest-1
    # retention deleted the earlier ones anyway).
    messages = sorted(messages, key=lambda m: m.get("_uid", 0),
                      reverse=True)
    coded = []
    for msg in messages:
        if not looks_like_verification(
                msg["sender"], msg["subject"], msg["body"]):
            continue
        code = extract_verification_code(msg["subject"], msg["body"])
        if code:
            coded.append((msg, code))
    if not coded:
        return
    msg, code = coded[0]
    try:
        sent_at = parsedate_to_datetime(msg.get("date") or "")
        if sent_at is not None:
            age = (datetime.now(timezone.utc)
                   - sent_at.astimezone(timezone.utc)).total_seconds()
            log.info("Gmail code mail age at forward: %.0f s "
                     "(sender->inbox delivery included)", age)
    except Exception:
        pass
    sender_name = parseaddr(msg["sender"])[0] or msg["sender"]
    # Sender/subject can carry leaked CSS (gap:4px) from HTML mail.
    title = (_clean_mail_field(msg["subject"] or "")
             or _clean_mail_sender(sender_name)
             or "Verification code").strip()[:80]
    lines = [f"📧 <b>{html.escape(title)}</b>",
             f"Code: <code>{html.escape(code)}</code>",
             f"Gmail: {html.escape(source_email)}"]
    if msg["recipient"] and \
            msg["recipient"].lower() != source_email.lower():
        lines.append(f"To: {html.escape(msg['recipient'])}")
    try:
        sent = await app.bot.send_message(
            chat_id=uid, text="\n".join(lines),
            parse_mode=ParseMode.HTML,
            reply_markup=main_reply_keyboard(uid))
        await track_gmail_code_message(context, uid,
                                       sent.message_id)
    except TelegramError:
        pass
    # Bookkeeping after the send, in the background: Dot
    # Generator confirm + per-recipient history + Combined ACC.
    # The worker queue must be free for the NEXT code at once;
    # awaiting these DB writes here delayed it.
    app.bot_data["state"].spawn_background(
        _gmail_bookkeeping(app, uid, source_email, coded))


async def _gmail_bookkeeping(app: Application, uid: int,
                             source_email: str,
                             coded: list) -> None:
    for msg, code in coded:
        try:
            db = app.bot_data["state"].db
            db.confirm_dot_variation_otp(
                uid, msg.get("recipient") or "")
            received_at = None
            try:
                sent_at = parsedate_to_datetime(msg.get("date") or "")
                if sent_at is not None:
                    received_at = sent_at.astimezone(
                        timezone.utc).isoformat()
            except Exception:
                pass
            app.bot_data["state"].track_email_used(
                uid, msg.get("recipient") or source_email, "gmail",
                project_from_mail(msg.get("sender"),
                                  msg.get("subject")))
            db.record_gmail_otp(
                uid, source_email, msg.get("recipient") or "",
                _clean_mail_sender(msg.get("sender") or ""),
                _clean_mail_field(msg.get("subject") or ""),
                code, gmail_uid=msg.get("_uid"),
                received_at=received_at)
        except Exception:
            log.exception("Dot OTP confirm/history failed")


def _is_gmail_auth_error(exc: Exception) -> bool:
    """True only for real credential rejections. Other IMAP
    errors (BYE, connection reset, timeouts wrapped by imaplib)
    are transient: treating them as auth failures used to pause
    forwarding behind a 2+ minute retry, so OTPs arrived late."""
    text = str(exc).lower()
    # Narrow phrases only: broad "auth"/"login" substrings also
    # matched transient Gmail errors, which then set a shared
    # 15-60s retry_after on BOTH paths and delayed OTPs.
    return any(word in text for word in (
        "authenticationfailed", "invalid credentials",
        "invalid password", "username and password not accepted",
        "application-specific password"))


def _is_gmail_too_many_connections(exc: Exception) -> bool:
    """Gmail caps simultaneous IMAP connections per account (~15).
    This bot uses 2 per Gmail (IDLE+poll); the OLD bot, mail apps
    or the same Gmail connected under several users can exhaust
    it, and login then fails/stalls — OTPs arrive ~40s late
    after retries. Detected separately so the redundant poll
    path can yield instead of fighting for connections."""
    text = str(exc).lower()
    return any(word in text for word in (
        "too many simultaneous connections",
        "maximum number of connections",
        "too many connections", "[unavailable]"))


async def _gmail_auth_failed(app: Application, uid: int,
                             email_addr: str) -> bool:
    """Record an auth failure for one Gmail; pause+notify at the
    limit (other Gmails unaffected). True if now paused. IDLE and
    poll failing together count once (30s dedupe)."""
    st: BotState = app.bot_data["state"]
    key = (uid, email_addr.lower())
    now = time.monotonic()
    if now - st.gmail_auth_fail_at.get(key, 0) < 30:
        row = st.db.get_gmail(uid, email_addr)
        return bool(row and row["paused"])
    st.gmail_auth_fail_at[key] = now
    row = st.db.get_gmail(uid, email_addr)
    fails = (row["fail_count"] if row else 0) + 1
    paused = fails >= GMAIL_MAX_FAILURES
    st.db.set_gmail_health(uid, email_addr, fails, paused=paused)
    # Short first retry: a one-off AUTHENTICATIONFAILED (Gmail
    # rate-limit / too many IMAP connections) must not silence
    # both paths for 15s+; real bad credentials still pause
    # after GMAIL_MAX_FAILURES attempts.
    st.gmail_retry_after[key] = (
        now + min(2 * 3 ** (fails - 1), 300))
    if paused:
        try:
            await app.bot.send_message(
                chat_id=uid,
                text=f"⚠️ Gmail login keeps failing for {email_addr}, "
                     "so forwarding from that Gmail is paused. "
                     "Reconnect it from /gmail (its 🔄 button). "
                     "Your other Gmails keep working.",
                reply_markup=main_reply_keyboard(uid))
        except TelegramError:
            pass
    return paused


async def _gmail_handle_batch(app: Application, uid: int,
                              email_addr: str, new_last: int,
                              messages: list[dict]) -> None:
    """Serialised per Gmail: IDLE and the 1s poll race, so filter
    out UIDs already forwarded by whichever path won."""
    st: BotState = app.bot_data["state"]
    lock = st.gmail_locks.setdefault((uid, email_addr.lower()),
                                     asyncio.Lock())
    async with lock:
        row = st.db.get_gmail(uid, email_addr)
        if row is None:
            return  # disconnected meanwhile
        fresh = [m for m in messages
                 if m.get("_uid", row["last_uid"] + 1) > row["last_uid"]]
        if row["fail_count"]:
            st.db.set_gmail_health(uid, email_addr, 0, paused=False)
        stored = max(row["last_uid"], new_last)
        if stored != row["last_uid"]:
            st.db.update_gmail_uid(uid, email_addr, stored)
    # Forward OUTSIDE the lock (UIDs already claimed above, so the
    # racing path dedupes): a slow Telegram send must not block
    # the other path's batch behind this lock.
    if fresh:
        await forward_gmail_messages(app, uid, email_addr, fresh)


async def gmail_poll_once(app: Application) -> None:
    """One fallback poll round over every connected Gmail.
    Codes go only to the user who connected that Gmail."""
    st: BotState = app.bot_data["state"]
    loop = asyncio.get_running_loop()
    for row in st.db.list_gmail_accounts():
        uid, email_addr = row["user_id"], row["email"]
        key = (uid, email_addr.lower())
        if time.monotonic() < st.gmail_retry_after.get(key, 0):
            continue
        app_password = st.decrypt(bytes(row["enc_app_password"]))
        if app_password is None:
            st.db.set_gmail_health(uid, email_addr,
                                   GMAIL_MAX_FAILURES, paused=True)
            continue
        try:
            new_last, messages = await asyncio.wait_for(
                loop.run_in_executor(
                    GMAIL_EXECUTOR, gmail_fetch_new,
                    email_addr, app_password, row["last_uid"]),
                timeout=GMAIL_IMAP_TIMEOUT + 30)
        except imaplib.IMAP4.error as exc:
            if _is_gmail_auth_error(exc):
                await _gmail_auth_failed(app, uid, email_addr)
            else:
                st.gmail_retry_after[key] = time.monotonic() + 5
            continue
        except Exception:
            st.gmail_retry_after[key] = time.monotonic() + 5
            continue
        await _gmail_handle_batch(app, uid, email_addr, new_last, messages)


async def _gmail_session_loop(app: Application, uid: int,
                              email_addr: str, fingerprint: tuple,
                              source: str, queue: asyncio.Queue,
                              shared_uid: dict | None = None) -> None:
    """One path (IDLE or poll) for one Gmail, restarting ITSELF
    after a drop with a 1-5s backoff. The other path keeps
    running meanwhile — previously either path failing killed
    both and slept 10/20/40s before reconnecting, which is
    exactly the 40-50s OTP delay users saw."""
    st: BotState = app.bot_data["state"]
    loop = asyncio.get_running_loop()
    key = (uid, email_addr.lower())
    transient_fails = 0

    def emit(new_last, messages, t_notify=None):
        loop.call_soon_threadsafe(
            queue.put_nowait, (source, new_last, messages, t_notify))

    while True:
        row = st.db.get_gmail(uid, email_addr)
        if row is None or row["paused"]:
            return
        if (row["email"], bytes(row["enc_app_password"])) != fingerprint:
            return  # supervisor restarts us with new credentials
        wait = st.gmail_retry_after.get(key, 0) - time.monotonic()
        if wait > 0:
            await asyncio.sleep(min(wait, 5))
            continue
        app_password = st.decrypt(row["enc_app_password"])
        if app_password is None:
            st.db.set_gmail_health(uid, email_addr,
                                   GMAIL_MAX_FAILURES, paused=True)
            return
        stop_event = threading.Event()
        holder: dict = {}
        session_fn = (gmail_idle_session if source == "idle"
                      else gmail_poll_session)
        if shared_uid is not None:
            _shared_uid_update(shared_uid, row["last_uid"])
        task = loop.run_in_executor(
            GMAIL_EXECUTOR, session_fn, email_addr, app_password,
            row["last_uid"], emit, stop_event, holder, shared_uid)

        def stop_session():
            stop_event.set()
            conn = holder.get("conn")
            if conn is not None:
                try:
                    conn.sock.shutdown(2)
                except Exception:
                    pass
                try:
                    conn.sock.close()
                except Exception:
                    pass

        try:
            await task
            transient_fails = 0
            delay = 0.5  # clean end (should not happen): brief pause
        except asyncio.CancelledError:
            stop_session()
            raise
        except GmailIdleUnsupported:
            log.info("Gmail IDLE unavailable for user %s; "
                     "%ss poll path continues",
                     uid, GMAIL_POLL_SECONDS)
            return
        except imaplib.IMAP4.error as exc:
            stop_session()
            if _is_gmail_too_many_connections(exc):
                # Connection cap hit (old bot / mail apps / same
                # Gmail under several users). The poll path is
                # redundant while IDLE lives: yield it instead of
                # reconnect-fighting and delaying OTPs. IDLE path
                # waits longer between login attempts.
                log.warning(
                    "Gmail too many IMAP connections user %s %s "
                    "path: %s", uid, source, str(exc)[:120])
                # Yield, don't die: a poll path that returned for
                # good left only IDLE covering the account.
                await asyncio.sleep(8 if source == "poll" else 5)
                continue
            if _is_gmail_auth_error(exc):
                if await _gmail_auth_failed(app, uid, email_addr):
                    return
                continue  # retry_after wait at loop top
            transient_fails += 1
            delay = min(0.5 * transient_fails, 2)  # 0.5s, 1s, 2s max
            log.info("Gmail %s session for user %s dropped (%s: %s); "
                     "reconnecting in %ss", source, uid,
                     type(exc).__name__, str(exc)[:120], delay)
        except Exception as exc:
            stop_session()
            transient_fails += 1
            delay = min(0.5 * transient_fails, 2)  # 0.5s, 1s, 2s max
            log.info("Gmail %s session for user %s dropped (%s: %s); "
                     "reconnecting in %ss", source, uid,
                     type(exc).__name__, str(exc)[:120], delay)
        await asyncio.sleep(delay)


async def _gmail_account_worker(app: Application, uid: int,
                                email_addr: str,
                                fingerprint: tuple) -> None:
    """One connected Gmail, dual-path: IMAP IDLE push PLUS a
    lightweight 1-second UID check on a second connection, racing
    each other; each path restarts independently. Dedupe by UID
    in _gmail_handle_batch. Runs until cancelled by the
    supervisor (removed/paused/changed)."""
    queue: asyncio.Queue = asyncio.Queue()
    st: BotState = app.bot_data["state"]
    row = st.db.get_gmail(uid, email_addr)
    shared_uid = {"value": row["last_uid"] if row else 0,
                  "lock": threading.Lock(),
                  "fetch_lock": threading.Lock()}
    tasks = {asyncio.create_task(_gmail_session_loop(
                 app, uid, email_addr, fingerprint, source, queue,
                 shared_uid))
             for source in ("idle", "poll")}
    getter = None
    try:
        while tasks:
            getter = asyncio.ensure_future(queue.get())
            done, _pending = await asyncio.wait(
                {getter, *tasks}, return_when=asyncio.FIRST_COMPLETED)
            if getter in done:
                source, new_last, messages, t_notify = getter.result()
                await _gmail_handle_batch(app, uid, email_addr,
                                          new_last, messages)
                if messages and t_notify is not None:
                    log.info(
                        "Gmail code path user %s via %s: "
                        "seen->sent %.0f ms", uid, source,
                        (time.monotonic() - t_notify) * 1000)
            else:
                getter.cancel()
            for task in [t for t in done if t in tasks]:
                tasks.discard(task)
                if not task.cancelled() and task.exception():
                    log.exception("Gmail session loop failed",
                                  exc_info=task.exception())
    except asyncio.CancelledError:
        if getter is not None:
            getter.cancel()
        for task in tasks:
            task.cancel()
        raise


async def gmail_poller(app: Application) -> None:
    """Supervisor: one IDLE worker task per connected Gmail
    (per user+email). Reconciles every 0.25 s so a newly
    connected Gmail starts listening almost immediately;
    paused accounts get no worker."""
    st: BotState = app.bot_data["state"]
    workers: dict[tuple[int, str], tuple[tuple, asyncio.Task]] = {}
    last_diag = 0.0
    try:
        while True:
            try:
                wanted = {}
                for row in st.db.list_gmail_worker_rows():
                    wanted[(row["user_id"], row["email"].lower())] = (
                        row["email"], bytes(row["enc_app_password"]))
                # Diagnostics (60s): account/connection load and
                # duplicate Gmails. Each worker = 2 IMAP conns;
                # same Gmail under several users multiplies conns
                # toward Gmail's per-account cap and delays OTPs.
                if time.monotonic() - last_diag >= 60:
                    last_diag = time.monotonic()
                    emails = [e for _u, e in wanted]
                    dupes = len(emails) - len(set(emails))
                    log.info(
                        "Gmail diag: %d account(s), %d unique, "
                        "%d duplicate(s), ~%d IMAP conns, "
                        "executor threads %d",
                        len(wanted), len(set(emails)), dupes,
                        2 * len(wanted),
                        len(getattr(GMAIL_EXECUTOR, "_threads", [])))
                    if dupes:
                        log.warning(
                            "Gmail diag: same Gmail connected "
                            "multiple times — extra IMAP "
                            "connections can hit Gmail's cap "
                            "(old bot also connected?)")
                for key in list(workers):
                    fingerprint, task = workers[key]
                    if task.done() or wanted.get(key) != fingerprint:
                        task.cancel()
                        del workers[key]
                for (uid, _lower), fingerprint in wanted.items():
                    key = (uid, _lower)
                    if key not in workers:
                        workers[key] = (fingerprint, asyncio.create_task(
                            _gmail_account_worker(
                                app, uid, fingerprint[0], fingerprint)))
            except asyncio.CancelledError:
                raise
            except Exception:
                log.exception("Gmail supervisor round failed")
            await asyncio.sleep(0.25)
    finally:
        for _fingerprint, task in workers.values():
            task.cancel()


# --------------------------------------------------------------------------
# Temporary Email (Kuku.lu, per user)
#
# Each Telegram user gets UNLIMITED Kuku.lu accounts (one current
# at a time, switchable in Login ID/Password), each reused for its
# addresses (never create a session per address). Session cookies are
# Fernet-encrypted at rest with the same ENCRYPTION_KEY as TOTP
# secrets and are never logged. The Japanese mobile flow
# (m.kuku.lu + Accept-Language: ja-JP) is used because the English
# pages are behind a Cloudflare challenge; if a challenge/block page
# is ever returned we back off and tell the user to retry later --
# captchas are never solved or bypassed. Sending mail needs a
# reCAPTCHA on Kuku.lu, so this feature is receive-only.
# --------------------------------------------------------------------------

KUKU_BASE = "https://m.kuku.lu"
KUKU_USER_AGENT = (
    "Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36"
)
KUKU_TIMEOUT_SECONDS = 10       # menu actions hold the per-user
                               # lock the OTP poll waits on, so a
                               # hung action must not stall it long
KUKU_POLL_TIMEOUT_SECONDS = 2  # inbox fetch on the OTP path:
                               # a hung request must fail and retry
                               # at once, not hold the per-user
                               # lock (and the OTP) for many seconds
KUKU_BODY_TIMEOUT_SECONDS = 2  # mail-body fetch on the OTP path
TEMP_POLL_INSTANT_SECONDS = 1   # Instant Check ON: every second
TEMP_POLL_SLOW_SECONDS = 60     # Instant Check OFF: every 60 seconds
TEMP_POLL_SECONDS = TEMP_POLL_INSTANT_SECONDS  # default interval (ON)
TEMP_EMAILS_PER_PAGE = 10       # My Emails pagination (unlimited addresses)
# Block/challenge/429 backoff, then back to 1s. Even the 2/5/10/20
# steps read as a ~20s OTP delay when one intermittent challenge
# response landed just before the code mail; cap the silence at
# 8s. Still a real backoff, never a bypass.
TEMP_POLL_BACKOFF_STEPS = (1, 2, 4, 8)
TEMP_POLL_MAX_BACKOFF = TEMP_POLL_BACKOFF_STEPS[-1]
TEMP_MESSAGE_BODY_CAP = 20000   # stored body characters per message
TEMP_CUSTOM_NAME_MAX = 40       # Kuku.lu account-name limit
TEMP_DOMAINS_PER_PAGE = 10
# Fallback if the live domain list cannot be parsed from Kuku.lu.
KUKU_FALLBACK_DOMAINS = [
    "instmail.uk", "usako.net", "eay.jp", "ichigo.me", "cream.pink",
    "mail4.uk", "addrin.uk", "bangban.uk", "owleyes.ch", "svk.jp",
    "boxfi.uk", "haren.uk", "catgroup.uk", "goatmail.uk", "ccmail.uk",
    "exdonuts.com", "hamham.uk", "digdig.org", "stayhome.li",
    "fanclub.pm", "kpay.be", "mbox.re", "instaddr.ch", "instaddr.win",
    "instaddr.uk", "kywa.uk", "kmail.li", "kkmail.be", "choco.la",
    "fuwamofu.com", "macr2.com", "f5.si",
]

TEMP_MENU_TEXT = (
    "📧 <b>Temporary Email</b>\n"
    "━━━━━━━━━━━━━━━━━━\n"
    "Tap New Email to get an instant email address,\n"
    "or Custom Email to create one with your own name.\n"
    "OTP codes will arrive here instantly.\n"
    "Tap Inbox to see all your received emails,\n"
    "and OTP History to see all your OTP history."
)

_KUKU_CHALLENGE_MARKERS = (
    "just a moment", "cf-challenge", "challenge-platform",
    "attention required", "verify you are human",
)
_EMAIL_FIND_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
_DATE_FIND_RE = re.compile(
    r"\d{4}[-/]\d{1,2}[-/]\d{1,2}(?:[ T]\d{1,2}:\d{2}(?::\d{2})?)?"
    r"|\d{1,2}[-/]\d{1,2}[-/]\d{2,4}(?:[ T]\d{1,2}:\d{2})?"
    r"|\d{1,2}:\d{2}(?::\d{2})?")


class KukuError(Exception):
    """Generic Kuku.lu failure (network, unexpected response, NG)."""


class KukuChallenge(KukuError):
    """Cloudflare challenge / block page. Back off, never bypass."""


class KukuSessionDead(KukuError):
    """Stored session no longer works; that account is marked
    stopped and the user can switch or create a new account."""


class KukuNameTaken(KukuError):
    """Custom name already used on that domain. Kuku.lu suggests
    the same name with digits appended (``suggested``)."""

    def __init__(self, name: str, domain: str,
                 suggested: str | None = None):
        super().__init__(f"{name}@{domain} is already taken")
        self.name = name
        self.domain = domain
        self.suggested = suggested


_CUSTOM_NAME_RE = re.compile(r"[A-Za-z0-9._-]+")


def validate_custom_name(raw: str) -> tuple[str | None, str | None]:
    """(normalized_name, None) or (None, error_message).
    Kuku.lu rules (verified live): max 40 chars, half-width
    letters/numbers plus . _ -, no leading/trailing dot, no
    consecutive dots."""
    name = (raw or "").strip().lower()
    if "@" in name:  # user pasted a full address: keep the name part
        name = name.split("@", 1)[0]
    if not name:
        return None, "Please send a name, e.g. <code>salauddin79</code>."
    if len(name) > TEMP_CUSTOM_NAME_MAX:
        return None, (f"Name is too long — at most "
                      f"{TEMP_CUSTOM_NAME_MAX} characters.")
    if not _CUSTOM_NAME_RE.fullmatch(name) or name.startswith(".") \
            or name.endswith(".") or ".." in name:
        return None, ("Name can only contain letters, numbers, "
                      "dot, underscore and hyphen — and cannot "
                      "start/end with a dot or have two dots "
                      "together.")
    return name, None


def parse_kuku_domains(text: str) -> list[str]:
    """Domain choices from the manual-address form on ja.php."""
    domains = []
    for domain in re.findall(
            r'name="input_manualmaildomain"[^>]*value="([^"]+)"', text):
        domain = domain.strip().lower()
        if domain and domain not in domains:
            domains.append(domain)
    return domains


def _kuku_ng_message(text: str) -> str:
    """English version of a Kuku.lu NG: message (they are Japanese)."""
    message = text[3:].strip() if text.startswith("NG:") else text.strip()
    if "長すぎ" in message:
        return f"Name is too long (max {TEMP_CUSTOM_NAME_MAX} characters)."
    if "使用できない文字" in message:
        return ("That name contains characters that are not "
                "allowed. Use letters, numbers, dot, underscore, hyphen.")
    if "使用できない単語" in message:
        return "That name contains a reserved word that is blocked."
    if "既に使用" in message or "登録済" in message:
        return "That address is already taken."
    return "That name was rejected. Try another one."


def _kuku_ng_is_deterministic(text: str) -> bool:
    """True for NG: replies retrying cannot change (name too
    long / bad characters / reserved word / already taken).
    An unrecognised NG: (e.g. a stale-token or recaptcha
    refusal) may pass after a session refresh, so it retries."""
    return any(marker in text for marker in (
        "長すぎ", "使用できない文字", "使用できない単語",
        "既に使用", "登録済"))


def _kuku_is_challenge(status: int, text: str) -> bool:
    if status in (403, 429, 503) and any(
            marker in text.lower() for marker in _KUKU_CHALLENGE_MARKERS):
        return True
    return status == 403 and "cloudflare" in text.lower()


def _kuku_parse_csrf(text: str) -> str | None:
    match = re.search(r"csrf_token_check[=\"']+([A-Za-z0-9_-]+)", text)
    if match:
        return match.group(1)
    match = re.search(
        r"""name=["']csrf_token_check["'][^>]*value=["']([^"']+)["']""",
        text)
    return match.group(1) if match else None


def parse_kuku_addrlist(text: str) -> list[tuple[str, str | None]]:
    """[(email, addr_num_or_None)] from the addrlist HTML.
    The hex id in area_mailaddr_<id> is what delAddrList needs."""
    found: list[tuple[str, str | None]] = []
    seen: set[str] = set()
    for match in re.finditer(
            r"""area_mailaddr_([0-9a-fA-F]+)["'][^>]*>\s*"""
            r"""([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,})""", text):
        email_addr = match.group(2).lower()
        if email_addr not in seen:
            seen.add(email_addr)
            found.append((email_addr, match.group(1)))
    if not found:  # shape changed: fall back to bare addresses
        for email_addr in _EMAIL_FIND_RE.findall(text):
            email_addr = email_addr.lower()
            if email_addr.endswith("@kuku.lu") or email_addr in seen:
                continue
            seen.add(email_addr)
            found.append((email_addr, None))
    return found


# Kuku inbox entries can leak raw markup into the text (e.g. an
# escaped/truncated <a id="link_maildata_..." href="javascript:...">
# tag) and show the received time where a sender is expected
# (Japanese relative time like "20\u664224\u5206 (0 \u79d2 \u5f8c )" --
# note \u5f8c as well as \u524d, and spaces around the units).
# These helpers keep subject/sender fields human-readable.
_MAIL_TIME_RE = re.compile(
    r"^(?:"
    r"\d{1,2}:\d{2}(?::\d{2})?(?:\s*[AaPp][Mm])?"
    r"|\d{1,2}\s*\u6642\s*\d{1,2}\s*\u5206"
    r"(?:\s*\(\s*\d+\s*\u79d2\s*[\u524d\u5f8c]\s*\))?"
    r"|\(?\s*\d+\s*(?:\u79d2|\u5206|\u6642\u9593|\u65e5)"
    r"\s*[\u524d\u5f8c]\s*\)?"
    r"|\d{4}\s*\u5e74\s*\d{1,2}\s*\u6708\s*\d{1,2}\s*\u65e5.*"
    r"|\d{1,2}\s*\u6708\s*\d{1,2}\s*\u65e5.*"
    r"|\d+\s*(?:seconds?|minutes?|hours?|days?)\s+ago"
    r"|(?:today|yesterday)(?:\s+\d{1,2}:\d{2}(?::\d{2})?)?"
    r")$", re.I)
_MAIL_MARKUP_JUNK_RE = re.compile(
    r"link_maildata_\d+|javascript\s*:|"
    r"\b(?:id|href|src|style|class|onclick|target|rel)\s*=", re.I)


def _is_mail_time_line(line: str) -> bool:
    """True for a received-time line (incl. Japanese relative
    time), which must never be shown as the sender/subject."""
    text = re.sub(r"\s+", " ", (line or "")).strip()
    if not text:
        return False
    return bool(_DATE_FIND_RE.fullmatch(text)
                or _MAIL_TIME_RE.fullmatch(text))


def _clean_mail_field(text: str) -> str:
    """Plain human text for a subject/sender field: HTML tags
    (complete, escaped or truncated), tag attributes and CSS
    fragments stripped; an email in <...> is kept."""
    value = html.unescape(html.unescape(text or ""))
    had_markup = bool(_MAIL_MARKUP_JUNK_RE.search(value)
                      or re.search(r"<\s*/?\s*[a-zA-Z]", value))
    # Keep an address written as <name@example.com>.
    value = re.sub(r"<\s*([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+"
                   r"\.[A-Za-z]{2,})\s*>", r" \1 ", value)
    value = re.sub(r"<[^>]*>", " ", value)          # complete tags
    value = re.sub(r"<\s*/?\s*[a-zA-Z][^>]*$", " ", value)  # truncated
    if had_markup:
        value = re.sub(
            r"\b(?:id|href|src|style|class|onclick|target|rel)"
            r"\s*=\s*(?:\"[^\"]*\"|\'[^\']*\'|\S+)", " ", value,
            flags=re.I)
        value = re.sub(r"link_maildata_\d+", " ", value, flags=re.I)
        value = re.sub(r"javascript\s*:\s*void\s*\(\s*0\s*\)\s*;?",
                       " ", value, flags=re.I)
        value = re.sub(r"[a-zA-Z-]+\s*:\s*[^;\s]+\s*;", " ", value)
    value = _strip_js_fragments(_strip_css_fragments(value))
    value = re.sub(r"\s+", " ", value).strip(" \t\"\'<>;{}")
    # Kuku header label, not part of the sender: 送信元: LBank
    value = re.sub(r"^(?:\u9001\u4fe1\u5143|\u5dee\u51fa\u4eba)"
                   r"\s*[:\uff1a]\s*", "", value)
    return "" if (_is_css_fragment(value)
                  or _is_js_fragment(value)) else value


def _clean_mail_sender(text: str) -> str:
    """Sender for display: cleaned, never a time line and never a
    leaked CSS fragment like gap:4px."""
    value = _clean_mail_field(text)
    # "LBank 20時24分 (0 秒 後 )" -> "LBank"
    value = re.sub(
        r"\s*\d{1,2}\s*\u6642\s*\d{1,2}\s*\u5206"
        r"(?:\s*\(\s*\d+\s*\u79d2\s*[\u524d\u5f8c]\s*\))?\s*$",
        "", value)
    value = re.sub(
        r"\s*\(\s*\d+\s*(?:\u79d2|\u5206|\u6642\u9593|\u65e5)"
        r"\s*[\u524d\u5f8c]\s*\)\s*$", "", value).strip()
    if _is_mail_time_line(value) or _is_css_fragment(value):
        return ""
    return value


def _sender_from_mail_body(body: str) -> str:
    """Sender from a fetched mail body's header lines
    (送信元: / 差出人: / From:), for entries whose inbox preview
    carried only subject + received time, no sender."""
    for line in (body or "").splitlines()[:40]:
        match = re.match(
            r"\s*(?:\u9001\u4fe1\u5143|\u5dee\u51fa\u4eba|From)"
            r"\s*[:\uff1a]\s*(.+)", line, flags=re.I)
        if match:
            sender = _clean_mail_sender(match.group(1))
            if sender:
                return sender[:120]
    return ""


def _kuku_entry_fields(segment_html: str,
                       known_emails: set[str]) -> dict:
    """Sender/subject/date/recipient from one inbox entry's HTML."""
    # Block tags separate sender/subject/time lines.
    segment_html = re.sub(
        r"(?is)</(?:div|tr|td|th|li|p|a)>|<br\s*/?>", "\n",
        segment_html)
    text = _strip_html(segment_html)
    # Clean each line (raw/escaped/truncated tags, attributes)
    # and drop markup-only and received-time lines, so neither
    # can be picked as subject or sender.
    lines = [_clean_mail_field(line) for line in text.splitlines()]
    lines = [line for line in lines
             if line and "[OK]" not in line
             and line not in ("-", "・", "未読", "既読")
             and not _is_mail_time_line(line)
             and not _is_css_fragment(line)
             and not _is_js_fragment(line)]
    emails = [e.lower() for e in _EMAIL_FIND_RE.findall(
        html.unescape(segment_html))]
    recipient = next((e for e in emails if e in known_emails), "")
    sender_email = next(
        (e for e in emails if e != recipient), "")
    date_match = _DATE_FIND_RE.search(text)
    date = date_match.group(0) if date_match else ""
    # Subject: longest line without an address/date in it.
    candidates = [
        line for line in lines
        if "@" not in line
        and not _is_mail_time_line(line)
        and not _is_css_fragment(line)
        and len(line) >= 3
    ]
    subject = max(candidates, key=len)[:200] if candidates else ""
    sender = sender_email
    for line in lines:
        if sender_email and sender_email in line.lower():
            name = re.sub(
                re.escape(sender_email), "", line, flags=re.I)
            name = name.strip(" \t\"'><()")
            if name and "@" not in name \
                    and not _is_mail_time_line(name) \
                    and not _is_css_fragment(name):
                sender = f"{name} <{sender_email}>"
            break
    if not sender:
        for line in lines:
            if (line != subject
                    and not _is_mail_time_line(line)
                    and not _is_css_fragment(line)
                    and (not recipient or recipient not in line.lower())):
                sender = line[:120]
                break
    # Preview = the entry's visible lines. When it already carries
    # the code, the sync can notify without a second body request.
    return {"sender": sender, "subject": subject,
            "date": date, "recipient": recipient,
            "preview": "\n".join(lines)[:1000]}


def parse_kuku_inbox(text: str,
                     known_emails: set[str] | None = None,
                     limit: int = 50) -> list[dict]:
    """Mail entries from the recv._ajax.php HTML. Entries embed
    openMailData('<num>','<key>',...) calls; sender/subject/date/
    recipient text sits in the HTML around each call. Robust to
    quote style and to the call preceding or following the text.

    Field extraction is regex-heavy and runs on the event loop
    every 1s poll: only the first `limit` entries (the sync only
    ever uses those) get extracted, however long the inbox HTML
    grows — parsing hundreds of old entries each second was pure
    OTP latency for everyone."""
    known = {e.lower() for e in (known_emails or set())}
    pattern = re.compile(
        r"openMailData\(\s*['\"]([^'\"]+)['\"]\s*,\s*['\"]([^'\"]*)['\"]")
    matches = list(pattern.finditer(text))
    if not matches:  # fallback: view links carrying num/key
        pattern = re.compile(
            r"recv\.view\.php\?[^\"'<>]*?num=([A-Za-z0-9_-]+)"
            r"[^\"'<>]*?key=([A-Za-z0-9_-]*)")
        matches = list(pattern.finditer(text))
    matches = matches[:limit]
    entries: list[dict] = []
    seen: set[str] = set()
    for i, match in enumerate(matches):
        num, key = match.group(1), match.group(2)
        if num in seen:
            continue
        seen.add(num)
        prev_end = matches[i - 1].end() if i else 0
        next_start = (matches[i + 1].start()
                      if i + 1 < len(matches) else len(text))
        # Visible text may sit before the script call (entry block
        # then <script>) or after it (onclick on the entry element).
        before = text[max(prev_end, match.start() - 2500):match.start()]
        after = text[match.end():min(next_start, match.end() + 2500)]
        fields = _kuku_entry_fields(before + "\n" + after, known)
        entries.append({"num": num, "key": key, **fields})
    return entries


def parse_kuku_mail_content(text: str) -> str:
    """Plain-text body from the smphone.app.recv.view.php HTML."""
    body = _strip_js_fragments(
        _strip_css_fragments(_strip_html(text)))
    body = body.replace("[OK]", " ")
    lines = [re.sub(r"[ \t]+", " ", line).strip()
             for line in body.splitlines()]
    cleaned: list[str] = []
    for line in lines:
        if line or (cleaned and cleaned[-1]):
            cleaned.append(line)
    return "\n".join(cleaned).strip()[:TEMP_MESSAGE_BODY_CAP]


def extract_temp_otp(subject: str, body: str) -> str | None:
    """4-8 digit OTP from a temp-mail message, reusing the Gmail
    extraction (which rejects years/amounts/dates)."""
    code = extract_verification_code(subject, body)
    if code and code.isdigit() and 4 <= len(code) <= 8:
        return code
    return None


def parse_kuku_login_credentials(text: str) -> tuple[str, str] | None:
    """Account ID + password from the ja.php account panel
    (#area_numberview / #area_passwordview_copy). Kuku.lu shows
    these so the same addresses can be restored/synced by logging
    in on the Kuku.lu app or website. None if not present."""
    id_match = re.search(
        r'id="area_numberview"[^>]*>\s*([^<\s]+)\s*<', text)
    pw_match = re.search(
        r'id="area_passwordview_copy"[^>]*>\s*([^<\s]+)\s*<', text)
    if not id_match or not pw_match:
        return None
    return id_match.group(1), pw_match.group(1)


class KukuClient:
    """Async Kuku.lu guest client. `transport` is injectable for
    tests: async (method, url, params, data, headers, cookies) ->
    (status, text, set_cookies_dict). A session is a plain dict
    {"cookies": {...}, "csrf": "..."} mutated in place as cookies
    rotate; the caller persists it (encrypted) after each use."""

    def __init__(self, transport=None, sleep=None):
        self._transport = transport or self._aiohttp_transport
        self._sleep = sleep or asyncio.sleep
        self._session = None

    def _get_session(self):
        """One shared session/connection pool for all Kuku calls.
        A fresh ClientSession per request meant a new TCP+TLS
        handshake on every 1-second Instant Check poll (and every
        menu action), which made the whole bot feel slow.
        DummyCookieJar: each user's cookies are passed explicitly
        per request, never stored/shared in the session."""
        if self._session is None or self._session.closed:
            timeout = aiohttp.ClientTimeout(
                total=KUKU_TIMEOUT_SECONDS)
            connector = aiohttp.TCPConnector(
                limit=64, limit_per_host=32, ttl_dns_cache=300,
                keepalive_timeout=120, force_close=False,
                enable_cleanup_closed=True)
            # trust_env: harmless on Railway, needed where a
            # proxy is set.
            self._session = aiohttp.ClientSession(
                timeout=timeout, trust_env=True,
                connector=connector,
                cookie_jar=aiohttp.DummyCookieJar())
        return self._session

    async def close(self) -> None:
        if self._session is not None and not self._session.closed:
            await self._session.close()
        self._session = None

    async def _aiohttp_transport(self, method, url, params, data,
                                 headers, cookies, timeout=None):
        session = self._get_session()
        request_timeout = (aiohttp.ClientTimeout(total=timeout)
                           if timeout is not None else None)
        async with session.request(
                method, url, params=params, data=data,
                headers=headers, cookies=cookies or None,
                timeout=request_timeout) as resp:
            text = await resp.text(errors="replace")
            set_cookies = {name: morsel.value
                           for name, morsel in resp.cookies.items()}
            return resp.status, text, set_cookies

    def _headers(self, ajax: bool = False,
                 no_cache: bool = False) -> dict:
        headers = {
            "User-Agent": KUKU_USER_AGENT,
            "Accept-Language": "ja-JP,ja;q=0.9",
            "Accept": "text/html,application/xhtml+xml",
            "Referer": f"{KUKU_BASE}/ja.php",
        }
        if ajax:
            headers["X-Requested-With"] = "XMLHttpRequest"
        if no_cache:
            headers["Cache-Control"] = "no-cache"
            headers["Pragma"] = "no-cache"
        return headers

    async def _request(self, sess: dict | None, method: str, path: str,
                       params: dict | None = None,
                       data: dict | None = None,
                       ajax: bool = True,
                       timeout: float | None = None,
                       no_cache: bool = False) -> str:
        cookies = dict(sess["cookies"]) if sess else {}
        try:
            if timeout is None:
                status, text, set_cookies = await self._transport(
                    method, f"{KUKU_BASE}{path}", params, data,
                    self._headers(ajax=ajax, no_cache=no_cache), cookies)
            else:
                status, text, set_cookies = await self._transport(
                    method, f"{KUKU_BASE}{path}", params, data,
                    self._headers(ajax=ajax, no_cache=no_cache), cookies,
                    timeout=timeout)
        except KukuError:
            raise
        except Exception as exc:
            raise KukuError(f"network error: {type(exc).__name__}") from exc
        if status in (403, 429) or _kuku_is_challenge(status, text):
            raise KukuChallenge("block/challenge page")
        if sess is not None and set_cookies:
            sess["cookies"].update(set_cookies)
            csrf = _kuku_parse_csrf(text)
            if csrf:
                sess["csrf"] = csrf
        if status >= 400:
            raise KukuError(f"HTTP {status}")
        return text

    async def _refresh_session(self, sess: dict) -> None:
        """Reload the account page so rotated cookies / a fresh
        CSRF token replace stale ones before a retry."""
        last_exc = None
        for path in ("/ja.php", "/index.php"):
            try:
                text = await self._request(sess, "GET", path,
                                           ajax=False)
            except KukuChallenge:
                raise
            except KukuError as exc:
                last_exc = exc
                continue
            csrf = _kuku_parse_csrf(text) or sess["cookies"].get(
                "cookie_csrf_token")
            if csrf:
                sess["csrf"] = csrf
            if sess.get("csrf") and \
                    "cookie_sessionhash" in sess["cookies"]:
                return
        if last_exc is not None and not sess.get("csrf"):
            raise last_exc

    async def create_session(self) -> dict:
        """Fresh guest session via the Japanese mobile flow.

        A brand-new user has no saved session to fall back on,
        so one transient network/5xx/empty-page response must
        not fail their first New Email tap: retry a few times,
        alternating the two entry pages and completing the
        session on the other page when only half of it (CSRF
        or session cookie) came back. A challenge page is
        never retried or bypassed."""
        last_exc: KukuError = KukuError(
            "session could not be created")
        for attempt, path in enumerate(
                ("/ja.php", "/index.php", "/ja.php", "/index.php")):
            sess: dict = {"cookies": {}, "csrf": ""}
            try:
                text = await self._request(sess, "GET", path,
                                           ajax=False)
                csrf = _kuku_parse_csrf(text) or sess["cookies"].get(
                    "cookie_csrf_token")
                if csrf:
                    sess["csrf"] = csrf
                if not sess["csrf"] or \
                        "cookie_sessionhash" not in sess["cookies"]:
                    await self._refresh_session(sess)
                if sess["csrf"] and \
                        "cookie_sessionhash" in sess["cookies"]:
                    return sess
                raise KukuError("session could not be created")
            except KukuChallenge:
                raise
            except KukuError as exc:
                last_exc = exc
            if attempt < 3:
                await self._sleep(0.4 * (attempt + 1))
        raise last_exc

    def _check_ok(self, text: str) -> None:
        if "[OK]" in text or text.strip().startswith("OK"):
            return
        lowered = text.lower()
        if ("login" in lowered and "password" in lowered) or \
                "session" in lowered and "expired" in lowered:
            raise KukuSessionDead("session expired")
        raise KukuError("unexpected response")

    async def create_address(self, sess: dict) -> str:
        """Auto address, retrying transient failures after a
        session/CSRF refresh (a stale token on a just-created
        session was failing new users outright)."""
        last_exc: KukuError = KukuError("address was not created")
        for attempt in range(3):
            try:
                text = await self._request(
                    sess, "GET", "/index.php", params={
                        "action": "addMailAddrByAuto", "nopost": "1",
                        "by_system": "1",
                        "csrf_token_check": sess["csrf"],
                        "recaptcha_token": "",
                    })
                match = re.search(
                    r"OK:([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+"
                    r"\.[A-Za-z]{2,})", text)
                if match:
                    return match.group(1).lower()
                self._check_ok(text)
                raise KukuError("address was not created")
            except KukuChallenge:
                raise
            except KukuError as exc:
                last_exc = exc
            if attempt < 2:
                await self._sleep(0.3 * (attempt + 1))
                try:
                    await self._refresh_session(sess)
                except KukuChallenge:
                    raise
                except KukuError:
                    pass
        raise last_exc

    async def list_domains(self, sess: dict) -> list[str]:
        """Available custom-address domains from the Kuku.lu form;
        falls back to a known list if the page shape changed."""
        try:
            text = await self._request(sess, "GET", "/ja.php",
                                       ajax=False)
            domains = parse_kuku_domains(text)
            if domains:
                return domains
        except KukuError:
            pass
        return list(KUKU_FALLBACK_DOMAINS)

    async def login_credentials(self, sess: dict) -> tuple[str, str]:
        """(account ID, password) for logging into the Kuku.lu
        app/website with this session's addresses. Read from the
        ja.php account panel; never logged."""
        for attempt in range(2):
            text = await self._request(sess, "GET", "/ja.php",
                                       ajax=False)
            creds = parse_kuku_login_credentials(text)
            if creds is not None:
                return creds
            if attempt == 0:
                await self._sleep(0.3)
                await self._refresh_session(sess)
        raise KukuError("login ID/password not found")

    async def _custom_address_exists(self, sess: dict,
                                     address: str) -> bool:
        """True if this session already owns ``address``. Used
        when a manual-add attempt failed transiently but may
        have created the address anyway: the retry's name
        check then says taken, and that must not be reported
        as someone else's address. A challenge propagates
        (back off, never bypass); other failures just mean
        "not verified"."""
        try:
            return address in [e.lower() for e, _n in
                               await self.list_addresses(sess)]
        except KukuChallenge:
            raise
        except KukuError:
            return False

    async def create_custom_address(self, sess: dict, name: str,
                                    domain: str) -> str:
        """Create name@domain via checkNewMailUser +
        addMailAddrByManual (the ja.php manual-address flow),
        retrying transient failures after a session/CSRF
        refresh like create_address does — one stale token
        used to kill Custom Email outright while New Email
        recovered. Raises KukuNameTaken (with Kuku.lu's digit
        suggestion) immediately when the name is already
        used on that domain, and KukuChallenge immediately
        on a block page (never retried or bypassed).
        Deterministic NG: replies (reserved word, bad
        characters, too long, taken) are not retried."""
        address = f"{name}@{domain}".lower()
        last_exc: KukuError = KukuError("address was not created")
        manual_attempted = False
        for attempt in range(3):
            try:
                text = await self._request(
                    sess, "GET", "/index.php", params={
                        "action": "checkNewMailUser", "nopost": "1",
                        "csrf_token_check": sess["csrf"],
                        "newdomain": domain, "newuser": name,
                    })
                text = text.strip()
                if text.startswith("OFFER:"):
                    if manual_attempted and \
                            await self._custom_address_exists(
                                sess, address):
                        return address
                    parts = text[len("OFFER:"):].split(",")
                    suggested = parts[1].strip().lower() \
                        if len(parts) > 1 and parts[1].strip() else None
                    raise KukuNameTaken(name, domain, suggested)
                if text.startswith("NG:"):
                    if manual_attempted and \
                            await self._custom_address_exists(
                                sess, address):
                        return address
                    exc = KukuError(_kuku_ng_message(text))
                    exc.deterministic = _kuku_ng_is_deterministic(text)
                    raise exc
                if text != "OK":
                    self._check_ok(text)
                    raise KukuError("name could not be checked")
                manual_attempted = True
                text = await self._request(
                    sess, "GET", "/index.php", params={
                        "action": "addMailAddrByManual", "nopost": "1",
                        "by_system": "1", "t": str(int(time.time())),
                        "csrf_token_check": sess["csrf"],
                        "newdomain": domain, "newuser": name,
                        "recaptcha_token": "",
                    })
                match = re.search(
                    r"OK:([A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+"
                    r"\.[A-Za-z]{2,})", text)
                if match:
                    return match.group(1).lower()
                if text.strip().startswith("NG:"):
                    ng_text = text.strip()
                    if await self._custom_address_exists(
                            sess, address):
                        return address
                    exc = KukuError(_kuku_ng_message(ng_text))
                    exc.deterministic = _kuku_ng_is_deterministic(
                        ng_text)
                    raise exc
                self._check_ok(text)
                raise KukuError("address was not created")
            except (KukuChallenge, KukuNameTaken):
                raise
            except KukuError as exc:
                if getattr(exc, "deterministic", False):
                    raise
                last_exc = exc
            if attempt < 2:
                await self._sleep(0.3 * (attempt + 1))
                try:
                    await self._refresh_session(sess)
                except KukuChallenge:
                    raise
                except KukuError:
                    pass
        raise last_exc

    async def list_addresses(self, sess: dict) -> list[tuple[str, str | None]]:
        text = await self._request(
            sess, "GET", "/smphone.app.index._addrlist.php", params={
                "t": str(int(time.time() * 1000)), "nopost": "1",
                "csrf_token_check": sess["csrf"],
            })
        self._check_ok(text)
        return parse_kuku_addrlist(text)

    async def delete_address(self, sess: dict, email_addr: str) -> bool:
        """Best-effort Kuku-side delete via delAddrList (identified
        from the page JS). False = could not delete on Kuku.lu;
        the caller still removes the local record."""
        try:
            addresses = await self.list_addresses(sess)
            num = next((n for e, n in addresses
                        if e == email_addr.lower()), None)
            if not num:
                return False
            text = await self._request(
                sess, "GET", "/smphone.app.index._addrlist.php", params={
                    "action": "delAddrList", "nopost": "1",
                    "num_list": num + ",",
                    "csrf_token_check": sess["csrf"],
                })
            remaining = [e for e, _n in parse_kuku_addrlist(text)]
            return email_addr.lower() not in remaining
        except KukuError:
            return False

    async def fetch_inbox(self, sess: dict,
                          query: str | None = None,
                          known_emails: set[str] | None = None) -> list[dict]:
        # Cache-buster + no-cache: a cached inbox response is a
        # silent 20-30s OTP delay even with 1s polling.
        params = {"nopost": "1", "csrf_token_check": sess["csrf"],
                  "t": str(int(time.time() * 1000))}
        if query:
            params["q"] = query
        text = await self._request(
            sess, "GET", "/recv._ajax.php", params=params,
            timeout=KUKU_POLL_TIMEOUT_SECONDS, no_cache=True)
        self._check_ok(text)
        # Regex-heavy parse off the event loop: with several
        # accounts polling every second it was stalling Gmail
        # forwarding and menu taps sharing the loop.
        return await asyncio.to_thread(
            parse_kuku_inbox, text, known_emails)

    async def fetch_mail_content(self, sess: dict, num: str,
                                 key: str) -> str:
        text = await self._request(
            sess, "POST", "/smphone.app.recv.view.php",
            data={"num": num, "key": key, "noscroll": "1"},
            timeout=KUKU_BODY_TIMEOUT_SECONDS, no_cache=True)
        return await asyncio.to_thread(parse_kuku_mail_content, text)


# One shared client; per-account sessions live encrypted in the DB.
KUKU_CLIENT = KukuClient()


def _temp_account_lock(st: BotState, uid: int,
                       account_id: int | None) -> asyncio.Lock:
    return st.temp_locks.setdefault(
        (uid, account_id or 0), asyncio.Lock())


@asynccontextmanager
async def _temp_lock(st: BotState, uid: int,
                     account_id: int | None = None):
    """Temporary Email serialisation, per account.

    account_id given (poller, inbox/read/delete of a known
    account, admin fetch): only that account's lock — every
    other account keeps polling in parallel.
    No account_id (menu action on the CURRENT account): the
    per-user menu lock (serialises menu taps, create/switch)
    plus the current account's lock (serialises against that
    account's poll, whose session cookies it shares). Other
    accounts' polls are never blocked by a menu action."""
    if account_id is not None:
        async with _temp_account_lock(st, uid, account_id):
            yield
        return
    async with _temp_account_lock(st, uid, 0):
        current = st.db.get_current_temp_account(uid)
        if current is None:
            yield
            return
        async with _temp_account_lock(st, uid, current["id"]):
            yield


def _save_temp_session(st: BotState, uid: int, sess: dict,
                       status: str = "active",
                       account_id: int | None = None) -> int:
    """Persist cookies/csrf to the account the session belongs
    to (sess['_account_id'], else current, else a new first
    account). Returns the account id."""
    if account_id is None:
        account_id = sess.get("_account_id")
    enc = st.fernet.encrypt(json.dumps(sess["cookies"]).encode("utf-8"))
    acct_id = st.db.set_temp_session(
        uid, enc, sess.get("csrf", ""), status, account_id=account_id)
    sess["_account_id"] = acct_id
    return acct_id


def _load_temp_session(st: BotState, uid: int,
                       account_id: int | None = None,
                       allow_deleted: bool = False) -> dict | None:
    """Stored session dict for the current (or given) account,
    or None if the user has none yet. Raises KukuSessionDead
    if it is marked dead / undecryptable. allow_deleted is for
    Admin credential fetch of a soft-deleted account."""
    row = st.db.get_temp_session(uid, account_id=account_id)
    if row is None:
        return None
    if row["status"] == "deleted" and not allow_deleted:
        raise KukuSessionDead("account deleted")
    if row["status"] not in ("active", "deleted"):
        raise KukuSessionDead("session marked dead")
    raw = st.decrypt(bytes(row["enc_cookies"]))
    if raw is None:
        st.db.set_temp_session_status(uid, "dead",
                                      account_id=row["id"])
        raise KukuSessionDead("session cookies unreadable")
    try:
        cookies = json.loads(raw)
    except ValueError:
        st.db.set_temp_session_status(uid, "dead",
                                      account_id=row["id"])
        raise KukuSessionDead("session cookies corrupt")
    return {"cookies": cookies, "csrf": row["csrf"] or "",
            "_account_id": row["id"]}


def _store_temp_credentials(st: BotState, account_id: int,
                            account_login_id: str,
                            password: str) -> None:
    """Keep Login ID/Password Fernet-encrypted on the account
    row, so Admin can still show it after the user deletes the
    account or its session dies. Never logged."""
    try:
        st.db.set_temp_account_credentials(
            account_id,
            st.fernet.encrypt(account_login_id.encode("utf-8")),
            st.fernet.encrypt(password.encode("utf-8")))
    except Exception:
        pass


def _stored_temp_credentials(st: BotState, row) -> tuple | None:
    if row is None or not row["enc_login_id"] \
            or not row["enc_login_password"]:
        return None
    login_id = st.decrypt(bytes(row["enc_login_id"]))
    password = st.decrypt(bytes(row["enc_login_password"]))
    if login_id is None or password is None:
        return None
    return login_id, password


async def _ensure_temp_session(st: BotState, uid: int,
                               client: KukuClient | None = None,
                               ) -> tuple[dict, bool]:
    """(session, created_now) for the CURRENT account; creates
    the first account when the user has none current. Caller
    must hold the per-user lock."""
    client = client or KUKU_CLIENT
    sess = _load_temp_session(st, uid)
    if sess is not None:
        return sess, False
    sess = await client.create_session()
    _save_temp_session(st, uid, sess)
    return sess, True


def _temp_state_key(st: BotState, uid: int,
                    account_id: int | None = None) -> tuple[int, int]:
    """Backoff key for one account (current account when not
    named): a challenge on one account must not silence the
    user's other accounts' OTP polls."""
    if account_id is not None:
        return (uid, account_id)
    current = st.db.get_current_temp_account(uid)
    return (uid, current["id"] if current is not None else 0)


def _temp_backoff(st: BotState, uid: int,
                  account_id: int | None = None) -> float:
    key = _temp_state_key(st, uid, account_id)
    fails = st.temp_failures.get(key, 0) + 1
    st.temp_failures[key] = fails
    delay = TEMP_POLL_BACKOFF_STEPS[
        min(fails - 1, len(TEMP_POLL_BACKOFF_STEPS) - 1)]
    st.temp_retry_after[key] = time.monotonic() + delay
    return delay


def _temp_transient_retry(st: BotState, uid: int,
                          account_id: int | None = None) -> float:
    """Retry a plain network/HTTP failure on the next poll tick.
    Only Cloudflare challenge/block responses earn a backoff —
    escalating a one-off timeout to a silence was a direct OTP
    delay. The failed request already burned its timeout, and
    the poller's own 1s cadence still gates the retry, so no
    extra second is added here."""
    st.temp_retry_after[_temp_state_key(st, uid, account_id)] = \
        time.monotonic()
    return 0


def _temp_clear_backoff(st: BotState, uid: int,
                        account_id: int | None = None) -> None:
    key = _temp_state_key(st, uid, account_id)
    st.temp_failures.pop(key, None)
    st.temp_retry_after.pop(key, None)


def _copy_button(label: str, value: str) -> InlineKeyboardButton:
    """Tap-to-copy button (copy_text); falls back to a no-op
    callback on very old python-telegram-bot versions."""
    if CopyTextButton is not None:
        return InlineKeyboardButton(
            label, copy_text=CopyTextButton(value[:256]))
    return InlineKeyboardButton(label, callback_data="temp:noop")


def temp_poll_interval(st: BotState, uid: int) -> int:
    """Per-user inbox check interval from their toggle."""
    return (TEMP_POLL_INSTANT_SECONDS
            if st.db.get_temp_instant_check(uid)
            else TEMP_POLL_SLOW_SECONDS)


def temp_instant_button_label(st: BotState, uid: int) -> str:
    return ("⚡ Instant Check: ON"
            if st.db.get_temp_instant_check(uid)
            else "⚡ Instant Check: OFF (60s)")


async def temp_instant_off_ask(update: Update, context):
    """Turning Instant Check OFF needs confirmation: codes would
    only be checked every 60 seconds instead of instantly."""
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton("⚠️ Yes, Turn OFF",
                              callback_data="temp:instantoff")],
        [InlineKeyboardButton("⚡ Keep Instant ON",
                              callback_data="temp:instantkeep")],
        [home_button()],
    ])
    await _temp_show(
        update, context,
        "⚡ <b>Turn OFF Instant Check?</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "OTP codes will only be checked every <b>60 seconds</b> "
        "instead of instantly, so codes may arrive late.\n\n"
        "Keep Instant Check <b>ON</b> for instant codes.",
        keyboard, edit=True)


def temp_menu_keyboard(st: BotState, uid: int) -> InlineKeyboardMarkup:
    rows = [
        [InlineKeyboardButton("➕ New Email", callback_data="temp:new"),
         InlineKeyboardButton("🎨 Custom Email",
                              callback_data="temp:custom")],
        [InlineKeyboardButton("📬 My Emails", callback_data="temp:list"),
         InlineKeyboardButton("📨 Inbox", callback_data="temp:inbox")],
        [InlineKeyboardButton("🕘 OTP History",
                              callback_data="temp:history"),
         InlineKeyboardButton("🔄 Refresh Inbox",
                              callback_data="temp:refresh")],
        [InlineKeyboardButton("🔑 Login ID/Password",
                              callback_data="temp:logininfo")],
        [InlineKeyboardButton(temp_instant_button_label(st, uid),
                              callback_data="temp:instant")],
    ]
    session_row = st.db.get_temp_session(uid)
    if session_row is not None and session_row["status"] != "active":
        rows.append([InlineKeyboardButton(
            "♻️ Recreate Session", callback_data="temp:recreate")])
    rows.append([howto_button("tempemail")])
    rows.append([home_button()])
    return InlineKeyboardMarkup(rows)


def _temp_menu_text(st: BotState, uid: int) -> str:
    count = st.db.count_temp_emails(uid)
    text = TEMP_MENU_TEXT + f"\n\n<b>Your addresses:</b> {count}"
    session_row = st.db.get_temp_session(uid)
    if session_row is not None:
        text += (f"\n<b>Current account:</b> "
                 f"{html.escape(session_row['name'])} "
                 "(switch in 🔑 Login ID/Password)")
    if session_row is not None and session_row["status"] != "active":
        text += ("\n\n⚠️ Your session stopped working. "
                 "Tap ♻️ Recreate Session — a new account will "
                 "be created and the old one stays in "
                 "🔑 Login ID/Password.")
    return text


async def _temp_show(update: Update, context, text: str,
                     keyboard: InlineKeyboardMarkup | None = None,
                     edit: bool = False,
                     ttl=_DEFAULT_TTL,
                     menu: bool = True):
    # Every screen/prompt shown through here (Temporary Email,
    # admin screens, search/transfer/lock prompts, ...) counts
    # in latest-1 retention by default: a new screen/prompt
    # deletes the previous menu/prompt instead of piling up.
    if keyboard is not None:
        keyboard = ensure_back_home(keyboard)
    if edit and update.callback_query is not None:
        try:
            return await edit_reply(
                update, context, text, ttl=ttl, menu=menu,
                parse_mode=ParseMode.HTML, reply_markup=keyboard)
        except BadRequest:
            return None  # e.g. message not modified on refresh
    return await send_reply(
        update, context, text, ttl=ttl, menu=menu,
        parse_mode=ParseMode.HTML, reply_markup=keyboard)


async def show_temp_menu(update: Update, context,
                         edit: bool = False) -> None:
    st = state(context)
    uid = user_id(update)
    await _temp_show(update, context, _temp_menu_text(st, uid),
                     temp_menu_keyboard(st, uid), edit=edit, menu=True)


async def cmd_tempemail(update: Update,
                        context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    await show_temp_menu(update, context)


def _temp_error_text(exc: Exception,
                     action: str = "New Email") -> str:
    if isinstance(exc, KukuChallenge):
        return ("⚠️ Temporary Email is temporarily busy. "
                "Please wait a few minutes and try again — "
                "your addresses are safe.")
    if isinstance(exc, KukuSessionDead):
        return ("⚠️ This account's session stopped working. Tap "
                "♻️ Recreate Session in the Temporary Email menu "
                "to create a new account, or switch account in "
                "🔑 Login ID/Password. The old account stays "
                "saved there.")
    return ("⚠️ Temporary Email could not be reached just now. "
            f"Please tap {action} again in a minute.")


async def _temp_handle_error(update: Update, context, uid: int,
                             exc: Exception, edit: bool = False,
                             action: str = "New Email") -> None:
    st = state(context)
    if isinstance(exc, KukuSessionDead):
        st.db.set_temp_session_status(uid, "dead")
    elif isinstance(exc, KukuChallenge):
        _temp_backoff(st, uid)
    log.info("Temp email error user %s: %s", uid, type(exc).__name__)
    await _temp_show(update, context, _temp_error_text(exc, action),
                     temp_menu_keyboard(st, uid), edit=edit)


async def temp_new_email(update: Update, context) -> None:
    st = state(context)
    uid = user_id(update)
    send_typing(update, context)
    async with _temp_lock(st, uid):
        try:
            sess, created = await _ensure_temp_session(st, uid)
            address = None
            if created:
                # A fresh Kuku session already owns a default
                # address; use it instead of creating a second one.
                try:
                    existing = [e for e, _n in
                                await KUKU_CLIENT.list_addresses(sess)]
                except KukuChallenge:
                    raise
                except KukuError:
                    existing = []  # fall through to create_address
                saved = {r["email"].lower()
                         for r in st.db.list_temp_emails(uid)}
                address = next(
                    (e for e in existing if e not in saved), None)
            if address is None:
                address = await KUKU_CLIENT.create_address(sess)
            _save_temp_session(st, uid, sess)
            _temp_clear_backoff(st, uid)
            st.db.add_temp_email(uid, address)
            st.track_email_used(uid, address, "temp")
            if created:
                # Baseline: save mail already in the fresh inbox
                # silently so it is not pushed as "new".
                try:
                    await _temp_sync_inbox(
                        st, uid, sess, notify_app=None,
                        baseline=True,
                        account_id=sess.get("_account_id"))
                    _save_temp_session(st, uid, sess)
                except KukuError:
                    pass
        except KukuError as exc:
            await _temp_handle_error(update, context, uid, exc, edit=True)
            return
    count = st.db.count_temp_emails(uid)
    keyboard = InlineKeyboardMarkup([
        [_copy_button("📋 Copy Email", address)],
        [InlineKeyboardButton("📨 Inbox", callback_data="temp:inbox"),
         InlineKeyboardButton("➕ New Email", callback_data="temp:new")],
        [InlineKeyboardButton("⬅️ Temporary Email Menu",
                              callback_data="temp:menu")],
    ])
    # Result is a NEW message below (not an edit); _temp_show
    # tracks it for latest-1 retention, which deletes the old
    # menu/prompt message it came from.
    await _temp_show(
        update, context,
        "✅ <b>New temporary email</b> "
        f"({count} total)\n\n"
        f"<code>{html.escape(address)}</code>\n\n"
        "Tap the address to copy it. Mail and OTP codes sent here "
        "will appear in this chat automatically.",
        keyboard, edit=False)


def _fmt_temp_date(iso_text: str) -> str:
    try:
        moment = datetime.fromisoformat(iso_text)
        return moment.strftime("%Y-%m-%d %H:%M UTC")
    except (ValueError, TypeError):
        return iso_text or ""


async def temp_custom_ask(update: Update, context) -> None:
    st = state(context)
    uid = user_id(update)
    st.set_pending(uid, "temp_custom_name")
    keyboard = InlineKeyboardMarkup([[InlineKeyboardButton(
        "❌ Cancel", callback_data="temp:menu")]])
    await _temp_show(
        update, context,
        "🎨 <b>Custom Email</b>\n\n"
        "Send the name you want (the part before @), "
        "e.g. <code>salauddin79</code>.\n"
        f"Letters, numbers, dot, underscore, hyphen — "
        f"max {TEMP_CUSTOM_NAME_MAX} characters. "
        "Then pick a domain. /cancel to stop.",
        keyboard, edit=True)


def _temp_domain_keyboard(domains: list[str],
                          page: int) -> InlineKeyboardMarkup:
    pages = max(1, (len(domains) + TEMP_DOMAINS_PER_PAGE - 1)
                // TEMP_DOMAINS_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    start = page * TEMP_DOMAINS_PER_PAGE
    rows = [[InlineKeyboardButton(
        f"@{domain}", callback_data=f"temp:cdom:{start + i}")]
        for i, domain in enumerate(
            domains[start:start + TEMP_DOMAINS_PER_PAGE])]
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev", callback_data=f"temp:cdompage:{page - 1}"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton(
            "Next ➡️", callback_data=f"temp:cdompage:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton(
        "❌ Cancel", callback_data="temp:menu")])
    return InlineKeyboardMarkup(rows)


async def _temp_show_domains(update: Update, context, name: str,
                             domains: list[str], page: int = 0,
                             edit: bool = False) -> None:
    pages = max(1, (len(domains) + TEMP_DOMAINS_PER_PAGE - 1)
                // TEMP_DOMAINS_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    await _temp_show(
        update, context,
        f"✏️ <b>{html.escape(name)}@…</b>\n\n"
        f"Pick a domain ({len(domains)} available, "
        f"page {page + 1}/{pages}):",
        _temp_domain_keyboard(domains, page), edit=edit)


async def finish_temp_custom_name(update: Update, context,
                                  raw: str) -> None:
    st = state(context)
    uid = user_id(update)
    name, error = validate_custom_name(raw)
    if error:
        st.set_pending(uid, "temp_custom_name")  # stay, let them retry
        await _temp_show(update, context, f"❌ {error}\n\n"
                         "Send another name, or /cancel.",
                         InlineKeyboardMarkup([[InlineKeyboardButton(
                             "❌ Cancel", callback_data="temp:menu")]]))
        return
    send_typing(update, context)
    domains = list(KUKU_FALLBACK_DOMAINS)
    try:
        async with _temp_lock(st, uid):
            sess, _created = await _ensure_temp_session(st, uid)
            domains = await KUKU_CLIENT.list_domains(sess)
            _save_temp_session(st, uid, sess)
    except KukuError as exc:
        st.clear_pending(uid)
        await _temp_handle_error(update, context, uid, exc,
                                 action="Custom Email")
        return
    st.set_pending(uid, "temp_custom_domain",
                   {"name": name, "domains": domains})
    await _temp_show_domains(update, context, name, domains)


async def temp_custom_create(update: Update, context, name: str,
                             domain: str) -> None:
    st = state(context)
    uid = user_id(update)
    st.clear_pending(uid)
    address = f"{name}@{domain}"
    if any(r["email"].lower() == address
           for r in st.db.list_temp_emails(uid)):
        await _temp_show(
            update, context,
            f"ℹ️ You already have <code>{html.escape(address)}</code> "
            "in 📬 My Emails.",
            temp_menu_keyboard(st, uid), edit=True)
        return
    send_typing(update, context)
    async with _temp_lock(st, uid):
        try:
            sess, created = await _ensure_temp_session(st, uid)
            address = await KUKU_CLIENT.create_custom_address(
                sess, name, domain)
            _save_temp_session(st, uid, sess)
            _temp_clear_backoff(st, uid)
            st.db.add_temp_email(uid, address)
            st.track_email_used(uid, address, "temp")
            if created:
                try:
                    await _temp_sync_inbox(
                        st, uid, sess, notify_app=None,
                        baseline=True,
                        account_id=sess.get("_account_id"))
                    _save_temp_session(st, uid, sess)
                except KukuError:
                    pass
        except KukuNameTaken as exc:
            buttons = []
            if exc.suggested:
                st.set_pending(uid, "temp_custom_suggest",
                               {"name": exc.suggested,
                                "domain": domain})
                buttons.append([InlineKeyboardButton(
                    f"✅ Use {exc.suggested}@{domain}",
                    callback_data="temp:csuggest")])
            buttons.append([InlineKeyboardButton(
                "🎨 Try another name", callback_data="temp:custom")])
            buttons.append([InlineKeyboardButton(
                "⬅️ Temporary Email Menu", callback_data="temp:menu")])
            await _temp_show(
                update, context,
                f"❌ <code>{html.escape(name)}@{html.escape(domain)}"
                "</code> is already taken.\n\n"
                + (f"Suggested name: <code>{html.escape(exc.suggested)}"
                   f"@{html.escape(domain)}</code> — use that, or try "
                   "another name." if exc.suggested else
                   "Try another name or domain."),
                InlineKeyboardMarkup(buttons), edit=True)
            return
        except KukuError as exc:
            await _temp_handle_error(update, context, uid, exc,
                                     edit=True, action="Custom Email")
            return
    count = st.db.count_temp_emails(uid)
    keyboard = InlineKeyboardMarkup([
        [_copy_button("📋 Copy Email", address)],
        [InlineKeyboardButton("📨 Inbox", callback_data="temp:inbox"),
         InlineKeyboardButton("🎨 Custom Email",
                              callback_data="temp:custom")],
        [InlineKeyboardButton("⬅️ Temporary Email Menu",
                              callback_data="temp:menu")],
    ])
    await _temp_show(
        update, context,
        "✅ <b>Custom temporary email</b> "
        f"({count} total)\n\n"
        f"<code>{html.escape(address)}</code>\n\n"
        "Tap the address to copy it. Mail and OTP codes sent here "
        "will appear in this chat automatically.",
        keyboard, edit=True)


async def temp_my_emails(update: Update, context,
                         page: int = 0) -> None:
    st = state(context)
    uid = user_id(update)
    rows = st.db.list_temp_emails(uid)
    if not rows:
        await _temp_show(
            update, context,
            "📬 <b>My Emails</b>\n\nYou have no temporary emails yet. "
            "Tap ➕ New Email to create one.",
            temp_menu_keyboard(st, uid), edit=True)
        return
    pages = max(1, (len(rows) + TEMP_EMAILS_PER_PAGE - 1)
                // TEMP_EMAILS_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    start = page * TEMP_EMAILS_PER_PAGE
    page_rows = rows[start:start + TEMP_EMAILS_PER_PAGE]
    lines = [f"📬 <b>My Emails ({len(rows)} total"
             + (f", page {page + 1}/{pages}" if pages > 1 else "")
             + ")</b>", ""]
    buttons = []
    for i, row in enumerate(page_rows, start + 1):
        lines.append(
            f"{i}. <code>{html.escape(row['email'])}</code>\n"
            f"    created {_fmt_temp_date(row['created_at'])}")
        buttons.append([InlineKeyboardButton(
            f"{i}. {row['email']}",
            callback_data=f"temp:email:{row['id']}")])
    lines.append("\nTap an address for copy / inbox / delete.")
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev", callback_data=f"temp:list:{page - 1}"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton(
            "Next ➡️", callback_data=f"temp:list:{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([InlineKeyboardButton(
        "⬅️ Temporary Email Menu", callback_data="temp:menu")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True)

async def temp_email_detail(update: Update, context,
                            email_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    row = st.db.get_temp_email(uid, email_id)
    if row is None:
        await temp_my_emails(update, context)
        return
    keyboard = InlineKeyboardMarkup([
        [_copy_button("📋 Copy Email", row["email"])],
        [InlineKeyboardButton(
            "📨 Inbox", callback_data=f"temp:inbox:{row['id']}"),
         InlineKeyboardButton(
            "🗑 Delete", callback_data=f"temp:del:{row['id']}")],
        [InlineKeyboardButton("⬅️ 📬 My Emails",
                              callback_data="temp:list")],
    ])
    await _temp_show(
        update, context,
        f"📧 <code>{html.escape(row['email'])}</code>\n"
        f"Created {_fmt_temp_date(row['created_at'])}",
        keyboard, edit=True)


async def temp_delete_ask(update: Update, context,
                          email_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    row = st.db.get_temp_email(uid, email_id)
    if row is None:
        await temp_my_emails(update, context)
        return
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton(
            "✅ Yes, delete",
            callback_data=f"temp:delconfirm:{row['id']}"),
        InlineKeyboardButton(
            "❌ Cancel", callback_data=f"temp:email:{row['id']}"),
    ]])
    await _temp_show(
        update, context,
        f"🗑 Delete <code>{html.escape(row['email'])}</code>?\n\n"
        "It will be removed here (best effort). "
        "Mail already received stays in your OTP History.",
        keyboard, edit=True)


async def temp_delete_confirm(update: Update, context,
                              email_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    row = st.db.get_temp_email(uid, email_id)
    if row is None:
        await temp_my_emails(update, context)
        return
    address = row["email"]
    kuku_deleted = False
    async with _temp_lock(st, uid, row["account_id"] or None):
        try:
            sess = _load_temp_session(
                st, uid, account_id=row["account_id"] or None)
            if sess is not None:
                kuku_deleted = await KUKU_CLIENT.delete_address(
                    sess, address)
                _save_temp_session(st, uid, sess)
        except KukuError:
            pass  # local delete still proceeds
        st.db.delete_temp_email(uid, email_id)
    note = ("Deleted." if kuku_deleted else
            "Removed from this bot. Full deletion could not "
            "be confirmed, so the address may still exist "
            "but you will no longer receive its mail here.")
    await _temp_show(
        update, context,
        f"🗑 <code>{html.escape(address)}</code>\n{note}",
        temp_menu_keyboard(st, uid), edit=True)


def _temp_message_line(row) -> str:
    sender = (_clean_mail_sender(row["sender"] or "")
              or "Unknown sender")[:60]
    subject = (_clean_mail_field(row["subject"] or "")
               or "(no subject)")[:80]
    date = _fmt_temp_date(row["received_at"]) \
        if "T" in (row["received_at"] or "") else (row["received_at"] or "")
    line = (f"<b>{html.escape(subject)}</b>\n"
            f"    from {html.escape(sender)}")
    if date:
        line += f" · {html.escape(date)}"
    if row["otp"]:
        line += f"\n    🔑 OTP: <code>{html.escape(row['otp'])}</code>"
    return line


async def temp_inbox(update: Update, context,
                     email_id: int | None = None,
                     refresh: bool = False) -> None:
    st = state(context)
    uid = user_id(update)
    email_row = (st.db.get_temp_email(uid, email_id)
                 if email_id is not None else None)
    if email_id is not None and email_row is None:
        await temp_my_emails(update, context)
        return
    warning = ""
    sync_account = (email_row["account_id"] or None
                    if email_row is not None else None)
    if st.db.get_temp_session(uid, account_id=sync_account) \
            is not None:
        send_typing(update, context)
        async with _temp_lock(st, uid, sync_account):
            try:
                sess = _load_temp_session(
                    st, uid, account_id=sync_account)
                if sess is not None:
                    # Notify from this sync too: saving with
                    # notify_app=None left the OTP waiting for
                    # the next poll behind this very lock.
                    await _temp_sync_inbox(
                        st, uid, sess,
                        notify_app=getattr(context, "application", None),
                        account_id=sess.get("_account_id"))
                    _save_temp_session(st, uid, sess)
                    _temp_clear_backoff(st, uid, sync_account)
            except KukuError as exc:
                if isinstance(exc, KukuSessionDead):
                    st.db.set_temp_session_status(
                        uid, "dead", account_id=sync_account)
                elif isinstance(exc, KukuChallenge):
                    _temp_backoff(st, uid, sync_account)
                warning = ("\n\n⚠️ " + _temp_error_text(exc)
                           + " Showing saved mail.")
    rows = st.db.list_temp_messages(
        uid, email=email_row["email"] if email_row else None, limit=20)
    title = ("📨 <b>Inbox</b>" if email_row is None else
             f"📨 <b>Inbox</b> — <code>"
             f"{html.escape(email_row['email'])}</code>")
    if refresh:
        title = "🔄 " + title
    if not rows:
        text = (title + "\n\nNo mail yet. Send mail to your "
                "temporary address and it will appear here "
                f"(auto-checked every "
                f"{temp_poll_interval(st, uid)} second"
                f"{'s' if temp_poll_interval(st, uid) != 1 else ''})."
                + warning)
        buttons = [[InlineKeyboardButton(
            "🔄 Refresh Inbox", callback_data="temp:refresh")],
            [InlineKeyboardButton("⬅️ Temporary Email Menu",
                                  callback_data="temp:menu")]]
        await _temp_show(update, context, text,
                         InlineKeyboardMarkup(buttons), edit=True)
        return
    lines = [title, ""]
    buttons = []
    for i, row in enumerate(rows, 1):
        lines.append(f"{i}. " + _temp_message_line(row))
        if email_row is None and row["email"]:
            lines.append(f"    to {html.escape(row['email'])}")
        label = (_clean_mail_field(row["subject"] or "")
                 or _clean_mail_sender(row["sender"] or "")
                 or "Mail")[:40]
        buttons.append([InlineKeyboardButton(
            f"{i}. {label}", callback_data=f"temp:msg:{row['id']}")])
    buttons.append([
        InlineKeyboardButton("🔄 Refresh Inbox",
                             callback_data="temp:refresh"),
        InlineKeyboardButton("⬅️ Menu", callback_data="temp:menu")])
    await _temp_show(update, context, "\n".join(lines) + warning,
                     InlineKeyboardMarkup(buttons), edit=True)


async def temp_read_message(update: Update, context,
                            message_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    row = st.db.get_temp_message(uid, message_id)
    if row is None:
        await temp_inbox(update, context)
        return
    body = row["body"] or ""
    if not body:
        async with _temp_lock(st, uid, row["account_id"] or None):
            try:
                sess = _load_temp_session(
                    st, uid, account_id=row["account_id"] or None)
                if sess is not None:
                    body = await KUKU_CLIENT.fetch_mail_content(
                        sess, row["kuku_num"], row["kuku_key"] or "")
                    _save_temp_session(st, uid, sess)
                    otp = row["otp"] or extract_temp_otp(
                        row["subject"] or "", body)
                    st.db.update_temp_message_body(
                        uid, message_id, body, otp)
                    row = st.db.get_temp_message(uid, message_id)
            except KukuError as exc:
                await _temp_handle_error(update, context, uid, exc,
                                         edit=True)
                return
    lines = [f"📧 <b>{html.escape(_clean_mail_field(row['subject'] or '') or '(no subject)')}</b>",
             f"From: {html.escape(_clean_mail_sender(row['sender'] or '') or _sender_from_mail_body(body) or project_from_mail('', row['subject']) or 'Unknown')}"]
    if row["email"]:
        lines.append(f"To: <code>{html.escape(row['email'])}</code>")
    if row["received_at"]:
        lines.append(f"Date: {html.escape(_fmt_temp_date(row['received_at']) if 'T' in row['received_at'] else row['received_at'])}")
    if row["otp"]:
        lines.append(f"\n🔑 OTP: <code>{html.escape(row['otp'])}</code>")
    lines.append("\n" + html.escape((body or "(empty message)")[:3000]))
    buttons = []
    if row["otp"]:
        buttons.append([_copy_button("📋 Copy OTP", row["otp"])])
    buttons.append([
        InlineKeyboardButton("📨 Inbox", callback_data="temp:inbox"),
        InlineKeyboardButton("⬅️ Menu", callback_data="temp:menu")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True,
                     ttl=CODE_MESSAGE_TTL_SECONDS)


async def temp_otp_history(update: Update, context) -> None:
    st = state(context)
    uid = user_id(update)
    rows = st.db.list_temp_otp_history(uid, limit=20)
    if not rows:
        await _temp_show(
            update, context,
            "🕘 <b>OTP History</b>\n\nNo OTP codes received yet. "
            "Codes sent to your temporary emails will be kept here "
            "even after a newer OTP replaces the last one.",
            temp_menu_keyboard(st, uid), edit=True)
        return
    lines = ["🕘 <b>OTP History</b>", ""]
    for row in rows:
        date = _fmt_temp_date(row["received_at"]) \
            if "T" in (row["received_at"] or "") \
            else (row["received_at"] or "")
        lines.append(
            f"<code>{html.escape(row['otp'])}</code> — "
            f"{html.escape((_clean_mail_field(row['subject'] or '') or _clean_mail_sender(row['sender'] or ''))[:50])}\n"
            f"    {html.escape(row['email'] or '')} · "
            f"{html.escape(date)}")
    buttons = [[InlineKeyboardButton(
        "⬅️ Temporary Email Menu", callback_data="temp:menu")]]
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True,
                     ttl=CODE_MESSAGE_TTL_SECONDS)


async def temp_recreate_ask(update: Update, context) -> None:
    st = state(context)
    uid = user_id(update)
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton("✅ Yes, create new account",
                             callback_data="temp:recreateconfirm"),
        InlineKeyboardButton("❌ Cancel", callback_data="temp:menu"),
    ]])
    await _temp_show(
        update, context,
        "♻️ <b>Create a new account?</b>\n\n"
        "Your current session stopped working. A fresh account "
        "with a new address will be created and become current. "
        "The old account stays saved in "
        "🔑 Login ID/Password — you can switch back or delete "
        "it there. OTP History is kept.",
        keyboard, edit=True)


async def temp_recreate_confirm(update: Update, context) -> None:
    await temp_create_account(update, context)


def _login_pass_hash(raw: str) -> str:
    normalized = re.sub(r"[^A-Za-z0-9]", "", raw or "").upper()
    return hashlib.sha256(
        f"{ENCRYPTION_KEY}:{normalized}".encode()).hexdigest()


def generate_login_passcode(st: BotState) -> str:
    """Random one-time password; only its hash is stored."""
    code = "".join(secrets.choice(_LOGIN_PASS_ALPHABET)
                   for _ in range(LOGIN_PASS_LENGTH))
    st.db.create_login_passcode(_login_pass_hash(code))
    return code


async def _send_generated_passcode(
        update: Update, context, edit: bool = False,
        back_label: str = "⬅️ Main Menu",
        back_callback: str = "temp:main") -> None:
    code = generate_login_passcode(state(context))
    text = ("🔑 <b>One-time login password</b>\n\n"
            f"<code>{code}</code>\n\n"
            "Send this to the user. When the bot Lock is ON, "
            "entering it once unlocks the bot for that user "
            "permanently (until you Reset). The password itself "
            "is single-use, no expiry — valid until used.")
    keyboard = InlineKeyboardMarkup([
        [_copy_button("📋 Copy Password", code)],
        [InlineKeyboardButton(back_label,
                              callback_data=back_callback)]])
    await _temp_show(update, context, text, keyboard, edit=edit,
                     ttl=MESSAGE_TTL_SECONDS)


async def cmd_genpass(update: Update,
                      context: ContextTypes.DEFAULT_TYPE):
    """Owner only: random one-time User Pass for the bot Lock."""
    if not is_owner(user_id(update)):
        await send_reply(update, context,
                         "This command is not available.")
        return
    await _send_generated_passcode(update, context)


async def cmd_resetpass(update: Update,
                        context: ContextTypes.DEFAULT_TYPE):
    """Owner only: clear permanent bot-Lock unlocks.
    /resetpass all clears everyone; /resetpass <user_id> one
    user. When the Lock is ON they then need a fresh /genpass
    password."""
    if not is_owner(user_id(update)):
        await send_reply(update, context,
                         "This command is not available.")
        return
    args = list(context.args or [])
    db = state(context).db
    if len(args) == 1 and args[0].lower() == "all":
        n = db.reset_login_unlock()
        await send_reply(
            update, context,
            f"🔒 Bot access reset for <b>all</b> users "
            f"({n} unlocked user(s) locked again). "
            "Unused passwords cancelled — generate a new one "
            "with /genpass for whoever needs access.",
            parse_mode=ParseMode.HTML)
    elif len(args) == 1 and args[0].isdigit():
        target = int(args[0])
        n = db.reset_login_unlock(target)
        await send_reply(
            update, context,
            f"🔒 Bot access reset for user <code>{target}</code>"
            + (" (was unlocked, now locked again)."
               if n else " (was not unlocked).")
            + " They need a new /genpass password.",
            parse_mode=ParseMode.HTML)
    else:
        await send_reply(
            update, context,
            "Usage: /resetpass all — clear all permanent unlocks\n"
            "/resetpass &lt;user_id&gt; — clear one user's unlock",
            parse_mode=ParseMode.HTML)


def is_bot_locked_for(st: BotState, uid: int) -> bool:
    """Bot Lock: ON (Admin Setup -> Lock) blocks normal users
    from every menu/icon until they enter a one-time User Pass
    once (permanent unlock until owner Reset). Lock OFF = free
    for everyone. The owner always bypasses."""
    return (st.db.get_bot_lock() and not is_owner(uid)
            and not st.db.is_login_unlocked(uid))


async def show_bot_lock_gate(update: Update, context,
                             edit: bool = False) -> None:
    state(context).set_pending(user_id(update), "bot_lock_pass")
    await _temp_show(
        update, context,
        "🔒 <b>Bot Locked</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "This bot needs a one-time password. Entering it once "
        "unlocks the bot for you permanently.\n"
        f"Ask the admin <b>@{html.escape(OWNER_USERNAME)}</b> "
        "for the password, then send it here.",
        None, edit=edit)


async def ensure_bot_unlocked(update: Update, context,
                              edit: bool = False) -> bool:
    """True if this user may use the bot now; otherwise show the
    password prompt (answering the callback first) and False."""
    if not is_bot_locked_for(state(context), user_id(update)):
        return True
    if update.callback_query is not None:
        try:
            await update.callback_query.answer()
        except Exception:
            pass
    await show_bot_lock_gate(update, context, edit=edit)
    return False


async def finish_bot_lock_pass(update: Update, context,
                               raw: str) -> None:
    st = state(context)
    uid = user_id(update)
    asyncio.create_task(delete_message_quietly(update, context))
    if st.db.login_gate_locked(uid):
        st.clear_pending(uid)
        await send_reply(
            update, context,
            "⛔ Too many wrong attempts. Please wait 10 minutes, "
            f"then ask @{html.escape(OWNER_USERNAME)} for a "
            "new password.",
            parse_mode=ParseMode.HTML)
        return
    if st.db.consume_login_passcode(_login_pass_hash(raw), uid):
        st.clear_pending(uid)
        st.db.login_gate_reset(uid)
        st.db.set_login_unlocked(uid)
        await send_reply(
            update, context,
            "✅ <b>Unlocked!</b> The bot is now open for you "
            "permanently.\n\nUse the menu buttons below.",
            parse_mode=ParseMode.HTML, menu=True,
            reply_markup=main_reply_keyboard(uid))
        return
    locked = st.db.login_gate_fail(uid)
    if locked:
        st.clear_pending(uid)
        await send_reply(
            update, context,
            "⛔ Wrong password — too many attempts. Wait "
            f"10 minutes, then ask @{html.escape(OWNER_USERNAME)} "
            "for a new password.",
            parse_mode=ParseMode.HTML)
    else:
        st.set_pending(uid, "bot_lock_pass")
        await send_prompt(
            update, context,
            "❌ Wrong password. Send the correct one-time "
            f"password from @{html.escape(OWNER_USERNAME)}.",
            parse_mode=ParseMode.HTML)


TEMP_ACCOUNTS_PER_PAGE = 10


def _temp_account_label(row) -> str:
    mark = "✅ " if row["is_current"] else ""
    dead = " · ⚠️ stopped" if row["status"] == "dead" else ""
    return (f"{mark}{row['name']} · "
            f"{row['email_count']} email(s){dead}")[:60]


def _temp_login_keyboard(st: BotState, uid: int,
                         page: int = 0) -> InlineKeyboardMarkup:
    """Create New Account + old accounts list (tap = switch),
    rename/delete for the current account. Unlimited accounts,
    10 per page."""
    accounts = st.db.list_temp_accounts(uid)
    current = st.db.get_current_temp_account(uid)
    rows = [[InlineKeyboardButton(
        "➕ Create New Account", callback_data="temp:acctnew")]]
    if current is not None:
        rows.append([
            InlineKeyboardButton(
                "✏️ Rename Account",
                callback_data=f"temp:acctrename:{current['id']}"),
            InlineKeyboardButton(
                "🗑 Delete Account",
                callback_data=f"temp:acctdel:{current['id']}")])
    pages = max(1, -(-len(accounts) // TEMP_ACCOUNTS_PER_PAGE))
    page = min(max(page, 0), pages - 1)
    start = page * TEMP_ACCOUNTS_PER_PAGE
    for row in accounts[start:start + TEMP_ACCOUNTS_PER_PAGE]:
        rows.append([InlineKeyboardButton(
            _temp_account_label(row),
            callback_data=f"temp:acctswitch:{row['id']}")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev", callback_data=f"temp:acctpage:{page - 1}"))
    if page + 1 < pages:
        nav.append(InlineKeyboardButton(
            "Next ➡️", callback_data=f"temp:acctpage:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton(
        "⬅️ Temporary Email Menu", callback_data="temp:menu")])
    return InlineKeyboardMarkup(rows)


def _temp_accounts_text(st: BotState, uid: int,
                        page: int = 0) -> str:
    accounts = st.db.list_temp_accounts(uid)
    if not accounts:
        return ""
    pages = max(1, -(-len(accounts) // TEMP_ACCOUNTS_PER_PAGE))
    page = min(max(page, 0), pages - 1)
    start = page * TEMP_ACCOUNTS_PER_PAGE
    lines = [f"\n\n<b>Your accounts ({len(accounts)}"
             + (f", page {page + 1}/{pages}" if pages > 1 else "")
             + "):</b>"]
    for row in accounts[start:start + TEMP_ACCOUNTS_PER_PAGE]:
        lines.append(
            f"{'✅' if row['is_current'] else '•'} "
            f"<b>{html.escape(row['name'])}</b> — "
            f"{row['email_count']} email(s)"
            + (" · ⚠️ stopped" if row["status"] == "dead" else ""))
    lines.append("Tap an account below to switch to it. "
                 "Mail to every account still arrives here.")
    return "\n".join(lines)


async def temp_login_info(update: Update, context,
                          edit: bool = True, page: int = 0,
                          prefix: str = "") -> None:
    """Current account's Login ID/Password (direct show, no
    gate; tap-to-copy; 2-min auto-delete; never logged) plus
    Create New Account and the old-accounts list to switch,
    rename or delete. Unlimited accounts."""
    st = state(context)
    uid = user_id(update)
    accounts = st.db.list_temp_accounts(uid, include_deleted=True)
    current = st.db.get_current_temp_account(uid)
    if current is None and accounts:
        # Every account deleted: do not silently create one.
        await _temp_show(
            update, context,
            (prefix + "🔑 <b>Login ID/Password</b>\n\n"
             "You have no account right now.\n"
             "Tap ➕ Create New Account to make one."),
            _temp_login_keyboard(st, uid, page), edit=edit,
            ttl=MESSAGE_TTL_SECONDS)
        return
    try:
        async with _temp_lock(st, uid):
            sess, _created = await _ensure_temp_session(st, uid)
            account_id, password = \
                await KUKU_CLIENT.login_credentials(sess)
            _save_temp_session(st, uid, sess)
            _store_temp_credentials(
                st, sess["_account_id"], account_id, password)
            _temp_clear_backoff(st, uid)
    except KukuError as exc:
        if isinstance(exc, KukuSessionDead):
            st.db.set_temp_session_status(uid, "dead")
            # Still show the account list so the user can switch
            # to an old account or create a new one.
            current = st.db.get_current_temp_account(uid)
            name = (html.escape(current["name"])
                    if current is not None else "Current account")
            await _temp_show(
                update, context,
                (prefix + "🔑 <b>Login ID/Password</b>\n\n"
                 f"⚠️ <b>{name}</b> stopped working, so its "
                 "ID/Password cannot be shown. Switch to another "
                 "account below, or create a new one."
                 + _temp_accounts_text(st, uid, page)),
                _temp_login_keyboard(st, uid, page), edit=edit,
                ttl=MESSAGE_TTL_SECONDS)
            return
        await _temp_handle_error(update, context, uid, exc,
                                 edit=edit)
        return
    current = st.db.get_current_temp_account(uid)
    keyboard_rows = [
        [_copy_button("📋 Copy ID", account_id),
         _copy_button("📋 Copy Password", password)]]
    keyboard_rows.extend(
        _temp_login_keyboard(st, uid, page).inline_keyboard)
    await _temp_show(
        update, context,
        prefix
        + "🔑 <b>Login ID/Password</b>\n\n"
        + (f"Current account: <b>"
           f"{html.escape(current['name'])}</b> ✅\n\n"
           if current is not None else "")
        + f"ID: <code>{html.escape(account_id)}</code>\n"
        f"Password: <code>{html.escape(password)}</code>\n\n"
        "Use these to log in on the website/app "
        "(Account → Log in to another account) to access the "
        "same email addresses there.\n\n"
        "⚠️ Keep them secret — anyone with this ID and password "
        "can read all your temporary email. "
        "This message deletes itself in 2 minutes."
        + _temp_accounts_text(st, uid, page),
        InlineKeyboardMarkup(keyboard_rows), edit=edit,
        ttl=MESSAGE_TTL_SECONDS)


async def temp_create_account(update: Update, context,
                              prefix: str = "") -> None:
    """Create a brand-new account (unlimited), switch to it,
    and show its Login ID/Password. Old accounts stay saved
    below for switching back. On failure the current account
    is unchanged."""
    st = state(context)
    uid = user_id(update)
    send_typing(update, context)
    async with _temp_lock(st, uid):
        try:
            sess = await KUKU_CLIENT.create_session()
            # Only switch current once the new session exists.
            acct_id = _save_temp_session(st, uid, sess,
                                         account_id=None) \
                if st.db.get_current_temp_account(uid) is None \
                else st.db.create_temp_account(
                    uid,
                    st.fernet.encrypt(
                        json.dumps(sess["cookies"]).encode("utf-8")),
                    sess.get("csrf", ""))
            sess["_account_id"] = acct_id
            try:
                existing = [e for e, _n in
                            await KUKU_CLIENT.list_addresses(sess)]
            except KukuChallenge:
                raise
            except KukuError:
                existing = []
            address = existing[0] if existing else \
                await KUKU_CLIENT.create_address(sess)
            _save_temp_session(st, uid, sess)
            st.db.add_temp_email(uid, address, account_id=acct_id)
            st.track_email_used(uid, address, "temp")
            try:
                login_id, password = \
                    await KUKU_CLIENT.login_credentials(sess)
                _save_temp_session(st, uid, sess)
                _store_temp_credentials(st, acct_id, login_id,
                                        password)
            except KukuError:
                pass  # login page fetches it again
            try:
                await _temp_sync_inbox(
                    st, uid, sess, notify_app=None, baseline=True,
                    account_id=acct_id)
                _save_temp_session(st, uid, sess)
            except KukuError:
                pass
            _temp_clear_backoff(st, uid)
        except KukuError as exc:
            await _temp_handle_error(update, context, uid, exc,
                                     edit=True)
            return
    row = st.db.get_temp_account(uid, acct_id)
    name = row["name"] if row is not None else "New account"
    await temp_login_info(
        update, context, edit=True,
        prefix=(prefix + f"✅ <b>{html.escape(name)} created</b> "
                f"— <code>{html.escape(address)}</code>\n\n"))


async def temp_switch_account(update: Update, context,
                              account_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    # Menu lock only (brief): a switch must not race a menu
    # action on the old current account, but no account's
    # poll waits on it.
    async with _temp_account_lock(st, uid, 0):
        switched = st.db.switch_temp_account(uid, account_id)
    if not switched:
        await temp_login_info(update, context, edit=True)
        return
    row = st.db.get_temp_account(uid, account_id)
    await temp_login_info(
        update, context, edit=True,
        prefix=(f"✅ Switched to <b>"
                f"{html.escape(row['name'])}</b>\n\n"
                if row is not None else ""))


async def temp_rename_account_ask(update: Update, context,
                                  account_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    row = st.db.get_temp_account(uid, account_id)
    if row is None or row["status"] == "deleted":
        await temp_login_info(update, context, edit=True)
        return
    st.set_pending(uid, "temp_account_rename",
                   {"account_id": account_id})
    keyboard = InlineKeyboardMarkup([[InlineKeyboardButton(
        "❌ Cancel", callback_data="temp:logininfo")]])
    await _temp_show(
        update, context,
        f"✏️ <b>Rename Account</b>\n\n"
        f"Current name: <b>{html.escape(row['name'])}</b>\n"
        "Send the new name (max 40 characters), or /cancel.",
        keyboard, edit=True)


async def finish_temp_account_rename(update: Update, context,
                                     account_id: int,
                                     raw: str) -> None:
    st = state(context)
    uid = user_id(update)
    st.clear_pending(uid)
    name = " ".join((raw or "").split())[:40].strip()
    if not name:
        await temp_rename_account_ask(update, context, account_id)
        return
    st.db.rename_temp_account(uid, account_id, name)
    await temp_login_info(
        update, context, edit=False,
        prefix=f"✅ Account renamed to <b>{html.escape(name)}</b>"
               "\n\n")


async def temp_delete_account_ask(update: Update, context,
                                  account_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    row = st.db.get_temp_account(uid, account_id)
    if row is None or row["status"] == "deleted":
        await temp_login_info(update, context, edit=True)
        return
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton(
            "✅ Yes, delete",
            callback_data=f"temp:acctdelconfirm:{account_id}"),
        InlineKeyboardButton(
            "❌ Cancel", callback_data="temp:logininfo"),
    ]])
    await _temp_show(
        update, context,
        f"🗑 <b>Delete Account</b>\n\n"
        f"Delete <b>{html.escape(row['name'])}</b> "
        f"({row['email_count']} email(s))?\n\n"
        "It will be removed from your accounts and its "
        "addresses will stop receiving mail here. "
        "Your other accounts stay as they are.",
        keyboard, edit=True)


async def temp_delete_account_confirm(update: Update, context,
                                      account_id: int) -> None:
    st = state(context)
    uid = user_id(update)
    row = st.db.get_temp_account(uid, account_id)
    name = row["name"] if row is not None else "Account"
    async with _temp_lock(st, uid, account_id):
        deleted = st.db.delete_temp_account(uid, account_id)
    await temp_login_info(
        update, context, edit=True,
        prefix=(f"🗑 <b>{html.escape(name)}</b> deleted.\n\n"
                if deleted else ""))


async def show_admin_setup(update: Update, context,
                           edit: bool = False,
                           prefix: str = "menu") -> None:
    """Owner-only Admin Setup: User Pass + Reset + Lock + Users +
    User Gmail Accounts +
    User Email Accounts + User Authenticator Management +
    Activity Log + Railway Credit + Render Usage.
    Main menu/keyboard only — never in the Temporary Email menu."""
    if not is_owner(user_id(update)):
        # Never the admin options, and no inline Main Menu either:
        # just the welcome with the bottom reply keyboard.
        await show_main_menu(update, context)
        return
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton("🔑 User Pass",
                              callback_data=f"{prefix}:genpass")],
        [InlineKeyboardButton("🔄 Reset",
                              callback_data=f"{prefix}:resetpass")],
        [InlineKeyboardButton(
            "🔒 Lock: ON" if state(context).db.get_bot_lock()
            else "🔓 Lock: OFF",
            callback_data="menu:locktoggle")],
        [InlineKeyboardButton("👥 Users",
                              callback_data=f"{prefix}:users")],
        [InlineKeyboardButton("📧 User Email Accounts",
                              callback_data="menu:admemails")],
        [InlineKeyboardButton("📩 User Gmail Accounts",
                              callback_data="menu:admgmails")],
        [InlineKeyboardButton("🔐 User Authenticator Management",
                              callback_data="menu:admauth")],
        [InlineKeyboardButton("📜 Activity Log",
                              callback_data="menu:admlog")],
        [InlineKeyboardButton("💳 Railway Credit",
                              callback_data="menu:admrailway")],
        [InlineKeyboardButton("📊 Render Usage",
                              callback_data="menu:admrender")],
        [home_button()]])
    await _temp_show(
        update, context,
        "🛠️ <b>Admin Setup</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        "🔑 <b>User Pass</b> — generate a random password for a "
        "user (unlocks the bot permanently when Lock is ON).\n"
        "🔄 <b>Reset</b> — clear all permanent unlocks; when "
        "Lock is ON, users will need a new password.\n"
        + ("🔒 <b>Lock: ON</b> — normal users need a User Pass "
           "to use any menu. Tap to turn OFF (free for all).\n"
           if state(context).db.get_bot_lock() else
           "🔓 <b>Lock: OFF</b> — everyone can use the bot "
           "freely. Tap to turn ON.\n")
        + "👥 <b>Users</b> — total users and who uses the bot.\n"
        "📧 <b>User Email Accounts</b> — every user's temporary "
        "emails, Login ID/Password, inbox and delete.\n"
        "📩 <b>User Gmail Accounts</b> — every user's connected "
        "Gmails and App Password.\n"
        "🔐 <b>User Authenticator Management</b> — export or "
        "transfer any user's authenticator accounts.\n"
        "📜 <b>Activity Log</b> — admin actions history.\n"
        "💳 <b>Railway Credit</b> — remaining Railway credit "
        "and current usage.\n"
        "📊 <b>Render Usage</b> — this month's Render bandwidth "
        "usage/limit % and service status.",
        keyboard, edit=edit, menu=True)


async def show_reset_pass_confirm(update: Update, context,
                                  prefix: str = "menu") -> None:
    if not is_owner(user_id(update)):
        await show_admin_setup(update, context, edit=True,
                               prefix=prefix)
        return
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton(
            "✅ Yes, reset all",
            callback_data=f"{prefix}:resetpassconfirm")],
        [InlineKeyboardButton("⬅️ Admin Setup",
                              callback_data=f"{prefix}:adminsetup")]])
    await _temp_show(
        update, context,
        "🔒 <b>Reset Bot Access?</b>\n\n"
        "All permanent unlocks will be cleared. When the Lock "
        "is ON, every user will need a new password from you "
        "(/genpass) again.",
        keyboard, edit=True)


async def do_reset_pass(update: Update, context,
                        prefix: str = "menu") -> None:
    if not is_owner(user_id(update)):
        await show_admin_setup(update, context, edit=True,
                               prefix=prefix)
        return
    n = state(context).db.reset_login_unlock()
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton("⬅️ Admin Setup",
                             callback_data="menu:adminsetup")]])
    await _temp_show(
        update, context,
        f"🔒 Bot access reset for <b>all</b> users "
        f"({n} locked again). Unused passwords cancelled — "
        "use /genpass for new access.",
        keyboard, edit=True)


async def do_lock_toggle(update: Update, context) -> None:
    """Owner-only Lock toggle (Admin Setup, below Reset)."""
    if not is_owner(user_id(update)):
        await show_admin_setup(update, context, edit=True,
                               prefix="menu")
        return
    st = state(context)
    on = st.db.toggle_bot_lock()
    st.db.log_admin(user_id(update),
                    "lock_on" if on else "lock_off")
    await show_admin_setup(update, context, edit=True,
                           prefix="menu")


def users_text(db) -> str:
    """Owner user list: name/username/ID/account COUNT/last seen.
    Never another user's account names, secrets or codes."""
    rows, total = db.list_users(limit=50)
    if not rows:
        return "👥 <b>Bot users</b> (0 total)\n\nNo users yet."
    lines = [f"👥 <b>Bot users</b> ({total} total)\n"]
    for row in rows:
        name = html.escape(row["first_name"] or "Unknown")
        username = (f" (@{html.escape(row['username'])})"
                    if row["username"] else "")
        last_seen = (row["last_seen"] or "")[:10] or "unknown"
        lines.append(
            f"• {name}{username}\n"
            f"  ID: <code>{row['user_id']}</code> · "
            f"{row['account_count']} account(s) · "
            f"last seen {last_seen}")
    if total > len(rows):
        lines.append(
            f"\nShowing latest {len(rows)} of {total} users.")
    return "\n".join(lines)


async def show_admin_users(update: Update, context,
                           prefix: str = "menu") -> None:
    if not is_owner(user_id(update)):
        await show_admin_setup(update, context, edit=True,
                               prefix=prefix)
        return
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton("⬅️ Admin Setup",
                             callback_data=f"{prefix}:adminsetup")]])
    await _temp_show(update, context,
                     users_text(state(context).db),
                     keyboard, edit=True)



# -- Admin Email Management (owner only) --------------------------------
# Every handler below re-checks is_owner; normal users only ever
# get the plain main menu. A user's Login ID/Password is fetched
# live from their own stored session, shown to the owner only,
# auto-deletes in 2 minutes and is never logged (the activity
# log records the action + target, never the credentials).

ADMIN_EMAIL_PAGE_SIZE = 10


def _admin_user_label(row) -> str:
    name = row["first_name"] or "Unknown"
    if row["username"]:
        name += f" @{row['username']}"
    return name


async def _admin_guard(update: Update, context) -> bool:
    if is_owner(user_id(update)):
        return True
    await show_admin_setup(update, context, edit=True, prefix="menu")
    return False


async def show_admin_email_users(update: Update, context,
                                 page: int = 0, rows=None,
                                 total: int | None = None,
                                 title: str | None = None) -> None:
    """User list: tap a user for their emails, or 🔑 ID/Pass
    beside the username for their temp-mail Login ID/Password."""
    if not await _admin_guard(update, context):
        return
    st = state(context)
    if rows is None:
        rows, total = st.db.admin_list_email_users(
            ADMIN_EMAIL_PAGE_SIZE, page * ADMIN_EMAIL_PAGE_SIZE)
        st.db.log_admin(user_id(update), "list_email_users",
                        detail=f"page {page + 1}")
    pages = max(1, -(-(total or 0) // ADMIN_EMAIL_PAGE_SIZE))
    lines = [title or "📧 <b>User Email Accounts</b>",
             "━━━━━━━━━━━━━━━━━━",
             f"{total} user(s) · page {page + 1}/{pages}",
             "Tap a user for their emails, or 🔑 ID/Pass beside "
             "the username for their Login ID/Password.", ""]
    buttons = []
    for row in rows:
        label = _admin_user_label(row)
        lines.append(
            f"• <b>{html.escape(label)}</b> "
            f"(ID <code>{row['user_id']}</code>) — "
            f"{row['temp_account_count']} account(s)"
            + (f" ({row['deleted_temp_accounts']} deleted)"
               if row['deleted_temp_accounts'] else "")
            + f", {row['active_emails']} active, "
            f"{row['deleted_emails']} deleted, "
            f"{row['message_count']} mail(s)")
        buttons.append([
            InlineKeyboardButton(
                f"👤 {label[:30]} · {row['active_emails']}📧",
                callback_data=f"menu:admuser:{row['user_id']}"),
            InlineKeyboardButton(
                "🔑 ID/Pass",
                callback_data=f"menu:admlogin:{row['user_id']}")])
    if not rows:
        lines.append("No users found.")
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev", callback_data=f"menu:admemails:{page - 1}"))
    if page + 1 < pages:
        nav.append(InlineKeyboardButton(
            "Next ➡️", callback_data=f"menu:admemails:{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([
        InlineKeyboardButton("🔍 Search",
                             callback_data="menu:admsearch"),
        InlineKeyboardButton("📜 Activity Log",
                             callback_data="menu:admlog")])
    buttons.append([InlineKeyboardButton(
        "⬅️ Admin Setup", callback_data="menu:adminsetup")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True,
                     menu=True)


async def show_admin_email_user(update: Update, context,
                                target_uid: int) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    row = st.db.admin_get_email_user(target_uid)
    if row is None:
        await show_admin_email_users(update, context)
        return
    st.db.log_admin(user_id(update), "view_email_user", target_uid)
    emails = st.db.admin_list_user_emails(target_uid)
    # Every account ever created, incl. user-deleted ones.
    accounts = st.db.list_temp_accounts(target_uid,
                                        include_deleted=True)
    session = row["session_status"] or "none"
    lines = [
        f"👤 <b>{html.escape(_admin_user_label(row))}</b>",
        "━━━━━━━━━━━━━━━━━━",
        f"Telegram ID: <code>{target_uid}</code>",
        f"Current session: {html.escape(session)} · "
        f"{len(accounts)} account(s) total · "
        f"{row['active_emails']} active, "
        f"{row['deleted_emails']} deleted · "
        f"{row['message_count']} mail(s) stored",
        f"Last seen: {html.escape((row['last_seen'] or '')[:10] or 'unknown')}",
        ""]
    buttons = [[InlineKeyboardButton(
        "🔑 Login ID/Password",
        callback_data=f"menu:admlogin:{target_uid}")]]
    if accounts:
        lines.append("<b>Accounts</b> (tap 🔑 for ID/Password):")
        for a in accounts[:30]:
            if a["status"] == "deleted":
                mark = "🗑 Deleted"
            elif a["is_current"]:
                mark = "✅ Current"
            elif a["status"] == "dead":
                mark = "⚠️ Stopped"
            else:
                mark = "• Active"
            lines.append(
                f"{mark} <b>{html.escape(a['name'])}</b> — "
                f"{a['email_count']} active, "
                f"{a['deleted_email_count']} deleted email(s)")
            buttons.append([InlineKeyboardButton(
                f"🔑 {a['name'][:34]}"
                + (" (deleted)" if a["status"] == "deleted"
                   else " (current)" if a["is_current"] else ""),
                callback_data=(
                    f"menu:admlogin:{target_uid}:{a['id']}"))])
        if len(accounts) > 30:
            lines.append(
                f"(showing first 30 of {len(accounts)} accounts)")
        lines.append("")
    lines.append("Tap an email for inbox details / delete:")
    for e in emails[:30]:
        icon = "✅" if e["status"] == "active" else "🗑"
        acct = (f" · {e['account_name']}"
                if e["account_name"] else "")
        buttons.append([InlineKeyboardButton(
            f"{icon} {e['email'][:34]}{acct[:14]} · "
            f"{e['message_count']}✉️",
            callback_data=f"menu:adminbox:{e['id']}")])
    if len(emails) > 30:
        lines.append(f"(showing first 30 of {len(emails)} addresses)")
    if not emails:
        lines.append("No temporary emails yet.")
    buttons.append([InlineKeyboardButton(
        "⬅️ User Email Accounts", callback_data="menu:admemails")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True,
                     menu=True)


async def show_admin_login(update: Update, context,
                           target_uid: int,
                           account_id: int | None = None) -> None:
    """Owner views one user's temp-mail Login ID/Password to
    give it to them. Every account is kept here, incl. ones
    the user deleted: live fetch first, stored encrypted
    credentials as fallback (deleted/dead session). 2-min
    delete, never logged. No session is created for another
    user. With several accounts and no account chosen, list
    them first."""
    if not await _admin_guard(update, context):
        return
    st = state(context)
    row = st.db.admin_get_email_user(target_uid)
    label = _admin_user_label(row) if row else str(target_uid)
    back = InlineKeyboardMarkup([[InlineKeyboardButton(
        "⬅️ Back to user",
        callback_data=f"menu:admuser:{target_uid}")]])
    accounts = st.db.list_temp_accounts(target_uid,
                                        include_deleted=True)
    if not accounts:
        await _temp_show(
            update, context,
            f"🔑 <b>Login ID/Password</b>\n\n"
            f"{html.escape(label)} (ID <code>{target_uid}</code>) "
            "has no temporary-email session yet, so there is no "
            "Login ID/Password to show.",
            back, edit=True)
        return
    if account_id is None and len(accounts) > 1:
        lines = ["🔑 <b>Login ID/Password</b>",
                 "━━━━━━━━━━━━━━━━━━",
                 f"User: <b>{html.escape(label)}</b> "
                 f"(ID <code>{target_uid}</code>)",
                 f"{len(accounts)} account(s) — tap one:", ""]
        buttons = []
        for a in accounts[:30]:
            mark = ("🗑 Deleted" if a["status"] == "deleted"
                    else "✅ Current" if a["is_current"]
                    else "⚠️ Stopped" if a["status"] == "dead"
                    else "• Active")
            lines.append(
                f"{mark} <b>{html.escape(a['name'])}</b> — "
                f"{a['email_count']} active email(s)")
            buttons.append([InlineKeyboardButton(
                f"🔑 {a['name'][:40]}",
                callback_data=(
                    f"menu:admlogin:{target_uid}:{a['id']}"))])
        buttons.append([InlineKeyboardButton(
            "⬅️ Back to user",
            callback_data=f"menu:admuser:{target_uid}")])
        await _temp_show(update, context, "\n".join(lines),
                         InlineKeyboardMarkup(buttons), edit=True)
        return
    acct = (st.db.get_temp_account(target_uid, account_id)
            if account_id is not None else accounts[0])
    if acct is None:
        await show_admin_login(update, context, target_uid)
        return
    stored = _stored_temp_credentials(st, acct)
    creds = stored if acct["status"] == "deleted" else None
    if creds is None:
        send_typing(update, context)
        try:
            async with _temp_lock(st, target_uid, acct["id"]):
                sess = _load_temp_session(
                    st, target_uid, account_id=acct["id"],
                    allow_deleted=True)
                if sess is None:
                    raise KukuSessionDead("no session")
                creds = await KUKU_CLIENT.login_credentials(sess)
                _save_temp_session(st, target_uid, sess)
                _store_temp_credentials(st, acct["id"], *creds)
        except KukuError as exc:
            if isinstance(exc, KukuSessionDead) \
                    and acct["status"] != "deleted":
                st.db.set_temp_session_status(
                    target_uid, "dead", account_id=acct["id"])
            creds = stored
    if creds is None:
        await _temp_show(
            update, context,
            f"🔑 <b>Login ID/Password</b>\n\n"
            f"Could not fetch it for {html.escape(label)} "
            f"(ID <code>{target_uid}</code>) just now — their "
            "session may have stopped working. Try again later.",
            back, edit=True)
        return
    login_id, password = creds
    st.db.log_admin(user_id(update), "view_login_id_password",
                    target_uid, detail=acct["name"][:80])
    keyboard = InlineKeyboardMarkup([
        [_copy_button("📋 Copy ID", login_id),
         _copy_button("📋 Copy Password", password)],
        [InlineKeyboardButton(
            "⬅️ Back to user",
            callback_data=f"menu:admuser:{target_uid}")],
    ])
    status = ("🗑 Deleted by user" if acct["status"] == "deleted"
              else "✅ Current" if acct["is_current"]
              else "⚠️ Stopped" if acct["status"] == "dead"
              else "Active")
    await _temp_show(
        update, context,
        "🔑 <b>Login ID/Password</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"User: <b>{html.escape(label)}</b> "
        f"(ID <code>{target_uid}</code>)\n"
        f"Account: <b>{html.escape(acct['name'])}</b> "
        f"({status})\n\n"
        f"ID: <code>{html.escape(login_id)}</code>\n"
        f"Password: <code>{html.escape(password)}</code>\n\n"
        "Give these to the user: website/app → Account → "
        "Log in to another account.\n"
        "⚠️ Secret — this message deletes itself in 2 minutes.",
        keyboard, edit=True, ttl=MESSAGE_TTL_SECONDS)


async def show_admin_inbox(update: Update, context,
                           email_id: int) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    e = st.db.admin_get_temp_email(email_id)
    if e is None:
        await show_admin_email_users(update, context)
        return
    st.db.log_admin(user_id(update), "view_inbox", e["user_id"],
                    e["email"])
    count, otps, rows = st.db.admin_inbox_details(
        e["user_id"], e["email"])
    owner = e["first_name"] or "Unknown"
    if e["username"]:
        owner += f" @{e['username']}"
    status = "✅ Active" if e["status"] == "active" else "🗑 Deleted"
    lines = [
        f"📧 <code>{html.escape(e['email'])}</code>",
        "━━━━━━━━━━━━━━━━━━",
        f"Owner: <b>{html.escape(owner)}</b> "
        f"(ID <code>{e['user_id']}</code>)",
        f"Status: {status} · created "
        f"{_fmt_temp_date(e['created_at'])}",
        f"Inbox: {count} stored mail(s), {otps} with OTP",
        ""]
    if rows:
        lines.append("<b>Latest mail:</b>")
        for r in rows:
            lines.append("• " + _temp_message_line(r))
    else:
        lines.append("No mail received yet.")
    buttons = [[_copy_button("📋 Copy Email", e["email"])]]
    if e["status"] == "active":
        buttons.append([InlineKeyboardButton(
            "🗑 Delete this email",
            callback_data=f"menu:admdel:{e['id']}")])
    buttons.append([InlineKeyboardButton(
        "⬅️ Back to user",
        callback_data=f"menu:admuser:{e['user_id']}")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True)


async def show_admin_delete_ask(update: Update, context,
                                email_id: int) -> None:
    if not await _admin_guard(update, context):
        return
    e = state(context).db.admin_get_temp_email(email_id)
    if e is None or e["status"] != "active":
        await show_admin_email_users(update, context)
        return
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton(
            "✅ Yes, delete",
            callback_data=f"menu:admdelconfirm:{e['id']}"),
        InlineKeyboardButton(
            "❌ Cancel", callback_data=f"menu:adminbox:{e['id']}")]])
    await _temp_show(
        update, context,
        f"🗑 Delete <code>{html.escape(e['email'])}</code>?\n\n"
        f"Owner ID <code>{e['user_id']}</code> will lose this "
        "address (removed here, best effort on the provider). "
        "Stored mail stays in the database.",
        keyboard, edit=True)


async def do_admin_delete(update: Update, context,
                          email_id: int) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    e = st.db.admin_get_temp_email(email_id)
    if e is None:
        await show_admin_email_users(update, context)
        return
    target_uid, address = e["user_id"], e["email"]
    async with _temp_lock(st, target_uid, e["account_id"] or None):
        try:
            sess = _load_temp_session(
                st, target_uid,
                account_id=e["account_id"] or None)
            if sess is not None:
                await KUKU_CLIENT.delete_address(sess, address)
                _save_temp_session(st, target_uid, sess)
        except KukuError:
            pass  # local delete still proceeds
        deleted = st.db.admin_delete_temp_email(email_id)
    if deleted:
        st.db.log_admin(user_id(update), "delete_email",
                        target_uid, address)
    await show_admin_email_user(update, context, target_uid)


# -- Admin Gmail Management (owner only) -------------------------------
# Connected Gmails per user with status; App Password decrypted
# only on explicit owner tap, shown tap-to-copy, auto-deletes in
# 2 minutes, audit-logged without the password itself.

def _gmail_admin_status(row) -> str:
    if row["paused"]:
        return "⏸ paused (login failed)"
    if row["fail_count"]:
        return f"✅ connected (failures: {row['fail_count']})"
    return "✅ connected"


async def show_admin_gmail_users(update: Update, context,
                                 page: int = 0) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    rows, total = st.db.admin_list_gmail_users(
        ADMIN_EMAIL_PAGE_SIZE, page * ADMIN_EMAIL_PAGE_SIZE)
    st.db.log_admin(user_id(update), "list_gmail_users",
                    detail=f"page {page + 1}")
    pages = max(1, -(-(total or 0) // ADMIN_EMAIL_PAGE_SIZE))
    lines = ["📩 <b>User Gmail Accounts</b>",
             "━━━━━━━━━━━━━━━━━━",
             f"{total} user(s) · page {page + 1}/{pages}",
             "Tap a user to see all their connected Gmails.", ""]
    buttons = []
    for row in rows:
        label = _admin_user_label(row)
        gmails = st.db.list_user_gmails(row["user_id"])
        lines.append(
            f"• <b>{html.escape(label)}</b> "
            f"(ID <code>{row['user_id']}</code>) — "
            f"{row['gmail_count']} Gmail(s)"
            + (f", {row['paused_count']} paused"
               if row["paused_count"] else ""))
        for g in gmails:
            lines.append(
                f"   📩 <code>{html.escape(g['email'])}</code> — "
                f"{_gmail_admin_status(g)}")
        buttons.append([InlineKeyboardButton(
            f"👤 {label[:30]} · {row['gmail_count']}📩",
            callback_data=f"menu:admgmailuser:{row['user_id']}")])
    if not rows:
        lines.append("No users found.")
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev", callback_data=f"menu:admgmails:{page - 1}"))
    if page + 1 < pages:
        nav.append(InlineKeyboardButton(
            "Next ➡️", callback_data=f"menu:admgmails:{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([InlineKeyboardButton(
        "⬅️ Admin Setup", callback_data="menu:adminsetup")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True,
                     menu=True)


async def show_admin_gmail_user(update: Update, context,
                                target_uid: int) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    row = st.db.admin_get_gmail_user(target_uid)
    if row is None:
        await show_admin_gmail_users(update, context)
        return
    st.db.log_admin(user_id(update), "view_gmail_user", target_uid)
    gmails = st.db.list_user_gmails(target_uid)
    lines = [
        f"👤 <b>{html.escape(_admin_user_label(row))}</b>",
        "━━━━━━━━━━━━━━━━━━",
        f"Telegram ID: <code>{target_uid}</code> · "
        f"{len(gmails)} connected Gmail(s)",
        f"Last seen: "
        f"{html.escape((row['last_seen'] or '')[:10] or 'unknown')}",
        ""]
    buttons = []
    for g in gmails:
        lines.append(
            f"📩 <code>{html.escape(g['email'])}</code> — "
            f"{_gmail_admin_status(g)}")
        buttons.append([
            _copy_button("📋 Copy Gmail", g["email"]),
            InlineKeyboardButton(
                "🔑 App Password",
                callback_data=(
                    f"menu:admgmailpass:{target_uid}:{g['rid']}"))])
    if not gmails:
        lines.append("No Gmail connected.")
    buttons.append([InlineKeyboardButton(
        "⬅️ User Gmail Accounts", callback_data="menu:admgmails")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True,
                     menu=True)


async def show_admin_gmail_password(update: Update, context,
                                    target_uid: int,
                                    rid: int) -> None:
    """Decrypt + show one user's Gmail App Password to the owner
    only: tap-to-copy, 2-minute auto-delete, audit log records
    the action + email, never the password."""
    if not await _admin_guard(update, context):
        return
    st = state(context)
    row = st.db.get_gmail_by_rid(target_uid, rid)
    if row is None:
        await show_admin_gmail_user(update, context, target_uid)
        return
    app_password = st.decrypt(bytes(row["enc_app_password"]))
    st.db.log_admin(user_id(update), "view_gmail_app_password",
                    target_uid, detail=row["email"])
    if app_password is None:
        text = (f"📩 <b>{html.escape(row['email'])}</b>\n\n"
                "❌ App Password could not be decrypted "
                "(ENCRYPTION_KEY may have changed).")
        keyboard = InlineKeyboardMarkup([[InlineKeyboardButton(
            "⬅️ Back",
            callback_data=f"menu:admgmailuser:{target_uid}")]])
        await _temp_show(update, context, text, keyboard,
                         edit=True)
        return
    keyboard = InlineKeyboardMarkup([
        [_copy_button("📋 Copy Gmail", row["email"]),
         _copy_button("📋 Copy App Password", app_password)],
        [InlineKeyboardButton(
            "⬅️ Back",
            callback_data=f"menu:admgmailuser:{target_uid}")]])
    await _temp_show(
        update, context,
        "🔑 <b>Gmail App Password</b>\n"
        "━━━━━━━━━━━━━━━━━━\n"
        f"User ID: <code>{target_uid}</code>\n"
        f"Gmail: <code>{html.escape(row['email'])}</code>\n"
        f"App Password: <code>{html.escape(app_password)}</code>\n\n"
        "⚠️ Keep it secret. This message deletes itself in "
        "2 minutes.",
        keyboard, edit=True, ttl=MESSAGE_TTL_SECONDS)


# -- Admin Railway Credit (owner only) -------------------------------
# Reads remaining credit / current usage from Railway's GraphQL
# API with RAILWAY_API_TOKEN (Railway Variables only, never in
# chat, never logged). Account tokens resolve via me.workspace,
# workspace tokens via projects -> workspace, project tokens via
# projectToken. No token / bad token / API down = a clear
# message, never a crash and never the token itself.

_RAILWAY_CUSTOMER_FIELDS = """
    creditBalance
    remainingUsageCreditBalance
    appliedCredits
    currentUsage
    isTrialing
    trialDaysRemaining
    hasExhaustedFreePlan
    state
    billingPeriod { start end }
    usageLimit { hardLimit softLimit isOverLimit }
"""

RAILWAY_ME_QUERY = (
    "query { me { workspace { name customer {"
    + _RAILWAY_CUSTOMER_FIELDS + "} } } }")
RAILWAY_PROJECTS_QUERY = (
    "query { projects { edges { node { id name workspaceId } } } }")
RAILWAY_WORKSPACE_QUERY = (
    "query($workspaceId: String) { workspace(workspaceId: "
    "$workspaceId) { name customer {"
    + _RAILWAY_CUSTOMER_FIELDS + "} } }")
RAILWAY_PROJECT_TOKEN_QUERY = (
    "query { projectToken { project { name team { customer {"
    + _RAILWAY_CUSTOMER_FIELDS + "} } } } }")


def _railway_token() -> str:
    return (os.environ.get("RAILWAY_API_TOKEN", "").strip()
            or os.environ.get("RAILWAY_TOKEN", "").strip()
            or RAILWAY_API_TOKEN)


def _railway_money(value) -> str:
    try:
        return f"${float(value):,.2f}"
    except (TypeError, ValueError):
        return "—"


def _extract_railway_customer(payload) -> dict | None:
    """Pull {workspace, customer} out of any of the three
    Railway GraphQL response shapes, else None."""
    if not isinstance(payload, dict):
        return None
    data = payload.get("data") or {}
    if not isinstance(data, dict):
        return None
    workspace = None
    me = data.get("me") or {}
    if isinstance(me, dict):
        workspace = me.get("workspace")
    if not isinstance(workspace, dict):
        workspace = data.get("workspace")
    if isinstance(workspace, dict):
        customer = workspace.get("customer")
        if isinstance(customer, dict) and customer:
            return {"workspace": workspace.get("name") or "",
                    "customer": customer}
    token = data.get("projectToken") or {}
    if isinstance(token, dict):
        project = token.get("project") or {}
        if isinstance(project, dict):
            team = project.get("team") or {}
            customer = (team.get("customer")
                        if isinstance(team, dict) else None)
            if isinstance(customer, dict) and customer:
                return {"workspace": project.get("name") or "",
                        "customer": customer}
    return None


def railway_credit_text(info: dict | None) -> str:
    """Admin Railway Credit screen text (no token, ever)."""
    lines = ["💳 <b>Railway Credit</b>", "━━━━━━━━━━━━━━━━━━"]
    if not info:
        lines += [
            "",
            "Railway credit could not be read just now.",
            "Check that <code>RAILWAY_API_TOKEN</code> in "
            "Railway Variables is a valid Railway API token, "
            "then tap Refresh.",
        ]
        return "\n".join(lines)
    customer = info.get("customer") or {}
    if info.get("workspace"):
        lines.append(
            f"Workspace: <b>{html.escape(str(info['workspace']))}</b>")
    lines += [
        f"💰 Remaining credit: "
        f"<b>{_railway_money(customer.get('creditBalance'))}</b>",
        f"🧾 Remaining usage credit: "
        f"<b>{_railway_money(customer.get('remainingUsageCreditBalance'))}</b>",
        f"📈 Current usage: "
        f"<b>{_railway_money(customer.get('currentUsage'))}</b>",
        f"🎁 Credits applied this period: "
        f"{_railway_money(customer.get('appliedCredits'))}",
    ]
    if customer.get("isTrialing"):
        days = customer.get("trialDaysRemaining")
        lines.append(
            "🧪 Trial plan"
            + (f" — {days} day(s) remaining"
               if days is not None else ""))
    if customer.get("hasExhaustedFreePlan"):
        lines.append("⚠️ Free plan credit is exhausted.")
    if customer.get("state"):
        lines.append(
            f"State: {html.escape(str(customer['state']))}")
    period = customer.get("billingPeriod") or {}
    if isinstance(period, dict) and (period.get("start")
                                     or period.get("end")):
        lines.append(
            "Billing period: "
            f"{html.escape(str(period.get('start') or '—')[:10])}"
            " → "
            f"{html.escape(str(period.get('end') or '—')[:10])}")
    limit = customer.get("usageLimit") or {}
    if isinstance(limit, dict) and (limit.get("hardLimit")
                                    or limit.get("softLimit")):
        lines.append(
            "Usage limit: soft "
            f"{_railway_money(limit.get('softLimit'))} · hard "
            f"{_railway_money(limit.get('hardLimit'))}"
            + (" · ⚠️ over limit" if limit.get("isOverLimit")
               else ""))
    lines += ["", "Current usage can be cached by Railway, "
              "so it may lag a little."]
    return "\n".join(lines)


def railway_no_token_text() -> str:
    return (
        "💳 <b>Railway Credit</b>\n"
        "━━━━━━━━━━━━━━━━━━\n\n"
        "Railway credit is not connected yet.\n\n"
        "1. Railway → Account Settings → Tokens → create a "
        "token.\n"
        "2. Railway → your service → Variables → add "
        "<code>RAILWAY_API_TOKEN</code> with that token.\n"
        "3. Redeploy, then open this screen again.\n\n"
        "⚠️ Never send the token in chat — Variables only.")


async def _railway_graphql(token: str, query: str,
                           variables: dict | None = None,
                           project_token: bool = False) -> dict:
    headers = {"Content-Type": "application/json"}
    if project_token:
        headers["Project-Access-Token"] = token
    else:
        headers["Authorization"] = f"Bearer {token}"
    body: dict = {"query": query}
    if variables:
        body["variables"] = variables
    timeout = aiohttp.ClientTimeout(total=8)
    async with aiohttp.ClientSession(timeout=timeout) as session:
        async with session.post(
                RAILWAY_GRAPHQL_URL, json=body,
                headers=headers) as resp:
            payload = await resp.json(content_type=None)
    return payload if isinstance(payload, dict) else {}


async def fetch_railway_credit(token: str | None = None) -> dict | None:
    """Remaining credit/usage, or None (no token, bad token,
    API down). Never raises, never logs the token."""
    token = (token if token is not None else _railway_token()).strip()
    if not token:
        return None
    try:
        info = _extract_railway_customer(
            await _railway_graphql(token, RAILWAY_ME_QUERY))
        if info:
            return info
    except Exception:
        pass
    try:
        payload = await _railway_graphql(
            token, RAILWAY_PROJECTS_QUERY)
        edges = (((payload.get("data") or {}).get("projects")
                  or {}).get("edges") or [])
        workspace_ids = []
        for edge in edges:
            node = (edge or {}).get("node") or {}
            wid = node.get("workspaceId")
            if wid and wid not in workspace_ids:
                workspace_ids.append(wid)
        for wid in workspace_ids[:3]:
            info = _extract_railway_customer(
                await _railway_graphql(
                    token, RAILWAY_WORKSPACE_QUERY,
                    {"workspaceId": wid}))
            if info:
                return info
    except Exception:
        pass
    try:
        return _extract_railway_customer(
            await _railway_graphql(
                token, RAILWAY_PROJECT_TOKEN_QUERY,
                project_token=True))
    except Exception:
        return None


async def show_admin_railway_credit(update: Update,
                                    context) -> None:
    if not await _admin_guard(update, context):
        return
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton("🔄 Refresh",
                              callback_data="menu:admrailway")],
        [InlineKeyboardButton("🛠️ Admin Setup",
                              callback_data="menu:adminsetup")]])
    if not _railway_token():
        await _temp_show(update, context,
                         railway_no_token_text(),
                         keyboard, edit=True, menu=True)
        return
    info = await fetch_railway_credit()
    state(context).db.log_admin(
        user_id(update), "railway_credit",
        detail="ok" if info else "unavailable")
    await _temp_show(update, context,
                     railway_credit_text(info),
                     keyboard, edit=True, menu=True)



# -- Admin Render Usage (owner only) --------------------------------
# Reads workspace/services + this calendar month's outbound
# bandwidth from Render's REST API with RENDER_API_KEY (Render
# Environment Variables only, never in chat, never logged).
# Render has no public API field for free instance hours or
# build minutes, so those limits are shown as dashboard-only
# instead of inventing a %. No key / bad key / API down = a
# clear message, never a crash and never the key itself.

def _render_api_key() -> str:
    return (os.environ.get("RENDER_API_KEY", "").strip()
            or RENDER_API_KEY)


def _render_percent(used, limit) -> float | None:
    try:
        used_f, limit_f = float(used), float(limit)
    except (TypeError, ValueError):
        return None
    if limit_f <= 0:
        return None
    return used_f / limit_f * 100.0


def _render_bytes(value) -> str:
    try:
        n = float(value)
    except (TypeError, ValueError):
        return "—"
    for unit, size in (("GB", 1_000_000_000),
                       ("MB", 1_000_000), ("KB", 1_000)):
        if abs(n) >= size:
            return f"{n / size:.2f} {unit}"
    return f"{n:.0f} B"


def _extract_render_owners(payload) -> list:
    owners = []
    rows = payload if isinstance(payload, list) else []
    for row in rows:
        owner = (row.get("owner") if isinstance(row, dict)
                 else None) or row
        if isinstance(owner, dict) and (owner.get("id")
                                        or owner.get("name")):
            owners.append({"id": owner.get("id") or "",
                           "name": owner.get("name") or "",
                           "type": owner.get("type") or ""})
    return owners


def _extract_render_services(payload) -> list:
    services = []
    rows = payload if isinstance(payload, list) else []
    for row in rows:
        svc = (row.get("service") if isinstance(row, dict)
               else None) or row
        if not isinstance(svc, dict) or not svc.get("id"):
            continue
        details = svc.get("serviceDetails") or {}
        if not isinstance(details, dict):
            details = {}
        services.append({
            "id": svc.get("id") or "",
            "name": svc.get("name") or svc.get("slug") or "",
            "type": svc.get("type") or "",
            "plan": (details.get("plan") or svc.get("plan")
                     or ""),
            "suspended": svc.get("suspended") or "",
            "ownerId": svc.get("ownerId") or "",
            "region": details.get("region") or "",
            "url": details.get("url") or "",
        })
    return services


def _render_metric_total(payload) -> float | None:
    """Sum a Render metrics time-series payload.

    Shapes seen/documented: a list of series
    {labels: {...}, values: [{timestamp, value}]}, the same
    under a "data" key, or plain value rows. Bandwidth-source
    series carry trafficSource labels: when a "total" series
    exists, sum only it (never total + parts together).
    Returns None when nothing numeric is present."""
    series = payload
    if isinstance(payload, dict):
        series = (payload.get("data") or payload.get("metrics")
                  or payload.get("values") or [])
    if not isinstance(series, list) or not series:
        return None
    dict_rows = [r for r in series if isinstance(r, dict)]
    totals = [r for r in dict_rows
              if ((r.get("labels") or {}).get("trafficSource")
                  == "total")]
    rows = totals or dict_rows
    total = 0.0
    found = False
    for row in rows:
        values = row.get("values")
        if isinstance(values, list):
            for point in values:
                value = (point.get("value")
                         if isinstance(point, dict) else point)
                try:
                    total += float(value)
                    found = True
                except (TypeError, ValueError):
                    continue
        elif "value" in row:
            try:
                total += float(row["value"])
                found = True
            except (TypeError, ValueError):
                continue
    for row in series:
        if isinstance(row, (int, float)):
            total += float(row)
            found = True
    return total if found else None


def render_usage_text(info: dict | None) -> str:
    """Admin Render Usage screen text (no key, ever)."""
    lines = ["📊 <b>Render Usage</b>", "━━━━━━━━━━━━━━━━━━"]
    if not info:
        lines += [
            "",
            "Render usage could not be read just now.",
            "Check that <code>RENDER_API_KEY</code> in Render "
            "Environment Variables is a valid Render API key, "
            "then tap Refresh.",
        ]
        return "\n".join(lines)
    for owner in (info.get("owners") or [])[:3]:
        if owner.get("name"):
            lines.append(
                "Workspace: "
                f"<b>{html.escape(str(owner['name']))}</b>")
    month = info.get("month") or ""
    bandwidth = info.get("bandwidth_bytes")
    if bandwidth is None:
        lines.append(
            f"🌐 Outbound bandwidth ({month}): "
            "<b>could not be read</b>")
    else:
        pct = _render_percent(bandwidth,
                              RENDER_FREE_BANDWIDTH_BYTES)
        lines.append(
            f"🌐 Outbound bandwidth ({month}): "
            f"<b>{_render_bytes(bandwidth)} / 5 GB</b>"
            + (f" — <b>{pct:.1f}% used</b>"
               if pct is not None else ""))
        if pct is not None and pct >= 90:
            lines.append(
                "⚠️ Bandwidth is at/above 90% of the free "
                "limit — free services can be suspended "
                "until next month if it runs out.")
    lines += [
        f"⏱️ Free instance hours: "
        f"<b>{RENDER_FREE_INSTANCE_HOURS} hours/month</b> "
        "limit — Render does not expose hours used via API; "
        "exact % is in Render Dashboard → Billing → "
        "Monthly Included Usage.",
        f"🔨 Build minutes: "
        f"<b>{RENDER_FREE_BUILD_MINUTES}/month</b> included "
        "(dashboard-only, same Billing page).",
    ]
    services = info.get("services") or []
    if services:
        lines.append("")
        lines.append(f"<b>Services ({len(services)})</b>")
        for svc in services[:10]:
            status = str(svc.get("suspended") or "")
            mark = ("⏸️" if status and status != "not_suspended"
                    else "✅")
            bits = [b for b in (svc.get("type"),
                                svc.get("plan"),
                                status.replace("_", " ")
                                if status else "") if b]
            lines.append(
                f"{mark} <b>{html.escape(str(svc.get('name') or svc.get('id')))}</b>"
                + (f" — {html.escape(' · '.join(str(b) for b in bits))}"
                   if bits else ""))
        if len(services) > 10:
            lines.append(f"…and {len(services) - 10} more.")
    lines += ["", "Limits reset at the start of each "
              "calendar month. Bandwidth can lag a little."]
    return "\n".join(lines)


def render_no_key_text() -> str:
    return (
        "📊 <b>Render Usage</b>\n"
        "━━━━━━━━━━━━━━━━━━\n\n"
        "Render usage is not connected yet.\n\n"
        "1. Render → Account Settings → API Keys → create "
        "an API key.\n"
        "2. Render → your service → Environment → add "
        "<code>RENDER_API_KEY</code> with that key.\n"
        "3. Redeploy, then open this screen again.\n\n"
        "⚠️ Never send the key in chat — Environment "
        "Variables only.")


async def _render_get(key: str, path: str,
                      params=None):
    headers = {"Authorization": f"Bearer {key}",
               "Accept": "application/json"}
    timeout = aiohttp.ClientTimeout(total=8)
    async with aiohttp.ClientSession(timeout=timeout) as session:
        async with session.get(
                RENDER_API_BASE + path, params=params,
                headers=headers) as resp:
            if resp.status != 200:
                return None
            return await resp.json(content_type=None)


async def fetch_render_usage(key: str | None = None,
                             now=None) -> dict | None:
    """Workspace/services + month bandwidth, or None (no key,
    bad key, API down). Never raises, never logs the key."""
    key = (key if key is not None else _render_api_key()).strip()
    if not key:
        return None
    now = now or datetime.now(timezone.utc)
    month_start = now.replace(day=1, hour=0, minute=0,
                              second=0, microsecond=0)
    try:
        owners = _extract_render_owners(
            await _render_get(key, "/owners",
                              params=[("limit", "20")]))
    except Exception:
        owners = []
    try:
        services = _extract_render_services(
            await _render_get(key, "/services",
                              params=[("limit", "100")]))
    except Exception:
        return None
    if not owners and not services:
        return None
    bandwidth = None
    service_ids = [s["id"] for s in services if s.get("id")][:20]
    if service_ids:
        params = [("startTime", str(int(month_start.timestamp()))),
                  ("endTime", str(int(now.timestamp())))]
        params += [("resource", sid) for sid in service_ids]
        try:
            bandwidth = _render_metric_total(
                await _render_get(key, "/metrics/bandwidth",
                                  params=params))
        except Exception:
            bandwidth = None
    return {"owners": owners, "services": services,
            "bandwidth_bytes": bandwidth,
            "month": month_start.strftime("%B %Y")}


async def show_admin_render_usage(update: Update,
                                  context) -> None:
    if not await _admin_guard(update, context):
        return
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton("🔄 Refresh",
                              callback_data="menu:admrender")],
        [InlineKeyboardButton("🛠️ Admin Setup",
                              callback_data="menu:adminsetup")]])
    if not _render_api_key():
        await _temp_show(update, context,
                         render_no_key_text(),
                         keyboard, edit=True, menu=True)
        return
    info = await fetch_render_usage()
    state(context).db.log_admin(
        user_id(update), "render_usage",
        detail="ok" if info else "unavailable")
    await _temp_show(update, context,
                     render_usage_text(info),
                     keyboard, edit=True, menu=True)


async def show_admin_activity_log(update: Update, context) -> None:
    if not await _admin_guard(update, context):
        return
    rows = state(context).db.list_admin_log(limit=20)
    lines = ["📜 <b>Admin Activity Log</b>", "━━━━━━━━━━━━━━━━━━"]
    if not rows:
        lines.append("No admin activity yet.")
    for r in rows:
        target = (f" → user <code>{r['target_user_id']}</code>"
                  if r["target_user_id"] else "")
        detail = (f" · {html.escape(r['detail'])}"
                  if r["detail"] else "")
        lines.append(
            f"• {_fmt_temp_date(r['created_at'])} — "
            f"<b>{html.escape(r['action'])}</b>{target}{detail}")
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton("⬅️ Admin Setup",
                             callback_data="menu:adminsetup")]])
    await _temp_show(update, context, "\n".join(lines),
                     keyboard, edit=True, menu=True)


async def admin_search_ask(update: Update, context) -> None:
    if not await _admin_guard(update, context):
        return
    state(context).set_pending(user_id(update), "admin_search")
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton("⬅️ User Email Accounts",
                             callback_data="menu:admemails")]])
    await _temp_show(
        update, context,
        "🔍 <b>Search users</b>\n\nSend a Telegram User ID, "
        "username, name or temporary email address, or /cancel.",
        keyboard, edit=True)


async def finish_admin_search(update: Update, context,
                              raw: str) -> None:
    if not is_owner(user_id(update)):
        return
    st = state(context)
    query = raw.strip()
    rows = st.db.admin_search_email_users(query)
    st.db.log_admin(user_id(update), "search_email_users",
                    detail=query[:80])
    await show_admin_email_users(
        update, context, page=0, rows=rows, total=len(rows),
        title=f"🔍 <b>Search:</b> {html.escape(query[:60])}")


# -- Admin Authenticator Management (owner only) ------------------------
# Export/transfer read straight from the database: the original
# Telegram account may be banned/deleted/inaccessible and no manual
# user backup is needed. Account NAMES are listed; secrets only
# ever leave inside the encrypted backup file, never in chat text
# or logs. Transfer copies rows; originals stay intact.

ADMIN_AUTH_PAGE_SIZE = 10
ADMIN_AUTH_NAMES_PER_PAGE = 30


def backup_payload(st: BotState, uid: int) -> dict:
    """Encrypted backup payload for one user (same format as
    /backup, so Import/Restore accepts it unchanged)."""
    st.combine_backfill(uid)
    links = st.db.conn.execute(
        "SELECT l.project, l.email, a.name AS account_name "
        "FROM combine_links l JOIN accounts a "
        "ON a.id = l.account_id AND a.user_id = l.user_id "
        "WHERE l.user_id = ? ORDER BY l.project, l.email",
        (uid,)).fetchall()
    return {
        "format": BACKUP_FORMAT,
        "version": BACKUP_VERSION,
        "created_at": datetime.now(timezone.utc).isoformat(),
        "salt": st.db.get_meta("salt"),
        "accounts": [
            {"name": row["name"],
             "secret_enc": base64.b64encode(
                 row["secret_enc"]).decode()}
            for row in st.db.all_accounts(uid)],
        # Combine (email + Authenticator by Project) rides in the
        # same backup file, so Import/Restore brings it back too.
        # Old backups without this key still restore fine.
        "combine": {
            "emails": [
                {"email": row["email"], "source": row["source"],
                 "project": row["project"]}
                for row in st.db.list_combine_emails(uid)],
            "links": [
                {"project": row["project"], "email": row["email"],
                 "account_name": row["account_name"]}
                for row in links],
        },
    }


async def show_admin_auth_users(update: Update, context,
                                page: int = 0, rows=None,
                                total: int | None = None,
                                title: str | None = None) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    if rows is None:
        rows, total = st.db.admin_list_auth_users(
            ADMIN_AUTH_PAGE_SIZE, page * ADMIN_AUTH_PAGE_SIZE)
        st.db.log_admin(user_id(update), "list_auth_users",
                        detail=f"page {page + 1}")
    pages = max(1, -(-(total or 0) // ADMIN_AUTH_PAGE_SIZE))
    lines = [title or "🔐 <b>User Authenticator Management</b>",
             "━━━━━━━━━━━━━━━━━━",
             f"{total} user(s) · page {page + 1}/{pages}",
             "Tap a user to see, export or transfer their "
             "authenticator accounts.", ""]
    buttons = []
    for row in rows:
        label = _admin_user_label(row)
        lines.append(
            f"• <b>{html.escape(label)}</b> "
            f"(ID <code>{row['user_id']}</code>) — "
            f"{row['account_count']} account(s)")
        buttons.append([InlineKeyboardButton(
            f"👤 {label[:30]} · {row['account_count']}🔐",
            callback_data=f"menu:admauthuser:{row['user_id']}")])
    if not rows:
        lines.append("No users found.")
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev", callback_data=f"menu:admauth:{page - 1}"))
    if page + 1 < pages:
        nav.append(InlineKeyboardButton(
            "Next ➡️", callback_data=f"menu:admauth:{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([
        InlineKeyboardButton("🔍 Search",
                             callback_data="menu:admauthsearch"),
        InlineKeyboardButton("📜 Activity Log",
                             callback_data="menu:admlog")])
    buttons.append([InlineKeyboardButton(
        "⬅️ Admin Setup", callback_data="menu:adminsetup")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True,
                     menu=True)


async def show_admin_auth_user(update: Update, context,
                               target_uid: int,
                               page: int = 0) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    row = st.db.admin_get_auth_user(target_uid)
    if row is None:
        await show_admin_auth_users(update, context)
        return
    names = st.db.list_accounts(target_uid)
    st.db.log_admin(user_id(update), "view_auth_user", target_uid,
                    detail=f"{len(names)} account(s)")
    pages = max(1, -(-len(names) // ADMIN_AUTH_NAMES_PER_PAGE))
    page = min(max(0, page), pages - 1)
    start = page * ADMIN_AUTH_NAMES_PER_PAGE
    lines = [
        f"👤 <b>{html.escape(_admin_user_label(row))}</b>",
        "━━━━━━━━━━━━━━━━━━",
        f"Telegram ID: <code>{target_uid}</code> · "
        f"{len(names)} authenticator account(s)",
        f"Last seen: "
        f"{html.escape((row['last_seen'] or '')[:10] or 'unknown')}",
        ""]
    if names:
        lines.append("<b>Accounts</b> (names only):")
        for i, name in enumerate(
                names[start:start + ADMIN_AUTH_NAMES_PER_PAGE],
                start + 1):
            lines.append(f"{i}. {html.escape(name)}")
        if pages > 1:
            lines.append(f"Page {page + 1}/{pages}")
    else:
        lines.append("No authenticator accounts stored.")
    buttons = []
    if names:
        buttons.append([InlineKeyboardButton(
            "📤 Export All Authenticator Data",
            callback_data=f"menu:admauthexport:{target_uid}")])
        buttons.append([InlineKeyboardButton(
            "🔁 Transfer to another Telegram ID",
            callback_data=f"menu:admauthxfer:{target_uid}")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev",
            callback_data=f"menu:admauthuser:{target_uid}:{page - 1}"))
    if page + 1 < pages:
        nav.append(InlineKeyboardButton(
            "Next ➡️",
            callback_data=f"menu:admauthuser:{target_uid}:{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([InlineKeyboardButton(
        "⬅️ User Authenticator Management",
        callback_data="menu:admauth")])
    await _temp_show(update, context, "\n".join(lines),
                     InlineKeyboardMarkup(buttons), edit=True,
                     menu=True)


async def do_admin_auth_export(update: Update, context,
                               target_uid: int) -> None:
    """Send the owner an encrypted backup file of one user's
    authenticator accounts (same format as /backup)."""
    if not await _admin_guard(update, context):
        return
    st = state(context)
    row = st.db.admin_get_auth_user(target_uid)
    if row is None or st.db.count_accounts(target_uid) == 0:
        await show_admin_auth_user(update, context, target_uid)
        return
    payload = backup_payload(st, target_uid)
    data = json.dumps(payload, indent=2).encode("utf-8")
    filename = ("authenticator-backup-user" + str(target_uid) + "-"
                + datetime.now(timezone.utc).strftime(
                    "%Y%m%d-%H%M%S") + ".json")
    st.db.log_admin(user_id(update), "export_authenticator",
                    target_uid,
                    detail=f"{len(payload['accounts'])} account(s)")
    await send_document_reply(
        update, context, ttl=MESSAGE_TTL_SECONDS,
        document=io.BytesIO(data), filename=filename,
        caption=(
            f"🔐 Encrypted authenticator backup for "
            f"{html.escape(_admin_user_label(row))} "
            f"(ID {target_uid}): "
            f"{len(payload['accounts'])} account(s). "
            "Restore it with 📥 Import / Restore (same "
            "ENCRYPTION_KEY). Store it somewhere safe — never "
            "share it. ⏳ Download now: this message "
            "auto-deletes in 2 minutes."),
        parse_mode=ParseMode.HTML)


async def admin_auth_search_ask(update: Update, context) -> None:
    if not await _admin_guard(update, context):
        return
    state(context).set_pending(user_id(update), "admin_auth_search")
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton("⬅️ User Authenticator Management",
                             callback_data="menu:admauth")]])
    await _temp_show(
        update, context,
        "🔍 <b>Search users</b>\n\nSend a Telegram User ID, "
        "username or name, or /cancel.",
        keyboard, edit=True)


async def finish_admin_auth_search(update: Update, context,
                                   raw: str) -> None:
    if not is_owner(user_id(update)):
        return
    st = state(context)
    query = raw.strip()
    rows = st.db.admin_search_auth_users(query)
    st.db.log_admin(user_id(update), "search_auth_users",
                    detail=query[:80])
    await show_admin_auth_users(
        update, context, page=0, rows=rows, total=len(rows),
        title=f"🔍 <b>Search:</b> {html.escape(query[:60])}")


async def admin_auth_transfer_ask(update: Update, context,
                                  target_uid: int) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    row = st.db.admin_get_auth_user(target_uid)
    if row is None or st.db.count_accounts(target_uid) == 0:
        await show_admin_auth_user(update, context, target_uid)
        return
    st.set_pending(user_id(update), "admin_auth_transfer",
                   target_uid)
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton(
            "⬅️ Back to user",
            callback_data=f"menu:admauthuser:{target_uid}")]])
    await _temp_show(
        update, context,
        "🔁 <b>Transfer Authenticator Data</b>\n\n"
        f"Copy all {st.db.count_accounts(target_uid)} account(s) "
        f"of <b>{html.escape(_admin_user_label(row))}</b> "
        f"(ID <code>{target_uid}</code>) to another Telegram "
        "account. The original accounts stay untouched.\n\n"
        "Send the <b>target Telegram User ID</b> (numbers only), "
        "or /cancel.",
        keyboard, edit=True)


async def finish_admin_auth_transfer(update: Update, context,
                                     source_uid: int,
                                     raw: str) -> None:
    if not is_owner(user_id(update)):
        return
    st = state(context)
    text = raw.strip()
    if not text.isdigit() or int(text) <= 0:
        st.set_pending(user_id(update), "admin_auth_transfer",
                       source_uid)
        await send_prompt(
            update, context,
            "❌ That is not a Telegram User ID. Send numbers "
            "only, or /cancel.", parse_mode=ParseMode.HTML)
        return
    dest_uid = int(text)
    if dest_uid == source_uid:
        await show_admin_auth_user(update, context, source_uid)
        return
    row = st.db.admin_get_auth_user(source_uid)
    label = _admin_user_label(row) if row else str(source_uid)
    dest_row = st.db.admin_get_auth_user(dest_uid)
    dest_label = (_admin_user_label(dest_row) if dest_row
                  else "new / unknown user")
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton(
            "✅ Yes, transfer",
            callback_data=(f"menu:admauthxferconfirm:"
                           f"{source_uid}:{dest_uid}"))],
        [InlineKeyboardButton(
            "❌ Cancel",
            callback_data=f"menu:admauthuser:{source_uid}")]])
    await _temp_show(
        update, context,
        "🔁 <b>Confirm transfer</b>\n\n"
        f"From: <b>{html.escape(label)}</b> "
        f"(ID <code>{source_uid}</code>), "
        f"{st.db.count_accounts(source_uid)} account(s)\n"
        f"To: <b>{html.escape(dest_label)}</b> "
        f"(ID <code>{dest_uid}</code>), currently "
        f"{st.db.count_accounts(dest_uid)} account(s)\n\n"
        "Duplicates are skipped; originals stay untouched.",
        keyboard, edit=False)


async def do_admin_auth_transfer(update: Update, context,
                                 source_uid: int,
                                 dest_uid: int) -> None:
    if not await _admin_guard(update, context):
        return
    st = state(context)
    added = skipped = 0
    for row in st.db.all_accounts(source_uid):
        secret = st.decrypt_cached(row["secret_enc"])
        if secret is None or normalize_secret(secret) is None:
            skipped += 1
            continue
        # add_named_secret skips an identical secret already at
        # the target, enforces the per-user limit, and renames
        # on a name clash so no account is lost.
        if st.add_named_secret(dest_uid, row["name"],
                               secret) == "added":
            added += 1
        else:
            skipped += 1
    st.db.log_admin(
        user_id(update), "transfer_authenticator", source_uid,
        detail=(f"to user {dest_uid}: {added} added, "
                f"{skipped} skipped"))
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton(
            "👤 View target user",
            callback_data=f"menu:admauthuser:{dest_uid}")],
        [InlineKeyboardButton(
            "⬅️ Back to source user",
            callback_data=f"menu:admauthuser:{source_uid}")]])
    await _temp_show(
        update, context,
        "✅ <b>Transfer done</b>\n\n"
        f"{added} account(s) copied to user "
        f"<code>{dest_uid}</code>, {skipped} skipped "
        "(duplicate or limit). The original accounts are "
        "untouched.",
        keyboard, edit=True)

async def on_temp_button(update: Update,
                         context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    parts = query.data.split(":")
    action = parts[1] if len(parts) > 1 else "menu"
    arg = None
    if len(parts) > 2:
        try:
            arg = int(parts[2])
        except ValueError:
            arg = None
    if action == "noop":
        return
    if action == "menu":
        state(context).clear_pending(user_id(update))
        await show_temp_menu(update, context, edit=True)
    elif action == "main":
        state(context).clear_pending(user_id(update))
        await show_main_menu(update, context)
    elif action == "new":
        await temp_new_email(update, context)
    elif action == "custom":
        await temp_custom_ask(update, context)
    elif action == "cdompage" and arg is not None:
        pending = state(context).get_pending(user_id(update))
        if pending and pending[0] == "temp_custom_domain":
            data = pending[1]
            await _temp_show_domains(update, context, data["name"],
                                     data["domains"], page=arg,
                                     edit=True)
        else:
            await temp_custom_ask(update, context)
    elif action == "cdom" and arg is not None:
        pending = state(context).get_pending(user_id(update))
        if pending and pending[0] == "temp_custom_domain" \
                and 0 <= arg < len(pending[1]["domains"]):
            await temp_custom_create(
                update, context, pending[1]["name"],
                pending[1]["domains"][arg])
        else:
            await temp_custom_ask(update, context)
    elif action == "csuggest":
        pending = state(context).get_pending(user_id(update))
        if pending and pending[0] == "temp_custom_suggest":
            await temp_custom_create(update, context,
                                     pending[1]["name"],
                                     pending[1]["domain"])
        else:
            await temp_custom_ask(update, context)
    elif action == "list":
        await temp_my_emails(update, context, page=arg or 0)
    elif action == "email" and arg is not None:
        await temp_email_detail(update, context, arg)
    elif action == "del" and arg is not None:
        await temp_delete_ask(update, context, arg)
    elif action == "delconfirm" and arg is not None:
        await temp_delete_confirm(update, context, arg)
    elif action == "inbox":
        await temp_inbox(update, context, email_id=arg)
    elif action == "refresh":
        await temp_inbox(update, context, email_id=arg, refresh=True)
    elif action == "msg" and arg is not None:
        await temp_read_message(update, context, arg)
    elif action == "instant":
        # Default ON. Turning OFF needs confirmation first;
        # turning back ON is immediate.
        if state(context).db.get_temp_instant_check(
                user_id(update)):
            await temp_instant_off_ask(update, context)
        else:
            state(context).db.set_temp_instant_check(
                user_id(update), True)
            await show_temp_menu(update, context, edit=True)
    elif action == "instantkeep":
        await show_temp_menu(update, context, edit=True)
    elif action == "instantoff":
        state(context).db.set_temp_instant_check(
            user_id(update), False)
        await show_temp_menu(update, context, edit=True)
    elif action == "logininfo":
        # Direct show — no password gate on Login ID/Password
        # itself (the bot Lock above is the only gate).
        await temp_login_info(update, context)
    elif action == "acctnew":
        await temp_create_account(update, context)
    elif action == "acctpage" and arg is not None:
        await temp_login_info(update, context, page=arg)
    elif action == "acctswitch" and arg is not None:
        await temp_switch_account(update, context, arg)
    elif action == "acctrename" and arg is not None:
        await temp_rename_account_ask(update, context, arg)
    elif action == "acctdel" and arg is not None:
        await temp_delete_account_ask(update, context, arg)
    elif action == "acctdelconfirm" and arg is not None:
        await temp_delete_account_confirm(update, context, arg)
    elif action == "history":
        await temp_otp_history(update, context)
    elif action == "recreate":
        await temp_recreate_ask(update, context)
    elif action == "recreateconfirm":
        await temp_recreate_confirm(update, context)
    else:
        await show_temp_menu(update, context, edit=True)


async def _notify_temp_mail(app: Application, uid: int, row) -> bool:
    """Push one new temp-mail message to its owner only. A mail
    with an OTP is the last email OTP: permanent latest-1 in
    the email-OTP slot (separate from Authenticator), no
    timer. A plain mail is the last email:
    permanent latest-1 in its own mail slot. Neither category
    evicts the other, or the last option/menu."""
    context = SimpleNamespace(application=app, bot=app.bot)
    lines = ["💌 <b>New email</b>"]
    subject = _clean_mail_field(row["subject"] or "")[:120]
    if subject:
        lines.append(f"<b>{html.escape(subject)}</b>")
    sender = (_clean_mail_sender(row["sender"] or "")
              or project_from_mail("", row["subject"]) or "")
    lines.append(f"From: {html.escape(sender or 'Unknown')}")
    if row["email"]:
        lines.append(f"To: <code>{html.escape(row['email'])}</code>")
    buttons = []
    if row["otp"]:
        lines.append(f"\n🔑 OTP: <code>{html.escape(row['otp'])}</code>")
        buttons.append([_copy_button("📋 Copy OTP", row["otp"])])
    buttons.append([
        InlineKeyboardButton("👁️ Read",
                             callback_data=f"temp:msg:{row['id']}"),
        InlineKeyboardButton("📨 Inbox", callback_data="temp:inbox")])
    buttons.append(back_home_row("⬅️ Back", "temp:menu"))
    try:
        sent = await app.bot.send_message(
            chat_id=uid, text="\n".join(lines),
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup(buttons))
    except TelegramError:
        return False
    if row["otp"]:
        await track_temp_otp_message(context, uid, sent.message_id)
    else:
        await track_mail_message(context, uid, sent.message_id)
    # Combined ACC tracking AFTER the code is visible, in the
    # background: it scans accounts/links in the DB and used to
    # sit in front of every temp OTP send.
    st = app.bot_data["state"]

    async def _track() -> None:
        try:
            st.track_email_used(
                uid, row["email"], "temp",
                project_from_mail(row["sender"], row["subject"]))
        except Exception:
            pass

    st.spawn_background(_track())
    return True


async def _push_temp_rows(st: BotState, app: Application, uid: int,
                          rows: list) -> None:
    """Push owed temp-mail notifications (OTP first, oldest ->
    newest so latest-1 ends on the newest code, then plain mail).

    Runs OUTSIDE the per-user Kuku lock: a slow Telegram send used
    to hold that lock, so the next 1s poll (and every menu tap)
    queued behind it. In-flight ids are claimed so a poll that
    starts meanwhile cannot push the same mail twice. Mail for an
    address the user no longer has is marked notified instead of
    staying owed forever and being retried every poll."""
    if not rows:
        return
    known = {r["email"].lower() for r in st.db.list_temp_emails(
        uid, all_accounts=True)}
    ordered = sorted(rows, key=lambda row: row["id"])
    ordered = ([r for r in ordered if r["otp"]]
               + [r for r in ordered if not r["otp"]])
    for row in ordered:
        key = (uid, row["id"])
        if key in st.temp_notifying:
            continue
        if (row["email"] or "").lower() not in known:
            st.db.mark_temp_message_notified(uid, row["id"])
            continue
        st.temp_notifying.add(key)
        try:
            if await _notify_temp_mail(app, uid, row):
                st.db.mark_temp_message_notified(uid, row["id"])
        finally:
            st.temp_notifying.discard(key)


async def _temp_sync_inbox(st: BotState, uid: int, sess: dict,
                           notify_app: Application | None,
                           client: KukuClient | None = None,
                           baseline: bool = False,
                           defer_notify: list | None = None,
                           account_id: int | None = None) -> int:
    """Fetch the Kuku inbox, save new messages (deduped by num),
    and push a notification for every message not yet notified.

    A message first saved by an Inbox view (notify_app=None) stays
    notified=0, so the next poll still pushes it — viewing the
    inbox never suppresses the notification. Baseline syncs (fresh
    session) save old mail as already notified. Caller holds the
    per-user lock and persists the session afterwards. Returns
    new-message count.

    Speed: cache-busted 1s inbox poll; verification-looking mail
    is fetched/saved/notified BEFORE plain mail bodies, so an OTP
    never waits behind a burst of newsletters; when the inbox
    preview already carries the code, no second body request is
    made before notifying; other bodies fetch concurrently; rows
    save oldest-first (Kuku num order) so latest-1 OTP retention
    ends on the newest code. With defer_notify, owed rows are
    collected for the caller to push AFTER releasing the lock."""
    client = client or KUKU_CLIENT
    started = time.monotonic()
    if account_id is None:
        account_id = sess.get("_account_id")
    if account_id is not None and \
            st.db.get_temp_account(uid, account_id) is None:
        account_id = None  # stale/foreign session marker
    email_rows = (st.db.list_temp_emails(uid, account_id=account_id)
                  if account_id is not None
                  else st.db.list_temp_emails(uid))
    known = {r["email"].lower() for r in email_rows}
    entries = await client.fetch_inbox(sess, known_emails=known)
    fetch_done = time.monotonic()
    owed: list = []

    def _num_key(entry) -> tuple:
        num = str(entry.get("num") or "")
        return (0, int(num)) if num.isdigit() else (1, num)

    # One batched existence query, not one SELECT per entry.
    existing_by_num = st.db.get_temp_messages_by_nums(
        uid, [str(e["num"]) for e in entries[:50]],
        account_id=account_id)
    new_entries = []
    for entry in entries[:50]:
        existing = existing_by_num.get(str(entry["num"]))
        if existing is not None:
            if not existing["notified"] and not baseline:
                owed.append(existing)
            continue
        new_entries.append(entry)
    # Oldest first, whatever order Kuku returned them in. A huge
    # burst syncs the newest 20 now; the rest next poll, so the
    # newest OTP never waits behind dozens of body fetches.
    new_entries.sort(key=_num_key)
    if len(new_entries) > 20:
        new_entries = new_entries[-20:]
    for entry in new_entries:
        preview = entry.get("preview", "") or ""
        subject = entry.get("subject", "") or ""
        # Fast path: code already in subject/inbox preview ->
        # notify from that, Read fetches the full body later.
        entry["_preview_otp"] = (
            extract_temp_otp(subject, preview)
            if preview and looks_like_verification(
                entry.get("sender", ""), subject, preview)
            else extract_temp_otp(subject, ""))
        entry["_priority"] = bool(
            entry["_preview_otp"]
            or looks_like_verification(
                entry.get("sender", ""), subject, preview))

    semaphore = asyncio.Semaphore(8)

    async def fetch_body(entry) -> str:
        if entry.get("_preview_otp"):
            return ""
        async with semaphore:
            try:
                return await client.fetch_mail_content(
                    sess, entry["num"], entry["key"])
            except KukuError:
                return ""  # headers now; Read can fetch body later

    new_count = 0
    body_ms = 0.0

    async def save_phase(phase_entries) -> None:
        """Fetch bodies (concurrently), save oldest-first with a
        single commit, collect owed rows for this phase."""
        nonlocal new_count, body_ms
        if not phase_entries:
            return
        t0 = time.monotonic()
        bodies = await asyncio.gather(
            *(fetch_body(entry) for entry in phase_entries))
        body_ms += (time.monotonic() - t0) * 1000
        for entry, body in zip(phase_entries, bodies):
            recipient = entry.get("recipient") or ""
            if recipient not in known:
                # Recipient not parsed / not one of ours: attribute
                # to the only address if there is exactly one, else
                # keep the parsed recipient (deleted address).
                recipient = (next(iter(known)) if len(known) == 1
                             else recipient)
            otp = (entry.get("_preview_otp")
                   or extract_temp_otp(entry.get("subject", ""), body))
            message_id = st.db.add_temp_message(
                uid, recipient, entry["num"], entry["key"],
                (_clean_mail_sender(entry.get("sender", ""))
                 or _sender_from_mail_body(body)),
                _clean_mail_field(entry.get("subject", "")),
                body, otp,
                entry.get("date")
                or datetime.now(timezone.utc).isoformat(),
                notified=baseline, commit=False,
                account_id=account_id)
            if message_id is None:
                continue  # raced duplicate
            new_count += 1
            if not baseline:
                row = st.db.get_temp_message(uid, message_id)
                if row is not None:
                    owed.append(row)
        st.db.commit()

    # OTP-looking mail first: its notification goes out before any
    # plain-mail body is even fetched.
    await save_phase([e for e in new_entries if e["_priority"]])
    if notify_app is not None and not baseline and owed:
        # Flush anything still owed from before (Inbox view, beyond
        # the fetch window) with the priority batch, so an older
        # owed OTP can never land after — and delete — the newest.
        owed_ids = {row["id"] for row in owed}
        for row in st.db.list_unnotified_temp_messages(
                uid, account_id=account_id):
            if row["id"] not in owed_ids:
                owed.append(row)
        if defer_notify is not None:
            # Push the OTP batch NOW as a task: it must not wait
            # for plain-mail bodies below, nor for the caller to
            # release the lock. _push_temp_rows claims in-flight
            # ids, so no later poll can double-push these.
            asyncio.create_task(
                _push_temp_rows(st, notify_app, uid, list(owed)))
        else:
            await _push_temp_rows(st, notify_app, uid, owed)
        owed = []
    await save_phase([e for e in new_entries if not e["_priority"]])
    if notify_app is not None and not baseline and owed:
        if defer_notify is not None:
            defer_notify.extend(owed)
        else:
            await _push_temp_rows(st, notify_app, uid, owed)
    elapsed = time.monotonic() - started
    if new_count or elapsed > 1:
        # Railway log: separates bot-side delay (fetch/body/notify
        # phases) from sender->Kuku delivery delay when an OTP
        # feels late. fetch = Kuku inbox round trip.
        log.info(
            "Temp sync user %s: %.2fs (fetch %.0fms, body %.0fms), "
            "%s entries, %s new",
            uid, elapsed, (fetch_done - started) * 1000, body_ms,
            len(entries), new_count)
    return new_count



async def _temp_poll_user(app: Application, uid: int,
                          account_id: int | None = None) -> None:
    """Poll one account (default current). Every active account
    is polled, so mail to an old account still arrives even
    while another account is current."""
    st: BotState = app.bot_data["state"]
    deferred: list = []
    async with _temp_lock(st, uid, account_id):
        try:
            sess = _load_temp_session(st, uid,
                                      account_id=account_id)
            if sess is None:
                return
            acct_id = sess.get("_account_id")
            before = json.dumps(sess, sort_keys=True)
            # OTP batch pushes as a task inside the sync; plain
            # mail defers to after the lock is released, so a slow
            # Telegram send never stalls the next poll/menu tap.
            await _temp_sync_inbox(st, uid, sess, notify_app=app,
                                   defer_notify=deferred,
                                   account_id=acct_id)
            # Only write when cookies/csrf actually rotated: an
            # encrypt+commit every 1s poll was pure overhead.
            if json.dumps(sess, sort_keys=True) != before:
                _save_temp_session(st, uid, sess)
            _temp_clear_backoff(st, uid, account_id)
        except KukuSessionDead:
            row = st.db.get_temp_session(uid,
                                         account_id=account_id)
            already_dead = row is not None and row["status"] != "active"
            st.db.set_temp_session_status(
                uid, "dead", account_id=account_id)
            if not already_dead:
                name = row["name"] if row is not None else "Account"
                try:
                    await app.bot.send_message(
                        chat_id=uid,
                        text=f"⚠️ Your temporary-email account "
                             f"{name} stopped working, so new "
                             "mail to it can no longer be checked. "
                             "Open 📧 Temporary Email → "
                             "🔑 Login ID/Password to switch "
                             "account or create a new one.",
                        reply_markup=ensure_back_home(
                            temp_menu_keyboard(st, uid)))
                except TelegramError:
                    pass
        except KukuChallenge:
            delay = _temp_backoff(st, uid, account_id)
            log.info("Temp email challenge user %s; backoff %ss",
                     uid, int(delay))
        except KukuError:
            _temp_transient_retry(st, uid, account_id)
            log.info("Temp email poll failed user %s; "
                     "retry next poll tick", uid)
    if deferred:
        await _push_temp_rows(st, app, uid, deferred)


async def temp_mail_poller(app: Application) -> None:
    """Per-account interval (Instant Check ON = 1s, OFF = 60s),
    first poll immediately, challenge backoff 1/2/4/8s but
    plain network failures retry next tick. Every active
    account with at least one saved address is polled, current
    or old, so no account's OTP is missed."""
    st: BotState = app.bot_data["state"]
    next_poll: dict[tuple, float] = {}
    running: dict[tuple, asyncio.Task] = {}
    active: list[tuple] = []
    intervals: dict[tuple, int] = {}
    refresh_at = 0.0
    try:
        while True:
            try:
                now = time.monotonic()
                # Cache the session list + intervals for 0.5s so
                # a new address/toggle starts polling almost at
                # once without hammering SQLite every tick.
                if now >= refresh_at:
                    refresh_at = now + 0.5
                    rows = st.db.list_active_temp_sessions()
                    active = [(row["user_id"], row["account_id"])
                              for row in rows]
                    intervals = {
                        (row["user_id"], row["account_id"]): (
                            TEMP_POLL_INSTANT_SECONDS
                            if row["instant_check"]
                            else TEMP_POLL_SLOW_SECONDS)
                        for row in rows}
                for key in list(next_poll):
                    if key not in active:
                        next_poll.pop(key, None)
                for uid, acct_id in active:
                    key = (uid, acct_id)
                    if key not in next_poll:
                        # First poll now: staggering added up to
                        # ~1s to the first OTP after a restart or
                        # a newly created address.
                        next_poll[key] = now
                    interval = intervals.get(
                        key, TEMP_POLL_INSTANT_SECONDS)
                    # Toggled to Instant while a 60s wait was
                    # pending: pull the next check in to now.
                    if next_poll[key] > now + interval:
                        next_poll[key] = now
                    if now < next_poll[key]:
                        continue
                    if now < st.temp_retry_after.get(key, 0):
                        next_poll[key] = st.temp_retry_after[key]
                        continue
                    task = running.get(key)
                    if task is not None and not task.done():
                        # Previous poll still running: never overlap
                        # polls for the same user, but re-check in
                        # 50ms — adding a full interval here made
                        # every slow poll cost an extra second.
                        next_poll[key] = now + 0.05
                        continue
                    next_poll[key] = now + interval
                    running[key] = asyncio.create_task(
                        _temp_poll_user(app, uid, acct_id))
            except asyncio.CancelledError:
                raise
            except Exception:
                log.exception("Temp email poller round failed")
            # Wake at the next due poll (capped), not on a fixed
            # 0.2s tick that added up to 200ms to every OTP.
            now = time.monotonic()
            due = [t for t in next_poll.values() if t > now]
            await asyncio.sleep(
                max(0.01, min(0.2, min(due) - now)) if due else 0.2)
    finally:
        for task in running.values():
            task.cancel()


# --------------------------------------------------------------------------
# /start and /help
# --------------------------------------------------------------------------

# Owner-set /start welcome photo (Telegram file_id in meta, set via
# /setwelcome). Unset: /start is the plain text below.
WELCOME_PHOTO_META_KEY = "welcome_photo"

HELP_TEXT = (
    "✨ <b>Welcome to Ultimate Premium Bot</b> ✨\n"
    "━━━━━━━━━━━━━━━━━━\n"
    "🔐 <b>Authenticator</b> — your 2FA codes\n"
    "📧 <b>Temporary Email</b> — disposable addresses + OTP\n"
    "📩 <b>Gmail OTP</b> — verification codes from your Gmails\n"
    "🔗 <b>Combined ACC</b> — email + Authenticator together\n"
    "──────────────────\n"
    "Use the menu buttons below. Your data is private to you.\n\n"
    "✨ <i>Made by Salauddin Hossain</i>"
)

ABOUT_TEXT = (
    "✨ <b>Ultimate Premium Bot</b> ✨\n"
    "━━━━━━━━━━━━━━━━━━\n"
    "Your all-in-one secure assistant — fast, private and "
    "easy to use.\n\n"
    "🔐 <b>Authenticator</b>\n"
    "Store your 2FA accounts and get all your codes together. "
    "Add by secret key, otpauth:// URL or QR photo — codes "
    "refresh automatically, with search, rename, export and "
    "encrypted backup.\n"
    "──────────────────\n"
    "📧 <b>Temporary Email</b>\n"
    "Create instant disposable email addresses, or a custom "
    "address with your own name. OTP codes arrive here "
    "instantly, with Inbox and OTP History.\n"
    "──────────────────\n"
    "📩 <b>Gmail OTP</b>\n"
    "Connect up to 10 Gmails and receive verification codes "
    "from anywhere, forwarded here instantly — no need to "
    "wait for the Gmail app.\n"
    "──────────────────\n"
    "🔗 <b>Combined ACC</b>\n"
    "Copy or use an email from Temporary Email, Dot Generator "
    "or Gmail, then add its Authenticator — both stay together "
    "here under the Project name, with the live code.\n"
    "──────────────────\n"
    "🔒 <b>Private &amp; Secure</b>\n"
    "Your data is visible only to you and protected with "
    "encryption.\n"
    "━━━━━━━━━━━━━━━━━━"
)


def about_text() -> str:
    # Total user count is admin-only (Admin Setup -> Users),
    # never shown in public About.
    text = ABOUT_TEXT
    if OWNER_USERNAME:
        text += (f"\n📩 <b>Contact:</b> "
                 f"@{html.escape(OWNER_USERNAME)}")
    return text + "\n✨ <i>Made by Salauddin Hossain</i>"


# There is deliberately NO inline "Main Menu" message/keyboard:
# the main menu lives only in the persistent reply keyboard below
# the text input, so it never piles up in the chat. "Back to Main
# Menu" deletes the inline submenu and shows the welcome once,
# carrying that bottom keyboard (see show_main_menu).

# Persistent reply keyboard below the text input (4 buttons, no Help).
KB_AUTHENTICATOR = "🔐 Authenticator"
KB_TEMP_EMAIL = "📧 Temporary Email"
KB_GMAIL = "📩 Gmail"
KB_COMBINE = "🔗 Combined ACC"
# Old bottom-keyboard label (before the rename): taps on a
# not-yet-refreshed keyboard still open Combined ACC.
KB_COMBINE_LEGACY = "🔗 Combine"
KB_ABOUT = "ℹ️ About"
KB_ADMIN_SETUP = "🛠️ Admin Setup"
MAIN_KEYBOARD_LABELS = (KB_AUTHENTICATOR, KB_TEMP_EMAIL,
                        KB_GMAIL, KB_COMBINE, KB_COMBINE_LEGACY, KB_ABOUT,
                        KB_ADMIN_SETUP)


def main_reply_keyboard(uid: int | None = None) -> ReplyKeyboardMarkup:
    """Always-visible menu under the message box. The owner also
    gets an Admin Setup button; other users never see it."""
    rows = [[KeyboardButton(KB_AUTHENTICATOR),
             KeyboardButton(KB_TEMP_EMAIL)],
            [KeyboardButton(KB_GMAIL),
             KeyboardButton(KB_COMBINE)],
            [KeyboardButton(KB_ABOUT)]]
    if uid is not None and is_owner(uid):
        rows.append([KeyboardButton(KB_ADMIN_SETUP)])
    return ReplyKeyboardMarkup(
        rows, resize_keyboard=True, is_persistent=True,
        one_time_keyboard=False)


async def show_main_menu(update: Update, context) -> None:
    """Show the welcome once, with the main menu in the persistent
    reply keyboard below the text input — never as an inline
    "Main Menu" message piling up in the chat.

    From Home, the inline submenu message is deleted
    first; the single welcome message that replaces it is tracked
    for latest-1 menu retention (no timed auto-delete), so going
    Home again and again still leaves at most the latest 1 menu
    messages. If the owner set a welcome photo (/setwelcome), it
    is that photo with the welcome text as its caption."""
    uid = user_id(update)
    # Serialise per user: rapid Home//start taps queue here
    # instead of racing duplicate welcome sends; each queued tap
    # then evicts the previous welcome via latest-1 tracking, so
    # exactly one welcome remains.
    lock = state(context).main_menu_locks.setdefault(
        uid, asyncio.Lock())
    async with lock:
        await _show_main_menu_once(update, context, uid)


async def _show_main_menu_once(update: Update, context, uid) -> None:
    query = getattr(update, "callback_query", None)
    message = getattr(query, "message", None) if query else None
    # Home//start: the old menu/prompt screen goes away; the new
    # welcome (below) evicts the old welcome via its own slot.
    asyncio.create_task(clear_menu_screen(context, uid))
    if message is not None:
        # Delete the submenu in the background while the welcome
        # is being sent, instead of serialising two round-trips.
        # delete_menu_message refuses OTP/email messages, so
        # tapping Home on the last OTP/email keeps it in place.
        asyncio.create_task(delete_menu_message(
            context, uid, message.chat_id, message.message_id))
    keyboard = main_reply_keyboard(uid)
    file_id = state(context).db.get_meta(WELCOME_PHOTO_META_KEY)
    if file_id:
        try:
            await send_photo_reply(
                update, context, ttl=None, menu=True, photo=file_id,
                caption=HELP_TEXT, parse_mode=ParseMode.HTML,
                reply_markup=keyboard)
            return
        except TelegramError:
            # Stale/invalid file_id: fall back to the text welcome.
            log.warning("Welcome photo send failed; text fallback",
                        exc_info=True)
    await send_reply(update, context, HELP_TEXT, ttl=None, menu=True,
                     parse_mode=ParseMode.HTML,
                     reply_markup=keyboard)


AUTHENTICATOR_MENU_TEXT = (
    "🔐 <b>Authenticator</b>\n"
    "━━━━━━━━━━━━━━━━━━")


def authenticator_keyboard() -> InlineKeyboardMarkup:
    # Authenticator menu only (no Gmail here — that lives in the
    # reply keyboard / main menu). Short title, buttons only.
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("👤 Accounts",
                              callback_data="menu:accounts"),
         InlineKeyboardButton("➕ Add",
                              callback_data="menu:add")],
        [InlineKeyboardButton("📤 Export",
                              callback_data="menu:export"),
         InlineKeyboardButton("📥 Import",
                              callback_data="menu:import")],
        [InlineKeyboardButton("💾 Backup",
                              callback_data="menu:backup"),
         InlineKeyboardButton("🗑️ Delete",
                              callback_data="menu:delete")],
        [howto_button("authenticator")],
        [home_button()],
    ])


async def show_authenticator_menu(update: Update, context) -> None:
    """Authenticator tap: short title + option buttons only."""
    await send_reply(update, context, AUTHENTICATOR_MENU_TEXT,
                     parse_mode=ParseMode.HTML, menu=True,
                     reply_markup=authenticator_keyboard())


async def show_delete_menu(update: Update, context) -> None:
    """Delete submenu: pick one account, or Delete All, or Back."""
    rows = state(context).db.all_accounts(user_id(update))
    if not rows:
        await send_reply(update, context,
                         "🗑️ <b>Delete</b>\n\nNo accounts saved yet.",
                         parse_mode=ParseMode.HTML, menu=True,
                         reply_markup=with_home_button(
                             authenticator_keyboard()))
        return
    keyboard = InlineKeyboardMarkup(
        list(account_keyboard(rows, "del", nav=False).inline_keyboard)
        + [[InlineKeyboardButton("🗑️ Delete All",
                                 callback_data="menu:deleteall")],
           back_home_row("⬅️ Back", "menu:auth")])
    await send_reply(
        update, context,
        "🗑️ <b>Delete</b>\n\nSelect an account to delete:",
        parse_mode=ParseMode.HTML, menu=True, reply_markup=keyboard)



# --------------------------------------------------------------------------
# Combine: email + Authenticator together, by Project
# --------------------------------------------------------------------------

COMBINE_PER_PAGE = 10

COMBINE_MENU_TEXT = (
    "🔗 <b>Combined ACC</b>\n"
    "━━━━━━━━━━━━━━━━━━\n"
    "Your email and Authenticator together, by Project.")


def _combine_counts(emails: int, authenticators: int) -> str:
    return (f"{emails} email{'s' if emails != 1 else ''} · "
            f"{authenticators} Authenticator"
            f"{'s' if authenticators != 1 else ''}")


def combine_accounts_text(projects) -> str:
    """My Accounts: one line per Project with its counts."""
    if not projects:
        return ("👤 <b>My Accounts</b>\n"
                "━━━━━━━━━━━━━━━━━━\n\n"
                "No account in Combined ACC yet.\n\n"
                "Copy or use an email from Temporary Email, "
                "Dot Generator or Gmail. When you add its "
                "Authenticator, both will show here together "
                "under the Project name.")
    lines = ["👤 <b>My Accounts</b>", "━━━━━━━━━━━━━━━━━━", ""]
    for i, row in enumerate(projects, 1):
        lines.append(
            f"{i}. 📁 <b>{html.escape(row['project'])}</b> — "
            + _combine_counts(row["emails"],
                              row["authenticators"]))
    lines.append("\nTap a Project below.")
    return "\n".join(lines)


def combine_menu_keyboard() -> InlineKeyboardMarkup:
    """Combine menu: My Accounts, Backup, Restore."""
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("👤 My Accounts",
                              callback_data="combine:accounts:0")],
        [InlineKeyboardButton("💾 Backup",
                              callback_data="menu:backup"),
         InlineKeyboardButton("📥 Restore",
                              callback_data="menu:import")],
        [InlineKeyboardButton("📤 Export QR",
                              callback_data="combine:exportqr"),
         InlineKeyboardButton("📥 Restore QR",
                              callback_data="combine:restoreqr")],
        [home_button()],
    ])


def combine_accounts_keyboard(projects, page: int = 0,
                              pages: int = 1) -> InlineKeyboardMarkup:
    buttons = [[InlineKeyboardButton(
        f"📁 {row['project']} — "
        + _combine_counts(row["emails"], row["authenticators"]),
        callback_data=f"combine:p:{row['project_hash']}:0")]
        for row in projects]
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev", callback_data=f"combine:accounts:{page - 1}"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton(
            "Next ➡️", callback_data=f"combine:accounts:{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([home_button()])
    return InlineKeyboardMarkup(buttons)


async def show_combine_menu(update: Update, context) -> None:
    await send_reply(
        update, context, COMBINE_MENU_TEXT,
        parse_mode=ParseMode.HTML, menu=True,
        reply_markup=combine_menu_keyboard())


async def show_combine_accounts(update: Update, context,
                                page: int = 0) -> None:
    """My Accounts -> Projects; tap a Project for its accounts."""
    st = state(context)
    uid = user_id(update)
    st.combine_backfill(uid)
    projects = st.db.list_combine_projects(uid)
    pages = max(1, (len(projects) + COMBINE_PER_PAGE - 1)
                // COMBINE_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    page_rows = projects[page * COMBINE_PER_PAGE:
                         (page + 1) * COMBINE_PER_PAGE]
    await send_reply(
        update, context, combine_accounts_text(page_rows),
        parse_mode=ParseMode.HTML, menu=True,
        reply_markup=combine_accounts_keyboard(page_rows, page, pages))


def combine_project_text(st: BotState, entries, page: int = 0,
                         pages: int = 1) -> str:
    project = entries[0]["project"] if entries else "Project"
    emails = len({e["email_key"] for e in entries})
    lines = [f"📁 <b>{html.escape(project)}</b>",
             _combine_counts(emails, len(entries)), ""]
    start = page * COMBINE_PER_PAGE
    for i, entry in enumerate(
            entries[start:start + COMBINE_PER_PAGE], start + 1):
        secret = st.decrypt_cached(entry["secret_enc"])
        code_text = "⚠️ unreadable"
        if secret:
            try:
                code, remaining = totp_now(secret)
                code_text = f"<code>{code}</code> ({remaining}s)"
            except Exception:
                code_text = "⚠️ invalid secret"
        lines.append(f"{i}. 📧 <code>{html.escape(entry['email'])}</code>")
        lines.append(
            f"    🔐 {html.escape(entry['live_name'])} — {code_text}")
    if pages > 1:
        lines.append(f"\nPage {page + 1}/{pages}")
    return "\n".join(lines)


async def show_combine_project(update: Update, context,
                               project_hash: str,
                               page: int = 0) -> None:
    st = state(context)
    uid = user_id(update)
    entries = st.db.list_combine_entries(uid, project_hash)
    if not entries:
        await show_combine_accounts(update, context)
        return
    pages = max(1, (len(entries) + COMBINE_PER_PAGE - 1)
                // COMBINE_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    start = page * COMBINE_PER_PAGE
    buttons = []
    for i, entry in enumerate(
            entries[start:start + COMBINE_PER_PAGE], start + 1):
        secret = st.decrypt_cached(entry["secret_enc"])
        code = ""
        if secret:
            try:
                code = totp_now(secret)[0]
            except Exception:
                code = ""
        row = [_copy_button(f"📋 Email {i}", entry["email"])]
        if code:
            row.append(_copy_button(f"📋 Code {i}", code))
        buttons.append(row)
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(
            "⬅️ Prev",
            callback_data=f"combine:p:{project_hash}:{page - 1}"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton(
            "Next ➡️",
            callback_data=f"combine:p:{project_hash}:{page + 1}"))
    if nav:
        buttons.append(nav)
    buttons.append([
        InlineKeyboardButton("🔄 Refresh",
                             callback_data=(
                                 f"combine:p:{project_hash}:{page}")),
        InlineKeyboardButton("🔗 All Projects",
                             callback_data="combine:accounts:0")])
    buttons.append([home_button()])
    await send_reply(
        update, context,
        combine_project_text(st, entries, page, pages),
        parse_mode=ParseMode.HTML, menu=True,
        reply_markup=InlineKeyboardMarkup(buttons))


def combine_export_accounts(st: BotState, uid: int):
    """Combined accounts for Export QR, named "Project:email" so
    Restore QR recreates the Combine link (Project + email +
    Authenticator) even on a fresh account."""
    st.combine_backfill(uid)
    rows = st.db.conn.execute(
        "SELECT l.project, l.email, a.secret_enc "
        "FROM combine_links l JOIN accounts a "
        "ON a.id = l.account_id AND a.user_id = l.user_id "
        "WHERE l.user_id = ? ORDER BY l.project, l.email",
        (uid,)).fetchall()
    accounts, unreadable = [], 0
    for row in rows:
        secret = st.decrypt_cached(row["secret_enc"])
        if secret is None:
            unreadable += 1
        else:
            accounts.append(
                (f"{row['project']}:{row['email']}", secret))
    return accounts, unreadable


async def combine_export_qr(update: Update, context) -> None:
    st = state(context)
    accounts, unreadable = combine_export_accounts(
        st, user_id(update))
    if not accounts:
        await send_reply(
            update, context,
            "🔗 <b>Export QR</b>\n\nNo account in Combined ACC yet. "
            "Add an email + Authenticator first, then export.",
            parse_mode=ParseMode.HTML, menu=True,
            reply_markup=combine_menu_keyboard())
        return
    send_typing(update, context)
    urls = await asyncio.to_thread(migration_qr_parts, accounts)
    total = len(urls)
    for index, url in enumerate(urls, start=1):
        part = f" (Part {index}/{total})" if total > 1 else ""
        try:
            png = await asyncio.to_thread(make_qr_png, url, "l")
        except Exception:
            await send_reply(
                update, context,
                "⚠️ One account is too large for a QR code.")
            continue
        await send_photo_reply(
            update, context,
            photo=InputFile(
                io.BytesIO(png),
                filename=f"combined-acc-export-{index}.png"),
            caption=(
                f"🔗 <b>Combined ACC Export QR{part}</b> — "
                f"{len(accounts)} account(s). Send this photo "
                "back to this bot (📥 Restore QR) to restore "
                "Combined ACC, or scan with Google Authenticator.\n\n"
                "⚠️ Anyone with this QR code can generate ALL "
                "these codes. Keep it private — never share it. "
                "This message auto-deletes in 2 minutes."),
            parse_mode=ParseMode.HTML)
    if unreadable:
        await send_reply(
            update, context,
            f"⚠️ {unreadable} account(s) could not be decrypted "
            "and were not included.")


async def cmd_combine(update: Update,
                      context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    await show_combine_menu(update, context)


async def on_combine_button(update: Update,
                            context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    parts = (query.data or "").split(":")
    action = parts[1] if len(parts) > 1 else ""
    if action == "p" and len(parts) >= 3:
        page = 0
        if len(parts) > 3:
            try:
                page = max(0, int(parts[3]))
            except ValueError:
                page = 0
        await show_combine_project(update, context, parts[2], page)
    elif action == "exportqr":
        await combine_export_qr(update, context)
    elif action == "restoreqr":
        state(context).set_pending(user_id(update), "auth_import")
        await send_prompt(
            update, context,
            "📥 <b>Restore QR</b>\n\n"
            "Send the Combined ACC Export QR photo, or the "
            "otpauth-migration:// link. Your accounts and "
            "Combined ACC (Project + email) will be restored. "
            "Or /cancel.",
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup([[home_button()]]))
    elif action == "accounts":
        page = 0
        if len(parts) > 2:
            try:
                page = max(0, int(parts[2]))
            except ValueError:
                page = 0
        await show_combine_accounts(update, context, page)
    else:
        await show_combine_menu(update, context)


async def cmd_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    # Welcome once + persistent bottom reply keyboard (the main
    # menu); no timed auto-delete, latest-1 menu retention only.
    await show_main_menu(update, context)


async def cmd_help(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    await send_reply(update, context,
        HELP_TEXT, ttl=None, menu=True, parse_mode=ParseMode.HTML,
        reply_markup=main_reply_keyboard(user_id(update)))


async def cmd_about(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    await send_reply(update, context,
        about_text(), parse_mode=ParseMode.HTML, menu=True,
        reply_markup=InlineKeyboardMarkup([[home_button()]]))


async def on_main_keyboard(update: Update,
                           context: ContextTypes.DEFAULT_TYPE):
    """Persistent reply-keyboard buttons. Tapping one cancels any
    pending prompt (rename/search/Gmail/custom-name/...) instead
    of being consumed as that prompt's answer."""
    label = (update.effective_message.text or "").strip()
    if label not in MAIN_KEYBOARD_LABELS:
        return
    try:
        if not await ensure_bot_unlocked(update, context):
            return
        state(context).clear_pending(user_id(update))
        if label == KB_AUTHENTICATOR:
            await show_authenticator_menu(update, context)
        elif label == KB_TEMP_EMAIL:
            await show_temp_menu(update, context, edit=False)
        elif label == KB_GMAIL:
            await _show_gmail(update, context)
        elif label in (KB_COMBINE, KB_COMBINE_LEGACY):
            await show_combine_menu(update, context)
        elif label == KB_ABOUT:
            await cmd_about(update, context)
        elif label == KB_ADMIN_SETUP:
            # Owner only; a non-owner typing the label gets the
            # plain main menu, never the admin options.
            await show_admin_setup(update, context, edit=False,
                                   prefix="menu")
    finally:
        # Delete the user's tap message so taps don't pile up
        # (in the background: the menu is already on its way).
        delete_message_in_background(update, context)


async def on_menu_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    action = query.data.split(":", 1)[1]
    if action == "home":
        state(context).clear_pending(user_id(update))
        await show_main_menu(update, context)
    elif action == "auth":
        await show_authenticator_menu(update, context)
    elif action == "accounts":
        await show_all_codes(update, context)
    elif action == "add":
        await send_prompt(
            update, context,
            "➕ <b>Add Account</b>\n\n"
            "Send the secret key, otpauth:// URL, or a photo of "
            "the QR code — it will be added automatically.",
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup(
                [back_home_row("⬅️ Back", "menu:auth")]))
    elif action == "export":
        await cmd_export(update, context)
    elif action == "import":
        state(context).set_pending(user_id(update), "auth_import")
        await send_prompt(
            update, context,
            "📥 <b>Import / Restore</b>\n\n"
            "Send your backup file here — the "
            "<code>authenticator-backup-....json</code> file you "
            "downloaded from 💾 Backup — and your accounts will be "
            "added back, with Combined ACC too.\n"
            "Or send a migration QR photo / otpauth-migration:// link. "
            "Or /cancel.",
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup(
                [back_home_row("⬅️ Back", "menu:auth")]))
    elif action == "rename":
        await cmd_rename(update, context)
    elif action == "search":
        state(context).set_pending(user_id(update), "search")
        await send_prompt(
            update, context,
            "🔍 <b>Search</b>\n\n"
            "Send the account name to search for, or /cancel.",
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup(
                [back_home_row("⬅️ Back", "menu:accounts")]))
    elif action == "backup":
        await cmd_backup(update, context)
    elif action == "delete":
        await show_delete_menu(update, context)
    elif action == "deleteall":
        await cmd_deleteall(update, context)
    elif action == "gmail":
        await _show_gmail(update, context)
    elif action == "combine":
        await show_combine_menu(update, context)
    elif action == "temp":
        # Send a NEW message: never edit (and auto-delete) the
        # permanent /start message.
        await show_temp_menu(update, context, edit=False)
    elif action == "help":
        await cmd_help(update, context)
    elif action == "about":
        await cmd_about(update, context)
    elif action == "adminsetup":
        await show_admin_setup(update, context, edit=True,
                               prefix="menu")
    elif action == "genpass":
        if is_owner(user_id(update)):
            await _send_generated_passcode(
                update, context, edit=True,
                back_label="⬅️ Admin Setup",
                back_callback="menu:adminsetup")
        else:
            await show_admin_setup(update, context, edit=True,
                                   prefix="menu")
    elif action == "resetpass":
        await show_reset_pass_confirm(update, context,
                                      prefix="menu")
    elif action == "resetpassconfirm":
        await do_reset_pass(update, context, prefix="menu")
    elif action == "locktoggle":
        await do_lock_toggle(update, context)
    elif action == "users":
        await show_admin_users(update, context, prefix="menu")
    elif action == "admemails" or action.startswith("admemails:"):
        page = 0
        if ":" in action:
            try:
                page = max(0, int(action.split(":", 1)[1]))
            except ValueError:
                page = 0
        await show_admin_email_users(update, context, page=page)
    elif action == "admsearch":
        await admin_search_ask(update, context)
    elif action == "admauthsearch":
        await admin_auth_search_ask(update, context)
    elif action.startswith("admauthxferconfirm:"):
        _a, _src, _dst = action.split(":")
        await do_admin_auth_transfer(
            update, context, int(_src), int(_dst))
    elif action.startswith("admauthexport:"):
        await do_admin_auth_export(
            update, context, int(action.split(":", 1)[1]))
    elif action.startswith("admauthxfer:"):
        await admin_auth_transfer_ask(
            update, context, int(action.split(":", 1)[1]))
    elif action.startswith("admauthuser:"):
        _parts = action.split(":")
        await show_admin_auth_user(
            update, context, int(_parts[1]),
            page=int(_parts[2]) if len(_parts) > 2 else 0)
    elif action == "admauth" or action.startswith("admauth:"):
        page = 0
        if ":" in action:
            try:
                page = max(0, int(action.split(":", 1)[1]))
            except ValueError:
                page = 0
        await show_admin_auth_users(update, context, page=page)
    elif action == "admlog":
        await show_admin_activity_log(update, context)
    elif action == "admrailway":
        await show_admin_railway_credit(update, context)
    elif action == "admrender":
        await show_admin_render_usage(update, context)
    elif action == "admgmails" or action.startswith("admgmails:"):
        page = 0
        if ":" in action:
            try:
                page = max(0, int(action.split(":", 1)[1]))
            except ValueError:
                page = 0
        await show_admin_gmail_users(update, context, page=page)
    elif action.startswith("admgmailpass:"):
        _a, _uid, _rid = action.split(":")
        await show_admin_gmail_password(
            update, context, int(_uid), int(_rid))
    elif action.startswith("admgmailuser:"):
        await show_admin_gmail_user(
            update, context, int(action.split(":", 1)[1]))
    elif action.startswith("admuser:"):
        await show_admin_email_user(
            update, context, int(action.split(":", 1)[1]))
    elif action.startswith("admlogin:"):
        _parts = action.split(":")
        await show_admin_login(
            update, context, int(_parts[1]),
            account_id=int(_parts[2]) if len(_parts) > 2 else None)
    elif action.startswith("adminbox:"):
        await show_admin_inbox(
            update, context, int(action.split(":", 1)[1]))
    elif action.startswith("admdelconfirm:"):
        await do_admin_delete(
            update, context, int(action.split(":", 1)[1]))
    elif action.startswith("admdel:"):
        await show_admin_delete_ask(
            update, context, int(action.split(":", 1)[1]))



# --------------------------------------------------------------------------
# How to Use tutorial videos (owner sets via /setvideo, file_id in meta)
# --------------------------------------------------------------------------

TUTORIAL_VIDEOS = {
    "authenticator": "▶️ How to Use Authenticator",
    "tempemail": "▶️ How to Use Temporary Email",
    "gmail": "▶️ How to Add Gmail",
}


def howto_button(key: str) -> InlineKeyboardButton:
    return InlineKeyboardButton("▶️ How to Use",
                                callback_data=f"howto:{key}")


async def on_howto_button(update: Update,
                          context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    key = query.data.split(":", 1)[1]
    caption = TUTORIAL_VIDEOS.get(key)
    if caption is None:
        return
    file_id = state(context).db.get_meta(f"tutorial_video:{key}")
    if not file_id:
        await send_reply(update, context,
                         f"{caption}\n\nVideo coming soon.")
        return
    message = await context.bot.send_video(
        chat_id=update.effective_chat.id, video=file_id,
        caption=caption, supports_streaming=True,
        reply_markup=main_reply_keyboard(user_id(update)))
    schedule_delete(context, message.chat_id, message.message_id,
                    MESSAGE_TTL_SECONDS)


def _video_file_id(message) -> str | None:
    if message is None:
        return None
    video = getattr(message, "video", None)
    if video is not None:
        return video.file_id
    doc = getattr(message, "document", None)
    if doc is not None and (doc.mime_type or "").startswith("video/"):
        return doc.file_id
    return None


async def cmd_setvideo(update: Update,
                       context: ContextTypes.DEFAULT_TYPE):
    """Owner only: /setvideo authenticator|tempemail|gmail as a
    reply to a video, or as the caption of a video message."""
    if not is_owner(user_id(update)):
        await send_reply(update, context,
                         "This command is not available.")
        return
    message = update.effective_message
    caption = (getattr(message, "caption", None) or "").strip()
    args = list(context.args or [])
    if not args and caption:
        parts = caption.split()
        args = parts[1:] if parts and parts[0].startswith(
            "/setvideo") else []
    key = args[0].lower() if args else ""
    if key not in TUTORIAL_VIDEOS:
        await send_reply(
            update, context,
            "Usage: send a video with caption "
            "/setvideo authenticator, /setvideo tempemail or "
            "/setvideo gmail (or reply to a video with that command).")
        return
    file_id = (_video_file_id(message)
               or _video_file_id(getattr(message, "reply_to_message",
                                         None)))
    if not file_id:
        await send_reply(
            update, context,
            "No video found. Send the video with caption "
            f"/setvideo {key}, or reply to the video with "
            f"/setvideo {key}.")
        return
    state(context).db.set_meta(f"tutorial_video:{key}", file_id)
    await send_reply(
        update, context,
        f"✅ Tutorial video saved: {TUTORIAL_VIDEOS[key]}")


def _photo_file_id(message) -> str | None:
    if message is None:
        return None
    photos = getattr(message, "photo", None)
    if photos:
        # Largest size for the sharpest welcome image.
        return max(photos, key=lambda p: p.width).file_id
    doc = getattr(message, "document", None)
    if doc is not None and (doc.mime_type or "").startswith("image/"):
        return doc.file_id
    return None


async def cmd_setwelcome(update: Update,
                         context: ContextTypes.DEFAULT_TYPE):
    """Owner only: send a photo with caption /setwelcome (or reply
    to a photo with /setwelcome) to make it the /start welcome
    photo. The Telegram file_id is stored in meta."""
    if not is_owner(user_id(update)):
        await send_reply(update, context,
                         "This command is not available.")
        return
    message = update.effective_message
    file_id = (_photo_file_id(message)
               or _photo_file_id(getattr(message, "reply_to_message",
                                         None)))
    if not file_id:
        await send_reply(
            update, context,
            "Usage: send a photo with caption /setwelcome "
            "(or reply to a photo with /setwelcome).")
        return
    state(context).db.set_meta(WELCOME_PHOTO_META_KEY, file_id)
    await send_reply(
        update, context,
        "✅ Welcome photo saved — /start will now show this "
        "photo with the welcome message.")



async def cmd_cancel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    state(context).clear_pending(user_id(update))
    await send_reply(update, context, "Cancelled.")
    return ConversationHandler.END


# --------------------------------------------------------------------------
# Code display with auto-refresh (single account and all accounts)
# --------------------------------------------------------------------------

def account_keyboard(rows, action: str,
                     nav: bool = True) -> InlineKeyboardMarkup:
    """One button per account; callback carries the account id
    (names can be long/non-ASCII and would overflow callback_data)."""
    buttons = [
        [InlineKeyboardButton(f"{serial}. {row['name']}",
                              callback_data=f"{action}:{row['id']}")]
        for serial, row in enumerate(rows, start=1)
    ]
    if nav:
        buttons.append(back_home_row("⬅️ Back", "menu:auth"))
    return InlineKeyboardMarkup(buttons)


def otp_text(name: str, secret: str) -> str:
    code, remaining = totp_now(secret)
    return (
        f"Account: <b>{html.escape(name)}</b>\n\n"
        f"OTP: <code>{code}</code>\n\n"
        f"Time Remaining: {remaining} seconds"
    )


def otp_keyboard(secret: str) -> InlineKeyboardMarkup:
    """Single-code view: 📋 Copy OTP (current code) above 🏠 Home,
    same as the email OTP message. Rebuilt on every refresh edit
    so the copied code is never the expired previous one."""
    code, _remaining = totp_now(secret)
    return InlineKeyboardMarkup(
        [[_copy_button("📋 Copy OTP", code)], [home_button()]])


def all_codes_text(st: BotState, uid: int, rows=None,
                   title: str = "👤 <b>My Accounts</b>") -> str:
    """Every account's current code, serial-numbered, one per line:
    1. name — code."""
    lines = [title, ""]
    account_rows = st.db.all_accounts(uid) if rows is None else rows
    for serial, row in enumerate(account_rows, start=1):
        secret = st.decrypt_cached(row["secret_enc"])
        name = html.escape(row["name"])
        if secret is None:
            lines.append(
                f"{serial}. {name} — ⚠️ unreadable "
                "(ENCRYPTION_KEY changed?)")
            continue
        try:
            code, remaining = totp_now(secret)
        except Exception:
            # One bad stored secret must not blank the whole list.
            lines.append(f"{serial}. {name} — ⚠️ invalid secret")
            continue
        lines.append(
            f"{serial}. {name} — <code>{code}</code> ({remaining}s)")
    lines.append("")
    lines.append("Tap an account below for its big code view.")
    return "\n".join(lines)


def _next_otp_refresh_delay(now: float | None = None) -> float:
    """Seconds until the next code-refresh tick, aligned to the
    epoch 5s grid (the 30s TOTP window is a multiple of it).
    Sleeping a flat 5s from whenever the view opened left the
    expired code on screen up to 5s past rollover — the new
    Authenticator code looked late. Aligned, the edit lands
    just after each boundary, rollover included."""
    moment = time.time() if now is None else now
    delay = OTP_EDIT_INTERVAL_SECONDS - (
        moment % OTP_EDIT_INTERVAL_SECONDS)
    return delay + 0.05


async def refresh_message(context, chat_id: int, message_id: int,
                          text_fn, reply_markup=None,
                          markup_fn=None) -> None:
    """Edit a code message every few seconds until it is
    replaced by a newer Authenticator code view or deleted
    (the last Authenticator code is permanent latest-1, so
    its code must stay live; email OTPs do not replace it)."""
    st = state(context)
    try:
        while True:
            await asyncio.sleep(_next_otp_refresh_delay())
            try:
                await context.bot.edit_message_text(
                    chat_id=chat_id,
                    message_id=message_id,
                    text=text_fn(),
                    parse_mode=ParseMode.HTML,
                    reply_markup=ensure_back_home(
                        markup_fn() if markup_fn is not None
                        else reply_markup)
                    if (markup_fn is not None
                        or reply_markup is not None)
                    else back_home_keyboard(),
                )
            except BadRequest as exc:
                if "message is not modified" in str(exc).lower():
                    continue
                break  # message deleted or too old
            except TelegramError:
                break
    except asyncio.CancelledError:
        pass
    finally:
        if st.otp_tasks.get(chat_id) is asyncio.current_task():
            st.otp_tasks.pop(chat_id, None)
            if st.code_views.get(chat_id) == message_id:
                st.code_views.pop(chat_id, None)


def start_refresh(context, message, text_fn, reply_markup=None,
                  markup_fn=None) -> None:
    """Start refreshing a code view. It becomes the last
    Authenticator code: permanent latest-1 (no timer) in its
    OWN slot, replacing only the previous Authenticator code
    view; the last email OTP stays. A newer Authenticator
    code view in turn replaces this view and stops refresh."""
    st = state(context)
    chat_id = message.chat_id
    _track_latest_now(context, st.authenticator_messages, chat_id,
                      message.message_id, OTP_MESSAGES_KEPT,
                      "authotp")
    cancel_scheduled_delete(context, chat_id, message.message_id)
    st.code_views[chat_id] = message.message_id
    st.otp_tasks[chat_id] = asyncio.create_task(
        refresh_message(context, chat_id, message.message_id,
                        text_fn, reply_markup, markup_fn)
    )


async def show_otp(update: Update, context, name: str,
                   header: str | None = None, row=None) -> None:
    st = state(context)
    if row is None:
        row = st.db.get_account(user_id(update), name)
    if row is None:
        await send_reply(update, context, 
            f"❌ No account named “{name}”. Send /accounts to see the list."
        )
        return
    secret = st.decrypt_cached(row["secret_enc"])
    if secret is None:
        await send_reply(update, context, 
            "❌ Could not decrypt this account. ENCRYPTION_KEY may have "
            "changed since it was saved."
        )
        return
    account_name = row["name"]

    def text_fn() -> str:
        body = otp_text(account_name, secret)
        return f"{header}\n\n{body}" if header else body

    keyboard = otp_keyboard(secret)
    message = await send_reply(update, context,
        text_fn(), parse_mode=ParseMode.HTML, ttl=None,
        reply_markup=keyboard
    )
    start_refresh(context, message, text_fn, keyboard,
                  markup_fn=lambda: otp_keyboard(secret))


def my_accounts_keyboard(rows) -> InlineKeyboardMarkup:
    """My Accounts view: Search first, then Rename, then the
    serial account buttons, then How to Use."""
    return InlineKeyboardMarkup(
        [[InlineKeyboardButton("🔍 Search",
                               callback_data="menu:search")],
         [InlineKeyboardButton("✏️ Rename",
                               callback_data="menu:rename")]]
        + list(account_keyboard(rows, "otp", nav=False).inline_keyboard)
        + [[howto_button("authenticator")],
           back_home_row("⬅️ Back", "menu:auth")])


async def show_all_codes(update: Update, context) -> None:
    st = state(context)
    rows = st.db.all_accounts(user_id(update))
    if not rows:
        await send_reply(update, context,
            "👤 <b>My Accounts</b>\n\n"
            "No accounts saved yet. Just send me a secret key "
            "(or an otpauth:// URL) or a QR photo and I will add "
            "it automatically.",
            parse_mode=ParseMode.HTML, menu=True,
            reply_markup=with_home_button(authenticator_keyboard()))
        return
    keyboard = my_accounts_keyboard(rows)
    message = await send_reply(update, context,
        all_codes_text(st, user_id(update), rows=rows),
        parse_mode=ParseMode.HTML,
        ttl=None, reply_markup=keyboard
    )
    # Refresh from the rows already fetched: re-querying the DB
    # every 5s per open code view is pure event-loop load on a
    # small host; reopening My Accounts picks up add/rename/delete.
    start_refresh(context, message,
                  lambda: all_codes_text(st, user_id(update),
                                         rows=rows),
                  keyboard)


# --------------------------------------------------------------------------
# Plain-text secret key = auto-add (there is no /add command)
# --------------------------------------------------------------------------

async def show_otp_direct(update: Update, context, name: str,
                          secret: str, header: str) -> None:
    """Show a code we already have in hand (no DB re-read/decrypt)."""
    def text_fn() -> str:
        return f"{header}\n\n{otp_text(name, secret)}"

    keyboard = otp_keyboard(secret)
    message = await send_reply(update, context,
        text_fn(), parse_mode=ParseMode.HTML, ttl=None,
        reply_markup=keyboard
    )
    start_refresh(context, message, text_fn, keyboard,
                  markup_fn=lambda: otp_keyboard(secret))


async def add_and_show(update: Update, context, raw: str) -> None:
    """Auto-add a secret/otpauth URL for this user and show its code."""
    st = state(context)
    status, name, secret = st.add_secret(user_id(update), raw)
    if status == "added":
        await show_otp_direct(
            update, context, name, secret,
            header="✅ <b>Authenticator Added</b>",
        )
    elif status == "duplicate":
        await show_otp_direct(
            update, context, name, secret,
            header="ℹ️ <b>Authenticator Already Added</b>",
        )
    elif status == "limit":
        await send_reply(update, context, 
            f"⚠️ You already have {MAX_ACCOUNTS_PER_USER} accounts, "
            "which is the limit. Delete one with /delete first. "
            "Nothing was saved."
        )
    else:
        await send_reply(update, context, 
            "❌ Could not add that key. Nothing was saved."
        )


async def on_plain_text(update: Update, context: ContextTypes.DEFAULT_TYPE):
    raw = update.effective_message.text or ""
    st = state(context)
    uid = user_id(update)
    if raw.strip() in MAIN_KEYBOARD_LABELS:
        await on_main_keyboard(update, context)
        return
    if is_bot_locked_for(st, uid):
        # Locked: any plain text is a User Pass attempt (the
        # prompt was shown on menu/icon tap); nothing else runs.
        await finish_bot_lock_pass(update, context, raw)
        return
    pending = st.get_pending(uid)
    if pending is not None:
        kind, data = pending
        if kind == "rename":
            await finish_rename(update, context, data, raw)
            return
        if kind == "search":
            st.clear_pending(uid)
            await do_search(update, context, raw.strip())
            return
        if kind == "bot_lock_pass":
            await finish_bot_lock_pass(update, context, raw)
            return
        if kind == "temp_custom_name":
            await finish_temp_custom_name(update, context, raw)
            return
        if kind == "temp_account_rename":
            await finish_temp_account_rename(
                update, context, data["account_id"], raw)
            return
        if kind == "dot_email":
            st.clear_pending(uid)
            await finish_dot_email(update, context, raw)
            return
        if kind == "gmail_email":
            await finish_gmail_email(update, context, raw)
            return
        if kind == "gmail_password":
            st.clear_pending(uid)
            await finish_gmail_password(update, context, data, raw)
            return
        if kind == "auth_import":
            text = raw.strip()
            if text.lower().startswith("otpauth-migration://"):
                st.clear_pending(uid)
                send_typing(update, context)
                asyncio.create_task(
                    delete_message_quietly(update, context))
                await import_migration(update, context, text)
                return
            if normalize_secret(text) is not None:
                st.clear_pending(uid)
                send_typing(update, context)
                asyncio.create_task(
                    delete_message_quietly(update, context))
                await add_and_show(update, context, text)
                return
            await send_prompt(update, context,
                "📥 Send your backup file "
                "(authenticator-backup-....json), or a migration QR "
                "photo / otpauth-migration:// link. Or /cancel.")
            return
        if kind == "admin_search" and is_owner(uid):
            st.clear_pending(uid)
            await finish_admin_search(update, context, raw)
            return
        if kind == "admin_auth_search" and is_owner(uid):
            st.clear_pending(uid)
            await finish_admin_auth_search(update, context, raw)
            return
        if kind == "admin_auth_transfer" and is_owner(uid):
            st.clear_pending(uid)
            await finish_admin_auth_transfer(
                update, context, data, raw)
            return
        if kind == "broadcast" and is_owner(uid):
            st.clear_pending(uid)
            await do_broadcast(update, context, raw)
            return
        st.clear_pending(uid)  # stale/foreign pending: fall through
    if raw.strip().lower().startswith("otpauth-migration://"):
        send_typing(update, context)
        asyncio.create_task(delete_message_quietly(update, context))
        await import_migration(update, context, raw.strip())
        return
    if normalize_secret(raw) is None:
        await send_reply(update, context, 
            "Send me a TOTP secret key (or otpauth:// URL), or a photo "
            "of its QR code, and I will add it automatically. Or send /help."
        )
        return
    send_typing(update, context)
    # It is a real secret: delete the user's message right away, in
    # parallel with adding, so the code reply is not held up by it.
    asyncio.create_task(delete_message_quietly(update, context))
    await add_and_show(update, context, raw)


def decode_qr_otpauth(image_bytes: bytes) -> str | None:
    """First otpauth:// URL found in a QR code in the image, if any.

    Runs in a worker thread (see on_photo). The image is downscaled to
    QR_DECODE_MAX_SIDE first and only QR codes are searched for, which
    is much faster on full-size phone screenshots; if that finds
    nothing, the original image is tried as a fallback.
    """
    try:
        image = Image.open(io.BytesIO(image_bytes))
        image.load()
    except Exception:
        return None

    def scan(img) -> str | None:
        try:
            results = zxingcpp.read_barcodes(
                img, formats=zxingcpp.BarcodeFormat.QRCode)
        except Exception:
            return None
        for result in results:
            text = (result.text or "").strip()
            if text.lower().startswith(("otpauth://", "otpauth-migration://")):
                return text
        return None

    if max(image.size) > QR_DECODE_MAX_SIDE:
        small = image.copy()
        small.thumbnail(
            (QR_DECODE_MAX_SIDE, QR_DECODE_MAX_SIDE), Image.LANCZOS)
        found = scan(small)
        if found is not None:
            return found
        # Fall through: try the original at full resolution.
    return scan(image)


async def on_photo(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Photo (or image document) of a TOTP QR code = auto-add."""
    if not await ensure_bot_unlocked(update, context):
        return
    message = update.effective_message
    file_id = None
    if message.photo:
        # Smallest size that is still >=900px wide decodes reliably and
        # downloads much faster than the largest; else the largest.
        sizes = sorted(message.photo, key=lambda p: p.width)
        chosen = next((p for p in sizes if p.width >= 900), sizes[-1])
        file_id = chosen.file_id
    elif (message.document is not None
          and (message.document.mime_type or "").startswith("image/")):
        file_id = message.document.file_id
    if file_id is None:
        return
    send_typing(update, context)
    try:
        tg_file = await context.bot.get_file(file_id)
        image_bytes = bytes(await tg_file.download_as_bytearray())
    except TelegramError:
        await send_reply(update, context, "❌ Could not download that photo. Try again.")
        return
    raw = await asyncio.to_thread(decode_qr_otpauth, image_bytes)
    if raw is not None:
        state(context).clear_pending(user_id(update))
    if raw is not None and raw.lower().startswith("otpauth-migration://"):
        asyncio.create_task(delete_message_quietly(update, context))
        await import_migration(update, context, raw)
        return
    if raw is None or normalize_secret(raw) is None:
        await send_reply(update, context, 
            "No TOTP QR code found in that photo. Send a clear photo of "
            "the QR code (otpauth://...), or just send the secret key text."
        )
        return
    asyncio.create_task(delete_message_quietly(update, context))
    await add_and_show(update, context, raw)


# --------------------------------------------------------------------------
# /accounts and /otp
# --------------------------------------------------------------------------

async def on_document(update: Update,
                      context: ContextTypes.DEFAULT_TYPE):
    """Non-image document: backup .json sent after tapping Import.
    (Image documents are QR photos -> on_photo. The /restore
    conversation is registered earlier and still wins there.)"""
    if not await ensure_bot_unlocked(update, context):
        return
    message = update.effective_message
    if (message.document is not None
            and (message.document.mime_type or "").startswith("image/")):
        await on_photo(update, context)
        return
    pending = state(context).get_pending(user_id(update))
    if pending is not None and pending[0] == "auth_import":
        result = await restore_file(update, context)
        if result == ConversationHandler.END:
            state(context).clear_pending(user_id(update))
        return
    # Any other document: ignore silently.


async def cmd_accounts(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    await show_all_codes(update, context)


async def cmd_otp(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    name = " ".join(context.args).strip()
    if name:
        await show_otp(update, context, name)
    else:
        await show_all_codes(update, context)


async def on_otp_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    ref = query.data.split(":", 1)[1]
    if ref.isdigit():
        row = state(context).db.get_account_by_id(user_id(update), int(ref))
        if row is None:
            await send_reply(update, context, "❌ That account no longer exists.")
            return
        await show_otp(update, context, row["name"], row=row)
    else:  # old messages with name-based buttons
        await show_otp(update, context, ref)


# --------------------------------------------------------------------------
# /delete
# --------------------------------------------------------------------------

async def cmd_delete(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    name = " ".join(context.args).strip()
    if name:
        await ask_delete_confirmation(update, context, name)
        return
    rows = state(context).db.all_accounts(user_id(update))
    if not rows:
        await send_reply(update, context, "No accounts saved yet.")
        return
    await send_reply(update, context,
        "🗑 Which account do you want to delete?", menu=True,
        reply_markup=account_keyboard(rows, "del"),
    )


async def ask_delete_confirmation(update: Update, context, name: str,
                                  row=None) -> None:
    if row is None:
        row = state(context).db.get_account(user_id(update), name)
    if row is None:
        await send_reply(update, context, f"❌ No account named “{name}”.")
        return
    name = row["name"]
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton("✅ Yes, delete", callback_data=f"delconfirm:{row['id']}"),
        InlineKeyboardButton("❌ Cancel", callback_data="delcancel"),
    ], [home_button()]])
    await send_reply(update, context,
        f"Delete <b>{html.escape(name)}</b> permanently? "
        "Its secret key will be gone.",
        parse_mode=ParseMode.HTML, menu=True,
        reply_markup=keyboard,
    )


async def on_delete_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    ref = query.data.split(":", 1)[1]
    if ref.isdigit():
        row = state(context).db.get_account_by_id(user_id(update), int(ref))
        if row is None:
            await send_reply(update, context, "❌ That account no longer exists.")
            return
        await ask_delete_confirmation(update, context, row["name"], row=row)
    else:
        await ask_delete_confirmation(update, context, ref)


async def on_delete_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    st = state(context)
    if query.data == "delcancel":
        await edit_reply(update, context, "Deletion cancelled.")
        return
    ref = query.data.split(":", 1)[1]
    if ref.isdigit():
        row = st.db.get_account_by_id(user_id(update), int(ref))
        name = row["name"] if row else ref
        deleted = st.db.delete_account_by_id(user_id(update), int(ref))
    else:
        name = ref
        deleted = st.db.delete_account(user_id(update), name)
    if deleted:
        await stop_code_view(context, query.message.chat_id)
        await edit_reply(update, context, f"🗑 Deleted “{name}”.")
    else:
        await edit_reply(update, context, f"❌ No account named “{name}”.")



# --------------------------------------------------------------------------
# /rename, /search, /export, /deleteall, /stats, /broadcast
# --------------------------------------------------------------------------

async def cmd_rename(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    rows = state(context).db.all_accounts(user_id(update))
    if not rows:
        await send_reply(update, context, "No accounts saved yet.")
        return
    await send_prompt(update, context,
        "✏️ Which account do you want to rename?",
        reply_markup=account_keyboard(rows, "ren"),
    )


async def on_rename_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    account_id = int(query.data.split(":", 1)[1])
    row = state(context).db.get_account_by_id(user_id(update), account_id)
    if row is None:
        await send_reply(update, context, "❌ That account no longer exists.")
        return
    state(context).set_pending(user_id(update), "rename", account_id)
    await send_prompt(update, context,
        f"Send the new name for <b>{html.escape(row['name'])}</b> "
        f"(max {MAX_RENAME_LENGTH} characters), or /cancel.",
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup(
            [back_home_row("⬅️ Back", "menu:accounts")]),
    )


async def finish_rename(update: Update, context, account_id, raw: str) -> None:
    st = state(context)
    uid = user_id(update)
    new_name = " ".join(raw.split()).strip()
    if not new_name or len(new_name) > MAX_RENAME_LENGTH:
        await send_prompt(update, context,
            f"Name must be 1–{MAX_RENAME_LENGTH} characters. "
            "Send another name, or /cancel.")
        return  # stay pending so they can retry
    row = st.db.get_account_by_id(uid, account_id)
    if row is None:
        st.clear_pending(uid)
        await send_reply(update, context, "❌ That account no longer exists.")
        return
    clash = st.db.get_account(uid, new_name)
    if clash is not None and clash["id"] != account_id:
        await send_prompt(update, context,
            f"⚠️ You already have an account named “{new_name}”. "
            "Send a different name, or /cancel.")
        return  # stay pending
    if not st.db.rename_account(uid, account_id, new_name):
        await send_prompt(update, context,
            "⚠️ Could not rename (name may already be taken). "
            "Send a different name, or /cancel.")
        return
    st.clear_pending(uid)
    await send_reply(update, context, 
        f"✅ Renamed <b>{html.escape(row['name'])}</b> to "
        f"<b>{html.escape(new_name)}</b>.",
        parse_mode=ParseMode.HTML,
    )


async def cmd_search(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    query = " ".join(context.args).strip()
    if query:
        await do_search(update, context, query)
        return
    state(context).set_pending(user_id(update), "search")
    await send_prompt(update, context,
        "🔍 Send the account name to search for, or /cancel.",
        reply_markup=InlineKeyboardMarkup(
            [back_home_row("⬅️ Back", "menu:accounts")]))


async def do_search(update: Update, context, query: str) -> None:
    st = state(context)
    uid = user_id(update)
    if not query:
        await send_reply(update, context, "Send /search followed by a name.")
        return
    rows = st.db.search_accounts(uid, query)
    if not rows:
        await send_reply(update, context, 
            f"No accounts matching “{query}”.")
        return
    title = f"🔎 <b>Matching “{html.escape(query)}”</b>"
    keyboard = account_keyboard(rows, "otp")
    message = await send_reply(update, context,
        all_codes_text(st, uid, rows=rows, title=title),
        parse_mode=ParseMode.HTML, ttl=None, reply_markup=keyboard)
    start_refresh(
        context, message,
        lambda: all_codes_text(
            st, uid, rows=st.db.search_accounts(uid, query), title=title),
        keyboard)



# --------------------------------------------------------------------------
# Google Authenticator migration format (otpauth-migration://)
#
# MigrationPayload (protobuf):
#   repeated OtpParameters otp_parameters = 1;
#   int32 version = 2; int32 batch_size = 3;
#   int32 batch_index = 4; int32 batch_id = 5;
# OtpParameters:
#   bytes secret = 1; string name = 2; string issuer = 3;
#   Algorithm algorithm = 4 (SHA1 = 1); DigitCount digits = 5 (SIX = 1);
#   OtpType type = 6 (TOTP = 2); int64 counter = 7;
# The payload is base64-encoded in the data= query parameter.
# Hand-encoded/decoded here; no protobuf dependency needed.
# --------------------------------------------------------------------------

def _pb_varint(value: int) -> bytes:
    out = bytearray()
    value &= (1 << 64) - 1
    while True:
        byte = value & 0x7F
        value >>= 7
        if value:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            return bytes(out)


def _pb_bytes_field(number: int, data: bytes) -> bytes:
    return _pb_varint((number << 3) | 2) + _pb_varint(len(data)) + data


def _pb_varint_field(number: int, value: int) -> bytes:
    return _pb_varint((number << 3) | 0) + _pb_varint(value)


def _secret_to_bytes(secret: str) -> bytes:
    padded = secret + "=" * ((8 - len(secret) % 8) % 8)
    return base64.b32decode(padded)


def encode_migration_url(accounts: list[tuple[str, str]],
                         batch_size: int = 1, batch_index: int = 0,
                         batch_id: int = 0) -> str:
    """accounts: [(name, base32 secret)] -> otpauth-migration:// URL."""
    payload = bytearray()
    for name, secret in accounts:
        params = bytearray()
        params += _pb_bytes_field(1, _secret_to_bytes(secret))
        params += _pb_bytes_field(2, name.encode("utf-8"))
        # issuer (3) omitted: the account name already says it all.
        params += _pb_varint_field(4, 1)  # SHA1
        params += _pb_varint_field(5, 1)  # six digits
        params += _pb_varint_field(6, 2)  # TOTP
        payload += _pb_bytes_field(1, bytes(params))
    payload += _pb_varint_field(2, 1)             # version
    payload += _pb_varint_field(3, batch_size)
    payload += _pb_varint_field(4, batch_index)
    payload += _pb_varint_field(5, batch_id)
    data = base64.b64encode(bytes(payload)).decode()
    return "otpauth-migration://offline?data=" + quote(data, safe="")


def _pb_read_varint(data: bytes, pos: int) -> tuple[int, int]:
    result = shift = 0
    while True:
        if pos >= len(data):
            raise ValueError("truncated varint")
        byte = data[pos]
        pos += 1
        result |= (byte & 0x7F) << shift
        if not byte & 0x80:
            return result, pos
        shift += 7
        if shift > 70:
            raise ValueError("varint too long")


def _pb_fields(data: bytes):
    """Yield (field_number, wire_type, value) from a protobuf message."""
    pos = 0
    while pos < len(data):
        tag, pos = _pb_read_varint(data, pos)
        number, wire = tag >> 3, tag & 7
        if wire == 0:
            value, pos = _pb_read_varint(data, pos)
        elif wire == 2:
            length, pos = _pb_read_varint(data, pos)
            value = data[pos:pos + length]
            if len(value) != length:
                raise ValueError("truncated field")
            pos += length
        elif wire == 5:
            value, pos = data[pos:pos + 4], pos + 4
        elif wire == 1:
            value, pos = data[pos:pos + 8], pos + 8
        else:
            raise ValueError(f"bad wire type {wire}")
        yield number, wire, value


def decode_migration_url(url: str) -> list[tuple[str, str]] | None:
    """otpauth-migration:// URL -> [(name, base32 secret)], or None.
    Unsupported entries (non-SHA1, 8-digit, HOTP) are skipped."""
    text = url.strip()
    if not text.lower().startswith("otpauth-migration://"):
        return None
    try:
        query = parse_qs(urlparse(text).query)
        data_b64 = (query.get("data") or [""])[0].replace(" ", "+")
        data_b64 += "=" * ((4 - len(data_b64) % 4) % 4)
        payload = base64.b64decode(data_b64)
        accounts = []
        for number, wire, value in _pb_fields(payload):
            if number != 1 or wire != 2:
                continue
            secret_bytes = b""
            name = issuer = ""
            algorithm = digits = otp_type = None
            for fnum, fwire, fval in _pb_fields(value):
                if fnum == 1 and fwire == 2:
                    secret_bytes = fval
                elif fnum == 2 and fwire == 2:
                    name = fval.decode("utf-8", "replace").strip()
                elif fnum == 3 and fwire == 2:
                    issuer = fval.decode("utf-8", "replace").strip()
                elif fnum == 4 and fwire == 0:
                    algorithm = fval
                elif fnum == 5 and fwire == 0:
                    digits = fval
                elif fnum == 6 and fwire == 0:
                    otp_type = fval
            if algorithm not in (None, 1) or digits not in (None, 1) \
                    or otp_type not in (None, 2) or not secret_bytes:
                continue  # only SHA1 / 6-digit / TOTP supported
            secret = base64.b32encode(secret_bytes).decode().rstrip("=")
            if normalize_secret(secret) is None:
                continue
            if issuer and name and issuer.lower() not in name.lower():
                display = f"{issuer} ({name})"
            elif ":" in name and extract_email(
                    name.split(":", 1)[1]):
                # Combine Export QR name "Project:email".
                head, _, tail = name.partition(":")
                display = f"{head.strip()} ({tail.strip()})"
            else:
                display = name or issuer or "Imported account"
            accounts.append((display[:MAX_NAME_LENGTH], secret))
        return accounts
    except Exception:
        return None


def migration_qr_parts(accounts: list[tuple[str, str]]) -> list[str]:
    """Split accounts into the fewest migration URLs that each fit in
    one QR code. Trial encodings reserve worst-case batch-field sizes
    so final part URLs never grow past what was tested."""
    # QR version 40, error level L, byte mode: max 2,953 bytes.
    # Checking the URL length is far faster than trial-encoding a
    # near-maximum QR for every added account.
    def fits(group: list[tuple[str, str]]) -> bool:
        url = encode_migration_url(group, batch_size=99, batch_index=99,
                                   batch_id=2_147_483_647)
        return len(url) <= 2953

    groups: list[list[tuple[str, str]]] = []
    current: list[tuple[str, str]] = []
    for account in accounts:
        if current and not fits(current + [account]):
            groups.append(current)
            current = [account]
        else:
            current.append(account)
    if current:
        groups.append(current)
    batch_id = int.from_bytes(os.urandom(4), "big") & 0x7FFFFFFF
    return [
        encode_migration_url(group, batch_size=len(groups),
                             batch_index=index, batch_id=batch_id)
        for index, group in enumerate(groups)
    ]


async def import_migration(update: Update, context, raw: str) -> None:
    accounts = decode_migration_url(raw)
    if not accounts:
        await send_reply(update, context, 
            "❌ Could not read that migration QR/link. Nothing was added.")
        return
    st = state(context)
    uid = user_id(update)
    links_before = len(st.db.list_combine_projects(uid))
    added = skipped = 0
    for name, secret in accounts:
        if st.add_named_secret(uid, name, secret) == "added":
            added += 1
        else:
            # Duplicate secret: still (re)link Combine from the
            # QR name "Project (email)" onto the existing account.
            existing = st.find_by_secret(uid, secret)
            if existing:
                st.link_account_combine(uid, existing, label=name)
            skipped += 1  # duplicate or per-user limit
    combine_note = ""
    if st.db.list_combine_projects(uid):
        combine_note = " 🔗 Combined ACC restored — tap 🔗 Combined ACC."
    await send_reply(update, context,
        f"✅ Import done: {added} account(s) added, {skipped} skipped "
        f"(already exists or limit reached).{combine_note}")


def otpauth_url(name: str, secret: str) -> str:
    return pyotp.TOTP(secret).provisioning_uri(
        name=name, issuer_name="Authenticator Bot")


def make_qr_png(text: str, error: str = "m") -> bytes:
    buf = io.BytesIO()
    segno.make(text, error=error, boost_error=False).save(buf, kind="png", scale=8, border=2)
    return buf.getvalue()


async def cmd_export(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    rows = state(context).db.all_accounts(user_id(update))
    if not rows:
        await send_reply(update, context, "No accounts saved yet.")
        return
    keyboard = InlineKeyboardMarkup(
        [[InlineKeyboardButton(
            f"📦 Export ALL in one QR ({len(rows)} accounts)",
            callback_data="expall")]]
        + [[InlineKeyboardButton(row["name"],
                                 callback_data=f"exp:{row['id']}")]
           for row in rows]
        + [back_home_row("⬅️ Back", "menu:auth")]
    )
    await send_reply(update, context,
        "📤 Export all accounts in one QR (Google Authenticator "
        "migration format), or pick a single account:",
        menu=True, reply_markup=keyboard,
    )


async def on_export_all_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    st = state(context)
    accounts: list[tuple[str, str]] = []
    unreadable = 0
    for row in st.db.all_accounts(user_id(update)):
        secret = st.decrypt_cached(row["secret_enc"])
        if secret is None:
            unreadable += 1
        else:
            accounts.append((row["name"], secret))
    if not accounts:
        await send_reply(update, context, "No readable accounts to export.")
        return
    send_typing(update, context)
    urls = await asyncio.to_thread(migration_qr_parts, accounts)
    total = len(urls)
    for index, url in enumerate(urls, start=1):
        part = f" (Part {index}/{total})" if total > 1 else ""
        try:
            png = await asyncio.to_thread(make_qr_png, url, "l")
        except Exception:
            await send_reply(update, context, 
                "⚠️ One account is too large for a QR code; "
                "export it individually instead.")
            continue
        await send_photo_reply(update, context, 
            photo=InputFile(io.BytesIO(png),
                            filename=f"authenticator-export-{index}.png"),
            caption=(
                f"📦 <b>All accounts export{part}</b> — scan with Google "
                "Authenticator, or send this photo back to this bot to "
                "import everything at once.\n\n"
                "⚠️ Anyone with this QR code can generate ALL your codes. "
                "Keep it private — never share it. "
                "This message auto-deletes in 2 minutes."),
            parse_mode=ParseMode.HTML,
        )
    if unreadable:
        await send_reply(update, context, 
            f"⚠️ {unreadable} account(s) could not be decrypted and "
            "were not included.")


async def on_export_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    st = state(context)
    account_id = int(query.data.split(":", 1)[1])
    row = st.db.get_account_by_id(user_id(update), account_id)
    if row is None:
        await send_reply(update, context, "❌ That account no longer exists.")
        return
    secret = st.decrypt_cached(row["secret_enc"])
    if secret is None:
        await send_reply(update, context, 
            "❌ Could not decrypt this account. ENCRYPTION_KEY may have changed.")
        return
    png = await asyncio.to_thread(make_qr_png, otpauth_url(row["name"], secret))
    await send_photo_reply(update, context, 
        photo=InputFile(io.BytesIO(png), filename="authenticator-qr.png"),
        caption=(
            f"📤 QR for <b>{html.escape(row['name'])}</b>\n\n"
            "⚠️ Anyone with this QR code can generate your codes. "
            "Keep it private — never share it. "
                "This message auto-deletes in 2 minutes."),
        parse_mode=ParseMode.HTML,
    )


async def cmd_deleteall(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    count = state(context).db.count_accounts(user_id(update))
    if count == 0:
        await send_reply(update, context, "No accounts saved yet.")
        return
    keyboard = InlineKeyboardMarkup([[
        InlineKeyboardButton("✅ Yes, delete all", callback_data="delallconfirm"),
        InlineKeyboardButton("❌ Cancel", callback_data="delallcancel"),
    ], [home_button()]])
    await send_reply(update, context,
        f"🗑 Delete <b>ALL {count}</b> of your accounts permanently? "
        "Their secret keys will be gone.",
        parse_mode=ParseMode.HTML, menu=True, reply_markup=keyboard)


async def on_deleteall_confirm(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not await ensure_bot_unlocked(update, context, edit=True):
        return
    answer_callback_in_background(query)
    if query.data == "delallcancel":
        await edit_reply(update, context, "Deletion cancelled.")
        return
    deleted = state(context).db.delete_all_accounts(user_id(update))
    await stop_code_view(context, query.message.chat_id)
    await edit_reply(update, context, f"🗑 Deleted all {deleted} account(s).")


async def cmd_stats(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not is_owner(user_id(update)):
        await send_reply(update, context, "This command is not available.")
        return
    stats = state(context).db.stats()
    await send_reply(update, context, 
        "📊 <b>Bot stats</b>\n\n"
        f"Users: {stats['users']}\n"
        f"Accounts: {stats['accounts']}\n"
        f"Accounts added today (UTC): {stats['added_today']}",
        parse_mode=ParseMode.HTML)


async def cmd_users(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Owner only: who uses the bot. Counts only — never another
    user's account names, secrets or codes."""
    if not is_owner(user_id(update)):
        await send_reply(update, context, "This command is not available.")
        return
    await send_reply(update, context,
                     users_text(state(context).db),
                     parse_mode=ParseMode.HTML)

async def cmd_broadcast(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not is_owner(user_id(update)):
        await send_reply(update, context, "This command is not available.")
        return
    state(context).set_pending(user_id(update), "broadcast")
    await send_prompt(update, context,
        "📢 Send the message to broadcast to all users, or /cancel.")


async def do_broadcast(update: Update, context, text: str) -> None:
    user_ids = state(context).db.all_user_ids()
    sent = failed = 0
    for uid in user_ids:
        try:
            sent_message = await context.bot.send_message(
                chat_id=uid, text=text,
                reply_markup=main_reply_keyboard(uid))
            schedule_delete(context, uid, sent_message.message_id)
            sent += 1
        except Exception:
            failed += 1  # blocked the bot, deleted account, etc.
        await asyncio.sleep(0.05)
    await send_reply(update, context, 
        f"📢 Broadcast done: {sent} sent, {failed} failed "
        f"(of {len(user_ids)} users).")


# --------------------------------------------------------------------------
# /backup and /restore
#
# Backup file format (JSON):
# {
#   "format": "telegram-authenticator-backup",
#   "version": 1,
#   "created_at": "<UTC ISO time>",
#   "salt": "<base64 PBKDF2 salt>",
#   "accounts": [
#     {"name": "GitHub", "secret_enc": "<base64 Fernet token>"}, ...
#   ]
# }
# Each secret_enc is the TOTP secret encrypted with Fernet using a key
# derived from ENCRYPTION_KEY + the salt in this file (PBKDF2-HMAC-
# SHA256, 600,000 iterations). /restore decrypts with the current
# ENCRYPTION_KEY, so a backup only restores while ENCRYPTION_KEY is
# unchanged. Keep the file somewhere safe anyway.
# --------------------------------------------------------------------------

async def cmd_backup(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return
    st = state(context)
    payload = backup_payload(st, user_id(update))
    data = json.dumps(payload, indent=2).encode("utf-8")
    filename = "authenticator-backup-" + datetime.now(timezone.utc).strftime(
        "%Y%m%d-%H%M%S"
    ) + ".json"
    # Backup file auto-deletes after 2 minutes like other bot messages;
    # user downloads/forwards it right away.
    await send_document_reply(update, context, ttl=MESSAGE_TTL_SECONDS,
        document=io.BytesIO(data),
        filename=filename,
        caption=(
            f"🔐 Encrypted backup ({len(payload['accounts'])} account(s), "
            f"{len(payload.get('combine', {}).get('links', []))} "
            "Combined ACC). "
            "It only restores with the same ENCRYPTION_KEY. "
            "Store it somewhere safe — never share it. "
            "⏳ Download now: this message auto-deletes in 2 minutes."
        ),
        parse_mode=ParseMode.HTML,
    )


async def cmd_restore(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return ConversationHandler.END
    await send_prompt(update, context,
        "📥 <b>Restore</b>\n\n"
        "Send your backup file here — the "
        "<code>authenticator-backup-....json</code> file you "
        "downloaded earlier from 💾 Backup.\n"
        "Your accounts and Combined ACC will be added back automatically. "
        "Send /cancel to abort.",
        parse_mode=ParseMode.HTML
    )
    return RESTORE_FILE


async def restore_file(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not await ensure_bot_unlocked(update, context):
        return ConversationHandler.END
    document = update.effective_message.document
    if document is None or document.file_size > 1_000_000:
        await send_prompt(update, context,
            "That doesn't look like a backup file. Send the .json file or /cancel."
        )
        return RESTORE_FILE
    tg_file = await document.get_file()
    raw = await tg_file.download_as_bytearray()
    try:
        payload = json.loads(bytes(raw).decode("utf-8"))
        if payload.get("format") != BACKUP_FORMAT:
            raise ValueError("bad format")
        salt = base64.b64decode(payload["salt"])
        accounts = payload["accounts"]
        assert isinstance(accounts, list)
    except Exception:
        await send_reply(update, context, 
            "❌ Invalid backup file. Nothing was restored."
        )
        return ConversationHandler.END

    st = state(context)

    def decrypt_all() -> list[tuple[str, str]] | None:
        backup_fernet = derive_fernet(ENCRYPTION_KEY, salt)
        result = []
        for entry in payload["accounts"]:
            token = base64.b64decode(entry["secret_enc"])
            secret = backup_fernet.decrypt(token).decode("utf-8")
            if normalize_secret(secret) is None:
                return None
            result.append((str(entry["name"])[:MAX_NAME_LENGTH], secret))
        return result

    try:
        decrypted = await asyncio.to_thread(decrypt_all)
    except Exception:
        decrypted = None
    if decrypted is None:
        await send_reply(update, context, 
            "❌ Could not open the backup (ENCRYPTION_KEY changed, or the "
            "file is corrupted). Nothing was restored."
        )
        return ConversationHandler.END

    added, skipped = 0, 0
    actual_names = {}
    for name, secret in decrypted:
        existing_name = st.find_by_secret(user_id(update), secret)
        if existing_name is not None:
            actual_names[name] = existing_name
            skipped += 1  # same secret already saved
            continue
        if st.db.count_accounts(user_id(update)) >= MAX_ACCOUNTS_PER_USER:
            skipped += 1  # per-user limit reached
            continue
        encrypted = st.fernet.encrypt(secret.encode("utf-8"))
        if st.db.add_account(user_id(update), name, encrypted):
            actual_names[name] = name
            added += 1
        else:
            actual_names[name] = name
            skipped += 1  # name already exists; keep the existing one
    # Combine restore: tracked emails first, then each
    # Project/email/Authenticator link onto the restored account.
    combine_restored = 0
    combine_data = payload.get("combine") or {}
    if isinstance(combine_data, dict):
        uid = user_id(update)
        for entry in combine_data.get("emails") or []:
            if isinstance(entry, dict) and entry.get("email"):
                st.db.track_combine_email(
                    uid, str(entry["email"]),
                    str(entry.get("source") or ""),
                    str(entry.get("project") or "") or None)
        for entry in combine_data.get("links") or []:
            if not isinstance(entry, dict):
                continue
            account_name = actual_names.get(
                str(entry.get("account_name") or ""),
                str(entry.get("account_name") or ""))
            row = st.db.get_account(uid, account_name)
            email = extract_email(str(entry.get("email") or ""))
            if row is None or not email:
                continue
            st.db.track_combine_email(
                uid, email, "backup",
                str(entry.get("project") or "") or None)
            st.db.upsert_combine_link(
                uid, str(entry.get("project") or "Other"), email,
                row["id"], row["name"])
            combine_restored += 1
    state(context).clear_pending(user_id(update))
    combine_note = (f" 🔗 {combine_restored} Combined ACC restored."
                    if combine_restored else "")
    await send_reply(update, context,
        f"✅ Restore done: {added} account(s) added, "
        f"{skipped} skipped (already exists).{combine_note}"
    )
    return ConversationHandler.END



# --------------------------------------------------------------------------
# Website (same process, same database, same accounts as the bot)
#
# Login is via the Telegram Login Widget; the verified Telegram user
# ID becomes the session identity, so web accounts and bot accounts
# are literally the same rows. Secrets are never sent to the browser
# (only current codes) except the deliberate export-QR of your own
# accounts.
# --------------------------------------------------------------------------

SESSION_COOKIE = "auth_session"
SESSION_TTL_SECONDS = 30 * 24 * 3600
LOGIN_MAX_AGE_SECONDS = 24 * 3600
MAX_QR_UPLOAD_BYTES = 10 * 1024 * 1024


def verify_telegram_login(data: dict, bot_token: str,
                          max_age: int = LOGIN_MAX_AGE_SECONDS,
                          now: float | None = None) -> bool:
    """Verify Telegram Login Widget data per Telegram's spec."""
    provided = str(data.get("hash") or "")
    if not provided or not bot_token:
        return False
    fields = {k: str(v) for k, v in data.items() if k != "hash"}
    if "id" not in fields or "auth_date" not in fields:
        return False
    try:
        auth_date = int(fields["auth_date"])
        int(fields["id"])
    except ValueError:
        return False
    if abs((now if now is not None else time.time()) - auth_date) > max_age:
        return False
    check_string = "\n".join(f"{k}={fields[k]}" for k in sorted(fields))
    secret = hashlib.sha256(bot_token.encode()).digest()
    expected = hmac.new(secret, check_string.encode(),
                        hashlib.sha256).hexdigest()
    return hmac.compare_digest(expected, provided)


def _session_key() -> bytes:
    return hashlib.sha256(
        b"authenticator-session:" + ENCRYPTION_KEY.encode()).digest()


def make_session_cookie(uid: int, first_name: str = "",
                        username: str = "") -> str:
    payload = json.dumps({
        "uid": uid, "name": first_name, "username": username,
        "exp": int(time.time()) + SESSION_TTL_SECONDS,
    }, separators=(",", ":")).encode()
    body = base64.urlsafe_b64encode(payload).decode().rstrip("=")
    sig = hmac.new(_session_key(), body.encode(), hashlib.sha256).hexdigest()
    return f"{body}.{sig}"


def read_session_cookie(value: str | None) -> dict | None:
    if not value or "." not in value:
        return None
    body, _, sig = value.partition(".")
    expected = hmac.new(_session_key(), body.encode(),
                        hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected, sig):
        return None
    try:
        payload = json.loads(base64.urlsafe_b64decode(
            body + "=" * ((4 - len(body) % 4) % 4)))
        if int(payload["exp"]) < time.time():
            return None
        payload["uid"] = int(payload["uid"])
        return payload
    except Exception:
        return None


def _web_uid(request) -> int | None:
    session = read_session_cookie(request.cookies.get(SESSION_COOKIE))
    return session["uid"] if session else None


def _json_error(message: str, status: int = 400):
    return web.json_response({"ok": False, "error": message}, status=status)


def _require_uid(request) -> int | None:
    """Session user id, or None. POSTs also need the CSRF header
    (a cross-site form cannot set custom headers)."""
    if request.method == "POST" and \
            request.headers.get("X-Requested-With") != "fetch":
        return None
    return _web_uid(request)


async def _json_body(request) -> dict:
    try:
        data = await request.json()
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def _add_text_result(st: BotState, uid: int, raw: str) -> dict:
    """Shared add logic for text input (secret / otpauth / migration)."""
    raw = (raw or "").strip()
    if not raw:
        return {"ok": False, "error": "Paste a secret key or QR link first."}
    if raw.lower().startswith("otpauth-migration://"):
        accounts = decode_migration_url(raw)
        if not accounts:
            return {"ok": False,
                    "error": "Could not read that migration link. Nothing was added."}
        added = skipped = 0
        for name, secret in accounts:
            if st.add_named_secret(uid, name, secret) == "added":
                added += 1
            else:
                skipped += 1
        return {"ok": True, "added": added, "skipped": skipped,
                "message": f"Import done: {added} added, {skipped} skipped "
                           "(already exists or limit reached)."}
    if normalize_secret(raw) is None:
        return {"ok": False,
                "error": "That is not a valid secret key or otpauth:// URL. "
                         "Nothing was saved."}
    status, name, _secret = st.add_secret(uid, raw)
    if status == "added":
        return {"ok": True, "added": 1, "name": name,
                "message": f"Added {name}."}
    if status == "duplicate":
        return {"ok": True, "added": 0, "name": name,
                "message": f"Already added as {name}."}
    if status == "limit":
        return {"ok": False,
                "error": f"You already have {MAX_ACCOUNTS_PER_USER} accounts, "
                         "which is the limit. Delete one first. Nothing was saved."}
    return {"ok": False, "error": "Could not add that key. Nothing was saved."}



PWA_MANIFEST = {
    "name": "Ultimate Premium Bot",
    "short_name": "UltimateX",
    "description": "Authenticator, Temporary Email, Gmail OTP and Combined ACC",
    "start_url": "/",
    "scope": "/",
    "display": "standalone",
    "orientation": "portrait",
    "background_color": "#050d1d",
    "theme_color": "#050d1d",
    "icons": [
        {"src": "/icon-192.png", "sizes": "192x192",
         "type": "image/png", "purpose": "any maskable"},
        {"src": "/icon-512.png", "sizes": "512x512",
         "type": "image/png", "purpose": "any maskable"},
    ],
}

SERVICE_WORKER_JS = r"""
const CACHE='ultimatex-v3';
self.addEventListener('install',e=>{self.skipWaiting();
 e.waitUntil(caches.open(CACHE).then(c=>c.addAll(['/','/manifest.webmanifest','/icon-192.png','/icon-512.png'])));});
self.addEventListener('activate',e=>{e.waitUntil(caches.keys().then(ks=>Promise.all(ks.filter(k=>k!==CACHE).map(k=>caches.delete(k)))).then(()=>clients.claim()));});
self.addEventListener('fetch',e=>{
 const u=new URL(e.request.url);
 // Never cache API/auth: codes and mail must always be live.
 if(u.pathname.startsWith('/api/')||u.pathname.startsWith('/auth/'))return;
 e.respondWith(fetch(e.request).then(r=>{const c=r.clone();
  caches.open(CACHE).then(x=>x.put(e.request,c));return r;})
  .catch(()=>caches.match(e.request)));});
"""


# Web/PWA synchronous work (DB state builders, backup, icon
# generation) runs on this small dedicated pool, never on the
# event loop: the loop also runs the 1s temp-mail poll, the
# Gmail forwarding and every Telegram send, so a slow web
# request used to delay OTP codes. Dedicated (not the default
# executor) so web work cannot queue behind QR decoding or
# temp-mail parsing either.
WEB_EXECUTOR = ThreadPoolExecutor(max_workers=4,
                                  thread_name_prefix="web")


@functools.lru_cache(maxsize=4)
def _pwa_icon_png(size: int) -> bytes:
    """Cyan ring icon generated in code (no binary file to ship).

    Cached: generating the 512px icon is a 262k-pixel Python
    loop (~170 ms here, more on a small Railway CPU) and it
    ran on the event loop for every icon request — hero image,
    favicon and service-worker install each paid it, stalling
    the OTP pollers right when the app was opened."""
    import struct, zlib
    raw = bytearray()
    cx = cy = size / 2
    for y in range(size):
        raw.append(0)
        for x in range(size):
            d = ((x - cx) ** 2 + (y - cy) ** 2) ** 0.5
            ring = abs(d - size * 0.34) < size * 0.045
            dot = d < size * 0.07
            tick = (abs(x - cx) < size * 0.025
                    and cy - size * 0.34 < y < cy)
            if ring or dot or tick:
                raw += bytes((0, 225, 255, 255))
            else:
                raw += bytes((5, 13, 29, 255))
    def chunk(kind, data):
        c = struct.pack(">I", len(data)) + kind + data
        return c + struct.pack(">I", zlib.crc32(kind + data) & 0xffffffff)
    ihdr = struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr)
            + chunk(b"IDAT", zlib.compress(bytes(raw), 6))
            + chunk(b"IEND", b""))


def _restore_backup_payload(st: BotState, uid: int,
                            payload) -> dict:
    """Web Restore: same format/rules as bot /restore."""
    if not isinstance(payload, dict) or \
            payload.get("format") != BACKUP_FORMAT:
        return {"ok": False, "error": "Invalid backup file."}
    try:
        salt = base64.b64decode(payload["salt"])
        accounts = payload["accounts"]
        assert isinstance(accounts, list)
        backup_fernet = derive_fernet(ENCRYPTION_KEY, salt)
        decrypted = []
        for entry in accounts:
            secret = backup_fernet.decrypt(
                base64.b64decode(entry["secret_enc"])).decode()
            if normalize_secret(secret) is None:
                raise ValueError("bad secret")
            decrypted.append(
                (str(entry["name"])[:MAX_NAME_LENGTH], secret))
    except Exception:
        return {"ok": False, "error":
                "Could not open the backup (ENCRYPTION_KEY "
                "changed, or the file is corrupted)."}
    added = skipped = 0
    actual_names = {}
    for name, secret in decrypted:
        existing = st.find_by_secret(uid, secret)
        if existing is not None:
            actual_names[name] = existing
            skipped += 1
            continue
        if st.db.count_accounts(uid) >= MAX_ACCOUNTS_PER_USER:
            skipped += 1
            continue
        if st.db.add_account(
                uid, name, st.fernet.encrypt(secret.encode())):
            actual_names[name] = name
            added += 1
        else:
            actual_names[name] = name
            skipped += 1
    combine_restored = 0
    combine_data = payload.get("combine") or {}
    if isinstance(combine_data, dict):
        for entry in combine_data.get("emails") or []:
            if isinstance(entry, dict) and entry.get("email"):
                st.db.track_combine_email(
                    uid, str(entry["email"]),
                    str(entry.get("source") or ""),
                    str(entry.get("project") or "") or None)
        for entry in combine_data.get("links") or []:
            if not isinstance(entry, dict):
                continue
            account_name = actual_names.get(
                str(entry.get("account_name") or ""),
                str(entry.get("account_name") or ""))
            row = st.db.get_account(uid, account_name)
            email = extract_email(str(entry.get("email") or ""))
            if row is None or not email:
                continue
            st.db.track_combine_email(
                uid, email, "backup",
                str(entry.get("project") or "") or None)
            st.db.upsert_combine_link(
                uid, str(entry.get("project") or "Other"), email,
                row["id"], row["name"])
            combine_restored += 1
    return {"ok": True, "added": added, "skipped": skipped,
            "combine_restored": combine_restored,
            "message": f"Restore done: {added} added, "
                       f"{skipped} skipped, "
                       f"{combine_restored} Combined ACC."}


def _display_sender(sender: str, subject: str) -> str:
    """App display sender: cleaned sender, else the project
    named in the subject (e.g. "Welcome to LBank!"), so app
    rows do not read From: Unknown when the subject says it.
    App-only; bot messages are unchanged."""
    return (_clean_mail_sender(sender or "")
            or project_from_mail("", subject or "") or "")


def _unified_inbox_items(st: BotState, uid: int,
                         limit: int = 50) -> list[dict]:
    """App Inbox: Gmail codes + Temporary Email codes together,
    newest first. Both are already stored (gmail_otp_history
    and temp_messages), so no bot behaviour changes."""
    items = []
    for r in st.db.list_gmail_otp_history(uid, limit=limit):
        items.append({
            "source": "gmail", "source_label": "📩 Gmail",
            "sender": _display_sender(r["sender"] or "", r["subject"] or ""),
            "subject": _clean_mail_field(r["subject"] or ""),
            "email": r["recipient"], "otp": r["code"],
            "received_at": r["received_at"] or ""})
    for r in st.db.list_temp_otp_history(uid, limit=limit):
        items.append({
            "source": "temp",
            "source_label": "📧 Temporary Email",
            "sender": _display_sender(r["sender"] or "", r["subject"] or ""),
            "subject": _clean_mail_field(r["subject"] or ""),
            "email": r["email"], "otp": r["otp"],
            "received_at": r["received_at"] or ""})
    def _when(item):
        try:
            return datetime.fromisoformat(
                item["received_at"].replace("Z", "+00:00"))
        except (ValueError, AttributeError):
            return datetime.min.replace(tzinfo=timezone.utc)
    items.sort(key=_when, reverse=True)
    return items[:limit]


def build_web_app(st: BotState) -> web.Application:
    app = web.Application(client_max_size=MAX_QR_UPLOAD_BYTES + 1024 * 1024)

    async def offload(fn, *args):
        """Run synchronous web work (DB builders, backup, icon
        generation) on WEB_EXECUTOR so it can never block the
        event loop the OTP pollers and Telegram sends share."""
        return await asyncio.get_running_loop().run_in_executor(
            WEB_EXECUTOR, fn, *args)

    async def index(request):
        return web.Response(
            text=WEB_PAGE_HTML.replace(
                "__BOT_USERNAME__",
                html.escape(BOT_USERNAME, quote=True)),
            content_type="text/html",
            headers={"Cache-Control": "no-cache"})

    async def auth_telegram(request):
        data = dict(request.query)
        if not verify_telegram_login(data, BOT_TOKEN):
            return web.Response(
                text="Telegram login verification failed. "
                     "Please go back and try again.", status=403)
        uid = int(data["id"])
        first_name = data.get("first_name", "")
        username = data.get("username", "")
        st.db.touch_user(uid, first_name or None, username or None)
        response = web.HTTPFound("/")
        response.set_cookie(
            SESSION_COOKIE,
            make_session_cookie(uid, first_name, username),
            max_age=SESSION_TTL_SECONDS, httponly=True,
            samesite="Lax", path="/",
            secure=request.headers.get("X-Forwarded-Proto") == "https")
        return response

    async def api_me(request):
        session = read_session_cookie(request.cookies.get(SESSION_COOKIE))
        if session is None:
            return _json_error("Not logged in.", 401)
        return web.json_response({
            "ok": True, "user_id": session["uid"],
            "name": session.get("name", ""),
            "username": session.get("username", ""),
            "count": st.db.count_accounts(session["uid"]),
            "limit": MAX_ACCOUNTS_PER_USER,
        })

    def _accounts_state(uid):
        accounts = []
        remaining = 30 - int(time.time() % 30)
        # App only: newest account first (bot list order is
        # unchanged — all_accounts stays name-sorted there).
        for row in sorted(st.db.all_accounts(uid),
                          key=lambda r: r["id"], reverse=True):
            secret = st.decrypt_cached(row["secret_enc"])
            if secret is None:
                accounts.append({"id": row["id"], "name": row["name"],
                                 "code": None, "remaining": remaining})
            else:
                code, remaining = totp_now(secret)
                accounts.append({"id": row["id"], "name": row["name"],
                                 "code": code, "remaining": remaining})
        return {"ok": True, "accounts": accounts,
                "remaining": remaining,
                "count": len(accounts),
                "limit": MAX_ACCOUNTS_PER_USER}

    async def api_accounts(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        return web.json_response(await offload(_accounts_state, uid))

    async def api_add(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        result = await offload(_add_text_result, st, uid,
                               str(body.get("text", "")))
        return web.json_response(result,
                                 status=200 if result["ok"] else 400)

    async def api_add_qr(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        image_bytes = None
        try:
            reader = await request.multipart()
            async for part in reader:
                if part.filename:
                    image_bytes = await part.read(decode=False)
                    break
        except Exception:
            image_bytes = None
        if not image_bytes:
            return _json_error("No image uploaded.")
        if len(image_bytes) > MAX_QR_UPLOAD_BYTES:
            return _json_error("Image is too large (max 10 MB).")
        raw = await asyncio.to_thread(decode_qr_otpauth, image_bytes)
        if raw is None:
            return _json_error(
                "No TOTP QR code found in that photo. Upload a clear "
                "photo of the QR code, or paste the secret key.")
        result = await offload(_add_text_result, st, uid, raw)
        return web.json_response(result,
                                 status=200 if result["ok"] else 400)

    def _find_row(uid: int, body: dict):
        if str(body.get("id", "")).isdigit():
            return st.db.get_account_by_id(uid, int(body["id"]))
        name = str(body.get("name", "")).strip()
        return st.db.get_account(uid, name) if name else None

    async def api_rename(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        row = _find_row(uid, body)
        if row is None:
            return _json_error("That account no longer exists.", 404)
        new_name = " ".join(str(body.get("new_name", "")).split()).strip()
        if not new_name or len(new_name) > MAX_RENAME_LENGTH:
            return _json_error(
                f"Name must be 1–{MAX_RENAME_LENGTH} characters.")
        clash = st.db.get_account(uid, new_name)
        if clash is not None and clash["id"] != row["id"]:
            return _json_error(
                f"You already have an account named “{new_name}”.")
        if not st.db.rename_account(uid, row["id"], new_name):
            return _json_error("Could not rename (name may already be taken).")
        return web.json_response({"ok": True,
                                  "message": f"Renamed to {new_name}."})

    async def api_delete(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        row = _find_row(uid, body)
        if row is None or not st.db.delete_account_by_id(uid, row["id"]):
            return _json_error("That account no longer exists.", 404)
        return web.json_response({"ok": True,
                                  "message": f"Deleted “{row['name']}”."})

    async def api_deleteall(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        deleted = st.db.delete_all_accounts(uid)
        return web.json_response(
            {"ok": True, "deleted": deleted,
             "message": f"Deleted all {deleted} account(s)."})

    def _export_urls(uid: int) -> list[str]:
        accounts = []
        for row in st.db.all_accounts(uid):
            secret = st.decrypt_cached(row["secret_enc"])
            if secret is not None:
                accounts.append((row["name"], secret))
        return migration_qr_parts(accounts) if accounts else []

    async def api_export(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        urls = await offload(_export_urls, uid)
        if not urls:
            return _json_error("No readable accounts to export.", 404)
        part = request.query.get("part", "")
        if part.isdigit() and 1 <= int(part) <= len(urls):
            png = await offload(
                make_qr_png, urls[int(part) - 1], "l")
            return web.Response(
                body=png, content_type="image/png",
                headers={"Content-Disposition":
                         f'attachment; filename="authenticator-export-{part}.png"',
                         "Cache-Control": "no-store"})
        return web.json_response({
            "ok": True, "parts": len(urls),
            "images": [f"/api/export?part={i}" for i in range(1, len(urls) + 1)]})

    async def api_inbox(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        items = await offload(_unified_inbox_items, st, uid)
        return web.json_response({"ok": True, "items": items})

    async def api_logout(request):
        if request.headers.get("X-Requested-With") != "fetch":
            return _json_error("Bad request.", 400)
        response = web.json_response({"ok": True})
        response.del_cookie(SESSION_COOKIE, path="/")
        return response


    async def manifest(request):
        return web.json_response(
            PWA_MANIFEST, content_type="application/manifest+json")

    async def service_worker(request):
        return web.Response(
            text=SERVICE_WORKER_JS,
            content_type="application/javascript",
            headers={"Cache-Control": "no-cache",
                     "Service-Worker-Allowed": "/"})

    async def icon192(request):
        return web.Response(body=await offload(_pwa_icon_png, 192),
                            content_type="image/png",
                            headers={"Cache-Control": "public, max-age=86400"})

    async def icon512(request):
        return web.Response(body=await offload(_pwa_icon_png, 512),
                            content_type="image/png",
                            headers={"Cache-Control": "public, max-age=86400"})

    def _temp_state(uid):
        current = st.db.get_current_temp_account(uid)
        return {
            "ok": True,
            "instant_check": st.db.get_temp_instant_check(uid),
            "current_account_id": current["id"] if current else None,
            "accounts": [{
                "id": r["id"], "name": r["name"],
                "email_count": r["email_count"],
                "is_current": bool(r["is_current"]),
                "status": r["status"],
            } for r in st.db.list_temp_accounts(uid)],
            "emails": [{
                "id": r["id"], "email": r["email"],
                "account_id": r["account_id"],
                "created_at": r["created_at"],
            } for r in st.db.list_temp_emails(uid, all_accounts=True)],
            "inbox": [{
                "id": r["id"], "email": r["email"],
                "sender": _display_sender(r["sender"] or "", r["subject"] or ""),
                "subject": _clean_mail_field(r["subject"] or ""),
                "otp": r["otp"], "received_at": r["received_at"],
            } for r in st.db.list_temp_messages(uid, limit=30)],
            "history": [{
                "id": r["id"], "email": r["email"],
                "sender": _display_sender(r["sender"] or "", r["subject"] or ""),
                "subject": _clean_mail_field(r["subject"] or ""),
                "otp": r["otp"], "received_at": r["received_at"],
            } for r in st.db.list_temp_otp_history(uid, limit=30)],
        }

    def _temp_poll_state(uid):
        """Light state for the app's 1s Temporary Email refresh:
        inbox + OTP history + toggle only (list queries skip
        mail bodies), so the app shows a code within ~1s of
        the bot instead of waiting for a 5s full refresh."""
        return {
            "ok": True,
            "instant_check": st.db.get_temp_instant_check(uid),
            "inbox": [{
                "id": r["id"], "email": r["email"],
                "sender": _display_sender(r["sender"] or "", r["subject"] or ""),
                "subject": _clean_mail_field(r["subject"] or ""),
                "otp": r["otp"], "received_at": r["received_at"],
            } for r in st.db.list_temp_messages(uid, limit=30)],
            "history": [{
                "id": r["id"], "email": r["email"],
                "sender": _display_sender(r["sender"] or "", r["subject"] or ""),
                "subject": _clean_mail_field(r["subject"] or ""),
                "otp": r["otp"], "received_at": r["received_at"],
            } for r in st.db.list_temp_otp_history(uid, limit=30)],
        }

    async def api_temp(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        return web.json_response(await offload(_temp_state, uid))

    async def api_temp_poll(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        return web.json_response(
            await offload(_temp_poll_state, uid))

    async def _temp_create_address(uid, custom=None):
        async with _temp_lock(st, uid):
            sess, created = await _ensure_temp_session(st, uid)
            if custom:
                name, domain = custom
                address = await KUKU_CLIENT.create_custom_address(
                    sess, name, domain)
            else:
                address = None
                if created:
                    existing = [e for e, _n in
                                await KUKU_CLIENT.list_addresses(sess)]
                    saved = {r["email"].lower() for r in
                             st.db.list_temp_emails(uid)}
                    address = next((e for e in existing
                                    if e not in saved), None)
                if address is None:
                    address = await KUKU_CLIENT.create_address(sess)
            _save_temp_session(st, uid, sess)
            _temp_clear_backoff(st, uid)
            st.db.add_temp_email(uid, address)
            st.track_email_used(uid, address, "temp")
            if created:
                try:
                    await _temp_sync_inbox(
                        st, uid, sess, notify_app=None, baseline=True,
                        account_id=sess.get("_account_id"))
                    _save_temp_session(st, uid, sess)
                except KukuError:
                    pass
            return address

    async def api_temp_new(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        try:
            address = await _temp_create_address(uid)
        except KukuError as exc:
            return _json_error(_temp_error_text(exc), 502)
        out = await offload(_temp_state, uid)
        out.update(email=address, message=f"New email: {address}")
        return web.json_response(out)

    async def api_temp_domains(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        domains = list(KUKU_FALLBACK_DOMAINS)
        try:
            async with _temp_lock(st, uid):
                sess, _c = await _ensure_temp_session(st, uid)
                domains = await KUKU_CLIENT.list_domains(sess)
                _save_temp_session(st, uid, sess)
        except KukuError:
            pass
        return web.json_response({"ok": True, "domains": domains})

    async def api_temp_custom(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        name, error = validate_custom_name(str(body.get("name", "")))
        domain = str(body.get("domain", "")).strip().lower()
        if error:
            return _json_error(error)
        if not re.fullmatch(r"[a-z0-9.-]+\.[a-z]{2,}", domain):
            return _json_error("Pick a domain first.")
        if any(r["email"].lower() == f"{name}@{domain}"
               for r in st.db.list_temp_emails(uid)):
            return _json_error("You already have that email.")
        try:
            address = await _temp_create_address(uid, (name, domain))
        except KukuNameTaken as exc:
            hint = (f" Try {exc.suggested}@{domain}."
                    if exc.suggested else "")
            return _json_error(f"That address is taken.{hint}", 409)
        except KukuError as exc:
            return _json_error(
                _temp_error_text(exc, "Custom Email"), 502)
        out = await offload(_temp_state, uid)
        out.update(email=address, message=f"Custom email: {address}")
        return web.json_response(out)

    async def api_temp_delete_email(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        row = (st.db.get_temp_email(uid, int(body["id"]))
               if str(body.get("id", "")).isdigit() else None)
        if row is None:
            return _json_error("That email no longer exists.", 404)
        async with _temp_lock(st, uid, row["account_id"] or None):
            try:
                sess = _load_temp_session(
                    st, uid, account_id=row["account_id"] or None)
                if sess is not None:
                    await KUKU_CLIENT.delete_address(sess, row["email"])
                    _save_temp_session(st, uid, sess)
            except KukuError:
                pass
            st.db.delete_temp_email(uid, row["id"])
        out = await offload(_temp_state, uid)
        out["message"] = f"Deleted {row['email']}"
        return web.json_response(out)

    async def api_temp_refresh(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        warning = ""
        for acct in st.db.list_temp_accounts(uid):
            if acct["status"] != "active":
                continue
            deferred: list = []
            try:
                async with _temp_lock(st, uid, acct["id"]):
                    sess = _load_temp_session(
                        st, uid, account_id=acct["id"])
                    if sess is not None:
                        # Notify from this sync too (OTP batch
                        # pushes as a task inside the sync):
                        # notify_app=None left a code found by
                        # the app's Refresh waiting for the next
                        # 1s poll behind this very lock.
                        await _temp_sync_inbox(
                            st, uid, sess, notify_app=st.app,
                            defer_notify=deferred,
                            account_id=acct["id"])
                        _save_temp_session(st, uid, sess)
                        _temp_clear_backoff(st, uid, acct["id"])
            except KukuError as exc:
                warning = _temp_error_text(exc)
            if deferred and st.app is not None:
                await _push_temp_rows(st, st.app, uid, deferred)
        out = await offload(_temp_state, uid)
        out["message"] = warning or "Inbox refreshed."
        return web.json_response(out)

    async def api_temp_message(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        mid = request.query.get("id", "")
        row = (st.db.get_temp_message(uid, int(mid))
               if mid.isdigit() else None)
        if row is None:
            return _json_error("That mail no longer exists.", 404)
        body_text = row["body"] or ""
        if not body_text:
            try:
                async with _temp_lock(
                        st, uid, row["account_id"] or None):
                    sess = _load_temp_session(
                        st, uid, account_id=row["account_id"] or None)
                    if sess is not None:
                        body_text = await KUKU_CLIENT.fetch_mail_content(
                            sess, row["kuku_num"], row["kuku_key"] or "")
                        _save_temp_session(st, uid, sess)
                        otp = row["otp"] or extract_temp_otp(
                            row["subject"] or "", body_text)
                        st.db.update_temp_message_body(
                            uid, row["id"], body_text, otp)
                        row = st.db.get_temp_message(uid, row["id"])
            except KukuError as exc:
                return _json_error(_temp_error_text(exc), 502)
        return web.json_response({"ok": True, "message": {
            "id": row["id"], "email": row["email"],
            "sender": (_clean_mail_sender(row["sender"] or "")
                       or _sender_from_mail_body(body_text)
                       or "Unknown"),
            "subject": _clean_mail_field(row["subject"] or ""),
            "otp": row["otp"], "body": body_text[:20000],
            "received_at": row["received_at"]}})

    async def api_temp_instant(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        on = bool(body.get("on", True))
        st.db.set_temp_instant_check(uid, on)
        out = await offload(_temp_state, uid)
        out["message"] = ("Instant Check ON" if on
                          else "Instant Check OFF (60s)")
        return web.json_response(out)

    async def api_temp_login(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        accounts = st.db.list_temp_accounts(uid, include_deleted=True)
        current = st.db.get_current_temp_account(uid)
        if current is None and accounts:
            out = await offload(_temp_state, uid)
            out.update(login_id=None, password=None,
                       message="No account right now. Create one.")
            return web.json_response(out)
        try:
            async with _temp_lock(st, uid):
                sess, _c = await _ensure_temp_session(st, uid)
                login_id, password = \
                    await KUKU_CLIENT.login_credentials(sess)
                _save_temp_session(st, uid, sess)
                _store_temp_credentials(
                    st, sess["_account_id"], login_id, password)
                _temp_clear_backoff(st, uid)
        except KukuError as exc:
            return _json_error(_temp_error_text(exc), 502)
        out = await offload(_temp_state, uid)
        out.update(login_id=login_id, password=password)
        return web.json_response(out)

    async def api_temp_account_create(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        try:
            async with _temp_lock(st, uid):
                sess = await KUKU_CLIENT.create_session()
                if st.db.get_current_temp_account(uid) is None:
                    acct_id = _save_temp_session(st, uid, sess)
                else:
                    acct_id = st.db.create_temp_account(
                        uid, st.fernet.encrypt(
                            json.dumps(sess["cookies"]).encode()),
                        sess.get("csrf", ""))
                sess["_account_id"] = acct_id
                existing = [e for e, _n in
                            await KUKU_CLIENT.list_addresses(sess)]
                address = existing[0] if existing else \
                    await KUKU_CLIENT.create_address(sess)
                _save_temp_session(st, uid, sess)
                st.db.add_temp_email(uid, address, account_id=acct_id)
                st.track_email_used(uid, address, "temp")
                try:
                    login_id, password = \
                        await KUKU_CLIENT.login_credentials(sess)
                    _save_temp_session(st, uid, sess)
                    _store_temp_credentials(
                        st, acct_id, login_id, password)
                except KukuError:
                    pass
                try:
                    await _temp_sync_inbox(
                        st, uid, sess, notify_app=None, baseline=True,
                        account_id=acct_id)
                    _save_temp_session(st, uid, sess)
                except KukuError:
                    pass
        except KukuError as exc:
            return _json_error(_temp_error_text(exc), 502)
        out = await offload(_temp_state, uid)
        out.update(email=address, message=f"New account: {address}")
        return web.json_response(out)

    async def api_temp_account_action(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        action = str(body.get("action", ""))
        acct_id = body.get("id")
        if not str(acct_id).isdigit():
            return _json_error("Pick an account first.")
        acct_id = int(acct_id)
        if action == "switch":
            async with _temp_account_lock(st, uid, 0):
                ok = st.db.switch_temp_account(uid, acct_id)
            if not ok:
                return _json_error("That account no longer exists.", 404)
            message = "Account switched."
        elif action == "rename":
            name = " ".join(str(body.get("name", "")).split())[:40]
            if not name or not st.db.rename_temp_account(
                    uid, acct_id, name):
                return _json_error("Name must be 1-40 characters.")
            message = f"Renamed to {name}"
        elif action == "delete":
            async with _temp_lock(st, uid, acct_id):
                ok = st.db.delete_temp_account(uid, acct_id)
            if not ok:
                return _json_error("That account no longer exists.", 404)
            message = "Account deleted."
        else:
            return _json_error("Unknown action.")
        out = await offload(_temp_state, uid)
        out["message"] = message
        return web.json_response(out)

    def _gmail_state(uid):
        return {"ok": True, "limit": MAX_GMAIL_PER_USER,
                "gmails": [{
                    "id": r["rid"], "email": r["email"],
                    "paused": bool(r["paused"]),
                } for r in st.db.list_user_gmails(uid)],
                "dot_originals": [{
                    "id": r["id"], "email": r["original_email"],
                    "total": r["total"], "used": r["used_count"],
                    "unused": r["total"] - r["used_count"],
                } for r in st.db.list_dot_originals(uid)]}

    async def api_gmail(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        return web.json_response(await offload(_gmail_state, uid))

    async def api_gmail_connect(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        address = str(body.get("email", "")).strip().lower()
        app_password = re.sub(r"\s+", "",
                              str(body.get("app_password", "")))
        if not _EMAIL_RE.match(address):
            return _json_error("That does not look like an email address.")
        if len(app_password) != 16 or not app_password.isalpha():
            return _json_error(
                "That is not a 16-character App Password.")
        is_new = st.db.get_gmail(uid, address) is None
        if is_new and st.db.count_gmails(uid) >= MAX_GMAIL_PER_USER:
            return _json_error(
                f"Limit reached: {MAX_GMAIL_PER_USER} Gmails.")
        try:
            max_uid = await asyncio.wait_for(
                asyncio.get_running_loop().run_in_executor(
                    GMAIL_EXECUTOR, gmail_validate,
                    address, app_password),
                timeout=GMAIL_IMAP_TIMEOUT + 10)
        except Exception:
            return _json_error(
                "Gmail login failed. Check the address and App "
                "Password (2-Step Verification must be on).", 502)
        st.db.set_gmail(uid, address, st.fernet.encrypt(
            app_password.encode()), max_uid)
        st.gmail_retry_after.pop((uid, address), None)
        st.track_email_used(uid, address, "gmail")
        out = await offload(_gmail_state, uid)
        out["message"] = f"Gmail connected: {address}"
        return web.json_response(out)

    async def api_gmail_remove(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        email = (st.db.delete_gmail_by_rid(uid, int(body["id"]))
                 if str(body.get("id", "")).isdigit() else None)
        if not email:
            return _json_error("That Gmail is not connected.", 404)
        st.gmail_retry_after.pop((uid, email.lower()), None)
        out = await offload(_gmail_state, uid)
        out["message"] = f"Removed {email}"
        return web.json_response(out)

    def _dot_state(uid, original_id, page=0):
        orig = st.db.get_dot_original(uid, original_id)
        if orig is None:
            return None
        per = 10
        used_total = st.db.count_dot_variations(uid, original_id, True)
        unused_total = st.db.count_dot_variations(uid, original_id, False)
        inbox_total = st.db.count_dot_inbox(uid, original_id)
        return {"ok": True,
                "original": {"id": orig["id"],
                             "email": orig["original_email"]},
                "used_total": used_total,
                "unused_total": unused_total,
                "used": [{"id": r["id"], "email": r["email"]}
                         for r in st.db.list_dot_variations(
                             uid, original_id, True, page * per, per)],
                "unused": [{"id": r["id"], "email": r["email"]}
                           for r in st.db.list_dot_variations(
                               uid, original_id, False, page * per, per)],
                "inbox_total": inbox_total,
                "inbox": [{"recipient": r["recipient"],
                           "sender": r["sender"],
                           "subject": r["subject"],
                           "code": r["code"],
                           "received_at": r["received_at"]}
                          for r in st.db.list_dot_inbox(
                              uid, original_id, page * per, per)],
                "page": page}

    async def api_dot_create(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        parsed = normalize_dot_gmail(str(body.get("email", "")))
        if parsed is None:
            return _json_error("Send a valid Gmail address.")
        original, base, domain = parsed
        def _create():
            orig = st.db.get_or_create_dot_original(
                uid, original, base, domain)
            added = _create_dot_batch(st, uid, orig)
            return added, _dot_state(uid, orig["id"])
        added, out = await offload(_create)
        out["message"] = (f"{added} dot variations ready."
                          if added else "All variations already exist.")
        out.update(await offload(_gmail_state, uid))
        out["ok"] = True
        return web.json_response(out)

    async def api_dot(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        oid = request.query.get("original_id", "")
        page = request.query.get("page", "0")
        out = (await offload(
                   _dot_state, uid, int(oid),
                   int(page) if page.isdigit() else 0)
               if oid.isdigit() else None)
        if out is None:
            return _json_error("Pick a Gmail first.", 404)
        return web.json_response(out)

    async def api_dot_action(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        body = await _json_body(request)
        action = str(body.get("action", ""))
        if action == "more":
            oid = body.get("original_id")
            orig = (st.db.get_dot_original(uid, int(oid))
                    if str(oid).isdigit() else None)
            if orig is None:
                return _json_error("Pick a Gmail first.", 404)
            def _more():
                added = _create_dot_batch(st, uid, orig)
                return added, _dot_state(uid, orig["id"])
            added, out = await offload(_more)
            out["message"] = (f"{added} more variations created."
                              if added else
                              "Every variation already exists.")
            return web.json_response(out)
        vid = body.get("id")
        row = (st.db.get_dot_variation(uid, int(vid))
               if str(vid).isdigit() else None)
        if row is None:
            return _json_error("That variation no longer exists.", 404)
        if action == "copy":
            # Web can copy + mark Used in one tap (unlike Telegram).
            st.db.set_dot_variation_used(uid, row["id"], True)
            st.track_email_used(uid, row["email"], "dot")
            message = f"Copied {row['email']}"
        elif action == "unused":
            st.db.set_dot_variation_used(uid, row["id"], False)
            message = "Moved back to Unused."
        else:
            return _json_error("Unknown action.")
        out = await offload(_dot_state, uid, row["original_id"])
        out.update(email=row["email"], message=message)
        return web.json_response(out)

    def _combined_state(uid):
        # Backfill is throttled inside; the whole build runs
        # off the event loop (see offload) either way.
        st.combine_backfill(uid)
        projects = []
        for proj in st.db.list_combine_projects(uid):
            entries = []
            for e in st.db.list_combine_entries(
                    uid, proj["project_hash"]):
                secret = st.decrypt_cached(bytes(e["secret_enc"]))
                code = remaining = None
                if secret:
                    try:
                        code, remaining = totp_now(secret)
                    except Exception:
                        code = None
                entries.append({
                    "email": e["email"], "name": e["live_name"],
                    "code": code, "remaining": remaining})
            projects.append({
                "project": proj["project"],
                "hash": proj["project_hash"],
                "emails": proj["emails"],
                "authenticators": proj["authenticators"],
                "entries": entries})
        return {"ok": True, "projects": projects}

    async def api_combined(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        return web.json_response(
            await offload(_combined_state, uid))

    async def api_backup(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        payload = await offload(backup_payload, st, uid)
        filename = ("authenticator-backup-"
                    + datetime.now(timezone.utc).strftime(
                        "%Y%m%d-%H%M%S") + ".json")
        return web.Response(
            body=json.dumps(payload, indent=2).encode(),
            content_type="application/json",
            headers={"Content-Disposition":
                     f'attachment; filename="{filename}"',
                     "Cache-Control": "no-store"})

    async def api_restore(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        raw = None
        try:
            reader = await request.multipart()
            async for part in reader:
                if part.filename:
                    raw = await part.read(decode=False)
                    break
        except Exception:
            raw = None
        if not raw or len(raw) > 1_000_000:
            return _json_error("Send the backup .json file.")
        try:
            payload = json.loads(raw.decode("utf-8"))
        except Exception:
            return _json_error("Invalid backup file.")
        result = await offload(
            _restore_backup_payload, st, uid, payload)
        return web.json_response(
            result, status=200 if result["ok"] else 400)

    async def api_combined_export(request):
        uid = _require_uid(request)
        if uid is None:
            return _json_error("Not logged in.", 401)
        accounts, _unreadable = await offload(
            combine_export_accounts, st, uid)
        if not accounts:
            return _json_error("No account in Combined ACC yet.", 404)
        urls = await asyncio.to_thread(migration_qr_parts, accounts)
        part = request.query.get("part", "")
        if part.isdigit() and 1 <= int(part) <= len(urls):
            png = await offload(
                make_qr_png, urls[int(part) - 1], "l")
            return web.Response(
                body=png, content_type="image/png",
                headers={"Content-Disposition":
                         "attachment; filename="
                         f'"combined-acc-export-{part}.png"',
                         "Cache-Control": "no-store"})
        return web.json_response({
            "ok": True, "parts": len(urls),
            "images": [f"/api/combined/export?part={i}"
                       for i in range(1, len(urls) + 1)]})

    app.router.add_get("/", index)
    app.router.add_get("/auth/telegram", auth_telegram)
    app.router.add_get("/api/me", api_me)
    app.router.add_get("/api/accounts", api_accounts)
    app.router.add_get("/api/inbox", api_inbox)
    app.router.add_post("/api/add", api_add)
    app.router.add_post("/api/add-qr", api_add_qr)
    app.router.add_post("/api/rename", api_rename)
    app.router.add_post("/api/delete", api_delete)
    app.router.add_post("/api/deleteall", api_deleteall)
    app.router.add_get("/api/export", api_export)
    app.router.add_post("/api/logout", api_logout)
    app.router.add_get("/manifest.webmanifest", manifest)
    app.router.add_get("/sw.js", service_worker)
    app.router.add_get("/icon-192.png", icon192)
    app.router.add_get("/icon-512.png", icon512)
    app.router.add_get("/api/temp", api_temp)
    app.router.add_get("/api/temp/poll", api_temp_poll)
    app.router.add_post("/api/temp/new", api_temp_new)
    app.router.add_get("/api/temp/domains", api_temp_domains)
    app.router.add_post("/api/temp/custom", api_temp_custom)
    app.router.add_post("/api/temp/delete-email", api_temp_delete_email)
    app.router.add_post("/api/temp/refresh", api_temp_refresh)
    app.router.add_get("/api/temp/message", api_temp_message)
    app.router.add_post("/api/temp/instant", api_temp_instant)
    app.router.add_get("/api/temp/login", api_temp_login)
    app.router.add_post("/api/temp/account/create", api_temp_account_create)
    app.router.add_post("/api/temp/account", api_temp_account_action)
    app.router.add_get("/api/gmail", api_gmail)
    app.router.add_post("/api/gmail/connect", api_gmail_connect)
    app.router.add_post("/api/gmail/remove", api_gmail_remove)
    app.router.add_post("/api/dot/create", api_dot_create)
    app.router.add_get("/api/dot", api_dot)
    app.router.add_post("/api/dot/action", api_dot_action)
    app.router.add_get("/api/combined", api_combined)
    app.router.add_get("/api/backup", api_backup)
    app.router.add_post("/api/restore", api_restore)
    app.router.add_get("/api/combined/export", api_combined_export)
    return app


async def start_web_server(st: BotState) -> web.AppRunner:
    runner = web.AppRunner(build_web_app(st), access_log=None)
    await runner.setup()
    site = web.TCPSite(runner, "0.0.0.0", PORT)
    await site.start()
    # Pre-generate the PWA icons in the background (cached
    # afterwards) so the first app open / service-worker
    # install never waits on icon generation. Fire-and-forget
    # on WEB_EXECUTOR: bot startup and OTP polling do not wait.
    async def _prewarm_icons():
        for size in (192, 512):
            await asyncio.get_running_loop().run_in_executor(
                WEB_EXECUTOR, _pwa_icon_png, size)
    st.spawn_background(_prewarm_icons())
    log.info("Website listening on port %s.", PORT)
    if not BOT_USERNAME:
        log.warning("BOT_USERNAME is not set: website Telegram login "
                    "button will not work until it is set.")
    return runner



WEB_PAGE_HTML = r"""<!DOCTYPE html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>Ultimate Premium Bot</title>
<meta name="theme-color" content="#050d1d">
<link rel="manifest" href="/manifest.webmanifest">
<link rel="icon" href="/icon-192.png">
<link rel="apple-touch-icon" href="/icon-192.png">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<style>
*{box-sizing:border-box}body{margin:0;font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;background:radial-gradient(1000px 600px at 50% -10%,#123a5c,#050d1d 60%);color:#e8f4ff;min-height:100vh}
.wrap{max-width:640px;margin:0 auto;padding:18px 14px 110px}
.hero{text-align:center;padding:8px 0 4px}.hero img{width:92px;height:92px;border-radius:50%}
h1{font-size:24px;margin:8px 0 6px}.sub{color:#bfe6ff;margin:0 0 14px;font-size:15px;line-height:1.55;text-align:left}
.card{background:rgba(16,38,64,.55);border:1px solid rgba(90,200,255,.25);border-radius:16px;padding:16px;margin-bottom:14px;backdrop-filter:blur(8px)}
input,textarea,select{width:100%;padding:12px;border-radius:10px;border:1px solid rgba(90,200,255,.35);background:rgba(4,16,32,.7);color:#e8f4ff;font-size:15px;margin:6px 0}
button{background:linear-gradient(135deg,#00b4ff,#0077ff);color:#fff;border:0;border-radius:10px;padding:11px 14px;font-size:15px;cursor:pointer}
button.ghost{background:rgba(20,50,85,.65);border:1px solid rgba(90,200,255,.35);color:#dff3ff}
button.danger{background:transparent;border:1px solid rgba(255,90,90,.55);color:#ffb3b3}
button.wide{width:100%;margin:5px 0}.row{display:flex;gap:8px;flex-wrap:wrap;align-items:center}.row>*{flex:1}
.item{padding:12px 2px;border-bottom:1px solid rgba(120,190,240,.14)}.item:last-child{border-bottom:0}
.name{font-weight:700;word-break:break-all}.code{font-size:27px;letter-spacing:3px;color:#5ee1ff;cursor:pointer;font-variant-numeric:tabular-nums}
.small{font-size:13px;color:#9fc3e0;line-height:1.5}.bar{height:5px;border-radius:3px;background:rgba(120,190,240,.18);overflow:hidden;margin:8px 0}
.bar>div{height:100%;background:linear-gradient(90deg,#00e0ff,#0077ff);transition:width 1s linear}
#msg{white-space:pre-wrap;margin:10px 0;font-size:14px;position:sticky;top:8px;z-index:5;background:rgba(5,20,40,.92);border-radius:10px;padding:10px;display:none}
#msg.err{color:#ffb3b3}#msg.ok{color:#8ff0b3}
nav{position:fixed;left:0;right:0;bottom:0;background:rgba(5,16,34,.96);border-top:1px solid rgba(90,200,255,.25);display:grid;grid-template-columns:repeat(6,1fr);padding:8px 4px calc(8px + env(safe-area-inset-bottom));z-index:10}
nav button{background:transparent;color:#bfe6ff;font-size:11px;white-space:nowrap;padding:8px 2px}nav button.on{background:rgba(0,150,255,.25);color:#fff}
.hidden{display:none!important}footer{text-align:center;color:#7fa8c9;font-size:13px;margin:22px 0}
img.qr{width:100%;max-width:340px;display:block;margin:12px auto;border-radius:12px;background:#fff;padding:8px}
pre{white-space:pre-wrap;word-break:break-word;font-family:inherit}
</style></head><body><div class="wrap">
<div class="hero"><img src="/icon-512.png" alt="">
<h1>✨ Welcome to Ultimate Premium Bot ✨</h1></div>
<p class="sub">🔐 <b>Authenticator</b> — your 2FA codes<br>
📥 <b>Inbox</b> — Gmail + Temporary Email codes together<br>
📧 <b>Temporary Email</b> — disposable addresses + OTP<br>
📩 <b>Gmail OTP</b> — verification codes from your Gmails<br>
🔗 <b>Combined ACC</b> — email + Authenticator together<br><br>
Use the menu buttons below. Your data is private to you.<br><br>
✨ <i>Made by Salauddin Hossain</i></p>
<div id="msg"></div>
<div id="login" class="card hidden"><p>Login with Telegram to open your app.</p>
<script async src="https://telegram.org/js/telegram-widget.js?22" data-telegram-login="__BOT_USERNAME__" data-size="large" data-radius="10" data-auth-url="/auth/telegram" data-request-access="write"></script>
<p class="small">Same account as the bot — everything here and in Telegram stays together.</p></div>

<div id="app" class="hidden">
<div class="card"><div class="row"><div><b id="who"></b><div class="small" id="count"></div></div>
<button class="ghost" id="install">📲 Install App</button><button class="ghost" id="logout">Logout</button></div></div>

<section id="tab-auth">
<div class="card"><b>➕ Add Account</b><p class="small">Paste a secret key, otpauth:// URL, or migration link — it adds automatically:</p>
<textarea id="addtext" rows="2" placeholder="Secret key / otpauth://..."></textarea>
<div class="row"><button id="addbtn">Add</button>
<button type="button" class="ghost" id="qrbtn">📷 QR photo</button></div>
<input type="file" id="qrfile" accept="image/*" hidden></div>
<div class="card"><h2>🔐 Authenticator</h2>
<div class="bar"><div id="barfill"></div></div><div class="small"><span id="remain"></span>s — tap a code to copy</div>
<input id="search" placeholder="🔎 Search accounts..."><div id="authlist"></div></div>
<div class="card"><b>📤 Export / 📥 Import / 💾 Backup</b>
<p class="small">Anyone with an export QR or backup can generate your codes — keep them private.</p>
<button class="ghost wide" id="exportbtn">📤 Export QR</button><div id="exportbox"></div>
<button class="ghost wide" onclick="location.href='/api/backup'">💾 Backup</button>
<label class="ghost" style="display:block;text-align:center;border:1px solid rgba(90,200,255,.4);border-radius:10px;padding:11px;cursor:pointer;margin:5px 0">📥 Import / Restore backup file<input type="file" id="restorefile" accept=".json,application/json" class="hidden"></label>
<button class="danger wide" id="deleteallbtn">🗑 Delete All</button></div>
</section>

<section id="tab-inbox" class="hidden">
<div class="card"><h2>📥 Inbox</h2>
<p class="small">Gmail and Temporary Email codes together, newest first. Tap a code to copy.</p>
<div id="unifiedinbox"></div></div>
</section>

<section id="tab-temp" class="hidden">
<div class="card"><h2>📧 Temporary Email</h2><div class="small" id="tempinfo"></div>
<div class="row"><button id="tempnew">➕ New Email</button><button class="ghost" id="temprefresh">🔄 Refresh Inbox</button></div>
<button class="ghost wide" id="instantbtn">⚡ Instant Check</button></div>
<div class="card"><b>🎨 Custom Email</b><input id="customname" placeholder="Name before @">
<select id="customdomain"></select><button class="wide" id="custombtn">Create Custom Email</button></div>
<div class="card"><b>📬 My Emails</b><div id="tempemails"></div></div>
<div class="card"><b>📨 Inbox</b><div id="tempinbox"></div><div id="tempread"></div></div>
<div class="card"><b>🕘 OTP History</b><div id="temphistory"></div></div>
<div class="card"><b>🔑 Login ID/Password</b><div id="templogin" class="small">Tap below to show the current account.</div>
<button class="ghost wide" id="temploginbtn">Show Login ID/Password</button>
<button class="wide" id="tempacctnew">➕ Create New Account</button><div id="tempaccounts"></div></div>
</section>

<section id="tab-gmail" class="hidden">
<div class="card"><h2>📩 Gmail</h2><div id="gmaillist"></div>
<b>➕ Add Gmail / 🔄 Reconnect</b>
<p class="small">Use a 16-character Google App Password, never your real Gmail password. 2-Step Verification must be on.</p>
<input id="gmailaddr" placeholder="your@gmail.com" autocomplete="email">
<input id="gmailpass" type="password" placeholder="16-character App Password" autocomplete="off">
<button class="wide" id="gmailconnect">Connect Gmail</button></div>
<div class="card"><b>🔵 Dot Generator</b>
<input id="dotaddr" placeholder="original@gmail.com">
<button class="wide" id="dotcreate">➕ Create Dot</button><div id="dotoriginals"></div><div id="dotbox"></div></div>
</section>

<section id="tab-combined" class="hidden">
<div class="card"><h2>🔗 Combined ACC</h2>
<p class="small">Your email and Authenticator together, by Project.</p><div id="combinedlist"></div></div>
<div class="card"><button class="ghost wide" onclick="location.href='/api/backup'">💾 Backup</button>
<label class="ghost" style="display:block;text-align:center;border:1px solid rgba(90,200,255,.4);border-radius:10px;padding:11px;cursor:pointer;margin:5px 0">📥 Restore backup file<input type="file" class="restorefile" accept=".json,application/json" class="hidden"></label>
<button class="ghost wide" id="combinedexport">📤 Export QR</button><div id="combinedexportbox"></div>
<p class="small">📥 Restore QR: paste the migration link or upload the QR photo in Authenticator → Add Account.</p></div>
</section>

<section id="tab-about" class="hidden"><div class="card"><h2>ℹ️ About</h2>
<p>Ultimate Premium Bot — Authenticator, Temporary Email, Gmail OTP and Combined ACC in one place.</p>
<p class="small">📲 Install: tap <b>Install App</b> above, or browser menu → Install app / Add to Home screen. It opens like a normal app, same account and data as the bot.</p>
<p>✨ Made by Salauddin Hossain<br>Contact: @SalauddinZz</p></div></section>
</div>
<footer>Made by Salauddin Hossain</footer></div>
<nav id="bottomnav" class="hidden">
<button data-tab="auth" class="on">🔐<br>Auth</button>
<button data-tab="inbox">📥<br>Inbox</button>
<button data-tab="temp">📧<br>Temp</button>
<button data-tab="gmail">📩<br>Gmail</button>
<button data-tab="combined">🔗<br>Combined</button>
<button data-tab="about">ℹ️<br>About</button></nav>
<script>
const $=id=>document.getElementById(id);
let accounts=[],remaining=30,tempState=null,installEvent=null;
let authLoading=false,tempPolling=false,inboxPolling=false,lastMailJson='',lastInboxJson='',addBusy=false,addTimer=null,combinedLoading=false,combinedRemaining=30,domainsLoaded=false;
function msg(t,ok){const m=$('msg');m.textContent=t||'';m.className=ok?'ok':'err';m.style.display=t?'block':'none';}
async function api(path,opts){opts=opts||{};opts.headers=Object.assign({'X-Requested-With':'fetch'},opts.headers||{});
 const r=await fetch(path,opts);let d={};try{d=await r.json()}catch(e){}
 if(!r.ok)throw new Error(d.error||('Error '+r.status));return d;}
function post(path,body){return api(path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body||{})});}
async function copyText(t,label){try{await navigator.clipboard.writeText(t);msg('Copied '+(label||t),true);}catch(e){prompt('Copy:',t);}}
function el(tag,text,cls){const e=document.createElement(tag);if(text)e.textContent=text;if(cls)e.className=cls;return e;}
function btn(text,fn,cls){const b=el('button',text,cls);b.onclick=fn;return b;}
async function run(fn){try{await fn();}catch(e){msg(e.message);}}
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>{
 document.querySelectorAll('nav button').forEach(x=>x.classList.toggle('on',x===b));
 ['auth','inbox','temp','gmail','combined','about'].forEach(t=>$('tab-'+t).classList.toggle('hidden',t!==b.dataset.tab));
 if(b.dataset.tab==='inbox')run(loadInbox);if(b.dataset.tab==='temp')run(loadTemp);if(b.dataset.tab==='gmail')run(loadGmail);
 if(b.dataset.tab==='combined')run(loadCombined);window.scrollTo(0,0);});
/* Authenticator */
function renderAuth(){const q=$('search').value.toLowerCase(),list=$('authlist');list.innerHTML='';
 const rows=accounts.filter(a=>a.name.toLowerCase().includes(q));
 if(!rows.length)list.append(el('p','No accounts yet. Add one above.','small'));
 rows.forEach(a=>{const d=el('div','','item');d.append(el('div',a.name,'name'));
  const c=el('div',a.code?a.code.slice(0,3)+' '+a.code.slice(3):'unreadable','code');
  c.onclick=()=>a.code&&copyText(a.code,a.name+' code');d.append(c);
  const r=el('div','','row');
  r.append(btn('📋 Copy OTP',()=>a.code&&copyText(a.code,'OTP'),'ghost'),
   btn('✏️ Rename',()=>run(async()=>{const n=prompt('New name',a.name);if(!n)return;
    const x=await post('/api/rename',{id:a.id,new_name:n});msg(x.message,true);loadAuth();}),'ghost'),
   btn('🗑 Delete',()=>run(async()=>{if(!confirm('Delete '+a.name+'?'))return;
    const x=await post('/api/delete',{id:a.id});msg(x.message,true);loadAuth();}),'danger'));
  d.append(r);list.append(d);});
 $('count').textContent=accounts.length+' / 100 Authenticator accounts';}
async function loadAuth(){if(authLoading)return;authLoading=true;try{const d=await api('/api/accounts');accounts=d.accounts;remaining=d.remaining;renderAuth();}finally{authLoading=false;}}
setInterval(()=>{if($('app').classList.contains('hidden'))return;remaining--;
 if(remaining<=0)run(loadAuth);else{$('remain').textContent=remaining;$('barfill').style.width=(remaining/30*100)+'%';}},1000);
$('search').oninput=renderAuth;
async function submitAdd(){const text=$('addtext').value.trim();
 if(!text||addBusy)return;addBusy=true;
 try{const r=await post('/api/add',{text:text});
  msg(r.message,true);$('addtext').value='';loadAuth();
 }catch(e){msg(e.message);}finally{addBusy=false;}}
$('addbtn').onclick=()=>submitAdd();
/* Paste = add at once, no button tap needed. Typing only
   auto-adds a complete-looking key after a short pause, so
   partial typing never error-spams. */
$('addtext').addEventListener('paste',()=>setTimeout(submitAdd,60));
$('addtext').addEventListener('input',()=>{clearTimeout(addTimer);
 const t=$('addtext').value.trim();
 const looks=/^(otpauth|otpauth-migration):\/\//i.test(t)
  ||(/^[A-Za-z2-7][A-Za-z2-7\s-]{14,}$/.test(t)&&t.replace(/[\s-]/g,'').length>=16);
 if(looks)addTimer=setTimeout(submitAdd,900);});
$('qrbtn').onclick=()=>$('qrfile').click();
$('qrfile').onchange=e=>run(async()=>{const f=e.target.files[0];if(!f)return;
 const fd=new FormData();fd.append('file',f);const r=await api('/api/add-qr',{method:'POST',body:fd});
 msg(r.message,true);loadAuth();e.target.value='';});
async function showExport(path,boxId){const d=await api(path),box=$(boxId);box.innerHTML='';
 d.images.forEach((src,i)=>{const img=el('img','','qr');img.src=src;box.append(img);
  const a=el('a','⬇ Download part '+(i+1)+'/'+d.parts);a.href=src;a.style.color='#5ee1ff';box.append(a);});
 msg('Keep this QR private.',true);}
$('exportbtn').onclick=()=>run(()=>showExport('/api/export','exportbox'));
$('combinedexport').onclick=()=>run(()=>showExport('/api/combined/export','combinedexportbox'));
$('deleteallbtn').onclick=()=>run(async()=>{if(!confirm('Delete ALL accounts?'))return;
 const r=await post('/api/deleteall');msg(r.message,true);loadAuth();});
async function restoreFile(f){if(!f)return;const fd=new FormData();fd.append('file',f);
 const r=await api('/api/restore',{method:'POST',body:fd});msg(r.message,true);loadAuth();loadCombined();}
$('restorefile').onchange=e=>run(()=>restoreFile(e.target.files[0]));
document.querySelectorAll('.restorefile').forEach(x=>x.onchange=e=>run(()=>restoreFile(e.target.files[0])));
/* Inbox: Gmail + Temporary Email codes together */
function fmtWhen(iso){if(!iso)return'';const d=new Date(iso);
 return isNaN(d)?iso:d.toLocaleString([],{month:'short',day:'numeric',hour:'numeric',minute:'2-digit'});}
function renderInbox(d){const box=$('unifiedinbox');
 box.innerHTML=d.items.length?'':'<p class="small">No codes yet.</p>';
 d.items.forEach(m=>{const x=el('div','','item');
  x.append(el('div',m.subject||'(no subject)','name'),
   el('div',m.source_label+' · From: '+(m.sender||'Unknown')+' · To: '+m.email,'small'),
   el('div',fmtWhen(m.received_at),'small'));
  if(m.otp){const c=el('div','🔑 OTP: '+m.otp,'code');
   c.onclick=()=>copyText(m.otp,'OTP');x.append(c);}
  box.append(x);});
 lastInboxJson=JSON.stringify(d.items);}
async function loadInbox(){renderInbox(await api('/api/inbox'));}
async function pollInbox(){
 if(inboxPolling||document.hidden||$('tab-inbox').classList.contains('hidden'))return;
 inboxPolling=true;
 try{const d=await api('/api/inbox');
  if(JSON.stringify(d.items)!==lastInboxJson)renderInbox(d);
 }catch(e){}finally{inboxPolling=false;}}
/* Temporary Email */
function mailItem(m,read){const d=el('div','','item');
 d.append(el('div',m.subject||'(no subject)','name'),
  el('div','From: '+(m.sender||'Unknown')+' · To: '+m.email,'small'));
 if(m.otp){const c=el('div','🔑 OTP: '+m.otp,'code');c.onclick=()=>copyText(m.otp,'OTP');d.append(c);}
 if(read)d.append(btn('👁 Read',()=>run(async()=>{const r=await api('/api/temp/message?id='+m.id);
  const box=$('tempread');box.innerHTML='';const x=el('div','','item');
  x.append(el('div',r.message.subject,'name'),el('div','From: '+r.message.sender+' · To: '+r.message.email,'small'));
  if(r.message.otp)x.append(el('div','🔑 OTP: '+r.message.otp,'code'));
  x.append(el('pre',r.message.body||'(empty)'));box.append(x);box.scrollIntoView();}),'ghost'));
 return d;}
function renderTemp(d){tempState=d;
 $('tempinfo').textContent='Your addresses: '+d.emails.length+' · Instant Check: '+(d.instant_check?'ON':'OFF (60s)');
 $('instantbtn').textContent=d.instant_check?'⚡ Instant Check: ON':'⚡ Instant Check: OFF (60s)';
 const em=$('tempemails');em.innerHTML=d.emails.length?'':'<p class="small">No emails yet.</p>';
 d.emails.forEach(m=>{const x=el('div','','item');x.append(el('div',m.email,'name'));
  const r=el('div','','row');r.append(btn('📋 Copy Email',()=>copyText(m.email),'ghost'),
   btn('🗑 Delete',()=>run(async()=>{if(!confirm('Delete '+m.email+'?'))return;
    renderTemp(await post('/api/temp/delete-email',{id:m.id}));msg('Deleted.',true);}),'danger'));
  x.append(r);em.append(x);});
 renderMail(d);
 const ac=$('tempaccounts');ac.innerHTML='';
 d.accounts.forEach(a=>{const x=el('div','','item');
  x.append(el('div',(a.is_current?'✅ ':'')+a.name+' · '+a.email_count+' email(s)','name'));
  const r=el('div','','row');
  r.append(btn('Switch',()=>run(async()=>{renderTemp(await post('/api/temp/account',{action:'switch',id:a.id}));msg('Switched.',true);}),'ghost'),
   btn('✏️ Rename',()=>run(async()=>{const n=prompt('New name',a.name);if(!n)return;
    renderTemp(await post('/api/temp/account',{action:'rename',id:a.id,name:n}));}),'ghost'),
   btn('🗑 Delete',()=>run(async()=>{if(!confirm('Delete '+a.name+'?'))return;
    renderTemp(await post('/api/temp/account',{action:'delete',id:a.id}));}),'danger'));
  x.append(r);ac.append(x);});}
function renderMail(d){
 const ib=$('tempinbox');ib.innerHTML=d.inbox.length?'':'<p class="small">No mail yet.</p>';
 d.inbox.forEach(m=>ib.append(mailItem(m,true)));
 const h=$('temphistory');h.innerHTML=d.history.length?'':'<p class="small">No OTP yet.</p>';
 d.history.forEach(m=>h.append(mailItem(m,false)));
 lastMailJson=JSON.stringify([d.inbox,d.history,d.instant_check]);}
async function loadTemp(){renderTemp(await api('/api/temp'));}
/* 1s light poll while the Temporary Email tab is open: a code
   shows in the app within ~1s of the bot getting it (the old
   5s full-tab refresh made app codes feel late). Only the
   mail sections re-render, and only when they changed. */
async function pollTemp(){
 if(tempPolling||document.hidden||$('tab-temp').classList.contains('hidden'))return;
 tempPolling=true;
 try{const d=await api('/api/temp/poll');
  if(JSON.stringify([d.inbox,d.history,d.instant_check])!==lastMailJson){
   renderMail(d);
   if(tempState){tempState.instant_check=d.instant_check;
    $('tempinfo').textContent='Your addresses: '+tempState.emails.length+' · Instant Check: '+(d.instant_check?'ON':'OFF (60s)');
    $('instantbtn').textContent=d.instant_check?'⚡ Instant Check: ON':'⚡ Instant Check: OFF (60s)';}}
 }catch(e){}finally{tempPolling=false;}}
/* Domain list loads lazily on first Custom Email use: fetching
   it on tab open held the temp-mail lock (a Kuku round trip)
   in front of the 1s OTP poll. */
async function loadDomains(){if(domainsLoaded)return;domainsLoaded=true;
 try{const d=await api('/api/temp/domains');
  d.domains.forEach(x=>{const o=el('option','@'+x);o.value=x;$('customdomain').append(o);});
 }catch(e){domainsLoaded=false;}}
$('customname').onfocus=()=>run(loadDomains);
$('customdomain').onfocus=()=>run(loadDomains);
$('tempnew').onclick=()=>run(async()=>{const d=await post('/api/temp/new');renderTemp(d);copyText(d.email);});
$('temprefresh').onclick=()=>run(async()=>{const d=await post('/api/temp/refresh');renderTemp(d);msg(d.message,true);});
$('custombtn').onclick=()=>run(async()=>{
 if(!$('customdomain').value){await loadDomains();msg('Pick a domain, then tap Create again.',true);return;}
 const d=await post('/api/temp/custom',
 {name:$('customname').value,domain:$('customdomain').value});renderTemp(d);copyText(d.email);});
$('instantbtn').onclick=()=>run(async()=>{const on=!(tempState&&tempState.instant_check);
 if(!on&&!confirm('Turn OFF Instant Check? Codes may arrive late (60s).'))return;
 renderTemp(await post('/api/temp/instant',{on:on}));msg(on?'Instant Check ON':'Instant Check OFF',true);});
$('temploginbtn').onclick=()=>run(async()=>{const d=await api('/api/temp/login');renderTemp(d);
 const box=$('templogin');box.innerHTML='';
 if(!d.login_id){box.textContent=d.message||'No account.';return;}
 box.append(el('div','ID: '+d.login_id,'name'),el('div','Password: '+d.password,'name'),
  el('p','Keep them secret — anyone with them can read all your temporary email.','small'));
 const r=el('div','','row');r.append(btn('📋 Copy ID',()=>copyText(d.login_id),'ghost'),
  btn('📋 Copy Password',()=>copyText(d.password),'ghost'));box.append(r);});
$('tempacctnew').onclick=()=>run(async()=>{const d=await post('/api/temp/account/create');
 renderTemp(d);msg(d.message,true);});
/* Gmail + Dot */
function renderGmail(d){const list=$('gmaillist');list.innerHTML='';
 list.append(el('p','Connected Gmails ('+d.gmails.length+'/'+d.limit+')','small'));
 d.gmails.forEach(g=>{const x=el('div','','item');
  x.append(el('div',g.email+(g.paused?' — ⏸ paused':' — ✅ connected'),'name'));
  const r=el('div','','row');
  r.append(btn('🔄 Reconnect',()=>{$('gmailaddr').value=g.email;$('gmailpass').focus();},'ghost'),
   btn('🗑 Remove Gmail',()=>run(async()=>{if(!confirm('Remove '+g.email+'?'))return;
    renderGmail(await post('/api/gmail/remove',{id:g.id}));msg('Removed.',true);}),'danger'));
  x.append(r);list.append(x);});
 const od=$('dotoriginals');od.innerHTML='';
 d.dot_originals.forEach(o=>{const x=el('div','','item');
  x.append(el('div',o.email,'name'),el('div',o.total+' created · '+o.used+' Used · '+o.unused+' Unused','small'));
  x.append(btn('Open',()=>run(()=>loadDot(o.id,0)),'ghost'));od.append(x);});}
async function loadGmail(){renderGmail(await api('/api/gmail'));}
$('gmailconnect').onclick=()=>run(async()=>{const d=await post('/api/gmail/connect',
 {email:$('gmailaddr').value,app_password:$('gmailpass').value});
 $('gmailpass').value='';renderGmail(d);msg(d.message,true);});
$('dotcreate').onclick=()=>run(async()=>{const d=await post('/api/dot/create',{email:$('dotaddr').value});
 renderGmail(d);renderDot(d);msg(d.message,true);});
async function loadDot(id,page){renderDot(await api('/api/dot?original_id='+id+'&page='+(page||0)));}
function renderDot(d){const box=$('dotbox');box.innerHTML='';
 box.append(el('h3',d.original.email),
  el('p','✅ Used '+d.used_total+' · 🆕 Unused '+d.unused_total+' · 📥 Inbox '+d.inbox_total,'small'));
 box.append(el('b','🆕 Unused'));
 d.unused.forEach((v,i)=>{const x=el('div','','item');x.append(el('div',v.email,'name'));
  x.append(btn('📋 Copy '+(i+1),()=>run(async()=>{const r=await post('/api/dot/action',{action:'copy',id:v.id});
   await copyText(r.email);renderDot(r);}),'ghost'));box.append(x);});
 box.append(el('b','✅ Used'));
 d.used.forEach(v=>{const x=el('div','','item');x.append(el('div',v.email,'name'));
  const r=el('div','','row');r.append(btn('📋 Copy',()=>copyText(v.email),'ghost'),
   btn('↩️ Unused',()=>run(async()=>renderDot(await post('/api/dot/action',{action:'unused',id:v.id}))),'ghost'));
  x.append(r);box.append(x);});
 box.append(el('b','📥 Inbox'));
 d.inbox.forEach(m=>{const x=el('div','','item');
  x.append(el('div',m.subject||'','name'),el('div','To: '+m.recipient,'small'));
  const c=el('div','🔑 '+m.code,'code');c.onclick=()=>copyText(m.code,'OTP');x.append(c);box.append(x);});
 const nav=el('div','','row');
 if(d.page>0)nav.append(btn('⬅️ Prev',()=>run(()=>loadDot(d.original.id,d.page-1)),'ghost'));
 nav.append(btn('Next ➡️',()=>run(()=>loadDot(d.original.id,d.page+1)),'ghost'),
  btn('➕ Create Another 100',()=>run(async()=>{const r=await post('/api/dot/action',
   {action:'more',original_id:d.original.id});renderDot(r);msg(r.message,true);}),'ghost'));
 box.append(nav);}
/* Combined */
async function loadCombined(){if(combinedLoading)return;combinedLoading=true;
 try{const d=await api('/api/combined'),list=$('combinedlist');list.innerHTML='';
 combinedRemaining=30;
 d.projects.forEach(p=>p.entries.forEach(e=>{if(e.remaining)combinedRemaining=Math.min(combinedRemaining,e.remaining);}));
 if(!d.projects.length)list.append(el('p','No account in Combined ACC yet.','small'));
 d.projects.forEach(p=>{const x=el('div','','item');
  x.append(el('div','📁 '+p.project,'name'),
   el('div',p.emails+' emails · '+p.authenticators+' Authenticators','small'));
  p.entries.forEach(e=>{x.append(el('div','📧 '+e.email,'name'));
   if(e.code){const c=el('div','🔐 '+e.code,'code');c.onclick=()=>copyText(e.code,'OTP');x.append(c);}
   const r=el('div','','row');r.append(btn('📋 Email',()=>copyText(e.email),'ghost'));
   if(e.code)r.append(btn('📋 Code',()=>copyText(e.code),'ghost'));x.append(r);});
  list.append(x);});}finally{combinedLoading=false;}}
/* Install + start */
window.addEventListener('beforeinstallprompt',e=>{e.preventDefault();installEvent=e;});
$('install').onclick=async()=>{if(installEvent){installEvent.prompt();await installEvent.userChoice;installEvent=null;}
 else msg('Browser menu → Install app / Add to Home screen.',true);};
if('serviceWorker' in navigator)navigator.serviceWorker.register('/sw.js').catch(()=>{});
$('logout').onclick=()=>run(async()=>{await post('/api/logout');location.reload();});
(async()=>{try{const me=await api('/api/me');
 $('who').textContent=me.name||('@'+me.username)||('User '+me.user_id);
 $('app').classList.remove('hidden');$('bottomnav').classList.remove('hidden');
 await loadAuth();$('remain').textContent=remaining;
 setInterval(()=>{pollTemp();pollInbox();
  if(!document.hidden&&!$('tab-combined').classList.contains('hidden')){
   combinedRemaining--;if(combinedRemaining<=0)run(loadCombined);}},1000);
}catch(e){$('login').classList.remove('hidden');}})();
</script></body></html>
"""


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

async def on_error(update: object,
                   context: ContextTypes.DEFAULT_TYPE) -> None:
    """Global error handler: log the traceback and tell the user
    briefly, so a handler crash never looks like silent ignoring
    (the tap message auto-deletes, hiding the failure)."""
    log.exception("Unhandled error while processing update",
                  exc_info=context.error)
    if getattr(update, "effective_message", None):
        try:
            await send_reply(
                update, context,
                "⚠️ Something went wrong. Please try again.")
        except Exception:
            log.warning("Could not send error reply", exc_info=True)


def build_application() -> Application:
    # concurrent_updates: a slow handler (photo download/decode) must
    # not queue up everyone else's messages behind it.
    app = (Application.builder().token(BOT_TOKEN)
           .concurrent_updates(True)
           # Roomy pool: menu sends/edits, background deletes and
           # OTP notifications must not queue behind each other
           # waiting for a free HTTP connection.
           .connection_pool_size(64).pool_timeout(5.0)
           .post_init(post_init)
           .post_shutdown(post_shutdown).build())
    app.bot_data["state"] = init_state()
    app.add_error_handler(on_error)

    app.add_handler(TypeHandler(Update, track_user), group=-1)

    app.add_handler(CommandHandler("start", delete_trigger_after(cmd_start)))
    app.add_handler(CommandHandler("help", delete_trigger_after(cmd_help)))
    app.add_handler(CommandHandler("accounts", delete_trigger_after(cmd_accounts)))
    app.add_handler(CommandHandler("otp", delete_trigger_after(cmd_otp)))
    app.add_handler(CommandHandler("rename", delete_trigger_after(cmd_rename)))
    app.add_handler(CommandHandler("search", delete_trigger_after(cmd_search)))
    app.add_handler(CommandHandler("export", delete_trigger_after(cmd_export)))
    app.add_handler(CommandHandler("delete", delete_trigger_after(cmd_delete)))
    app.add_handler(CommandHandler("deleteall", delete_trigger_after(cmd_deleteall)))
    app.add_handler(CommandHandler("gmail", delete_trigger_after(cmd_gmail)))
    app.add_handler(CommandHandler(
        "combinedacc", delete_trigger_after(cmd_combine)))
    # Pre-rename command name, kept working.
    app.add_handler(CommandHandler(
        "combine", delete_trigger_after(cmd_combine)))
    app.add_handler(CommandHandler("tempemail", delete_trigger_after(cmd_tempemail)))
    app.add_handler(CommandHandler("tempmail", delete_trigger_after(cmd_tempemail)))
    app.add_handler(CommandHandler("backup", delete_trigger_after(cmd_backup)))
    app.add_handler(CommandHandler("about", delete_trigger_after(cmd_about)))
    # Owner-only admin commands: deliberately NOT in the public
    # command menu (BOT_COMMANDS) below.
    app.add_handler(CommandHandler("stats", delete_trigger_after(cmd_stats)))
    app.add_handler(CommandHandler("users", delete_trigger_after(cmd_users)))
    app.add_handler(CommandHandler("broadcast", delete_trigger_after(cmd_broadcast)))
    app.add_handler(CommandHandler("setvideo", delete_trigger_after(cmd_setvideo)))
    app.add_handler(CommandHandler("setwelcome", delete_trigger_after(cmd_setwelcome)))
    app.add_handler(CommandHandler("genpass", delete_trigger_after(cmd_genpass)))
    app.add_handler(CommandHandler("resetpass", delete_trigger_after(cmd_resetpass)))

    app.add_handler(ConversationHandler(
        entry_points=[CommandHandler("restore", delete_trigger_after(cmd_restore))],
        states={
            RESTORE_FILE: [MessageHandler(filters.Document.ALL, restore_file)],
        },
        fallbacks=[CommandHandler("cancel", delete_trigger_after(cmd_cancel))],
    ))

    # Global /cancel after the /restore conversation so cancelling a
    # restore still ends that conversation; otherwise it clears any
    # pending rename/search/broadcast prompt.
    app.add_handler(CommandHandler("cancel", delete_trigger_after(cmd_cancel)))

    app.add_handler(CallbackQueryHandler(on_menu_button, pattern=r"^menu:"))
    app.add_handler(CallbackQueryHandler(on_howto_button, pattern=r"^howto:"))
    app.add_handler(CallbackQueryHandler(on_gmail_button, pattern=r"^gmail:"))
    app.add_handler(CallbackQueryHandler(on_dot_button, pattern=r"^dot:"))
    app.add_handler(CallbackQueryHandler(
        on_combine_button, pattern=r"^combine:"))
    app.add_handler(CallbackQueryHandler(on_temp_button, pattern=r"^temp:"))
    app.add_handler(CallbackQueryHandler(on_otp_button, pattern=r"^otp:"))
    app.add_handler(CallbackQueryHandler(on_rename_button, pattern=r"^ren:"))
    app.add_handler(CallbackQueryHandler(on_export_all_button, pattern=r"^expall$"))
    app.add_handler(CallbackQueryHandler(on_export_button, pattern=r"^exp:"))
    app.add_handler(CallbackQueryHandler(on_delete_button, pattern=r"^del:"))
    app.add_handler(CallbackQueryHandler(
        on_delete_confirm, pattern=r"^(delconfirm:|delcancel$)"))
    app.add_handler(CallbackQueryHandler(
        on_deleteall_confirm, pattern=r"^delall(confirm|cancel)$"))

    # Photo / image document of a QR code auto-adds too. (Registered
    # after the /restore conversation so backup files still go there;
    # on_photo ignores non-image documents.)
    # Owner tutorial video upload: video with /setvideo caption.
    app.add_handler(MessageHandler(
        filters.VIDEO & filters.CaptionRegex(r"^/setvideo\b"),
        delete_trigger_after(cmd_setvideo)))
    # Owner welcome photo upload: photo with /setwelcome caption.
    # Registered before the QR-photo handler below so the welcome
    # photo is never mistaken for a TOTP QR code.
    app.add_handler(MessageHandler(
        (filters.PHOTO | filters.Document.IMAGE)
        & filters.CaptionRegex(r"^/setwelcome\b"),
        delete_trigger_after(cmd_setwelcome)))
    app.add_handler(MessageHandler(
        filters.PHOTO | filters.Document.IMAGE, on_photo))
    # Backup .json after tapping Import (non-image documents).
    app.add_handler(MessageHandler(
        filters.Document.ALL, on_document))

    # Persistent reply-keyboard menu buttons.
    app.add_handler(MessageHandler(
        filters.TEXT & filters.Regex(
            "^(" + "|".join(
                re.escape(label) for label in MAIN_KEYBOARD_LABELS)
            + ")$"),
        on_main_keyboard))

    # Unknown commands: no reply, just delete the user's message.
    app.add_handler(MessageHandler(
        filters.COMMAND, delete_trigger_after(on_unknown_command)))

    # Any other plain text: a secret key auto-adds; anything else gets a hint.
    # Registered last so commands and the /restore conversation win.
    app.add_handler(MessageHandler(
        filters.TEXT & ~filters.COMMAND, on_plain_text))
    return app


BOT_COMMANDS = [
    BotCommand("start", "Start / help"),
    BotCommand("accounts", "Your accounts with current codes"),
    BotCommand("otp", "Show codes (or /otp [name])"),
    BotCommand("rename", "Rename an account"),
    BotCommand("search", "Search accounts by name"),
    BotCommand("export", "Export an account QR code"),
    BotCommand("delete", "Delete an account"),
    BotCommand("deleteall", "Delete all your accounts"),
    BotCommand("gmail", "Forward Gmail verification codes here"),
    BotCommand("combinedacc", "Combined ACC: email + Authenticator by Project"),
    BotCommand("tempemail", "Temporary disposable emails"),
    BotCommand("backup", "Download encrypted backup"),
    BotCommand("restore", "Restore from a backup file"),
    BotCommand("about", "About this bot"),
    BotCommand("help", "Show help"),
]


async def post_init(app: Application) -> None:
    app.bot_data["state"].app = app
    # Gmail IDLE first, before any awaited network call, so already-
    # connected accounts start listening immediately at startup.
    for _ in range(4):  # pre-warm IMAP threads
        GMAIL_EXECUTOR.submit(lambda: None)
    app.bot_data["gmail_task"] = asyncio.create_task(gmail_poller(app))
    app.bot_data["temp_task"] = asyncio.create_task(temp_mail_poller(app))
    app.bot_data["dot_task"] = asyncio.create_task(dot_otp_revert_poller(app))
    try:
        await app.bot.set_my_commands(BOT_COMMANDS)
    except TelegramError:
        log.warning("Could not set command menu", exc_info=True)
    # Website in the same process/event loop as polling.
    app.bot_data["web_runner"] = await start_web_server(app.bot_data["state"])


async def post_shutdown(app: Application) -> None:
    for key in ("gmail_task", "temp_task", "dot_task"):
        task = app.bot_data.pop(key, None)
        if task is not None:
            task.cancel()
    runner = app.bot_data.pop("web_runner", None)
    if runner is not None:
        await runner.cleanup()
    await KUKU_CLIENT.close()


def _ensure_event_loop() -> asyncio.AbstractEventLoop:
    """Return a usable event loop for the main thread, creating one
    if needed. Python 3.14 no longer creates a loop implicitly, and
    python-telegram-bot's run_polling() calls
    asyncio.get_event_loop(), which raises RuntimeError ("There is
    no current event loop in thread 'MainThread'") on hosts that
    run Python 3.14 (e.g. Render). Creating + setting the loop here,
    before build_application()/run_polling(), fixes startup there
    and is a no-op on older Pythons that already have a loop."""
    try:
        loop = asyncio.get_event_loop()
    except RuntimeError:
        loop = None
    if loop is None or loop.is_closed():
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
    return loop


def main() -> None:
    _ensure_event_loop()
    missing = [
        name for name, value in (
            ("BOT_TOKEN", BOT_TOKEN),
            ("ENCRYPTION_KEY", ENCRYPTION_KEY),
        ) if not value
    ]
    if missing:
        log.error("Missing required environment variables: %s", ", ".join(missing))
        sys.exit(1)
    if OWNER_ID_RAW and OWNER_ID is None:
        log.error("OWNER_ID must be a number (a Telegram user ID), or unset.")
        sys.exit(1)
    if len(ENCRYPTION_KEY) < 16:
        log.error(
            "ENCRYPTION_KEY is too short; use a long random string "
            "(16+ characters) and never change it afterwards."
        )
        sys.exit(1)

    app = build_application()
    log.info("Bot starting (multi-user, open to everyone, always ready).")
    app.run_polling(allowed_updates=Update.ALL_TYPES)


if __name__ == "__main__":
    main()
