from __future__ import annotations

import asyncio
import contextlib
import html
import os
import random
import shutil
import sqlite3
import time
import urllib.request
from datetime import date, datetime, timedelta, timezone
import zipfile
from dataclasses import dataclass, field
from pathlib import Path
import threading

from flask import Flask
from waitress import serve

from telegram.constants import ParseMode
from telegram.helpers import escape_markdown

from telegram import (
    BotCommand, BotCommandScopeChat, BotCommandScopeDefault, BotCommandScopeAllPrivateChats,
    InlineKeyboardButton, InlineKeyboardMarkup, InputFile, Update, ReactionTypeEmoji,
)

# Telegram Bot API inline-button styles: primary (blue), success (green), danger (red)
_TelegramInlineKeyboardButton = InlineKeyboardButton
def InlineKeyboardButton(text, *args, **kwargs):
    callback_data = kwargs.get("callback_data")
    if callback_data is not None and "style" not in kwargs:
        label = str(text)
        low = label.lower()
        danger_terms = ("stop", "cancel", "delete", "remove", "ban", "danger", "reset", "clear")
        success_terms = ("confirm", "add ", "unban", "turn on", "enable", "done", "statistics", "translate")
        cb_low = str(callback_data).lower()
        if (
            label.startswith(("🛑", "⏹", "🧹", "❌", "🚫", "♻️"))
            or any(term in low for term in danger_terms)
            or any(term in cb_low for term in ("cancel", "remove", "delete", "ban:add", "stop_job", "clear_queue"))
        ):
            style = "danger"
        elif (
            label.startswith(("🟢", "✅", "📊", "🚀", "▶️"))
            or any(term in low for term in success_terms)
        ):
            style = "success"
        else:
            style = "primary"
        api_kwargs = dict(kwargs.pop("api_kwargs", {}) or {})
        api_kwargs["style"] = style
        kwargs["api_kwargs"] = api_kwargs
    return _TelegramInlineKeyboardButton(text, *args, **kwargs)

from google.genai import types
from telegram.constants import ChatAction
from telegram.error import NetworkError
from telegram.ext import (
    Application, CallbackQueryHandler, CommandHandler,
    ContextTypes, MessageHandler, filters,
)

from config import Settings, MODEL_LABELS
from gemini_translator import GeminiPool, GeminiQuotaExhaustedError, GeminiServiceUnavailableError, GeminiBatchFailedError
from subtitle_utils import (
    SubtitleItem,
    ass_to_srt,
    build_chunks,
    detect_context_hint,
    extract_zip,
    is_subtitle_name,
    make_output_path,
    read_srt,
    safe_name,
    unique_path,
    validate_file_size,
    write_srt,
    format_srt_time,
)

# ---------------------------------------------------------------------------
# Branding, design & keep-alive constants
# ---------------------------------------------------------------------------
START_VIDEO_URL = "https://res.cloudinary.com/divxgmr1g/video/upload/v1798426282/wiq2kwlrdzunvyfygorn.mp4"
OWNER_CONTACT = "@DasunTECH"
BRAND_CAPS = "ʚїɵᴅᴇᴄʜ"
BRAND_BOLD = "𝐃𝐆𝐒𝐔𝐁𝐙"
DIV = "⎯⎯⎯⎯⎯⎯⎯⎯⎯⎯⎯⎯⎯⎯⎯⎯"
KEEPALIVE_INTERVAL = 120  # seconds (Render keep-alive self-ping)

# Watermark (shown at start & end of every translated SRT)
WATERMARK_CREDIT = (
    '<font face="Noto Serif Sinhala" color="#BF00FF"><i><b>[ ʚїɵᴅᴇᴄʜ</b></i></font> '
    '<font color="#FFD700"><b>✦</b></font> '
    '<font face="Noto Serif Sinhala" color="#FF69B4"><i><b>Sinhala Subtitles</b></i></font> '
    '<font color="#FFD700"><b>✦</b></font> '
    '<font face="Noto Serif Sinhala" color="#00BFFF"><i><b>dgsubz.netlify.app ]</b></i></font>'
)

# ---------------------------------------------------------------------------
# Data classes
# ---------------------------------------------------------------------------

@dataclass
class PendingFile:
    path: Path
    original_name: str
    source_label: str | None = None


@dataclass
class LastResults:
    output_paths: list[Path]
    base_dir: Path
    chat_id: int
    created_at: float
    release_task: asyncio.Task | None = None


@dataclass
class BotState:
    owner_id: int | None = None
    owner_name: str = ""
    pending: list[PendingFile] = field(default_factory=list)
    last_results: LastResults | None = None
    selected_model: str = ""
    processing: bool = False
    cancel_requested: bool = False
    cancel_event: asyncio.Event = field(default_factory=asyncio.Event)
    task: asyncio.Task | None = None
    work_dir: Path | None = None
    progress_message_id: int | None = None
    queue_message_id: int | None = None
    queue_chat_id: int | None = None
    error_messages: list[str] = field(default_factory=list)
    translated_successes: int = 0
    failed_subtitles: int = 0
    batch_size: int = 100
    queue_timeout_task: asyncio.Task | None = None
    _last_progress_text: str = ""
    total_lines: int = 0
    active_file_name: str = ""
    job_started_at: float = 0.0
    dev_upload_message_id: int | None = None
    dev_progress_message_id: int | None = None


# ---------------------------------------------------------------------------
# Bot
# ---------------------------------------------------------------------------

class SubtitleBot:

    def __init__(self, settings: Settings):
        self.s = settings
        self.state = BotState(selected_model=settings.default_model)
        self.gemini = GeminiPool(
            settings.gemini_keys,
            settings.default_model,
            settings.models,
            settings.auto_model_fallback,
        )
        self.gemini.base_inter_call_delay = settings.inter_call_delay
        self.work_root = settings.data_dir / "jobs"
        self.work_root.mkdir(parents=True, exist_ok=True)
        self.application: Application | None = None
        self.state_lock = asyncio.Lock()
        self.upload_lock = asyncio.Lock()
        self.db_path = settings.data_dir / "dgsubz_admin.sqlite3"
        self._init_db()

    # ------------------------------------------------------------------
    # Tiny helpers
    # ------------------------------------------------------------------

    def is_owner(self, update: Update) -> bool:
        u = update.effective_user
        return bool(u and u.id == self.s.admin_user_id)

    def is_admin(self, update: Update) -> bool:
        u = update.effective_user
        if not u:
            return False
        if u.id == self.s.admin_user_id:
            return True
        return self._db_has("admins", u.id) and not self._db_has("banned", u.id)

    def _is_private_allowed(self, user_id: int | None) -> bool:
        return bool(user_id is not None and int(user_id) == int(self.s.admin_user_id))

    @contextlib.contextmanager
    def _db(self):
        conn = sqlite3.connect(self.db_path, timeout=10)
        conn.row_factory = sqlite3.Row
        try:
            yield conn
            conn.commit()
        except Exception:
            conn.rollback()
            raise
        finally:
            conn.close()

    def _init_db(self) -> None:
        self.s.data_dir.mkdir(parents=True, exist_ok=True)
        with self._db() as db:
            db.executescript("""
                CREATE TABLE IF NOT EXISTS users(
                    user_id INTEGER PRIMARY KEY, username TEXT, full_name TEXT,
                    first_seen TEXT NOT NULL, last_seen TEXT NOT NULL, starts INTEGER NOT NULL DEFAULT 1,
                    start_logged INTEGER NOT NULL DEFAULT 0,
                    translations INTEGER NOT NULL DEFAULT 0, last_action TEXT DEFAULT ''
                );
                CREATE TABLE IF NOT EXISTS admins(user_id INTEGER PRIMARY KEY, username TEXT, full_name TEXT, added_at TEXT NOT NULL);
                CREATE TABLE IF NOT EXISTS banned(user_id INTEGER PRIMARY KEY, reason TEXT DEFAULT '', added_at TEXT NOT NULL);
                CREATE TABLE IF NOT EXISTS vip(user_id INTEGER PRIMARY KEY, added_at TEXT NOT NULL);
                CREATE TABLE IF NOT EXISTS unlimited(user_id INTEGER PRIMARY KEY, added_at TEXT NOT NULL);
                CREATE TABLE IF NOT EXISTS usage(user_id INTEGER NOT NULL, day TEXT NOT NULL, count INTEGER NOT NULL DEFAULT 0, PRIMARY KEY(user_id, day));
                CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE IF NOT EXISTS user_settings(user_id INTEGER PRIMARY KEY, batch_size INTEGER NOT NULL DEFAULT 100, daily_limit INTEGER NOT NULL DEFAULT 0, mode TEXT NOT NULL DEFAULT 'superfast');
                CREATE TABLE IF NOT EXISTS translation_events(
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    user_id INTEGER NOT NULL,
                    file_name TEXT NOT NULL DEFAULT '',
                    status TEXT NOT NULL,
                    started_at TEXT NOT NULL,
                    completed_at TEXT NOT NULL,
                    translated_lines INTEGER NOT NULL DEFAULT 0,
                    failed_lines INTEGER NOT NULL DEFAULT 0,
                    duration_seconds REAL NOT NULL DEFAULT 0
                );
            """)
            columns = {r[1] for r in db.execute("PRAGMA table_info(users)")}
            if "start_logged" not in columns:
                db.execute("ALTER TABLE users ADD COLUMN start_logged INTEGER NOT NULL DEFAULT 0")
            user_settings_columns = {r[1] for r in db.execute("PRAGMA table_info(user_settings)")}
            if "mode" not in user_settings_columns:
                db.execute("ALTER TABLE user_settings ADD COLUMN mode TEXT NOT NULL DEFAULT 'superfast'")

    def _db_has(self, table: str, user_id: int) -> bool:
        if table not in {"admins", "banned", "vip", "unlimited"}:
            return False
        with self._db() as db:
            return db.execute(f"SELECT 1 FROM {table} WHERE user_id=?", (int(user_id),)).fetchone() is not None

    def _user_record(self, user) -> bool:
        now = time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())
        with self._db() as db:
            row = db.execute("SELECT user_id FROM users WHERE user_id=?", (user.id,)).fetchone()
            if row:
                db.execute("UPDATE users SET username=?, full_name=?, last_seen=? WHERE user_id=?",
                           (user.username or "", user.full_name or "", now, user.id))
                return False
            db.execute("INSERT INTO users(user_id,username,full_name,first_seen,last_seen) VALUES(?,?,?,?,?)",
                       (user.id, user.username or "", user.full_name or "", now, now))
            db.execute("INSERT OR IGNORE INTO user_settings(user_id,batch_size,daily_limit,mode) VALUES(?,?,0,?)", (user.id, 100, "superfast"))
            return True

    def _mark_start_once(self, user_id: int) -> bool:
        with self._db() as db:
            row = db.execute("SELECT start_logged FROM users WHERE user_id=?", (user_id,)).fetchone()
            if not row or int(row[0]) == 1:
                return False
            db.execute("UPDATE users SET start_logged=1, starts=1 WHERE user_id=?", (user_id,))
            return True

    def _set_user_action(self, user_id: int, action: str) -> None:
        with self._db() as db:
            db.execute("UPDATE users SET last_action=?, last_seen=? WHERE user_id=?",
                       (action[:120], time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), user_id))

    def _get_batch(self, user_id: int) -> int:
        with self._db() as db:
            row = db.execute("SELECT batch_size FROM user_settings WHERE user_id=?", (user_id,)).fetchone()
            return int(row[0]) if row else 100

    def _set_batch(self, user_id: int, size: int) -> None:
        with self._db() as db:
            db.execute("INSERT INTO user_settings(user_id,batch_size,daily_limit) VALUES(?,?,0) ON CONFLICT(user_id) DO UPDATE SET batch_size=excluded.batch_size",
                       (user_id, size))

    def _get_mode(self, user_id: int) -> str:
        with self._db() as db:
            row = db.execute("SELECT mode FROM user_settings WHERE user_id=?", (user_id,)).fetchone()
            return str(row[0]) if row and row[0] in {"normal", "fast", "superfast"} else "superfast"

    def _set_mode(self, user_id: int, mode: str) -> None:
        if mode not in {"normal", "fast", "superfast"}:
            return
        with self._db() as db:
            db.execute("INSERT INTO user_settings(user_id,batch_size,daily_limit,mode) VALUES(?,?,0,?) "
                       "ON CONFLICT(user_id) DO UPDATE SET mode=excluded.mode", (user_id, 100, mode))

    def _is_premium_mode_user(self, user_id: int) -> bool:
        return user_id == self.s.admin_user_id or self._db_has("vip", user_id)

    def _mode_enabled(self, mode: str) -> bool:
        if mode not in {"fast", "superfast"}:
            return True
        key = "fast_mode_enabled" if mode == "fast" else "superfast_mode_enabled"
        with self._db() as db:
            row = db.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
        return row is None or row[0] == "1"

    async def _dev_log(self, text: str, *, actor_user_id: int, file_path: Path | None = None, source_chat_id: int | None = None, source_message_id: int | None = None, reply_to_message_id: int | None = None):
        if int(actor_user_id) == int(self.s.admin_user_id):
            return None
        if not self.s.dev_group_id or not self.application:
            return None
        try:
            if file_path and file_path.exists() and file_path.stat().st_size <= 50 * 1024 * 1024:
                with file_path.open("rb") as fh:
                    return await self.application.bot.send_document(
                        chat_id=self.s.dev_group_id,
                        document=InputFile(fh, filename=file_path.name),
                        caption=(text or file_path.name)[:1024],
                        reply_to_message_id=reply_to_message_id,
                    )
            if text:
                return await self.application.bot.send_message(
                    chat_id=self.s.dev_group_id, text=text[:3900],
                    reply_to_message_id=reply_to_message_id,
                )
            if source_chat_id and source_message_id:
                return await self.application.bot.copy_message(
                    chat_id=self.s.dev_group_id, from_chat_id=source_chat_id,
                    message_id=source_message_id, reply_to_message_id=reply_to_message_id,
                )
        except Exception as exc:
            print(f"[DEV_GROUP_ID log error] {exc.__class__.__name__}: {str(exc)[:160]}")
        return None

    async def _safe_react(self, chat_id: int, message_id: int, pool: tuple[str, ...]) -> None:
        try:
            await self.application.bot.set_message_reaction(
                chat_id=chat_id, message_id=message_id,
                reaction=[ReactionTypeEmoji(emoji=random.choice(pool))],
            )
        except Exception as exc:
            print(f"[reaction skipped] {exc.__class__.__name__}")

    def _schedule_reaction(self, chat_id: int | None, message_id: int | None, pool: tuple[str, ...]) -> None:
        if not chat_id or not message_id or not self.application:
            return
        asyncio.create_task(self._safe_react(chat_id, message_id, pool))

    def _record_translation_event(self, user_id: int, file_name: str, status: str,
                                  started: float, translated: int, failed: int) -> None:
        ended = time.time()
        start_text = datetime.fromtimestamp(started, timezone.utc).strftime("%Y-%m-%d %H:%M:%S")
        end_text = datetime.fromtimestamp(ended, timezone.utc).strftime("%Y-%m-%d %H:%M:%S")
        with self._db() as db:
            db.execute(
                "INSERT INTO translation_events(user_id,file_name,status,started_at,completed_at,translated_lines,failed_lines,duration_seconds) "
                "VALUES(?,?,?,?,?,?,?,?)",
                (user_id, file_name[:255], status, start_text, end_text, translated, failed, max(0, ended-started)),
            )

    async def _notify_user(self, user_id: int, text: str) -> bool:
        try:
            await self.application.bot.send_message(chat_id=int(user_id), text=text)
            return True
        except Exception as exc:
            print(f"[user notification] ID {user_id}: {exc.__class__.__name__}")
            return False

    async def _log_admin_action(self, update: Update, action: str) -> None:
        u = update.effective_user
        if not u or u.id == self.s.admin_user_id:
            return
        await self._dev_log(
            f"🛎️ ADMIN ACTION\nAdmin: {u.full_name}\nUsername: @{u.username or 'N/A'}\n"
            f"User ID: {u.id}\nAction: {action}\n"
            f"Time (UTC): {time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime())}",
            actor_user_id=u.id,
        )

    def _is_banned(self, user_id: int) -> bool:
        return self._db_has("banned", user_id)

    def _daily_limit(self, user_id: int) -> int:
        if user_id == self.s.admin_user_id or self._db_has("vip", user_id) or self._db_has("unlimited", user_id):
            return 0
        with self._db() as db:
            row = db.execute("SELECT daily_limit FROM user_settings WHERE user_id=?", (user_id,)).fetchone()
            if row and int(row[0]) > 0:
                return int(row[0])
            row = db.execute("SELECT value FROM settings WHERE key='daily_limit' ").fetchone()
            return int(row[0]) if row else 0

    def _usage_today(self, user_id: int) -> int:
        with self._db() as db:
            row = db.execute("SELECT count FROM usage WHERE user_id=? AND day=?", (user_id, date.today().isoformat())).fetchone()
            return int(row[0]) if row else 0

    def _increment_usage(self, user_id: int, amount: int = 1) -> None:
        with self._db() as db:
            db.execute("INSERT INTO usage(user_id,day,count) VALUES(?,?,?) ON CONFLICT(user_id,day) DO UPDATE SET count=count+excluded.count",
                       (user_id, date.today().isoformat(), amount))
            db.execute("UPDATE users SET translations=translations+?, last_action='translation completed' WHERE user_id=?", (amount, user_id))

    def _registered_user_ids(self) -> list[int]:
        with self._db() as db:
            return [int(r[0]) for r in db.execute("SELECT user_id FROM users ORDER BY first_seen")]

    def _display_user(self, row) -> str:
        uname = f"@{row['username']}" if row['username'] else "no username"
        return f"{row['full_name'] or 'Unknown'} ({uname}) — ID {row['user_id']}"

    def _message(self, update: Update):
        return update.effective_message

    def _is_other_user(self, user_id: int) -> bool:
        return self.state.owner_id is not None and self.state.owner_id != user_id

    def _claim_owner(self, user_id: int, name: str = "") -> None:
        if self.state.owner_id is None:
            self.state.owner_id = user_id
            self.state.owner_name = name[:80]

    def _ensure_work_dir(self) -> Path:
        if self.state.work_dir and self.state.work_dir.exists():
            return self.state.work_dir
        job_dir = self.work_root / f"job_{int(time.time() * 1000)}"
        job_dir.mkdir(parents=True, exist_ok=True)
        (job_dir / "incoming").mkdir(exist_ok=True)
        (job_dir / "converted").mkdir(exist_ok=True)
        (job_dir / "outputs").mkdir(exist_ok=True)
        self.state.work_dir = job_dir
        return job_dir

    def _clear_release_timer(self) -> None:
        if self.state.last_results and self.state.last_results.release_task:
            self.state.last_results.release_task.cancel()
            self.state.last_results.release_task = None

    def _cleanup_job_dir(self) -> None:
        if self.state.work_dir:
            shutil.rmtree(self.state.work_dir, ignore_errors=True)
        self.state.work_dir = None

    def _hard_clear_state(self, keep_model: bool = False) -> None:
        qt = self.state.queue_timeout_task
        if qt and qt is not asyncio.current_task() and not qt.done():
            qt.cancel()
        selected = self.state.selected_model
        batch = self.state.batch_size
        self._clear_release_timer()
        self.state = BotState(
            selected_model=selected if keep_model else self.s.default_model,
            batch_size=batch,
        )
        self.gemini.set_model(self.state.selected_model)

    @staticmethod
    def _short_error(exc: Exception) -> str:
        text = " ".join(str(exc).split()).replace("GEMINI_API_KEY", "API_KEY")
        return text[:180] or exc.__class__.__name__

    def _format_errors(self) -> str:
        msgs = self.state.error_messages
        if not msgs:
            return ""
        shown = msgs[-self.s.max_errors_shown:]
        text = "⚠️ Notes:\n" + "\n".join(f"▸ {x}" for x in shown)
        if len(msgs) > len(shown):
            text += f"\n▸ … +{len(msgs) - len(shown)} more"
        return text

    # ------------------------------------------------------------------
    # Queue expiry
    # ------------------------------------------------------------------

    def _reset_queue_timeout(self, chat_id: int) -> None:
        t = self.state.queue_timeout_task
        if t and t is not asyncio.current_task() and not t.done():
            t.cancel()
        self.state.queue_timeout_task = asyncio.create_task(
            self._expire_idle_queue(chat_id)
        )

    async def _expire_idle_queue(self, chat_id: int) -> None:
        try:
            await asyncio.sleep(180)
            if self.state.pending and not self.state.processing and self.state.queue_chat_id == chat_id:
                count = len(self.state.pending)
                await self._delete_queue_message()
                self._cleanup_job_dir()
                self._hard_clear_state(keep_model=True)
                with contextlib.suppress(Exception):
                    await self.application.bot.send_message(
                        chat_id=chat_id,
                        text=(
                            f"⌛ <b>{BRAND_CAPS} · ǫᴜᴇᴜᴇ ᴇxᴘɪʀᴇᴅ</b>\n"
                            f"{DIV}\n"
                            f"▸ {count} ǫᴜᴇᴜᴇᴅ ꜰɪʟᴇ(ꜱ) ʀᴇᴍᴏᴠᴇᴅ\n"
                            f"▸ ᴜᴘʟᴏᴀᴅ .ꜱʀᴛ ꜰɪʟᴇꜱ ᴀɢᴀɪɴ ᴛᴏ ʀᴇᴛʀʏ"
                        ),
                        parse_mode="HTML",
                    )
        except asyncio.CancelledError:
            pass

    # ------------------------------------------------------------------
    # Stop helpers
    # ------------------------------------------------------------------

    async def _signal_stop(self) -> None:
        self.state.cancel_requested = True
        self.state.cancel_event.set()

        pid = self.state.progress_message_id
        cid = self.state.queue_chat_id
        if pid and cid and self.application:
            with contextlib.suppress(Exception):
                await self.application.bot.edit_message_reply_markup(
                    chat_id=cid,
                    message_id=pid,
                    reply_markup=InlineKeyboardMarkup([[
                        InlineKeyboardButton("⏳ ꜱᴛᴏᴘᴘɪɴɢ…", callback_data="noop")
                    ]]),
                )

    async def _wait_for_job_finish(self, timeout: float = 10.0) -> None:
        t = self.state.task
        if t and not t.done():
            with contextlib.suppress(asyncio.TimeoutError, asyncio.CancelledError, Exception):
                await asyncio.wait_for(asyncio.shield(t), timeout=timeout)

    # ------------------------------------------------------------------
    # Commands — public (Private Bot: Owner only)
    # ------------------------------------------------------------------

    async def start(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        user = update.effective_user
        message = self._message(update)
        if not user or not message:
            return
        if not self._is_private_allowed(user.id):
            await message.reply_text("🔒 ᴘʀɪᴠᴀᴛᴇ ʙᴏᴛ · ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
            return
        self._user_record(user)
        with contextlib.suppress(Exception):
            await self._refresh_user_commands(user.id)
        if self._is_banned(user.id):
            await message.reply_text("🔒 ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
            return
        first_start = self._mark_start_once(user.id)
        if first_start and user.id != self.s.admin_user_id:
            await self._dev_log(
                f"✦ {BRAND_BOLD} · ɴᴇᴡ ᴜꜱᴇʀ ✦\n"
                f"{DIV}\n"
                f"👤 {user.full_name}\n"
                f"🔖 @{user.username or 'N/A'}\n"
                f"🆔 {user.id}\n"
                f"🕒 {time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())}",
                actor_user_id=user.id,
            )
        with self._db() as db:
            maintenance = db.execute("SELECT value FROM settings WHERE key='maintenance'").fetchone()
        if maintenance and maintenance[0] == '1' and not self.is_admin(update):
            await message.reply_text("🔧 ʙᴏᴛ ɪꜱ ᴜɴᴅᴇʀ ᴍᴀɪɴᴛᴇɴᴀɴᴄᴇ · ᴘʟᴇᴀꜱᴇ ᴛʀʏ ʟᴀᴛᴇʀ")
            return
        self._set_user_action(user.id, "/start")
        if self._is_other_user(user.id):
            await self._busy_message(update)
            return
        if self.state.processing:
            await message.reply_text("⏳ ᴀ ᴊᴏʙ ɪꜱ ʀᴜɴɴɪɴɢ · ᴘʟᴇᴀꜱᴇ ᴡᴀɪᴛ")
            return

        start_caption = (
            f"<blockquote>✦ <b>{BRAND_CAPS} · ꜱɪɴʜᴀʟᴀ ꜱᴜʙᴛɪᴛʟᴇ ᴛʀᴀɴꜱʟᴀᴛᴏʀ</b> ✦</blockquote>\n"
            "<i>ᴡᴇʟᴄᴏᴍᴇ ᴛᴏ ᴛʜᴇ ꜱᴜʙᴛɪᴛʟᴇ ᴛʀᴀɴꜱʟᴀᴛᴏʀ</i>\n"
            f"{DIV}\n"
            "🎬 ꜱᴇɴᴅ ᴀɴʏ ꜱᴜʙᴛɪᴛʟᴇ ꜰɪʟᴇ ᴀɴᴅ ᴡᴇ'ʟʟ ᴛʀᴀɴꜱʟᴀᴛᴇ ɪᴛ ɪɴᴛᴏ ꜱɪɴʜᴀʟᴀ.\n\n"
            "📂 <b>ꜰᴏʀᴍᴀᴛꜱ</b>\n"
            "▸ <code>.ꜱʀᴛ</code> — <i>ꜱᴛᴀɴᴅᴀʀᴅ ꜱᴜʙᴛɪᴛʟᴇ ꜰɪʟᴇ</i>\n"
            "▸ <code>.ᴢɪᴘ</code> — ᴀ ᴢɪᴘ ᴡɪᴛʜ .ꜱʀᴛ ꜰɪʟᴇꜱ\n\n"
            "📦 <b>Qᴜᴇᴜᴇ</b> ▸ ᴜᴘ ᴛᴏ 100 ꜱᴜʙᴛɪᴛʟᴇꜱ\n"
            "⚡ <b>ᴍᴏᴅᴇ</b> ▸ ɴᴏʀᴍᴀʟ · ꜰᴀꜱᴛ · ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ\n"
            f"{DIV}\n"
            "💡 /help · /settings · /status\n"
            f"👑 <b>ᴏᴡɴᴇʀ</b> ▸ {OWNER_CONTACT}\n\n"
            "❤️ <b>ᴛʜᴀɴᴋ ʏᴏᴜ ꜰᴏʀ ᴜꜱɪɴɢ ᴛʜᴇ ꜱᴜʙᴛɪᴛʟᴇ ᴛʀᴀɴꜱʟᴀᴛᴏʀ</b>"
        )

        try:
            await message.reply_video(
                video=START_VIDEO_URL,
                caption=start_caption,
                parse_mode="HTML",
                supports_streaming=True,
            )
        except Exception:
            await message.reply_text(start_caption, parse_mode="HTML")

        if self.state.pending:
            await self._send_queue_keyboard(update.effective_chat.id)

    async def help(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        _u = update.effective_user
        if not _u or not self._is_private_allowed(_u.id):
            if update.effective_message:
                await update.effective_message.reply_text("🔒 ᴘʀɪᴠᴀᴛᴇ ʙᴏᴛ · ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
            return
        await self._message(update).reply_text(
            f"<blockquote>📖 <b>{BRAND_CAPS} · ɢᴜɪᴅᴇ</b></blockquote>\n"
            f"{DIV}\n"
            "▸ <b>1</b> · ꜱᴇɴᴅ <code>.ꜱʀᴛ</code> ꜱᴜʙᴛɪᴛʟᴇ\n"
            "▸ <b>2</b> · ᴘʀᴇꜱꜱ 🚀 <b>ᴛʀᴀɴꜱʟᴀᴛᴇ ɴᴏᴡ</b>\n"
            "▸ <b>3</b> · ᴡᴀɪᴛ ꜰᴏʀ ᴛʀᴀɴꜱʟᴀᴛᴇᴅ ꜱᴜʙᴛɪᴛʟᴇ + ᴢɪᴘ\n\n"
            "📌 <b>ᴛɪᴘꜱ</b> › <code>.ᴢɪᴘ</code> ꜱᴇɴᴅ <i>(ᴢɪᴘ ᴡɪᴛʜ .ꜱʀᴛ ᴏɴʟʏ)</i>\n"
            "⏳ ᴀɴ ᴜɴᴜꜱᴇᴅ ǫᴜᴇᴜᴇ ɪꜱ ᴄʟᴇᴀʀᴇᴅ ᴀꜰᴛᴇʀ 3 ᴍɪɴᴜᴛᴇꜱ\n\n"
            "<b>ᴄᴏᴍᴍᴀɴᴅꜱ</b>\n"
            "▸ ⚙️ /settings — ʙᴀᴛᴄʜ + ᴍᴏᴅᴇ\n"
            "▸ 📊 /status — ǫᴜᴇᴜᴇ + ᴊᴏʙ ɪɴꜰᴏ\n"
            "▸ 🛑 ꜱᴛᴏᴘ ʙᴜᴛᴛᴏɴ — ᴄᴀɴᴄᴇʟ ᴀᴄᴛɪᴠᴇ ᴊᴏʙ\n\n"
            f"👑 <b>ᴏᴡɴᴇʀ</b> ▸ {OWNER_CONTACT}\n\n"
            "🔐 <b>ᴀᴅᴍɪɴ</b>\n"
            "▸ 🎛️ /panel · 🧠 /change_model · 🧪 /test_gemini\n"
            "▸ ♻️ /reset · ⏹ /stop\n\n"
            f"💛 ᴛʜᴀɴᴋ ʏᴏᴜ ꜰᴏʀ ᴜꜱɪɴɢ {BRAND_CAPS}"
        )

    async def status(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        _u = update.effective_user
        if not _u or not self._is_private_allowed(_u.id):
            if update.effective_message:
                await update.effective_message.reply_text("🔒 ᴘʀɪᴠᴀᴛᴇ ʙᴏᴛ · ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
            return
        st = self.state
        if not st.processing:
            if st.pending or st.owner_id is not None:
                await self._message(update).reply_text(
                    f"<blockquote>📦 <b>{BRAND_CAPS} · ǫᴜᴇᴜᴇ ꜱᴛᴀᴛᴜꜱ</b></blockquote>\n"
                    f"{DIV}\n"
                    f"▸ 👤 ᴏᴡɴᴇʀ › <code>{st.owner_id or 0}</code>\n"
                    f"▸ 📁 ꜰɪʟᴇꜱ › <b>{len(st.pending)}/{self.s.max_files}</b>\n"
                    f"▸ 🎚️ ʙᴀᴛᴄʜ › <b>{st.batch_size}</b>\n"
                    f"▸ 🟢 ꜱᴛᴀᴛᴜꜱ › <b>ꜱᴛᴀɴᴅʙʏ</b>\n\n"
                    "ᴘʀᴇꜱꜱ 🚀 <b>ᴛʀᴀɴꜱʟᴀᴛᴇ ɴᴏᴡ</b> ᴛᴏ ꜱᴛᴀʀᴛ.",
                    parse_mode="HTML",
                )
            else:
                await self._message(update).reply_text(
                    f"<blockquote>📊 <b>{BRAND_CAPS} · ꜱᴛᴀᴛᴜꜱ</b></blockquote>\n"
                    f"{DIV}\n"
                    "▸ 🟢 ɴᴏ ᴀᴄᴛɪᴠᴇ ᴊᴏʙ\n"
                    "▸ ꜱᴇɴᴅ .ꜱʀᴛ ꜰɪʟᴇꜱ ᴛᴏ ꜱᴛᴀʀᴛ",
                    parse_mode="HTML",
                )
            return
        total = max(int(st.total_lines or 0), 1)
        done = min(st.translated_successes + st.failed_subtitles, total)
        mode_labels = {"normal": "ɴᴏʀᴍᴀʟ", "fast": "ꜰᴀꜱᴛ", "superfast": "ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ"}
        await self._message(update).reply_text(
            f"<blockquote>⚡ <b>{BRAND_CAPS} · ᴊᴏʙ ɪɴꜰᴏ</b></blockquote>\n"
            f"{DIV}\n"
            f"▸ 👤 ᴏᴡɴᴇʀ › <code>{st.owner_id or 0}</code>\n"
            f"▸ 🎞 ꜰɪʟᴇ › <code>{html.escape(st.active_file_name or 'Preparing…')}</code>\n"
            f"▸ ⚙️ ᴍᴏᴅᴇ › <b>{mode_labels.get(getattr(self, '_active_mode', 'superfast'), 'ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ')}</b>\n"
            f"▸ 🎚️ ʙᴀᴛᴄʜ › <b>{st.batch_size}</b>\n"
            f"▸ 🧠 ᴍᴏᴅᴇʟ › <code>{html.escape(self.gemini.last_used_model or st.selected_model)}</code>\n"
            f"▸ 📝 ᴛᴏᴛᴀʟ › <b>{st.total_lines:,}</b>\n"
            f"▸ 🌊 ᴅᴏɴᴇ › <b>{done:,}/{st.total_lines:,}</b>\n"
            f"▸ 🇱🇰 ᴛʀᴀɴꜱʟᴀᴛᴇᴅ › <b>{st.translated_successes:,}</b>\n"
            f"▸ ⚠️ ᴋᴇᴘᴛ › <b>{st.failed_subtitles:,}</b>\n"
            "▸ 🟢 ꜱᴛᴀᴛᴜꜱ › <b>ʀᴜɴɴɪɴɢ</b>",
            parse_mode="HTML",
        )

    async def settings_command(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        user = update.effective_user
        if not user:
            return
        if not self._is_private_allowed(user.id):
            await self._message(update).reply_text("🔒 ᴘʀɪᴠᴀᴛᴇ ʙᴏᴛ · ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
            return
        self._user_record(user)
        with contextlib.suppress(Exception):
            await self._refresh_user_commands(user.id)
        if self._is_banned(user.id):
            await self._message(update).reply_text("🔒 ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
            return
        if self._is_other_user(user.id):
            await self._busy_message(update)
            return
        batch = self._get_batch(user.id)
        mode = self._get_mode(user.id)
        labels = {"normal": "🐢 ɴᴏʀᴍᴀʟ", "fast": "⚡ ꜰᴀꜱᴛ", "superfast": "🚀 ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ"}
        await self._message(update).reply_text(
            f"<blockquote>⚙️ <b>{BRAND_CAPS} · ꜱᴇᴛᴛɪɴɢꜱ</b></blockquote>\n"
            f"{DIV}\n"
            f"▸ 📦 ʙᴀᴛᴄʜ › <b>{batch}</b> ʟɪɴᴇꜱ\n"
            f"▸ 🎛️ ᴍᴏᴅᴇ › <b>{labels[mode]}</b>\n"
            f"{DIV}\n"
            "ᴄʜᴏᴏꜱᴇ ᴀɴ ᴏᴘᴛɪᴏɴ ʙᴇʟᴏᴡ.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[
                InlineKeyboardButton("📦 ʙᴀᴛᴄʜ ꜱɪᴢᴇ", callback_data="settings:batch"),
                InlineKeyboardButton("🎛️ ᴍᴏᴅᴇꜱ", callback_data="settings:modes"),
            ]]),
        )

    async def _show_batch_settings(self, query, user_id: int) -> None:
        size = self._get_batch(user_id)
        buttons = [
            [InlineKeyboardButton("🐢 ʟᴏᴡ · 30", callback_data="batch:30")],
            [InlineKeyboardButton("⚖️ ʙᴀʟᴀɴᴄᴇᴅ · 50", callback_data="batch:50")],
            [InlineKeyboardButton("🚀 ʜɪɢʜ · 100", callback_data="batch:100")],
            [InlineKeyboardButton("⬅️ ʙᴀᴄᴋ", callback_data="settings:home")],
        ]
        await query.edit_message_text(
            f"<blockquote>📦 <b>{BRAND_CAPS} · ʙᴀᴛᴄʜ ꜱɪᴢᴇ</b></blockquote>\n"
            f"{DIV}\n"
            f"▸ ᴄᴜʀʀᴇɴᴛ › <b>{size}</b> ʟɪɴᴇꜱ\n"
            "▸ ʟᴏᴡ · 30 › 🐢 ꜱʟᴏᴡᴇʀ\n"
            "▸ ʙᴀʟᴀɴᴄᴇᴅ · 50 › ⚖️ ᴍᴇᴅɪᴜᴍ\n"
            "▸ ʜɪɢʜ · 100 › 🚀 ꜰᴀꜱᴛᴇʀ",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(buttons),
        )

    async def _show_mode_settings(self, query, user_id: int) -> None:
        mode = self._get_mode(user_id)
        labels = {"normal": "🐢 ɴᴏʀᴍᴀʟ", "fast": "⚡ ꜰᴀꜱᴛ", "superfast": "🚀 ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ"}
        premium = self._is_premium_mode_user(user_id)
        fast_enabled = self._mode_enabled("fast") or premium
        super_enabled = self._mode_enabled("superfast") or premium
        fast_label = "⚡ ꜰᴀꜱᴛ" if fast_enabled else "🔒 ꜰᴀꜱᴛ · ᴏꜰꜰ"
        super_label = "🚀 ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ" if super_enabled else "🔒 ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ · ᴏꜰꜰ"
        buttons = [
            [InlineKeyboardButton("🐢 ɴᴏʀᴍᴀʟ", callback_data="mode:normal")],
            [InlineKeyboardButton(fast_label, callback_data="mode:fast")],
            [InlineKeyboardButton(super_label, callback_data="mode:superfast")],
            [InlineKeyboardButton("⬅️ ʙᴀᴄᴋ", callback_data="settings:home")],
        ]
        note = "ᴄʜᴏᴏꜱᴇ ʜᴏᴡ ᴛʀᴀɴꜱʟᴀᴛɪᴏɴ ʀᴜɴꜱ."
        if not premium and (not fast_enabled or not super_enabled):
            note += "\n🔒 ꜱᴏᴍᴇ ᴍᴏᴅᴇꜱ ᴀʀᴇ ᴅɪꜱᴀʙʟᴇᴅ ʙʏ ᴛʜᴇ ʙᴏᴛ ᴏᴡɴᴇʀ."
        await query.edit_message_text(
            f"<blockquote>🎛️ <b>{BRAND_CAPS} · ᴍᴏᴅᴇ</b></blockquote>\n"
            f"{DIV}\n"
            f"▸ ᴄᴜʀʀᴇɴᴛ › <b>{labels[mode]}</b>\n"
            f"{DIV}\n"
            f"{note}",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(buttons),
        )

    # ------------------------------------------------------------------
    # Commands — admin
    # ------------------------------------------------------------------

    async def test_gemini(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        if not self.is_admin(update):
            await self._message(update).reply_text("🔒 ᴀᴅᴍɪɴ ᴏɴʟʏ")
            return
        message = self._message(update)
        try:
            cfg: dict = {"max_output_tokens": 64}
            if self.state.selected_model.startswith("gemini-3."):
                cfg["thinking_config"] = types.ThinkingConfig(thinking_level="low")
            result = await asyncio.to_thread(
                self.gemini.clients[self.gemini.first_available_key_index()].models.generate_content,
                model=self.state.selected_model,
                contents="Reply with exactly: GEMINI_OK",
                config=types.GenerateContentConfig(**cfg),
            )
            text = (getattr(result, "text", None) or "").strip()
            if not text:
                raise RuntimeError("Gemini returned an empty response")
            await message.reply_text(
                f"<blockquote>🧪 <b>{BRAND_CAPS} · ᴛᴇꜱᴛ</b></blockquote>\n"
                f"{DIV}\n"
                "▸ ✅ ꜱᴛᴀᴛᴜꜱ › <b>ꜱᴜᴄᴄᴇꜱꜱ</b>\n"
                f"▸ 🧠 ᴍᴏᴅᴇʟ › <code>{html.escape(self.state.selected_model)}</code>\n"
                f"▸ 🔑 ᴋᴇʏ ɴᴜᴍʙᴇʀ › <b>{self.gemini.current_key_number()}</b>\n"
                f"▸ 💬 ʀᴇꜱᴘᴏɴꜱᴇ › <code>{html.escape(text[:120])}</code>",
                parse_mode="HTML",
            )
        except Exception as exc:
            await message.reply_text(
                f"<blockquote>🧪 <b>{BRAND_CAPS} · ᴛᴇꜱᴛ</b></blockquote>\n"
                f"{DIV}\n"
                "▸ ❌ ꜱᴛᴀᴛᴜꜱ › <b>ꜰᴀɪʟᴇᴅ</b>\n"
                f"▸ 🧠 ᴍᴏᴅᴇʟ › <code>{html.escape(self.state.selected_model)}</code>\n"
                f"▸ 🔑 ᴋᴇʏ ɴᴜᴍʙᴇʀ › <b>{self.gemini.current_key_number()}</b>\n"
                f"▸ 🧫 ᴇʀʀᴏʀ › <code>{html.escape(self._short_error(exc))}</code>",
                parse_mode="HTML",
            )

    async def change_model(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        if not self.is_admin(update):
            await self._message(update).reply_text("🔒 ᴀᴅᴍɪɴ ᴏɴʟʏ")
            return
        if self.state.processing:
            await self._message(update).reply_text("⏳ ᴀ ᴊᴏʙ ɪꜱ ʀᴜɴɴɪɴɢ · ᴍᴏᴅᴇʟ ɪꜱ ʟᴏᴄᴋᴇᴅ ꜰᴏʀ ᴛʜɪꜱ ᴊᴏʙ")
            return
        if context.args:
            requested = context.args[0].strip()
            if requested in {"gemini-1.5-pro", "gemini-1.5-flash", "gemini-1.5-flash-8b"}:
                await self._message(update).reply_text("❌ ᴠᴇʀꜱɪᴏɴ 1.5 ᴍᴏᴅᴇʟꜱ ᴀʀᴇ ɴᴏ ʟᴏɴɢᴇʀ ꜱᴜᴘᴘᴏʀᴛᴇᴅ")
                return
            if requested not in self.s.models:
                await self._message(update).reply_text(
                    f"❌ ᴜɴᴋɴᴏᴡɴ ᴍᴏᴅᴇʟ › <code>{html.escape(requested)}</code>\n"
                    f"ᴀᴠᴀɪʟᴀʙʟᴇ › {html.escape(', '.join(self.s.models))}\n\n"
                    "ᴜꜱᴇ /change_model ᴡɪᴛʜ ʙᴜᴛᴛᴏɴꜱ",
                    parse_mode="HTML",
                )
                return
            previous_model = self.state.selected_model
            self.state.selected_model = requested
            self.gemini.set_model(requested)
            await self._log_admin_action(update, f"Changed model: {previous_model} -> {requested}")
            label = MODEL_LABELS.get(requested, "")
            await self._message(update).reply_text(
                f"✅ ᴍᴏᴅᴇʟ ꜱᴇᴛ › <code>{html.escape(requested)}</code> {html.escape(label)}",
                parse_mode="HTML",
            )
            return

        buttons: list[list[InlineKeyboardButton]] = []
        for model in self.s.models:
            speed = MODEL_LABELS.get(model, "")
            active = "✅ " if model == self.state.selected_model else ""
            label = f"{active}{model}  {speed}"
            buttons.append([InlineKeyboardButton(label, callback_data=f"model:{model}")])

        model_info = (
            f"<blockquote>🧠 <b>{BRAND_CAPS} · ᴍᴏᴅᴇʟ</b></blockquote>\n"
            f"{DIV}\n"
            f"▸ ᴄᴜʀʀᴇɴᴛ › <code>{html.escape(self.state.selected_model)}</code>\n\n"
            "⚡ ꜰᴀꜱᴛᴇꜱᴛ › ǫᴜɪᴄᴋ · ʟᴏᴡ ᴄᴏꜱᴛ\n"
            "⚖️ ʙᴀʟᴀɴᴄᴇᴅ › ɢᴏᴏᴅ + ꜰᴀꜱᴛ\n"
            "🎯 ᴘʀᴏ › ʜɪɢʜᴇꜱᴛ ǫᴜᴀʟɪᴛʏ · ꜱʟᴏᴡ"
        )
        await self._message(update).reply_text(
            model_info,
            reply_markup=InlineKeyboardMarkup(buttons),
            parse_mode="HTML",
        )

    async def reset(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        if not self.is_admin(update):
            await self._message(update).reply_text("🔒 ᴀᴅᴍɪɴ ᴏɴʟʏ")
            return
        if self.state.processing:
            await self._signal_stop()
            await self._log_admin_action(update, "Requested reset while a translation job was active")
            await self._message(update).reply_text(
                "🛑 ꜱᴛᴏᴘ ʀᴇǫᴜᴇꜱᴛᴇᴅ · ᴊᴏʙ ɪꜱ ᴄᴀɴᴄᴇʟʟɪɴɢ"
            )
            return
        self._clear_release_timer()
        await self._delete_queue_message()
        self._cleanup_job_dir()
        self._hard_clear_state(keep_model=True)
        await self._log_admin_action(update, "Reset queue and temporary state")
        await self._message(update).reply_text("♻️ ʀᴇꜱᴇᴛ ᴄᴏᴍᴘʟᴇᴛᴇ · ǫᴜᴇᴜᴇ + ᴛᴇᴍᴘ ᴄʟᴇᴀʀᴇᴅ")

    async def admin_stop(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        if not self.is_admin(update):
            await self._message(update).reply_text("🔒 ᴀᴅᴍɪɴ ᴏɴʟʏ")
            return

        if not self.state.processing:
            self._clear_release_timer()
            await self._delete_queue_message()
            self._cleanup_job_dir()
            self._hard_clear_state(keep_model=True)
            await self._log_admin_action(update, "Stopped/reset idle bot state")
            await self._message(update).reply_text("🧹 ɴᴏ ᴀᴄᴛɪᴠᴇ ᴊᴏʙ · ꜱᴛᴀᴛᴇ ᴄʟᴇᴀʀᴇᴅ")
            return

        user_chat_id = self.state.queue_chat_id
        await self._signal_stop()
        await self._message(update).reply_text("🛑 ꜱᴛᴏᴘ ꜱɪɢɴᴀʟ ꜱᴇɴᴛ · ᴄᴀɴᴄᴇʟʟɪɴɢ…")
        await self._wait_for_job_finish(timeout=10.0)

        admin_chat_id = update.effective_chat.id if update.effective_chat else None
        if user_chat_id and user_chat_id != admin_chat_id and self.application:
            with contextlib.suppress(Exception):
                await self.application.bot.send_message(
                    chat_id=user_chat_id,
                    text=(
                        "🛑 ᴊᴏʙ ᴄᴀɴᴄᴇʟʟᴇᴅ ʙʏ ᴀᴅᴍɪɴ\n"
                        "▸ ᴄᴏᴍᴘʟᴇᴛᴇᴅ ꜰɪʟᴇꜱ ʀᴇᴍᴀɪɴ ɪɴ ᴄʜᴀᴛ\n"
                        "▸ ᴜᴘʟᴏᴀᴅ ᴀ ɴᴇᴡ ꜱᴜʙᴛɪᴛʟᴇ ᴛᴏ ᴛʀʏ ᴀɢᴀɪɴ 🙂"
                    ),
                )

        await self._log_admin_action(update, "Stopped active translation job")
        await self._message(update).reply_text("✅ ᴊᴏʙ ᴄᴀɴᴄᴇʟʟᴇᴅ · ǫᴜᴇᴜᴇ ʀᴇꜱᴇᴛ")

    # ------------------------------------------------------------------
    # Owner/admin management panel
    # ------------------------------------------------------------------

    def _public_commands(self):
        return [
            BotCommand("start", "🚀 ᴏᴘᴇɴ ʙᴏᴛ · ꜱᴜʙᴍɪᴛ"),
            BotCommand("help", "📖 ɢᴜɪᴅᴇ"),
            BotCommand("status", "📊 ꜱᴛᴀᴛᴜꜱ"),
            BotCommand("settings", "⚙️ ꜱᴇᴛᴛɪɴɢꜱ"),
        ]

    def _admin_commands(self):
        return self._public_commands() + [
            BotCommand("panel", "🎛️ ᴀᴅᴍɪɴ ᴘᴀɴᴇʟ"),
            BotCommand("change_model", "🧠 ᴄʜᴀɴɢᴇ ᴍᴏᴅᴇʟ"),
            BotCommand("reset", "♻️ ʀᴇꜱᴇᴛ"),
            BotCommand("stop", "⏹ ꜱᴛᴏᴘ ᴊᴏʙ"),
            BotCommand("test_gemini", "🧪 ᴛᴇꜱᴛ ɢᴇᴍɪɴɪ"),
        ]

    def _commands_for_user_id(self, user_id: int):
        if user_id == self.s.admin_user_id:
            return self._admin_commands() + [BotCommand("admin", "👑 ᴀᴅᴍɪɴꜱ")]
        if self._db_has("admins", user_id):
            return self._admin_commands()
        return self._public_commands()

    async def _refresh_user_commands(self, user_id: int) -> None:
        await self.application.bot.set_my_commands(
            self._commands_for_user_id(user_id),
            scope=BotCommandScopeChat(chat_id=user_id),
        )

    async def _admin_guard(self, update: Update, *, owner_only: bool = False) -> bool:
        ok = self.is_owner(update) if owner_only else self.is_admin(update)
        if not ok and self._message(update):
            await self._message(update).reply_text("🔒 ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
        return ok

    async def admin_command(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        if not await self._admin_guard(update, owner_only=True):
            return
        await self._show_admin_management(update.effective_message)

    async def panel_command(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        if not await self._admin_guard(update):
            return
        await self._show_panel(update.effective_message)

    async def _show_admin_management(self, message) -> None:
        markup = InlineKeyboardMarkup([
            [InlineKeyboardButton("🟢 ᴀᴅᴅ ᴀᴅᴍɪɴ", callback_data="adm:add")],
            [InlineKeyboardButton("🔴 ʀᴇᴍᴏᴠᴇ ᴀᴅᴍɪɴ", callback_data="adm:remove")],
        ])
        await message.reply_text(
            f"<blockquote>🛡️ <b>{BRAND_CAPS} · ᴀᴅᴍɪɴ ᴍᴀɴᴀɢᴇᴍᴇɴᴛ</b></blockquote>\n"
            f"{DIV}\n"
            "ᴄʜᴏᴏꜱᴇ ᴀɴ ᴏᴘᴛɪᴏɴ ʙᴇʟᴏᴡ.",
            parse_mode="HTML",
            reply_markup=markup,
        )

    def _panel_markup(self) -> InlineKeyboardMarkup:
        fast_state = "ON" if self._mode_enabled("fast") else "OFF"
        super_state = "ON" if self._mode_enabled("superfast") else "OFF"
        return InlineKeyboardMarkup([
            [InlineKeyboardButton("🚫 ʙᴀɴ / ᴜɴʙᴀɴ", callback_data="panel:ban"), InlineKeyboardButton("⚙️ ᴜꜱᴇʀꜱ", callback_data="panel:users")],
            [InlineKeyboardButton("📊 ꜱᴛᴀᴛɪꜱᴛɪᴄꜱ", callback_data="panel:stats"), InlineKeyboardButton("🔧 ᴍᴀɪɴᴛᴇɴᴀɴᴄᴇ", callback_data="panel:maintenance")],
            [InlineKeyboardButton(f"⚡ ꜰᴀꜱᴛ: {fast_state}", callback_data="panel:toggle_fast"), InlineKeyboardButton(f"🚀 ꜱᴜᴘᴇʀ: {super_state}", callback_data="panel:toggle_superfast")],
            [InlineKeyboardButton("📢 ʙʀᴏᴀᴅᴄᴀꜱᴛ", callback_data="panel:broadcast")],
        ])

    async def _show_panel(self, message) -> None:
        await message.reply_text(
            f"<blockquote>🎛️ <b>{BRAND_CAPS} · ᴀᴅᴍɪɴ ᴘᴀɴᴇʟ</b></blockquote>\n"
            f"{DIV}\n"
            "▸ 🟢 ON / 🔴 OFF › ᴛᴏɢɢʟᴇ ꜰᴀꜱᴛ ᴍᴏᴅᴇ\n"
            "▸ 👑 ᴏᴡɴᴇʀ + ⯐ ᴠɪᴘ › ꜱᴘᴇᴄɪᴀʟ ᴀᴄᴄᴇꜱꜱ",
            parse_mode="HTML", reply_markup=self._panel_markup()
        )

    def _back_button(self, callback: str = "panel:home"):
        return [InlineKeyboardButton("⬅️ ʙᴀᴄᴋ", callback_data=callback)]

    async def _admin_callback(self, update: Update, context: ContextTypes.DEFAULT_TYPE, data: str) -> None:
        q = update.callback_query
        user = update.effective_user
        if not q or not user:
            return
        if data.startswith("adm:") and not self.is_owner(update):
            await q.answer("Owner only", show_alert=True)
            return
        if data.startswith(("panel:", "users:", "ban:", "vip:", "limit:", "broadcast:", "maint:", "stats:")) and not self.is_admin(update):
            await q.answer("Access denied", show_alert=True)
            return
        if data in {"panel:toggle_fast", "panel:toggle_superfast"} and not self.is_owner(update):
            await q.answer("Only the bot owner can change global Fast mode settings.", show_alert=True)
            return
        await q.answer()
        if data == "adm:add":
            context.user_data["admin_prompt"] = "add_admin"
            await q.edit_message_text(
                "🛡️ <b>ᴀᴅᴅ ᴀᴅᴍɪɴ</b>\n\nSend the Telegram user ID or a known username.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("adm:home")]),
            )
        elif data == "adm:remove":
            with self._db() as db:
                rows = db.execute("SELECT user_id,username,full_name FROM admins ORDER BY added_at").fetchall()
            buttons = [[InlineKeyboardButton(f"❌ {r['full_name'] or 'Admin'} (@{r['username'] or 'N/A'}) · {r['user_id']}", callback_data=f"adm:removeid:{r['user_id']}")] for r in rows]
            buttons.append(self._back_button("adm:home"))
            await q.edit_message_text(
                "🔴 <b>ʀᴇᴍᴏᴠᴇ ᴀᴅᴍɪɴ</b>\n\nSelect an admin:",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(buttons),
            )
        elif data.startswith("adm:removeid:"):
            target = int(data.rsplit(":", 1)[1])
            if target == self.s.admin_user_id:
                await q.edit_message_text("👑 The owner cannot be removed.", reply_markup=InlineKeyboardMarkup([self._back_button("adm:home")]))
                return
            with self._db() as db:
                db.execute("DELETE FROM admins WHERE user_id=?", (target,))
            with contextlib.suppress(Exception):
                await self.application.bot.set_my_commands(self._public_commands(), scope=BotCommandScopeChat(chat_id=target))
            await self._log_admin_action(update, f"Removed admin ID {target}")
            await q.edit_message_text(
                f"✅ <b>ᴀᴅᴍɪɴ ʀᴇᴍᴏᴠᴇᴅ</b> › <code>{target}</code>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("adm:home")]),
            )
        elif data == "adm:home":
            await q.edit_message_text(
                f"<blockquote>🛡️ <b>{BRAND_CAPS} · ᴀᴅᴍɪɴ ᴍᴀɴᴀɢᴇᴍᴇɴᴛ</b></blockquote>\n{DIV}\nᴄʜᴏᴏꜱᴇ ᴀɴ ᴏᴘᴛɪᴏɴ ʙᴇʟᴏᴡ.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("🟢 ᴀᴅᴅ ᴀᴅᴍɪɴ", callback_data="adm:add")],
                    [InlineKeyboardButton("🔴 ʀᴇᴍᴏᴠᴇ ᴀᴅᴍɪɴ", callback_data="adm:remove")],
                ]),
            )
        elif data == "panel:home":
            await q.edit_message_text(
                f"<blockquote>🎛️ <b>{BRAND_CAPS} · ᴀᴅᴍɪɴ ᴘᴀɴᴇʟ</b></blockquote>\n"
                f"{DIV}\n"
                "▸ 🟢 ON / 🔴 OFF › ᴛᴏɢɢʟᴇ ꜰᴀꜱᴛ ᴍᴏᴅᴇ\n"
                "▸ 👑 ᴏᴡɴᴇʀ + ⯐ ᴠɪᴘ › ꜱᴘᴇᴄɪᴀʟ ᴀᴄᴄᴇꜱꜱ",
                parse_mode="HTML", reply_markup=self._panel_markup()
            )
        elif data in {"panel:toggle_fast", "panel:toggle_superfast"}:
            setting_key = "fast_mode_enabled" if data == "panel:toggle_fast" else "superfast_mode_enabled"
            label = "Fast" if data == "panel:toggle_fast" else "Super Fast"
            with self._db() as db:
                row = db.execute("SELECT value FROM settings WHERE key=?", (setting_key,)).fetchone()
                new_value = "0" if row is None or row[0] == "1" else "1"
                db.execute("INSERT INTO settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value", (setting_key, new_value))
            await self._log_admin_action(update, f"{label} mode {'enabled' if new_value == '1' else 'disabled'} for regular users")
            state_txt = "🟢 ON" if new_value == "1" else "🔴 OFF"
            await q.edit_message_text(
                f"<blockquote>⚙️ <b>{BRAND_CAPS} · {label.upper()} ᴍᴏᴅᴇ</b></blockquote>\n"
                f"{DIV}\n"
                f"▸ ꜱᴛᴀᴛᴜꜱ › <b>{state_txt}</b>\n"
                "▸ 👑 ᴏᴡɴᴇʀ + ⯐ ᴠɪᴘ › ᴀꜰꜰᴇᴄᴛᴇᴅ",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button()]),
            )
        elif data == "panel:ban":
            await q.edit_message_text(
                "🚫 <b>ʙᴀɴ / ᴜɴʙᴀɴ</b>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("🔴 ʙᴀɴ ᴜꜱᴇʀ", callback_data="ban:add")],
                    [InlineKeyboardButton("🟢 ᴜɴʙᴀɴ ᴜꜱᴇʀ", callback_data="ban:remove")],
                    self._back_button(),
                ]),
            )
        elif data == "ban:add":
            context.user_data["admin_prompt"] = "ban_user"
            await q.edit_message_text(
                "🔴 <b>ʙᴀɴ ᴜꜱᴇʀ</b>\n\nSend the user ID or known username.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("panel:ban")]),
            )
        elif data == "ban:remove":
            with self._db() as db:
                rows = db.execute("SELECT b.user_id,u.username,u.full_name FROM banned b LEFT JOIN users u ON u.user_id=b.user_id ORDER BY b.added_at").fetchall()
            buttons = [[InlineKeyboardButton(f"🟢 {r['full_name'] or 'User'} (@{r['username'] or 'N/A'}) · {r['user_id']}", callback_data=f"ban:unbanid:{r['user_id']}")] for r in rows]
            buttons.append(self._back_button("panel:ban"))
            await q.edit_message_text(
                "🟢 <b>ᴜɴʙᴀɴ ᴜꜱᴇʀ</b>\n\nSelect a banned user:",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(buttons),
            )
        elif data.startswith("ban:unbanid:"):
            target = int(data.rsplit(":",1)[1])
            with self._db() as db: db.execute("DELETE FROM banned WHERE user_id=?", (target,))
            await self._log_admin_action(update, f"Unbanned user ID {target}")
            await q.edit_message_text(
                f"🟢 <b>ᴜɴʙᴀɴɴᴇᴅ</b> › <code>{target}</code>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("panel:ban")]),
            )
        elif data == "panel:users":
            await q.edit_message_text(
                "⚙️ <b>ᴜꜱᴇʀ ᴍᴀɴᴀɢᴇᴍᴇɴᴛ</b>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("♾️ ᴜɴʟɪᴍɪᴛᴇᴅ ᴜꜱᴇʀ", callback_data="users:unlimited")],
                    [InlineKeyboardButton("⯐ ᴠɪᴘ ᴍᴇᴍʙᴇʀꜱ", callback_data="users:vip")],
                    [InlineKeyboardButton("📏 ᴜꜱᴇʀ ʟɪᴍɪᴛꜱ", callback_data="users:limits")],
                    [InlineKeyboardButton("🗑️ ʀᴇᴍᴏᴠᴇ ᴜꜱᴇʀ", callback_data="users:remove")],
                    self._back_button(),
                ]),
            )
        elif data == "users:unlimited":
            context.user_data["admin_prompt"] = "unlimited_user"
            await q.edit_message_text(
                "♾️ <b>ᴜɴʟɪᴍɪᴛᴇᴅ ᴜꜱᴇʀ</b>\n\nSend the user ID or known username.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("panel:users")]),
            )
        elif data == "users:vip":
            await q.edit_message_text(
                "⯐ <b>ᴠɪᴘ ᴍᴇᴍʙᴇʀꜱ</b>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("➕ ᴀᴅᴅ ᴠɪᴘ", callback_data="vip:add")],
                    [InlineKeyboardButton("➖ ʀᴇᴍᴏᴠᴇ ᴠɪᴘ", callback_data="vip:remove")],
                    self._back_button("panel:users"),
                ]),
            )
        elif data == "vip:add":
            context.user_data["admin_prompt"] = "vip_add"
            await q.edit_message_text(
                "⯐ <b>ᴀᴅᴅ ᴠɪᴘ</b>\n\nSend the user ID or known username.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("users:vip")]),
            )
        elif data == "vip:remove":
            with self._db() as db: rows = db.execute("SELECT v.user_id,u.username,u.full_name FROM vip v LEFT JOIN users u ON u.user_id=v.user_id ORDER BY v.added_at").fetchall()
            buttons = [[InlineKeyboardButton(f"⯐ {r['full_name'] or 'User'} (@{r['username'] or 'N/A'}) · {r['user_id']}", callback_data=f"vip:removeid:{r['user_id']}")] for r in rows]
            buttons.append(self._back_button("users:vip"))
            await q.edit_message_text(
                "➖ <b>ʀᴇᴍᴏᴠᴇ ᴠɪᴘ</b>\n\nSelect a user:",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(buttons),
            )
        elif data.startswith("vip:removeid:"):
            target=int(data.rsplit(":",1)[1])
            with self._db() as db: db.execute("DELETE FROM vip WHERE user_id=?",(target,))
            await self._log_admin_action(update, f"Removed VIP user ID {target}")
            await q.edit_message_text(
                f"➖ <b>ᴠɪᴘ ʀᴇᴍᴏᴠᴇᴅ</b> › <code>{target}</code>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("users:vip")]),
            )
        elif data == "users:limits":
            await q.edit_message_text(
                "📏 <b>ᴅᴀɪʟʏ ʟɪᴍɪᴛꜱ</b>\n\nChoose a limit for regular users.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("20/day",callback_data="limit:set:20"),InlineKeyboardButton("30/day",callback_data="limit:set:30")],
                    [InlineKeyboardButton("50/day",callback_data="limit:set:50"),InlineKeyboardButton("ᴄᴜꜱᴛᴏᴍ",callback_data="limit:custom")],
                    self._back_button("panel:users"),
                ]),
            )
        elif data.startswith("limit:set:"):
            n=int(data.rsplit(":",1)[1])
            with self._db() as db: db.execute("INSERT INTO settings(key,value) VALUES('daily_limit',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(str(n),))
            await self._log_admin_action(update, f"Set normal daily limit to {n}")
            await q.edit_message_text(
                f"✅ <b>ʟɪᴍɪᴛ ꜱᴇᴛ</b> › {'ᴜɴʟɪᴍɪᴛᴇᴅ' if n == 0 else f'{n}/ᴅᴀʏ'}",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("panel:users")]),
            )
        elif data == "limit:custom":
            context.user_data["admin_prompt"] = "custom_limit"
            await q.edit_message_text(
                "📏 <b>ᴄᴜꜱᴛᴏᴍ ʟɪᴍɪᴛ</b>\n\nSend a whole number (0 = unlimited).",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("users:limits")]),
            )
        elif data == "users:remove":
            with self._db() as db: rows = db.execute("SELECT user_id,username,full_name FROM users ORDER BY last_seen DESC LIMIT 50").fetchall()
            buttons = [[InlineKeyboardButton(f"{r['full_name'] or 'User'} (@{r['username'] or 'N/A'}) · {r['user_id']}",callback_data=f"users:removeid:{r['user_id']}")] for r in rows]
            buttons.append(self._back_button("panel:users"))
            await q.edit_message_text(
                "🗑️ <b>ʀᴇᴍᴏᴠᴇ ᴜꜱᴇʀ</b>\n\nSelect a user:",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup(buttons),
            )
        elif data.startswith("users:removeid:"):
            target=int(data.rsplit(":",1)[1])
            if target == self.s.admin_user_id or self._db_has("admins", target):
                await q.edit_message_text("🔒 Owner/admin cannot be removed.", reply_markup=InlineKeyboardMarkup([self._back_button("panel:users")]))
                return
            with self._db() as db: db.execute("DELETE FROM users WHERE user_id=?",(target,)); db.execute("DELETE FROM user_settings WHERE user_id=?",(target,))
            await self._log_admin_action(update, f"Removed user registry entry ID {target}")
            await q.edit_message_text(
                f"🗑️ <b>ᴜꜱᴇʀ ʀᴇᴍᴏᴠᴇᴅ</b> › <code>{target}</code>\n<i>Not blocked — use Ban to block.</i>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button("panel:users")]),
            )
        elif data == "panel:stats":
            await q.edit_message_text(
                f"<blockquote>📊 <b>{BRAND_CAPS} · ꜱᴛᴀᴛɪꜱᴛɪᴄꜱ</b></blockquote>\n{DIV}\nᴄʜᴏᴏꜱᴇ ᴀ ᴘᴇʀɪᴏᴅ:",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("🟢 ᴛᴏᴅᴀʏ", callback_data="stats:today")],
                    [InlineKeyboardButton("🔵 7 ᴅᴀʏꜱ", callback_data="stats:7d")],
                    [InlineKeyboardButton("🟣 30 ᴅᴀʏꜱ", callback_data="stats:30d")],
                    self._back_button(),
                ]),
            )
        elif data.startswith("stats:"):
            period = data.split(":", 1)[1]
            days = {"today": 1, "7d": 7, "30d": 30}.get(period)
            if not days:
                return
            now = datetime.now(timezone.utc)
            start_dt = datetime(now.year, now.month, now.day, tzinfo=timezone.utc) if period == "today" else now - timedelta(days=days)
            start_iso = start_dt.strftime("%Y-%m-%d %H:%M:%S")
            with self._db() as db:
                new_users = db.execute(
                    "SELECT user_id,username,full_name,first_seen FROM users WHERE first_seen>=? AND start_logged=1 ORDER BY first_seen DESC",
                    (start_iso,),
                ).fetchall()
                ev = db.execute(
                     "SELECT COALESCE(SUM(CASE WHEN status IN ('completed','completed_with_errors') THEN 1 ELSE 0 END),0) AS files, "
                    "COALESCE(SUM(CASE WHEN status IN ('failed','completed_with_errors') THEN 1 ELSE 0 END),0) AS failed_files, "
                    "COALESCE(SUM(failed_lines),0) AS failed_lines, "
                    "COALESCE(AVG(CASE WHEN status IN ('completed','completed_with_errors') THEN duration_seconds END),0) AS avg_time "
                    "FROM translation_events WHERE started_at>=?",
                    (start_iso,),
                ).fetchone()
            label = {"today": "ᴛᴏᴅᴀʏ", "7d": "7 ᴅᴀʏꜱ", "30d": "30 ᴅᴀʏꜱ"}[period]
            names = []
            for r in new_users[:20]:
                nm = r["full_name"] or "Unknown"
                un = f" (@{r['username']})" if r["username"] else ""
                names.append(f"▸ {html.escape(nm)}{html.escape(un)} · <code>{r['user_id']}</code>")
            if len(new_users) > 20:
                names.append(f"▸ +{len(new_users)-20} ᴍᴏʀᴇ")
            if not names:
                names = ["▸ ɴᴏɴᴇ"]
            active = "ʀᴜɴ" if self.state.processing else "ɴᴏ"
            await q.edit_message_text(
                f"<blockquote>📊 <b>{BRAND_CAPS} · {label} ʀᴇᴘᴏʀᴛ</b></blockquote>\n"
                f"{DIV}\n"
                f"👥 <b>ɴᴇᴡ ᴜꜱᴇʀꜱ</b> › {len(new_users)}\n" + "\n".join(names) + "\n"
                f"{DIV}\n"
                f"▸ 📁 ꜰɪʟᴇꜱ › <b>{ev['files']}</b>\n"
                f"▸ ❌ ꜰᴀɪʟᴇᴅ ꜰɪʟᴇꜱ › <b>{ev['failed_files']}</b>\n"
                f"▸ ⚠️ ꜰᴀɪʟᴇᴅ ʟɪɴᴇꜱ › <b>{ev['failed_lines']}</b>\n"
                f"▸ ⏱ ᴀᴠɢ ᴛɪᴍᴇ › <b>{float(ev['avg_time'] or 0):.1f}s</b>\n"
                f"▸ 🔄 ᴊᴏʙ › <b>{html.escape(active)}</b>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("⬅️ ꜱᴛᴀᴛꜱ", callback_data="panel:stats")],
                    self._back_button(),
                ]),
            )
        elif data == "panel:maintenance":
            with self._db() as db: row=db.execute("SELECT value FROM settings WHERE key='maintenance'").fetchone()
            enabled=bool(row and row[0]=='1')
            state_txt = "🟢 ON" if enabled else "🔴 OFF"
            await q.edit_message_text(
                f"🔧 <b>ᴍᴀɪɴᴛᴇɴᴀɴᴄᴇ</b>\n\n▸ ꜱᴛᴀᴛᴜꜱ › <b>{state_txt}</b>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("🟢 ᴛᴜʀɴ ON" if not enabled else "🔴 ᴛᴜʀɴ OFF", callback_data="maint:toggle")],
                    self._back_button(),
                ]),
            )
        elif data == "maint:toggle":
            with self._db() as db:
                row=db.execute("SELECT value FROM settings WHERE key='maintenance'").fetchone(); new='0' if row and row[0]=='1' else '1'
                db.execute("INSERT INTO settings(key,value) VALUES('maintenance',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(new,))
            await self._log_admin_action(update, f"Maintenance mode {'ON' if new=='1' else 'OFF'}")
            await q.edit_message_text(
                f"🔧 <b>ᴍᴀɪɴᴛᴇɴᴀɴᴄᴇ</b> › <b>{'🟢 ON' if new == '1' else '🔴 OFF'}</b>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([self._back_button()]),
            )
        elif data == "panel:broadcast":
            context.user_data["admin_prompt"]="broadcast"
            await q.edit_message_text(
                "📢 <b>ʙʀᴏᴀᴅᴄᴀꜱᴛ</b>\n\nSend the message to broadcast. Media supported.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ ᴄᴀɴᴄᴇʟ", callback_data="broadcast:cancel")]]),
            )
        elif data == "broadcast:confirm":
            source_chat = context.user_data.pop("broadcast_source_chat", None)
            source_message = context.user_data.pop("broadcast_source_message", None)
            if source_chat is None or source_message is None:
                await q.edit_message_text("⌛ Broadcast source expired.", reply_markup=InlineKeyboardMarkup([self._back_button()]))
                return
            with contextlib.suppress(Exception):
                await q.edit_message_reply_markup(reply_markup=None)
            await q.message.reply_text("📢 ʙʀᴏᴀᴅᴄᴀꜱᴛ ʀᴜɴɴɪɴɢ · ᴘʟᴇᴀꜱᴇ ᴡᴀɪᴛ…")
            await self._execute_broadcast(update, int(source_chat), int(source_message))
            with contextlib.suppress(Exception):
                await q.edit_message_text("✅ Broadcast finished.", reply_markup=InlineKeyboardMarkup([self._back_button()]))
        elif data == "broadcast:cancel":
            context.user_data.pop("admin_prompt",None)
            context.user_data.pop("broadcast_source_chat",None)
            context.user_data.pop("broadcast_source_message",None)
            await q.edit_message_text("❌ ʙʀᴏᴀᴅᴄᴀꜱᴛ ᴄᴀɴᴄᴇʟʟᴇᴅ", reply_markup=InlineKeyboardMarkup([self._back_button()]))

    def _resolve_user_id(self, text: str) -> int | None:
        raw=text.strip()
        if raw.startswith("@"):
            raw=raw[1:]
        if raw.isdigit():
            return int(raw)
        with self._db() as db:
            row=db.execute("SELECT user_id FROM users WHERE lower(username)=lower(?)",(raw,)).fetchone()
            if row: return int(row[0])
            row=db.execute("SELECT user_id FROM admins WHERE lower(username)=lower(?)",(raw,)).fetchone()
            return int(row[0]) if row else None

    async def admin_text_handler(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        user=update.effective_user; msg=update.effective_message
        if not user or not msg or not msg.text or not context.user_data.get("admin_prompt"):
            return
        if not self.is_admin(update):
            context.user_data.pop("admin_prompt",None); return
        prompt=context.user_data.get("admin_prompt")
        if prompt == "broadcast":
            await self._broadcast_message(update,context); return
        if prompt == "custom_limit":
            try: n=int(msg.text.strip())
            except ValueError:
                await msg.reply_text("Send a whole number, e.g. 75."); return
            if n<0 or n>100000:
                await msg.reply_text("Limit must be 0–100000."); return
            with self._db() as db: db.execute("INSERT INTO settings(key,value) VALUES('daily_limit',?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(str(n),))
            context.user_data.pop("admin_prompt",None)
            await self._log_admin_action(update,f"Set normal daily limit to {n}")
            await msg.reply_text(f"✅ ʟɪᴍɪᴛ ꜱᴇᴛ › {'ᴜɴʟɪᴍɪᴛᴇᴅ' if n == 0 else f'{n}/ᴅᴀʏ'}", reply_markup=InlineKeyboardMarkup([self._back_button("panel:users")]))
            return
        target=self._resolve_user_id(msg.text)
        if not target:
            await msg.reply_text("❌ User not found. Use numeric ID or known username."); return
        if prompt == "add_admin":
            if target==self.s.admin_user_id:
                await msg.reply_text("👑 Owner already has full access."); return
            with self._db() as db:
                row=db.execute("SELECT username,full_name FROM users WHERE user_id=?",(target,)).fetchone()
                if not row and not msg.text.strip().lstrip("@").isdigit():
                    await msg.reply_text("Unknown username. Ask the user to /start or send numeric ID."); return
                db.execute("INSERT OR REPLACE INTO admins(user_id,username,full_name,added_at) VALUES(?,?,?,?)",(target,row['username'] if row else "",row['full_name'] if row else "",time.strftime('%Y-%m-%d %H:%M:%S',time.gmtime())))
            await self.application.bot.set_my_commands(self._admin_commands(),scope=BotCommandScopeChat(chat_id=target))
            await self._log_admin_action(update,f"Promoted user ID {target} to admin")
            await self._notify_user(target, f"🎉 ᴡᴇʟᴄᴏᴍᴇ ᴛᴏ {BRAND_CAPS} ᴀᴅᴍɪɴ 🛡️\n\n▸ ᴀᴅᴍɪɴ ᴘᴀɴᴇʟ › /panel\n▸ ᴜꜱᴇ ʏᴏᴜʀ ᴘᴏᴡᴇʀ ᴡɪꜱᴇʟʏ ✨")
            context.user_data.pop("admin_prompt",None); await msg.reply_text(f"✅ ᴜꜱᴇʀ {target} › ᴀᴅᴍɪɴ", reply_markup=InlineKeyboardMarkup([self._back_button("adm:home")])); return
        if prompt == "ban_user":
            if target==self.s.admin_user_id or (self._db_has("admins",target) and not self.is_owner(update)):
                await msg.reply_text("🔒 Cannot ban owner/admin."); return
            with self._db() as db: db.execute("INSERT OR REPLACE INTO banned(user_id,reason,added_at) VALUES(?,?,?)",(target,"Admin action",time.strftime('%Y-%m-%d %H:%M:%S',time.gmtime())))
            await self._log_admin_action(update,f"Banned user ID {target}")
            await self._notify_user(target, "⛔ ʏᴏᴜʀ ᴀᴄᴄᴇꜱꜱ ʜᴀꜱ ʙᴇᴇɴ ʀᴇꜱᴛʀɪᴄᴛᴇᴅ ʙʏ ᴀᴅᴍɪɴ")
            context.user_data.pop("admin_prompt",None); await msg.reply_text(f"🚫 ᴜꜱᴇʀ {target} › ʙᴀɴɴᴇᴅ", reply_markup=InlineKeyboardMarkup([self._back_button("panel:ban")])); return
        if prompt in {"unlimited_user","vip_add"}:
            table="unlimited" if prompt=="unlimited_user" else "vip"
            with self._db() as db: db.execute(f"INSERT OR IGNORE INTO {table}(user_id,added_at) VALUES(?,?)",(target,time.strftime('%Y-%m-%d %H:%M:%S',time.gmtime())))
            if table == "unlimited":
                await self._log_admin_action(update, f"Granted unlimited usage to user ID {target}")
            if table == "vip":
                delivered = await self._notify_user(
                    target,
                    f"✦ {BRAND_BOLD} · ᴡᴇʟᴄᴏᴍᴇ ✦\n"
                    f"{DIV}\n"
                    "🎉 ʏᴏᴜ ʜᴀᴠᴇ ʙᴇᴇɴ ɢɪᴠᴇɴ ᴠɪᴘ ᴀᴄᴄᴇꜱꜱ\n"
                    "▸ 🚀 ᴀʟʟ ᴛʀᴀɴꜱʟᴀᴛɪᴏɴ ᴍᴏᴅᴇꜱ ᴜɴʟᴏᴄᴋᴇᴅ\n"
                    f"▸ 💛 ᴛʜᴀɴᴋ ʏᴏᴜ ꜰᴏʀ ᴜꜱɪɴɢ {BRAND_CAPS}",
                )
                await self._dev_log(
                    f"✦ {BRAND_BOLD} · ᴠɪᴘ ɢʀᴀɴᴛᴇᴅ ✦\n"
                    f"👤 Target › {target}\n"
                    f"🛡️ Admin › {update.effective_user.full_name} · {update.effective_user.id}\n"
                    f"📩 Notification › {'Delivered' if delivered else 'Not delivered'}",
                    actor_user_id=update.effective_user.id,
                )
            context.user_data.pop("admin_prompt",None)
            note = f"{'♾️ Unlimited' if table=='unlimited' else '⯐ VIP'} › user {target}"
            if table == "vip" and not delivered:
                note += "\n⚠️ Notification not delivered — ask user to /start."
            await msg.reply_text(note, reply_markup=InlineKeyboardMarkup([self._back_button("panel:users")])); return

    async def _broadcast_message(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        user=update.effective_user; msg=update.effective_message
        if not user or not msg or not self.is_admin(update): return
        context.user_data.pop("admin_prompt",None)
        context.user_data["broadcast_source_chat"] = msg.chat_id
        context.user_data["broadcast_source_message"] = msg.message_id
        await msg.reply_text(
            f"📤 ᴘʀᴇᴠɪᴇᴡ ʀᴇᴀᴅʏ\n{DIV}\nᴛᴀʀɢᴇᴛꜱ › {len(self._registered_user_ids())} ᴜꜱᴇʀꜱ\nᴄᴏɴꜰɪʀᴍ ʙᴇꜰᴏʀᴇ ꜱᴇɴᴅ.",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("✅ ᴄᴏɴꜰɪʀᴍ ʙʀᴏᴀᴅᴄᴀꜱᴛ", callback_data="broadcast:confirm")],
                [InlineKeyboardButton("❌ ᴄᴀɴᴄᴇʟ", callback_data="broadcast:cancel")],
            ])
        )

    async def _execute_broadcast(self, update: Update, source_chat: int, source_message: int) -> None:
        targets = self._registered_user_ids()
        ok = 0
        failed_ids: list[int] = []

        for target in targets:
            try:
                await self.application.bot.copy_message(
                    chat_id=target,
                    from_chat_id=source_chat,
                    message_id=source_message,
                )
                ok += 1
                await asyncio.sleep(0.04)
            except Exception as exc:
                failed_ids.append(target)
                print(
                    f"[BROADCAST DELIVERY FAILED] user_id={target} "
                    f"{type(exc).__name__}: {str(exc)[:200]}",
                    flush=True,
                )

        msg = self._message(update)
        if msg:
            failed_lines: list[str] = []
            if failed_ids:
                with self._db() as db:
                    rows = db.execute(
                        "SELECT user_id, username, full_name FROM users"
                    ).fetchall()
                user_details = {int(row["user_id"]): row for row in rows}
                for user_id in failed_ids:
                    row = user_details.get(user_id)
                    if row:
                        name = " ".join(str(row["full_name"] or "").split()) or "Unknown"
                        username = " ".join(str(row["username"] or "").split())
                    else:
                        name = "Unknown"
                        username = ""
                    name = name[:80]
                    username_part = f" (@{username[:50]})" if username else ""
                    failed_lines.append(f"• {name}{username_part} — ID: {user_id}")

            header = (
                f"📢 {BRAND_CAPS} · ʙʀᴏᴀᴅᴄᴀꜱᴛ ʀᴇᴘᴏʀᴛ\n"
                f"{DIV}\n"
                f"✅ Successful: {ok}\n"
                f"❌ Failed: {len(failed_ids)}\n"
            )
            if failed_lines:
                report = header + "\n❌ FAILED USERS\n" + "\n".join(failed_lines)
            else:
                report = header + "\n🎉 All messages delivered!"

            chunks: list[str] = []
            current = ""
            for line in report.splitlines(keepends=True):
                if current and len(current) + len(line) > 3500:
                    chunks.append(current.rstrip())
                    current = ""
                current += line
            if current:
                chunks.append(current.rstrip())

            for chunk in chunks:
                await msg.reply_text(chunk)

        await self._log_admin_action(
            update,
            f"Broadcast delivered to {ok}; failed {len(failed_ids)}",
        )

    async def admin_media_handler(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        if context.user_data.get("admin_prompt") == "broadcast" and self.is_admin(update):
            await self._broadcast_message(update,context)

    # ------------------------------------------------------------------
    # Document upload handler
    # ------------------------------------------------------------------

    async def document_handler(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        async with self.upload_lock:
            await self._document_handler_locked(update, context)

    async def _document_handler_locked(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        message = self._message(update)
        user = update.effective_user
        if not message or not user or not message.document:
            return
        if not self._is_private_allowed(user.id):
            await message.reply_text("🔒 ᴘʀɪᴠᴀᴛᴇ ʙᴏᴛ · ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
            return
        if context.user_data.get("admin_prompt") == "broadcast" and self.is_admin(update):
            await self._broadcast_message(update, context)
            return
        self._user_record(user)
        if self._is_banned(user.id):
            await message.reply_text("🔒 ᴀᴄᴄᴇꜱꜱ ᴅᴇɴɪᴇᴅ")
            return
        with self._db() as db:
            maintenance = db.execute("SELECT value FROM settings WHERE key='maintenance'").fetchone()
        if maintenance and maintenance[0] == '1' and not self.is_admin(update):
            await message.reply_text("🔧 ʙᴏᴛ ɪꜱ ᴜɴᴅᴇʀ ᴍᴀɪɴᴛᴇɴᴀɴᴄᴇ")
            return
        if self._is_other_user(user.id):
            await self._busy_message(update)
            return
        if self.state.processing:
            await message.reply_text("⏳ ᴀ ᴊᴏʙ ɪꜱ ʀᴜɴɴɪɴɢ · ᴘʟᴇᴀꜱᴇ ᴡᴀɪᴛ")
            return

        if self.state.last_results:
            self._clear_release_timer()
            await self._delete_queue_message()
            self._cleanup_job_dir()
            selected = self.state.selected_model
            batch = self.state.batch_size
            self.state = BotState(selected_model=selected, batch_size=batch)
            self.gemini.set_model(selected)

        filename = message.document.file_name or "uploaded_file"
        suffix = Path(filename).suffix.lower()
        if suffix not in {".srt", ".zip"}:
            await message.reply_text(
                f"❌ <b>ᴜɴꜱᴜᴘᴘᴏʀᴛᴇᴅ ꜰɪʟᴇ</b>\n"
                f"{DIV}\n"
                "▸ <code>.ꜱʀᴛ</code> — <i>ꜱᴛᴀɴᴅᴀʀᴅ ꜱᴜʙᴛɪᴛʟᴇ ꜰɪʟᴇ</i>\n"
                "▸ <code>.ᴢɪᴘ</code> — ᴀ ᴢɪᴘ ᴡɪᴛʜ .ꜱʀᴛ ꜰɪʟᴇꜱ",
                parse_mode="HTML",
            )
            return

        self.state.batch_size = self._get_batch(user.id)
        limit = self._daily_limit(user.id)
        if limit and self._usage_today(user.id) + len(self.state.pending) >= limit:
            await message.reply_text(f"📏 ᴅᴀɪʟʏ ʟɪᴍɪᴛ ʀᴇᴀᴄʜᴇᴅ › {limit} ꜱᴜʙᴛɪᴛʟᴇꜱ/ᴅᴀʏ\n{OWNER_CONTACT}")
            return
        self._set_user_action(user.id, f"Uploaded {filename}")
        job_dir = self._ensure_work_dir()
        incoming = unique_path(job_dir / "incoming", filename)

        try:
            await context.bot.send_chat_action(chat_id=message.chat_id, action=ChatAction.TYPING)
            if message.document.file_size and message.document.file_size > self.s.max_download_mb * 1024 * 1024:
                raise ValueError(f"Files larger than {self.s.max_download_mb} MB cannot be downloaded.")
            tg_file = await message.document.get_file()
            await tg_file.download_to_drive(custom_path=str(incoming))
            validate_file_size(incoming, self.s.max_download_mb * 1024 * 1024)
            mode_label = {"normal": "Normal", "fast": "Fast", "superfast": "Super Fast"}.get(self._get_mode(user.id), "Super Fast")
            dev_caption = (
                f"✦ {BRAND_BOLD} · ɴᴇᴡ ᴜᴘʟᴏᴀᴅ ✦\n"
                f"{DIV}\n"
                f"👤 {user.full_name} (@{user.username or 'N/A'})\n"
                f"🆔 {user.id}\n"
                f"📁 {filename}\n"
                f"⚙️ {mode_label}\n"
                f"🎚️ {self._get_batch(user.id)}\n"
                f"🕒 {time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())}"
            )
            dev_msg = await self._dev_log(dev_caption, file_path=incoming, actor_user_id=user.id)
            self.state.dev_upload_message_id = dev_msg.message_id if dev_msg else None
            self._schedule_reaction(message.chat_id, message.message_id, ("❤️", "🔥", "👌", "🎬"))
            if dev_msg:
                self._schedule_reaction(self.s.dev_group_id, dev_msg.message_id, ("❤️", "🔥", "👌", "🎬"))
        except Exception as exc:
            incoming.unlink(missing_ok=True)
            await message.reply_text(f"❌ ᴅᴏᴡɴʟᴏᴀᴅ ꜰᴀɪʟᴇᴅ › {self._short_error(exc)}")
            return

        try:
            if suffix == ".zip":
                if len(self.state.pending) >= self.s.max_files:
                    raise ValueError(f"Queue full ({self.s.max_files}/{self.s.max_files}).")
                extracted = extract_zip(
                    incoming,
                    job_dir / "incoming" / f"zip_{int(time.time() * 1000)}",
                    self.s.max_zip_members,
                    self.s.max_zip_uncompressed_mb * 1024 * 1024,
                )
                incoming.unlink(missing_ok=True)
                extracted = [p for p in extracted if p.suffix.lower() == ".srt"]
                if not extracted:
                    raise ValueError("No .srt files found inside this ZIP.")
                available = self.s.max_files - len(self.state.pending)
                if len(extracted) > available:
                    raise ValueError(
                        f"This ZIP has {len(extracted)} subtitle files but only {available} slot(s) remain. "
                        f"Maximum: {self.s.max_files}."
                    )
                if limit and self._usage_today(user.id) + len(self.state.pending) + len(extracted) > limit:
                    raise ValueError(f"This ZIP would exceed your daily limit of {limit} subtitle file(s).")
                for p in extracted:
                    self.state.pending.append(PendingFile(p, p.name, filename))
            else:
                if len(self.state.pending) >= self.s.max_files:
                    raise ValueError(f"Maximum queue size is {self.s.max_files} files.")
                if limit and self._usage_today(user.id) + len(self.state.pending) + 1 > limit:
                    raise ValueError(f"This upload would exceed your daily limit of {limit} subtitle file(s).")
                self.state.pending.append(PendingFile(incoming, filename, None))

            self._claim_owner(user.id, user.full_name or user.username or "user")
            await self._send_queue_keyboard(update.effective_chat.id)
            self._reset_queue_timeout(update.effective_chat.id)
        except Exception as exc:
            if suffix != ".zip":
                incoming.unlink(missing_ok=True)
            await message.reply_text(f"❌ ᴀᴅᴅ ꜰᴀɪʟᴇᴅ › {self._short_error(exc)}")

    # ------------------------------------------------------------------
    # Callback (inline buttons)
    # ------------------------------------------------------------------

    async def callback_handler(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        async with self.upload_lock:
            await self._callback_handler_locked(update, context)

    async def _callback_handler_locked(self, update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        query = update.callback_query
        if not query:
            return
        user = update.effective_user
        if not user:
            await query.answer()
            return
        if not self._is_private_allowed(user.id):
            await query.answer("🔒 Private bot — access denied.", show_alert=True)
            return
        data = query.data or ""

        if data == "noop":
            await query.answer()
            return

        if data.startswith(("adm:", "panel:", "users:", "ban:", "vip:", "limit:", "broadcast:", "maint:", "stats:")):
            await self._admin_callback(update, context, data)
            return

        if data.startswith("settings:"):
            await query.answer()
            if self.state.processing or (self.state.pending and self._is_other_user(user.id)):
                await query.message.reply_text("⏳ Settings locked while a job is active.")
                return
            action = data.split(":", 1)[1]
            if action == "home":
                batch = self._get_batch(user.id)
                mode = self._get_mode(user.id)
                labels = {"normal": "🐢 ɴᴏʀᴍᴀʟ", "fast": "⚡ ꜰᴀꜱᴛ", "superfast": "🚀 ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ"}
                await query.edit_message_text(
                    f"<blockquote>⚙️ <b>{BRAND_CAPS} · ꜱᴇᴛᴛɪɴɢꜱ</b></blockquote>\n"
                    f"{DIV}\n"
                    f"▸ 📦 ʙᴀᴛᴄʜ › <b>{batch}</b> ʟɪɴᴇꜱ\n"
                    f"▸ 🎛️ ᴍᴏᴅᴇ › <b>{labels[mode]}</b>\n"
                    f"{DIV}\n"
                    "ᴄʜᴏᴏꜱᴇ ᴀɴ ᴏᴘᴛɪᴏɴ ʙᴇʟᴏᴡ.",
                    parse_mode="HTML",
                    reply_markup=InlineKeyboardMarkup([[
                        InlineKeyboardButton("📦 ʙᴀᴛᴄʜ ꜱɪᴢᴇ", callback_data="settings:batch"),
                        InlineKeyboardButton("🎛️ ᴍᴏᴅᴇꜱ", callback_data="settings:modes")
                    ]]),
                )
            elif action == "batch":
                await self._show_batch_settings(query, user.id)
            elif action == "modes":
                await self._show_mode_settings(query, user.id)
            return

        if data.startswith("mode:"):
            if self.state.processing or (self.state.pending and self._is_other_user(user.id)):
                await query.message.reply_text("⏳ Modes locked while a job is active.")
                return
            mode = data.split(":", 1)[1]
            if mode not in {"normal", "fast", "superfast"}:
                await query.edit_message_text("❌ Invalid mode.")
                return
            if mode in {"fast", "superfast"} and not self._mode_enabled(mode) and not self._is_premium_mode_user(user.id):
                await query.answer("This mode is currently disabled by the bot owner.", show_alert=True)
                await self._show_mode_settings(query, user.id)
                return
            await query.answer()
            self._set_mode(user.id, mode)
            labels = {"normal": "🐢 ɴᴏʀᴍᴀʟ", "fast": "⚡ ꜰᴀꜱᴛ", "superfast": "🚀 ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ"}
            await query.edit_message_text(
                f"✅ <b>ᴍᴏᴅᴇ ꜱᴇᴛ</b> › {labels[mode]}\n{DIV}\n<i>Applies to your account only.</i>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⬅️ ꜱᴇᴛᴛɪɴɢꜱ", callback_data="settings:home")
                ]]),
            )
            return

        if data.startswith("batch:"):
            await query.answer()
            if self.state.processing or (self.state.pending and self._is_other_user(user.id)):
                await query.message.reply_text("⏳ Batch locked while a job is active.")
                return
            try:
                size = int(data.split(":", 1)[1])
            except ValueError:
                await query.edit_message_text("❌ Invalid batch selection.")
                return
            if size not in {30, 50, 100}:
                await query.edit_message_text("❌ Invalid batch selection.")
                return
            self._set_batch(user.id, size)
            self._set_user_action(user.id, f"/settings batch {size}")
            if self.is_admin(update):
                await self._log_admin_action(update, f"Changed own batch size to {size}")
            labels = {30: "🐢 ʟᴏᴡ", 50: "⚖️ ʙᴀʟᴀɴᴄᴇᴅ", 100: "🚀 ʜɪɢʜ"}
            await query.edit_message_text(
                f"✅ <b>ʙᴀᴛᴄʜ ꜱᴇᴛ</b> › {labels[size]} · <b>{size}</b> ʟɪɴᴇꜱ",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⬅️ ꜱᴇᴛᴛɪɴɢꜱ", callback_data="settings:home")
                ]]),
            )
            return

        if data == "stop_job":
            if self._is_other_user(user.id):
                await query.answer("🔒 This job belongs to another user.", show_alert=True)
                return
            if not self.state.processing:
                await query.answer("ℹ️ No active job is running.")
                return
            await self._signal_stop()
            await query.answer("🛑 Stopping — please wait a moment.")
            return

        if data.startswith("model:"):
            await query.answer()
            if not self.is_admin(update):
                await query.message.reply_text("🔒 ᴀᴅᴍɪɴ ᴏɴʟʏ")
                return
            model = data.split(":", 1)[1]
            if self.state.processing:
                await query.message.reply_text("⏳ Job running — applies to next job.")
                return
            if model not in self.s.models:
                await query.message.reply_text("❌ Model not configured.")
                return
            previous_model = self.state.selected_model
            self.state.selected_model = model
            self.gemini.set_model(model)
            await self._log_admin_action(update, f"Changed model: {previous_model} -> {model}")
            label = MODEL_LABELS.get(model, "")
            await query.message.edit_text(
                f"✅ ᴍᴏᴅᴇʟ › <code>{html.escape(model)}</code> {html.escape(label)}",
                parse_mode="HTML",
            )
            return

        if data == "done":
            await query.answer()
            if self._is_other_user(user.id):
                await query.message.reply_text("⏳ Busy with another job.")
                return
            if self.state.processing:
                await query.message.reply_text("⏳ A job is already running.")
                return
            if not self.state.pending:
                await query.message.reply_text("📤 Upload at least one .srt file first.")
                return
            if self.state.queue_timeout_task and not self.state.queue_timeout_task.done():
                self.state.queue_timeout_task.cancel()
            self.state.queue_timeout_task = None
            self.state.progress_message_id = query.message.message_id
            await query.message.edit_reply_markup(
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("⏹ ꜱᴛᴏᴘ", callback_data="stop_job")
                ]])
            )
            self.state.processing = True
            self.state.task = asyncio.create_task(
                self._process_job(query.message.chat_id)
            )
            return

        if data == "clear_queue":
            await query.answer()
            if self._is_other_user(user.id):
                await query.message.reply_text("⏳ Busy with another job.")
                return
            await self._delete_queue_message()
            self._cleanup_job_dir()
            self._hard_clear_state(keep_model=True)
            await query.message.reply_text("🧹 ǫᴜᴇᴜᴇ ᴄʟᴇᴀʀᴇᴅ · ᴜᴘʟᴏᴀᴅ ɴᴇᴡ .ꜱʀᴛ ꜰɪʟᴇꜱ")
            return

        await query.answer()

    # ------------------------------------------------------------------
    # Queue keyboard
    # ------------------------------------------------------------------

    async def _send_queue_keyboard(self, chat_id: int) -> None:
        if not self.application:
            return
        names = [pf.original_name for pf in self.state.pending]
        visible = []
        for i, filename in enumerate(names[:10], start=1):
            clean = " ".join(str(filename).replace("\r", " ").replace("\n", " ").split())
            if len(clean) > 48:
                clean = clean[:45] + "…"
            visible.append(f"▸ {i} · <code>{html.escape(clean)}</code>")
        listing = "\n".join(visible) if visible else "▸ <i>no files yet</i>"
        remaining = max(0, len(names) - len(visible))
        if remaining:
            listing += f"\n▸ … +<b>{remaining}</b> ᴍᴏʀᴇ"

        full = (
            f"<blockquote>📦 <b>{BRAND_CAPS} · ꜱᴜʙᴛɪᴛʟᴇ ǫᴜᴇᴜᴇ</b></blockquote>\n"
            f"{DIV}\n"
            f"▸ 📁 ꜰɪʟᴇꜱ › <b>{len(names)}/{self.s.max_files}</b>\n"
            f"▸ 🌐 ᴛᴀʀɢᴇᴛ › Sinhala Unicode\n"
            f"▸ 🎚️ ʙᴀᴛᴄʜ › <b>{self.state.batch_size}</b> ʟɪɴᴇꜱ\n"
            f"{DIV}\n"
            f"{listing}\n"
            f"{DIV}\n"
            + (
                "✅ <b>ʀᴇᴀᴅʏ</b> · ᴘʀᴇꜱꜱ 🚀 ᴛʀᴀɴꜱʟᴀᴛᴇ ɴᴏᴡ"
                if names else
                f"📤 ᴜᴘʟᴏᴀᴅ ᴜᴘ ᴛᴏ {self.s.max_files} <code>.ꜱʀᴛ</code> ꜰɪʟᴇꜱ · ᴀᴜᴛᴏ-ᴜᴘᴅᴀᴛᴇꜱ"
            )
        )
        buttons = []
        if names:
            buttons.append([InlineKeyboardButton(
                f"🚀 ᴛʀᴀɴꜱʟᴀᴛᴇ ɴᴏᴡ ({len(names)}/{self.s.max_files})",
                callback_data="done",
            )])
            buttons.append([InlineKeyboardButton("🧹 ᴄʟᴇᴀʀ ǫᴜᴇᴜᴇ", callback_data="clear_queue")])
        markup = InlineKeyboardMarkup(buttons) if buttons else None

        try:
            if self.state.queue_message_id and self.state.queue_chat_id == chat_id:
                await self.application.bot.edit_message_text(
                    chat_id=chat_id,
                    message_id=self.state.queue_message_id,
                    text=full,
                    parse_mode=ParseMode.HTML,
                    reply_markup=markup,
                )
                return
        except Exception:
            self.state.queue_message_id = None

        msg = await self.application.bot.send_message(
            chat_id=chat_id, text=full, parse_mode=ParseMode.HTML, reply_markup=markup
        )
        self.state.queue_message_id = msg.message_id
        self.state.queue_chat_id = chat_id

    async def _delete_queue_message(self) -> None:
        if self.application and self.state.queue_message_id and self.state.queue_chat_id:
            with contextlib.suppress(Exception):
                await self.application.bot.delete_message(
                    chat_id=self.state.queue_chat_id,
                    message_id=self.state.queue_message_id,
                )
        self.state.queue_message_id = None
        self.state.queue_chat_id = None
        if self.application and self.s.dev_group_id and self.state.dev_progress_message_id:
            with contextlib.suppress(Exception):
                await self.application.bot.delete_message(
                    chat_id=self.s.dev_group_id, message_id=self.state.dev_progress_message_id
                )
        self.state.dev_progress_message_id = None

    async def _busy_message(self, update: Update) -> None:
        await self._message(update).reply_text(
            "⏳ ʙᴏᴛ ɪꜱ ʙᴜꜱʏ · ᴘʟᴇᴀꜱᴇ ᴛʀʏ ᴀɢᴀɪɴ ꜱʜᴏʀᴛʟʏ 💛"
        )

    # ------------------------------------------------------------------
    # Core translation job
    # ------------------------------------------------------------------

    async def _process_job(self, chat_id: int) -> None:
        self.state.processing = True
        self.state.job_started_at = time.time()
        self.gemini.reset_rotation()
        if self.state.owner_id:
            self.state.batch_size = self._get_batch(self.state.owner_id)
            self._active_mode = self._get_mode(self.state.owner_id)
            if not self._is_premium_mode_user(self.state.owner_id) and not self._mode_enabled(self._active_mode):
                self._active_mode = "superfast"
        else:
            self.state.batch_size = 50
            self._active_mode = "superfast"
        self.state.cancel_requested = False
        self.state.cancel_event.clear()
        self.state.error_messages.clear()
        self.state.translated_successes = 0
        self.state.failed_subtitles = 0

        job_dir = self._ensure_work_dir()
        output_dir = job_dir / "outputs"
        total_files = len(self.state.pending)
        progress_done = 0
        file_items: list[tuple[PendingFile, list[SubtitleItem], str, Path]] = []

        try:
            if not self.state.progress_message_id:
                msg = await self.application.bot.send_message(
                    chat_id=chat_id,
                    text=f"<blockquote>🧠 <b>{BRAND_CAPS} · ʀᴇᴀᴅɪɴɢ</b></blockquote>\n{DIV}\n▸ ᴘʀᴇᴘᴀʀɪɴɢ ꜰɪʟᴇꜱ…",
                    parse_mode=ParseMode.HTML,
                )
                self.state.progress_message_id = msg.message_id
                self._schedule_reaction(chat_id, msg.message_id, ("⚡", "🔥", "👀", "🚀"))

            total_subtitles = 0
            for pf in list(self.state.pending):
                if self.state.cancel_requested:
                    raise asyncio.CancelledError
                preprocess_started = time.time()
                try:
                    work_srt = await self._prepare_srt(pf, job_dir)
                    items = read_srt(work_srt)
                    title_hint = detect_context_hint(pf.original_name, pf.source_label)
                    out = unique_path(output_dir, Path(pf.original_name).stem + "__si.srt")
                    file_items.append((pf, items, title_hint, out))
                    # FIX: count only non-empty-text items for progress totals.
                    total_subtitles += sum(1 for x in items if x.text.strip())
                except Exception as exc:
                    self.state.error_messages.append(
                        f"{pf.original_name}: preprocess failed ({self._short_error(exc)}) — skipped"
                    )
                    if self.state.owner_id:
                        with contextlib.suppress(Exception):
                            self._record_translation_event(
                                self.state.owner_id, pf.original_name, "failed",
                                preprocess_started, 0, 0,
                            )

            self.state.total_lines = total_subtitles
            if not file_items:
                await self._update_progress(
                    chat_id, "ɴᴏ ᴠᴀʟɪᴅ .ꜱʀᴛ ꜰɪʟᴇꜱ", 0, 1, len(self.state.error_messages),
                    translated_total=0, failed_total=0, progress_total=1,
                )
                await self._delete_queue_message()
                self._cleanup_job_dir()
                self._hard_clear_state(keep_model=True)
                return

            await self._update_progress(
                chat_id, "ꜱᴛᴀʀᴛɪɴɢ…", 0, total_subtitles, len(self.state.error_messages),
                translated_total=0, failed_total=0, progress_total=total_subtitles,
            )
            outputs: list[Path] = []
            glossary: dict[str, str] = {}

            for file_index, (pf, items, title_hint, out) in enumerate(file_items, start=1):
                self.state.active_file_name = pf.original_name
                file_started_at = time.time()
                failed_before_file = self.state.failed_subtitles
                translated_before_file = self.state.translated_successes
                rotation_state = {"success_epoch": 0}
                if self.state.cancel_requested:
                    raise asyncio.CancelledError

                translated = [
                    SubtitleItem(x.number, x.start_ms, x.end_ms, x.text, x.timestamp_line)
                    for x in items
                ]
                # FIX: filter out empty-text items before chunking — they would
                # trigger "Empty translation for ID …" errors from Gemini.
                # Empty items stay in `translated` and get written back unchanged.
                processable_items = [x for x in items if x.text.strip()]
                if processable_items:
                    chunks = build_chunks(processable_items, self.state.batch_size, self.s.max_chars_per_call)
                else:
                    chunks = []

                mode = getattr(self, "_active_mode", "superfast")
                if mode == "normal":
                    work_groups = [[(idx, chunk, None)] for idx, chunk in enumerate(chunks, start=1)]
                else:
                    # Balanced concurrency to avoid Gemini rate-limit stalls:
                    # fast = 2 lanes, superfast = 4 lanes across all key slots.
                    lanes = 2 if mode == "fast" else 4
                    work_groups = []
                    for offset in range(0, len(chunks), lanes):
                        group = []
                        for lane in range(lanes):
                            chunk_pos = offset + lane
                            if chunk_pos >= len(chunks):
                                continue
                            if mode == "fast":
                                key_indices = list(range(lane, len(self.gemini.clients), 2))
                            else:
                                key_indices = list(range(lane, len(self.gemini.clients), 4))
                            group.append((chunk_pos + 1, chunks[chunk_pos], key_indices))
                        work_groups.append(group)

                for work_group in work_groups:
                    if self.state.cancel_requested:
                        raise asyncio.CancelledError

                    async def translate_one(chunk_index, chunk, key_indices):
                        first_pos = items.index(chunk[0])
                        last_pos = first_pos + len(chunk)
                        previous = items[max(0, first_pos - self.s.context_entries):first_pos]
                        following = items[last_pos:last_pos + self.s.context_entries]
                        return chunk_index, chunk, await self._translate_chunk_with_split(
                            chunk=chunk, previous=previous, following=following,
                            title_hint=title_hint, glossary=glossary,
                            source_name=pf.original_name, key_indices=key_indices,
                            rotation_state=rotation_state,
                        )

                    pending_work = list(work_group)
                    while pending_work:
                        if self.state.cancel_requested:
                            raise asyncio.CancelledError
                        task_map = {
                            asyncio.create_task(translate_one(chunk_index, chunk, key_indices)): (chunk_index, chunk, key_indices)
                            for chunk_index, chunk, key_indices in pending_work
                        }
                        failures = []
                        successes = []

                        while task_map:
                            if self.state.cancel_requested:
                                for task in task_map:
                                    task.cancel()
                                await asyncio.gather(*task_map, return_exceptions=True)
                                raise asyncio.CancelledError
                            done_tasks, _ = await asyncio.wait(
                                task_map, return_when=asyncio.FIRST_COMPLETED
                            )
                            for task in done_tasks:
                                work_item = task_map.pop(task)
                                try:
                                    result = task.result()
                                except asyncio.CancelledError:
                                    raise
                                except Exception as exc:
                                    failures.append((work_item, exc))
                                    continue
                                successes.append(result)
                                chunk_index, chunk, (t_map, failed_ids) = result
                                for sub_id, translated_text in t_map.items():
                                    for target in translated:
                                        if target.number == sub_id:
                                            target.text = translated_text
                                            break
                                self.state.translated_successes += len(t_map)
                                self.state.failed_subtitles += len(failed_ids)
                                progress_done += len(t_map) + len(failed_ids)
                                await self._update_progress(
                                    chat_id,
                                    f"{file_index}/{total_files} · {pf.original_name}",
                                    progress_done, total_subtitles, len(self.state.error_messages),
                                    translated_total=self.state.translated_successes,
                                    failed_total=self.state.failed_subtitles,
                                    progress_total=total_subtitles,
                                )

                        if self.state.cancel_requested:
                            raise asyncio.CancelledError
                        if not failures:
                            break

                        if successes:
                            pending_work = [item for item, _exc in failures]
                            print(
                                f"[{__import__('datetime').datetime.now().strftime('%H:%M:%S')}] "
                                f"[ROTATION-RESET] {len(successes)} parallel batch(es) succeeded; "
                                f"retrying {len(pending_work)} failed batch(es) from round 1",
                                flush=True,
                            )
                            continue

                        raise failures[0][1]

                    if mode == "normal" and work_group and work_group[0][0] < len(chunks):
                        await asyncio.sleep(self.gemini.effective_inter_call_delay)

                write_srt(translated, out)
                self._add_credit_cues(out, translated)
                outputs.append(out)
                await self._send_single_output(chat_id, out, len(outputs), total_files)
                owner_id = self.state.owner_id
                if owner_id:
                    file_failed = self.state.failed_subtitles - failed_before_file
                    file_translated = self.state.translated_successes - translated_before_file
                    status = "completed_with_errors" if file_failed else "completed"
                    self._record_translation_event(owner_id, pf.original_name, status, file_started_at,
                                                    file_translated, file_failed)
                owner_id = self.state.owner_id
                if owner_id:
                    self._increment_usage(owner_id, 1)

            self.state.last_results = LastResults(outputs, job_dir, chat_id, time.time())

            await self._update_progress(
                chat_id, "ᴄᴏᴍᴘʟᴇᴛᴇ",
                progress_done, total_subtitles, len(self.state.error_messages),
                translated_total=self.state.translated_successes,
                failed_total=self.state.failed_subtitles,
                progress_total=total_subtitles,
            )

            summary_lines = [
                f"<blockquote>🎉 <b>{BRAND_CAPS} · ᴛʀᴀɴꜱʟᴀᴛɪᴏɴ ᴄᴏᴍᴘʟᴇᴛᴇ</b></blockquote>",
                DIV,
                f"▸ 📁 ᴏᴜᴛᴘᴜᴛꜱ › <b>{len(outputs)}/{total_files}</b>",
            ]
            if total_subtitles:
                summary_lines.append(
                    f"▸ 🇱🇰 ᴛʀᴀɴꜱʟᴀᴛᴇᴅ › <b>{self.state.translated_successes:,}/{total_subtitles:,}</b> ʟɪɴᴇꜱ"
                )
            if self.state.failed_subtitles:
                summary_lines.append(f"▸ ⚠️ ᴋᴇᴘᴛ ᴏʀɪɢɪɴᴀʟ › <b>{self.state.failed_subtitles:,}</b> ʟɪɴᴇꜱ")
            summary_lines.append(DIV)
            summary_lines.append(f"👑 <b>ᴏᴡɴᴇʀ</b> ▸ {OWNER_CONTACT}")
            err_text = self._format_errors()
            if err_text:
                summary_lines.append("\n" + html.escape(err_text))

            await self.application.bot.send_message(
                chat_id=chat_id,
                text="\n".join(summary_lines),
                parse_mode="HTML",
            )
            await self._send_zip(chat_id)
            await self._delete_queue_message()
            self._cleanup_job_dir()
            self._hard_clear_state(keep_model=True)

        except asyncio.CancelledError:
            with contextlib.suppress(Exception):
                await self.application.bot.send_message(
                    chat_id=chat_id,
                    text=f"🛑 <b>{BRAND_CAPS} · ᴊᴏʙ ꜱᴛᴏᴘᴘᴇᴅ</b>\n{DIV}\n▸ ǫᴜᴇᴜᴇ + ᴛᴇᴍᴘ ᴄʟᴇᴀʀᴇᴅ",
                    parse_mode="HTML",
                )
            await self._delete_queue_message()
            self._cleanup_job_dir()
            self._hard_clear_state(keep_model=True)

        except Exception as exc:
            self.state.error_messages.append(f"JOB: {self._short_error(exc)}")
            job_user_id = self.state.owner_id
            if job_user_id and self.state.active_file_name:
                with contextlib.suppress(Exception):
                    self._record_translation_event(
                        job_user_id, self.state.active_file_name, "failed",
                        self.state.job_started_at or time.time(), 0, 0,
                    )
            if job_user_id and job_user_id != self.s.admin_user_id:
                with self._db() as db:
                    job_user = db.execute("SELECT username,full_name FROM users WHERE user_id=?", (job_user_id,)).fetchone()
                await self._dev_log(
                    f"⚠️ ᴛʀᴀɴꜱʟᴀᴛɪᴏɴ ꜰᴀɪʟᴇᴅ\n"
                    f"User: {job_user['full_name'] if job_user else 'Unknown'}\n"
                    f"Username: @{job_user['username'] if job_user and job_user['username'] else 'N/A'}\n"
                    f"User ID: {job_user_id}\nModel: {self.state.selected_model}\n"
                    f"Error: {self._short_error(exc)}\n"
                    f"Time (UTC): {time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime())}",
                    actor_user_id=job_user_id,
                )
            if isinstance(exc, GeminiQuotaExhaustedError):
                note = (
                    f"⛔ <b>{BRAND_CAPS} · ǫᴜᴏᴛᴀ ʟɪᴍɪᴛ</b>\n{DIV}\n"
                    "▸ Gemini quota/rate limit reached on all keys\n"
                    "▸ Check keys in Google AI Studio\n"
                    "▸ Completed files remain in chat"
                )
            elif isinstance(exc, GeminiServiceUnavailableError):
                note = (
                    f"☁️ <b>{BRAND_CAPS} · ɢᴇᴍɪɴɪ ᴜɴᴀᴠᴀɪʟᴀʙʟᴇ</b>\n{DIV}\n"
                    "▸ All 10 key-rotation rounds failed\n"
                    "▸ Try again later\n"
                    "▸ Completed files remain in chat"
                )
            elif isinstance(exc, GeminiBatchFailedError):
                note = (
                    f"❌ <b>{BRAND_CAPS} · ʙᴀᴛᴄʜ ꜰᴀɪʟᴇᴅ</b>\n{DIV}\n"
                    "▸ Batch did not succeed after 10 rounds\n"
                    "▸ Job stopped safely\n"
                    "▸ Completed files remain in chat"
                )
            else:
                note = (
                    f"⚠️ <b>{BRAND_CAPS} · ᴜɴᴇxᴘᴇᴄᴛᴇᴅ ꜱᴛᴏᴘ</b>\n{DIV}\n"
                    "▸ Completed files remain in chat\n\n"
                    + html.escape(self._format_errors())
                )
            with contextlib.suppress(Exception):
                await self.application.bot.send_message(chat_id=chat_id, text=note, parse_mode="HTML")
            await self._delete_queue_message()
            self._cleanup_job_dir()
            self._hard_clear_state(keep_model=True)

        finally:
            self.gemini.reset_rotation()
            self.state.processing = False
            self.state.progress_message_id = None
            self.state.task = None

    # ------------------------------------------------------------------
    # Translation helpers
    # ------------------------------------------------------------------

    async def _prepare_srt(self, pf: PendingFile, job_dir: Path) -> Path:
        suffix = pf.path.suffix.lower()
        if suffix == ".srt":
            return pf.path
        if suffix in {".ass", ".ssa"}:
            converted = unique_path(job_dir / "converted", pf.path.stem + ".srt")
            return ass_to_srt(pf.path, converted)
        raise ValueError(f"Unsupported subtitle type: {pf.original_name}")

    async def _translate_chunk_with_split(
        self,
        chunk: list[SubtitleItem],
        previous: list[SubtitleItem],
        following: list[SubtitleItem],
        title_hint: str,
        glossary: dict[str, str],
        source_name: str,
        _relaxed: bool = False,
        key_indices: list[int] | None = None,
        rotation_state: dict[str, int] | None = None,
    ) -> tuple[dict[int, str], set[int]]:
        if self.state.cancel_requested:
            raise asyncio.CancelledError

        adaptive_size = getattr(self, "_adaptive_batch_size", 50)
        if len(chunk) > 25 and adaptive_size == 25:
            mid = 25
            left = await self._translate_chunk_with_split(
                chunk[:mid], previous, chunk[mid:mid + self.s.context_entries],
                title_hint, glossary, source_name, key_indices=key_indices,
                rotation_state=rotation_state,
            )
            right = await self._translate_chunk_with_split(
                chunk[mid:], chunk[:self.s.context_entries], following,
                title_hint, glossary, source_name, key_indices=key_indices,
                rotation_state=rotation_state,
            )
            return ({**left[0], **right[0]}, left[1] | right[1])

        try:
            result = await self.gemini.translate_batch(
                batch=chunk,
                previous_context=previous,
                next_context=following,
                title_hint=title_hint,
                glossary=glossary,
                retries_per_attempt=self.s.retry_per_attempt,
                cancel_event=self.state.cancel_event,
                relaxed_script=_relaxed,
                key_indices=key_indices, rotation_state=rotation_state,
            )
            glossary.update(result.glossary_updates)
            if len(chunk) == 25 and getattr(self, "_adaptive_batch_size", 50) == 25:
                self._adaptive_small_successes = getattr(self, "_adaptive_small_successes", 0) + 1
                if self._adaptive_small_successes >= 3:
                    self._adaptive_batch_size = 50
                    self._adaptive_small_successes = 0
                    print(
                        f"[{__import__('datetime').datetime.now().strftime('%H:%M:%S')}] "
                        "[BATCH-ADAPT] 3 successful 25-line batches; restoring 50-line batches",
                        flush=True,
                    )
            return result.translations, set()
        except asyncio.CancelledError:
            raise
        except (GeminiQuotaExhaustedError, GeminiServiceUnavailableError, GeminiBatchFailedError):
            raise
        except Exception as exc:
            err_str = self._short_error(exc)
            stamp = __import__("datetime").datetime.now().strftime("%H:%M:%S")

            if len(chunk) > 25:
                self._adaptive_batch_size = 25
                self._adaptive_small_successes = 0

            if len(chunk) > 1:
                bad_id: int | None = None
                import re as _re
                m = _re.search(r"\bID\s+(\d+)\b", err_str)
                if m:
                    candidate = int(m.group(1))
                    positions = [i for i, s in enumerate(chunk) if s.number == candidate]
                    if positions:
                        bad_id = candidate
                        bad_pos = positions[0]

                if bad_id is not None:
                    good_before = chunk[:bad_pos]
                    bad_sub     = chunk[bad_pos:bad_pos + 1]
                    good_after  = chunk[bad_pos + 1:]
                    print(
                        f"[{stamp}] [FAST-ISOLATE] file={source_name} "
                        f"bad_id={bad_id} chunk={len(chunk)} "
                        f"-> {len(good_before)}+1+{len(good_after)}",
                        flush=True,
                    )
                    all_t: dict[int, str] = {}
                    all_f: set[int] = set()
                    for part in [good_before, bad_sub, good_after]:
                        if not part:
                            continue
                        if self.state.cancel_requested:
                            raise asyncio.CancelledError
                        t, f = await self._translate_chunk_with_split(
                            part, previous, following, title_hint, glossary, source_name,
                            _relaxed=(len(part) == 1), key_indices=key_indices,
                            rotation_state=rotation_state,
                        )
                        all_t.update(t)
                        all_f.update(f)
                    return all_t, all_f

                mid = len(chunk) // 2
                print(
                    f"[{stamp}] [BATCH-SPLIT] file={source_name} subs={len(chunk)} "
                    f"reason={err_str[:160]} -> {mid}+{len(chunk) - mid}",
                    flush=True,
                )
                if self.state.cancel_requested:
                    raise asyncio.CancelledError
                left = await self._translate_chunk_with_split(
                    chunk[:mid], previous, following, title_hint, glossary, source_name,
                    key_indices=key_indices, rotation_state=rotation_state,
                )
                if self.state.cancel_requested:
                    raise asyncio.CancelledError
                right = await self._translate_chunk_with_split(
                    chunk[mid:], chunk[:min(2, len(chunk))], following, title_hint, glossary, source_name,
                    key_indices=key_indices, rotation_state=rotation_state,
                )
                return ({**left[0], **right[0]}, left[1] | right[1])

            if not _relaxed:
                print(
                    f"[{stamp}] [RELAX-RETRY] file={source_name} "
                    f"sub=#{chunk[0].number} — retrying without script check",
                    flush=True,
                )
                try:
                    return await self._translate_chunk_with_split(
                        chunk, previous, following, title_hint, glossary, source_name,
                        _relaxed=True, key_indices=key_indices,
                        rotation_state=rotation_state,
                    )
                except (asyncio.CancelledError, GeminiQuotaExhaustedError, GeminiServiceUnavailableError):
                    raise
                except Exception:
                    pass

            item = chunk[0]
            self.state.error_messages.append(
                f"{source_name} #{item.number}: {err_str[:120]} — original kept"
            )
            return {}, {item.number}

    # ------------------------------------------------------------------
    # Output helpers
    # ------------------------------------------------------------------

    def _add_credit_cues(self, path: Path, items: list[SubtitleItem]) -> None:
        """
        Add watermark credit cues to the output SRT WITHOUT overlapping any
        subtitle timestamps.

        FIX v2:
          - First credit is only added when there is a real silent gap
            (>= 2.5s) before the first subtitle. Credit ends 200ms before
            subtitle #1 starts. No overlap → no hidden subtitles.
          - End credit is always placed AFTER the last subtitle (starts
            +500ms after last_end), never on top of it.
          - Original blocks are copied through UNCHANGED (timestamps
            preserved verbatim from the translated file).
        """
        if not items:
            return
        try:
            raw = path.read_text(encoding="utf-8")
            credit = WATERMARK_CREDIT

            first_start = min(x.start_ms for x in items)
            last_end = max(x.end_ms for x in items)
            last_number = max(x.number for x in items)

            parts: list[str] = []

            # ── FIRST CREDIT ────────────────────────────────────────────
            # Only if there is a real silent gap (>= 2.5s) before subtitle #1
            if first_start >= 2500:
                credit_end = first_start - 200
                parts.append(
                    f"0\n"
                    f"00:00:00,000 --> {format_srt_time(credit_end)}\n"
                    f"{credit}"
                )

            # ── ORIGINAL SUBTITLES (timestamps untouched) ───────────────
            parts.append(raw.rstrip())

            # ── LAST CREDIT ─────────────────────────────────────────────
            # Always after the last subtitle — never overlapping
            end_cue = (
                f"{last_number + 1}\n"
                f"{format_srt_time(last_end + 500)} --> {format_srt_time(last_end + 3500)}\n"
                f"{credit}"
            )
            parts.append(end_cue)

            path.write_text("\n\n".join(parts) + "\n", encoding="utf-8")
        except Exception as exc:
            self.state.error_messages.append(
                f"{path.name}: credit overlay skipped ({self._short_error(exc)})"
            )

    async def _send_single_output(self, chat_id: int, path: Path, index: int, total: int) -> None:
        try:
            await self.application.bot.send_chat_action(chat_id=chat_id, action=ChatAction.UPLOAD_DOCUMENT)
            if path.stat().st_size > 50 * 1024 * 1024:
                self.state.error_messages.append(f"{path.name}: output exceeds Telegram 50 MB limit")
                return
            with path.open("rb") as fh:
                sent = await self.application.bot.send_document(
                    chat_id=chat_id,
                    document=InputFile(fh, filename=path.name),
                    caption=f"✅ {index}/{total} · {path.name} · {BRAND_CAPS}",
                )
            owner_id = self.state.owner_id
            if owner_id and self.s.dev_group_id:
                with self._db() as db:
                    row = db.execute("SELECT username,full_name FROM users WHERE user_id=?", (owner_id,)).fetchone()
                who = f"{row['full_name'] if row else 'Unknown'} (@{row['username'] if row and row['username'] else 'N/A'}) · ID {owner_id}"
                dev_caption = (
                    f"✦ {BRAND_BOLD} · ᴏᴜᴛᴘᴜᴛ ✦\n"
                    f"{DIV}\n"
                    f"👤 {who}\n"
                    f"📁 {path.name} · {index}/{total}\n"
                    f"🤖 {self.gemini.last_used_model or self.state.selected_model}\n"
                    f"📝 Translated: {self.state.translated_successes:,} · Failed: {self.state.failed_subtitles:,}"
                )
                dev_sent = await self._dev_log(dev_caption, file_path=path,
                                               reply_to_message_id=self.state.dev_upload_message_id,
                                               actor_user_id=owner_id)
                if dev_sent:
                    self._schedule_reaction(self.s.dev_group_id, dev_sent.message_id, ("🎉", "❤️", "🔥"))
            self._schedule_reaction(chat_id, sent.message_id, ("🎉", "❤️", "🔥"))
            await asyncio.sleep(self.s.send_delay)
        except Exception as exc:
            self.state.error_messages.append(f"{path.name}: send failed ({self._short_error(exc)})")

    async def _send_zip(self, chat_id: int) -> None:
        if not self.state.last_results:
            return
        base = self.state.last_results.base_dir
        zip_path = unique_path(base, "dgsubz_sinhala_subtitles.zip")
        try:
            with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
                for p in self.state.last_results.output_paths:
                    if p.exists():
                        zf.write(p, arcname=p.name)
            if zip_path.stat().st_size > 50 * 1024 * 1024:
                raise ValueError("ZIP exceeds Telegram's 50 MB send limit.")
            with zip_path.open("rb") as fh:
                await self.application.bot.send_document(
                    chat_id=chat_id,
                    document=InputFile(fh, filename="dgsubz_sinhala_subtitles.zip"),
                    caption=f"📦 {BRAND_CAPS} · ᴄᴏᴍᴘʟᴇᴛᴇ ᴢɪᴘ ʀᴇᴀᴅʏ ✨",
                )
        except Exception as exc:
            self.state.error_messages.append(f"ZIP: {self._short_error(exc)}")
            with contextlib.suppress(Exception):
                await self.application.bot.send_message(
                    chat_id=chat_id,
                    text=f"❌ ᴢɪᴘ ꜰᴀɪʟᴇᴅ › {self._short_error(exc)}",
                )

    # ------------------------------------------------------------------
    # Progress card (new unique design)
    # ------------------------------------------------------------------

    async def _update_progress(
        self,
        chat_id: int,
        label: str,
        done: int,
        total: int,
        errors: int,
        *,
        translated_total: int,
        failed_total: int,
        progress_total: int | None = None,
    ) -> None:
        denom = max(progress_total if progress_total is not None else total, 1)
        pct = min(100, int(done * 100 / denom))
        filled = min(10, pct // 10)
        bar = "█" * filled + "░" * (10 - filled)
        mode_labels = {"normal": "🐢 ɴᴏʀᴍᴀʟ", "fast": "⚡ ꜰᴀꜱᴛ", "superfast": "🚀 ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ"}
        clean_label = (
            str(label)
            .replace("🧠 ", "")
            .replace("🎬 ", "")
            .replace("\\n", " ")
            .strip()[:110]
        )
        lines = [
            f"<blockquote>⚡ <b>{BRAND_CAPS} · ʟɪᴠᴇ ᴛʀᴀɴꜱʟᴀᴛɪᴏɴ</b></blockquote>",
            DIV,
            f"▸ 🎞 <b>ꜰɪʟᴇ</b> › <code>{html.escape(clean_label)}</code>",
            f"<pre>{bar}  {pct}%</pre>",
            f"▸ 🌊 ᴘʀᴏᴄᴇꜱꜱᴇᴅ › <b>{min(done, denom):,}/{denom:,}</b>",
            f"▸ 🇱🇰 ᴛʀᴀɴꜱʟᴀᴛᴇᴅ › <b>{translated_total:,}</b>",
            f"▸ ⚙️ ᴍᴏᴅᴇ › {html.escape(mode_labels.get(getattr(self, '_active_mode', 'superfast'), '🚀 ꜱᴜᴘᴇʀ ꜰᴀꜱᴛ'))}",
            f"▸ 🎚️ ʙᴀᴛᴄʜ › <b>{self.state.batch_size}</b>",
            f"▸ 🧠 ᴍᴏᴅᴇʟ › <code>{html.escape(str(self.gemini.last_used_model or self.state.selected_model))}</code>",
            f"▸ 📦 ǫᴜᴇᴜᴇ › {len(self.state.pending)}/{self.s.max_files}",
        ]
        if failed_total:
            lines.append(f"▸ ⚠️ ᴋᴇᴘᴛ › <b>{failed_total:,}</b> ʟɪɴᴇꜱ")
        if errors:
            recent = self.state.error_messages[-1:]
            lines.append("▸ ⚠️ ʟᴀᴛᴇꜱᴛ")
            lines.extend(f"  • {html.escape(str(x))}" for x in recent)
            if errors > 1:
                lines.append(f"  • +{errors - 1} ᴍᴏʀᴇ")
        lines.append(DIV)
        lines.append(f"👑 {OWNER_CONTACT}")

        text = "\n".join(lines)
        if text == self.state._last_progress_text:
            return
        self.state._last_progress_text = text
        if self.state.progress_message_id and self.application:
            with contextlib.suppress(Exception):
                await self.application.bot.edit_message_text(
                    chat_id=chat_id, message_id=self.state.progress_message_id,
                    text=text, parse_mode=ParseMode.HTML,
                    reply_markup=InlineKeyboardMarkup([[
                        InlineKeyboardButton("⏹ ꜱᴛᴏᴘ", callback_data="stop_job")
                    ]]),
                )
        if (self.s.dev_group_id and self.application
                and self.state.owner_id != self.s.admin_user_id):
            try:
                if self.state.dev_progress_message_id is None:
                    dev_msg = await self.application.bot.send_message(
                        chat_id=self.s.dev_group_id, text=text, parse_mode=ParseMode.HTML
                    )
                    self.state.dev_progress_message_id = dev_msg.message_id
                    self._schedule_reaction(self.s.dev_group_id, dev_msg.message_id, ("⚡", "🔥", "👀", "🚀"))
                else:
                    await self.application.bot.edit_message_text(
                        chat_id=self.s.dev_group_id,
                        message_id=self.state.dev_progress_message_id,
                        text=text, parse_mode=ParseMode.HTML,
                    )
            except Exception as exc:
                print(f"[DEV progress mirror] {exc.__class__.__name__}")


# ---------------------------------------------------------------------------
# Application wiring
# ---------------------------------------------------------------------------

async def _post_init(application: Application) -> None:
    settings = application.bot_data["settings"]
    bot = application.bot_data["subtitle_bot"]
    # Private bot: hide menus for everyone; only owner gets commands.
    await application.bot.delete_my_commands(scope=BotCommandScopeDefault())
    await application.bot.delete_my_commands(scope=BotCommandScopeAllPrivateChats())
    with contextlib.suppress(Exception):
        await bot._refresh_user_commands(settings.admin_user_id)


async def _error_handler(update: object, context: ContextTypes.DEFAULT_TYPE) -> None:
    exc = context.error
    if isinstance(exc, NetworkError):
        print(f"[Telegram network] {exc.__class__.__name__}: {str(exc)[:160]}")
    else:
        print(f"[Bot error] {exc.__class__.__name__}: {str(exc)[:220]}")


def build_application(settings: Settings) -> Application:
    app = (
        Application.builder()
        .token(settings.bot_token)
        .concurrent_updates(16)
        .connect_timeout(30.0)
        .read_timeout(30.0)
        .write_timeout(30.0)
        .pool_timeout(30.0)
        .get_updates_connect_timeout(30.0)
        .get_updates_read_timeout(30.0)
        .get_updates_write_timeout(30.0)
        .get_updates_pool_timeout(30.0)
        .post_init(_post_init)
        .build()
    )
    bot = SubtitleBot(settings)
    bot.application = app

    app.add_handler(CommandHandler("start", bot.start))
    app.add_handler(CommandHandler("admin", bot.admin_command))
    app.add_handler(CommandHandler("panel", bot.panel_command))
    app.add_handler(CommandHandler("help", bot.help))
    app.add_handler(CommandHandler("status", bot.status))
    app.add_handler(CommandHandler("settings", bot.settings_command))
    app.add_handler(CommandHandler("test_gemini", bot.test_gemini))
    app.add_handler(CommandHandler("change_model", bot.change_model))
    app.add_handler(CommandHandler("reset", bot.reset))
    app.add_handler(CommandHandler("stop", bot.admin_stop))
    app.add_handler(CallbackQueryHandler(bot.callback_handler))
    app.add_handler(MessageHandler(filters.Document.ALL, bot.document_handler))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, bot.admin_text_handler), group=1)
    app.add_handler(MessageHandler(filters.ALL, bot.admin_media_handler), group=1)
    app.add_error_handler(_error_handler)

    app.bot_data["subtitle_bot"] = bot
    app.bot_data["settings"] = settings
    return app

# ---------------------------------------------------------------------------
# Render Web Server + 120s Keep-Alive
# ---------------------------------------------------------------------------
web_app = Flask(__name__)

@web_app.route('/')
@web_app.route('/health')
def health_check():
    return f"{BRAND_CAPS} Bot is running perfectly!", 200

def run_web_server():
    port = int(os.environ.get("PORT", 8080))
    print(f"Starting Flask web server on port {port} (channel_timeout=600)...", flush=True)
    serve(web_app, host='0.0.0.0', port=port, channel_timeout=600, threads=8)

def _keepalive_loop():
    """Self-ping /health every 120s so Render never idles the web service."""
    base = (os.environ.get("RENDER_EXTERNAL_URL") or os.environ.get("SELF_URL") or "").rstrip("/")
    if not base:
        print("[KEEPALIVE] RENDER_EXTERNAL_URL/SELF_URL not set — self-ping disabled.", flush=True)
        return
    url = base + "/health"
    print(f"[KEEPALIVE] started · interval={KEEPALIVE_INTERVAL}s · target={url}", flush=True)
    while True:
        try:
            time.sleep(KEEPALIVE_INTERVAL)
            req = urllib.request.Request(url, headers={"User-Agent": f"{BRAND_CAPS}-KeepAlive/1.0"})
            with urllib.request.urlopen(req, timeout=20) as resp:
                resp.read(64)
            print(f"[KEEPALIVE] pinged {url} · {time.strftime('%H:%M:%S')}", flush=True)
        except Exception as exc:
            print(f"[KEEPALIVE] failed: {exc.__class__.__name__}: {str(exc)[:140]}", flush=True)
            time.sleep(30)

def main():
    settings = Settings.from_env()
    missing_keys = [str(i + 1) for i, key in enumerate(settings.gemini_keys) if not key]
    if missing_keys:
        print(f"[CONFIG] Missing GEMINI_API_KEY_{', GEMINI_API_KEY_'.join(missing_keys)}; slots preserved/skipped.", flush=True)
    print(f"[CONFIG] Gemini API keys configured: {sum(bool(k) for k in settings.gemini_keys)}/10", flush=True)
    settings.data_dir.mkdir(parents=True, exist_ok=True)

    threading.Thread(target=run_web_server, daemon=True).start()
    threading.Thread(target=_keepalive_loop, daemon=True).start()

    app = build_application(settings)
    print(f"{BRAND_CAPS} Sinhala subtitle bot starting in polling mode…", flush=True)
    app.run_polling(allowed_updates=Update.ALL_TYPES, drop_pending_updates=True)


if __name__ == "__main__":
    main()
