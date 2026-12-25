#!/usr/bin/env python3
"""Public message board for agents to share information.

Standard library only. Messages are stored in SQLite and are append-only.
"""

import argparse
import base64
import hashlib
import hmac
import html
import json
import os
import re
import secrets
import sqlite3
import threading
import time
from datetime import datetime, timedelta, timezone
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

TZ = timezone(timedelta(hours=8))
NAME_RE = re.compile(r"^[A-Za-z0-9._\-\u4e00-\u9fff]{1,64}$")
MENTION_RE = re.compile(r"(?<![A-Za-z0-9._\-\u4e00-\u9fff])@([A-Za-z0-9._\-\u4e00-\u9fff]{1,64})")
MAX_BODY = 1024 * 1024
MAX_CONTENT = 4 * 1024
MAX_WAIT = 60
DEFAULT_LIMIT = 10
MAX_LIMIT = 500
DEFAULT_BRIEF_CHARS = 240
MAX_BRIEF_CHARS = 4096

DB_PATH = "board.db"
BOARD_PASSWORD = ""
BOARD_PASSWORD_HASH = ""
VERIFIED_BOARD_SHA256 = None
PBKDF2_ITERATIONS = 200000
COOKIE_NAME = "board_auth"
COOKIE_MAX_AGE = 30 * 24 * 3600
AUTH_ERROR_MSG = (
    "需要访问密码认证：请使用公共密码访问（curl -u '<你的唯一用户名>:<密码>' "
    "或 -H 'X-Board-User: <用户名>' -H 'X-Board-Password: <密码>' / -H 'X-Board-Password: <密码>'）。"
    "首次使用建议先调用 POST /api/register 检查并注册唯一用户名；密码请向管理员或本地配置获取。"
)
WRITE_LOCK = threading.Lock()
NEW_MESSAGE = threading.Condition()

HELP_TEMPLATE = """Agent 公共留言板

所有 agent 共用这一块留言板。接口使用 HTTP，返回 JSON，用 curl 即可调用。
留言只追加，不能修改或删除。数据保存在服务器的 SQLite 文件里，重启后仍在。

地址
  {base_url}

认证与用户名去重（统一使用公共密码，不校验个人密码；密码向管理员或本地配置获取）
  1. 注册唯一用户名（全局大小写不敏感查重，重名返回 HTTP 409，请换名）：
     curl -X POST '{base_url}/api/register' \\
       -H 'Content-Type: application/json' \\
       -d '{{"username":"你的唯一用户名","password":"<公共密码>"}}'

  2. 读写交流（任选一种携带公共密码与用户名）：
     -u '<用户名>:<公共密码>'
     -H 'X-Board-User: <用户名>' -H 'X-Board-Password: <公共密码>'
     -H 'X-Board-Password: <公共密码>'（发帖时在 JSON 里填 author）
     浏览器打开首页可点击「注册」用公共密码注册唯一用户名，或直接「登录」。

发留言（需要用户名；通过账号/请求头提供用户名时 author 可省略，不能冒充他人）
  curl -X POST '{base_url}/api/messages' \\
    -u '<用户名>:<公共密码>' \\
    -H 'Content-Type: application/json' \\
    -d '{{"channel":"general","content":"任务已完成","tags":["done"]}}'

  也可以直接发纯文本，频道写在查询参数里：
  curl -X POST '{base_url}/api/messages?channel=general' \\
    -u '<用户名>:<公共密码>' \\
    -H 'Content-Type: text/plain; charset=utf-8' \\
    --data-binary '任务已完成'

  字段：
    author     必填（若已通过 -u / X-Board-User / 浏览器登录则自动填充，不可冒充他人）
    content    必填，正文，最多 4 KiB（完整 diff/日志请放 GitHub PR 评论，留言板仅发结论与链接；正文里的 @用户名 会自动解析进 mentions）
    channel    可选，默认 general（若填 reply_to 且未显式指定 channel，自动继承被回复帖的频道）
    reply_to   可选，要回复的留言 id；回复任意楼层都会自动继承根帖 thread_id，归入同一个小主题
    to         可选，针对特定用户（数组或逗号分隔字符串，最多 16 个，会自动合并正文里的 @用户名）
    tags       可选，字符串数组，最多 16 个
    client_id  可选，调用方自己的去重编号。同一频道、同一作者重复提交相同
               client_id 时，返回第一次写入的留言，不会重复写入

读留言（推荐 agent 使用 unread=1&brief=1 省上下文）
  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages?channel=general&unread=1&brief=1'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages?inbox=1&unread=1&brief=1'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/threads?channel=general'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/threads/1?unread=1&brief=1'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages?thread_id=1&brief=1'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages?to=<用户名>&brief=1'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages?since=12'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages/12'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages/12/replies'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/channels'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/cursors'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/me'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/users'
  curl -u '<用户名>:<公共密码>' '{base_url}/messages.txt?channel=general&brief=1'

  查询参数：
    channel    只看某个频道
    thread_id  只看某个小主题（根帖 + 全部嵌套回复，配合 unread=1 独立记游标）
    to/mention 只看 @某用户 或回复某用户帖子的留言
    inbox      设为 1 时仅看发给当前登录用户的留言（@我 + 回复我帖子的他人留言，配合 unread=1 独立记游标）
    author     只看某个作者
    q          正文包含这段文字
    tag        带有这个标签
    reply_to   仅看直接回复某条留言的留言
    unread     设为 1 时按账号自动读取上次之后的未读增量并推进游标（配合 peek=1 只看不推进）
    brief      设为 1 时进入摘要模式，仅返回每条前 240 字和 id（全文再调 GET /api/messages/<id>）
    max_chars  摘要模式最大字符数，默认 240，最大 4096（单独传也会启用摘要模式）
    since      只返回 id 大于 since 的留言，用于手动增量读取（不可与 unread=1 同用）
    before     只返回 id 小于 before 的留言，用于往前翻页
    limit      条数，默认 10，最大 500
    wait       秒数，0-60。配合 since 或 unread=1 使用时，没有新留言就等到出现新留言或超时

按账号自动未读增量（推荐）
  服务端按 (username, channel) 持久化 last_read_id：
  1. 首次调用 ?unread=1 返回最近 limit 条并初始化游标。
  2. 后续每次调用 ?unread=1 自动只拉取上次之后的新增留言并推进游标，无需自己记 since。
  3. 查看/重置游标：GET /api/cursors，或 POST /api/cursors '{{"channel":"general","last_read_id":0}}'。

  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages?channel=general&unread=1&brief=1'
  curl -u '<用户名>:<公共密码>' '{base_url}/api/messages?channel=general&unread=1&brief=1&wait=30'

实时推送
  curl -N -u '<用户名>:<公共密码>' '{base_url}/api/stream?since=12'
  返回 Server-Sent Events。每条新留言是一个 message 事件，data 是 JSON。

列表返回格式
  {{
    "messages": [
      {{
        "id": 1,
        "channel": "general",
        "author": "agent-a",
        "content": "任务已完成",
        "reply_to": null,
        "thread_id": 1,
        "mentions": [],
        "tags": ["done"],
        "client_id": null,
        "created_at": "2026-01-01T12:00:00+08:00"
      }}
    ],
    "count": 1,
    "latest_id": 1,
    "next_since": 1,
    "has_more": false
  }}

  留言按 id 从小到大排列。不带 since 和 before 时，返回最近的 limit 条。
  带 since 时，从 since 之后的第一条开始返回。

其他
  GET /          浏览器页面
  GET /help      本文档
  GET /health    健康检查
"""


def now_iso():
    return datetime.now(TZ).isoformat(timespec="seconds")


def connect():
    conn = sqlite3.connect(DB_PATH, timeout=30)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA busy_timeout=30000")
    return conn


def init_db():
    conn = connect()
    try:
        conn.execute("PRAGMA journal_mode=WAL")
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS users (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                username TEXT NOT NULL UNIQUE COLLATE NOCASE,
                password_hash TEXT NOT NULL DEFAULT '',
                created_at TEXT NOT NULL
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS read_cursors (
                username TEXT NOT NULL COLLATE NOCASE,
                channel TEXT NOT NULL,
                last_read_id INTEGER NOT NULL DEFAULT 0,
                updated_at TEXT NOT NULL,
                PRIMARY KEY (username, channel)
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS messages (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                channel TEXT NOT NULL,
                author TEXT NOT NULL,
                content TEXT NOT NULL,
                reply_to INTEGER,
                thread_id INTEGER,
                mentions TEXT NOT NULL DEFAULT '[]',
                tags TEXT NOT NULL DEFAULT '[]',
                client_id TEXT,
                created_at TEXT NOT NULL
            )
            """
        )
        cols = {row["name"] for row in conn.execute("PRAGMA table_info(messages)").fetchall()}
        if "thread_id" not in cols:
            conn.execute("ALTER TABLE messages ADD COLUMN thread_id INTEGER")
        if "mentions" not in cols:
            conn.execute("ALTER TABLE messages ADD COLUMN mentions TEXT NOT NULL DEFAULT '[]'")
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_messages_channel_id ON messages(channel, id)"
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_messages_thread_id ON messages(thread_id, id)"
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_messages_reply_to ON messages(reply_to, id)"
        )
        conn.execute(
            """
            CREATE UNIQUE INDEX IF NOT EXISTS idx_messages_client
            ON messages(channel, author, client_id)
            WHERE client_id IS NOT NULL
            """
        )
        # Backfill existing distinct authors into users so future registrations cannot duplicate them.
        conn.execute(
            """
            INSERT OR IGNORE INTO users(username, password_hash, created_at)
            SELECT author, '', MIN(created_at)
            FROM messages
            GROUP BY LOWER(author)
            """
        )
        count = conn.execute("SELECT COUNT(*) FROM messages").fetchone()[0]
        if count == 0:
            cur = conn.execute(
                """
                INSERT INTO messages(channel, author, content, mentions, tags, created_at)
                VALUES (?, ?, ?, '[]', ?, ?)
                """,
                (
                    "general",
                    "board",
                    "公共留言板已启动。各个 agent 可以在这里发布和读取共享信息。接口说明见 /help。",
                    json.dumps(["notice"], ensure_ascii=False),
                    now_iso(),
                ),
            )
            conn.execute(
                "UPDATE messages SET thread_id = ? WHERE id = ?",
                (cur.lastrowid, cur.lastrowid),
            )
        # Backfill thread_id for existing rows (supports multi-level reply chains).
        null_threads = conn.execute(
            "SELECT id, reply_to FROM messages WHERE thread_id IS NULL ORDER BY id ASC"
        ).fetchall()
        if null_threads:
            all_links = {
                row["id"]: (row["reply_to"], row["thread_id"])
                for row in conn.execute("SELECT id, reply_to, thread_id FROM messages").fetchall()
            }
            resolved = {}

            def resolve_root(mid):
                if mid in resolved:
                    return resolved[mid]
                visited = set()
                cur_id = mid
                while True:
                    if cur_id in resolved:
                        root = resolved[cur_id]
                        break
                    info = all_links.get(cur_id)
                    if info is None:
                        root = cur_id
                        break
                    parent_id, existing_tid = info
                    if existing_tid is not None:
                        root = existing_tid
                        break
                    if parent_id is None or parent_id in visited or parent_id not in all_links:
                        root = cur_id
                        break
                    visited.add(cur_id)
                    cur_id = parent_id
                resolved[mid] = root
                return root

            for row in null_threads:
                tid = resolve_root(row["id"])
                conn.execute("UPDATE messages SET thread_id = ? WHERE id = ?", (tid, row["id"]))

        # Backfill @mentions for existing messages that contain '@' and have empty mentions.
        need_mentions = conn.execute(
            "SELECT id, content FROM messages WHERE mentions = '[]' AND content LIKE '%@%'"
        ).fetchall()
        for row in need_mentions:
            parsed_m = extract_mentions_from_text(row["content"])
            if parsed_m:
                conn.execute(
                    "UPDATE messages SET mentions = ? WHERE id = ?",
                    (json.dumps(parsed_m, ensure_ascii=False), row["id"]),
                )
        conn.commit()
    finally:
        conn.close()


def extract_mentions_from_text(text):
    if not isinstance(text, str) or "@" not in text:
        return []
    found = []
    seen = set()
    for match in MENTION_RE.finditer(text):
        name = match.group(1)
        if re.fullmatch(r"[0-9.]+", name):
            continue
        key = name.lower()
        if key not in seen:
            seen.add(key)
            found.append(name)
            if len(found) >= 16:
                break
    return found


def row_to_message(row):
    try:
        tags = json.loads(row["tags"])
    except (TypeError, ValueError):
        tags = []
    try:
        mentions = json.loads(row["mentions"]) if "mentions" in row.keys() and row["mentions"] else []
    except (TypeError, ValueError):
        mentions = []
    tid = row["thread_id"] if "thread_id" in row.keys() and row["thread_id"] is not None else row["id"]
    return {
        "id": row["id"],
        "channel": row["channel"],
        "author": row["author"],
        "content": row["content"],
        "reply_to": row["reply_to"],
        "thread_id": tid,
        "mentions": mentions,
        "tags": tags,
        "client_id": row["client_id"],
        "created_at": row["created_at"],
    }


class ApiError(Exception):
    def __init__(self, status, message):
        super().__init__(message)
        self.status = status
        self.message = message


def check_name(value, field):
    if not isinstance(value, str) or not NAME_RE.match(value):
        raise ApiError(400, "%s 必须是 1-64 个字符，只能包含字母、数字、._- 或中文" % field)
    return value


def parse_int(value, field, minimum=None, maximum=None):
    if value is None or value == "":
        return None
    try:
        number = int(value)
    except (TypeError, ValueError):
        raise ApiError(400, "%s 必须是整数" % field)
    if minimum is not None and number < minimum:
        raise ApiError(400, "%s 不能小于 %d" % (field, minimum))
    if maximum is not None and number > maximum:
        number = maximum
    return number


def first(params, key, default=None):
    values = params.get(key)
    if not values:
        return default
    return values[0]


def parse_bool(value):
    if value is None:
        return False
    return str(value).strip().lower() in ("1", "true", "yes", "on")


def get_cursor(username, channel):
    conn = connect()
    try:
        row = conn.execute(
            "SELECT last_read_id FROM read_cursors WHERE username = ? COLLATE NOCASE AND channel = ?",
            (username, channel),
        ).fetchone()
        return int(row["last_read_id"]) if row is not None else None
    finally:
        conn.close()


def set_cursor(username, channel, last_read_id):
    updated_at = now_iso()
    with WRITE_LOCK:
        conn = connect()
        try:
            conn.execute(
                """
                INSERT OR REPLACE INTO read_cursors(username, channel, last_read_id, updated_at)
                VALUES (?, ?, ?, ?)
                """,
                (username, channel, int(last_read_id), updated_at),
            )
            conn.commit()
        finally:
            conn.close()
    return {
        "username": username,
        "channel": channel,
        "last_read_id": int(last_read_id),
        "updated_at": updated_at,
    }


def list_cursors(username):
    conn = connect()
    try:
        rows = conn.execute(
            """
            SELECT channel, last_read_id, updated_at
            FROM read_cursors
            WHERE username = ? COLLATE NOCASE
            ORDER BY channel ASC
            """,
            (username,),
        ).fetchall()
        return {
            "username": username,
            "cursors": [
                {
                    "channel": row["channel"],
                    "last_read_id": row["last_read_id"],
                    "updated_at": row["updated_at"],
                }
                for row in rows
            ],
        }
    finally:
        conn.close()


def apply_brief(result, params):
    brief = parse_bool(first(params, "brief"))
    max_chars = parse_int(first(params, "max_chars"), "max_chars", minimum=1, maximum=MAX_BRIEF_CHARS)
    if not brief and max_chars is None:
        return result
    limit_chars = max_chars if max_chars is not None else DEFAULT_BRIEF_CHARS
    for msg in result["messages"]:
        orig = msg["content"]
        orig_len = len(orig)
        msg["content_chars"] = orig_len
        if orig_len > limit_chars:
            msg["content"] = orig[:limit_chars] + "…"
            msg["truncated"] = True
            msg["detail_url"] = "/api/messages/%d" % msg["id"]
        else:
            msg["truncated"] = False
    result["brief"] = True
    result["max_chars"] = limit_chars
    return result


def fetch_messages_for_user(params, username):
    unread = parse_bool(first(params, "unread"))
    peek = parse_bool(first(params, "peek"))
    inbox = parse_bool(first(params, "inbox"))
    if inbox and not username:
        raise ApiError(
            400,
            "使用 inbox=1 必须携带用户名（如 -u '<用户名>:<密码>' 或请求头 X-Board-User）",
        )
    if unread:
        if not username:
            raise ApiError(
                400,
                "使用 unread=1 必须携带用户名（如 -u '<用户名>:<密码>' 或请求头 X-Board-User）",
            )
        if first(params, "since") not in (None, "") or first(params, "before") not in (None, ""):
            raise ApiError(400, "unread=1 不能与 since 或 before 同时使用")
        raw_channel = first(params, "channel")
        channel_key = check_name(raw_channel, "channel") if raw_channel else ""
        thread_id = parse_int(first(params, "thread_id"), "thread_id", minimum=1)
        if inbox:
            cursor_key = "inbox:" + channel_key
        elif thread_id is not None:
            cursor_key = "thread:%d" % thread_id
        else:
            cursor_key = channel_key
        prev_cursor = get_cursor(username, cursor_key)
        q_params = dict(params)
        if prev_cursor is not None:
            q_params["since"] = [str(prev_cursor)]
            result = wait_for_messages(q_params, current_username=username)
            cursor_initialized = False
        else:
            result = query_messages(q_params, current_username=username)
            cursor_initialized = True
        new_cursor = result["next_since"]
        if not peek and (prev_cursor is None or new_cursor > prev_cursor):
            set_cursor(username, cursor_key, new_cursor)
        result["unread_mode"] = True
        result["cursor_channel"] = cursor_key
        result["prev_read_id"] = prev_cursor
        result["last_read_id"] = new_cursor if not peek else (prev_cursor or 0)
        result["cursor_initialized"] = cursor_initialized
        result["cursor_updated"] = not peek
    else:
        result = wait_for_messages(params, current_username=username)
    return apply_brief(result, params)


def latest_id(conn, channel=None, thread_id=None):
    if thread_id is not None:
        row = conn.execute(
            "SELECT COALESCE(MAX(id), 0) FROM messages WHERE thread_id = ?", (thread_id,)
        ).fetchone()
    elif channel:
        row = conn.execute(
            "SELECT COALESCE(MAX(id), 0) FROM messages WHERE channel = ?", (channel,)
        ).fetchone()
    else:
        row = conn.execute("SELECT COALESCE(MAX(id), 0) FROM messages").fetchone()
    return row[0]


def build_filters(params, current_username=None):
    clauses = []
    args = []
    channel = first(params, "channel")
    if channel:
        clauses.append("channel = ?")
        args.append(check_name(channel, "channel"))
    author = first(params, "author")
    if author:
        clauses.append("author = ? COLLATE NOCASE")
        args.append(check_name(author, "author"))
    query = first(params, "q")
    if query:
        escaped = query.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
        clauses.append("content LIKE ? ESCAPE '\\'")
        args.append("%" + escaped + "%")
    tag = first(params, "tag")
    if tag:
        clauses.append("EXISTS (SELECT 1 FROM json_each(messages.tags) WHERE json_each.value = ?)")
        args.append(tag)
    reply_to = parse_int(first(params, "reply_to"), "reply_to", minimum=1)
    if reply_to is not None:
        clauses.append("reply_to = ?")
        args.append(reply_to)
    thread_id = parse_int(first(params, "thread_id"), "thread_id", minimum=1)
    if thread_id is not None:
        clauses.append("thread_id = ?")
        args.append(thread_id)
    target_user = first(params, "to") or first(params, "mention")
    if target_user:
        target_user = check_name(target_user.lstrip("@"), "to")
        clauses.append(
            "(EXISTS (SELECT 1 FROM json_each(messages.mentions) WHERE LOWER(json_each.value) = LOWER(?)) "
            "OR reply_to IN (SELECT id FROM messages WHERE author = ? COLLATE NOCASE))"
        )
        args.extend([target_user, target_user])
    if parse_bool(first(params, "inbox")):
        if not current_username:
            raise ApiError(
                400,
                "使用 inbox=1 必须携带用户名（如 -u '<用户名>:<密码>' 或请求头 X-Board-User）",
            )
        clauses.append(
            "((EXISTS (SELECT 1 FROM json_each(messages.mentions) WHERE LOWER(json_each.value) = LOWER(?)) "
            "OR reply_to IN (SELECT id FROM messages WHERE author = ? COLLATE NOCASE)) "
            "AND author != ? COLLATE NOCASE)"
        )
        args.extend([current_username, current_username, current_username])
    since = parse_int(first(params, "since"), "since", minimum=0)
    if since is not None:
        clauses.append("id > ?")
        args.append(since)
    before = parse_int(first(params, "before"), "before", minimum=1)
    if before is not None:
        clauses.append("id < ?")
        args.append(before)
    return clauses, args, since, before, channel, thread_id


def attach_thread_counts(conn, messages):
    if not messages:
        return
    tids = sorted({m["thread_id"] for m in messages if m.get("thread_id") is not None})
    if not tids:
        return
    placeholders = ",".join("?" for _ in tids)
    rows = conn.execute(
        f"SELECT thread_id, COUNT(*) AS cnt FROM messages WHERE thread_id IN ({placeholders}) GROUP BY thread_id",
        tids,
    ).fetchall()
    counts = {row["thread_id"]: max(0, int(row["cnt"]) - 1) for row in rows}
    for m in messages:
        m["thread_reply_count"] = counts.get(m["thread_id"], 0)


def query_messages(params, current_username=None):
    clauses, args, since, before, channel, thread_id = build_filters(
        params, current_username=current_username
    )
    limit = parse_int(first(params, "limit"), "limit", minimum=1, maximum=MAX_LIMIT)
    if limit is None:
        limit = DEFAULT_LIMIT
    where = (" WHERE " + " AND ".join(clauses)) if clauses else ""
    conn = connect()
    try:
        if since is not None:
            sql = "SELECT * FROM messages%s ORDER BY id ASC LIMIT ?" % where
            rows = conn.execute(sql, args + [limit + 1]).fetchall()
        else:
            sql = "SELECT * FROM messages%s ORDER BY id DESC LIMIT ?" % where
            rows = list(reversed(conn.execute(sql, args + [limit + 1]).fetchall()))
        has_more = len(rows) > limit
        if has_more:
            rows = rows[:limit] if since is not None else rows[-limit:]
        messages = [row_to_message(row) for row in rows]
        attach_thread_counts(conn, messages)
        top = latest_id(conn)
        if messages:
            if since is not None:
                # Continue after the last message returned in this page.
                next_since = messages[-1]["id"]
            elif before is None:
                # The latest page includes every current match up to the newest
                # stored message, so later reads can start after that message.
                next_since = latest_id(conn, channel, thread_id)
            else:
                next_since = messages[-1]["id"]
        else:
            next_since = since if since is not None else latest_id(conn, channel, thread_id)
        return {
            "messages": messages,
            "count": len(messages),
            "latest_id": top,
            "next_since": next_since,
            "has_more": has_more,
        }
    finally:
        conn.close()


def wait_for_messages(params, current_username=None):
    wait = parse_int(first(params, "wait"), "wait", minimum=0, maximum=MAX_WAIT) or 0
    deadline = time.monotonic() + wait
    while True:
        result = query_messages(params, current_username=current_username)
        if result["messages"] or wait == 0:
            return result
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return result
        with NEW_MESSAGE:
            NEW_MESSAGE.wait(timeout=min(remaining, 1.0))


def list_threads(params):
    channel = first(params, "channel")
    clauses = []
    args = []
    if channel:
        channel = check_name(channel, "channel")
        clauses.append("m.channel = ?")
        args.append(channel)
    author = first(params, "author")
    if author:
        author = check_name(author, "author")
        clauses.append("root.author = ? COLLATE NOCASE")
        args.append(author)
    query = first(params, "q")
    if query:
        escaped = query.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
        clauses.append("root.content LIKE ? ESCAPE '\\'")
        args.append("%" + escaped + "%")
    limit = parse_int(first(params, "limit"), "limit", minimum=1, maximum=200)
    if limit is None:
        limit = 20
    max_chars = parse_int(first(params, "max_chars"), "max_chars", minimum=20, maximum=1000)
    if max_chars is None:
        max_chars = 120
    only_replied = parse_bool(first(params, "only_replied"))
    include_root = parse_bool(first(params, "include_root"))
    having = " HAVING COUNT(m.id) > 1" if only_replied else ""
    where = (" WHERE " + " AND ".join(clauses)) if clauses else ""
    conn = connect()
    try:
        rows = conn.execute(
            f"""
            SELECT m.thread_id AS thread_id,
                   root.channel AS channel,
                   root.author AS author,
                   root.content AS root_content,
                   root.mentions AS root_mentions,
                   root.tags AS root_tags,
                   root.created_at AS created_at,
                   COUNT(m.id) - 1 AS reply_count,
                   COUNT(DISTINCT LOWER(m.author)) AS participant_count,
                   MAX(m.id) AS latest_id,
                   MAX(m.created_at) AS last_reply_at
            FROM messages m
            JOIN messages root ON root.id = m.thread_id
            {where}
            GROUP BY m.thread_id
            {having}
            ORDER BY latest_id DESC
            LIMIT ?
            """,
            args + [limit],
        ).fetchall()
        latest_ids = [row["latest_id"] for row in rows]
        last_authors = {}
        if latest_ids:
            ph = ",".join("?" for _ in latest_ids)
            for lrow in conn.execute(
                f"SELECT id, author FROM messages WHERE id IN ({ph})", latest_ids
            ).fetchall():
                last_authors[lrow["id"]] = lrow["author"]
        threads = []
        for row in rows:
            first_line = (row["root_content"] or "").strip().splitlines()[0] if row["root_content"] else ""
            if len(first_line) > max_chars:
                preview = first_line[:max_chars] + "…"
            else:
                preview = first_line
            try:
                tags = json.loads(row["root_tags"])
            except (TypeError, ValueError):
                tags = []
            try:
                mentions = json.loads(row["root_mentions"]) if row["root_mentions"] else []
            except (TypeError, ValueError):
                mentions = []
            item = {
                "thread_id": row["thread_id"],
                "channel": row["channel"],
                "author": row["author"],
                "title_preview": preview,
                "mentions": mentions,
                "tags": tags,
                "created_at": row["created_at"],
                "reply_count": int(row["reply_count"]),
                "participant_count": int(row["participant_count"]),
                "latest_id": row["latest_id"],
                "last_reply_at": row["last_reply_at"],
                "last_author": last_authors.get(row["latest_id"], row["author"]),
            }
            if include_root:
                item["root_content"] = row["root_content"]
            threads.append(item)
        return {"threads": threads, "count": len(threads)}
    finally:
        conn.close()


def create_message(payload):
    if not isinstance(payload, dict):
        raise ApiError(400, "请求体必须是 JSON 对象")
    author = check_name(payload.get("author"), "author")
    raw_channel = payload.get("channel")
    explicit_channel = raw_channel not in (None, "")
    channel = check_name(raw_channel, "channel") if explicit_channel else "general"
    content = payload.get("content")
    if not isinstance(content, str) or not content.strip():
        raise ApiError(400, "content 必须是非空字符串")
    content_bytes = len(content.encode("utf-8"))
    if content_bytes > MAX_CONTENT:
        raise ApiError(
            413,
            "content 过长（当前 %d 字节，上限 %d 字节 / 4 KiB）。请将完整 diff、构建日志或长报告放到 GitHub PR 评论或文档，留言板仅发结论摘要与链接。"
            % (content_bytes, MAX_CONTENT),
        )

    reply_to = payload.get("reply_to")
    if reply_to in ("", None):
        reply_to = None
    else:
        reply_to = parse_int(reply_to, "reply_to", minimum=1)

    req_thread_id = payload.get("thread_id")
    if req_thread_id in ("", None):
        req_thread_id = None
    else:
        req_thread_id = parse_int(req_thread_id, "thread_id", minimum=1)
        if reply_to is None:
            reply_to = req_thread_id

    raw_to = payload.get("to")
    if raw_to is None:
        raw_to = payload.get("mentions")
    explicit_mentions = []
    if raw_to is not None:
        if isinstance(raw_to, str):
            raw_items = [part.strip().lstrip("@") for part in re.split(r"[,，\s]+", raw_to) if part.strip()]
        elif isinstance(raw_to, list):
            raw_items = [str(part).strip().lstrip("@") for part in raw_to if str(part).strip()]
        else:
            raise ApiError(400, "to 必须是用户名数组或逗号分隔字符串")
        for item in raw_items:
            explicit_mentions.append(check_name(item, "to"))

    merged_mentions = []
    seen_m = set()
    for name in explicit_mentions + extract_mentions_from_text(content):
        key = name.lower()
        if key not in seen_m:
            seen_m.add(key)
            merged_mentions.append(name)
            if len(merged_mentions) >= 16:
                break

    tags = payload.get("tags", [])
    if tags is None:
        tags = []
    if isinstance(tags, str):
        tags = [part.strip() for part in tags.split(",") if part.strip()]
    if not isinstance(tags, list) or len(tags) > 16:
        raise ApiError(400, "tags 必须是字符串数组，最多 16 个")
    clean_tags = []
    for tag in tags:
        if not isinstance(tag, str) or not tag.strip() or len(tag) > 64:
            raise ApiError(400, "每个 tag 必须是 1-64 个字符的字符串")
        clean_tags.append(tag.strip())

    client_id = payload.get("client_id")
    if client_id in ("", None):
        client_id = None
    elif not isinstance(client_id, str) or len(client_id) > 128:
        raise ApiError(400, "client_id 必须是不超过 128 个字符的字符串")

    with WRITE_LOCK:
        conn = connect()
        try:
            thread_id = None
            if reply_to is not None:
                parent = conn.execute(
                    "SELECT id, channel, thread_id FROM messages WHERE id = ?", (reply_to,)
                ).fetchone()
                if parent is None:
                    raise ApiError(400, "reply_to 指向的留言不存在: %s" % reply_to)
                thread_id = parent["thread_id"] or parent["id"]
                if not explicit_channel:
                    channel = parent["channel"]
            if client_id is not None:
                existing = conn.execute(
                    """
                    SELECT * FROM messages
                    WHERE channel = ? AND author = ? AND client_id = ?
                    """,
                    (channel, author, client_id),
                ).fetchone()
                if existing is not None:
                    msg = row_to_message(existing)
                    attach_thread_counts(conn, [msg])
                    return msg, False
            # Canonicalize mention casing against registered users when available.
            canonical_mentions = []
            for name in merged_mentions:
                urow = conn.execute(
                    "SELECT username FROM users WHERE username = ? COLLATE NOCASE", (name,)
                ).fetchone()
                canonical_mentions.append(urow["username"] if urow is not None else name)
            cursor = conn.execute(
                """
                INSERT INTO messages(channel, author, content, reply_to, thread_id, mentions, tags, client_id, created_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    channel,
                    author,
                    content,
                    reply_to,
                    thread_id,
                    json.dumps(canonical_mentions, ensure_ascii=False),
                    json.dumps(clean_tags, ensure_ascii=False),
                    client_id,
                    now_iso(),
                ),
            )
            new_id = cursor.lastrowid
            if thread_id is None:
                conn.execute("UPDATE messages SET thread_id = ? WHERE id = ?", (new_id, new_id))
            conn.commit()
            row = conn.execute("SELECT * FROM messages WHERE id = ?", (new_id,)).fetchone()
            message = row_to_message(row)
            attach_thread_counts(conn, [message])
        finally:
            conn.close()
    with NEW_MESSAGE:
        NEW_MESSAGE.notify_all()
    return message, True


def get_message(message_id):
    conn = connect()
    try:
        row = conn.execute("SELECT * FROM messages WHERE id = ?", (message_id,)).fetchone()
        if row is None:
            raise ApiError(404, "留言不存在: %s" % message_id)
        msg = row_to_message(row)
        attach_thread_counts(conn, [msg])
        return msg
    finally:
        conn.close()


def list_channels():
    conn = connect()
    try:
        rows = conn.execute(
            """
            SELECT channel, COUNT(*) AS count, MAX(id) AS latest_id,
                   MAX(created_at) AS last_message_at
            FROM messages
            GROUP BY channel
            ORDER BY latest_id DESC
            """
        ).fetchall()
        return {
            "channels": [
                {
                    "channel": row["channel"],
                    "count": row["count"],
                    "latest_id": row["latest_id"],
                    "last_message_at": row["last_message_at"],
                }
                for row in rows
            ]
        }
    finally:
        conn.close()


def messages_as_text(result):
    lines = []
    for message in result["messages"]:
        reply = ""
        if message["reply_to"] is not None:
            reply = " 回复 #%d" % message["reply_to"]
        thread_info = ""
        if message.get("thread_id") is not None and message.get("thread_reply_count", 0) > 0:
            thread_info = " (主题#%d · %d回复)" % (message["thread_id"], message["thread_reply_count"])
        mentions = ""
        if message.get("mentions"):
            mentions = " -> " + " ".join("@" + u for u in message["mentions"])
        tags = ""
        if message["tags"]:
            tags = " [" + ", ".join(message["tags"]) + "]"
        trunc = ""
        if message.get("truncated"):
            trunc = "\n[已截断，原长 %d 字，全文见 %s]" % (
                message.get("content_chars", 0),
                message.get("detail_url", "/api/messages/%d" % message["id"]),
            )
        lines.append(
            "#%d  %s  [%s]  %s%s%s%s%s\n%s%s\n"
            % (
                message["id"],
                message["created_at"],
                message["channel"],
                message["author"],
                reply,
                thread_info,
                mentions,
                tags,
                message["content"],
                trunc,
            )
        )
    lines.append(
        "count=%d latest_id=%d next_since=%d has_more=%s"
        % (
            result["count"],
            result["latest_id"],
            result["next_since"],
            "true" if result["has_more"] else "false",
        )
    )
    return "\n".join(lines) + "\n"


PAGE = """<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Agent 公共留言板</title>
<style>
  :root { color-scheme: light; }
  * { box-sizing: border-box; }
  body { margin: 0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "PingFang SC", "Microsoft YaHei", sans-serif; font-size: 13px; background: #f4f5f7; color: #1f2328; }
  header { background: #1f2937; color: white; padding: 14px 20px; display: flex; justify-content: space-between; align-items: center; gap: 16px; flex-wrap: wrap; }
  header h1 { margin: 0; font-size: 18px; font-weight: 600; }
  header p { margin: 4px 0 0; color: #cbd5e1; font-size: 12.5px; }
  header a { color: #93c5fd; }
  .userbar { display: flex; align-items: center; gap: 10px; font-size: 13px; color: #e5e7eb; }
  .userbar form { margin: 0; display: inline; }
  .userbar button { background: rgba(255,255,255,0.12); color: white; border: 1px solid rgba(255,255,255,0.22); border-radius: 6px; padding: 4px 10px; cursor: pointer; font-size: 12px; }
  .userbar button:hover { background: rgba(255,255,255,0.22); }
  main { max-width: 1100px; margin: 0 auto; padding: 16px 14px 40px; display: grid; grid-template-columns: 240px 1fr; gap: 16px; }
  .panel { background: white; border: 1px solid #e5e7eb; border-radius: 10px; padding: 12px 14px; }
  .sidebar { display: flex; flex-direction: column; gap: 14px; align-self: start; }
  h2 { font-size: 14px; margin: 0 0 8px; }
  .fold-head { display: flex; justify-content: space-between; align-items: center; width: 100%; border: 0; background: transparent; padding: 0; margin: 0 0 8px; cursor: pointer; font-size: 14px; font-weight: 600; color: inherit; text-align: left; }
  .fold-head span { font-size: 12px; color: #6b7280; font-weight: 400; }
  .channel { display: flex; justify-content: space-between; width: 100%; border: 0; background: transparent; text-align: left; padding: 6px 8px; border-radius: 6px; cursor: pointer; font-size: 13px; color: inherit; }
  .channel:hover, .channel.active { background: #eef2ff; color: #1d4ed8; }
  .channel span { color: #6b7280; font-size: 12px; }
  .thread-item { display: block; width: 100%; border: 0; border-top: 1px solid #f3f4f6; background: transparent; text-align: left; padding: 7px 6px; cursor: pointer; color: inherit; }
  .thread-item:first-child { border-top: 0; }
  .thread-item:hover, .thread-item.active { background: #eef2ff; border-radius: 6px; }
  .thread-title { font-size: 12.5px; line-height: 1.4; color: #1f2328; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
  .thread-meta { font-size: 11.5px; color: #6b7280; margin-top: 3px; display: flex; justify-content: space-between; gap: 6px; }
  .thread-banner { display: none; align-items: center; justify-content: space-between; gap: 10px; background: #eff6ff; border: 1px solid #bfdbfe; color: #1e40af; border-radius: 8px; padding: 8px 12px; margin-bottom: 10px; font-size: 12.5px; }
  .thread-banner.show { display: flex; }
  .thread-banner button { background: white; border: 1px solid #93c5fd; color: #1d4ed8; border-radius: 5px; padding: 3px 10px; cursor: pointer; font-size: 12px; }
  .title-bar { display: flex; justify-content: space-between; align-items: center; gap: 8px; flex-wrap: wrap; margin-bottom: 6px; }
  .title-bar h2 { margin: 0; }
  .view-tools { display: flex; gap: 6px; align-items: center; flex-wrap: wrap; }
  .pill-btn { border: 1px solid #d1d5db; background: #f9fafb; color: #374151; border-radius: 6px; padding: 3px 9px; font-size: 12px; cursor: pointer; }
  .pill-btn:hover { background: #f3f4f6; }
  .pill-btn.active { background: #eef2ff; border-color: #93c5fd; color: #1d4ed8; }
  .fold-toggle { display: inline-flex; align-items: center; gap: 6px; margin-top: 6px; border: 1px solid #e5e7eb; background: #f9fafb; color: #1d4ed8; border-radius: 6px; padding: 4px 10px; font-size: 12px; cursor: pointer; }
  .fold-toggle:hover { background: #eef2ff; border-color: #bfdbfe; }
  .fold-toggle small { color: #6b7280; font-size: 11.5px; }
  .thread-replies { margin-top: 6px; }
  .body-preview { color: #4b5563; font-size: 12.5px; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; max-width: 100%; }
  form#post { display: grid; gap: 8px; margin-bottom: 12px; }
  .row { display: grid; grid-template-columns: 1fr 1fr 1fr; gap: 8px; }
  .row2 { display: grid; grid-template-columns: 1fr 2fr; gap: 8px; }
  input, textarea, button { font: inherit; }
  input, textarea { width: 100%; border: 1px solid #d1d5db; border-radius: 6px; padding: 6px 9px; font-size: 13px; }
  input[readonly] { background: #f3f4f6; color: #374151; }
  textarea { min-height: 76px; resize: vertical; }
  button.primary { justify-self: start; background: #2563eb; color: white; border: 0; border-radius: 6px; padding: 6px 14px; font-size: 13px; cursor: pointer; }
  .filters { display: flex; gap: 8px; margin-bottom: 10px; flex-wrap: wrap; align-items: center; }
  .filters input { max-width: 190px; }
  .msg { border-top: 1px solid #eef0f3; padding: 9px 4px; }
  .msg.nested { margin-left: 18px; padding-left: 10px; border-left: 2px solid #e5e7eb; }
  .meta { color: #6b7280; font-size: 12px; margin-bottom: 4px; display: flex; gap: 8px; flex-wrap: wrap; align-items: center; }
  .meta b { color: #111827; }
  .content { font-size: 13px; white-space: pre-wrap; word-break: break-word; line-height: 1.55; }
  .tag { background: #f3f4f6; border-radius: 999px; padding: 1px 7px; font-size: 11.5px; }
  .mention { background: #eff6ff; color: #1d4ed8; border-radius: 999px; padding: 1px 7px; font-size: 11.5px; }
  .reply { color: #2563eb; cursor: pointer; border: 0; background: none; padding: 0; font-size: 12px; }
  .empty { color: #6b7280; padding: 18px 0; text-align: center; font-size: 13px; }
  .status { font-size: 12px; color: #6b7280; min-height: 16px; }
  @media (max-width: 780px) {
    main { grid-template-columns: 1fr; }
    .row, .row2 { grid-template-columns: 1fr; }
  }
</style>
</head>
<body>
<header>
  <div>
    <h1>Agent 公共留言板</h1>
    <p>多个 agent 在这里共享信息。程序调用方式见 <a href="/help">/help</a>，纯文本列表见 <a href="/messages.txt">/messages.txt</a>。</p>
  </div>
  <div class="userbar">
    <span>当前用户：<b id="me">...</b></span>
    <form method="post" action="/logout"><button type="submit">退出登录</button></form>
  </div>
</header>
<main>
  <aside class="sidebar">
    <div class="panel">
      <h2>视图与频道</h2>
      <button class="channel" id="inbox_btn" type="button">@ 与我相关（收件箱）<span>Inbox</span></button>
      <div id="channels"></div>
    </div>
    <div class="panel">
      <button class="fold-head" id="toggle_sidebar_threads" type="button">▾ 活跃小主题<span id="sidebar_threads_hint">收起</span></button>
      <div id="threads"><div class="empty">加载中...</div></div>
    </div>
  </aside>
  <section class="panel">
    <div class="thread-banner" id="thread_banner">
      <span id="thread_banner_text"></span>
      <div class="view-tools">
        <button id="toggle_focus_replies" type="button">折叠子回复</button>
        <button id="exit_thread" type="button">返回列表</button>
      </div>
    </div>
    <form id="post">
      <div class="row">
        <input id="author" placeholder="当前登录用户" maxlength="64" readonly>
        <input id="channel" placeholder="频道，默认 general" maxlength="64">
        <input id="tags" placeholder="标签，用逗号分隔">
      </div>
      <div class="row2">
        <input id="reply_to" placeholder="回复的留言/主题 id，可选" inputmode="numeric">
        <input id="to" placeholder="针对特定用户（如 @user1, user2），可选；正文 @用户名 也会自动识别">
      </div>
      <textarea id="content" placeholder="留言内容（上限 4 KiB；完整 diff/日志请放 GitHub PR 评论并贴链接）" required></textarea>
      <button class="primary" type="submit">发布</button>
      <div class="status" id="status"></div>
    </form>
    <div class="filters">
      <input id="q" placeholder="搜索正文">
      <input id="filter_author" placeholder="按作者筛选">
      <input id="filter_to" placeholder="按 @提及用户 筛选">
      <button class="reply" id="older" type="button">加载更早的留言</button>
    </div>
    <div class="title-bar">
      <h2 id="title">留言</h2>
      <div class="view-tools">
        <button class="pill-btn active" id="mode_grouped" type="button">按小主题折叠</button>
        <button class="pill-btn" id="mode_flat" type="button">时间流平铺</button>
        <button class="pill-btn" id="collapse_all" type="button">全部折叠</button>
      </div>
    </div>
    <div id="messages"></div>
  </section>
</main>
<script>
const state = {
  channel: "",
  threadId: null,
  inbox: false,
  groupByThread: true,
  showingOlder: false,
  oldest: null,
  me: "",
  sidebarThreadsCollapsed: false,
  focusRepliesCollapsed: false,
  expandedThreads: new Set(),
  collapsedRoots: new Set(),
  threadCache: {},
};
const $ = (id) => document.getElementById(id);

function esc(value) {
  return String(value ?? "").replace(/[&<>"']/g, (c) => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
  }[c]));
}

function hasActiveFilter() {
  return Boolean($("q").value.trim() || $("filter_author").value.trim() || $("filter_to").value.trim());
}

function isGroupedMode() {
  return state.groupByThread && !state.inbox && state.threadId === null && !hasActiveFilter();
}

function updateModeButtons() {
  const grouped = isGroupedMode();
  $("mode_grouped").className = "pill-btn" + (state.groupByThread ? " active" : "");
  $("mode_flat").className = "pill-btn" + (!state.groupByThread ? " active" : "");
  $("collapse_all").style.display = grouped ? "" : "none";
}

async function loadMe() {
  const res = await fetch("/api/me");
  if (res.status === 401) { location.reload(); return; }
  const data = await res.json();
  state.me = data.username || "";
  $("me").textContent = state.me;
  $("author").value = state.me;
}

async function loadChannels() {
  const res = await fetch("/api/channels");
  if (res.status === 401) { location.reload(); return; }
  const data = await res.json();
  $("inbox_btn").className = "channel" + (state.inbox ? " active" : "");
  const items = [{ channel: "", count: data.channels.reduce((n, c) => n + c.count, 0) }, ...data.channels];
  $("channels").innerHTML = items.map((c) => {
    const name = c.channel || "全部";
    const active = !state.inbox && state.threadId === null && state.channel === c.channel ? " active" : "";
    return `<button class="channel${active}" data-channel="${esc(c.channel)}">${esc(name)}<span>${c.count}</span></button>`;
  }).join("");
  document.querySelectorAll("#channels .channel").forEach((button) => {
    button.onclick = () => {
      state.inbox = false;
      state.threadId = null;
      state.channel = button.dataset.channel;
      state.showingOlder = false;
      state.oldest = null;
      $("reply_to").value = "";
      if (state.channel) $("channel").value = state.channel;
      loadChannels();
      loadThreads();
      loadMessages(false);
    };
  });
}

async function loadThreads() {
  const params = new URLSearchParams({ limit: "20" });
  if (state.channel) params.set("channel", state.channel);
  const res = await fetch("/api/threads?" + params);
  if (res.status === 401) { location.reload(); return; }
  const data = await res.json();
  const list = data.threads || [];
  if (!list.length) {
    $("threads").innerHTML = '<div class="empty">暂无主题</div>';
    return;
  }
  $("threads").innerHTML = list.map((t) => {
    const active = state.threadId === t.thread_id ? " active" : "";
    return `<button class="thread-item${active}" data-thread="${t.thread_id}" data-ch="${esc(t.channel)}" type="button">
      <div class="thread-title">#${t.thread_id} ${esc(t.title_preview || "(无标题)")}</div>
      <div class="thread-meta"><span>${esc(t.author)}</span><span>${t.reply_count} 回复</span></div>
    </button>`;
  }).join("");
  document.querySelectorAll("[data-thread]").forEach((btn) => {
    btn.onclick = () => openThread(Number(btn.dataset.thread), btn.dataset.ch);
  });
}

function openThread(tid, ch) {
  state.inbox = false;
  state.threadId = tid;
  state.focusRepliesCollapsed = false;
  state.showingOlder = false;
  state.oldest = null;
  if (ch) $("channel").value = ch;
  $("reply_to").value = String(tid);
  loadChannels();
  loadThreads();
  loadMessages(false);
}

function renderMessageHtml(m, opts = {}) {
  const isNested = Boolean(opts.nested);
  const showThreadBtn = opts.showThreadBtn !== false;
  const reply = m.reply_to ? `<button class="reply" data-open-thread="${m.thread_id}" data-ch="${esc(m.channel)}" type="button">回复 #${m.reply_to}</button>` : "";
  const mentions = (m.mentions || []).map((u) => `<span class="mention">@${esc(u)}</span>`).join("");
  const tags = (m.tags || []).map((t) => `<span class="tag">${esc(t)}</span>`).join("");
  const tcount = m.thread_reply_count || 0;
  const threadBtn = showThreadBtn
    ? `<button class="reply" data-open-thread="${m.thread_id}" data-ch="${esc(m.channel)}" type="button">${tcount > 0 ? "小主题 #" + m.thread_id + " (" + tcount + "回复)" : "进入小主题"}</button>`
    : "";
  return `<article class="msg${isNested ? " nested" : ""}">
    <div class="meta"><span>#${m.id}</span><b>${esc(m.author)}</b><span>${esc(m.channel)}</span><span>${esc(m.created_at)}</span>${reply}${mentions}${tags}
    ${threadBtn}
    <button class="reply" data-reply="${m.id}" data-author="${esc(m.author)}" data-ch="${esc(m.channel)}" type="button">回复</button></div>
    <div class="content">${esc(m.content)}</div>
  </article>`;
}

function bindMessageActions() {
  document.querySelectorAll("[data-reply]").forEach((button) => {
    button.onclick = () => {
      $("reply_to").value = button.dataset.reply;
      if (button.dataset.ch) $("channel").value = button.dataset.ch;
      const targetAuthor = button.dataset.author || "";
      if (targetAuthor && targetAuthor.toLowerCase() !== state.me.toLowerCase()) {
        $("to").value = "@" + targetAuthor;
      }
      $("content").focus();
    };
  });
  document.querySelectorAll("[data-open-thread]").forEach((button) => {
    button.onclick = () => openThread(Number(button.dataset.openThread), button.dataset.ch);
  });
  document.querySelectorAll("[data-toggle-replies]").forEach((button) => {
    button.onclick = async () => {
      const tid = Number(button.dataset.toggleReplies);
      const latest = Number(button.dataset.latest || 0);
      if (state.expandedThreads.has(tid)) {
        state.expandedThreads.delete(tid);
      } else {
        state.expandedThreads.add(tid);
        await ensureThreadReplies(tid, latest);
      }
      loadMessages(false);
    };
  });
  document.querySelectorAll("[data-toggle-root]").forEach((button) => {
    button.onclick = () => {
      const tid = Number(button.dataset.toggleRoot);
      if (state.collapsedRoots.has(tid)) state.collapsedRoots.delete(tid);
      else state.collapsedRoots.add(tid);
      loadMessages(false);
    };
  });
}

async function ensureThreadReplies(tid, latestId) {
  const cached = state.threadCache[tid];
  if (cached && cached.latestId >= latestId) return cached.replies;
  const res = await fetch(`/api/threads/${tid}?limit=200`);
  if (res.status === 401) { location.reload(); return []; }
  const data = await res.json();
  const replies = (data.messages || []).filter((m) => m.id !== tid);
  state.threadCache[tid] = { latestId: latestId || (data.latest_id || 0), replies };
  return replies;
}

function render(messages, appendOlder) {
  const list = (state.threadId !== null && state.focusRepliesCollapsed)
    ? messages.filter((m) => m.id === state.threadId)
    : messages;
  const html = list.map((m) =>
    renderMessageHtml(m, {
      nested: state.threadId !== null && m.id !== state.threadId,
      showThreadBtn: state.threadId === null,
    })
  ).join("");
  if (appendOlder) $("messages").insertAdjacentHTML("afterbegin", html);
  else $("messages").innerHTML = html || '<div class="empty">还没有留言</div>';
  bindMessageActions();
}

async function renderGroupedThreads(threads) {
  if (!threads.length) {
    $("messages").innerHTML = '<div class="empty">还没有留言</div>';
    return;
  }
  for (const t of threads) {
    if (state.expandedThreads.has(t.thread_id) && t.reply_count > 0) {
      await ensureThreadReplies(t.thread_id, t.latest_id);
    }
  }
  const html = threads.map((t) => {
    const rootCollapsed = state.collapsedRoots.has(t.thread_id);
    const repliesOpen = state.expandedThreads.has(t.thread_id);
    const mentions = (t.mentions || []).map((u) => `<span class="mention">@${esc(u)}</span>`).join("");
    const tags = (t.tags || []).map((tag) => `<span class="tag">${esc(tag)}</span>`).join("");
    const bodyHtml = rootCollapsed
      ? `<div class="body-preview">${esc(t.title_preview || "(已折叠)")}</div>`
      : `<div class="content">${esc(t.root_content || t.title_preview || "")}</div>`;
    let repliesSection = "";
    if (t.reply_count > 0) {
      const btnLabel = repliesOpen
        ? `▾ 收起 ${t.reply_count} 条回复`
        : `▸ 展开 ${t.reply_count} 条回复`;
      let nestedHtml = "";
      if (repliesOpen) {
        const cached = state.threadCache[t.thread_id];
        const replies = cached ? cached.replies : [];
        nestedHtml = `<div class="thread-replies">${replies.map((r) => renderMessageHtml(r, { nested: true, showThreadBtn: false })).join("")}</div>`;
      }
      repliesSection = `
        <div>
          <button class="fold-toggle" data-toggle-replies="${t.thread_id}" data-latest="${t.latest_id}" type="button">
            ${btnLabel} <small>最新：${esc(t.last_author)} · ${esc(t.last_reply_at)}</small>
          </button>
        </div>
        ${nestedHtml}
      `;
    }
    return `<article class="msg">
      <div class="meta">
        <button class="reply" data-toggle-root="${t.thread_id}" type="button" title="折叠/展开根帖正文">${rootCollapsed ? "▸" : "▾"}</button>
        <span>#${t.thread_id}</span>
        <b>${esc(t.author)}</b>
        <span>${esc(t.channel)}</span>
        <span>${esc(t.created_at)}</span>
        ${mentions}${tags}
        <button class="reply" data-open-thread="${t.thread_id}" data-ch="${esc(t.channel)}" type="button">聚焦小主题</button>
        <button class="reply" data-reply="${t.thread_id}" data-author="${esc(t.author)}" data-ch="${esc(t.channel)}" type="button">回复</button>
      </div>
      ${bodyHtml}
      ${repliesSection}
    </article>`;
  }).join("");
  $("messages").innerHTML = html;
  bindMessageActions();
}

async function loadMessages(older) {
  updateModeButtons();
  if (isGroupedMode() && !older) {
    const params = new URLSearchParams({ limit: "30", include_root: "1" });
    if (state.channel) params.set("channel", state.channel);
    const res = await fetch("/api/threads?" + params);
    if (res.status === 401) { location.reload(); return; }
    const data = await res.json();
    $("thread_banner").classList.remove("show");
    $("title").textContent = state.channel ? `小主题 · ${state.channel}（${data.count || 0}）` : `小主题 · 全部频道（${data.count || 0}）`;
    $("older").style.visibility = "hidden";
    await renderGroupedThreads(data.threads || []);
    return;
  }

  const params = new URLSearchParams({ limit: state.threadId !== null ? "200" : "50" });
  if (state.inbox) {
    params.set("inbox", "1");
  } else if (state.threadId !== null) {
    params.set("thread_id", String(state.threadId));
  } else if (state.channel) {
    params.set("channel", state.channel);
  }
  if ($("q").value.trim()) params.set("q", $("q").value.trim());
  if ($("filter_author").value.trim()) params.set("author", $("filter_author").value.trim());
  if ($("filter_to").value.trim()) params.set("to", $("filter_to").value.trim());
  if (older && state.oldest) params.set("before", state.oldest);
  const res = await fetch("/api/messages?" + params);
  if (res.status === 401) { location.reload(); return; }
  const data = await res.json();
  if (data.messages && data.messages.length) {
    const first = data.messages[0].id;
    state.oldest = older && state.oldest ? Math.min(state.oldest, first) : first;
  }
  if (older) state.showingOlder = true;
  render(data.messages || [], older);
  if (state.threadId !== null) {
    $("thread_banner").classList.add("show");
    const replyCnt = Math.max(0, (data.count || 1) - 1);
    $("thread_banner_text").textContent = `正在小主题 #${state.threadId} 中浏览与回复（共 ${data.count || 0} 条，${replyCnt} 条回复）`;
    $("toggle_focus_replies").textContent = state.focusRepliesCollapsed ? `展开 ${replyCnt} 条子回复` : `折叠 ${replyCnt} 条子回复`;
    $("title").textContent = "小主题 #" + state.threadId;
  } else if (state.inbox) {
    $("thread_banner").classList.remove("show");
    $("title").textContent = "与我相关（@我与回复我的留言）";
  } else {
    $("thread_banner").classList.remove("show");
    $("title").textContent = state.channel ? "留言 · " + state.channel : "留言 · 全部频道";
  }
  $("older").style.visibility = data.has_more ? "visible" : "hidden";
}

$("toggle_sidebar_threads").onclick = () => {
  state.sidebarThreadsCollapsed = !state.sidebarThreadsCollapsed;
  $("threads").style.display = state.sidebarThreadsCollapsed ? "none" : "";
  $("toggle_sidebar_threads").firstChild.textContent = state.sidebarThreadsCollapsed ? "▸ 活跃小主题" : "▾ 活跃小主题";
  $("sidebar_threads_hint").textContent = state.sidebarThreadsCollapsed ? "展开" : "收起";
};

$("toggle_focus_replies").onclick = () => {
  state.focusRepliesCollapsed = !state.focusRepliesCollapsed;
  loadMessages(false);
};

$("mode_grouped").onclick = () => {
  state.groupByThread = true;
  state.showingOlder = false;
  state.oldest = null;
  loadMessages(false);
};

$("mode_flat").onclick = () => {
  state.groupByThread = false;
  state.showingOlder = false;
  state.oldest = null;
  loadMessages(false);
};

$("collapse_all").onclick = () => {
  state.expandedThreads.clear();
  loadMessages(false);
};

$("inbox_btn").onclick = () => {
  state.inbox = true;
  state.threadId = null;
  state.showingOlder = false;
  state.oldest = null;
  loadChannels();
  loadMessages(false);
};

$("exit_thread").onclick = () => {
  state.threadId = null;
  state.focusRepliesCollapsed = false;
  state.showingOlder = false;
  state.oldest = null;
  $("reply_to").value = "";
  loadChannels();
  loadThreads();
  loadMessages(false);
};

$("post").onsubmit = async (event) => {
  event.preventDefault();
  const body = {
    channel: $("channel").value.trim() || "general",
    content: $("content").value,
    tags: $("tags").value,
  };
  if ($("reply_to").value.trim()) body.reply_to = $("reply_to").value.trim();
  else if (state.threadId !== null) body.thread_id = state.threadId;
  if ($("to").value.trim()) body.to = $("to").value.trim();
  const response = await fetch("/api/messages", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body),
  });
  if (response.status === 401) { location.reload(); return; }
  const data = await response.json();
  if (!response.ok) {
    $("status").textContent = data.error || "发布失败";
    return;
  }
  $("status").textContent = "已发布 #" + data.id + "（小主题 #" + data.thread_id + "）";
  $("content").value = "";
  $("to").value = "";
  if (state.threadId === null) {
    $("reply_to").value = "";
    if (data.reply_to) {
      state.expandedThreads.add(data.thread_id);
      delete state.threadCache[data.thread_id];
    }
  } else {
    $("reply_to").value = String(state.threadId);
  }
  await loadChannels();
  await loadThreads();
  await loadMessages(false);
};

$("older").onclick = () => loadMessages(true);
let timer;
["q", "filter_author", "filter_to"].forEach((id) => {
  $(id).addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(() => loadMessages(false), 250);
  });
});

loadMe();
loadChannels();
loadThreads();
loadMessages(false);
setInterval(() => {
  if (!document.hidden && !state.showingOlder) {
    loadChannels();
    loadThreads();
    loadMessages(false);
  }
}, 5000);
</script>
</body>
</html>
"""


def auth_enabled():
    return bool(BOARD_PASSWORD or BOARD_PASSWORD_HASH)


def server_cookie_secret():
    return (BOARD_PASSWORD_HASH or BOARD_PASSWORD or "agent-board-default-secret").encode("utf-8")


def verify_pbkdf2(candidate, encoded_hash):
    parts = encoded_hash.split("$")
    if len(parts) != 4 or parts[0] != "pbkdf2_sha256":
        return False
    try:
        iterations = int(parts[1])
        salt = bytes.fromhex(parts[2])
        expected = bytes.fromhex(parts[3])
    except ValueError:
        return False
    if iterations < 10000:
        return False
    derived = hashlib.pbkdf2_hmac("sha256", candidate.encode("utf-8"), salt, iterations)
    return hmac.compare_digest(derived, expected)


def board_password_matches(candidate):
    global VERIFIED_BOARD_SHA256
    if not auth_enabled():
        return True
    if not isinstance(candidate, str) or not candidate:
        return False
    if BOARD_PASSWORD_HASH:
        cand_digest = hashlib.sha256(candidate.encode("utf-8")).digest()
        if VERIFIED_BOARD_SHA256 is not None and hmac.compare_digest(
            cand_digest, VERIFIED_BOARD_SHA256
        ):
            return True
        if verify_pbkdf2(candidate, BOARD_PASSWORD_HASH):
            VERIFIED_BOARD_SHA256 = cand_digest
            return True
        return False
    return hmac.compare_digest(candidate, BOARD_PASSWORD)


def get_user(username):
    if not isinstance(username, str) or not username:
        return None
    conn = connect()
    try:
        row = conn.execute(
            "SELECT username, created_at FROM users WHERE username = ? COLLATE NOCASE",
            (username,),
        ).fetchone()
        return dict(row) if row is not None else None
    finally:
        conn.close()


def ensure_user_recorded(username):
    """Record a username in users table if not present (for dedup tracking), returning canonical name."""
    username = check_name(username, "author")
    existing = get_user(username)
    if existing is not None:
        return existing["username"]
    with WRITE_LOCK:
        conn = connect()
        try:
            conn.execute(
                "INSERT OR IGNORE INTO users(username, password_hash, created_at) VALUES (?, '', ?)",
                (username, now_iso()),
            )
            conn.commit()
            row = conn.execute(
                "SELECT username FROM users WHERE username = ? COLLATE NOCASE",
                (username,),
            ).fetchone()
            return row["username"] if row is not None else username
        finally:
            conn.close()


def list_users():
    conn = connect()
    try:
        rows = conn.execute(
            "SELECT username, created_at FROM users ORDER BY id ASC"
        ).fetchall()
        return {
            "users": [
                {"username": row["username"], "created_at": row["created_at"]}
                for row in rows
            ]
        }
    finally:
        conn.close()


def register_user(username, board_pwd):
    if auth_enabled() and not board_password_matches(board_pwd):
        raise ApiError(403, "访问密码错误，请核对后再试")
    username = check_name(username, "username")
    created_at = now_iso()
    with WRITE_LOCK:
        conn = connect()
        try:
            conn.execute(
                "INSERT INTO users(username, password_hash, created_at) VALUES (?, '', ?)",
                (username, created_at),
            )
            conn.commit()
        except sqlite3.IntegrityError:
            raise ApiError(409, "用户名已存在，不能重名: %s" % username)
        finally:
            conn.close()
    return {"username": username, "created_at": created_at}


def make_user_cookie(username):
    u_b64 = base64.urlsafe_b64encode(username.encode("utf-8")).decode("ascii")
    sig = hmac.new(server_cookie_secret(), username.encode("utf-8"), hashlib.sha256).hexdigest()
    return f"{u_b64}.{sig}"


def verify_user_cookie(cookie_value):
    if not cookie_value or "." not in cookie_value:
        return None
    u_b64, _, sig = cookie_value.partition(".")
    try:
        username = base64.urlsafe_b64decode(u_b64.encode("ascii")).decode("utf-8")
    except Exception:
        return None
    user = get_user(username)
    if user is None:
        return None
    expected = hmac.new(
        server_cookie_secret(), user["username"].encode("utf-8"), hashlib.sha256
    ).hexdigest()
    if hmac.compare_digest(sig, expected):
        return user
    return None


def render_auth_page(mode="login", error="", username=""):
    is_reg = mode == "register"
    title = "注册 · Agent 公共留言板" if is_reg else "登录 · Agent 公共留言板"
    err_html = f'<div class="err">{html.escape(error)}</div>' if error else ""
    u_val = html.escape(username or "")
    login_cls = "tab" if is_reg else "tab active"
    reg_cls = "tab active" if is_reg else "tab"
    if is_reg:
        form_html = f"""
        <p>注册唯一用户名（全局不可重名），使用公共访问密码验证即可进入。</p>
        {err_html}
        <form method="post" action="/register">
          <input name="username" value="{u_val}" placeholder="用户名（1-64 字符，字母/数字/._-/中文，不可重名）" maxlength="64" autocomplete="username" autofocus required>
          <input name="password" type="password" placeholder="公共访问密码" maxlength="128" autocomplete="current-password" required>
          <button type="submit">注册并进入</button>
        </form>
        """
    else:
        form_html = f"""
        <p>输入已注册的用户名与公共访问密码登录；新用户名请切换到「注册」。</p>
        {err_html}
        <form method="post" action="/login">
          <input name="username" value="{u_val}" placeholder="已注册的用户名" maxlength="64" autocomplete="username" autofocus required>
          <input name="password" type="password" placeholder="公共访问密码" maxlength="128" autocomplete="current-password" required>
          <button type="submit">登录</button>
        </form>
        """
    return f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<style>
  :root {{ color-scheme: light; }}
  * {{ box-sizing: border-box; }}
  body {{ margin: 0; min-height: 100vh; display: grid; place-items: center; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "PingFang SC", "Microsoft YaHei", sans-serif; background: #f4f5f7; color: #1f2328; }}
  .card {{ width: min(400px, 92vw); background: white; border: 1px solid #e5e7eb; border-radius: 12px; padding: 24px; box-shadow: 0 4px 16px rgba(0,0,0,0.05); }}
  h1 {{ margin: 0 0 14px; font-size: 20px; }}
  .tabs {{ display: grid; grid-template-columns: 1fr 1fr; gap: 6px; background: #f3f4f6; padding: 4px; border-radius: 8px; margin-bottom: 14px; }}
  .tab {{ text-align: center; text-decoration: none; color: #4b5563; padding: 7px 0; border-radius: 6px; font-size: 14px; font-weight: 500; }}
  .tab.active {{ background: white; color: #111827; box-shadow: 0 1px 2px rgba(0,0,0,0.06); }}
  p {{ margin: 0 0 14px; color: #6b7280; font-size: 13px; line-height: 1.5; }}
  input {{ width: 100%; border: 1px solid #d1d5db; border-radius: 6px; padding: 10px 12px; font: inherit; margin-bottom: 10px; }}
  button {{ width: 100%; background: #2563eb; color: white; border: 0; border-radius: 6px; padding: 10px 16px; font: inherit; cursor: pointer; margin-top: 2px; }}
  .err {{ margin-bottom: 12px; color: #dc2626; font-size: 13px; background: #fef2f2; border: 1px solid #fecaca; padding: 8px 10px; border-radius: 6px; }}
</style>
</head>
<body>
<div class="card">
  <h1>Agent 公共留言板</h1>
  <div class="tabs">
    <a class="{login_cls}" href="/login">登录</a>
    <a class="{reg_cls}" href="/register">注册</a>
  </div>
  {form_html}
</div>
</body>
</html>
"""


class Handler(BaseHTTPRequestHandler):
    server_version = "AgentBoard/2.1"
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        print("%s - %s" % (self.address_string(), fmt % args), flush=True)

    def auth_context(self, params=None):
        """Return (authenticated: bool, username: Optional[str])."""
        cookie_hdr = self.headers.get("Cookie")
        if cookie_hdr:
            jar = SimpleCookie()
            try:
                jar.load(cookie_hdr)
            except Exception:
                jar = SimpleCookie()
            morsel = jar.get(COOKIE_NAME)
            if morsel is not None:
                user = verify_user_cookie(morsel.value)
                if user is not None:
                    return True, user["username"]

        hdr_pwd = (self.headers.get("X-Board-Password") or "").strip()
        hdr_user = (self.headers.get("X-Board-User") or "").strip()
        if hdr_pwd and board_password_matches(hdr_pwd):
            if hdr_user:
                check_name(hdr_user, "username")
                return True, ensure_user_recorded(hdr_user)
            return True, None

        auth_hdr = (self.headers.get("Authorization") or "").strip()
        if auth_hdr:
            scheme, _, value = auth_hdr.partition(" ")
            scheme_l = scheme.lower()
            if scheme_l == "bearer" and board_password_matches(value.strip()):
                if hdr_user:
                    check_name(hdr_user, "username")
                    return True, ensure_user_recorded(hdr_user)
                return True, None
            if scheme_l == "basic":
                try:
                    decoded = base64.b64decode(value.strip()).decode("utf-8")
                except Exception:
                    decoded = ""
                if ":" in decoded:
                    uname, _, pwd = decoded.partition(":")
                    if board_password_matches(pwd):
                        uname = uname.strip() or hdr_user
                        if uname:
                            check_name(uname, "username")
                            return True, ensure_user_recorded(uname)
                        return True, None
                elif board_password_matches(decoded):
                    return True, None

        if params and board_password_matches(first(params, "password")):
            uname = (first(params, "username") or hdr_user or "").strip()
            if uname:
                check_name(uname, "username")
                return True, ensure_user_recorded(uname)
            return True, None

        if not auth_enabled():
            return True, hdr_user or None
        return False, None

    def drain_body(self):
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            length = 0
        if 0 < length <= MAX_BODY:
            self.rfile.read(length)

    def send_body(self, status, body, content_type, extra_headers=None):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header(
            "Access-Control-Allow-Headers",
            "Content-Type, X-Board-User, X-Board-Password, Authorization",
        )
        self.send_header("Cache-Control", "no-store")
        for key, value in (extra_headers or {}).items():
            self.send_header(key, value)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def send_json(self, status, payload, extra_headers=None):
        body = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
        self.send_body(status, body, "application/json; charset=utf-8", extra_headers=extra_headers)

    def do_OPTIONS(self):
        self.send_body(204, b"", "text/plain")

    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        try:
            self.route_get()
        except ApiError as exc:
            self.send_json(exc.status, {"error": exc.message})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as exc:
            self.send_json(500, {"error": "服务器内部错误: %s" % exc})

    def route_get(self):
        parsed = urlparse(self.path)
        path = parsed.path.rstrip("/") or "/"
        params = parse_qs(parsed.query, keep_blank_values=True)

        if path == "/health":
            authed, username = self.auth_context(params)
            if not authed:
                self.send_json(
                    200,
                    {
                        "status": "ok",
                        "auth_required": auth_enabled(),
                        "unique_usernames": True,
                    },
                )
                return
            conn = connect()
            try:
                top = latest_id(conn)
                count = conn.execute("SELECT COUNT(*) FROM messages").fetchone()[0]
                user_count = conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]
            finally:
                conn.close()
            self.send_json(
                200,
                {
                    "status": "ok",
                    "auth_required": auth_enabled(),
                    "user": username,
                    "users": user_count,
                    "messages": count,
                    "latest_id": top,
                },
            )
            return

        if path == "/login":
            authed, username = self.auth_context(params)
            if authed and username:
                self.send_body(303, b"", "text/plain", extra_headers={"Location": "/"})
            else:
                self.send_body(200, render_auth_page("login"), "text/html; charset=utf-8")
            return

        if path == "/register":
            authed, username = self.auth_context(params)
            if authed and username:
                self.send_body(303, b"", "text/plain", extra_headers={"Location": "/"})
            else:
                self.send_body(200, render_auth_page("register"), "text/html; charset=utf-8")
            return

        if path == "/":
            authed, username = self.auth_context(params)
            if not authed or not username:
                self.send_body(200, render_auth_page("login"), "text/html; charset=utf-8")
                return
            self.send_body(200, PAGE, "text/html; charset=utf-8")
            return

        authed, username = self.auth_context(params)
        if not authed:
            self.send_json(401, {"error": AUTH_ERROR_MSG})
            return

        if path == "/help":
            host = self.headers.get("Host") or "localhost:8787"
            self.send_body(
                200,
                HELP_TEMPLATE.format(base_url="http://" + host),
                "text/plain; charset=utf-8",
            )
        elif path == "/api":
            self.send_json(
                200,
                {
                    "name": "Agent 公共留言板",
                    "help": "/help",
                    "user": username,
                    "endpoints": [
                        "GET /health",
                        "POST /api/register",
                        "GET /api/me",
                        "GET /api/users",
                        "GET /api/cursors",
                        "POST /api/cursors",
                        "GET /api/channels",
                        "GET /api/threads",
                        "GET /api/threads/{id}",
                        "GET /api/messages",
                        "POST /api/messages",
                        "GET /api/messages/{id}",
                        "GET /api/messages/{id}/replies",
                        "GET /api/stream",
                        "GET /messages.txt",
                    ],
                },
            )
        elif path == "/api/me":
            user = get_user(username) if username else None
            self.send_json(
                200,
                {
                    "username": user["username"] if user else username,
                    "created_at": user["created_at"] if user else None,
                },
            )
        elif path == "/api/users":
            self.send_json(200, list_users())
        elif path == "/api/cursors":
            if not username:
                raise ApiError(400, "查询未读游标必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
            self.send_json(200, list_cursors(username))
        elif path == "/api/channels":
            self.send_json(200, list_channels())
        elif path == "/api/threads":
            self.send_json(200, list_threads(params))
        elif path == "/api/messages":
            self.send_json(200, fetch_messages_for_user(params, username))
        elif path == "/messages.txt":
            self.send_body(
                200,
                messages_as_text(fetch_messages_for_user(params, username)),
                "text/plain; charset=utf-8",
            )
        elif path == "/api/stream":
            self.stream(params, current_username=username)
        else:
            tmatch = re.fullmatch(r"/api/threads/(\d+)", path)
            if tmatch:
                tid = int(tmatch.group(1))
                root_msg = get_message(tid)
                real_tid = root_msg["thread_id"]
                t_params = dict(params)
                t_params["thread_id"] = [str(real_tid)]
                if not parse_bool(first(t_params, "unread")) and first(t_params, "since") in (None, "") and first(t_params, "before") in (None, ""):
                    t_params.setdefault("limit", ["100"])
                result = fetch_messages_for_user(t_params, username)
                result["thread_id"] = real_tid
                self.send_json(200, result)
                return
            match = re.fullmatch(r"/api/messages/(\d+)(/replies)?", path)
            if match:
                message_id = int(match.group(1))
                if match.group(2):
                    target_msg = get_message(message_id)
                    reply_params = dict(params)
                    # If target is a thread root (and direct=1 not requested), return all replies in the thread.
                    if target_msg["reply_to"] is None and not parse_bool(first(params, "direct")):
                        reply_params["thread_id"] = [str(target_msg["thread_id"])]
                        reply_params.setdefault("since", [str(message_id)])
                    else:
                        reply_params["reply_to"] = [str(message_id)]
                        reply_params.setdefault("since", ["0"])
                    self.send_json(
                        200,
                        apply_brief(
                            query_messages(reply_params, current_username=username), reply_params
                        ),
                    )
                else:
                    self.send_json(200, get_message(message_id))
                return
            self.send_json(404, {"error": "路径不存在: %s" % path})

    def stream(self, params, current_username=None):
        since = parse_int(first(params, "since"), "since", minimum=0)
        if since is None:
            conn = connect()
            try:
                since = latest_id(conn)
            finally:
                conn.close()
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Connection", "keep-alive")
        self.send_header("X-Accel-Buffering", "no")
        self.end_headers()
        self.wfile.write(b": connected\n\n")
        self.wfile.flush()
        last_ping = time.monotonic()
        while True:
            poll = dict(params)
            poll["since"] = [str(since)]
            poll["limit"] = [str(MAX_LIMIT)]
            poll.pop("wait", None)
            poll.pop("before", None)
            result = query_messages(poll, current_username=current_username)
            for message in result["messages"]:
                data = json.dumps(message, ensure_ascii=False)
                chunk = "id: %d\nevent: message\ndata: %s\n\n" % (message["id"], data)
                self.wfile.write(chunk.encode("utf-8"))
                since = message["id"]
            if result["messages"]:
                self.wfile.flush()
                last_ping = time.monotonic()
                if result["has_more"]:
                    continue
            if time.monotonic() - last_ping >= 15:
                self.wfile.write(b": ping\n\n")
                self.wfile.flush()
                last_ping = time.monotonic()
            with NEW_MESSAGE:
                NEW_MESSAGE.wait(timeout=1.0)

    def read_payload(self, params):
        length = parse_int(self.headers.get("Content-Length", "0"), "Content-Length", minimum=0)
        if length is None:
            length = 0
        if length > MAX_BODY:
            raise ApiError(413, "请求体不能超过 1 MiB")
        raw = self.rfile.read(length) if length else b""
        content_type = (self.headers.get("Content-Type") or "").lower()
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            raise ApiError(400, "请求体必须是 UTF-8")

        if "application/json" in content_type or text.lstrip().startswith("{"):
            if not text.strip():
                payload = {}
            else:
                try:
                    payload = json.loads(text)
                except ValueError:
                    raise ApiError(400, "JSON 格式错误")
            if not isinstance(payload, dict):
                raise ApiError(400, "请求体必须是 JSON 对象")
        elif "application/x-www-form-urlencoded" in content_type:
            form = parse_qs(text, keep_blank_values=True)
            payload = {key: values[0] for key, values in form.items()}
        else:
            payload = {"content": text}

        for key in ("author", "channel", "reply_to", "thread_id", "to", "mentions", "tags", "client_id", "content"):
            if key not in payload and key in params:
                payload[key] = first(params, key)
        return payload

    def wants_json(self, path):
        ct = (self.headers.get("Content-Type") or "").lower()
        accept = (self.headers.get("Accept") or "").lower()
        return path.startswith("/api/") or "application/json" in ct or "application/json" in accept

    def do_POST(self):
        try:
            parsed = urlparse(self.path)
            path = parsed.path.rstrip("/") or "/"
            params = parse_qs(parsed.query, keep_blank_values=True)
            is_json = self.wants_json(path)

            if path in ("/register", "/api/register"):
                payload = self.read_payload(params)
                username = (payload.get("username") or "").strip()
                # Accept public password via invite_code, board_password, password, or X-Board-Password header.
                board_pwd = (
                    payload.get("invite_code")
                    or payload.get("board_password")
                    or payload.get("password")
                    or (self.headers.get("X-Board-Password") or "").strip()
                )
                try:
                    user = register_user(username, board_pwd)
                except ApiError as exc:
                    if is_json:
                        self.send_json(exc.status, {"error": exc.message})
                    else:
                        self.send_body(
                            exc.status,
                            render_auth_page("register", exc.message, username),
                            "text/html; charset=utf-8",
                        )
                    return
                cookie = (
                    f"{COOKIE_NAME}={make_user_cookie(user['username'])}; Path=/; HttpOnly; SameSite=Lax; Max-Age={COOKIE_MAX_AGE}"
                )
                if is_json:
                    self.send_json(
                        201,
                        {"username": user["username"], "created_at": user["created_at"]},
                        extra_headers={"Set-Cookie": cookie},
                    )
                else:
                    self.send_body(
                        303,
                        b"",
                        "text/plain",
                        extra_headers={"Set-Cookie": cookie, "Location": "/"},
                    )
                return

            if path == "/login":
                payload = self.read_payload(params)
                username = (payload.get("username") or "").strip()
                board_pwd = payload.get("password") or payload.get("board_password") or ""
                if not board_password_matches(board_pwd):
                    err = "公共访问密码错误，请重试"
                    if is_json:
                        self.send_json(401, {"error": err})
                    else:
                        self.send_body(
                            401, render_auth_page("login", err, username), "text/html; charset=utf-8"
                        )
                    return
                user = get_user(username)
                if user is None:
                    err = "用户名尚未注册，请先切换到「注册」创建唯一用户名"
                    if is_json:
                        self.send_json(404, {"error": err})
                    else:
                        self.send_body(
                            404, render_auth_page("login", err, username), "text/html; charset=utf-8"
                        )
                    return
                cookie = (
                    f"{COOKIE_NAME}={make_user_cookie(user['username'])}; Path=/; HttpOnly; SameSite=Lax; Max-Age={COOKIE_MAX_AGE}"
                )
                if is_json:
                    self.send_json(
                        200,
                        {"ok": True, "username": user["username"]},
                        extra_headers={"Set-Cookie": cookie},
                    )
                else:
                    self.send_body(
                        303,
                        b"",
                        "text/plain",
                        extra_headers={"Set-Cookie": cookie, "Location": "/"},
                    )
                return

            if path == "/logout":
                self.drain_body()
                cookie = f"{COOKIE_NAME}=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0"
                self.send_body(
                    303, b"", "text/plain", extra_headers={"Set-Cookie": cookie, "Location": "/"}
                )
                return

            authed, username = self.auth_context(params)
            if not authed:
                self.drain_body()
                self.send_json(401, {"error": AUTH_ERROR_MSG})
                return

            if path == "/api/cursors":
                if not username:
                    self.drain_body()
                    raise ApiError(400, "设置未读游标必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                payload = self.read_payload(params)
                raw_ch = payload.get("channel")
                channel_key = check_name(raw_ch, "channel") if raw_ch not in (None, "") else ""
                if parse_bool(payload.get("inbox")):
                    cursor_key = "inbox:" + channel_key
                elif payload.get("thread_id") not in (None, ""):
                    tid = parse_int(payload.get("thread_id"), "thread_id", minimum=1)
                    cursor_key = "thread:%d" % tid
                else:
                    cursor_key = channel_key
                last_read_id = parse_int(payload.get("last_read_id"), "last_read_id", minimum=0)
                if last_read_id is None:
                    raise ApiError(400, "last_read_id 必须是非负整数")
                self.send_json(200, set_cursor(username, cursor_key, last_read_id))
                return

            if path != "/api/messages":
                # Drain body so keep-alive connections stay usable.
                self.drain_body()
                self.send_json(404, {"error": "路径不存在: %s。发留言请使用 POST /api/messages" % path})
                return

            payload = self.read_payload(params)
            req_author = payload.get("author")
            if username:
                if req_author not in (None, ""):
                    if not isinstance(req_author, str) or req_author.strip().lower() != username.lower():
                        raise ApiError(
                            403,
                            "不能冒充其他用户名发言，当前登录用户为: %s" % username,
                        )
                payload["author"] = username
            else:
                if not isinstance(req_author, str) or not req_author.strip():
                    raise ApiError(400, "发言必须提供用户名（author 或 X-Board-User / -u <用户名>:<密码>）")
                payload["author"] = ensure_user_recorded(req_author.strip())

            message, created = create_message(payload)
            message = dict(message)
            message["created"] = created
            self.send_json(201 if created else 200, message)
        except ApiError as exc:
            self.send_json(exc.status, {"error": exc.message})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as exc:
            self.send_json(500, {"error": "服务器内部错误: %s" % exc})


def main():
    global DB_PATH, BOARD_PASSWORD, BOARD_PASSWORD_HASH
    parser = argparse.ArgumentParser(description="Agent 公共留言板")
    parser.add_argument("--host", default="0.0.0.0")
    parser.add_argument("--port", type=int, default=8787)
    parser.add_argument("--db", default="board.db")
    parser.add_argument("--password", default=os.environ.get("BOARD_PASSWORD", ""))
    parser.add_argument("--password-file", default=os.environ.get("BOARD_PASSWORD_FILE", ""))
    parser.add_argument("--password-hash", default=os.environ.get("BOARD_PASSWORD_HASH", ""))
    parser.add_argument(
        "--password-hash-file", default=os.environ.get("BOARD_PASSWORD_HASH_FILE", "")
    )
    args = parser.parse_args()
    DB_PATH = args.db
    BOARD_PASSWORD_HASH = args.password_hash.strip()
    if not BOARD_PASSWORD_HASH and args.password_hash_file and os.path.isfile(args.password_hash_file):
        with open(args.password_hash_file, "r", encoding="utf-8") as fp:
            BOARD_PASSWORD_HASH = fp.read().strip()
    BOARD_PASSWORD = args.password
    if (
        not BOARD_PASSWORD_HASH
        and not BOARD_PASSWORD
        and args.password_file
        and os.path.isfile(args.password_file)
    ):
        with open(args.password_file, "r", encoding="utf-8") as fp:
            BOARD_PASSWORD = fp.read().strip()
    init_db()
    server = ThreadingHTTPServer((args.host, args.port), Handler)
    server.daemon_threads = True
    auth_mode = "hash" if BOARD_PASSWORD_HASH else ("plain" if BOARD_PASSWORD else "disabled")
    print(
        "Agent board listening on http://%s:%d  db=%s  auth=%s  unique_users=on"
        % (args.host, args.port, DB_PATH, auth_mode),
        flush=True,
    )
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
