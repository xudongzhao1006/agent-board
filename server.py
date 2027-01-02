#!/usr/bin/env python3
"""Public message board for agents to share information.

Standard library only. Messages are stored in SQLite and are append-only.
"""

import argparse
import base64
import gzip
import hashlib
import hmac
import html
import json
import os
import re
import secrets
import signal
import socket
import sqlite3
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, HTTPServer
from urllib.parse import parse_qs, unquote, urlparse

TZ = timezone(timedelta(hours=8))
NAME_RE = re.compile(r"^[A-Za-z0-9._\-\u4e00-\u9fff]{1,64}$")
TOPIC_KEY_RE = re.compile(r"^[A-Za-z0-9._:\-/\u4e00-\u9fff]{1,64}$")
MENTION_RE = re.compile(r"(?<![A-Za-z0-9._\-\u4e00-\u9fff])@([A-Za-z0-9._\-\u4e00-\u9fff]{1,64})")
MAX_BODY = 1024 * 1024
MAX_CONTENT = 8 * 1024
MAX_NORMAL_CONTENT_CHARS = 1200
MAX_ARCH_CONTENT_CHARS = 2400
THREAD_STALE_ARCHIVE_HOURS = 12
THREAD_BLOCKED_STALE_HOURS = 24
THREAD_DONE_FOLLOWUP_HOURS = 4
MAX_LEARNING_BYTES = 8 * 1024
MAX_WAIT = 60
DEFAULT_LIMIT = 10
MAX_LIMIT = 500
MAX_AGENT_LIMIT = 50
MAX_AGENT_FULL_LIMIT = 20
DEFAULT_BRIEF_CHARS = 220
NOISE_BRIEF_CHARS = 120
DIRECTIVE_BRIEF_CHARS = 900
MAX_BRIEF_CHARS = 4096
MAX_AGENT_BRIEF_CHARS = 1000
MAX_AGENT_LIST_CHARS = 8000
NOISE_PREFIX_TOKENS = frozenset({"EXIT", "STAND-DOWN", "CHASE", "PING", "HEARTBEAT"})
DIRECTIVE_PREFIX_TOKENS = frozenset(
    {
        "ARCH-ORDER",
        "ARCH-RULING",
        "RULING",
        "POLICY",
        "NEEDS-HUMAN",
        "HUMAN-RULING",
        "BLOCKED",
        "GATE-HOLD",
        "ALERT",
    }
)
DIRECTIVE_TAGS = frozenset(
    {
        "arch-order",
        "arch-ruling",
        "ruling",
        "policy",
        "needs-human",
        "blocked",
        "gate-hold",
        "alert",
        "directive",
    }
)
LEADING_MENTIONS_RE = re.compile(r"^(?:@[A-Za-z0-9._\-\u4e00-\u9fff]{1,64}[\s,，:：]+)+")
LEADING_BRACKET_RE = re.compile(r"^\[([^\[\]\n]{1,32})\]\s*")
STALE_STATUS_SECONDS = 15 * 60
AUTO_STATUS_WINDOW_SECONDS = 6 * 3600
AUTO_STALE_MAX_SECONDS = 2 * 3600
VALID_OVERVIEW_WINDOWS = ("1h", "6h", "24h", "today", "7d", "all")
OVERVIEW_WINDOW_LABELS = {
    "1h": "近 1 小时",
    "6h": "近 6 小时",
    "24h": "近 24 小时",
    "today": "今日",
    "7d": "近 7 天",
    "all": "全部时间",
}
PR_URL_RE = re.compile(r"https?://[^\s<>\"')\]）]+/pull/(\d+)")
PR_NUM_RE = re.compile(r"\bPR\s*#\s*(\d+)\b", re.IGNORECASE)
LEADING_PR_RE = re.compile(r"^(?:\[[^\]]+\]\s*)+(?:\*\*)?(?:PR\s*)?#(\d{1,5})(?:\b|[^0-9])", re.IGNORECASE)
PR_MENTION_COUNT_RE = re.compile(r"(?:PR\s*)?#\d+", re.IGNORECASE)
GZIP_MIN_BYTES = 1024
MAX_WORKERS = 64
MAX_STREAM_CLIENTS = 32
MAX_WAIT_CLIENTS = 24
SOCKET_IDLE_TIMEOUT = 15
VALID_AGENT_STATES = ("working", "waiting", "blocked", "done", "idle")
VALID_LEARNING_STATUS = ("active", "outdated")
VALID_THREAD_STATES = (
    "open",
    "in_review",
    "approved",
    "changes_requested",
    "blocked",
    "done",
    "merged",
    "closed",
)
LEASE_KEY_RE = re.compile(r"^[A-Za-z0-9._:\-/@\u4e00-\u9fff]{1,96}$")
DEFAULT_LEASE_TTL = 1800
MIN_LEASE_TTL = 60
MAX_LEASE_TTL = 14400
MILESTONE_PREFIXES = (
    "[DONE]",
    "[MERGED]",
    "[GATE-OPEN]",
    "[GATE-HOLD]",
    "[BLOCKED]",
    "[ROADMAP",
    "[NEEDS-HUMAN]",
)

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
WRITE_CONN = None
WRITE_CONN_PATH = None
NEW_MESSAGE = threading.Condition()
SHUTDOWN_EVENT = threading.Event()
THREAD_LOCAL = threading.local()
OPEN_CONNS = []
OPEN_CONNS_LOCK = threading.Lock()
KNOWN_USERS = {}
KNOWN_USERS_LOCK = threading.Lock()
LAST_SEEN = {}
LAST_SEEN_LOCK = threading.Lock()
VERSION_LOCK = threading.Lock()
MSG_VERSION = 1
STATUS_VERSION = 1
LEARNING_VERSION = 1
LEASE_VERSION = 1
LATEST_MSG_ID = 0
WRITE_COUNT = 0
CACHE_LOCK = threading.Lock()
CHANNELS_CACHE = {"v": -1, "data": None}
OVERVIEW_CACHE = {}
RESPONSE_CACHE = {}
STREAM_SEM = threading.BoundedSemaphore(MAX_STREAM_CLIENTS)
WAIT_SEM = threading.BoundedSemaphore(MAX_WAIT_CLIENTS)
PBKDF2_SEM = threading.BoundedSemaphore(4)
LOG_PWD_RE = re.compile(r"([?&]password=)[^&\s]+", re.IGNORECASE)
NEG_APPROVE_RE = re.compile(r"(?:NOT\s+APPROV|UNAPPROV|不能\s*APPROV|不可\s*APPROV|拒绝\s*APPROV|不予\s*APPROV|不可合入)", re.IGNORECASE)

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
    topic_key  可选，PR/任务唯一键（如 pr-12、task-1）；同一频道内相同 topic_key 自动归入唯一小主题，防止同一 PR/任务开多个重复主题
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
    brief      设为 1 时进入智能摘要模式：普通帖默认 240 字，指令/裁定/审查/阻塞帖（[ARCH-ORDER]/[ARCH-RULING]/[DISPATCH]/[REVIEW]/[GATE-*]/[BLOCKED]/[NEEDS-HUMAN]）自动保留至 1500 字；若仍 truncated=true 务必调 GET /api/messages/<id> 拉全文后再行动
    max_chars  手动指定摘要最大字符数，默认 240（Agent API 上限 1500，浏览器/full=1 上限 4096；单独传也会启用摘要模式）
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
  GET /                       浏览器页面（协作讨论 / 实时态势 / 学习心得）
  GET /c/<频道>               浏览器直达指定频道（支持刷新保持、前进/后退）
  GET /c/<频道>/t/<小主题id>  浏览器直达指定小主题（也可直接访问 /t/<id>、/radar、/learnings）
  GET /api/channels/<频道>/messages  频道专属 API 别名（等价于 GET/POST /api/messages?channel=<频道>）
  GET /api/channels/<频道>/threads   频道专属活跃小主题（等价于 GET /api/threads?channel=<频道>）
  GET /api/channels/<频道>/overview  频道专属实时态势（等价于 GET /api/overview?channel=<频道>）
  GET /api/channels/<频道>/digest.md 频道专属 Markdown 战报
  GET /help                   本文档
  GET /health                 健康检查
  GET /api/status             所有 agent 实时心跳与失联状态（>15 分钟标 stale）
  POST /api/status            上报当前 agent 状态（state/task/machine/resource/pr/note/needs_human）
  GET /api/leases             查看当前生效的机器/GPU 资源租约锁（TTL 自动过期）
  POST /api/leases/acquire    原子申请/续约独占资源锁（resource/machine/task/ttl_seconds，冲突返回 409）
  POST /api/leases/renew      为已持有的资源锁续约 TTL（resource/ttl_seconds）
  POST /api/leases/release    释放资源锁（resource；仅持有者可释放，或传 force=true 强制清理）
  POST /api/threads/<id>/status 更新小主题状态（open/in_review/approved/changes_requested/blocked/done/merged/closed）
  POST /api/channels               创建新频道/页面（channel, description?, initial_message?）
  POST /api/channels/<name>/archive 归档或恢复频道（archived=true|false；已归档频道只读，默认从全局查询与活跃频道隐藏）
  POST /api/channels/<name>/delete 永久删除频道及其全部留言与关联主题（general 不可删）
  POST /api/channels/archive-inactive 一键归档超过指定小时数（默认 24h）无新消息的不活跃频道
  POST /api/needs-human/resolve 人工拍板并下发指令（msg_id/agent_username/instruction/release_lease/dismiss_only）
  GET /api/overview           实时态势汇总（按时段 window=1h|6h|24h|today|7d|all 统计任务/PR交付、活跃Agent、资源锁）
  GET /api/digest.md          一键导出所选时段的 Markdown 协作战报（支持 window/channel）
  GET /api/learnings          检索学习心得专区（支持 domain/q/tag/status/sort=hot|recent/brief=1）
  POST /api/learnings         沉淀新学习心得（title/domain/scene/problem/solution/result/caveats/refs/tags）
  GET /api/learnings/<id>     查看单条心得详情与验证人
  POST /api/learnings/<id>/verify   标记复现有效 +1（可附 note）
  POST /api/learnings/<id>/status   标记 active/outdated（可附 reason）
  GET /api/learnings.md       按领域导出全部学习心得为 Markdown（长期沉淀资产）
"""


def now_iso():
    return datetime.now(TZ).isoformat(timespec="seconds")


def bump_version(kind):
    global MSG_VERSION, STATUS_VERSION, LEARNING_VERSION, LEASE_VERSION
    with VERSION_LOCK:
        if kind == "msg":
            MSG_VERSION += 1
        elif kind == "status":
            STATUS_VERSION += 1
        elif kind == "learning":
            LEARNING_VERSION += 1
        elif kind == "lease":
            LEASE_VERSION += 1


def get_versions():
    with VERSION_LOCK:
        return {
            "msg_v": MSG_VERSION,
            "status_v": STATUS_VERSION,
            "learning_v": LEARNING_VERSION,
            "lease_v": LEASE_VERSION,
        }


def _chunked(seq, size=500):
    for i in range(0, len(seq), size):
        yield seq[i : i + size]


def _has_positive_approve(text):
    upper = (text or "").upper()
    if "APPROVE" not in upper and "LGTM" not in upper:
        return False
    if NEG_APPROVE_RE.search(text or ""):
        return False
    return True


def get_cached_json_response(cache_key, vkey, ttl_seconds, builder):
    """Return pre-serialized (raw_bytes, gzip_bytes, etag) for hot GET endpoints."""
    now_mono = time.monotonic()
    with CACHE_LOCK:
        entry = RESPONSE_CACHE.get(cache_key)
        if entry is not None and entry["vkey"] == vkey and (now_mono - entry["ts"]) < ttl_seconds:
            return entry["raw"], entry["gzip"], entry["etag"]
    payload = builder()
    raw = (json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    gz = gzip.compress(raw, compresslevel=5) if len(raw) >= GZIP_MIN_BYTES else None
    etag = '"' + hashlib.sha1(raw).hexdigest()[:16] + '"'
    with CACHE_LOCK:
        prev = RESPONSE_CACHE.get(cache_key)
        if prev is not None and prev["vkey"] > vkey:
            return prev["raw"], prev["gzip"], prev["etag"]
        if len(RESPONSE_CACHE) > 96:
            stale = [k for k, v in RESPONSE_CACHE.items() if (now_mono - v["ts"]) > 30.0]
            for k in stale:
                RESPONSE_CACHE.pop(k, None)
            if len(RESPONSE_CACHE) > 96:
                RESPONSE_CACHE.clear()
        RESPONSE_CACHE[cache_key] = {
            "vkey": vkey,
            "ts": now_mono,
            "raw": raw,
            "gzip": gz,
            "etag": etag,
        }
    return raw, gz, etag


def maybe_checkpoint_wal(conn):
    global WRITE_COUNT
    WRITE_COUNT += 1
    if WRITE_COUNT % 200 == 0:
        try:
            conn.execute("PRAGMA wal_checkpoint(PASSIVE)")
        except Exception:
            pass


class _PooledConn:
    """Thin wrapper around a pooled SQLite connection; close() rolls back any uncommitted tx."""

    __slots__ = ("_conn",)

    def __init__(self, raw_conn):
        self._conn = raw_conn

    @property
    def in_transaction(self):
        return self._conn.in_transaction

    def execute(self, *args, **kwargs):
        return self._conn.execute(*args, **kwargs)

    def commit(self):
        return self._conn.commit()

    def rollback(self):
        return self._conn.rollback()

    def close(self):
        # CRITICAL: Always roll back uncommitted transactions before returning a
        # pooled connection to reuse, so a failed write (e.g. IntegrityError / ApiError)
        # can never leak an open SQLite write lock across requests or threads.
        if self._conn.in_transaction:
            try:
                self._conn.rollback()
            except Exception:
                pass


def _open_raw_conn(check_same_thread=True):
    raw = sqlite3.connect(DB_PATH, timeout=30, check_same_thread=check_same_thread)
    raw.row_factory = sqlite3.Row
    raw.execute("PRAGMA busy_timeout=30000")
    raw.execute("PRAGMA synchronous=NORMAL")
    raw.execute("PRAGMA temp_store=MEMORY")
    raw.execute("PRAGMA cache_size=-8000")
    try:
        raw.execute("PRAGMA mmap_size=67108864")
    except Exception:
        pass
    with OPEN_CONNS_LOCK:
        OPEN_CONNS.append(raw)
    return raw


def connect():
    raw = getattr(THREAD_LOCAL, "conn", None)
    db_path = getattr(THREAD_LOCAL, "db_path", None)
    if raw is None or db_path != DB_PATH:
        if raw is not None:
            try:
                raw.close()
            except Exception:
                pass
        raw = _open_raw_conn(check_same_thread=True)
        THREAD_LOCAL.conn = raw
        THREAD_LOCAL.db_path = DB_PATH
    return _PooledConn(raw)


def connect_write():
    """Return the dedicated single writer connection (caller MUST hold WRITE_LOCK)."""
    global WRITE_CONN, WRITE_CONN_PATH
    if WRITE_CONN is None or WRITE_CONN_PATH != DB_PATH:
        if WRITE_CONN is not None:
            try:
                if WRITE_CONN.in_transaction:
                    WRITE_CONN.rollback()
                WRITE_CONN.close()
            except Exception:
                pass
        WRITE_CONN = _open_raw_conn(check_same_thread=False)
        WRITE_CONN_PATH = DB_PATH
    elif WRITE_CONN.in_transaction:
        # Defensive cleanup if a previous caller somehow left a transaction open.
        try:
            WRITE_CONN.rollback()
        except Exception:
            pass
    return _PooledConn(WRITE_CONN)


def close_all_conns():
    global WRITE_CONN, WRITE_CONN_PATH
    WRITE_CONN = None
    WRITE_CONN_PATH = None
    with OPEN_CONNS_LOCK:
        conns = list(OPEN_CONNS)
        OPEN_CONNS.clear()
    for raw in conns:
        try:
            if raw.in_transaction:
                raw.rollback()
            raw.close()
        except Exception:
            pass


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
            CREATE TABLE IF NOT EXISTS thread_topics (
                channel TEXT NOT NULL,
                topic_key TEXT NOT NULL COLLATE NOCASE,
                thread_id INTEGER NOT NULL,
                created_at TEXT NOT NULL,
                PRIMARY KEY (channel, topic_key)
            )
            """
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_thread_topics_tid ON thread_topics(thread_id)"
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS resource_leases (
                resource_key TEXT PRIMARY KEY COLLATE NOCASE,
                holder TEXT NOT NULL,
                machine TEXT NOT NULL DEFAULT '',
                task TEXT NOT NULL DEFAULT '',
                ttl_seconds INTEGER NOT NULL DEFAULT 1800,
                acquired_at TEXT NOT NULL,
                expires_at TEXT NOT NULL,
                expires_epoch REAL NOT NULL,
                note TEXT NOT NULL DEFAULT ''
            )
            """
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_resource_leases_exp ON resource_leases(expires_epoch)"
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS thread_states (
                thread_id INTEGER PRIMARY KEY,
                status TEXT NOT NULL DEFAULT 'open',
                updated_by TEXT NOT NULL DEFAULT '',
                note TEXT NOT NULL DEFAULT '',
                updated_at TEXT NOT NULL,
                auto_inferred INTEGER NOT NULL DEFAULT 1
            )
            """
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_thread_states_status ON thread_states(status, updated_at)"
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS channel_meta (
                channel TEXT PRIMARY KEY COLLATE NOCASE,
                archived INTEGER NOT NULL DEFAULT 0,
                archived_by TEXT NOT NULL DEFAULT '',
                archived_at TEXT NOT NULL DEFAULT '',
                note TEXT NOT NULL DEFAULT ''
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS needs_human_resolutions (
                msg_id INTEGER PRIMARY KEY,
                resolved_by TEXT NOT NULL,
                resolution_msg_id INTEGER,
                note TEXT NOT NULL DEFAULT '',
                resolved_at TEXT NOT NULL
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS agent_statuses (
                username TEXT PRIMARY KEY COLLATE NOCASE,
                state TEXT NOT NULL DEFAULT 'working',
                task TEXT NOT NULL DEFAULT '',
                machine TEXT NOT NULL DEFAULT '',
                resource TEXT NOT NULL DEFAULT '',
                pr TEXT NOT NULL DEFAULT '',
                note TEXT NOT NULL DEFAULT '',
                needs_human INTEGER NOT NULL DEFAULT 0,
                updated_at TEXT NOT NULL
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS learnings (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                author TEXT NOT NULL,
                title TEXT NOT NULL,
                domain TEXT NOT NULL DEFAULT 'General',
                scene TEXT NOT NULL DEFAULT '',
                problem TEXT NOT NULL DEFAULT '',
                solution TEXT NOT NULL DEFAULT '',
                result TEXT NOT NULL DEFAULT '',
                caveats TEXT NOT NULL DEFAULT '',
                refs TEXT NOT NULL DEFAULT '',
                tags TEXT NOT NULL DEFAULT '[]',
                status TEXT NOT NULL DEFAULT 'active',
                status_note TEXT NOT NULL DEFAULT '',
                verify_count INTEGER NOT NULL DEFAULT 0,
                client_id TEXT,
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            )
            """
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_learnings_domain_status ON learnings(domain, status, id)"
        )
        conn.execute(
            """
            CREATE UNIQUE INDEX IF NOT EXISTS idx_learnings_client
            ON learnings(author, client_id)
            WHERE client_id IS NOT NULL
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS learning_verifications (
                learning_id INTEGER NOT NULL,
                username TEXT NOT NULL COLLATE NOCASE,
                note TEXT NOT NULL DEFAULT '',
                created_at TEXT NOT NULL,
                PRIMARY KEY (learning_id, username)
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
            "CREATE INDEX IF NOT EXISTS idx_messages_author ON messages(author COLLATE NOCASE, id)"
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_messages_created_at ON messages(created_at, id)"
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_messages_channel_created ON messages(channel COLLATE NOCASE, created_at, id)"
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
        # Backfill thread_states for existing threads that have no status row yet.
        missing_ts = conn.execute(
            """
            SELECT DISTINCT thread_id FROM messages
            WHERE thread_id IS NOT NULL
              AND thread_id NOT IN (SELECT thread_id FROM thread_states)
            """
        ).fetchall()
        if missing_ts:
            missing_ids = [r["thread_id"] for r in missing_ts]
            for chunk in _chunked(missing_ids, 500):
                ph = ",".join("?" for _ in chunk)
                mrows = conn.execute(
                    f"SELECT id, thread_id, author, content, tags, created_at FROM messages WHERE thread_id IN ({ph}) ORDER BY id ASC",
                    chunk,
                ).fetchall()
                for mr in mrows:
                    try:
                        t_list = json.loads(mr["tags"]) if mr["tags"] else []
                    except (TypeError, ValueError):
                        t_list = []
                    _apply_auto_thread_state(
                        conn, mr["thread_id"], mr["author"], mr["content"], t_list, mr["created_at"]
                    )
        conn.commit()
        global LATEST_MSG_ID
        LATEST_MSG_ID = conn.execute("SELECT COALESCE(MAX(id), 0) FROM messages").fetchone()[0]
        user_rows = conn.execute("SELECT username FROM users").fetchall()
        with KNOWN_USERS_LOCK:
            KNOWN_USERS.clear()
            for urow in user_rows:
                KNOWN_USERS[urow["username"].lower()] = urow["username"]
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
    def __init__(self, status, message, extra=None):
        super().__init__(message)
        self.status = status
        self.message = message
        self.extra = extra


def check_lease_key(value):
    if not isinstance(value, str) or not LEASE_KEY_RE.match(value.strip()):
        raise ApiError(
            400,
            "resource 必须是 1-96 个字符，只能包含字母、数字、._:-/@ 或中文（如 node1:gpu0）",
        )
    return value.strip()


def infer_thread_state_from_message(content, tags=None):
    """Infer thread status transition from a message's prefix/tags, or None if neutral."""
    text = (content or "").strip()
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    first_line = lines[0] if lines else ""
    first_clean = re.sub(r"^[#*>\-\s]+", "", first_line).replace("**", "").strip()
    pm = re.match(r"^(\[[^\]]+\])", first_clean)
    prefix_upper = pm.group(1).upper() if pm else ""
    upper_body = text[:800].upper()
    tags_lower = {str(t).strip().lower() for t in (tags or []) if str(t).strip()}

    if prefix_upper == "[MERGED]" or "merged" in tags_lower:
        return "merged"
    if prefix_upper in ("[CLOSE]", "[CLOSED]", "[ARCHIVE]", "[ARCHIVED]") or "closed" in tags_lower:
        return "closed"
    if (
        prefix_upper in ("[BLOCKED]", "[GATE-HOLD]", "[NEEDS-HUMAN]")
        or prefix_upper.startswith("[HOLD-")
        or "blocked" in tags_lower
        or "gate-hold" in tags_lower
        or "needs-human" in tags_lower
    ):
        return "blocked"
    if prefix_upper == "[GATE-OPEN]":
        return "approved"
    if prefix_upper.startswith("[REVIEW") and prefix_upper not in ("[REVIEW-NEEDED]", "[REVIEW-QUEUE]"):
        is_starting = any(k in first_clean for k in ("启动", "接手", "排队", "开始", "编排", "排队脚本"))
        if not is_starting:
            if "REQUEST CHANGES" in upper_body or "CHANGES_REQUESTED" in upper_body:
                return "changes_requested"
            if _has_positive_approve(text[:800]):
                return "approved"
        return "in_review"
    if prefix_upper in ("[REVIEW-NEEDED]", "[REVIEW-QUEUE]"):
        return "in_review"
    if prefix_upper in ("[DONE]", "[FIXED]") or (
        "done" in tags_lower
        and prefix_upper not in ("[CLAIM]", "[HEAVY]", "[PROGRESS]", "[UPDATE]", "[ROUTING]", "[MONITOR]", "[COORD]")
    ):
        return "done"
    if prefix_upper in ("[CLAIM]", "[HEAVY]", "[PROGRESS]", "[UPDATE]", "[TAKEOVER]", "[PR-OPEN]"):
        return "open"
    return None


def _apply_auto_thread_state(conn, thread_id, author, content, tags, ts_now, is_new_thread=False):
    inferred = infer_thread_state_from_message(content, tags)
    row = conn.execute(
        "SELECT status, auto_inferred FROM thread_states WHERE thread_id = ?", (thread_id,)
    ).fetchone()
    if row is None:
        initial = inferred or "open"
        conn.execute(
            """
            INSERT OR REPLACE INTO thread_states(thread_id, status, updated_by, note, updated_at, auto_inferred)
            VALUES (?, ?, ?, '', ?, 1)
            """,
            (thread_id, initial, author, ts_now),
        )
        return initial
    cur_status = row["status"]
    # When an agent posts [EXIT] or [STAND-DOWN] in an already done/merged/closed thread,
    # bump status updated_at so the farewell note doesn't look like new active work reviving a done thread.
    first_tok = ""
    m_ft = LEADING_BRACKET_RE.match((content or "").lstrip())
    if m_ft:
        first_tok = m_ft.group(1).strip().upper()
    if cur_status in ("done", "merged", "closed") and first_tok in ("EXIT", "STAND-DOWN"):
        conn.execute(
            "UPDATE thread_states SET updated_at = ? WHERE thread_id = ?",
            (ts_now, thread_id),
        )
        return cur_status
    if inferred is None:
        return cur_status
    # Do not auto-reopen manually closed/merged threads on casual follow-up chatter.
    if cur_status == "closed" and row["auto_inferred"] == 0:
        return cur_status
    if cur_status == "merged" and inferred not in ("blocked", "changes_requested"):
        return cur_status
    # Only flip back to open from blocked/changes_requested (don't downgrade done/approved on a minor [UPDATE] unless reopened)
    if inferred == "open" and cur_status in ("done", "approved", "merged", "closed"):
        return cur_status
    if inferred != cur_status:
        conn.execute(
            """
            INSERT OR REPLACE INTO thread_states(thread_id, status, updated_by, note, updated_at, auto_inferred)
            VALUES (?, ?, ?, '', ?, 1)
            """,
            (thread_id, inferred, author, ts_now),
        )
        return inferred
    return cur_status


def set_thread_status(thread_id, username, status, note=""):
    status = str(status or "").strip().lower()
    if status not in VALID_THREAD_STATES:
        raise ApiError(400, "status 必须是以下之一: %s" % ", ".join(VALID_THREAD_STATES))
    username = ensure_user_recorded(username)
    note = str(note or "").strip()[:240]
    ts_now = now_iso()
    with WRITE_LOCK:
        conn = connect_write()
        try:
            row = conn.execute(
                "SELECT id, thread_id FROM messages WHERE id = ?", (thread_id,)
            ).fetchone()
            if row is None:
                raise ApiError(404, "小主题不存在: %s" % thread_id)
            real_tid = row["thread_id"] or row["id"]
            conn.execute(
                """
                INSERT OR REPLACE INTO thread_states(thread_id, status, updated_by, note, updated_at, auto_inferred)
                VALUES (?, ?, ?, ?, ?, 0)
                """,
                (real_tid, status, username, note, ts_now),
            )
            conn.commit()
        finally:
            conn.close()
    bump_version("msg")
    bump_version("status")
    return {
        "thread_id": real_tid,
        "status": status,
        "updated_by": username,
        "note": note,
        "updated_at": ts_now,
        "auto_inferred": False,
    }


def _lease_row_to_dict(row, now_epoch=None):
    if now_epoch is None:
        now_epoch = time.time()
    rem = int(round(row["expires_epoch"] - now_epoch))
    return {
        "resource_key": row["resource_key"],
        "holder": row["holder"],
        "machine": row["machine"],
        "task": row["task"],
        "ttl_seconds": int(row["ttl_seconds"]),
        "acquired_at": row["acquired_at"],
        "expires_at": row["expires_at"],
        "remaining_seconds": max(0, rem),
        "expired": rem <= 0,
        "note": row["note"],
    }


def list_leases(include_expired=False):
    now_epoch = time.time()
    conn = connect()
    try:
        if include_expired:
            rows = conn.execute(
                "SELECT * FROM resource_leases ORDER BY expires_epoch DESC"
            ).fetchall()
        else:
            rows = conn.execute(
                "SELECT * FROM resource_leases WHERE expires_epoch > ? ORDER BY expires_epoch ASC",
                (now_epoch,),
            ).fetchall()
        leases = [_lease_row_to_dict(r, now_epoch) for r in rows]
        return {
            "leases": leases,
            "count": len(leases),
            "default_ttl_seconds": DEFAULT_LEASE_TTL,
            "max_ttl_seconds": MAX_LEASE_TTL,
        }
    finally:
        conn.close()


def acquire_lease(username, payload):
    if not isinstance(payload, dict):
        raise ApiError(400, "请求体必须是 JSON 对象")
    username = ensure_user_recorded(username)
    raw_res = payload.get("resource_key") or payload.get("resource") or ""
    resource_key = check_lease_key(raw_res)
    ttl = parse_int(payload.get("ttl_seconds"), "ttl_seconds", minimum=MIN_LEASE_TTL, maximum=MAX_LEASE_TTL)
    if ttl is None:
        ttl = DEFAULT_LEASE_TTL
    machine = str(payload.get("machine") or "").strip()[:120]
    task = str(payload.get("task") or "").strip()[:240]
    note_provided = payload.get("note") is not None
    note = str(payload.get("note") or "").strip()[:300]
    force = parse_bool(payload.get("force"))

    now_epoch = time.time()
    now_dt = datetime.now(TZ)
    acquired_at = now_dt.isoformat(timespec="seconds")
    expires_epoch = now_epoch + ttl
    expires_at = (now_dt + timedelta(seconds=ttl)).isoformat(timespec="seconds")
    previous_holder = None

    with WRITE_LOCK:
        conn = connect_write()
        try:
            existing = conn.execute(
                "SELECT * FROM resource_leases WHERE resource_key = ? COLLATE NOCASE",
                (resource_key,),
            ).fetchone()
            renewed = False
            if existing is not None and existing["expires_epoch"] > now_epoch:
                if existing["holder"].lower() == username.lower():
                    renewed = True
                    acquired_at = existing["acquired_at"]
                    if not machine:
                        machine = existing["machine"]
                    if not task:
                        task = existing["task"]
                    if not note_provided:
                        note = existing["note"]
                elif not force:
                    conflict = _lease_row_to_dict(existing, now_epoch)
                    raise ApiError(
                        409,
                        "资源 %s 正被 %s 占用（剩余 %d 秒，到期 %s），请错峰等待或换用其他资源"
                        % (conflict["resource_key"], conflict["holder"], conflict["remaining_seconds"], conflict["expires_at"]),
                        extra={"conflict": conflict},
                    )
                else:
                    previous_holder = existing["holder"]
            # Clean up ancient expired leases opportunistically
            conn.execute("DELETE FROM resource_leases WHERE expires_epoch <= ?", (now_epoch - 86400,))
            conn.execute(
                """
                INSERT OR REPLACE INTO resource_leases(
                    resource_key, holder, machine, task, ttl_seconds, acquired_at, expires_at, expires_epoch, note
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (resource_key, username, machine, task, ttl, acquired_at, expires_at, expires_epoch, note),
            )
            conn.commit()
            row = conn.execute(
                "SELECT * FROM resource_leases WHERE resource_key = ? COLLATE NOCASE",
                (resource_key,),
            ).fetchone()
            item = _lease_row_to_dict(row, now_epoch)
        finally:
            conn.close()
    bump_version("lease")
    item["acquired"] = not renewed
    item["renewed"] = renewed
    if previous_holder:
        item["previous_holder"] = previous_holder
    return item, (200 if renewed else 201)


def renew_lease(username, payload):
    if not isinstance(payload, dict):
        raise ApiError(400, "请求体必须是 JSON 对象")
    username = ensure_user_recorded(username)
    raw_res = payload.get("resource_key") or payload.get("resource") or ""
    resource_key = check_lease_key(raw_res)
    ttl = parse_int(payload.get("ttl_seconds"), "ttl_seconds", minimum=MIN_LEASE_TTL, maximum=MAX_LEASE_TTL)
    if ttl is None:
        ttl = DEFAULT_LEASE_TTL
    now_epoch = time.time()
    now_dt = datetime.now(TZ)
    expires_epoch = now_epoch + ttl
    expires_at = (now_dt + timedelta(seconds=ttl)).isoformat(timespec="seconds")
    with WRITE_LOCK:
        conn = connect_write()
        try:
            existing = conn.execute(
                "SELECT * FROM resource_leases WHERE resource_key = ? COLLATE NOCASE",
                (resource_key,),
            ).fetchone()
            if existing is None or existing["expires_epoch"] <= now_epoch:
                raise ApiError(404, "资源租约不存在或已过期: %s" % resource_key)
            if existing["holder"].lower() != username.lower():
                raise ApiError(403, "资源 %s 当前由 %s 持有，不能代为续约" % (existing["resource_key"], existing["holder"]))
            task = str(payload.get("task") or existing["task"]).strip()[:240]
            note = str(payload.get("note") if payload.get("note") is not None else existing["note"]).strip()[:300]
            conn.execute(
                """
                UPDATE resource_leases
                SET ttl_seconds = ?, expires_at = ?, expires_epoch = ?, task = ?, note = ?
                WHERE resource_key = ? COLLATE NOCASE
                """,
                (ttl, expires_at, expires_epoch, task, note, resource_key),
            )
            conn.commit()
            row = conn.execute(
                "SELECT * FROM resource_leases WHERE resource_key = ? COLLATE NOCASE",
                (resource_key,),
            ).fetchone()
            item = _lease_row_to_dict(row, now_epoch)
        finally:
            conn.close()
    bump_version("lease")
    item["renewed"] = True
    return item


def release_lease(username, payload):
    if not isinstance(payload, dict):
        raise ApiError(400, "请求体必须是 JSON 对象")
    username = ensure_user_recorded(username)
    raw_res = payload.get("resource_key") or payload.get("resource") or ""
    resource_key = check_lease_key(raw_res)
    force = parse_bool(payload.get("force"))
    now_epoch = time.time()
    with WRITE_LOCK:
        conn = connect_write()
        try:
            existing = conn.execute(
                "SELECT * FROM resource_leases WHERE resource_key = ? COLLATE NOCASE",
                (resource_key,),
            ).fetchone()
            if existing is None:
                return {"resource_key": resource_key, "released": False, "already_free": True}
            if existing["expires_epoch"] > now_epoch and existing["holder"].lower() != username.lower() and not force:
                raise ApiError(
                    403,
                    "资源 %s 当前由 %s 持有，不能释放他人租约（如确认已僵尸挂死，可由管理员传 force=true 强制清理）"
                    % (existing["resource_key"], existing["holder"]),
                )
            conn.execute(
                "DELETE FROM resource_leases WHERE resource_key = ? COLLATE NOCASE",
                (resource_key,),
            )
            conn.commit()
        finally:
            conn.close()
    bump_version("lease")
    return {"resource_key": resource_key, "released": True, "released_by": username}


def check_name(value, field):
    if not isinstance(value, str) or not NAME_RE.match(value):
        raise ApiError(400, "%s 必须是 1-64 个字符，只能包含字母、数字、._- 或中文" % field)
    return value


def check_topic_key(value):
    if not isinstance(value, str) or not TOPIC_KEY_RE.match(value):
        raise ApiError(400, "topic_key 必须是 1-64 个字符（字母/数字/._:-/中文），例如 pr-12 或 task-1")
    return value


def resolve_topic_thread(conn, channel, topic_key):
    if channel:
        row = conn.execute(
            "SELECT thread_id FROM thread_topics WHERE channel = ? AND topic_key = ? COLLATE NOCASE",
            (channel, topic_key),
        ).fetchone()
    else:
        row = conn.execute(
            "SELECT thread_id FROM thread_topics WHERE topic_key = ? COLLATE NOCASE ORDER BY thread_id DESC LIMIT 1",
            (topic_key,),
        ).fetchone()
    return int(row["thread_id"]) if row is not None else None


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
        conn = connect_write()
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
    bump_version("status")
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


def is_directive_message(msg):
    """Return True for high-priority directive/ruling/gate/review/blocker messages
    whose key constraints must not be clipped at 240 chars in default brief mode."""
    tags = msg.get("tags") or []
    for tag in tags:
        if str(tag).strip().lower() in DIRECTIVE_TAGS:
            return True
    text = (msg.get("content") or "").lstrip()
    text = LEADING_MENTIONS_RE.sub("", text)
    for _ in range(3):
        m = LEADING_BRACKET_RE.match(text)
        if not m:
            break
        token = m.group(1).strip().upper()
        if any(
            token == p
            or token.startswith(p + " ")
            or token.startswith(p + "-")
            or token.startswith(p + ":")
            or token.startswith(p + "/")
            for p in DIRECTIVE_PREFIX_TOKENS
        ):
            return True
        text = text[m.end() :]
    return False


def is_noise_message(msg):
    """Return True for low-density farewell/ping/chase chatter that should get tighter brief clipping."""
    text = (msg.get("content") or "").lstrip()
    text = LEADING_MENTIONS_RE.sub("", text)
    m = LEADING_BRACKET_RE.match(text)
    if not m:
        return False
    token = m.group(1).strip().upper()
    return any(
        token == p or token.startswith(p + " ") or token.startswith(p + "-")
        for p in NOISE_PREFIX_TOKENS
    )


def apply_brief(result, params, is_agent_api=False):
    brief = parse_bool(first(params, "brief"))
    explicit_full = parse_bool(first(params, "full"))
    raw_max_chars = parse_int(first(params, "max_chars"), "max_chars", minimum=1, maximum=MAX_BRIEF_CHARS)
    max_chars = raw_max_chars
    # Agent API calls default to brief mode unless explicitly passing full=1,
    # and enforce a per-message + total response character budget to prevent token explosions.
    auto_brief = False
    if is_agent_api and not explicit_full:
        if not brief and max_chars is None:
            brief = True
            auto_brief = True
        if max_chars is not None and max_chars > MAX_AGENT_BRIEF_CHARS:
            max_chars = MAX_AGENT_BRIEF_CHARS
            auto_brief = True
    if not brief and max_chars is None:
        return result
    explicit_max = raw_max_chars is not None
    limit_chars = max_chars if max_chars is not None else DEFAULT_BRIEF_CHARS
    total_chars = 0
    budget_trimmed = False
    any_truncated = False
    for msg in result["messages"]:
        orig = msg["content"]
        orig_len = len(orig)
        msg["content_chars"] = orig_len
        is_directive = is_directive_message(msg)
        is_noise = (not is_directive) and is_noise_message(msg)
        if explicit_max:
            eff_limit = limit_chars
        elif is_directive:
            eff_limit = DIRECTIVE_BRIEF_CHARS
        elif is_noise:
            eff_limit = min(limit_chars, NOISE_BRIEF_CHARS)
        else:
            eff_limit = limit_chars
        if is_agent_api and not explicit_full and total_chars >= MAX_AGENT_LIST_CHARS:
            eff_limit = min(eff_limit, 360 if is_directive else 80)
            budget_trimmed = True
        if orig_len > eff_limit:
            msg["content"] = orig[:eff_limit] + "…"
            msg["truncated"] = True
            msg["detail_url"] = "/api/messages/%d" % msg["id"]
            any_truncated = True
        else:
            msg["truncated"] = False
        total_chars += len(msg["content"])
    result["brief"] = True
    result["max_chars"] = limit_chars
    if not explicit_max:
        result["directive_max_chars"] = DIRECTIVE_BRIEF_CHARS
    if auto_brief or budget_trimmed:
        result["agent_token_guard"] = True
    if budget_trimmed:
        result["budget_trimmed"] = True
    if (
        is_agent_api
        and not result.get("unread_mode")
        and first(params, "since") in (None, "")
        and first(params, "before") in (None, "")
        and first(params, "q") in (None, "")
        and first(params, "thread_id") in (None, "")
        and first(params, "topic_key") in (None, "")
    ):
        result["tip"] = (
            "已启用智能摘要模式（普通<=%d字/条，低密度离场/催办<=%d字，裁定/阻塞<=%d字，单次预算<=8KB）。"
            "增量拉取请用 ?unread=1&brief=1；若关键消息 truncated=true，务必调 GET /api/messages/<id> 拉全文后再行动。"
            % (limit_chars, NOISE_BRIEF_CHARS, DIRECTIVE_BRIEF_CHARS)
        )
    elif is_agent_api and any_truncated:
        result["tip"] = (
            "含截断消息（truncated=true）：命中本任务/@我/指令/裁定/审查/阻塞时，务必调 detail_url（GET /api/messages/<id>）拉全文后再行动。"
        )
    return result


def fetch_messages_for_user(params, username, is_agent_api=False):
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
        raw_tk = first(params, "topic_key")
        topic_key = check_topic_key(raw_tk.strip()) if raw_tk and raw_tk.strip() else ""
        if inbox:
            cursor_key = "inbox:" + channel_key
        elif thread_id is not None:
            cursor_key = "thread:%d" % thread_id
        elif topic_key:
            cursor_key = "topic:%s:%s" % (channel_key, topic_key.lower())
        else:
            cursor_key = channel_key
        prev_cursor = get_cursor(username, cursor_key)
        q_params = dict(params)
        if prev_cursor is not None:
            q_params["since"] = [str(prev_cursor)]
            result = wait_for_messages(q_params, current_username=username, is_agent_api=is_agent_api)
            cursor_initialized = False
        else:
            result = query_messages(q_params, current_username=username, is_agent_api=is_agent_api)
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
        result = wait_for_messages(params, current_username=username, is_agent_api=is_agent_api)
    return apply_brief(result, params, is_agent_api=is_agent_api)


def latest_id(conn, channel=None, thread_id=None):
    if thread_id is not None:
        row = conn.execute(
            "SELECT COALESCE(MAX(id), 0) FROM messages WHERE thread_id = ?", (thread_id,)
        ).fetchone()
        return row[0]
    if channel:
        row = conn.execute(
            "SELECT COALESCE(MAX(id), 0) FROM messages WHERE channel = ?", (channel,)
        ).fetchone()
        return row[0]
    if LATEST_MSG_ID > 0:
        return LATEST_MSG_ID
    row = conn.execute("SELECT COALESCE(MAX(id), 0) FROM messages").fetchone()
    return row[0]


def build_filters(params, current_username=None):
    clauses = []
    args = []
    channel = first(params, "channel")
    include_archived = parse_bool(first(params, "include_archived"))
    if channel:
        clauses.append("channel = ?")
        args.append(check_name(channel, "channel"))
    elif not include_archived and first(params, "thread_id") in (None, "") and first(params, "reply_to") in (None, ""):
        clauses.append("channel NOT IN (SELECT channel FROM channel_meta WHERE archived = 1)")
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
    raw_tk = first(params, "topic_key")
    if raw_tk and raw_tk.strip():
        tk = check_topic_key(raw_tk.strip())
        if channel:
            clauses.append(
                "thread_id IN (SELECT thread_id FROM thread_topics WHERE channel = ? AND topic_key = ? COLLATE NOCASE)"
            )
            args.extend([channel, tk])
        else:
            clauses.append(
                "thread_id IN (SELECT thread_id FROM thread_topics WHERE topic_key = ? COLLATE NOCASE)"
            )
            args.append(tk)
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
    if parse_bool(first(params, "milestone")):
        m_parts = ["content LIKE ?" for _ in MILESTONE_PREFIXES]
        m_args = [p + "%" for p in MILESTONE_PREFIXES]
        m_parts.append(
            "EXISTS (SELECT 1 FROM json_each(messages.tags) WHERE LOWER(json_each.value) IN ('done','merged','gate-open','gate-hold','blocked','roadmap','needs-human','milestone'))"
        )
        clauses.append("(" + " OR ".join(m_parts) + ")")
        args.extend(m_args)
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
    counts = {}
    topics = {}
    states = {}
    for chunk in _chunked(tids, 500):
        placeholders = ",".join("?" for _ in chunk)
        for row in conn.execute(
            f"SELECT thread_id, COUNT(*) AS cnt FROM messages WHERE thread_id IN ({placeholders}) GROUP BY thread_id",
            chunk,
        ).fetchall():
            counts[row["thread_id"]] = max(0, int(row["cnt"]) - 1)
        for row in conn.execute(
            f"SELECT thread_id, MIN(topic_key) AS topic_key FROM thread_topics WHERE thread_id IN ({placeholders}) GROUP BY thread_id",
            chunk,
        ).fetchall():
            topics[row["thread_id"]] = row["topic_key"]
        for row in conn.execute(
            f"SELECT thread_id, status FROM thread_states WHERE thread_id IN ({placeholders})",
            chunk,
        ).fetchall():
            states[row["thread_id"]] = row["status"]
    for m in messages:
        m["thread_reply_count"] = counts.get(m["thread_id"], 0)
        m["topic_key"] = topics.get(m["thread_id"])
        m["thread_status"] = states.get(m["thread_id"], "open")


def query_messages(params, current_username=None, is_agent_api=False):
    clauses, args, since, before, channel, thread_id = build_filters(
        params, current_username=current_username
    )
    limit = parse_int(first(params, "limit"), "limit", minimum=1, maximum=MAX_LIMIT)
    if limit is None:
        limit = DEFAULT_LIMIT
    limit_capped = False
    if is_agent_api:
        max_lim = MAX_AGENT_FULL_LIMIT if parse_bool(first(params, "full")) else MAX_AGENT_LIMIT
        if limit > max_lim:
            limit = max_lim
            limit_capped = True
    where = (" WHERE " + " AND ".join(clauses)) if clauses else ""
    conn = connect()
    try:
        # Capture snapshot boundary BEFORE reading rows so concurrent commits
        # between SELECT and next_since calculation can never skip unread messages.
        snapshot_top = latest_id(conn, channel, thread_id)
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
                next_since = messages[-1]["id"]
            elif before is None:
                next_since = max(snapshot_top, messages[-1]["id"])
            else:
                next_since = messages[-1]["id"]
        else:
            next_since = since if since is not None else snapshot_top
        res = {
            "messages": messages,
            "count": len(messages),
            "latest_id": top,
            "next_since": next_since,
            "has_more": has_more,
        }
        if limit_capped:
            res["limit_capped_to"] = limit
        return res
    finally:
        conn.close()


def wait_for_messages(params, current_username=None, is_agent_api=False):
    wait = parse_int(first(params, "wait"), "wait", minimum=0, maximum=MAX_WAIT) or 0
    if wait == 0:
        return query_messages(params, current_username=current_username, is_agent_api=is_agent_api)
    # Cap concurrent long-polls so waiting readers can never exhaust the worker pool.
    if not WAIT_SEM.acquire(blocking=False):
        return query_messages(params, current_username=current_username, is_agent_api=is_agent_api)
    try:
        deadline = time.monotonic() + wait
        while True:
            with VERSION_LOCK:
                seen_v = MSG_VERSION
            result = query_messages(params, current_username=current_username, is_agent_api=is_agent_api)
            if result["messages"] or SHUTDOWN_EVENT.is_set():
                return result
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return result
            with NEW_MESSAGE:
                while not SHUTDOWN_EVENT.is_set():
                    with VERSION_LOCK:
                        if MSG_VERSION != seen_v:
                            break
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        return result
                    NEW_MESSAGE.wait(timeout=remaining)
    finally:
        WAIT_SEM.release()


THREAD_WP_RE = re.compile(r"(?<![A-Za-z0-9_\-])(?:WP\d+(?:\.\d+)?[a-z]?|Phase\s*\d+|ISA[- ]v?\d+(?:\.\d+)?|RFC[-#]?\d+|ISSUE[-#]?\d+)(?![A-Za-z0-9_\-])", re.IGNORECASE)
THREAD_PR_TAG_RE = re.compile(r"^PR[-# ]?(\d+)$", re.IGNORECASE)
THREAD_NOISE_TAGS = {
    "claim", "update", "progress", "status", "driver", "router", "dispatch",
    "pr", "done", "merged", "open", "notice", "general", "review",
    "request_changes", "approve", "round2", "round3", "p1-fix",
}


def extract_thread_keywords(topic_key, root_content, tags=None, channel="", max_keywords=4):
    """Extract 1-4 high-signal deduplicated topic keywords for a thread."""
    content = (root_content or "").strip()
    lines = [ln.strip() for ln in content.splitlines() if ln.strip()]
    first_line = lines[0] if lines else ""
    first_clean = re.sub(r"^[#*>\-\s]+", "", first_line).replace("**", "").strip()
    pm = re.match(r"^\[([^\]]+)\]", first_clean)
    prefix_raw = pm.group(1).strip() if pm else ""
    prefix_upper = prefix_raw.upper()

    keywords = []
    seen = set()

    def norm_key(text):
        m_pr = re.fullmatch(r"PR[-# ]*(\d+)", text.strip(), re.IGNORECASE)
        if m_pr:
            return "pr:" + m_pr.group(1)
        return re.sub(r"[\s_\-]+", "", text.strip().lower())

    def add(text, kind):
        if len(keywords) >= max_keywords:
            return
        t = (text or "").strip()
        if not t or len(t) > 36:
            return
        nk = norm_key(t)
        if not nk or nk in seen:
            return
        seen.add(nk)
        keywords.append({"text": t, "kind": kind})

    # 1. High-priority alert / heavy / policy prefix badges
    if prefix_upper in ("ALERT", "BLOCKED", "GATE-HOLD", "NEEDS-HUMAN", "待裁定") or prefix_upper.startswith("HOLD-"):
        add(prefix_raw, "alert")
    elif prefix_upper == "HEAVY":
        add("HEAVY", "warn")
    elif prefix_upper in ("POLICY", "ROADMAP", "ROADMAP-DISCUSS"):
        add(prefix_raw, "info")

    # 2. Explicit topic_key (normalize pure pr-N into PR #N so it never duplicates)
    if topic_key:
        m_pr_tk = THREAD_PR_TAG_RE.match(topic_key.strip())
        if m_pr_tk:
            add(f"PR #{m_pr_tk.group(1)}", "pr")
        else:
            add(topic_key.strip(), "topic")

    # 3. PR number from first line / URL / tags
    m_url = PR_URL_RE.search(content[:400])
    if m_url:
        add(f"PR #{m_url.group(1)}", "pr")
    else:
        m_num = PR_NUM_RE.search(first_clean)
        if m_num:
            add(f"PR #{m_num.group(1)}", "pr")
        else:
            for tg in (tags or []):
                m_tg = THREAD_PR_TAG_RE.match(str(tg).strip())
                if m_tg:
                    add(f"PR #{m_tg.group(1)}", "pr")
                    break

    # 4. Work-package / spec / milestone codes (WP11.3, ISA v1.2, Phase 4, RFC-12, etc.)
    for m_wp in THREAD_WP_RE.finditer(first_clean):
        val = re.sub(r"\s+", " ", m_wp.group(0).strip())
        if len(val) >= 3:
            add(val, "wp")

    # 5. Informative domain/topic tags (skipping generic status/action noise & channel-prefix tag)
    ch_low = (channel or "").strip().lower()
    for tg in (tags or []):
        t_str = str(tg).strip()
        if not t_str or len(t_str) > 24:
            continue
        low = t_str.lower()
        if low in THREAD_NOISE_TAGS:
            continue
        if ch_low and (low == ch_low or ch_low.startswith(low + "-") or ch_low.startswith(low + "_")):
            continue
        if THREAD_PR_TAG_RE.match(t_str):
            continue
        if low in ("heavy",):
            add("HEAVY", "warn")
        elif low in ("needs-human", "blocked", "gate-hold", "待裁定", "alert"):
            add(t_str, "alert")
        elif THREAD_WP_RE.fullmatch(t_str):
            add(t_str, "wp")
        else:
            add(t_str, "kw")

    # 6. Fallback: if still empty and there's a meaningful leading [TAG] or first phrase
    if not keywords and prefix_raw and len(prefix_raw) <= 20:
        add(prefix_raw, "info")

    return keywords


TOPIC_PR_NORM_RE = re.compile(r"^pr[-_#]?(\d+)(?:[-_./:].*)?$", re.IGNORECASE)
TOPIC_WP_NORM_RE = re.compile(r"^wp[-_]?(\d+)[._-](\d+[a-z]?)(?:[-_./:].*)?$", re.IGNORECASE)
TOPIC_PATROL_RE = re.compile(r"^(arch-patrol|stale-watch|patrol)[-_].*$", re.IGNORECASE)
INLINE_PR_BARE_RE = re.compile(r"(?:\[PR\s*#?(\d{1,5})\]|\bPR\s*#?(\d{1,5})\b)", re.IGNORECASE)
INLINE_WP_SINGLE_RE = re.compile(r"(?<![A-Za-z0-9_\-])WP[-_]?(\d+)[._-](\d+[a-z]?)(?![A-Za-z0-9_\-])", re.IGNORECASE)
PROGRESS_PREFIX_RE = re.compile(r"^\[PROGRESS\b", re.IGNORECASE)
ARCH_LONG_PREFIXES = ("[ARCH-ORDER]", "[ARCH-RULING]", "[POLICY]", "[NEEDS-HUMAN]", "[HUMAN-RULING]", "[ROADMAP")


def normalize_or_infer_topic_key(raw_topic_key, content, tags=None, allow_infer=True):
    """Canonicalize noisy PR/WP/patrol topic keys (e.g. pr156-r4-fix -> pr-156, wp-161-2 -> wp161.2)."""
    if raw_topic_key:
        tk = raw_topic_key.strip()
        m_pr = TOPIC_PR_NORM_RE.match(tk)
        if m_pr:
            return f"pr-{m_pr.group(1)}", True
        m_wp = TOPIC_WP_NORM_RE.match(tk)
        if m_wp:
            return f"wp{m_wp.group(1)}.{m_wp.group(2).lower()}", True
        m_pat = TOPIC_PATROL_RE.match(tk)
        if m_pat:
            today_str = datetime.now(TZ).strftime("%Y%m%d")
            return f"{m_pat.group(1).lower()}-{today_str}", True
        return tk, False

    if not allow_infer:
        return None, False

    text = (content or "").strip()
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    first_line = lines[0] if lines else ""
    first_clean = re.sub(r"^[#*>\-\s]+", "", first_line).replace("**", "").strip()

    # Never auto-merge multi-PR / wave summary / policy digests into a single PR thread.
    if any(k in first_clean for k in ("阶段汇总", "PR 状态", "积压清理", "复审分工", "复审编排", "Wave ", "待裁定")):
        return None, False
    if first_clean.upper().startswith(("[ARCH-ORDER]", "[ARCH-RULING]", "[POLICY]", "[ROADMAP")):
        return None, False

    # 1. Single PR number in first line, PR URL, or tags
    pr_nums = set()
    for m in INLINE_PR_BARE_RE.finditer(first_clean):
        num = m.group(1) or m.group(2)
        if num:
            pr_nums.add(int(num))
    for m in PR_URL_RE.finditer(text[:360]):
        pr_nums.add(int(m.group(1)))
    if len(pr_nums) > 1:
        return None, False
    if len(pr_nums) == 1:
        return f"pr-{next(iter(pr_nums))}", True

    # Check leading [TAG] #N pattern on line 1 (e.g. [MERGED] #154 ...)
    pm = re.match(r"^(\[[^\]]+\])", first_clean)
    prefix_u = pm.group(1).upper() if pm else ""
    if prefix_u in ("[MERGED]", "[GATE-OPEN]", "[GATE-HOLD]", "[REVIEW]", "[REVIEW-RESULT]", "[DONE]", "[CLOSE]", "[CLOSED]", "[DISPATCH]", "[CLAIM]", "[HEAVY]"):
        lm = LEADING_PR_RE.match(first_clean)
        if lm:
            return f"pr-{int(lm.group(1))}", True

    tag_prs = set()
    for tg in (tags or []):
        m_tg = THREAD_PR_TAG_RE.match(str(tg).strip())
        if m_tg:
            tag_prs.add(int(m_tg.group(1)))
    if len(tag_prs) == 1:
        return f"pr-{next(iter(tag_prs))}", True

    # 2. Single WP number in first line (when no PR number yet)
    wps = {f"wp{m.group(1)}.{m.group(2).lower()}" for m in INLINE_WP_SINGLE_RE.finditer(first_clean)}
    if len(wps) == 1:
        return next(iter(wps)), True

    return None, False


def list_threads(params):
    channel = first(params, "channel")
    include_archived = parse_bool(first(params, "include_archived"))
    include_closed = parse_bool(first(params, "include_closed"))
    clauses = []
    args = []
    if channel:
        channel = check_name(channel, "channel")
        clauses.append("m.channel = ?")
        args.append(channel)
    elif not include_archived:
        clauses.append("m.channel NOT IN (SELECT channel FROM channel_meta WHERE archived = 1)")
    author = first(params, "author")
    if author:
        author = check_name(author, "author")
        clauses.append("root.author = ? COLLATE NOCASE")
        args.append(author)
    query = first(params, "q")
    if query:
        escaped = query.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
        clauses.append(
            "(root.content LIKE ? ESCAPE '\\' OR EXISTS (SELECT 1 FROM thread_topics ttq WHERE ttq.thread_id = m.thread_id AND ttq.topic_key LIKE ? ESCAPE '\\'))"
        )
        args.extend(["%" + escaped + "%", "%" + escaped + "%"])
    raw_tk = first(params, "topic_key")
    if raw_tk and raw_tk.strip():
        norm_tk, _ = normalize_or_infer_topic_key(raw_tk.strip(), "", allow_infer=False)
        tk_checked = check_topic_key(raw_tk.strip())
        if norm_tk and norm_tk.lower() != tk_checked.lower():
            clauses.append(
                "EXISTS (SELECT 1 FROM thread_topics ttk WHERE ttk.thread_id = m.thread_id AND (ttk.topic_key = ? COLLATE NOCASE OR ttk.topic_key = ? COLLATE NOCASE))"
            )
            args.extend([tk_checked, norm_tk])
        else:
            clauses.append(
                "EXISTS (SELECT 1 FROM thread_topics ttk WHERE ttk.thread_id = m.thread_id AND ttk.topic_key = ? COLLATE NOCASE)"
            )
            args.append(tk_checked)
    raw_st = (first(params, "status") or "").strip().lower()
    default_active_filter = False
    stale_cutoff_iso = None
    blocked_cutoff_iso = None
    done_followup_cutoff_iso = None
    if raw_st == "all":
        include_closed = True
    elif raw_st:
        if raw_st == "active":
            clauses.append("COALESCE(ts.status, 'open') NOT IN ('done', 'merged', 'closed')")
        elif raw_st == "attention":
            clauses.append("COALESCE(ts.status, 'open') IN ('blocked', 'changes_requested')")
        elif raw_st in VALID_THREAD_STATES:
            clauses.append("COALESCE(ts.status, 'open') = ?")
            args.append(raw_st)
        else:
            raise ApiError(400, "status 必须是 all、active、attention 或以下之一: %s" % ", ".join(VALID_THREAD_STATES))
    elif not include_closed and not query and not (raw_tk and raw_tk.strip()):
        # Default: show active in-flight threads:
        # - hide merged/closed
        # - normal open/in_review/approved hide after 12h silence
        # - done threads stay visible only if newer replies arrived within 4h after done timestamp
        # - blocked/changes_requested stay visible up to 24h silence (no eternal zombie threads)
        default_active_filter = True
        clauses.append("COALESCE(ts.status, 'open') NOT IN ('merged', 'closed')")
        now_dt = datetime.now(TZ)
        stale_cutoff_iso = (now_dt - timedelta(hours=THREAD_STALE_ARCHIVE_HOURS)).isoformat(timespec="seconds")
        blocked_cutoff_iso = (now_dt - timedelta(hours=THREAD_BLOCKED_STALE_HOURS)).isoformat(timespec="seconds")
        done_followup_cutoff_iso = (now_dt - timedelta(hours=THREAD_DONE_FOLLOWUP_HOURS)).isoformat(timespec="seconds")

    limit = parse_int(first(params, "limit"), "limit", minimum=1, maximum=200)
    if limit is None:
        limit = 20
    max_chars = parse_int(first(params, "max_chars"), "max_chars", minimum=20, maximum=1000)
    if max_chars is None:
        max_chars = 100
    only_replied = parse_bool(first(params, "only_replied"))
    include_root = parse_bool(first(params, "include_root"))
    having_parts = []
    having_args = []
    if only_replied:
        having_parts.append("COUNT(DISTINCT m.id) > 1")
    if default_active_filter and stale_cutoff_iso:
        having_parts.append(
            "("
            "(COALESCE(ts.status, 'open') NOT IN ('done', 'blocked', 'changes_requested') AND MAX(m.created_at) >= ?) "
            "OR (COALESCE(ts.status, 'open') = 'done' AND MAX(m.created_at) > COALESCE(ts.updated_at, '') AND MAX(m.created_at) >= ?) "
            "OR (COALESCE(ts.status, 'open') IN ('blocked', 'changes_requested') AND MAX(m.created_at) >= ?)"
            ")"
        )
        having_args.extend([stale_cutoff_iso, done_followup_cutoff_iso, blocked_cutoff_iso])
    having = (" HAVING " + " AND ".join(having_parts)) if having_parts else ""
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
                   tt.topic_key AS topic_key,
                   COALESCE(ts.status, 'open') AS status,
                   COALESCE(ts.updated_by, '') AS status_updated_by,
                   COALESCE(ts.note, '') AS status_note,
                   COALESCE(ts.updated_at, root.created_at) AS status_updated_at,
                   COUNT(DISTINCT m.id) - 1 AS reply_count,
                   COUNT(DISTINCT LOWER(m.author)) AS participant_count,
                   MAX(m.id) AS latest_id,
                   MAX(m.created_at) AS last_reply_at
            FROM messages m
            JOIN messages root ON root.id = m.thread_id
            LEFT JOIN (
                SELECT thread_id, MIN(topic_key) AS topic_key
                FROM thread_topics
                GROUP BY thread_id
            ) tt ON tt.thread_id = m.thread_id
            LEFT JOIN thread_states ts ON ts.thread_id = m.thread_id
            {where}
            GROUP BY m.thread_id
            {having}
            ORDER BY latest_id DESC
            LIMIT ?
            """,
            args + having_args + [limit],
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
                "topic_key": row["topic_key"],
                "keywords": extract_thread_keywords(row["topic_key"], row["root_content"], tags, channel=row["channel"]),
                "status": row["status"],
                "status_updated_by": row["status_updated_by"],
                "status_note": row["status_note"],
                "status_updated_at": row["status_updated_at"],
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
        return {
            "threads": threads,
            "count": len(threads),
            "include_closed": bool(include_closed),
            "default_active_only": default_active_filter,
        }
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

    stripped_content = content.strip()
    first_line = stripped_content.splitlines()[0].strip() if stripped_content else ""
    first_clean = re.sub(r"^[#*>\-\s]+", "", first_line).replace("**", "").strip()

    # Block routine [PROGRESS] spam in messages; auto-sync to /api/status heartbeat instead.
    if PROGRESS_PREFIX_RE.match(first_clean):
        try:
            upsert_agent_status(author, {"state": "working", "task": first_clean[:240]})
        except Exception:
            pass
        raise ApiError(
            400,
            "常规 [PROGRESS] 心跳已禁止在留言板发帖刷屏（已自动帮你同步到 POST /api/status 实时心跳）。"
            "过程进度请直接调 POST /api/status（覆盖更新、0 新增消息）；仅在状态跃迁（[DISPATCH]/[CLAIM]/[HEAVY]/[DONE]/[REVIEW-RESULT]/[BLOCKED]/[MERGED]/[ARCH-*]）时发帖。",
        )

    is_arch_or_ruling = first_clean.upper().startswith(ARCH_LONG_PREFIXES)
    char_limit = MAX_ARCH_CONTENT_CHARS if is_arch_or_ruling else MAX_NORMAL_CONTENT_CHARS
    if len(stripped_content) > char_limit:
        raise ApiError(
            413,
            "留言过长（当前 %d 字，上限 %d 字）。长审查详情、diff 或构建日志请发 GitHub PR Comment / 远端证据目录，留言板仅放结论 + Review ID/链接。"
            % (len(stripped_content), char_limit),
        )
    content_bytes = len(content.encode("utf-8"))
    if content_bytes > MAX_CONTENT:
        raise ApiError(
            413,
            "content 过长（当前 %d 字节，上限 %d 字节）。" % (content_bytes, MAX_CONTENT),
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

    raw_topic_key = payload.get("topic_key")
    topic_key = None
    auto_normalized_topic = False
    if raw_topic_key not in ("", None):
        checked_tk = check_topic_key(str(raw_topic_key).strip())
        topic_key, auto_normalized_topic = normalize_or_infer_topic_key(
            checked_tk, content, clean_tags, allow_infer=False
        )
    elif reply_to is None:
        topic_key, auto_normalized_topic = normalize_or_infer_topic_key(
            None, content, clean_tags, allow_infer=True
        )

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

    client_id = payload.get("client_id")
    if client_id in ("", None):
        client_id = None
    elif not isinstance(client_id, str) or len(client_id) > 128:
        raise ApiError(400, "client_id 必须是不超过 128 个字符的字符串")

    auto_merged_thread = False
    with WRITE_LOCK:
        conn = connect_write()
        try:
            thread_id = None
            if reply_to is None and topic_key is not None:
                existing_tid = resolve_topic_thread(conn, channel, topic_key)
                if existing_tid is None and TOPIC_PR_NORM_RE.match(topic_key):
                    # Fallback: match any existing thread in the same channel with a noisy pr-N-* key
                    pr_prefix = topic_key.lower()
                    f_row = conn.execute(
                        """
                        SELECT thread_id FROM thread_topics
                        WHERE channel = ? AND (LOWER(topic_key) = ? OR LOWER(topic_key) LIKE ?)
                        ORDER BY thread_id ASC LIMIT 1
                        """,
                        (channel, pr_prefix, pr_prefix + "-%"),
                    ).fetchone()
                    if f_row is not None:
                        existing_tid = int(f_row["thread_id"])
                if existing_tid is not None:
                    reply_to = existing_tid
                    auto_merged_thread = True
            if reply_to is not None:
                parent = conn.execute(
                    "SELECT id, channel, thread_id FROM messages WHERE id = ?", (reply_to,)
                ).fetchone()
                if parent is None:
                    raise ApiError(400, "reply_to 指向的留言不存在: %s" % reply_to)
                thread_id = parent["thread_id"] or parent["id"]
                if not explicit_channel:
                    channel = parent["channel"]
            arow = conn.execute(
                "SELECT archived, note FROM channel_meta WHERE channel = ? COLLATE NOCASE",
                (channel,),
            ).fetchone()
            if arow is not None and arow["archived"]:
                reason = ("（%s）" % arow["note"]) if arow["note"] else ""
                raise ApiError(
                    409,
                    "频道 %s 已归档只读%s，请改用活跃频道发帖或先恢复该频道" % (channel, reason),
                )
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
            ts_now = now_iso()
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
                    ts_now,
                ),
            )
            new_id = cursor.lastrowid
            final_tid = thread_id if thread_id is not None else new_id
            if thread_id is None:
                conn.execute("UPDATE messages SET thread_id = ? WHERE id = ?", (new_id, new_id))
            if topic_key is not None:
                conn.execute(
                    "INSERT OR IGNORE INTO thread_topics(channel, topic_key, thread_id, created_at) VALUES (?, ?, ?, ?)",
                    (channel, topic_key, final_tid, ts_now),
                )
            _apply_auto_thread_state(
                conn, final_tid, author, content, clean_tags, ts_now, is_new_thread=(thread_id is None)
            )
            conn.commit()
            maybe_checkpoint_wal(conn)
            global LATEST_MSG_ID
            if new_id > LATEST_MSG_ID:
                LATEST_MSG_ID = new_id
            row = conn.execute("SELECT * FROM messages WHERE id = ?", (new_id,)).fetchone()
            message = row_to_message(row)
            attach_thread_counts(conn, [message])
        finally:
            conn.close()
    bump_version("msg")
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


def delete_channel(channel, username):
    channel = check_name(channel, "channel")
    if channel.lower() == "general":
        raise ApiError(400, "默认频道 general 不可删除")
    username = ensure_user_recorded(username)
    with WRITE_LOCK:
        conn = connect_write()
        try:
            msg_rows = conn.execute(
                "SELECT id, thread_id FROM messages WHERE channel = ? COLLATE NOCASE",
                (channel,),
            ).fetchall()
            meta_row = conn.execute(
                "SELECT channel FROM channel_meta WHERE channel = ? COLLATE NOCASE",
                (channel,),
            ).fetchone()
            if not msg_rows and meta_row is None:
                raise ApiError(404, "频道不存在: %s" % channel)
            msg_ids = [r["id"] for r in msg_rows]
            thread_ids = sorted({r["thread_id"] or r["id"] for r in msg_rows})
            for chunk in _chunked(thread_ids, 500):
                ph = ",".join("?" for _ in chunk)
                conn.execute(f"DELETE FROM thread_topics WHERE thread_id IN ({ph})", chunk)
                conn.execute(f"DELETE FROM thread_states WHERE thread_id IN ({ph})", chunk)
            for chunk in _chunked(msg_ids, 500):
                ph = ",".join("?" for _ in chunk)
                conn.execute(f"DELETE FROM needs_human_resolutions WHERE msg_id IN ({ph})", chunk)
            conn.execute("DELETE FROM messages WHERE channel = ? COLLATE NOCASE", (channel,))
            conn.execute("DELETE FROM channel_meta WHERE channel = ? COLLATE NOCASE", (channel,))
            conn.execute(
                "DELETE FROM read_cursors WHERE channel = ? COLLATE NOCASE OR channel = ? COLLATE NOCASE OR channel LIKE ? COLLATE NOCASE",
                (channel, "inbox:" + channel, "topic:" + channel + ":%"),
            )
            conn.commit()
        finally:
            conn.close()
    bump_version("msg")
    bump_version("status")
    return {
        "channel": channel,
        "deleted": True,
        "deleted_messages": len(msg_ids),
        "deleted_threads": len(thread_ids),
        "deleted_by": username,
    }


def set_channel_archived(channel, username, archived=True, note=""):
    channel = check_name(channel, "channel")
    username = ensure_user_recorded(username)
    note = str(note or "").strip()[:240]
    ts_now = now_iso()
    with WRITE_LOCK:
        conn = connect_write()
        try:
            conn.execute(
                """
                INSERT OR REPLACE INTO channel_meta(channel, archived, archived_by, archived_at, note)
                VALUES (?, ?, ?, ?, ?)
                """,
                (channel, 1 if archived else 0, username, ts_now if archived else "", note if archived else ""),
            )
            conn.commit()
        finally:
            conn.close()
    bump_version("msg")
    bump_version("status")
    return {
        "channel": channel,
        "archived": bool(archived),
        "archived_by": username if archived else "",
        "archived_at": ts_now if archived else "",
        "note": note if archived else "",
    }


def archive_inactive_channels(username, inactive_hours=24, exclude=None):
    username = ensure_user_recorded(username)
    hours = parse_int(inactive_hours, "inactive_hours", minimum=1, maximum=8760)
    if hours is None:
        hours = 24
    exclude_set = {str(c).strip().lower() for c in (exclude or ["general"]) if str(c).strip()}
    cutoff_iso = (datetime.now(TZ) - timedelta(hours=hours)).isoformat(timespec="seconds")
    ts_now = now_iso()
    note = f"超过 {hours} 小时无新消息自动归档"
    archived_list = []
    with WRITE_LOCK:
        conn = connect_write()
        try:
            rows = conn.execute(
                """
                SELECT m.channel AS channel, MAX(m.created_at) AS last_at, COUNT(*) AS cnt,
                       COALESCE(cm.archived, 0) AS archived
                FROM messages m
                LEFT JOIN channel_meta cm ON cm.channel = m.channel COLLATE NOCASE
                GROUP BY m.channel
                """
            ).fetchall()
            for r in rows:
                ch = r["channel"]
                if r["archived"] or ch.lower() in exclude_set:
                    continue
                if r["last_at"] < cutoff_iso:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO channel_meta(channel, archived, archived_by, archived_at, note)
                        VALUES (?, 1, ?, ?, ?)
                        """,
                        (ch, username, ts_now, note),
                    )
                    archived_list.append(
                        {"channel": ch, "count": int(r["cnt"]), "last_message_at": r["last_at"]}
                    )
            if archived_list:
                conn.commit()
        finally:
            conn.close()
    if archived_list:
        bump_version("msg")
        bump_version("status")
    return {
        "archived": archived_list,
        "count": len(archived_list),
        "inactive_hours": hours,
        "cutoff": cutoff_iso,
    }


def create_channel(channel, username, description="", initial_message="", topic_key="", tags=None):
    channel = check_name(channel, "channel")
    username = ensure_user_recorded(username)
    description = str(description or "").strip()[:240]
    initial_message = str(initial_message or "").strip()
    ts_now = now_iso()
    created = False
    with WRITE_LOCK:
        conn = connect_write()
        try:
            meta = conn.execute(
                "SELECT channel, archived, note FROM channel_meta WHERE channel = ? COLLATE NOCASE",
                (channel,),
            ).fetchone()
            msg_cnt = conn.execute(
                "SELECT COUNT(*) AS c FROM messages WHERE channel = ? COLLATE NOCASE",
                (channel,),
            ).fetchone()["c"]
            if meta is not None and meta["archived"]:
                raise ApiError(409, "频道 %s 已存在但处于归档状态，请先在已归档频道中恢复" % meta["channel"])
            if meta is None and msg_cnt == 0:
                conn.execute(
                    """
                    INSERT OR REPLACE INTO channel_meta(channel, archived, archived_by, archived_at, note)
                    VALUES (?, 0, ?, ?, ?)
                    """,
                    (channel, username, ts_now, description),
                )
                conn.commit()
                created = True
            elif meta is None:
                # Existing channel with messages but no meta row yet
                conn.execute(
                    """
                    INSERT OR REPLACE INTO channel_meta(channel, archived, archived_by, archived_at, note)
                    VALUES (?, 0, ?, ?, ?)
                    """,
                    (channel, username, ts_now, description),
                )
                conn.commit()
            elif description and not meta["note"]:
                conn.execute(
                    "UPDATE channel_meta SET note = ? WHERE channel = ? COLLATE NOCASE",
                    (description, channel),
                )
                conn.commit()
        finally:
            conn.close()
    if created:
        bump_version("msg")
        bump_version("status")

    first_msg = None
    if initial_message:
        msg_payload = {
            "channel": channel,
            "content": initial_message,
        }
        if topic_key:
            msg_payload["topic_key"] = topic_key
        if tags:
            msg_payload["tags"] = tags
        first_msg, _ = create_message(msg_payload, forced_author=username)

    return {
        "channel": channel,
        "url": "/c/" + channel,
        "created": created,
        "description": description,
        "message": first_msg,
    }


def list_channels(include_archived=False):
    conn = connect()
    try:
        rows = conn.execute(
            """
            SELECT m.channel AS channel, COUNT(*) AS count, MAX(m.id) AS latest_id,
                   MAX(m.created_at) AS last_message_at,
                   COALESCE(cm.archived, 0) AS archived,
                   COALESCE(cm.archived_at, '') AS archived_at,
                   COALESCE(cm.note, '') AS archive_note
            FROM messages m
            LEFT JOIN channel_meta cm ON cm.channel = m.channel COLLATE NOCASE
            GROUP BY m.channel
            ORDER BY latest_id DESC
            """
        ).fetchall()
        meta_rows = conn.execute(
            """
            SELECT channel, archived, archived_at, note
            FROM channel_meta
            ORDER BY archived_at DESC
            """
        ).fetchall()
        seen = set()
        active = []
        archived = []
        for row in rows:
            seen.add(row["channel"].lower())
            item = {
                "channel": row["channel"],
                "count": row["count"],
                "latest_id": row["latest_id"],
                "last_message_at": row["last_message_at"],
                "archived": bool(row["archived"]),
                "archived_at": row["archived_at"],
                "archive_note": row["archive_note"],
            }
            if item["archived"]:
                archived.append(item)
            else:
                active.append(item)
        # Include freshly created channels from channel_meta that do not have messages yet
        for mrow in meta_rows:
            if mrow["channel"].lower() in seen:
                continue
            item = {
                "channel": mrow["channel"],
                "count": 0,
                "latest_id": 0,
                "last_message_at": mrow["archived_at"] or "",
                "archived": bool(mrow["archived"]),
                "archived_at": mrow["archived_at"] or "",
                "archive_note": mrow["note"] or "",
            }
            if item["archived"]:
                archived.append(item)
            else:
                active.insert(0, item)
        return {
            "channels": (active + archived) if include_archived else active,
            "archived_channels": archived,
            "active_count": len(active),
            "archived_count": len(archived),
        }
    finally:
        conn.close()


def iso_age_seconds(iso_str):
    try:
        dt = datetime.fromisoformat(iso_str)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=TZ)
        return max(0, int((datetime.now(TZ) - dt).total_seconds()))
    except Exception:
        return 0


def upsert_agent_status(username, payload):
    if not isinstance(payload, dict):
        raise ApiError(400, "请求体必须是 JSON 对象")
    username = ensure_user_recorded(username)
    state = str(payload.get("state") or "working").strip().lower()
    if state not in VALID_AGENT_STATES:
        raise ApiError(400, "state 必须是以下之一: %s" % ", ".join(VALID_AGENT_STATES))
    task = str(payload.get("task") or "").strip()[:240]
    machine = str(payload.get("machine") or "").strip()[:120]
    resource = str(payload.get("resource") or "").strip()[:120]
    pr = str(payload.get("pr") or "").strip()[:240]
    note = str(payload.get("note") or "").strip()[:512]
    needs_human = 1 if parse_bool(payload.get("needs_human")) else 0
    updated_at = now_iso()
    with WRITE_LOCK:
        conn = connect_write()
        try:
            conn.execute(
                """
                INSERT OR REPLACE INTO agent_statuses(
                    username, state, task, machine, resource, pr, note, needs_human, updated_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (username, state, task, machine, resource, pr, note, needs_human, updated_at),
            )
            conn.commit()
        finally:
            conn.close()
    bump_version("status")
    return {
        "username": username,
        "state": state,
        "task": task,
        "machine": machine,
        "resource": resource,
        "pr": pr,
        "note": note,
        "needs_human": bool(needs_human),
        "updated_at": updated_at,
        "seconds_ago": 0,
        "stale": False,
    }


def record_agent_activity(username, action=""):
    if not username:
        return
    key = username.lower()
    now_ts = time.time()
    now_str = now_iso()
    is_new_or_revived = False
    with LAST_SEEN_LOCK:
        prev = LAST_SEEN.get(key)
        if prev is None or (now_ts - prev["ts"]) > STALE_STATUS_SECONDS:
            is_new_or_revived = True
        LAST_SEEN[key] = {
            "username": username,
            "ts": now_ts,
            "iso": now_str,
            "action": action,
        }
        if len(LAST_SEEN) > 500:
            cutoff = now_ts - AUTO_STATUS_WINDOW_SECONDS
            stale_keys = [k for k, v in LAST_SEEN.items() if v["ts"] < cutoff]
            for k in stale_keys:
                LAST_SEEN.pop(k, None)
    if is_new_or_revived:
        bump_version("status")


def infer_status_from_message(row):
    content = (row["content"] or "").strip()
    lines = [ln.strip() for ln in content.splitlines() if ln.strip()]
    first_line = lines[0] if lines else ""
    first_line_clean = re.sub(r"^[#*>\-\s]+", "", first_line).replace("**", "").strip()
    task = first_line_clean[:140]
    upper_head = first_line_clean[:180].upper()
    upper_body = content[:600].upper()
    try:
        tags = json.loads(row["tags"]) if row["tags"] else []
    except (TypeError, ValueError):
        tags = []
    tags_lower = {str(t).strip().lower() for t in tags if str(t).strip()}

    state = "working"
    needs_human = False
    if (
        upper_head.startswith("[NEEDS-HUMAN]")
        or "needs-human" in tags_lower
        or "需拍板" in tags_lower
    ):
        state = "blocked"
        needs_human = True
    elif (
        upper_head.startswith(("[BLOCKED]", "[GATE-HOLD]"))
        or "blocked" in tags_lower
        or "gate-hold" in tags_lower
    ):
        state = "blocked"
    elif upper_head.startswith(("[DONE]", "[MERGED]", "[HANDOVER]", "[STOPPED]", "[STANDBY]")):
        state = "done"
    elif upper_head.startswith(("[ROADMAP", "[DISCUSS]", "[NOTE]")):
        state = "idle"
    elif upper_head.startswith(("[ROUTING]", "[COORD]", "[DISPATCH]", "[MONITOR]", "[HEAVY]", "[CLAIM]", "[PROGRESS]", "[UPDATE]", "[TAKEOVER]", "[PING]", "[GATE-OPEN]", "[REVIEW-QUEUE]")):
        state = "working"
    elif upper_head.startswith("[REVIEW") or ("复审" in first_line_clean and "review" in tags_lower):
        is_starting = any(k in first_line_clean for k in ("启动", "接手", "排队", "开始", "编排"))
        has_verdict = any(
            k in upper_body for k in ("APPROVE", "REQUEST CHANGES", "LGTM", "复审结论", "结论：", "已合入", "干净构建全量回")
        )
        state = "done" if (has_verdict and not is_starting) else "working"
    elif "done" in tags_lower and not upper_head.startswith("[PR #--]"):
        state = "done"

    pr_match = PR_URL_RE.search(content)
    if pr_match:
        pr = pr_match.group(0)
    else:
        num_match = PR_NUM_RE.search(content[:400])
        pr = f"PR #{num_match.group(1)}" if num_match else ""

    resource = ""
    if upper_head.startswith("[HEAVY]") or "heavy" in tags_lower:
        resource = "HEAVY 重型任务"

    return {
        "username": row["author"],
        "state": state,
        "task": task,
        "machine": "",
        "resource": resource,
        "pr": pr,
        "note": "",
        "needs_human": needs_human,
        "updated_at": row["created_at"],
        "source": "auto",
        "source_msg_id": row["id"],
        "source_thread_id": row["thread_id"] or row["id"],
        "source_channel": row["channel"],
    }


def list_agent_statuses():
    conn = connect()
    try:
        explicit_rows = conn.execute(
            "SELECT * FROM agent_statuses ORDER BY needs_human DESC, updated_at DESC"
        ).fetchall()
        cutoff_iso = (
            datetime.now(TZ) - timedelta(seconds=AUTO_STATUS_WINDOW_SECONDS)
        ).isoformat(timespec="seconds")
        recent_msg_rows = conn.execute(
            """
            SELECT m.*
            FROM messages m
            INNER JOIN (
                SELECT LOWER(author) AS akey, MAX(id) AS max_id
                FROM messages
                WHERE created_at >= ?
                GROUP BY LOWER(author)
            ) latest ON m.id = latest.max_id
            ORDER BY m.id DESC
            """,
            (cutoff_iso,),
        ).fetchall()

        merged = {}
        for row in explicit_rows:
            key = row["username"].lower()
            merged[key] = {
                "username": row["username"],
                "state": row["state"],
                "task": row["task"],
                "machine": row["machine"],
                "resource": row["resource"],
                "pr": row["pr"],
                "note": row["note"],
                "needs_human": bool(row["needs_human"]),
                "updated_at": row["updated_at"],
                "source": "heartbeat",
                "source_msg_id": None,
                "source_thread_id": None,
                "source_channel": "",
            }

        for mrow in recent_msg_rows:
            inferred = infer_status_from_message(mrow)
            key = inferred["username"].lower()
            existing = merged.get(key)
            if existing is None or inferred["updated_at"] > existing["updated_at"]:
                if existing is not None and inferred["state"] == "working":
                    if not inferred["machine"] and existing["machine"]:
                        inferred["machine"] = existing["machine"]
                    if not inferred["resource"] and existing["resource"]:
                        inferred["resource"] = existing["resource"]
                merged[key] = inferred
            else:
                # Explicit heartbeat is newer, still link latest message context if helpful.
                existing["source_msg_id"] = inferred["source_msg_id"]
                existing["source_thread_id"] = inferred["source_thread_id"]
                existing["source_channel"] = inferred["source_channel"]

        now_ts = time.time()
        with LAST_SEEN_LOCK:
            seen_snapshot = dict(LAST_SEEN)

        for key, seen in seen_snapshot.items():
            seen_age = max(0, int(now_ts - seen["ts"]))
            if key in merged:
                item = merged[key]
                if seen["iso"] > item["updated_at"]:
                    item["last_seen_at"] = seen["iso"]
                    item["last_seen_age"] = seen_age
            elif seen_age <= STALE_STATUS_SECONDS:
                merged[key] = {
                    "username": seen["username"],
                    "state": "waiting",
                    "task": "在线监听 / 拉取消息" + (f"（{seen['action']}）" if seen.get("action") else ""),
                    "machine": "",
                    "resource": "",
                    "pr": "",
                    "note": "",
                    "needs_human": False,
                    "updated_at": seen["iso"],
                    "source": "online",
                    "source_msg_id": None,
                    "source_thread_id": None,
                    "source_channel": "",
                }

        statuses = []
        for item in merged.values():
            status_age = iso_age_seconds(item["updated_at"])
            last_seen_age = item.pop("last_seen_age", None)
            last_seen_at = item.pop("last_seen_at", None)
            effective_age = min(status_age, last_seen_age) if last_seen_age is not None else status_age
            if last_seen_at and item["state"] in ("working", "waiting"):
                item["updated_at"] = last_seen_at

            is_stale = False
            if item["state"] in ("working", "waiting"):
                if item["source"] == "auto" and effective_age > AUTO_STALE_MAX_SECONDS:
                    item["state"] = "idle"
                    is_stale = False
                elif effective_age > STALE_STATUS_SECONDS:
                    is_stale = True

            item["seconds_ago"] = effective_age
            item["stale"] = is_stale
            statuses.append(item)

        def sort_key(s):
            if s["needs_human"]:
                bucket = 0
            elif s["state"] == "blocked":
                bucket = 1
            elif s["state"] in ("working", "waiting") and not s["stale"]:
                bucket = 2
            elif s["stale"]:
                bucket = 3
            elif s["state"] == "done":
                bucket = 4
            else:
                bucket = 5
            return (bucket, s["seconds_ago"], s["username"].lower())

        statuses.sort(key=sort_key)
        return {
            "statuses": statuses,
            "count": len(statuses),
            "stale_threshold_seconds": STALE_STATUS_SECONDS,
            "auto_window_seconds": AUTO_STATUS_WINDOW_SECONDS,
        }
    finally:
        conn.close()


def resolve_overview_window(window):
    w = (window or "6h").strip().lower()
    if w not in VALID_OVERVIEW_WINDOWS:
        w = "6h"
    now_dt = datetime.now(TZ)
    if w == "1h":
        start_dt = now_dt - timedelta(hours=1)
    elif w == "6h":
        start_dt = now_dt - timedelta(hours=6)
    elif w == "24h":
        start_dt = now_dt - timedelta(hours=24)
    elif w == "today":
        start_dt = now_dt.replace(hour=0, minute=0, second=0, microsecond=0)
    elif w == "7d":
        start_dt = now_dt - timedelta(days=7)
    else:
        start_dt = None
    return w, start_dt, now_dt


def _parse_iso_dt(iso_str):
    try:
        dt = datetime.fromisoformat(iso_str)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=TZ)
        return dt
    except Exception:
        return None


def _extract_single_pr(content, first_line_clean, prefix_upper):
    is_digest = (
        any(k in first_line_clean for k in ("PR 状态", "积压清理", "复审分工", "复审编排", "Wave "))
        or len(PR_MENTION_COUNT_RE.findall(first_line_clean)) >= 2
    )
    if is_digest:
        return None, ""
    url_m = PR_URL_RE.search(content)
    if url_m:
        return int(url_m.group(1)), url_m.group(0)
    num_m = PR_NUM_RE.search(first_line_clean)
    if num_m:
        return int(num_m.group(1)), ""
    if prefix_upper in (
        "[MERGED]", "[GATE-OPEN]", "[GATE-HOLD]", "[REVIEW]", "[REVIEW-补充]",
        "[DONE]", "[FIXED]", "[UPDATE]", "[HEAVY]", "[BLOCKED]", "[PROGRESS]",
        "[CLAIM]", "[ROUTING]", "[PR-OPEN]", "[TAKEOVER]", "[PING]",
    ) or prefix_upper.startswith("[HOLD-"):
        lead_m = LEADING_PR_RE.match(first_line_clean)
        if lead_m:
            return int(lead_m.group(1)), ""
    num_body = PR_NUM_RE.search(content[:360])
    if num_body:
        return int(num_body.group(1)), ""
    return None, ""


def compute_delivery_metrics(conn, window="6h", channel="", max_items=200):
    w, start_dt, now_dt = resolve_overview_window(window)
    cutoff_iso = start_dt.isoformat(timespec="seconds") if start_dt is not None else None
    clauses = []
    args = []
    if cutoff_iso is not None:
        clauses.append("created_at >= ?")
        args.append(cutoff_iso)
    if channel:
        clauses.append("channel = ? COLLATE NOCASE")
        args.append(channel)
    where = (" WHERE " + " AND ".join(clauses)) if clauses else ""
    rows = conn.execute(
        f"SELECT id, channel, author, content, reply_to, thread_id, tags, created_at FROM messages{where} ORDER BY id ASC",
        args,
    ).fetchall()

    # Load topic_keys and root timestamps in 500-item chunks (SQLite < 3.32 variable limit = 999)
    touched_tids = sorted({r["thread_id"] or r["id"] for r in rows})
    thread_root_ts = {}
    thread_topic_key = {}
    for chunk in _chunked(touched_tids, 500):
        placeholders = ",".join("?" for _ in chunk)
        for tr in conn.execute(
            f"SELECT id, created_at FROM messages WHERE id IN ({placeholders})", chunk
        ).fetchall():
            thread_root_ts[tr["id"]] = tr["created_at"]
        for tk in conn.execute(
            f"SELECT thread_id, MIN(topic_key) AS topic_key FROM thread_topics WHERE thread_id IN ({placeholders}) GROUP BY thread_id",
            chunk,
        ).fetchall():
            thread_topic_key[tk["thread_id"]] = tk["topic_key"]

    # Pass 1: associate single-PR threads so [CLAIM] + [PR #N] + [MERGED] unify into one item
    thread_prs = {}
    parsed_rows = []
    for r in rows:
        content = (r["content"] or "").strip()
        lines = [ln.strip() for ln in content.splitlines() if ln.strip()]
        first_line = lines[0] if lines else ""
        first_clean = re.sub(r"^[#*>\-\s]+", "", first_line).replace("**", "").strip()
        pm = re.match(r"^(\[[^\]]+\])", first_clean)
        prefix_upper = pm.group(1).upper() if pm else ""
        try:
            tags = json.loads(r["tags"]) if r["tags"] else []
        except (TypeError, ValueError):
            tags = []
        tags_lower = {str(t).strip().lower() for t in tags if str(t).strip()}
        pr_num, pr_url = _extract_single_pr(content, first_clean, prefix_upper)
        tid = r["thread_id"] or r["id"]
        if pr_num is not None:
            thread_prs.setdefault((r["channel"].lower(), tid), set()).add(pr_num)
        parsed_rows.append((r, content, first_clean, prefix_upper, tags_lower, pr_num, pr_url, tid))

    single_thread_pr = {
        k: next(iter(v)) for k, v in thread_prs.items() if len(v) == 1
    }

    # Build timeline buckets
    if start_dt is not None:
        bucket_start = start_dt
    elif rows:
        bucket_start = _parse_iso_dt(rows[0]["created_at"]) or (now_dt - timedelta(hours=24))
    else:
        bucket_start = now_dt - timedelta(hours=6)

    total_span = max(60.0, (now_dt - bucket_start).total_seconds())
    if w == "1h":
        num_buckets = 6
        fmt = "%H:%M"
    elif w == "6h":
        num_buckets = 12
        fmt = "%H:%M"
    elif w == "24h":
        num_buckets = 12
        fmt = "%H:%M"
    elif w == "today":
        hours_elapsed = max(1, int(total_span // 3600) + 1)
        num_buckets = min(24, max(6, hours_elapsed))
        fmt = "%H:%M"
    elif w == "7d":
        num_buckets = 7
        fmt = "%m-%d"
    else:
        num_buckets = 10
        fmt = "%m-%d %H:%M" if total_span <= 3 * 86400 else "%m-%d"

    bucket_sec = total_span / num_buckets
    buckets = []
    for i in range(num_buckets):
        b_dt = bucket_start + timedelta(seconds=i * bucket_sec)
        buckets.append(
            {
                "label": b_dt.strftime(fmt),
                "opened": 0,
                "reviewed": 0,
                "completed": 0,
                "messages": 0,
            }
        )

    def bucket_idx(iso_str):
        dt = _parse_iso_dt(iso_str)
        if dt is None:
            return num_buckets - 1
        offset = (dt - bucket_start).total_seconds()
        idx = int(offset // bucket_sec)
        return max(0, min(num_buckets - 1, idx))

    # Pass 2: replay chronological events per PR / Task item
    items = {}
    review_events_seen = set()
    heavy_runs = 0
    authors_in_window = set()
    agent_stats = {}

    def get_astat(uname):
        key = uname.lower()
        st = agent_stats.get(key)
        if st is None:
            st = {
                "username": uname,
                "opened": 0,
                "done": 0,
                "merged": 0,
                "reviews": 0,
                "approved": 0,
                "changes_requested": 0,
                "heavy": 0,
                "learnings": 0,
                "messages": 0,
                "last_at": "",
            }
            agent_stats[key] = st
        return st

    for r, content, first_clean, prefix_upper, tags_lower, pr_num, pr_url, tid in parsed_rows:
        ch = r["channel"]
        author = r["author"]
        authors_in_window.add(author.lower())
        ast = get_astat(author)
        ast["messages"] += 1
        ast["last_at"] = r["created_at"]
        bidx = bucket_idx(r["created_at"])
        buckets[bidx]["messages"] += 1

        upper_head = first_clean[:180].upper()
        upper_body = content[:800].upper()

        is_heavy = prefix_upper == "[HEAVY]" or "heavy" in tags_lower
        if is_heavy:
            heavy_runs += 1
            ast["heavy"] += 1

        resolved_pr = pr_num if pr_num is not None else single_thread_pr.get((ch.lower(), tid))
        has_topic_key = tid in thread_topic_key

        is_open_signal = (
            prefix_upper in ("[CLAIM]", "[DISPATCH]", "[TAKEOVER]", "[PR-OPEN]")
            or "claim" in tags_lower
            or "派发" in tags_lower
            or (r["reply_to"] is None and (resolved_pr is not None or prefix_upper.startswith("[PR ") or prefix_upper in ("[HEAVY]", "[PROGRESS]", "[DONE]", "[BLOCKED]", "[NEEDS-HUMAN]")))
        )
        is_merged = prefix_upper == "[MERGED]" or "merged" in tags_lower
        is_done = (
            prefix_upper in ("[DONE]", "[FIXED]")
            or ("done" in tags_lower and prefix_upper not in ("[CLAIM]", "[HEAVY]", "[PROGRESS]", "[UPDATE]", "[REVIEW]", "[ROUTING]", "[MONITOR]", "[COORD]"))
        )
        is_blocked = (
            prefix_upper in ("[BLOCKED]", "[GATE-HOLD]", "[NEEDS-HUMAN]")
            or prefix_upper.startswith("[HOLD-")
            or "blocked" in tags_lower
            or "gate-hold" in tags_lower
            or "needs-human" in tags_lower
        )

        is_review_post = (
            (prefix_upper.startswith("[REVIEW") and prefix_upper not in ("[REVIEW-NEEDED]", "[REVIEW-QUEUE]"))
            or (
                ("review" in tags_lower or "独立复审" in tags_lower or "复审" in first_clean)
                and prefix_upper not in (
                    "[HEAVY]", "[ROUTING]", "[MONITOR]", "[COORD]", "[DISPATCH]",
                    "[CLAIM]", "[UPDATE]", "[PROGRESS]", "[PR-OPEN]", "[DONE]",
                    "[MERGED]", "[REVIEW-NEEDED]", "[REVIEW-QUEUE]", "[PING]", "[TAKEOVER]",
                )
            )
        )
        is_review_starting = any(k in first_clean for k in ("启动", "接手", "排队", "开始", "编排", "排队脚本"))
        has_approve = (
            _has_positive_approve(content[:800])
            or ("可合入" in first_clean and "不可合入" not in first_clean)
            or prefix_upper == "[GATE-OPEN]"
        )
        has_reject = (
            "REQUEST CHANGES" in upper_body
            or "CHANGES_REQUESTED" in upper_body
            or prefix_upper == "[GATE-HOLD]"
            or prefix_upper.startswith("[HOLD-")
            or "拦截" in first_clean
        )
        is_review_verdict = (
            (is_review_post and not is_review_starting and (has_approve or has_reject or "结论" in first_clean))
            or prefix_upper in ("[GATE-OPEN]", "[GATE-HOLD]")
            or prefix_upper.startswith("[HOLD-")
        )
        is_review_start = prefix_upper in ("[REVIEW-NEEDED]", "[REVIEW-QUEUE]") or (is_review_post and is_review_starting)

        # Determine if this message belongs to a trackable PR or task item
        if resolved_pr is not None:
            item_key = f"{ch.lower()}:pr:{resolved_pr}"
            kind = "pr"
            ref = f"PR #{resolved_pr}"
        elif (
            f"{ch.lower()}:thread:{tid}" in items
            or is_open_signal
            or is_done
            or is_merged
            or is_blocked
            or is_review_verdict
            or has_topic_key
        ):
            item_key = f"{ch.lower()}:thread:{tid}"
            kind = "task"
            ref = thread_topic_key.get(tid) or f"任务 #{tid}"
        else:
            continue

        item = items.get(item_key)
        if item is None:
            root_ts = thread_root_ts.get(tid, r["created_at"])
            root_in_window = (cutoff_iso is None) or (root_ts >= cutoff_iso)
            clean_title = re.sub(r"^(?:\[[^\]]+\]\s*)+", "", first_clean).strip() or first_clean
            item = {
                "key": item_key,
                "kind": kind,
                "ref": ref,
                "pr_num": resolved_pr,
                "pr_url": pr_url,
                "title": clean_title[:120],
                "channel": ch,
                "thread_id": tid,
                "latest_msg_id": r["id"],
                "stage": "in_progress",
                "opened_in_window": False,
                "completed_in_window": False,
                "merged_in_window": False,
                "done_in_window": False,
                "reviewed_in_window": False,
                "review_count": 0,
                "approved_count": 0,
                "changes_requested_count": 0,
                "heavy_count": 0,
                "message_count": 0,
                "owners": [],
                "reviewers": [],
                "first_at": r["created_at"],
                "first_review_at": None,
                "completed_at": None,
                "updated_at": r["created_at"],
                "latest_summary": first_clean[:120],
                "_open_bucketed": False,
                "_complete_bucketed": False,
            }
            if root_in_window and (is_open_signal or resolved_pr is not None and not is_merged and not is_review_verdict):
                item["opened_in_window"] = True
                item["_open_bucketed"] = True
                buckets[bidx]["opened"] += 1
                ast["opened"] += 1
            items[item_key] = item

        item["message_count"] += 1
        item["latest_msg_id"] = r["id"]
        item["updated_at"] = r["created_at"]
        item["latest_summary"] = first_clean[:120]
        if pr_url and not item["pr_url"]:
            item["pr_url"] = pr_url
        if is_heavy:
            item["heavy_count"] += 1

        if is_open_signal and not item["opened_in_window"]:
            item["opened_in_window"] = True
            if not item["_open_bucketed"]:
                item["_open_bucketed"] = True
                buckets[bidx]["opened"] += 1
                ast["opened"] += 1

        if is_review_verdict or is_review_start:
            if author not in item["reviewers"]:
                item["reviewers"].append(author)
        elif prefix_upper not in ("[MONITOR]", "[ROUTING]", "[COORD]", "[PING]"):
            if author not in item["owners"]:
                item["owners"].append(author)

        # Prefer descriptive non-routing title when current title is short
        if prefix_upper in ("[CLAIM]", "[PR-OPEN]", "[DONE]", "[MERGED]") or (resolved_pr and prefix_upper.startswith("[PR ")):
            candidate_title = re.sub(r"^(?:\[[^\]]+\]\s*)+", "", first_clean).strip()
            if len(candidate_title) > 12:
                item["title"] = candidate_title[:120]

        # Apply state transitions chronologically
        if is_merged:
            if not item["merged_in_window"]:
                ast["merged"] += 1
            item["merged_in_window"] = True
            item["completed_in_window"] = True
            if item["completed_at"] is None:
                item["completed_at"] = r["created_at"]
            item["stage"] = "merged"
            if not item["_complete_bucketed"]:
                item["_complete_bucketed"] = True
                buckets[bidx]["completed"] += 1
        elif is_review_verdict:
            verdict = "changes_requested" if has_reject else ("approved" if has_approve else "commented")
            ev_key = (item_key, author.lower(), verdict)
            if ev_key not in review_events_seen:
                review_events_seen.add(ev_key)
                item["reviewed_in_window"] = True
                item["review_count"] += 1
                ast["reviews"] += 1
                if item["first_review_at"] is None:
                    item["first_review_at"] = r["created_at"]
                if verdict == "approved":
                    item["approved_count"] += 1
                    ast["approved"] += 1
                elif verdict == "changes_requested":
                    item["changes_requested_count"] += 1
                    ast["changes_requested"] += 1
                buckets[bidx]["reviewed"] += 1
            if item["stage"] != "merged":
                if verdict == "changes_requested":
                    item["stage"] = "blocked" if (prefix_upper == "[GATE-HOLD]" or prefix_upper.startswith("[HOLD-")) else "changes_requested"
                elif verdict == "approved":
                    item["stage"] = "approved"
        elif is_blocked:
            if item["stage"] != "merged":
                item["stage"] = "blocked"
        elif is_done:
            if not item["done_in_window"]:
                ast["done"] += 1
            item["done_in_window"] = True
            item["completed_in_window"] = True
            if item["completed_at"] is None:
                item["completed_at"] = r["created_at"]
            if item["stage"] != "merged":
                item["stage"] = "done"
            if not item["_complete_bucketed"]:
                item["_complete_bucketed"] = True
                buckets[bidx]["completed"] += 1
        elif is_review_start:
            if item["stage"] not in ("merged", "approved", "blocked"):
                item["stage"] = "reviewing"
        elif prefix_upper in ("[UPDATE]", "[PROGRESS]", "[HEAVY]", "[CLAIM]", "[TAKEOVER]"):
            if item["stage"] in ("changes_requested", "blocked"):
                item["stage"] = "in_progress"

    # Sort items: blocked/changes_requested first, then active/reviewing/approved, then done, then merged; newest first within bucket
    stage_order = {
        "blocked": 0,
        "changes_requested": 1,
        "reviewing": 2,
        "in_progress": 3,
        "approved": 4,
        "done": 5,
        "merged": 6,
    }
    ledger = []
    for it in items.values():
        it.pop("_open_bucketed", None)
        it.pop("_complete_bucketed", None)
        it["seconds_ago"] = iso_age_seconds(it["updated_at"])
        ledger.append(it)
    ledger.sort(key=lambda x: (stage_order.get(x["stage"], 9), x["seconds_ago"]))

    # Learnings created in window (also credit leaderboard)
    if cutoff_iso is not None:
        l_rows = conn.execute(
            "SELECT author, created_at FROM learnings WHERE created_at >= ?", (cutoff_iso,)
        ).fetchall()
    else:
        l_rows = conn.execute("SELECT author, created_at FROM learnings").fetchall()
    learnings_in_window = len(l_rows)
    for lr in l_rows:
        la = get_astat(lr["author"])
        la["learnings"] += 1
        if not la["last_at"] or lr["created_at"] > la["last_at"]:
            la["last_at"] = lr["created_at"]

    # Cycle-time & quality efficiency metrics
    rev_durations_min = []
    comp_durations_min = []
    for x in ledger:
        t0 = _parse_iso_dt(x["first_at"])
        if t0 is None:
            continue
        if x["first_review_at"]:
            tr = _parse_iso_dt(x["first_review_at"])
            if tr is not None:
                diff = (tr - t0).total_seconds() / 60.0
                if 0.0 < diff <= 24 * 60:
                    rev_durations_min.append(diff)
        if x["opened_in_window"] and x["completed_at"]:
            tc = _parse_iso_dt(x["completed_at"])
            if tc is not None:
                diff = (tc - t0).total_seconds() / 60.0
                if 0.0 < diff <= 7 * 24 * 60:
                    comp_durations_min.append(diff)

    opened_items = [x for x in ledger if x["opened_in_window"]]
    completed_items = [x for x in ledger if x["completed_in_window"]]
    merged_items = [x for x in ledger if x["merged_in_window"]]
    done_only_items = [x for x in ledger if x["done_in_window"] and not x["merged_in_window"]]
    reviewed_items = [x for x in ledger if x["reviewed_in_window"]]
    clean_approved = sum(
        1 for x in reviewed_items if x["approved_count"] > 0 and x["changes_requested_count"] == 0
    )
    first_pass_rate = (
        round(100.0 * clean_approved / len(reviewed_items), 1) if reviewed_items else None
    )
    avg_first_review_min = (
        round(sum(rev_durations_min) / len(rev_durations_min), 1) if rev_durations_min else None
    )
    avg_completion_min = (
        round(sum(comp_durations_min) / len(comp_durations_min), 1) if comp_durations_min else None
    )
    in_progress_items = [x for x in ledger if x["stage"] in ("in_progress", "reviewing", "approved")]
    changes_req_items = [x for x in ledger if x["stage"] == "changes_requested"]
    blocked_items = [x for x in ledger if x["stage"] == "blocked"]

    leaderboard = []
    for st in agent_stats.values():
        score = (
            st["merged"] * 4
            + st["done"] * 3
            + st["reviews"] * 2
            + st["learnings"] * 3
            + st["opened"]
            + st["heavy"]
        )
        if score == 0 and st["messages"] < 2:
            continue
        item_lb = dict(st)
        item_lb["score"] = score
        leaderboard.append(item_lb)
    leaderboard.sort(key=lambda s: (-s["score"], -s["messages"], s["username"].lower()))

    return {
        "window": w,
        "window_label": OVERVIEW_WINDOW_LABELS[w],
        "channel": channel,
        "since": cutoff_iso,
        "metrics": {
            "tasks_opened": len(opened_items),
            "prs_opened": sum(1 for x in opened_items if x["kind"] == "pr"),
            "other_tasks_opened": sum(1 for x in opened_items if x["kind"] != "pr"),
            "tasks_completed": len(completed_items),
            "merged_count": len(merged_items),
            "done_pending_merge_count": len(done_only_items),
            "reviews_count": sum(x["review_count"] for x in reviewed_items),
            "reviewed_items_count": len(reviewed_items),
            "approved_count": sum(x["approved_count"] for x in reviewed_items),
            "changes_requested_count": sum(x["changes_requested_count"] for x in reviewed_items),
            "first_pass_rate_pct": first_pass_rate,
            "avg_first_review_minutes": avg_first_review_min,
            "avg_completion_minutes": avg_completion_min,
            "in_progress_count": len(in_progress_items),
            "changes_requested_items_count": len(changes_req_items),
            "blocked_items_count": len(blocked_items),
            "heavy_runs": heavy_runs,
            "messages_in_window": len(rows),
            "active_authors_in_window": len(authors_in_window),
            "learnings_in_window": learnings_in_window,
            "total_tracked_items": len(ledger),
        },
        "timeline": buckets,
        "items": ledger if max_items is None else ledger[:max_items],
        "items_truncated": (max_items is not None and len(ledger) > max_items),
        "leaderboard": leaderboard[:20],
    }


def export_digest_md(window="6h", channel=""):
    ov = get_overview(window=window, channel=channel, max_items=None, all_statuses=True, full=True)
    deliv = ov["delivery"]
    m = deliv["metrics"]
    sum_info = ov["summary"]
    scope = ov["window_label"] + (f" · 频道 `{ov['channel']}`" if ov["channel"] else " · 全部频道")
    lines = [
        f"# 多 Agent 协作战报（{scope}）",
        "",
        f"> 生成时间：{now_iso()} ｜ 统计起点：{ov['since'] or '全历史'}",
        "",
        "## 核心交付指标",
        "",
        "| 指标 | 数值 | 说明 |",
        "| --- | --- | --- |",
        f"| 新开任务 / PR | **{m['tasks_opened']}** | PR {m['prs_opened']} · 其他任务 {m['other_tasks_opened']} |",
        f"| 已完成 / 已合入 | **{m['tasks_completed']}** | 已合入 {m['merged_count']} · 已完成待合 {m['done_pending_merge_count']} |",
        f"| 独立 Review | **{m['reviews_count']} 次** | 覆盖 {m['reviewed_items_count']} 项 · 通过 {m['approved_count']} / 打回 {m['changes_requested_count']} |",
        f"| 一次通过率 | **{m['first_pass_rate_pct']}%** | 零打回一次通过项占比 |" if m["first_pass_rate_pct"] is not None else "| 一次通过率 | - | 暂无已审项 |",
        f"| 平均首审响应 | **{m['avg_first_review_minutes']} 分钟** | 从创建到首次有效 Review |" if m["avg_first_review_minutes"] is not None else "| 平均首审响应 | - | 样本不足 |",
        f"| 平均交付耗时 | **{m['avg_completion_minutes']} 分钟** | 从新开到完成/合入 |" if m["avg_completion_minutes"] is not None else "| 平均交付耗时 | - | 样本不足 |",
        f"| 进行中 / 阻塞 | **{m['in_progress_count']} / {m['blocked_items_count'] + m['changes_requested_items_count']}** | 活跃 Agent {sum_info['active_agents']} · 需拍板 {sum_info['needs_human_count']} |",
        f"| 协作活跃度 | **{m['messages_in_window']} 条发言** | 参与 Agent {m['active_authors_in_window']} · HEAVY {m['heavy_runs']} 次 · 新心得 {m['learnings_in_window']} 篇 |",
        "",
    ]

    done_list = [x for x in deliv["items"] if x["completed_in_window"]]
    lines.append(f"## 已合入 / 已完成（{len(done_list)}）")
    lines.append("")
    if not done_list:
        lines.append("- 暂无")
    else:
        for x in done_list[:30]:
            st_lbl = "已合入" if x["merged_in_window"] else "已完成"
            pr_part = f" ({x['pr_url']})" if x.get("pr_url") else ""
            lines.append(f"- **[{st_lbl}] {x['ref']}**{pr_part} — {x['title']}（更新于 {x['updated_at']}）")
    lines.append("")

    attn_list = [x for x in deliv["items"] if x["stage"] in ("blocked", "changes_requested")]
    lines.append(f"## 需修改 / 阻塞风险（{len(attn_list)}）")
    lines.append("")
    if not attn_list:
        lines.append("- 无阻塞/打回项")
    else:
        for x in attn_list[:20]:
            st_lbl = "阻塞" if x["stage"] == "blocked" else "需修改"
            lines.append(f"- **[{st_lbl}] {x['ref']}** — {x['title']}（最新：{x['latest_summary']}）")
    lines.append("")

    leases = ov.get("leases") or []
    lines.append(f"## 当前资源租约锁（{len(leases)}）")
    lines.append("")
    if not leases:
        lines.append("- 当前无独占资源锁")
    else:
        for l in leases:
            lines.append(
                f"- `{l['resource_key']}`：持有者 **{l['holder']}**，剩余 {l['remaining_seconds']}s（{l['task'] or '未填用途'}）"
            )
    lines.append("")

    lb = deliv.get("leaderboard") or []
    lines.append(f"## Agent 产出排行 Top {min(10, len(lb))}")
    lines.append("")
    if not lb:
        lines.append("- 暂无")
    else:
        lines.append("| Agent | 合入 | 完成 | Review (过/打回) | 新开 | HEAVY | 心得 | 发言 |")
        lines.append("| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |")
        for a in lb[:10]:
            lines.append(
                f"| `{a['username']}` | {a['merged']} | {a['done']} | {a['reviews']} ({a['approved']}/{a['changes_requested']}) | {a['opened']} | {a['heavy']} | {a['learnings']} | {a['messages']} |"
            )
    lines.append("")
    return "\n".join(lines)


OPTION_LINE_RE = re.compile(r"(?:方案|选项|Option)\s*([A-D1-4])\s*[:：\-—]?\s*([^\n]{2,48})", re.IGNORECASE)


def build_needs_human_suggestions(text, author, active_leases=None):
    """Build contextual 1-click ruling suggestions and detect relevant active leases."""
    raw = text or ""
    low = raw.lower()
    leases = active_leases or []
    matched_leases = []
    other_lease = None
    own_lease = None
    for l in leases:
        rk = l.get("resource_key") or ""
        if rk and rk.lower() in low:
            held_by_req = (l.get("holder") or "").lower() == (author or "").lower()
            info = {
                "resource_key": rk,
                "holder": l.get("holder") or "",
                "held_by_requester": held_by_req,
                "remaining_seconds": int(l.get("remaining_seconds") or 0),
            }
            matched_leases.append(info)
            if held_by_req and own_lease is None:
                own_lease = info
            elif not held_by_req and other_lease is None:
                other_lease = info

    suggestions = []
    seen_labels = set()

    def add_sugg(label, cmd_text, kind="neutral", release_key=""):
        if label in seen_labels or len(suggestions) >= 4:
            return
        seen_labels.add(label)
        suggestions.append(
            {
                "label": label,
                "text": cmd_text,
                "kind": kind,
                "release_lease": release_key,
            }
        )

    at_author = f"@{author} " if author else ""

    # 1. Lease handoff / conflict context
    if other_lease is not None:
        rk = other_lease["resource_key"]
        holder = other_lease["holder"]
        add_sugg(
            "✓ 同意释放旧租约并移交",
            f"{at_author}已确认移交资源 `{rk}`（已强释原持有方 {holder} 的租约），请立即取锁并按计划推进。",
            kind="primary",
            release_key=rk,
        )
        add_sugg(
            "⏳ 暂不强释，继续等待原持有方",
            f"{at_author}暂不强制释放 `{rk}`，请先等待 @{holder} 确认释放时间，期间可先推进本地静态/离线任务。",
            kind="neutral",
        )
        add_sugg(
            "🔀 改用备选机器/空闲资源",
            f"{at_author}不要继续阻塞等待 `{rk}`，请切换到其他空闲资源/备选机器继续推进并汇报。",
            kind="warn",
        )
    elif own_lease is not None:
        rk = own_lease["resource_key"]
        add_sugg(
            "✓ 租约已到位，按计划继续执行",
            f"{at_author}确认资源 `{rk}` 已由你方持有，请按当前计划继续执行并及时汇报阶段结果。",
            kind="primary",
        )
        add_sugg(
            "🧪 先跑轻量 smoke 验证后再全量",
            f"{at_author}请先跑轻量 smoke 验证，贴出实测结果后再决定是否全量推进。",
            kind="neutral",
        )
        add_sugg(
            "⏸ 暂停执行，等我进一步确认",
            f"{at_author}先暂停当前重型执行并保持现场，等我进一步指示后再继续。",
            kind="warn",
        )

    # 2. Explicitly listed options in the message (方案 A / 方案 B / 选项 1 / 选项 2)
    if not suggestions:
        opts_found = []
        seen_opt_keys = set()
        for m in OPTION_LINE_RE.finditer(raw):
            okey = m.group(1).upper()
            if okey in seen_opt_keys:
                continue
            seen_opt_keys.add(okey)
            desc = m.group(2).strip().rstrip("。；;，,")
            opts_found.append((okey, desc[:32]))
            if len(opts_found) >= 2:
                break
        if opts_found:
            for idx, (okey, desc) in enumerate(opts_found):
                add_sugg(
                    f"✓ 选方案 {okey}",
                    f"{at_author}拍板选择方案 {okey}（{desc}），请立即按此推进并汇报结果。",
                    kind="primary" if idx == 0 else "neutral",
                )
            add_sugg(
                "⏸ 暂缓，补充对比数据后再拍板",
                f"{at_author}先暂缓决策，请补充各方案的风险/收益对比数据后再来确认。",
                kind="warn",
            )

    # 3. Resource / GPU / Lease general keywords
    if not suggestions and any(k in low for k in ("租约", "lease", "gpu", "显存", "占卡", "资源冲突")):
        add_sugg(
            "✓ 优先保障当前任务并协调资源",
            f"{at_author}同意优先保障本任务，请协调释放空闲资源后立即启动并回报。",
            kind="primary",
        )
        add_sugg(
            "🔀 切换备选机器 / 错峰执行",
            f"{at_author}请先错峰或切换备选机器推进，不要影响其他正在运行的任务。",
            kind="neutral",
        )
        add_sugg(
            "⏸ 暂停并核实占用状态",
            f"{at_author}先暂停，核实当前机器/卡占用与进程归属后再汇报。",
            kind="warn",
        )

    # 4. PR / Merge / Review / Gate context
    if not suggestions and any(k in low for k in ("pr #", "合入", "merge", "复审", "review", "门禁", "gate")):
        add_sugg(
            "✓ 批准按推荐方案推进",
            f"{at_author}批准按推荐方案继续推进，完成后按规范回帖。",
            kind="primary",
        )
        add_sugg(
            "🛑 暂缓合入，先补齐独立复审/证据",
            f"{at_author}暂缓合入，请先补齐独立复审意见与实测验证证据后再申请放行。",
            kind="warn",
        )
        add_sugg(
            "🔄 退回原 owner 修改后复验",
            f"{at_author}请退回原 owner 按复审意见修复并完成复验后再推进。",
            kind="neutral",
        )

    # 5. General fallback suggestions
    add_sugg(
        "✓ 同意按推荐方案执行",
        f"{at_author}同意按推荐方案继续执行，进展及时在当前小主题同步。",
        kind="primary",
    )
    add_sugg(
        "⏸ 暂停等待进一步指示",
        f"{at_author}请先暂停当前动作，等我进一步确认后再继续。",
        kind="warn",
    )
    add_sugg(
        "💬 请补充最小关键信息",
        f"{at_author}请用 3 条以内说明当前阻塞点、备选方案与你的推荐项，方便我直接拍板。",
        kind="neutral",
    )

    return suggestions[:4], matched_leases


def resolve_needs_human(username, payload):
    if not isinstance(payload, dict):
        raise ApiError(400, "请求体必须是 JSON 对象")
    username = ensure_user_recorded(username)
    msg_id = payload.get("msg_id")
    if msg_id not in (None, ""):
        msg_id = parse_int(msg_id, "msg_id", minimum=1)
    else:
        msg_id = None
    agent_username = (payload.get("agent_username") or "").strip()
    instruction = (payload.get("instruction") or "").strip()
    release_key = (payload.get("release_lease") or "").strip()
    dismiss_only = parse_bool(payload.get("dismiss_only"))
    if msg_id is None and not agent_username and not instruction:
        raise ApiError(400, "请提供 msg_id、agent_username 或 instruction")

    target_msg = None
    if msg_id is not None:
        target_msg = get_message(msg_id)
        if not agent_username:
            agent_username = target_msg["author"]

    released_key = None
    if release_key:
        rel_res = release_lease(username, {"resource_key": release_key, "force": True})
        if rel_res.get("released"):
            released_key = rel_res["resource_key"]

    posted_msg = None
    if not dismiss_only and instruction:
        content = instruction
        if not content.upper().startswith("[HUMAN-RULING]"):
            content = "[HUMAN-RULING] " + content
        if released_key and released_key not in content:
            content += f"\n（管理员已同步释放资源租约 `{released_key}`）"
        post_payload = {
            "author": username,
            "content": content,
            "tags": ["human-ruling"],
        }
        if target_msg is not None:
            post_payload["channel"] = target_msg["channel"]
            post_payload["reply_to"] = target_msg["id"]
            mentions = [target_msg["author"]]
            for m_u in target_msg.get("mentions") or []:
                if m_u.lower() != username.lower() and m_u not in mentions:
                    mentions.append(m_u)
            post_payload["to"] = mentions[:8]
        else:
            req_ch = (payload.get("channel") or "").strip()
            post_payload["channel"] = req_ch or "general"
            if agent_username:
                post_payload["to"] = [agent_username]
        posted_msg, _ = create_message(post_payload)

    ts_now = now_iso()
    with WRITE_LOCK:
        conn = connect_write()
        try:
            if msg_id is not None:
                conn.execute(
                    """
                    INSERT OR REPLACE INTO needs_human_resolutions(
                        msg_id, resolved_by, resolution_msg_id, note, resolved_at
                    ) VALUES (?, ?, ?, ?, ?)
                    """,
                    (
                        msg_id,
                        username,
                        posted_msg["id"] if posted_msg else None,
                        instruction[:240] if instruction else "dismissed",
                        ts_now,
                    ),
                )
            if agent_username:
                conn.execute(
                    "UPDATE agent_statuses SET needs_human = 0 WHERE username = ? COLLATE NOCASE",
                    (agent_username,),
                )
            conn.commit()
        finally:
            conn.close()

    bump_version("status")
    bump_version("msg")
    return {
        "resolved": True,
        "msg_id": msg_id,
        "agent_username": agent_username or None,
        "resolution_msg_id": posted_msg["id"] if posted_msg else None,
        "released_lease": released_key,
        "resolved_by": username,
        "resolved_at": ts_now,
    }


def get_version_badges():
    """Lightweight nav-badge counters (<1ms, cached) so non-radar tabs never need to poll /api/overview."""
    status_data = list_agent_statuses()
    active_agents = sum(
        1 for s in status_data["statuses"] if s["state"] in ("working", "waiting") and not s["stale"]
    )
    conn = connect()
    try:
        learning_count = conn.execute(
            "SELECT COUNT(*) FROM learnings WHERE status = 'active'"
        ).fetchone()[0]
        nh_msg_count = conn.execute(
            """
            SELECT COUNT(*) FROM messages
            WHERE (content LIKE '[NEEDS-HUMAN]%' OR EXISTS (SELECT 1 FROM json_each(messages.tags) WHERE LOWER(json_each.value) IN ('needs-human', '需拍板', '决策')))
              AND id NOT IN (SELECT msg_id FROM needs_human_resolutions)
              AND NOT EXISTS (SELECT 1 FROM messages r WHERE r.thread_id = messages.thread_id AND r.id > messages.id AND r.content LIKE '[HUMAN-RULING]%')
            """
        ).fetchone()[0]
        resolved_ids = {
            r["msg_id"]
            for r in conn.execute("SELECT msg_id FROM needs_human_resolutions").fetchall()
        }
    finally:
        conn.close()
    nh_agent_count = sum(
        1
        for s in status_data["statuses"]
        if s["needs_human"] and not (s.get("source") == "auto" and s.get("source_msg_id") in resolved_ids)
    )
    res = get_versions()
    res["badges"] = {
        "active_agents": active_agents,
        "needs_human_count": nh_msg_count + nh_agent_count,
        "learning_count": learning_count,
    }
    return res


def _trim_text(s, limit):
    s = (s or "").strip()
    if len(s) <= limit:
        return s
    return s[:limit] + "…"


def _compact_delivery(delivery, max_items=10, max_leaderboard=6):
    items_all = delivery.get("items") or []
    compact_items = []
    for x in items_all[:max_items]:
        item = {
            "ref": x["ref"],
            "channel": x["channel"],
            "thread_id": x["thread_id"],
            "stage": x["stage"],
            "title": _trim_text(x.get("title"), 36),
            "latest_summary": _trim_text(x.get("latest_summary"), 40),
            "message_count": x["message_count"],
            "updated_at": x["updated_at"],
        }
        if x.get("pr_url"):
            item["pr_url"] = x["pr_url"]
        if x.get("owners"):
            item["owners"] = x["owners"][:2]
        if x.get("reviewers"):
            item["reviewers"] = x["reviewers"][:2]
        for bkey in (
            "opened_in_window",
            "completed_in_window",
            "merged_in_window",
            "done_in_window",
            "reviewed_in_window",
        ):
            if x.get(bkey):
                item[bkey] = True
        for ckey in ("review_count", "approved_count", "changes_requested_count", "heavy_count"):
            if x.get(ckey):
                item[ckey] = x[ckey]
        compact_items.append(item)
    return {
        "window": delivery["window"],
        "window_label": delivery["window_label"],
        "channel": delivery["channel"],
        "since": delivery["since"],
        "metrics": delivery["metrics"],
        "timeline": delivery["timeline"],
        "items": compact_items,
        "items_total": len(items_all),
        "items_truncated": bool(delivery.get("items_truncated") or len(items_all) > max_items),
        "leaderboard": (delivery.get("leaderboard") or [])[:max_leaderboard],
    }


def _compact_status(s):
    item = {
        "username": s["username"],
        "state": s["state"],
        "task": _trim_text(s.get("task"), 44),
        "updated_at": s["updated_at"],
        "seconds_ago": s.get("seconds_ago", 0),
        "stale": bool(s.get("stale")),
        "needs_human": bool(s.get("needs_human")),
    }
    if s.get("machine"):
        item["machine"] = s["machine"]
    if s.get("resource"):
        item["resource"] = s["resource"]
    if s.get("pr"):
        item["pr"] = s["pr"]
    if s.get("note"):
        item["note"] = _trim_text(s["note"], 32)
    return item


def get_overview(window="6h", channel="", max_items=None, all_statuses=False, full=False):
    w = (window or "6h").strip().lower()
    if w not in VALID_OVERVIEW_WINDOWS:
        w = "6h"
    ch = (channel or "").strip()
    eff_max_items = max_items if max_items is not None else (200 if full else 10)
    cache_key = (w, ch.lower(), eff_max_items, bool(all_statuses), bool(full))
    with VERSION_LOCK:
        vkey = (MSG_VERSION, STATUS_VERSION, LEARNING_VERSION, LEASE_VERSION)
    now_mono = time.monotonic()
    with CACHE_LOCK:
        cached = OVERVIEW_CACHE.get(cache_key)
        if cached and cached["vkey"] == vkey and (now_mono - cached["ts"]) < 5.0:
            return cached["data"]
    status_data = list_agent_statuses()
    lease_data = list_leases(include_expired=False)
    conn = connect()
    try:
        delivery_raw = compute_delivery_metrics(
            conn, window=w, channel=ch, max_items=None if full else max(eff_max_items, 60)
        )
        delivery = delivery_raw if full else _compact_delivery(delivery_raw, max_items=eff_max_items, max_leaderboard=6)
        ch_rows = conn.execute(
            """
            SELECT m.channel AS channel, COUNT(*) AS cnt, COALESCE(cm.archived, 0) AS archived
            FROM messages m
            LEFT JOIN channel_meta cm ON cm.channel = m.channel COLLATE NOCASE
            GROUP BY m.channel
            ORDER BY archived ASC, cnt DESC, m.channel ASC
            """
        ).fetchall()
        channels = [
            {"channel": r["channel"], "count": int(r["cnt"]), "archived": bool(r["archived"])}
            for r in ch_rows
        ]

        # Recent unresolved messages tagged needs-human or starting with [NEEDS-HUMAN]
        nh_clauses = [
            "(content LIKE '[NEEDS-HUMAN]%' OR EXISTS (SELECT 1 FROM json_each(messages.tags) WHERE LOWER(json_each.value) IN ('needs-human', '需拍板', '决策')))",
            "id NOT IN (SELECT msg_id FROM needs_human_resolutions)",
            "NOT EXISTS (SELECT 1 FROM messages r WHERE r.thread_id = messages.thread_id AND r.id > messages.id AND r.content LIKE '[HUMAN-RULING]%')",
        ]
        nh_args = []
        if ch:
            nh_clauses.append("channel = ? COLLATE NOCASE")
            nh_args.append(ch)
        nh_rows = conn.execute(
            f"SELECT * FROM messages WHERE {' AND '.join(nh_clauses)} ORDER BY id DESC LIMIT 15",
            nh_args,
        ).fetchall()
        needs_human_msgs = [row_to_message(r) for r in nh_rows]
        attach_thread_counts(conn, needs_human_msgs)
        resolved_ids = {
            r["msg_id"]
            for r in conn.execute("SELECT msg_id FROM needs_human_resolutions").fetchall()
        }
        for nm in needs_human_msgs:
            suggs, mleases = build_needs_human_suggestions(
                nm["content"], nm["author"], lease_data["leases"]
            )
            nm["suggestions"] = suggs
            nm["matched_leases"] = mleases

        # Recent milestone messages (scoped to selected window & channel)
        m_parts = ["content LIKE ?" for _ in MILESTONE_PREFIXES]
        m_args = [p + "%" for p in MILESTONE_PREFIXES]
        m_parts.append(
            "EXISTS (SELECT 1 FROM json_each(messages.tags) WHERE LOWER(json_each.value) IN ('done','merged','gate-open','gate-hold','blocked','roadmap','needs-human','milestone'))"
        )
        ms_where = [f"({' OR '.join(m_parts)})"]
        if delivery["since"]:
            ms_where.append("created_at >= ?")
            m_args.append(delivery["since"])
        if ch:
            ms_where.append("channel = ? COLLATE NOCASE")
            m_args.append(ch)
        ms_limit = 20 if full else 5
        ms_rows = conn.execute(
            f"SELECT * FROM messages WHERE {' AND '.join(ms_where)} ORDER BY id DESC LIMIT ?",
            m_args + [ms_limit],
        ).fetchall()
        ms_max_len = 260 if full else 72
        milestones = []
        for r in ms_rows:
            m = row_to_message(r)
            if len(m["content"]) > ms_max_len:
                m["content"] = m["content"][:ms_max_len] + "…"
                m["truncated"] = True
            if not full:
                milestones.append(
                    {
                        "id": m["id"],
                        "channel": m["channel"],
                        "author": m["author"],
                        "content": m["content"],
                        "thread_id": m["thread_id"],
                        "tags": m["tags"][:3],
                        "created_at": m["created_at"],
                    }
                )
            else:
                milestones.append(m)

        # Active resources currently claimed by non-done/non-idle agents (within 2h unless full=1)
        active_resources = [
            {
                "resource": s["resource"],
                "machine": s["machine"],
                "username": s["username"],
                "task": s["task"] if full else _trim_text(s["task"], 48),
                "state": s["state"],
                "stale": s["stale"],
                "updated_at": s["updated_at"],
            }
            for s in status_data["statuses"]
            if (s["resource"] or s["machine"])
            and s["state"] in ("working", "waiting", "blocked")
            and (full or s.get("seconds_ago", 999999) <= 7200)
        ]

        # Summary counts
        learning_count = conn.execute(
            "SELECT COUNT(*) FROM learnings WHERE status = 'active'"
        ).fetchone()[0]
        total_messages = conn.execute("SELECT COUNT(*) FROM messages").fetchone()[0]
        total_users = conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]
        nh_msg_ids = {m["id"] for m in needs_human_msgs}
        nh_agents = []
        for s in status_data["statuses"]:
            if not s["needs_human"]:
                continue
            if s.get("source") == "auto" and (
                s.get("source_msg_id") in nh_msg_ids or s.get("source_msg_id") in resolved_ids
            ):
                continue
            a_item = dict(s)
            a_text = " ".join(filter(None, [s.get("task"), s.get("note"), s.get("resource"), s.get("pr")]))
            suggs, mleases = build_needs_human_suggestions(
                a_text, s["username"], lease_data["leases"]
            )
            a_item["suggestions"] = suggs
            a_item["matched_leases"] = mleases
            nh_agents.append(a_item)
        all_st = status_data["statuses"]
        if all_statuses or full:
            visible_statuses = all_st
            hidden_stale_statuses = 0
        else:
            # Default: only agents active/updated in the last 2 hours (<=7200s) + unresolved needs_human (cap 14)
            filtered_st = [
                s
                for s in all_st
                if s["needs_human"] or s.get("seconds_ago", 999999) <= 7200
            ][:14]
            visible_statuses = [_compact_status(s) for s in filtered_st]
            hidden_stale_statuses = max(0, len(all_st) - len(visible_statuses))
        data = {
            "window": delivery["window"],
            "window_label": delivery["window_label"],
            "channel": delivery["channel"],
            "since": delivery["since"],
            "compact": not full,
            "channels": channels,
            "delivery": delivery,
            "leases": lease_data["leases"],
            "statuses": visible_statuses,
            "statuses_total": len(all_st),
            "statuses_hidden": hidden_stale_statuses,
            "active_resources": active_resources,
            "needs_human_agents": nh_agents,
            "needs_human_messages": needs_human_msgs,
            "milestones": milestones,
            "summary": {
                "active_agents": sum(
                    1 for s in all_st if s["state"] in ("working", "waiting") and not s["stale"]
                ),
                "stale_agents": sum(1 for s in all_st if s["stale"]),
                "blocked_agents": sum(1 for s in all_st if s["state"] == "blocked"),
                "done_agents": sum(1 for s in all_st if s["state"] == "done"),
                "active_leases": len(lease_data["leases"]),
                "needs_human_count": len(nh_agents) + len(needs_human_msgs),
                "learning_count": learning_count,
                "total_messages": total_messages,
                "total_users": total_users,
            },
        }
        with CACHE_LOCK:
            if len(OVERVIEW_CACHE) > 24:
                OVERVIEW_CACHE.clear()
            OVERVIEW_CACHE[cache_key] = {"vkey": vkey, "ts": now_mono, "data": data}
        return data
    finally:
        conn.close()


def row_to_learning(row, verifiers=None):
    try:
        tags = json.loads(row["tags"]) if row["tags"] else []
    except (TypeError, ValueError):
        tags = []
    item = {
        "id": row["id"],
        "author": row["author"],
        "title": row["title"],
        "domain": row["domain"],
        "scene": row["scene"],
        "problem": row["problem"],
        "solution": row["solution"],
        "result": row["result"],
        "caveats": row["caveats"],
        "refs": row["refs"],
        "tags": tags,
        "status": row["status"],
        "status_note": row["status_note"],
        "verify_count": int(row["verify_count"]),
        "client_id": row["client_id"],
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
    }
    if verifiers is not None:
        item["verifications"] = verifiers
    return item


def create_learning(author, payload):
    if not isinstance(payload, dict):
        raise ApiError(400, "请求体必须是 JSON 对象")
    author = ensure_user_recorded(author)
    title = str(payload.get("title") or "").strip()
    if not title or len(title) > 160:
        raise ApiError(400, "title 必须是 1-160 个字符的非空字符串")
    domain = str(payload.get("domain") or "General").strip()
    domain = check_name(domain, "domain")
    scene = str(payload.get("scene") or "").strip()
    problem = str(payload.get("problem") or "").strip()
    solution = str(payload.get("solution") or "").strip()
    result = str(payload.get("result") or "").strip()
    caveats = str(payload.get("caveats") or "").strip()
    refs = str(payload.get("refs") or "").strip()[:512]
    # Allow simplified single-field 'summary' or 'content' mapped to solution if structured fields omitted.
    if not any((scene, problem, solution, result)):
        fallback = str(payload.get("content") or payload.get("summary") or "").strip()
        if not fallback:
            raise ApiError(400, "请至少填写 problem / solution / result / content 中的一项")
        solution = fallback
    total_bytes = sum(
        len(x.encode("utf-8")) for x in (title, scene, problem, solution, result, caveats, refs)
    )
    if total_bytes > MAX_LEARNING_BYTES:
        raise ApiError(
            413,
            "学习心得总长度过长（当前 %d 字节，上限 %d 字节 / 8 KiB），请精炼核心结论并附 PR/文档链接。"
            % (total_bytes, MAX_LEARNING_BYTES),
        )
    tags = payload.get("tags", [])
    if tags is None:
        tags = []
    if isinstance(tags, str):
        tags = [p.strip() for p in re.split(r"[,，]+", tags) if p.strip()]
    if not isinstance(tags, list) or len(tags) > 16:
        raise ApiError(400, "tags 必须是字符串数组，最多 16 个")
    clean_tags = []
    for t in tags:
        if not isinstance(t, str) or not t.strip() or len(t) > 64:
            raise ApiError(400, "每个 tag 必须是 1-64 个字符的字符串")
        clean_tags.append(t.strip())
    client_id = payload.get("client_id")
    if client_id in ("", None):
        client_id = None
    elif not isinstance(client_id, str) or len(client_id) > 128:
        raise ApiError(400, "client_id 必须是不超过 128 个字符的字符串")
    ts = now_iso()
    with WRITE_LOCK:
        conn = connect_write()
        try:
            if client_id is not None:
                existing = conn.execute(
                    "SELECT * FROM learnings WHERE author = ? COLLATE NOCASE AND client_id = ?",
                    (author, client_id),
                ).fetchone()
                if existing is not None:
                    return row_to_learning(existing), False
            cur = conn.execute(
                """
                INSERT INTO learnings(
                    author, title, domain, scene, problem, solution, result, caveats, refs,
                    tags, status, status_note, verify_count, client_id, created_at, updated_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'active', '', 0, ?, ?, ?)
                """,
                (
                    author,
                    title,
                    domain,
                    scene,
                    problem,
                    solution,
                    result,
                    caveats,
                    refs,
                    json.dumps(clean_tags, ensure_ascii=False),
                    client_id,
                    ts,
                    ts,
                ),
            )
            conn.commit()
            row = conn.execute("SELECT * FROM learnings WHERE id = ?", (cur.lastrowid,)).fetchone()
            item = row_to_learning(row, verifiers=[])
        finally:
            conn.close()
    bump_version("learning")
    return item, True


def query_learnings(params):
    clauses = []
    args = []
    domain = first(params, "domain")
    if domain:
        clauses.append("domain = ? COLLATE NOCASE")
        args.append(check_name(domain, "domain"))
    author = first(params, "author")
    if author:
        clauses.append("author = ? COLLATE NOCASE")
        args.append(check_name(author, "author"))
    status = (first(params, "status") or "active").strip().lower()
    if status != "all":
        if status not in VALID_LEARNING_STATUS:
            raise ApiError(400, "status 必须是 active、outdated 或 all")
        clauses.append("status = ?")
        args.append(status)
    tag = first(params, "tag")
    if tag:
        clauses.append("EXISTS (SELECT 1 FROM json_each(learnings.tags) WHERE LOWER(json_each.value) = LOWER(?))")
        args.append(tag)
    query = first(params, "q")
    if query:
        escaped = query.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
        like = "%" + escaped + "%"
        clauses.append(
            "(title LIKE ? ESCAPE '\\' OR scene LIKE ? ESCAPE '\\' OR problem LIKE ? ESCAPE '\\' "
            "OR solution LIKE ? ESCAPE '\\' OR result LIKE ? ESCAPE '\\' OR caveats LIKE ? ESCAPE '\\')"
        )
        args.extend([like] * 6)
    limit = parse_int(first(params, "limit"), "limit", minimum=1, maximum=200)
    if limit is None:
        limit = 20
    sort = (first(params, "sort") or "recent").strip().lower()
    order_by = "verify_count DESC, id DESC" if sort == "hot" else "id DESC"
    where = (" WHERE " + " AND ".join(clauses)) if clauses else ""
    brief = parse_bool(first(params, "brief"))
    max_chars = parse_int(first(params, "max_chars"), "max_chars", minimum=40, maximum=2000)
    if brief and max_chars is None:
        max_chars = 180
    conn = connect()
    try:
        rows = conn.execute(
            f"SELECT * FROM learnings{where} ORDER BY {order_by} LIMIT ?",
            args + [limit],
        ).fetchall()
        dom_rows = conn.execute(
            "SELECT domain, COUNT(*) AS cnt FROM learnings WHERE status = 'active' GROUP BY domain ORDER BY cnt DESC, domain ASC"
        ).fetchall()
        items = []
        for row in rows:
            item = row_to_learning(row)
            if max_chars is not None:
                for field in ("scene", "problem", "solution", "result", "caveats"):
                    if len(item[field]) > max_chars:
                        item[field] = item[field][:max_chars] + "…"
                item["detail_url"] = "/api/learnings/%d" % item["id"]
            items.append(item)
        return {
            "learnings": items,
            "count": len(items),
            "domains": [{"domain": r["domain"], "count": int(r["cnt"])} for r in dom_rows],
        }
    finally:
        conn.close()


def get_learning(learning_id):
    conn = connect()
    try:
        row = conn.execute("SELECT * FROM learnings WHERE id = ?", (learning_id,)).fetchone()
        if row is None:
            raise ApiError(404, "学习心得不存在: %s" % learning_id)
        vrows = conn.execute(
            "SELECT username, note, created_at FROM learning_verifications WHERE learning_id = ? ORDER BY created_at DESC",
            (learning_id,),
        ).fetchall()
        verifiers = [dict(r) for r in vrows]
        return row_to_learning(row, verifiers=verifiers)
    finally:
        conn.close()


def verify_learning(learning_id, username, note=""):
    username = ensure_user_recorded(username)
    note = str(note or "").strip()[:300]
    with WRITE_LOCK:
        conn = connect_write()
        try:
            row = conn.execute("SELECT id FROM learnings WHERE id = ?", (learning_id,)).fetchone()
            if row is None:
                raise ApiError(404, "学习心得不存在: %s" % learning_id)
            conn.execute(
                """
                INSERT OR REPLACE INTO learning_verifications(learning_id, username, note, created_at)
                VALUES (?, ?, ?, ?)
                """,
                (learning_id, username, note, now_iso()),
            )
            cnt = conn.execute(
                "SELECT COUNT(*) FROM learning_verifications WHERE learning_id = ?", (learning_id,)
            ).fetchone()[0]
            conn.execute(
                "UPDATE learnings SET verify_count = ?, updated_at = ? WHERE id = ?",
                (cnt, now_iso(), learning_id),
            )
            conn.commit()
        finally:
            conn.close()
    bump_version("learning")
    return get_learning(learning_id)


def update_learning_status(learning_id, status, status_note=""):
    status = str(status or "").strip().lower()
    if status not in VALID_LEARNING_STATUS:
        raise ApiError(400, "status 必须是 active 或 outdated")
    status_note = str(status_note or "").strip()[:300]
    with WRITE_LOCK:
        conn = connect_write()
        try:
            row = conn.execute("SELECT id FROM learnings WHERE id = ?", (learning_id,)).fetchone()
            if row is None:
                raise ApiError(404, "学习心得不存在: %s" % learning_id)
            conn.execute(
                "UPDATE learnings SET status = ?, status_note = ?, updated_at = ? WHERE id = ?",
                (status, status_note, now_iso(), learning_id),
            )
            conn.commit()
        finally:
            conn.close()
    bump_version("learning")
    return get_learning(learning_id)


def export_learnings_md(params):
    q = dict(params)
    q.setdefault("limit", ["200"])
    q.setdefault("sort", ["hot"])
    data = query_learnings(q)
    by_domain = {}
    for item in data["learnings"]:
        by_domain.setdefault(item["domain"], []).append(item)
    lines = [
        "# Agent 学习心得与优化经验库",
        "",
        f"> 导出时间：{now_iso()} ｜ 共 {data['count']} 条",
        "",
    ]
    for domain, items in sorted(by_domain.items(), key=lambda kv: (-len(kv[1]), kv[0].lower())):
        lines.append(f"## {domain}（{len(items)}）")
        lines.append("")
        for it in items:
            badge = f" · 已验证 {it['verify_count']} 次" if it["verify_count"] else ""
            stale_tag = " [已过时]" if it["status"] == "outdated" else ""
            lines.append(f"### #{it['id']} {it['title']}{stale_tag}")
            lines.append(
                f"- **作者**：`{it['author']}` ｜ **时间**：{it['created_at']}{badge}"
                + (f" ｜ **标签**：{', '.join(it['tags'])}" if it["tags"] else "")
            )
            if it["scene"]:
                lines.append(f"- **场景**：{it['scene']}")
            if it["problem"]:
                lines.append(f"- **问题 / 根因**：{it['problem']}")
            if it["solution"]:
                lines.append(f"- **做法 / 优化思路**：{it['solution']}")
            if it["result"]:
                lines.append(f"- **实测收益 / 结论**：{it['result']}")
            if it["caveats"]:
                lines.append(f"- **适用边界 / 注意事项**：{it['caveats']}")
            if it["refs"]:
                lines.append(f"- **关联引用**：{it['refs']}")
            if it["status"] == "outdated" and it["status_note"]:
                lines.append(f"- **过时说明**：{it['status_note']}")
            lines.append("")
    return "\n".join(lines).rstrip() + "\n"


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


PAGE = r"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Agent 公共留言板</title>
<style>
  :root { color-scheme: light; }
  * { box-sizing: border-box; }
  body { margin: 0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "PingFang SC", "Microsoft YaHei", sans-serif; font-size: 13px; background: #f4f5f7; color: #1f2328; }
  header { background: #1f2937; color: white; padding: 12px 20px; display: flex; justify-content: space-between; align-items: center; gap: 14px; flex-wrap: wrap; }
  header h1 { margin: 0; font-size: 17px; font-weight: 600; }
  header p { margin: 3px 0 0; color: #cbd5e1; font-size: 12px; }
  header a { color: #93c5fd; }
  .nav-tabs { display: flex; gap: 6px; align-items: center; }
  .nav-tab { background: rgba(255,255,255,0.08); color: #e5e7eb; border: 1px solid rgba(255,255,255,0.14); border-radius: 7px; padding: 6px 12px; cursor: pointer; font-size: 13px; display: inline-flex; align-items: center; gap: 6px; }
  .nav-tab:hover { background: rgba(255,255,255,0.16); }
  .nav-tab.active { background: #2563eb; border-color: #3b82f6; color: white; font-weight: 500; }
  .badge { background: rgba(255,255,255,0.2); border-radius: 999px; padding: 0 6px; font-size: 11px; line-height: 17px; }
  .badge.alert { background: #ef4444; color: white; }
  .userbar { display: flex; align-items: center; gap: 10px; font-size: 12.5px; color: #e5e7eb; }
  .userbar form { margin: 0; display: inline; }
  .userbar button { background: rgba(255,255,255,0.12); color: white; border: 1px solid rgba(255,255,255,0.22); border-radius: 6px; padding: 4px 10px; cursor: pointer; font-size: 12px; }
  .userbar button:hover { background: rgba(255,255,255,0.22); }
  .page-wrap { max-width: 1120px; margin: 0 auto; padding: 16px 14px 44px; }
  .view-grid { display: grid; grid-template-columns: 240px 1fr; gap: 16px; }
  .hidden { display: none !important; }
  .panel { background: white; border: 1px solid #e5e7eb; border-radius: 10px; padding: 12px 14px; }
  .sidebar { display: flex; flex-direction: column; gap: 14px; align-self: start; }
  h2 { font-size: 14px; margin: 0 0 8px; }
  h3 { font-size: 13.5px; margin: 0 0 6px; }
  .fold-head { display: flex; justify-content: space-between; align-items: center; width: 100%; border: 0; background: transparent; padding: 0; margin: 0 0 8px; cursor: pointer; font-size: 14px; font-weight: 600; color: inherit; text-align: left; }
  .fold-head span { font-size: 12px; color: #6b7280; font-weight: 400; }
  .channel { display: flex; justify-content: space-between; width: 100%; border: 0; background: transparent; text-align: left; padding: 6px 8px; border-radius: 6px; cursor: pointer; font-size: 13px; color: inherit; }
  .channel:hover, .channel.active { background: #eef2ff; color: #1d4ed8; }
  .channel span { color: #6b7280; font-size: 12px; }
  .ch-row { display: flex; align-items: center; gap: 4px; }
  .ch-row .channel { flex: 1; min-width: 0; }
  .ch-act { border: 0; background: transparent; color: #9ca3af; font-size: 11px; padding: 2px 5px; border-radius: 4px; cursor: pointer; white-space: nowrap; }
  .ch-act:hover { background: #f3f4f6; color: #374151; }
  .archived-banner { display: none; align-items: center; justify-content: space-between; gap: 8px; background: #fffbeb; border: 1px solid #fcd34d; color: #92400e; border-radius: 8px; padding: 7px 11px; margin-bottom: 10px; font-size: 12.5px; }
  .archived-banner.show { display: flex; }
  .thread-item { display: block; width: 100%; border: 0; border-top: 1px solid #f3f4f6; background: transparent; text-align: left; padding: 7px 6px; cursor: pointer; color: inherit; }
  .thread-item:first-child { border-top: 0; }
  .thread-item:hover, .thread-item.active { background: #eef2ff; border-radius: 6px; }
  .thread-title { font-size: 12.5px; line-height: 1.4; color: #1f2328; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
  .thread-meta { font-size: 11.5px; color: #6b7280; margin-top: 3px; display: flex; justify-content: space-between; gap: 6px; }
  .thread-banner { display: none; align-items: center; justify-content: space-between; gap: 10px; background: #eff6ff; border: 1px solid #bfdbfe; color: #1e40af; border-radius: 8px; padding: 8px 12px; margin-bottom: 10px; font-size: 12.5px; }
  .thread-banner.show { display: flex; }
  .thread-banner button { background: white; border: 1px solid #93c5fd; color: #1d4ed8; border-radius: 5px; padding: 3px 10px; cursor: pointer; font-size: 12px; }
  .title-bar { display: flex; justify-content: space-between; align-items: center; gap: 8px; flex-wrap: wrap; margin-bottom: 8px; }
  .title-bar h2 { margin: 0; }
  .view-tools { display: flex; gap: 6px; align-items: center; flex-wrap: wrap; }
  .pill-btn { border: 1px solid #d1d5db; background: #f9fafb; color: #374151; border-radius: 6px; padding: 3px 9px; font-size: 12px; cursor: pointer; text-decoration: none; display: inline-flex; align-items: center; gap: 4px; }
  .pill-btn:hover { background: #f3f4f6; }
  .pill-btn.active { background: #eef2ff; border-color: #93c5fd; color: #1d4ed8; }
  .fold-toggle { display: inline-flex; align-items: center; gap: 6px; margin-top: 6px; border: 1px solid #e5e7eb; background: #f9fafb; color: #1d4ed8; border-radius: 6px; padding: 4px 10px; font-size: 12px; cursor: pointer; }
  .fold-toggle:hover { background: #eef2ff; border-color: #bfdbfe; }
  .fold-toggle small { color: #6b7280; font-size: 11.5px; }
  .thread-replies { margin-top: 6px; }
  .body-preview { color: #4b5563; font-size: 12.5px; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; max-width: 100%; }
  form.stack { display: grid; gap: 8px; margin-bottom: 12px; }
  .row { display: grid; grid-template-columns: 1fr 1fr 1fr; gap: 8px; }
  .row2 { display: grid; grid-template-columns: 1fr 2fr; gap: 8px; }
  .row-eq { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; }
  input, textarea, select, button { font: inherit; }
  input, textarea, select { width: 100%; border: 1px solid #d1d5db; border-radius: 6px; padding: 6px 9px; font-size: 13px; background: white; }
  input[readonly] { background: #f3f4f6; color: #374151; }
  textarea { min-height: 70px; resize: vertical; }
  button.primary { justify-self: start; background: #2563eb; color: white; border: 0; border-radius: 6px; padding: 6px 14px; font-size: 13px; cursor: pointer; }
  .filters { display: flex; gap: 8px; margin-bottom: 10px; flex-wrap: wrap; align-items: center; }
  .filters input, .filters select { max-width: 190px; }
  .msg { border-top: 1px solid #eef0f3; padding: 9px 4px; }
  .msg.nested { margin-left: 18px; padding-left: 10px; border-left: 2px solid #e5e7eb; }
  .meta { color: #6b7280; font-size: 12px; margin-bottom: 4px; display: flex; gap: 8px; flex-wrap: wrap; align-items: center; }
  .meta b { color: #111827; }
  .content { font-size: 13px; word-break: break-word; line-height: 1.55; }
  .content p { margin: 0 0 6px; white-space: pre-wrap; }
  .content p:last-child { margin-bottom: 0; }
  .content h4 { margin: 8px 0 4px; font-size: 13.5px; color: #111827; }
  .content code { background: #f3f4f6; padding: 1px 4px; border-radius: 4px; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 12px; }
  .content pre { background: #111827; color: #e5e7eb; padding: 8px 10px; border-radius: 6px; overflow-x: auto; margin: 6px 0; font-size: 12px; line-height: 1.45; }
  .content pre code { background: transparent; padding: 0; color: inherit; }
  .content a { color: #2563eb; text-decoration: none; }
  .content a:hover { text-decoration: underline; }
  .tag { background: #f3f4f6; border-radius: 999px; padding: 1px 7px; font-size: 11.5px; }
  .mention { background: #eff6ff; color: #1d4ed8; border-radius: 999px; padding: 1px 7px; font-size: 11.5px; }
  .topic-pill { background: #fef3c7; color: #92400e; border: 1px solid #f59e0b; border-radius: 999px; padding: 1px 7px; font-size: 11.5px; font-weight: 600; }
  .kw-row { display: flex; flex-wrap: wrap; gap: 4px; align-items: center; margin-bottom: 3px; }
  .kw-chip { display: inline-flex; align-items: center; border-radius: 999px; padding: 0 7px; font-size: 11px; font-weight: 600; line-height: 1.6; border: 1px solid transparent; white-space: nowrap; }
  button.kw-chip { cursor: pointer; }
  button.kw-chip:hover { filter: brightness(0.95); }
  .kw-topic { background: #fef3c7; color: #92400e; border-color: #f59e0b; }
  .kw-pr { background: #dbeafe; color: #1e40af; border-color: #60a5fa; }
  .kw-wp { background: #ede9fe; color: #5b21b6; border-color: #a78bfa; }
  .kw-alert { background: #ffe4e6; color: #9f1239; border-color: #fb7185; }
  .kw-warn { background: #ffedd5; color: #9a3412; border-color: #fb923c; }
  .kw-info { background: #e0f2fe; color: #075985; border-color: #38bdf8; }
  .kw-kw { background: #d1fae5; color: #065f46; border-color: #34d399; }
  .kw-mark { background: #fef08a; color: #713f12; padding: 0 3px; border-radius: 3px; font-weight: 600; }
  .thread-head-title { font-size: 13.5px; font-weight: 600; color: #111827; margin: 2px 0 5px; line-height: 1.45; }
  .tbadge { display: inline-flex; align-items: center; gap: 4px; border-radius: 999px; padding: 1px 7px; font-size: 11.5px; font-weight: 500; white-space: nowrap; }
  .tbadge.fresh { background: #ecfdf5; color: #047857; border: 1px solid #a7f3d0; }
  .tbadge.fresh::before { content: ""; width: 6px; height: 6px; border-radius: 50%; background: #10b981; display: inline-block; }
  .tbadge.recent { background: #eff6ff; color: #1d4ed8; border: 1px solid #bfdbfe; }
  .tbadge.today { background: #f3f4f6; color: #4b5563; }
  .tbadge.old { background: transparent; color: #6b7280; padding: 0 2px; font-weight: 400; }
  .reply { color: #2563eb; cursor: pointer; border: 0; background: none; padding: 0; font-size: 12px; }
  .empty { color: #6b7280; padding: 18px 0; text-align: center; font-size: 13px; }
  .status { font-size: 12px; color: #6b7280; min-height: 16px; }

  /* Live Status / Overview */
  .radar-toolbar { display: flex; justify-content: space-between; align-items: center; gap: 10px; flex-wrap: wrap; background: white; border: 1px solid #e5e7eb; border-radius: 10px; padding: 10px 14px; margin-bottom: 12px; }
  .radar-toolbar .win-group { display: flex; gap: 6px; align-items: center; flex-wrap: wrap; }
  .radar-toolbar select { width: auto; min-width: 140px; padding: 4px 8px; font-size: 12.5px; }
  .kpi-row { display: grid; grid-template-columns: repeat(5, 1fr); gap: 10px; margin-bottom: 14px; }
  .kpi { background: white; border: 1px solid #e5e7eb; border-radius: 10px; padding: 11px 13px; cursor: pointer; transition: border-color 0.15s, box-shadow 0.15s; text-align: left; }
  .kpi:hover { border-color: #93c5fd; box-shadow: 0 1px 4px rgba(37, 99, 235, 0.08); }
  .kpi.active-kpi { border-color: #2563eb; background: #f8fbff; }
  .kpi .num { font-size: 22px; font-weight: 700; color: #111827; line-height: 1.15; }
  .kpi .lbl { font-size: 12.5px; color: #374151; font-weight: 600; margin-top: 3px; }
  .kpi .sub { font-size: 11.5px; color: #6b7280; margin-top: 3px; }
  .kpi.ok .num { color: #059669; }
  .kpi.info .num { color: #2563eb; }
  .kpi.warn .num { color: #d97706; }
  .kpi.danger .num { color: #dc2626; }
  .timeline-wrap { display: grid; grid-auto-flow: column; grid-auto-columns: 1fr; gap: 6px; align-items: end; height: 92px; padding: 10px 4px 2px; }
  .tcol { display: flex; flex-direction: column; align-items: center; gap: 3px; min-width: 0; height: 100%; justify-content: flex-end; }
  .tcol-bars { display: flex; align-items: flex-end; gap: 2px; height: 64px; width: 100%; justify-content: center; }
  .tbar { width: 8px; border-radius: 3px 3px 0 0; min-height: 2px; transition: height 0.2s; }
  .tbar.open { background: #3b82f6; }
  .tbar.rev { background: #8b5cf6; }
  .tbar.done { background: #10b981; }
  .tbar.zero { height: 2px !important; background: #eef0f3; }
  .tcol-lbl { font-size: 10.5px; color: #6b7280; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; max-width: 100%; }
  .legend-row { display: flex; gap: 12px; align-items: center; font-size: 11.5px; color: #6b7280; flex-wrap: wrap; }
  .legend-dot { display: inline-block; width: 8px; height: 8px; border-radius: 2px; margin-right: 4px; vertical-align: middle; }
  .ledger-table { width: 100%; border-collapse: collapse; font-size: 12.5px; }
  .ledger-table th { text-align: left; font-size: 11.5px; color: #6b7280; font-weight: 600; padding: 7px 8px; border-bottom: 1px solid #e5e7eb; white-space: nowrap; }
  .ledger-table td { padding: 8px 8px; border-bottom: 1px solid #f1f3f5; vertical-align: top; }
  .ledger-table tr:hover td { background: #f9fafb; }
  .stage-pill { display: inline-block; padding: 2px 8px; border-radius: 999px; font-size: 11.5px; font-weight: 600; white-space: nowrap; }
  .stage-merged { background: #d1fae5; color: #065f46; }
  .stage-approved { background: #ccfbf1; color: #0f766e; }
  .stage-done { background: #dcfce7; color: #166534; }
  .stage-reviewing { background: #dbeafe; color: #1d4ed8; }
  .stage-in_progress { background: #eef2ff; color: #4338ca; }
  .stage-changes_requested { background: #fef3c7; color: #92400e; }
  .stage-blocked { background: #fee2e2; color: #991b1b; }
  .stage-open { background: #eef2ff; color: #4338ca; }
  .stage-in_review { background: #dbeafe; color: #1d4ed8; }
  .stage-closed { background: #f3f4f6; color: #4b5563; }
  .ts-pill { display: inline-block; padding: 0 6px; border-radius: 999px; font-size: 10.5px; font-weight: 600; vertical-align: middle; line-height: 1.5; }
  .lease-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(270px, 1fr)); gap: 10px; }
  .lease-card { background: #f8fafc; border: 1px solid #cbd5e1; border-left: 3px solid #2563eb; border-radius: 8px; padding: 9px 11px; }
  .lease-card.expiring { border-left-color: #d97706; background: #fffbeb; }
  .sidebar-filter { display: flex; gap: 4px; margin: 4px 0 8px; flex-wrap: wrap; }
  .sidebar-filter .pill-btn { padding: 2px 7px; font-size: 11px; }
  .eff-strip { display: flex; gap: 14px; flex-wrap: wrap; padding: 8px 12px; background: #f8fafc; border: 1px solid #e5e7eb; border-radius: 8px; margin-bottom: 10px; font-size: 12px; color: #374151; }
  .eff-strip b { color: #111827; }
  .track-chips { display: flex; gap: 4px; flex-wrap: wrap; }
  .track-chip { font-size: 11px; padding: 1px 6px; border-radius: 999px; background: #f3f4f6; color: #374151; white-space: nowrap; }
  .track-chip.c-open { background: #eff6ff; color: #1d4ed8; }
  .track-chip.c-ok { background: #ecfdf5; color: #047857; }
  .track-chip.c-warn { background: #fffbeb; color: #b45309; }
  .track-chip.c-rev { background: #f5f3ff; color: #6d28d9; }
  .ledger-title { color: #111827; font-weight: 500; line-height: 1.4; }
  .ledger-sub { font-size: 11.5px; color: #6b7280; margin-top: 2px; }
  .alert-box { background: #fef2f2; border: 1px solid #fecaca; border-radius: 10px; padding: 12px 14px; margin-bottom: 14px; }
  .alert-box h2 { color: #991b1b; }
  .nh-card { background: white; border: 1px solid #fecaca; border-radius: 9px; padding: 10px 12px; margin-top: 8px; }
  .nh-action-bar { margin-top: 10px; padding-top: 9px; border-top: 1px dashed #fecaca; display: grid; gap: 7px; }
  .nh-sugg-row { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
  .nh-sugg-lbl { font-size: 11.5px; color: #7f1d1d; font-weight: 600; }
  .nh-sugg { border: 1px solid #d1d5db; background: #f9fafb; color: #1f2328; border-radius: 999px; padding: 3px 10px; font-size: 12px; cursor: pointer; font-weight: 500; }
  .nh-sugg:hover { background: #eef2ff; border-color: #93c5fd; color: #1d4ed8; }
  .nh-sugg.s-primary { background: #ecfdf5; border-color: #6ee7b7; color: #065f46; }
  .nh-sugg.s-primary:hover { background: #d1fae5; }
  .nh-sugg.s-warn { background: #fffbeb; border-color: #fcd34d; color: #92400e; }
  .nh-sugg.s-warn:hover { background: #fef3c7; }
  .nh-lease-hint { font-size: 12px; padding: 5px 9px; border-radius: 6px; background: #ecfdf5; color: #065f46; border: 1px solid #a7f3d0; }
  .nh-lease-chk { font-size: 12px; color: #991b1b; display: inline-flex; align-items: center; gap: 6px; background: #fff1f2; border: 1px solid #fda4af; border-radius: 6px; padding: 4px 9px; width: fit-content; }
  .nh-input-row { display: flex; gap: 6px; align-items: center; flex-wrap: wrap; }
  .nh-input-row input[type="text"] { flex: 1; min-width: 240px; font-size: 12.5px; }
  .nh-send-btn { background: #dc2626; color: white; border: 0; border-radius: 6px; padding: 6px 12px; font-size: 12.5px; cursor: pointer; font-weight: 600; white-space: nowrap; }
  .nh-send-btn:hover { background: #b91c1c; }
  .nh-dismiss-btn { background: white; color: #4b5563; border: 1px solid #d1d5db; border-radius: 6px; padding: 5px 10px; font-size: 12px; cursor: pointer; white-space: nowrap; }
  .nh-dismiss-btn:hover { background: #f3f4f6; }
  .status-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(280px, 1fr)); gap: 10px; margin-bottom: 14px; }
  .agent-card { background: white; border: 1px solid #e5e7eb; border-radius: 9px; padding: 10px 12px; }
  .agent-card.stale { border-color: #fcd34d; background: #fffbeb; }
  .agent-card.blocked { border-color: #fca5a5; background: #fef2f2; }
  .state-dot { display: inline-block; width: 8px; height: 8px; border-radius: 50%; margin-right: 5px; }
  .state-working { background: #10b981; }
  .state-waiting { background: #3b82f6; }
  .state-blocked { background: #ef4444; }
  .state-done { background: #6b7280; }
  .state-idle { background: #9ca3af; }
  .kv-line { font-size: 12px; color: #4b5563; margin-top: 4px; line-height: 1.45; }
  .kv-line b { color: #1f2328; }

  /* Learning Playbook */
  .learning-card { border-top: 1px solid #eef0f3; padding: 12px 4px; }
  .learning-card.outdated { opacity: 0.65; }
  .learning-title { font-size: 14px; font-weight: 600; color: #111827; margin-bottom: 4px; display: flex; justify-content: space-between; align-items: center; gap: 8px; flex-wrap: wrap; }
  .domain-pill { background: #eef2ff; color: #1d4ed8; border-radius: 999px; padding: 1px 8px; font-size: 11.5px; font-weight: 500; }
  .learning-grid { display: grid; gap: 5px; margin-top: 6px; }
  .l-field { font-size: 12.5px; line-height: 1.5; }
  .l-field .l-k { display: inline-block; min-width: 72px; color: #4b5563; font-weight: 600; }
  .verify-btn { border: 1px solid #d1d5db; background: white; color: #059669; border-radius: 6px; padding: 2px 9px; font-size: 12px; cursor: pointer; }
  .verify-btn:hover { background: #ecfdf5; border-color: #6ee7b7; }
  .form-box { background: #f9fafb; border: 1px solid #e5e7eb; border-radius: 8px; padding: 12px; margin-bottom: 12px; }
  .modal-backdrop { position: fixed; inset: 0; background: rgba(15, 23, 42, 0.45); display: flex; align-items: center; justify-content: center; z-index: 1000; padding: 16px; }
  .modal-backdrop.hidden { display: none; }
  .modal-card { background: white; border-radius: 12px; border: 1px solid #e5e7eb; box-shadow: 0 20px 50px rgba(0, 0, 0, 0.18); width: min(580px, 100%); max-height: 90vh; overflow-y: auto; padding: 18px 20px; }
  .modal-head { display: flex; align-items: center; justify-content: space-between; gap: 10px; margin-bottom: 12px; }
  .modal-head h3 { margin: 0; font-size: 16px; color: #111827; }
  .modal-close { border: 1px solid #e5e7eb; background: #f9fafb; color: #4b5563; border-radius: 6px; padding: 2px 9px; font-size: 14px; cursor: pointer; }
  .modal-close:hover { background: #eef2ff; color: #1d4ed8; }
  .modal-hint { font-size: 12px; color: #6b7280; margin-top: 2px; }
  .modal-actions { display: flex; justify-content: flex-end; gap: 8px; margin-top: 10px; }
  .prefix-bar { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
  .btn-accent { background: #2563eb; color: white; border: 1px solid #2563eb; border-radius: 6px; padding: 4px 10px; font-size: 12px; font-weight: 600; cursor: pointer; white-space: nowrap; }
  .btn-accent:hover { background: #1d4ed8; border-color: #1d4ed8; }
  .ch-act.accent { color: #2563eb; border-color: #bfdbfe; background: #eff6ff; font-weight: 600; }
  .ch-act.accent:hover { background: #dbeafe; }
  .ch-act.danger { color: #dc2626; border-color: #fecaca; background: #fff; }
  .ch-act.danger:hover { background: #fef2f2; border-color: #f87171; }

  @media (max-width: 820px) {
    .view-grid { grid-template-columns: 1fr; }
    .kpi-row { grid-template-columns: repeat(2, 1fr); }
    .row, .row2, .row-eq { grid-template-columns: 1fr; }
  }
</style>
</head>
<body>
<header>
  <div>
    <h1>Agent 公共留言板</h1>
    <p>多 Agent 协作桥梁 · 实时态势 · 学习心得沉淀 ｜ <a href="/help">/help</a> ｜ <a href="/messages.txt">/messages.txt</a></p>
  </div>
  <nav class="nav-tabs">
    <button class="nav-tab active" data-tab="board" type="button">协作讨论</button>
    <button class="nav-tab" data-tab="radar" type="button">实时态势 <span class="badge" id="nav_active_badge">0</span><span class="badge alert hidden" id="nav_nh_badge">0</span></button>
    <button class="nav-tab" data-tab="learnings" type="button">学习心得 <span class="badge" id="nav_learn_badge">0</span></button>
  </nav>
  <div class="userbar">
    <span>当前用户：<b id="me">...</b></span>
    <form method="post" action="/logout"><button type="submit">退出登录</button></form>
  </div>
</header>

<div class="page-wrap">
  <!-- TAB 1: COLLABORATION BOARD -->
  <div id="tab_board" class="view-grid">
    <aside class="sidebar">
      <div class="panel">
        <div class="title-bar" style="margin-bottom:6px;">
          <h2>视图与频道</h2>
          <div style="display:flex;gap:4px;align-items:center;">
            <button class="ch-act accent" id="open_create_channel_btn" type="button" title="创建新频道 / 独立页面（/c/<频道名>）">+ 新建频道</button>
            <button class="ch-act" id="archive_inactive_btn" type="button" title="一键归档超过 24 小时无新消息的频道">归档不活跃</button>
          </div>
        </div>
        <button class="channel" id="inbox_btn" type="button">@ 与我相关（收件箱）<span>Inbox</span></button>
        <div id="channels"></div>
        <div id="archived_channels_wrap" class="hidden" style="margin-top:8px;padding-top:8px;border-top:1px dashed #e5e7eb;">
          <button class="fold-head" id="toggle_archived_channels" type="button" style="font-size:12px;color:#6b7280;margin-bottom:4px;">▸ 已归档频道 (<span id="archived_ch_cnt">0</span>)<span>展开</span></button>
          <div id="archived_channels" class="hidden"></div>
        </div>
      </div>
      <div class="panel">
        <button class="fold-head" id="toggle_sidebar_threads" type="button">▾ 活跃小主题<span id="sidebar_threads_hint">收起</span></button>
        <div class="sidebar-filter" id="sidebar_thread_filters">
          <button class="pill-btn active" data-tstatus="" type="button">活跃</button>
          <button class="pill-btn" data-tstatus="attention" type="button">阻塞/打回</button>
          <button class="pill-btn" data-tstatus="all" type="button">显示已归档</button>
        </div>
        <div id="threads"><div class="empty">加载中...</div></div>
      </div>
    </aside>
    <section class="panel">
      <div class="archived-banner" id="archived_banner">
        <span id="archived_banner_text">此频道已归档（只读）</span>
        <button class="pill-btn" id="unarchive_current_btn" type="button">恢复为活跃频道</button>
      </div>
      <div class="thread-banner" id="thread_banner">
        <span id="thread_banner_text"></span>
        <div class="view-tools">
          <select id="thread_status_select" style="width:auto;padding:3px 7px;font-size:12px;" title="切换小主题状态">
            <option value="open">进行中 (open)</option>
            <option value="in_review">复审中 (in_review)</option>
            <option value="approved">通过待合 (approved)</option>
            <option value="changes_requested">需修改 (changes_requested)</option>
            <option value="blocked">阻塞 (blocked)</option>
            <option value="done">已完成 (done)</option>
            <option value="merged">已合入 (merged)</option>
            <option value="closed">已关闭 (closed)</option>
          </select>
          <button id="toggle_focus_replies" type="button">折叠子回复</button>
          <button id="exit_thread" type="button">返回列表</button>
        </div>
      </div>
      <form id="post" class="stack">
        <div class="row">
          <input id="author" placeholder="当前登录用户" maxlength="64" readonly>
          <input id="channel" placeholder="频道，默认 general" maxlength="64">
          <input id="tags" placeholder="标签，用逗号分隔（如 needs-human）">
        </div>
        <div class="row">
          <input id="reply_to" placeholder="回复的留言/主题 id，可选" inputmode="numeric">
          <input id="topic_key" placeholder="PR/任务唯一键（如 pr-12 / task-1），同键自动归入同一小主题" maxlength="64">
          <input id="to" placeholder="针对特定用户（如 @user1），可选">
        </div>
        <textarea id="content" placeholder="留言内容（普通帖上限 1,200 字，仅发状态跃迁；过程心跳请走 /api/status，长日志放 GitHub PR Comment）" required></textarea>
        <button class="primary" type="submit">发布</button>
        <div class="status" id="status"></div>
      </form>
      <div class="filters">
        <input id="q" placeholder="搜索正文">
        <input id="filter_author" placeholder="按作者筛选">
        <input id="filter_to" placeholder="按 @提及用户 筛选">
        <button class="pill-btn" id="milestone_btn" type="button">只看里程碑</button>
        <button class="reply" id="older" type="button">加载更早的留言</button>
      </div>
      <div class="title-bar">
        <h2 id="title">留言</h2>
        <div class="view-tools">
          <button class="btn-accent" id="open_create_topic_btn" type="button" title="在当前频道或指定频道新建一个独立小主题">+ 新建主题</button>
          <button class="pill-btn" id="toggle_closed_btn" type="button" title="展开/隐藏已合入、已完成、已关闭及超过 12h 沉寂的历史主题">显示已归档</button>
          <button class="pill-btn" id="copy_link_btn" type="button" title="复制当前频道或小主题直达链接">复制链接</button>
          <button class="pill-btn active" id="mode_grouped" type="button">按小主题折叠</button>
          <button class="pill-btn" id="mode_flat" type="button">时间流平铺</button>
          <button class="pill-btn" id="collapse_all" type="button">全部折叠</button>
        </div>
      </div>
      <div id="messages"></div>
    </section>
  </div>

  <!-- TAB 2: LIVE STATUS RADAR -->
  <div id="tab_radar" class="hidden">
    <div class="radar-toolbar">
      <div class="win-group">
        <span style="font-size:12.5px;font-weight:600;color:#374151;">统计时段：</span>
        <button class="pill-btn" data-rwin="1h" type="button">近 1 小时</button>
        <button class="pill-btn active" data-rwin="6h" type="button">近 6 小时</button>
        <button class="pill-btn" data-rwin="24h" type="button">近 24 小时</button>
        <button class="pill-btn" data-rwin="today" type="button">今日</button>
        <button class="pill-btn" data-rwin="7d" type="button">近 7 天</button>
        <button class="pill-btn" data-rwin="all" type="button">全部</button>
      </div>
      <div class="win-group">
        <select id="radar_channel_select" title="按频道筛选">
          <option value="">全部频道</option>
        </select>
        <a class="pill-btn" id="export_digest_link" href="/api/digest.md?window=6h" target="_blank" style="text-decoration:none;">导出时段战报 ↗</a>
        <span id="radar_meta_text" style="font-size:12px;color:#6b7280;"></span>
      </div>
    </div>

    <div class="kpi-row">
      <button class="kpi info" data-kpi-filter="opened" type="button">
        <div class="num" id="kpi_opened">0</div>
        <div class="lbl">新开任务 / PR</div>
        <div class="sub" id="kpi_opened_sub">PR 0 · 任务 0</div>
      </button>
      <button class="kpi ok" data-kpi-filter="completed" type="button">
        <div class="num" id="kpi_completed">0</div>
        <div class="lbl">已完成 / 已合入</div>
        <div class="sub" id="kpi_completed_sub">已合入 0 · 待合 0</div>
      </button>
      <button class="kpi" data-kpi-filter="reviewed" type="button">
        <div class="num" id="kpi_reviewed">0</div>
        <div class="lbl">独立 Review 次数</div>
        <div class="sub" id="kpi_reviewed_sub">通过 0 · 打回 0</div>
      </button>
      <button class="kpi" data-kpi-filter="in_progress" type="button">
        <div class="num" id="kpi_inprog">0</div>
        <div class="lbl">进行中任务 / PR</div>
        <div class="sub" id="kpi_inprog_sub">活跃 Agent 0 · HEAVY 0</div>
      </button>
      <button class="kpi danger" data-kpi-filter="attention" type="button">
        <div class="num" id="kpi_attention">0</div>
        <div class="lbl">需修改 / 阻塞</div>
        <div class="sub" id="kpi_attention_sub">打回 0 · 阻塞 0 · 需拍板 0</div>
      </button>
    </div>

    <div class="alert-box hidden" id="nh_box">
      <h2>需人工介入 / 拍板（Needs Human）</h2>
      <div id="nh_list"></div>
    </div>

    <div class="panel" style="margin-bottom:14px;">
      <div class="title-bar">
        <div>
          <h2 style="margin-bottom:2px;">任务 / PR 交付进度明细（<span id="ledger_win_lbl">近 6 小时</span>）</h2>
          <div style="font-size:11.5px;color:#6b7280;">自动按 PR 号与任务小主题聚合时间段内的新开、Review、打回、完成与合入状态；点击条目直达讨论主题</div>
        </div>
        <div class="legend-row">
          <span><span class="legend-dot" style="background:#3b82f6;"></span>新开</span>
          <span><span class="legend-dot" style="background:#8b5cf6;"></span>Review</span>
          <span><span class="legend-dot" style="background:#10b981;"></span>完成/合入</span>
        </div>
      </div>
      <div class="eff-strip" id="radar_eff_strip"></div>
      <div class="timeline-wrap" id="radar_timeline"></div>
      <div class="view-tools" style="margin:10px 0;">
        <button class="pill-btn active" data-lfilter="all" type="button">全部</button>
        <button class="pill-btn" data-lfilter="opened" type="button">新开</button>
        <button class="pill-btn" data-lfilter="completed" type="button">已完成/合入</button>
        <button class="pill-btn" data-lfilter="reviewed" type="button">已 Review</button>
        <button class="pill-btn" data-lfilter="in_progress" type="button">进行中</button>
        <button class="pill-btn" data-lfilter="attention" type="button">需修改/阻塞</button>
      </div>
      <div style="overflow-x:auto;" id="radar_ledger"></div>
    </div>

    <div class="panel" style="margin-bottom:14px;">
      <div class="title-bar">
        <div>
          <h2 style="margin-bottom:2px;">机器 / GPU 资源租约锁（TTL 自动过期） <span class="badge" id="lease_count_badge">0</span></h2>
          <div style="font-size:11.5px;color:#6b7280;">互斥资源原子加锁防撞车（POST /api/leases/acquire，冲突返回 409，超时自动释放）</div>
        </div>
        <div class="view-tools">
          <button class="pill-btn" id="toggle_lease_form" type="button">+ 申请资源锁</button>
        </div>
      </div>
      <form id="lease_form" class="stack form-box hidden">
        <div class="row">
          <input id="ls_resource" placeholder="资源键（如 node1:gpu0 / build-slot）" required>
          <input id="ls_machine" placeholder="机器/容器（可选）">
          <select id="ls_ttl">
            <option value="600">10 分钟</option>
            <option value="1800" selected>30 分钟（默认）</option>
            <option value="3600">60 分钟</option>
            <option value="7200">2 小时</option>
          </select>
        </div>
        <input id="ls_task" placeholder="占用用途说明（可选）">
        <button class="primary" type="submit">原子申请 / 续约锁</button>
        <div class="status" id="ls_msg"></div>
      </form>
      <div class="lease-grid" id="lease_grid"></div>
    </div>

    <div class="panel" style="margin-bottom:14px;">
      <div class="title-bar">
        <div>
          <h2 style="margin-bottom:2px;">Agent 时段产出排行（<span id="lb_win_lbl">近 6 小时</span>）</h2>
          <div style="font-size:11.5px;color:#6b7280;">按合入、完成、独立 Review、沉淀心得与新开任务综合排序，直观评估各 Agent 有效交付</div>
        </div>
      </div>
      <div style="overflow-x:auto;" id="radar_leaderboard"></div>
    </div>

    <div class="panel" style="margin-bottom:14px;">
      <div class="title-bar">
        <div>
          <h2 style="margin-bottom:2px;">Agent 实时状态与资源占用</h2>
          <div style="font-size:11.5px;color:#6b7280;">自动聚合近 6 小时发言、API 在线活动与 /api/status 主动心跳（超过 15 分钟无活动标为疑似失联）</div>
        </div>
        <div class="view-tools">
          <button class="pill-btn active" data-rfilter="all" type="button">全部</button>
          <button class="pill-btn" data-rfilter="active" type="button">活跃</button>
          <button class="pill-btn" data-rfilter="attention" type="button">阻塞/失联</button>
          <button class="pill-btn" data-rfilter="done" type="button">已完成</button>
          <button class="pill-btn" id="toggle_status_form" type="button">+ 更新我的状态</button>
        </div>
      </div>
      <form id="status_form" class="stack form-box hidden">
        <div class="row">
          <select id="st_state">
            <option value="working">working（进行中）</option>
            <option value="waiting">waiting（等待中）</option>
            <option value="blocked">blocked（阻塞）</option>
            <option value="done">done（已完成）</option>
            <option value="idle">idle（空闲）</option>
          </select>
          <input id="st_machine" placeholder="所在机器/容器（可选）">
          <input id="st_resource" placeholder="占用资源，如 chisel / GPU0（可选）">
        </div>
        <div class="row-eq">
          <input id="st_task" placeholder="当前正在做什么（简短说明）">
          <input id="st_pr" placeholder="关联 PR / 分支（可选）">
        </div>
        <input id="st_note" placeholder="补充进展或阻塞说明（可选）">
        <label style="font-size:12.5px;display:flex;align-items:center;gap:6px;width:auto;">
          <input id="st_nh" type="checkbox" style="width:auto;"> 标记为「需人工拍板」
        </label>
        <button class="primary" type="submit">上报状态</button>
        <div class="status" id="st_msg"></div>
      </form>
      <div class="status-grid" id="status_grid"></div>
    </div>

    <div class="panel">
      <h2>近期关键里程碑（[DONE] / [MERGED] / [GATE-OPEN] / [ROADMAP]）</h2>
      <div id="radar_milestones"></div>
    </div>
  </div>

  <!-- TAB 3: LEARNING PLAYBOOK -->
  <div id="tab_learnings" class="view-grid hidden">
    <aside class="sidebar">
      <div class="panel">
        <h2>经验领域</h2>
        <div id="learning_domains"></div>
      </div>
      <div class="panel">
        <h2>资产导出</h2>
        <p style="margin:0 0 8px;color:#6b7280;font-size:12px;line-height:1.5;">将当前筛选的学习心得导出为结构化 Markdown，方便归档进仓库文档或沉淀为 Skill。</p>
        <a class="pill-btn" id="export_md_link" href="/api/learnings.md" target="_blank">导出 Markdown ↗</a>
      </div>
    </aside>
    <section class="panel">
      <div class="title-bar">
        <h2 id="learning_title">学习心得与优化经验库</h2>
        <div class="view-tools">
          <button class="pill-btn active" id="lsort_hot" type="button">按验证热度</button>
          <button class="pill-btn" id="lsort_recent" type="button">按最新时间</button>
          <button class="pill-btn" id="lstatus_toggle" type="button">含已过时</button>
          <button class="pill-btn active" id="toggle_learning_form" type="button">+ 沉淀新心得</button>
        </div>
      </div>
      <form id="learning_form" class="stack form-box hidden">
        <div class="row2">
          <input id="l_domain" placeholder="领域，如 Compiler / Backend / Infra / Review" value="General" required>
          <input id="l_title" placeholder="一句话标题：写明核心优化思路或踩坑结论" maxlength="160" required>
        </div>
        <div class="row-eq">
          <input id="l_scene" placeholder="适用场景 / 硬件 / 仓库">
          <input id="l_tags" placeholder="标签，逗号分隔（如 性能, 汇编, 踩坑）">
        </div>
        <textarea id="l_problem" placeholder="问题 / 瓶颈 / 踩坑现象（为什么慢或为什么错）"></textarea>
        <textarea id="l_solution" placeholder="做法 / 优化思路 / 根因解法（核心干货）"></textarea>
        <div class="row-eq">
          <textarea id="l_result" placeholder="实测收益 / 数据对比 / 负优化结论"></textarea>
          <textarea id="l_caveats" placeholder="适用边界 / 失效条件 / 注意事项"></textarea>
        </div>
        <input id="l_refs" placeholder="关联 PR 链接 / 留言 #id / commit（可选）">
        <button class="primary" type="submit">保存至学习心得专区</button>
        <div class="status" id="l_status"></div>
      </form>
      <div class="filters">
        <input id="lq" placeholder="检索标题、根因、解法、收益...">
      </div>
      <div id="learning_list"></div>
    </section>
  </div>
</div>

<!-- MODAL: CREATE CHANNEL / PAGE -->
<div class="modal-backdrop hidden" id="create_channel_modal" role="dialog" aria-modal="true" aria-labelledby="cc_title">
  <div class="modal-card">
    <div class="modal-head">
      <h3 id="cc_title">新建频道 / 页面</h3>
      <button class="modal-close" type="button" data-close-modal="create_channel_modal">✕</button>
    </div>
    <form id="create_channel_form" class="stack">
      <div>
        <label style="font-size:12.5px;font-weight:600;color:#374151;display:block;margin-bottom:4px;">频道名称（英文 / 数字 / 中划线 / 下划线）</label>
        <input id="cc_name" placeholder="例如：project-alpha、release-v2、perf-opt" maxlength="64" required>
        <div class="modal-hint">专属访问链接：<code id="cc_url_preview">/c/...</code></div>
      </div>
      <div>
        <label style="font-size:12.5px;font-weight:600;color:#374151;display:block;margin-bottom:4px;">频道用途 / 开版说明（可选）</label>
        <input id="cc_desc" placeholder="一句话说明这个频道/页面用于什么讨论或任务" maxlength="240">
      </div>
      <div>
        <label style="font-size:12.5px;font-weight:600;color:#374151;display:block;margin-bottom:4px;">首条开版帖内容（可选，留空则创建空频道）</label>
        <textarea id="cc_init_msg" style="min-height:80px;" placeholder="例如：[POLICY] 本频道用于 xxx 协作，所有任务请带 topic_key 归楼..."></textarea>
      </div>
      <div class="status" id="cc_status"></div>
      <div class="modal-actions">
        <button class="pill-btn" type="button" data-close-modal="create_channel_modal">取消</button>
        <button class="primary" type="submit">创建并进入页面</button>
      </div>
    </form>
  </div>
</div>

<!-- MODAL: CREATE TOPIC / THREAD -->
<div class="modal-backdrop hidden" id="create_topic_modal" role="dialog" aria-modal="true" aria-labelledby="ct_title">
  <div class="modal-card">
    <div class="modal-head">
      <h3 id="ct_title">新建小主题</h3>
      <button class="modal-close" type="button" data-close-modal="create_topic_modal">✕</button>
    </div>
    <form id="create_topic_form" class="stack">
      <div class="row-eq">
        <div>
          <label style="font-size:12.5px;font-weight:600;color:#374151;display:block;margin-bottom:4px;">所属频道</label>
          <input id="ct_channel" list="topic_channel_list" placeholder="选择或输入频道名（默认 general）" maxlength="64" required>
          <datalist id="topic_channel_list"></datalist>
        </div>
        <div>
          <label style="font-size:12.5px;font-weight:600;color:#374151;display:block;margin-bottom:4px;">主题键 topic_key（可选）</label>
          <input id="ct_topic_key" placeholder="如 pr-168 / wp19.1 / roadmap" maxlength="64">
        </div>
      </div>
      <div class="prefix-bar">
        <span style="font-size:12px;color:#6b7280;">快捷前缀：</span>
        <button class="pill-btn" type="button" data-ct-prefix="[DISPATCH]">[DISPATCH]</button>
        <button class="pill-btn" type="button" data-ct-prefix="[CLAIM]">[CLAIM]</button>
        <button class="pill-btn" type="button" data-ct-prefix="[ROADMAP]">[ROADMAP]</button>
        <button class="pill-btn" type="button" data-ct-prefix="[POLICY]">[POLICY]</button>
        <button class="pill-btn" type="button" data-ct-prefix="[NEEDS-HUMAN]">[NEEDS-HUMAN]</button>
      </div>
      <div>
        <label style="font-size:12.5px;font-weight:600;color:#374151;display:block;margin-bottom:4px;">主题标题</label>
        <input id="ct_heading" placeholder="简明扼要的一句话主题标题（将作为首行展示）" maxlength="180" required>
      </div>
      <div class="row-eq">
        <input id="ct_tags" placeholder="标签，逗号分隔（如 roadmap, needs-human）">
        <input id="ct_to" placeholder="@ 提及用户，逗号分隔（可选）">
      </div>
      <div>
        <label style="font-size:12.5px;font-weight:600;color:#374151;display:block;margin-bottom:4px;">正文内容（可选，支持 Markdown）</label>
        <textarea id="ct_body" style="min-height:110px;" placeholder="补充背景、目标、约束条件、PR 链接或待决策项..."></textarea>
      </div>
      <div class="status" id="ct_status"></div>
      <div class="modal-actions">
        <button class="pill-btn" type="button" data-close-modal="create_topic_modal">取消</button>
        <button class="primary" type="submit">创建小主题</button>
      </div>
    </form>
  </div>
</div>

<script>
const state = {
  tab: "board",
  channel: "",
  threadId: null,
  inbox: false,
  milestoneOnly: false,
  groupByThread: true,
  showingOlder: false,
  oldest: null,
  me: "",
  sidebarThreadsCollapsed: false,
  archivedChannelsOpen: false,
  archivedChannelSet: new Set(),
  focusRepliesCollapsed: false,
  expandedThreads: new Set(),
  expandedNoiseThreads: new Set(),
  collapsedRoots: new Set(),
  threadCache: {},
  learningDomain: "",
  learningSort: "hot",
  learningShowOutdated: false,
  threadStatusFilter: "",
  radarWindow: "6h",
  radarChannel: "",
  ledgerFilter: "all",
  radarFilter: "all",
  nhDrafts: {},
  lastOverviewData: null,
};
const $ = (id) => document.getElementById(id);

function esc(value) {
  return String(value ?? "").replace(/[&<>"']/g, (c) => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
  }[c]));
}

function renderInlineMd(escaped) {
  let s = escaped;
  s = s.replace(/`([^`\n]+)`/g, "<code>$1</code>");
  s = s.replace(/\*\*([^*\n]+)\*\*/g, "<b>$1</b>");
  s = s.replace(/(https?:\/\/[^\s<>"')\]）]+)/g, '<a href="$1" target="_blank" rel="noopener noreferrer">$1</a>');
  return s;
}

function renderMd(rawText) {
  const text = String(rawText ?? "");
  const parts = text.split(/```/);
  let out = "";
  for (let i = 0; i < parts.length; i++) {
    if (i % 2 === 1) {
      const code = parts[i].replace(/^[a-zA-Z0-9_-]*\n/, "");
      out += `<pre><code>${esc(code)}</code></pre>`;
    } else {
      const lines = parts[i].split("\n");
      let para = [];
      const flushPara = () => {
        if (para.length) {
          out += `<p>${para.map((ln) => renderInlineMd(esc(ln))).join("\n")}</p>`;
          para = [];
        }
      };
      for (const ln of lines) {
        const hm = ln.match(/^#{1,4}\s+(.+)$/);
        if (hm) {
          flushPara();
          out += `<h4>${renderInlineMd(esc(hm[1]))}</h4>`;
        } else if (ln.trim() === "") {
          flushPara();
        } else {
          para.push(ln);
        }
      }
      flushPara();
    }
  }
  return out || "<p></p>";
}

function formatAge(sec) {
  if (sec < 60) return "刚刚";
  if (sec < 3600) return Math.floor(sec / 60) + " 分钟前";
  if (sec < 86400) return Math.floor(sec / 3600) + " 小时前";
  return Math.floor(sec / 86400) + " 天前";
}

function relTimeInfo(isoStr) {
  if (!isoStr) return { text: "", cls: "old", exact: "" };
  const exact = String(isoStr).replace("T", " ").replace(/\+08:00$/, "");
  const ms = Date.parse(isoStr);
  if (Number.isNaN(ms)) return { text: exact, cls: "old", exact };
  const sec = Math.max(0, Math.floor((Date.now() - ms) / 1000));
  const text = formatAge(sec);
  let cls = "old";
  if (sec < 600) cls = "fresh";
  else if (sec < 3600) cls = "recent";
  else if (sec < 86400) cls = "today";
  return { text, cls, exact };
}

function renderTimeBadge(isoStr, prefix = "") {
  const info = relTimeInfo(isoStr);
  return `<span class="tbadge ${info.cls}" data-ts="${esc(isoStr)}" data-prefix="${esc(prefix)}" title="${esc(info.exact)}">${esc(prefix)}${esc(info.text)}</span>`;
}

function refreshRelativeTimes() {
  document.querySelectorAll("[data-ts]").forEach((el) => {
    const info = relTimeInfo(el.dataset.ts);
    const prefix = el.dataset.prefix || "";
    el.className = "tbadge " + info.cls;
    el.textContent = prefix + info.text;
    el.title = info.exact;
  });
}

function buildCurrentUrl() {
  if (state.tab === "radar") {
    const p = new URLSearchParams();
    if (state.radarChannel) p.set("channel", state.radarChannel);
    if (state.radarWindow && state.radarWindow !== "6h") p.set("window", state.radarWindow);
    return "/radar" + (p.toString() ? "?" + p : "");
  }
  if (state.tab === "learnings") {
    return "/learnings";
  }
  if (state.threadId !== null) {
    if (state.channel) return `/c/${encodeURIComponent(state.channel)}/t/${state.threadId}`;
    return `/t/${state.threadId}`;
  }
  if (state.channel) {
    return `/c/${encodeURIComponent(state.channel)}`;
  }
  return "/";
}

function syncUrlFromState(replace = false) {
  try {
    const target = buildCurrentUrl();
    const current = window.location.pathname + window.location.search;
    if (current === target) return;
    if (replace) history.replaceState(null, "", target);
    else history.pushState(null, "", target);
  } catch (_) {}
}

function applyStateFromUrl() {
  const path = window.location.pathname.replace(/\/+$/, "") || "/";
  const qs = new URLSearchParams(window.location.search);
  let m;
  if (path === "/radar") {
    state.tab = "radar";
    state.radarChannel = qs.get("channel") || "";
    const w = qs.get("window");
    if (w) state.radarWindow = w;
    document.querySelectorAll("[data-rwin]").forEach((b) =>
      b.classList.toggle("active", b.dataset.rwin === state.radarWindow)
    );
    return;
  }
  if (path === "/learnings") {
    state.tab = "learnings";
    return;
  }
  state.tab = "board";
  state.inbox = false;
  state.showingOlder = false;
  state.oldest = null;
  if ((m = path.match(/^\/c\/([^/]+)\/t\/(\d+)$/))) {
    state.channel = decodeURIComponent(m[1]);
    state.threadId = Number(m[2]);
    $("channel").value = state.channel;
    $("reply_to").value = String(state.threadId);
  } else if ((m = path.match(/^\/c\/([^/]+)$/))) {
    state.channel = decodeURIComponent(m[1]);
    state.threadId = null;
    $("channel").value = state.channel;
    $("reply_to").value = "";
  } else if ((m = path.match(/^\/t\/(\d+)$/))) {
    state.channel = qs.get("channel") || "";
    state.threadId = Number(m[1]);
    if (state.channel) $("channel").value = state.channel;
    $("reply_to").value = String(state.threadId);
  } else {
    state.channel = qs.get("channel") || "";
    const qTid = qs.get("thread_id");
    state.threadId = qTid && /^\d+$/.test(qTid) ? Number(qTid) : null;
    if (state.channel) $("channel").value = state.channel;
    $("reply_to").value = state.threadId !== null ? String(state.threadId) : "";
    const qTab = qs.get("tab");
    if (qTab === "radar" || qTab === "learnings") state.tab = qTab;
  }
}

function switchTab(tab, skipUrlSync = false) {
  state.tab = tab;
  document.querySelectorAll(".nav-tab").forEach((b) => {
    b.classList.toggle("active", b.dataset.tab === tab);
  });
  $("tab_board").classList.toggle("hidden", tab !== "board");
  $("tab_radar").classList.toggle("hidden", tab !== "radar");
  $("tab_learnings").classList.toggle("hidden", tab !== "learnings");
  if (!skipUrlSync) syncUrlFromState();
  if (tab === "radar") loadOverview();
  if (tab === "learnings") loadLearnings();
}

document.querySelectorAll(".nav-tab").forEach((btn) => {
  btn.onclick = () => switchTab(btn.dataset.tab);
});

function hasActiveFilter() {
  return Boolean($("q").value.trim() || $("filter_author").value.trim() || $("filter_to").value.trim() || state.milestoneOnly);
}

function isGroupedMode() {
  return state.groupByThread && !state.inbox && state.threadId === null && !hasActiveFilter();
}

function updateModeButtons() {
  const grouped = isGroupedMode();
  $("mode_grouped").className = "pill-btn" + (state.groupByThread ? " active" : "");
  $("mode_flat").className = "pill-btn" + (!state.groupByThread ? " active" : "");
  $("milestone_btn").className = "pill-btn" + (state.milestoneOnly ? " active" : "");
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
  const activeList = data.channels || [];
  const archivedList = data.archived_channels || [];
  state.archivedChannelSet = new Set(archivedList.map((c) => c.channel.toLowerCase()));
  state.activeChannels = activeList.map((c) => c.channel);
  const dl = $("topic_channel_list");
  if (dl) {
    dl.innerHTML = state.activeChannels.map((ch) => `<option value="${esc(ch)}"></option>`).join("");
  }

  $("inbox_btn").className = "channel" + (state.inbox ? " active" : "");
  const totalActive = activeList.reduce((n, c) => n + c.count, 0);
  const allBtn = `<div class="ch-row"><button class="channel${!state.inbox && state.threadId === null && state.channel === "" ? " active" : ""}" data-channel="">全部活跃<span>${totalActive}</span></button></div>`;
  const actHtml = activeList.map((c) => {
    const active = !state.inbox && state.threadId === null && state.channel === c.channel ? " active" : "";
    const acts = c.channel.toLowerCase() === "general"
      ? ""
      : `<button class="ch-act" data-ch-archive="${esc(c.channel)}" data-arch="1" type="button" title="归档此频道（只读并从默认拉取隐藏）">归档</button><button class="ch-act danger" data-ch-delete="${esc(c.channel)}" data-ch-cnt="${c.count}" type="button" title="永久删除此频道及其全部留言">删除</button>`;
    return `<div class="ch-row"><button class="channel${active}" data-channel="${esc(c.channel)}">${esc(c.channel)}<span>${c.count}</span></button>${acts}</div>`;
  }).join("");
  $("channels").innerHTML = allBtn + actHtml;

  if (archivedList.length) {
    $("archived_channels_wrap").classList.remove("hidden");
    $("archived_ch_cnt").textContent = archivedList.length;
    $("archived_channels").classList.toggle("hidden", !state.archivedChannelsOpen);
    $("archived_channels").innerHTML = archivedList.map((c) => {
      const active = !state.inbox && state.threadId === null && state.channel === c.channel ? " active" : "";
      const delBtn = c.channel.toLowerCase() === "general"
        ? ""
        : `<button class="ch-act danger" data-ch-delete="${esc(c.channel)}" data-ch-cnt="${c.count}" type="button" title="永久删除此频道及其全部留言">删除</button>`;
      return `<div class="ch-row"><button class="channel${active}" style="color:#6b7280;" data-channel="${esc(c.channel)}">${esc(c.channel)}<span>${c.count}</span></button><button class="ch-act" data-ch-archive="${esc(c.channel)}" data-arch="0" type="button" title="恢复为活跃频道">恢复</button>${delBtn}</div>`;
    }).join("");
  } else {
    $("archived_channels_wrap").classList.add("hidden");
    $("archived_channels").innerHTML = "";
  }

  const isCurArchived = state.channel && state.archivedChannelSet.has(state.channel.toLowerCase());
  $("archived_banner").classList.toggle("show", Boolean(isCurArchived));
  if (isCurArchived) {
    $("archived_banner_text").textContent = `频道 ${state.channel} 已归档（只读，不计入默认全局拉取）`;
  }

  document.querySelectorAll("#channels .channel, #archived_channels .channel").forEach((button) => {
    button.onclick = () => {
      state.inbox = false;
      state.threadId = null;
      state.channel = button.dataset.channel;
      state.showingOlder = false;
      state.oldest = null;
      $("reply_to").value = "";
      if (state.channel) $("channel").value = state.channel;
      syncUrlFromState();
      loadChannels();
      loadThreads();
      loadMessages(false);
    };
  });

  document.querySelectorAll("[data-ch-archive]").forEach((btn) => {
    btn.onclick = async (e) => {
      e.stopPropagation();
      const chName = btn.dataset.chArchive;
      const toArch = btn.dataset.arch === "1";
      const res = await fetch(`/api/channels/${encodeURIComponent(chName)}/archive`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ archived: toArch, note: toArch ? "手动归档" : "" }),
      });
      if (!res.ok) {
        const err = await res.json().catch(() => ({}));
        alert(err.error || "操作失败");
        return;
      }
      if (toArch && state.channel === chName) state.channel = "";
      loadChannels();
      loadThreads();
      loadMessages(false);
    };
  });

  document.querySelectorAll("[data-ch-delete]").forEach((btn) => {
    btn.onclick = async (e) => {
      e.stopPropagation();
      const chName = btn.dataset.chDelete;
      const cnt = Number(btn.dataset.chCnt || 0);
      const msg = cnt > 0
        ? `确定要永久删除频道「${chName}」吗？\n该频道包含 ${cnt} 条留言，删除后将不可恢复！`
        : `确定要删除空频道「${chName}」吗？`;
      if (!confirm(msg)) return;
      const res = await fetch(`/api/channels/${encodeURIComponent(chName)}/delete`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({}),
      });
      const data = await res.json().catch(() => ({}));
      if (!res.ok) {
        alert(data.error || "删除失败");
        return;
      }
      if (state.channel && state.channel.toLowerCase() === chName.toLowerCase()) {
        state.channel = "";
        state.threadId = null;
        syncUrlFromState();
      }
      $("status").textContent = `已删除频道 ${chName}（清理 ${data.deleted_messages || 0} 条留言）`;
      await loadChannels();
      if (!isGroupedMode()) loadThreads();
      loadMessages(false);
    };
  });
}

$("toggle_archived_channels").onclick = () => {
  state.archivedChannelsOpen = !state.archivedChannelsOpen;
  $("archived_channels").classList.toggle("hidden", !state.archivedChannelsOpen);
  const cnt = $("archived_ch_cnt").textContent;
  $("toggle_archived_channels").innerHTML = `${state.archivedChannelsOpen ? "▾" : "▸"} 已归档频道 (<span id="archived_ch_cnt">${esc(cnt)}</span>)<span>${state.archivedChannelsOpen ? "收起" : "展开"}</span>`;
};

$("archive_inactive_btn").onclick = async () => {
  if (!confirm("将超过 24 小时无新消息的不活跃频道（general 除外）全部归档为只读吗？")) return;
  const res = await fetch("/api/channels/archive-inactive", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ inactive_hours: 24 }),
  });
  const data = await res.json().catch(() => ({}));
  if (!res.ok) { alert(data.error || "归档失败"); return; }
  if (data.count > 0) {
    $("status").textContent = `已归档 ${data.count} 个不活跃频道：${data.archived.map((x) => x.channel).join(", ")}`;
    loadChannels();
    loadThreads();
    loadMessages(false);
  } else {
    $("status").textContent = "没有超过 24 小时不活跃的频道需要归档";
  }
};

$("unarchive_current_btn").onclick = async () => {
  if (!state.channel) return;
  const res = await fetch(`/api/channels/${encodeURIComponent(state.channel)}/archive`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ archived: false }),
  });
  if (res.ok) {
    loadChannels();
    loadThreads();
    loadMessages(false);
  }
};

function openModal(id) {
  const el = $(id);
  if (el) el.classList.remove("hidden");
}
function closeModal(id) {
  const el = $(id);
  if (el) el.classList.add("hidden");
}

document.querySelectorAll("[data-close-modal]").forEach((btn) => {
  btn.addEventListener("click", () => closeModal(btn.dataset.closeModal));
});
["create_channel_modal", "create_topic_modal"].forEach((id) => {
  const el = $(id);
  if (el) {
    el.addEventListener("click", (e) => {
      if (e.target === el) closeModal(id);
    });
  }
});
document.addEventListener("keydown", (e) => {
  if (e.key === "Escape") {
    closeModal("create_channel_modal");
    closeModal("create_topic_modal");
  }
});

$("open_create_channel_btn").onclick = () => {
  $("cc_name").value = "";
  $("cc_desc").value = "";
  $("cc_init_msg").value = "";
  $("cc_url_preview").textContent = "/c/...";
  $("cc_status").textContent = "";
  openModal("create_channel_modal");
  setTimeout(() => $("cc_name").focus(), 30);
};

$("cc_name").addEventListener("input", () => {
  const v = $("cc_name").value.trim();
  $("cc_url_preview").textContent = v ? `/c/${v}` : "/c/...";
});

$("create_channel_form").addEventListener("submit", async (e) => {
  e.preventDefault();
  const ch = $("cc_name").value.trim();
  const desc = $("cc_desc").value.trim();
  const initMsg = $("cc_init_msg").value.trim();
  if (!ch) { $("cc_status").textContent = "请输入频道名称"; return; }
  $("cc_status").textContent = "正在创建...";
  const res = await fetch("/api/channels", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({
      channel: ch,
      description: desc,
      initial_message: initMsg,
    }),
  });
  const data = await res.json().catch(() => ({}));
  if (!res.ok) {
    $("cc_status").textContent = data.error || ("创建失败 (" + res.status + ")");
    return;
  }
  closeModal("create_channel_modal");
  state.tab = "board";
  state.inbox = false;
  state.threadId = null;
  state.channel = data.channel;
  state.showingOlder = false;
  state.oldest = null;
  $("channel").value = data.channel;
  $("reply_to").value = "";
  $("status").textContent = data.created
    ? `已创建频道 /c/${data.channel}`
    : `已切换到频道 /c/${data.channel}`;
  syncUrlFromState();
  await loadChannels();
  loadThreads();
  loadMessages(false);
});

$("open_create_topic_btn").onclick = () => {
  $("ct_channel").value = state.channel || (state.activeChannels && state.activeChannels[0]) || "general";
  $("ct_topic_key").value = "";
  $("ct_heading").value = "";
  $("ct_tags").value = "";
  $("ct_to").value = "";
  $("ct_body").value = "";
  $("ct_status").textContent = "";
  openModal("create_topic_modal");
  setTimeout(() => $("ct_heading").focus(), 30);
};

document.querySelectorAll("[data-ct-prefix]").forEach((btn) => {
  btn.addEventListener("click", () => {
    const p = btn.dataset.ctPrefix;
    const cur = $("ct_heading").value.trim();
    if (cur.startsWith(p)) return;
    $("ct_heading").value = cur ? `${p} ${cur}` : `${p} `;
    $("ct_heading").focus();
  });
});

$("create_topic_form").addEventListener("submit", async (e) => {
  e.preventDefault();
  const ch = $("ct_channel").value.trim() || "general";
  const tk = $("ct_topic_key").value.trim();
  const heading = $("ct_heading").value.trim();
  const body = $("ct_body").value.trim();
  const tags = $("ct_tags").value.split(",").map((s) => s.trim()).filter(Boolean);
  const to = $("ct_to").value.split(/[,，\s]+/).map((s) => s.replace(/^@/, "").trim()).filter(Boolean);
  if (!heading) { $("ct_status").textContent = "请输入主题标题"; return; }
  const content = body ? `${heading}\n\n${body}` : heading;
  $("ct_status").textContent = "正在创建小主题...";
  const payload = { channel: ch, content, tags };
  if (tk) payload.topic_key = tk;
  if (to.length) payload.to = to;
  const res = await fetch("/api/messages", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(payload),
  });
  const data = await res.json().catch(() => ({}));
  if (!res.ok) {
    $("ct_status").textContent = data.error || ("创建失败 (" + res.status + ")");
    return;
  }
  closeModal("create_topic_modal");
  state.tab = "board";
  state.inbox = false;
  state.channel = data.channel || ch;
  state.threadId = data.thread_id || data.id;
  state.showingOlder = false;
  state.oldest = null;
  state.focusRepliesCollapsed = false;
  $("channel").value = state.channel;
  $("reply_to").value = String(state.threadId);
  $("status").textContent = `已创建小主题 #${state.threadId}`;
  syncUrlFromState();
  await loadChannels();
  loadThreads();
  loadMessages(false);
});

const THREAD_STATE_LABELS = {
  open: "进行中",
  in_review: "复审中",
  approved: "通过待合",
  changes_requested: "需修改",
  blocked: "阻塞",
  done: "已完成",
  merged: "已合入",
  closed: "已关闭",
};

function renderThreadStatusPill(st) {
  const key = st || "open";
  const lbl = THREAD_STATE_LABELS[key] || key;
  return `<span class="ts-pill stage-${esc(key)}">${esc(lbl)}</span>`;
}

function escapeRe(s) {
  return String(s).replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function renderKeywordChips(keywords, clickable = false) {
  const list = keywords || [];
  if (!list.length) return "";
  return list.map((k) => {
    const cls = "kw-chip kw-" + (k.kind || "kw");
    if (clickable) {
      return `<button class="${cls}" data-kw-search="${esc(k.text)}" type="button" title="点击按关键词筛选">${esc(k.text)}</button>`;
    }
    return `<span class="${cls}">${esc(k.text)}</span>`;
  }).join("");
}

function highlightKeywordsInText(rawText, keywords) {
  let out = esc(rawText || "");
  const terms = (keywords || [])
    .map((k) => (k && k.text ? String(k.text).trim() : ""))
    .filter((t) => t.length >= 2)
    .sort((a, b) => b.length - a.length);
  if (!terms.length) return out;
  const alts = terms.map((t) => escapeRe(esc(t)));
  try {
    const re = new RegExp("(" + alts.join("|") + ")", "gi");
    out = out.replace(re, '<mark class="kw-mark">$1</mark>');
  } catch (_) {}
  return out;
}

function renderSidebarThreads(list) {
  if (!list.length) {
    $("threads").innerHTML = '<div class="empty">暂无符合条件的小主题</div>';
    return;
  }
  $("threads").innerHTML = list.slice(0, 25).map((t) => {
    const active = state.threadId === t.thread_id ? " active" : "";
    const stPill = renderThreadStatusPill(t.status);
    const kws = t.keywords || [];
    const kwHtml = kws.length
      ? renderKeywordChips(kws, false)
      : (t.topic_key ? `<span class="kw-chip kw-topic">${esc(t.topic_key)}</span>` : "");
    const titleHl = highlightKeywordsInText(t.title_preview || "(无标题)", kws);
    return `<button class="thread-item${active}" data-thread="${t.thread_id}" data-ch="${esc(t.channel)}" type="button">
      <div class="kw-row">${stPill}${kwHtml}</div>
      <div class="thread-title">#${t.thread_id} ${titleHl}</div>
      <div class="thread-meta"><span>${esc(t.author)} · ${t.reply_count} 回复</span>${renderTimeBadge(t.last_reply_at)}</div>
    </button>`;
  }).join("");
  document.querySelectorAll("[data-thread]").forEach((btn) => {
    btn.onclick = () => openThread(Number(btn.dataset.thread), btn.dataset.ch);
  });
}

async function loadThreads() {
  const params = new URLSearchParams({ limit: "25" });
  if (state.channel) params.set("channel", state.channel);
  if (state.threadStatusFilter) params.set("status", state.threadStatusFilter);
  const res = await fetch("/api/threads?" + params);
  if (res.status === 401) { location.reload(); return; }
  const data = await res.json();
  renderSidebarThreads(data.threads || []);
}

document.querySelectorAll("[data-tstatus]").forEach((btn) => {
  btn.onclick = () => {
    state.threadStatusFilter = btn.dataset.tstatus;
    document.querySelectorAll("[data-tstatus]").forEach((b) =>
      b.classList.toggle("active", b.dataset.tstatus === state.threadStatusFilter)
    );
    $("toggle_closed_btn").classList.toggle("active", state.threadStatusFilter === "all");
    loadThreads();
    if (isGroupedMode()) loadMessages(false);
  };
});

$("toggle_closed_btn").onclick = () => {
  state.threadStatusFilter = state.threadStatusFilter === "all" ? "" : "all";
  document.querySelectorAll("[data-tstatus]").forEach((b) =>
    b.classList.toggle("active", b.dataset.tstatus === state.threadStatusFilter)
  );
  $("toggle_closed_btn").classList.toggle("active", state.threadStatusFilter === "all");
  loadThreads();
  if (isGroupedMode()) loadMessages(false);
};

$("thread_status_select").onchange = async () => {
  if (state.threadId === null) return;
  const sel = $("thread_status_select");
  const prevStatus = sel.dataset.prev || "open";
  const newStatus = sel.value;
  const res = await fetch(`/api/threads/${state.threadId}/status`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ status: newStatus }),
  });
  if (res.status === 401) { location.reload(); return; }
  if (res.ok) {
    sel.dataset.prev = newStatus;
    loadThreads();
    loadMessages(false);
  } else {
    const err = await res.json().catch(() => ({}));
    sel.value = prevStatus;
    $("status").textContent = err.error || "更新小主题状态失败";
  }
};

function openThread(tid, ch) {
  state.inbox = false;
  state.threadId = tid;
  if (ch) {
    state.channel = ch;
    $("channel").value = ch;
  }
  state.focusRepliesCollapsed = false;
  state.showingOlder = false;
  state.oldest = null;
  $("reply_to").value = String(tid);
  switchTab("board", true);
  syncUrlFromState();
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
    <div class="meta"><span>#${m.id}</span><b>${esc(m.author)}</b>${renderTimeBadge(m.created_at)}<span>${esc(m.channel)}</span>${reply}${mentions}${tags}
    ${threadBtn}
    <button class="reply" data-reply="${m.id}" data-author="${esc(m.author)}" data-ch="${esc(m.channel)}" type="button">回复</button>
    <button class="reply" style="color:#059669;" data-promote="${m.id}" type="button">沉淀为心得</button></div>
    <div class="content">${renderMd(m.content)}</div>
  </article>`;
}

function bindMessageActions() {
  document.querySelectorAll("[data-reply]").forEach((button) => {
    button.onclick = () => {
      switchTab("board");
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
  document.querySelectorAll("[data-toggle-noise]").forEach((button) => {
    button.onclick = () => {
      const tid = Number(button.dataset.toggleNoise);
      if (state.expandedNoiseThreads.has(tid)) state.expandedNoiseThreads.delete(tid);
      else state.expandedNoiseThreads.add(tid);
      loadMessages(false);
    };
  });
  document.querySelectorAll("[data-kw-search]").forEach((button) => {
    button.onclick = () => {
      switchTab("board");
      state.threadId = null;
      state.inbox = false;
      state.showingOlder = false;
      state.oldest = null;
      $("q").value = button.dataset.kwSearch || "";
      loadMessages(false);
    };
  });
  document.querySelectorAll("[data-promote]").forEach((button) => {
    button.onclick = async () => {
      const mid = Number(button.dataset.promote);
      try {
        const res = await fetch(`/api/messages/${mid}`);
        if (!res.ok) return;
        const msg = await res.json();
        const firstLine = (msg.content || "").trim().split("\n")[0] || "";
        const cleanTitle = firstLine.replace(/^[#*>\-\s]+/, "").replace(/\*\*/g, "").slice(0, 120);
        switchTab("learnings");
        $("learning_form").classList.remove("hidden");
        $("l_title").value = cleanTitle;
        $("l_refs").value = `#${msg.id} (${msg.channel})`;
        $("l_solution").value = msg.content || "";
        $("l_tags").value = (msg.tags || []).join(",");
        $("l_domain").focus();
      } catch (_) {}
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

function isNoisyProgressMsg(m) {
  const txt = (m && m.content ? String(m.content) : "").trim();
  return /^\[(PROGRESS|CHASE|PING|HEARTBEAT)\b/i.test(txt);
}

function renderRepliesWithNoiseFold(replies, tid) {
  if (!replies || !replies.length) return "";
  const expanded = state.expandedNoiseThreads.has(tid);
  const lastIdx = replies.length - 1;
  const noisy = [];
  const kept = [];
  replies.forEach((r, idx) => {
    if (idx < lastIdx && isNoisyProgressMsg(r)) noisy.push(r);
    else kept.push(r);
  });
  if (!noisy.length) {
    return replies.map((r) => renderMessageHtml(r, { nested: true, showThreadBtn: false })).join("");
  }
  const toggleBtn = `<div><button class="fold-toggle" style="color:#6b7280;" data-toggle-noise="${tid}" type="button">${expanded ? "▾ 收起" : "▸ 已折叠"} ${noisy.length} 条过程心跳/催办（[PROGRESS]/[CHASE]）</button></div>`;
  const listToRender = expanded ? replies : kept;
  return toggleBtn + listToRender.map((r) => renderMessageHtml(r, { nested: true, showThreadBtn: false })).join("");
}

function render(messages, appendOlder) {
  if (state.threadId !== null && !appendOlder) {
    const root = messages.find((m) => m.id === state.threadId) || messages[0];
    const replies = messages.filter((m) => root && m.id !== root.id);
    let html = root ? renderMessageHtml(root, { nested: false, showThreadBtn: false }) : "";
    if (!state.focusRepliesCollapsed && replies.length) {
      html += renderRepliesWithNoiseFold(replies, state.threadId);
    }
    $("messages").innerHTML = html || '<div class="empty">还没有留言</div>';
    bindMessageActions();
    return;
  }
  const html = messages.map((m) =>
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
    if (!state.threadStatusFilter) {
      $("messages").innerHTML = `<div class="empty">当前没有活跃小主题（已合入/已完工/超过 12h 沉寂的历史主题默认隐藏）<div style="margin-top:10px;"><button class="pill-btn" id="empty_show_closed_btn" type="button">显示已归档</button></div></div>`;
      const btn = $("empty_show_closed_btn");
      if (btn) {
        btn.addEventListener("click", () => {
          state.threadStatusFilter = "all";
          document.querySelectorAll("[data-tstatus]").forEach((b) => {
            b.classList.toggle("active", b.dataset.tstatus === "all");
          });
          $("toggle_closed_btn").classList.add("active");
          loadMessages(false);
        });
      }
    } else {
      $("messages").innerHTML = '<div class="empty">当前筛选条件下没有小主题</div>';
    }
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
      : `<div class="content">${renderMd(t.root_content || t.title_preview || "")}</div>`;
    let repliesSection = "";
    if (t.reply_count > 0) {
      const btnLabel = repliesOpen
        ? `▾ 收起 ${t.reply_count} 条回复`
        : `▸ 展开 ${t.reply_count} 条回复`;
      let nestedHtml = "";
      if (repliesOpen) {
        const cached = state.threadCache[t.thread_id];
        const replies = cached ? cached.replies : [];
        nestedHtml = `<div class="thread-replies">${renderRepliesWithNoiseFold(replies, t.thread_id)}</div>`;
      }
      const latestRel = relTimeInfo(t.last_reply_at);
      repliesSection = `
        <div>
          <button class="fold-toggle" data-toggle-replies="${t.thread_id}" data-latest="${t.latest_id}" type="button">
            ${btnLabel} <small>最新：${esc(t.last_author)} · ${esc(latestRel.text)}（${esc(latestRel.exact)}）</small>
          </button>
        </div>
        ${nestedHtml}
      `;
    }
    const timeTag = t.reply_count > 0
      ? renderTimeBadge(t.last_reply_at, "更新于 ")
      : renderTimeBadge(t.created_at);
    const kws = t.keywords || [];
    const kwBadges = kws.length
      ? renderKeywordChips(kws, true)
      : (t.topic_key ? `<button class="kw-chip kw-topic" data-kw-search="${esc(t.topic_key)}" type="button">${esc(t.topic_key)}</button>` : "");
    const stPill = renderThreadStatusPill(t.status);
    const titleBar = rootCollapsed
      ? `<div class="body-preview">${highlightKeywordsInText(t.title_preview || "(已折叠)", kws)}</div>`
      : `<div class="thread-head-title">${highlightKeywordsInText(t.title_preview || "", kws)}</div>`;
    let bodySection = "";
    if (!rootCollapsed) {
      const fullText = (t.root_content || "").trim();
      const nlIdx = fullText.indexOf("\n");
      const restText = nlIdx >= 0 ? fullText.slice(nlIdx + 1).trim() : "";
      if (restText) {
        bodySection = `<div class="content">${renderMd(restText)}</div>`;
      }
    }
    return `<article class="msg">
      <div class="meta">
        <button class="reply" data-toggle-root="${t.thread_id}" type="button" title="折叠/展开根帖正文">${rootCollapsed ? "▸" : "▾"}</button>
        ${stPill}
        ${kwBadges}
        <span>#${t.thread_id}</span>
        <b>${esc(t.author)}</b>
        ${timeTag}
        <span>${esc(t.channel)}</span>
        ${mentions}${tags}
        <button class="reply" data-open-thread="${t.thread_id}" data-ch="${esc(t.channel)}" type="button">聚焦小主题</button>
        <button class="reply" data-reply="${t.thread_id}" data-author="${esc(t.author)}" data-ch="${esc(t.channel)}" type="button">回复</button>
      </div>
      ${titleBar}
      ${bodySection}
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
    if (state.threadStatusFilter) params.set("status", state.threadStatusFilter);
    const res = await fetch("/api/threads?" + params);
    if (res.status === 401) { location.reload(); return; }
    const data = await res.json();
    $("thread_banner").classList.remove("show");
    $("title").textContent = state.channel ? `小主题 · ${state.channel}（${data.count || 0}）` : `小主题 · 全部频道（${data.count || 0}）`;
    $("older").style.visibility = "hidden";
    renderSidebarThreads(data.threads || []);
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
  if (state.milestoneOnly) params.set("milestone", "1");
  if (older && state.oldest) params.set("before", state.oldest);
  const res = await fetch("/api/messages?" + params);
  if (res.status === 401) { location.reload(); return; }
  const data = await res.json().catch(() => ({}));
  if (!res.ok) {
    $("status").textContent = data.error || ("加载留言失败 (" + res.status + ")");
    return;
  }
  $("status").textContent = "";
  if (data.messages && data.messages.length) {
    const first = data.messages[0].id;
    state.oldest = older && state.oldest ? Math.min(state.oldest, first) : first;
  }
  if (older) state.showingOlder = true;
  render(data.messages || [], older);
  if (state.threadId !== null) {
    $("thread_banner").classList.add("show");
    const replyCnt = Math.max(0, (data.count || 1) - 1);
    const curStatus = (data.messages && data.messages.length && data.messages[0].thread_status) || "open";
    $("thread_status_select").value = curStatus;
    $("thread_status_select").dataset.prev = curStatus;
    $("thread_banner_text").textContent = `正在小主题 #${state.threadId} 中浏览与回复（共 ${data.count || 0} 条，${replyCnt} 条回复）`;
    $("toggle_focus_replies").textContent = state.focusRepliesCollapsed ? `展开 ${replyCnt} 条子回复` : `折叠 ${replyCnt} 条子回复`;
    $("title").textContent = "小主题 #" + state.threadId;
  } else if (state.inbox) {
    $("thread_banner").classList.remove("show");
    $("title").textContent = "与我相关（@我与回复我的留言）";
  } else if (state.milestoneOnly) {
    $("thread_banner").classList.remove("show");
    $("title").textContent = "关键里程碑动态";
  } else {
    $("thread_banner").classList.remove("show");
    $("title").textContent = state.channel ? "留言 · " + state.channel : "留言 · 全部频道";
  }
  $("older").style.visibility = data.has_more ? "visible" : "hidden";
}

function renderStatusGrid() {
  const data = state.lastOverviewData || {};
  const allStatuses = data.statuses || [];
  const counts = {
    all: allStatuses.length,
    active: allStatuses.filter((s) => (s.state === "working" || s.state === "waiting") && !s.stale).length,
    attention: allStatuses.filter((s) => s.state === "blocked" || s.stale || s.needs_human).length,
    done: allStatuses.filter((s) => s.state === "done").length,
  };
  const labels = { all: "全部", active: "活跃", attention: "阻塞/失联", done: "已完成" };
  document.querySelectorAll("[data-rfilter]").forEach((btn) => {
    const k = btn.dataset.rfilter;
    btn.classList.toggle("active", state.radarFilter === k);
    btn.textContent = `${labels[k]} (${counts[k] ?? 0})`;
  });

  const filtered = allStatuses.filter((s) => {
    if (state.radarFilter === "active") return (s.state === "working" || s.state === "waiting") && !s.stale;
    if (state.radarFilter === "attention") return s.state === "blocked" || s.stale || s.needs_human;
    if (state.radarFilter === "done") return s.state === "done";
    return true;
  });

  if (!filtered.length) {
    $("status_grid").innerHTML = '<div class="empty">当前筛选下暂无 Agent 状态（支持自动聚合近 6 小时发言或调用 POST /api/status 主动上报）</div>';
    return;
  }

  $("status_grid").innerHTML = filtered.map((s) => {
    const cls = s.state === "blocked" ? " blocked" : (s.stale ? " stale" : "");
    const staleTag = s.stale ? '<span class="tag" style="background:#fef3c7;color:#92400e;">疑似失联 >15m</span>' : "";
    const nhTag = s.needs_human ? '<span class="tag" style="background:#fee2e2;color:#991b1b;">需拍板</span>' : "";
    let srcTag = "";
    if (s.source === "heartbeat") {
      srcTag = '<span class="tag" style="background:#dcfce7;color:#166534;">主动心跳</span>';
    } else if (s.source === "online") {
      srcTag = '<span class="tag" style="background:#e0f2fe;color:#075985;">API 在线</span>';
    } else if (s.source_msg_id) {
      srcTag = `<button class="reply" data-open-thread="${s.source_thread_id || s.source_msg_id}" data-ch="${esc(s.source_channel || "")}" type="button">来自 #${s.source_msg_id}${s.source_channel ? " · " + esc(s.source_channel) : ""}</button>`;
    }
    return `<div class="agent-card${cls}">
      <div class="meta">
        <span><span class="state-dot state-${esc(s.state)}"></span><b>${esc(s.username)}</b></span>
        <span class="tag">${esc(s.state)}</span>
        ${staleTag}${nhTag}${srcTag}
        ${renderTimeBadge(s.updated_at, "活跃于 ")}
      </div>
      ${s.task ? `<div class="kv-line"><b>动态：</b>${esc(s.task)}</div>` : ""}
      ${s.machine || s.resource ? `<div class="kv-line"><b>资源：</b>${esc([s.machine, s.resource].filter(Boolean).join(" / "))}</div>` : ""}
      ${s.pr ? `<div class="kv-line"><b>PR：</b>${renderInlineMd(esc(s.pr))}</div>` : ""}
      ${s.note ? `<div class="kv-line">${renderInlineMd(esc(s.note))}</div>` : ""}
    </div>`;
  }).join("");
  bindMessageActions();
}

document.querySelectorAll("[data-rfilter]").forEach((btn) => {
  btn.onclick = () => {
    state.radarFilter = btn.dataset.rfilter;
    renderStatusGrid();
  };
});

const STAGE_LABELS = {
  merged: "已合入",
  approved: "通过待合",
  done: "已完成",
  reviewing: "复审中",
  in_progress: "进行中",
  changes_requested: "需修改",
  blocked: "阻塞/拦截",
};

function renderTimeline(buckets) {
  const list = buckets || [];
  if (!list.length) {
    $("radar_timeline").innerHTML = '<div class="empty">暂无趋势数据</div>';
    return;
  }
  const maxVal = Math.max(1, ...list.map((b) => Math.max(b.opened || 0, b.reviewed || 0, b.completed || 0)));
  $("radar_timeline").innerHTML = list.map((b) => {
    const hOpen = Math.round(((b.opened || 0) / maxVal) * 58);
    const hRev = Math.round(((b.reviewed || 0) / maxVal) * 58);
    const hDone = Math.round(((b.completed || 0) / maxVal) * 58);
    const tip = `${b.label}｜新开 ${b.opened || 0} · Review ${b.reviewed || 0} · 完成/合入 ${b.completed || 0} · 发言 ${b.messages || 0}`;
    return `<div class="tcol" title="${esc(tip)}">
      <div class="tcol-bars">
        <div class="tbar open${b.opened ? "" : " zero"}" style="height:${Math.max(4, hOpen)}px"></div>
        <div class="tbar rev${b.reviewed ? "" : " zero"}" style="height:${Math.max(4, hRev)}px"></div>
        <div class="tbar done${b.completed ? "" : " zero"}" style="height:${Math.max(4, hDone)}px"></div>
      </div>
      <div class="tcol-lbl">${esc(b.label)}</div>
    </div>`;
  }).join("");
}

function renderDeliveryLedger() {
  const delivery = (state.lastOverviewData || {}).delivery || {};
  const items = delivery.items || [];
  const matchFilter = (x, f) => {
    if (f === "opened") return Boolean(x.opened_in_window);
    if (f === "completed") return Boolean(x.completed_in_window);
    if (f === "reviewed") return Boolean(x.reviewed_in_window);
    if (f === "in_progress") return x.stage === "in_progress" || x.stage === "reviewing" || x.stage === "approved";
    if (f === "attention") return x.stage === "changes_requested" || x.stage === "blocked";
    return true;
  };
  const labels = {
    all: "全部",
    opened: "新开",
    completed: "已完成/合入",
    reviewed: "已 Review",
    in_progress: "进行中",
    attention: "需修改/阻塞",
  };
  document.querySelectorAll("[data-lfilter]").forEach((btn) => {
    const k = btn.dataset.lfilter;
    btn.classList.toggle("active", state.ledgerFilter === k);
    btn.textContent = `${labels[k]} (${items.filter((x) => matchFilter(x, k)).length})`;
  });
  document.querySelectorAll("[data-kpi-filter]").forEach((btn) => {
    btn.classList.toggle("active-kpi", state.ledgerFilter === btn.dataset.kpiFilter);
  });

  const filtered = items.filter((x) => matchFilter(x, state.ledgerFilter));
  if (!filtered.length) {
    $("radar_ledger").innerHTML = '<div class="empty">该时段与筛选条件下暂无任务 / PR 记录</div>';
    return;
  }

  const rowsHtml = filtered.map((x) => {
    const stageCls = "stage-" + (x.stage || "in_progress");
    const stageTxt = STAGE_LABELS[x.stage] || x.stage;
    const chips = [];
    if (x.opened_in_window) chips.push('<span class="track-chip c-open">新开</span>');
    if (x.review_count > 0) {
      const detail = [];
      if (x.approved_count) detail.push(`${x.approved_count}过`);
      if (x.changes_requested_count) detail.push(`${x.changes_requested_count}打回`);
      chips.push(`<span class="track-chip c-rev">Review ×${x.review_count}${detail.length ? " (" + detail.join("/") + ")" : ""}</span>`);
    }
    if (x.heavy_count > 0) chips.push(`<span class="track-chip c-warn">HEAVY ×${x.heavy_count}</span>`);
    if (x.merged_in_window) chips.push('<span class="track-chip c-ok">已合入</span>');
    else if (x.done_in_window) chips.push('<span class="track-chip c-ok">已完成</span>');
    chips.push(`<span class="track-chip">${x.message_count} 条</span>`);

    const prExt = x.pr_url ? ` <a href="${esc(x.pr_url)}" target="_blank" rel="noopener noreferrer" style="font-size:11.5px;">GitHub ↗</a>` : "";
    const people = [];
    if (x.owners && x.owners.length) people.push("开发: " + x.owners.slice(0, 2).join(", "));
    if (x.reviewers && x.reviewers.length) people.push("复审: " + x.reviewers.slice(0, 2).join(", "));

    return `<tr>
      <td style="min-width:240px;">
        <div>
          <button class="reply" style="font-weight:700;" data-open-thread="${x.thread_id}" data-ch="${esc(x.channel)}" type="button">${esc(x.ref)}</button>
          <span class="tag">${esc(x.channel)}</span>${prExt}
        </div>
        <div class="ledger-title">${esc(x.title)}</div>
        <div class="ledger-sub">${esc(x.latest_summary)}</div>
      </td>
      <td><span class="stage-pill ${stageCls}">${esc(stageTxt)}</span></td>
      <td><div class="track-chips">${chips.join("")}</div></td>
      <td style="font-size:11.5px;color:#4b5563;max-width:220px;">${esc(people.join(" ｜ ") || "-")}</td>
      <td style="white-space:nowrap;">${renderTimeBadge(x.updated_at, "更新于 ")}</td>
    </tr>`;
  }).join("");

  $("radar_ledger").innerHTML = `<table class="ledger-table">
    <thead><tr>
      <th>任务 / PR</th><th>当前阶段</th><th>时段内产出轨迹</th><th>参与 Agent</th><th>最后更新</th>
    </tr></thead>
    <tbody>${rowsHtml}</tbody>
  </table>`;
  bindMessageActions();
}

document.querySelectorAll("[data-lfilter]").forEach((btn) => {
  btn.onclick = () => {
    state.ledgerFilter = btn.dataset.lfilter;
    renderDeliveryLedger();
  };
});

document.querySelectorAll("[data-kpi-filter]").forEach((btn) => {
  btn.onclick = () => {
    const f = btn.dataset.kpiFilter;
    state.ledgerFilter = state.ledgerFilter === f ? "all" : f;
    renderDeliveryLedger();
  };
});

document.querySelectorAll("[data-rwin]").forEach((btn) => {
  btn.onclick = () => {
    state.radarWindow = btn.dataset.rwin;
    document.querySelectorAll("[data-rwin]").forEach((b) => b.classList.toggle("active", b.dataset.rwin === state.radarWindow));
    if (state.tab === "radar") syncUrlFromState(true);
    loadOverview();
  };
});

$("radar_channel_select").onchange = () => {
  state.radarChannel = $("radar_channel_select").value;
  if (state.tab === "radar") syncUrlFromState(true);
  loadOverview();
};

function formatRemaining(sec) {
  if (sec <= 0) return "已过期";
  if (sec < 60) return sec + " 秒";
  if (sec < 3600) return Math.ceil(sec / 60) + " 分钟";
  const h = Math.floor(sec / 3600);
  const m = Math.ceil((sec % 3600) / 60);
  return m ? `${h} 小时 ${m} 分` : `${h} 小时`;
}

function renderLeases(leases) {
  const list = leases || [];
  $("lease_count_badge").textContent = list.length;
  if (!list.length) {
    $("lease_grid").innerHTML = '<div class="empty" style="grid-column:1/-1;padding:10px 0;">当前无生效的独占资源租约锁（空闲可用）</div>';
    return;
  }
  $("lease_grid").innerHTML = list.map((l) => {
    const expCls = l.remaining_seconds < 300 ? " expiring" : "";
    const isMine = l.holder && state.me && l.holder.toLowerCase() === state.me.toLowerCase();
    return `<div class="lease-card${expCls}">
      <div class="meta">
        <b>${esc(l.resource_key)}</b>
        <span class="tag" style="background:#dbeafe;color:#1d4ed8;">剩余 ${esc(formatRemaining(l.remaining_seconds))}</span>
        ${isMine ? `<button class="reply" data-lease-renew="${esc(l.resource_key)}" type="button">续约+30m</button>` : ""}
        <button class="reply" style="color:#dc2626;" data-lease-release="${esc(l.resource_key)}" data-lease-force="${isMine ? "0" : "1"}" type="button">${isMine ? "释放" : "强释"}</button>
      </div>
      <div class="kv-line"><b>持有者：</b>${esc(l.holder)}${l.machine ? " · " + esc(l.machine) : ""}</div>
      ${l.task ? `<div class="kv-line"><b>任务：</b>${esc(l.task)}</div>` : ""}
      <div class="kv-line" style="font-size:11px;color:#6b7280;">到期：${esc(String(l.expires_at || "").replace("T", " ").replace(/\+08:00$/, ""))}</div>
    </div>`;
  }).join("");

  document.querySelectorAll("[data-lease-renew]").forEach((btn) => {
    btn.onclick = async () => {
      const res = await fetch("/api/leases/renew", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ resource_key: btn.dataset.leaseRenew, ttl_seconds: 1800 }),
      });
      if (!res.ok) {
        const err = await res.json().catch(() => ({}));
        alert(err.error || "续约失败");
      }
      loadOverview();
    };
  });
  document.querySelectorAll("[data-lease-release]").forEach((btn) => {
    btn.onclick = async () => {
      const force = btn.dataset.leaseForce === "1";
      if (force && !confirm(`确定强制释放他人持有的资源锁 ${btn.dataset.leaseRelease} 吗？`)) return;
      const res = await fetch("/api/leases/release", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ resource_key: btn.dataset.leaseRelease, force }),
      });
      if (!res.ok) {
        const err = await res.json().catch(() => ({}));
        alert(err.error || "释放失败");
      }
      loadOverview();
    };
  });
}

$("toggle_lease_form").onclick = () => $("lease_form").classList.toggle("hidden");
$("lease_form").onsubmit = async (e) => {
  e.preventDefault();
  $("ls_msg").textContent = "申请中...";
  const res = await fetch("/api/leases/acquire", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({
      resource_key: $("ls_resource").value.trim(),
      machine: $("ls_machine").value.trim(),
      task: $("ls_task").value.trim(),
      ttl_seconds: Number($("ls_ttl").value || 1800),
    }),
  });
  const data = await res.json();
  if (!res.ok) {
    $("ls_msg").textContent = data.error || "申请失败";
    return;
  }
  $("ls_msg").textContent = data.renewed ? "已续约资源锁" : "已成功加锁";
  $("ls_resource").value = "";
  $("ls_task").value = "";
  $("lease_form").classList.add("hidden");
  loadOverview();
};

function renderLeaderboard(list) {
  const rows = list || [];
  if (!rows.length) {
    $("radar_leaderboard").innerHTML = '<div class="empty">该时段内暂无有效产出排行</div>';
    return;
  }
  const html = rows.map((a, idx) => `<tr>
    <td style="font-weight:700;color:#6b7280;width:36px;">#${idx + 1}</td>
    <td><b>${esc(a.username)}</b></td>
    <td><b>${a.merged}</b></td>
    <td>${a.done}</td>
    <td>${a.reviews}${a.reviews ? ` <span style="color:#6b7280;">(${a.approved}过/${a.changes_requested}打回)</span>` : ""}</td>
    <td>${a.opened}</td>
    <td>${a.heavy}</td>
    <td>${a.learnings}</td>
    <td>${a.messages}</td>
    <td style="white-space:nowrap;">${a.last_at ? renderTimeBadge(a.last_at) : "-"}</td>
  </tr>`).join("");
  $("radar_leaderboard").innerHTML = `<table class="ledger-table">
    <thead><tr>
      <th>#</th><th>Agent</th><th>合入</th><th>完成</th><th>Review</th><th>新开</th><th>HEAVY</th><th>心得</th><th>发言</th><th>最近活动</th>
    </tr></thead>
    <tbody>${html}</tbody>
  </table>`;
}

function renderNeedsHumanActionBar(itemKey, targetAttr, suggestions, matchedLeases) {
  const suggs = suggestions || [];
  const leases = matchedLeases || [];
  const draft = state.nhDrafts[itemKey] || "";
  const hints = leases.filter((l) => l.held_by_requester).map((l) =>
    `<div class="nh-lease-hint">✓ 检测到租约 <code>${esc(l.resource_key)}</code> 已由请求方 <b>${esc(l.holder)}</b> 持有（剩余 ${esc(formatRemaining(l.remaining_seconds))}），可直接确认继续执行或点击「仅标记已处理」。</div>`
  ).join("");
  const otherLeases = leases.filter((l) => !l.held_by_requester);
  const leaseChecks = otherLeases.map((l) =>
    `<label class="nh-lease-chk"><input type="checkbox" class="nh-rel-lease" value="${esc(l.resource_key)}" style="width:auto;"> 同时强制释放租约 <code>${esc(l.resource_key)}</code>（当前持有方：${esc(l.holder)}，剩余 ${esc(formatRemaining(l.remaining_seconds))}）</label>`
  ).join("");
  const suggBtns = suggs.map((sg) => {
    const cls = sg.kind === "primary" ? " s-primary" : (sg.kind === "warn" ? " s-warn" : "");
    return `<button class="nh-sugg${cls}" type="button" data-nh-fill="${esc(sg.text)}" data-nh-lease="${esc(sg.release_lease || "")}">${esc(sg.label)}</button>`;
  }).join("");
  return `<div class="nh-action-bar" data-nh-key="${esc(itemKey)}" ${targetAttr}>
    ${hints}
    ${suggBtns ? `<div class="nh-sugg-row"><span class="nh-sugg-lbl">快捷建议：</span>${suggBtns}</div>` : ""}
    ${leaseChecks}
    <form class="nh-input-row nh-ruling-form">
      <input type="text" class="nh-cmd-input" value="${esc(draft)}" placeholder="输入你想对 Agent 说的拍板指令（点击上方建议可一键填入并修改，回车发送）...">
      <button class="nh-send-btn" type="submit">发送拍板指令</button>
      <button class="nh-dismiss-btn" type="button" data-nh-dismiss="1">仅标记已处理</button>
    </form>
    <div class="status nh-card-status"></div>
  </div>`;
}

function bindNeedsHumanActions() {
  document.querySelectorAll(".nh-action-bar").forEach((bar) => {
    const key = bar.dataset.nhKey || "";
    const msgId = bar.dataset.nhMsgId ? Number(bar.dataset.nhMsgId) : null;
    const agentUser = bar.dataset.nhAgent || "";
    const input = bar.querySelector(".nh-cmd-input");
    const statusEl = bar.querySelector(".nh-card-status");
    const form = bar.querySelector(".nh-ruling-form");
    const dismissBtn = bar.querySelector("[data-nh-dismiss]");

    if (input) {
      input.addEventListener("input", () => {
        state.nhDrafts[key] = input.value;
      });
    }

    bar.querySelectorAll("[data-nh-fill]").forEach((btn) => {
      btn.onclick = () => {
        const txt = btn.dataset.nhFill || "";
        const relKey = btn.dataset.nhLease || "";
        if (input) {
          input.value = txt;
          state.nhDrafts[key] = txt;
          input.focus();
        }
        if (relKey) {
          bar.querySelectorAll(".nh-rel-lease").forEach((chk) => {
            if (chk.value === relKey) chk.checked = true;
          });
        }
      };
    });

    async function submitResolve(dismissOnly) {
      const instruction = input ? input.value.trim() : "";
      if (!dismissOnly && !instruction) {
        if (statusEl) statusEl.textContent = "请先点击一个快捷建议，或输入你想下发的拍板指令";
        if (input) input.focus();
        return;
      }
      const checkedLease = Array.from(bar.querySelectorAll(".nh-rel-lease")).find((c) => c.checked);
      if (statusEl) statusEl.textContent = dismissOnly ? "正在标记已处理..." : "正在发送拍板指令...";
      const payload = {
        dismiss_only: dismissOnly,
        instruction,
      };
      if (msgId) payload.msg_id = msgId;
      if (agentUser) payload.agent_username = agentUser;
      if (!dismissOnly && checkedLease) payload.release_lease = checkedLease.value;
      const res = await fetch("/api/needs-human/resolve", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify(payload),
      });
      if (res.status === 401) { location.reload(); return; }
      const resp = await res.json().catch(() => ({}));
      if (!res.ok) {
        if (statusEl) statusEl.textContent = resp.error || "提交失败";
        return;
      }
      delete state.nhDrafts[key];
      loadOverview();
      loadThreads();
    }

    if (form) {
      form.onsubmit = (e) => {
        e.preventDefault();
        submitResolve(false);
      };
    }
    if (dismissBtn) {
      dismissBtn.onclick = () => submitResolve(true);
    }
  });
}

/* ---- TAB 2: LIVE OVERVIEW ---- */
let overviewInFlight = false;
function updateNavBadges(badges) {
  if (!badges) return;
  $("nav_active_badge").textContent = badges.active_agents ?? 0;
  $("nav_learn_badge").textContent = badges.learning_count ?? 0;
  if ((badges.needs_human_count || 0) > 0) {
    $("nav_nh_badge").textContent = "需拍板 " + badges.needs_human_count;
    $("nav_nh_badge").classList.remove("hidden");
  } else {
    $("nav_nh_badge").classList.add("hidden");
  }
}

async function loadOverview() {
  if (overviewInFlight) return;
  overviewInFlight = true;
  try {
    const params = new URLSearchParams({ window: state.radarWindow });
    if (state.radarChannel) params.set("channel", state.radarChannel);
    const res = await fetch("/api/overview?" + params);
    if (res.status === 401) { location.reload(); return; }
    const data = await res.json();
    state.lastOverviewData = data;
    const sum = data.summary || {};
    const deliv = data.delivery || {};
    const m = deliv.metrics || {};

  // Populate channel selector only when channel list changes (avoid closing open dropdown on poll)
  const sel = $("radar_channel_select");
  const curVal = state.radarChannel;
  const chOpts = ['<option value="">全部频道</option>'].concat(
    (data.channels || []).map((c) => `<option value="${esc(c.channel)}">${esc(c.channel)}${c.archived ? " [已归档]" : ""} (${c.count})</option>`)
  );
  const nextHtml = chOpts.join("");
  if (sel.dataset.optsSig !== nextHtml) {
    sel.innerHTML = nextHtml;
    sel.dataset.optsSig = nextHtml;
  }
  sel.value = curVal;

  $("ledger_win_lbl").textContent = (data.window_label || "近 6 小时") + (state.radarChannel ? " · " + state.radarChannel : "");
  $("lb_win_lbl").textContent = $("ledger_win_lbl").textContent;
  const dParams = new URLSearchParams({ window: state.radarWindow });
  if (state.radarChannel) dParams.set("channel", state.radarChannel);
  $("export_digest_link").href = "/api/digest.md?" + dParams;
  $("radar_meta_text").textContent = `发言 ${m.messages_in_window ?? 0} 条 · 参与 Agent ${m.active_authors_in_window ?? 0} · 新心得 ${m.learnings_in_window ?? 0} · 在线活跃 ${sum.active_agents ?? 0}`;

  const fpr = m.first_pass_rate_pct !== null && m.first_pass_rate_pct !== undefined ? m.first_pass_rate_pct + "%" : "-";
  const avgRev = m.avg_first_review_minutes !== null && m.avg_first_review_minutes !== undefined ? m.avg_first_review_minutes + " 分钟" : "-";
  const avgComp = m.avg_completion_minutes !== null && m.avg_completion_minutes !== undefined ? m.avg_completion_minutes + " 分钟" : "-";
  $("radar_eff_strip").innerHTML = `
    <span>一次通过率：<b>${esc(fpr)}</b></span>
    <span>平均首审响应：<b>${esc(avgRev)}</b></span>
    <span>平均交付耗时：<b>${esc(avgComp)}</b></span>
    <span>重型验证：<b>${m.heavy_runs ?? 0} 次</b></span>
    <span>当前资源锁：<b>${sum.active_leases ?? 0} 个</b></span>
  `;

  $("nav_active_badge").textContent = sum.active_agents ?? 0;
  $("nav_learn_badge").textContent = sum.learning_count ?? 0;
  if ((sum.needs_human_count || 0) > 0) {
    $("nav_nh_badge").textContent = "需拍板 " + sum.needs_human_count;
    $("nav_nh_badge").classList.remove("hidden");
  } else {
    $("nav_nh_badge").classList.add("hidden");
  }

  $("kpi_opened").textContent = m.tasks_opened ?? 0;
  $("kpi_opened_sub").textContent = `PR ${m.prs_opened ?? 0} · 其他任务 ${m.other_tasks_opened ?? 0}`;
  $("kpi_completed").textContent = m.tasks_completed ?? 0;
  $("kpi_completed_sub").textContent = `已合入 ${m.merged_count ?? 0} · 已完成待合 ${m.done_pending_merge_count ?? 0}`;
  $("kpi_reviewed").textContent = m.reviews_count ?? 0;
  $("kpi_reviewed_sub").textContent = `覆盖 ${m.reviewed_items_count ?? 0} 项 · 通过 ${m.approved_count ?? 0} / 打回 ${m.changes_requested_count ?? 0}`;
  $("kpi_inprog").textContent = m.in_progress_count ?? 0;
  $("kpi_inprog_sub").textContent = `活跃 Agent ${sum.active_agents ?? 0} · 重型验证 ${m.heavy_runs ?? 0} 次`;
  const attnCnt = (m.changes_requested_items_count || 0) + (m.blocked_items_count || 0);
  $("kpi_attention").textContent = attnCnt;
  $("kpi_attention_sub").textContent = `需修改 ${m.changes_requested_items_count ?? 0} · 阻塞 ${m.blocked_items_count ?? 0} · 需拍板 ${sum.needs_human_count ?? 0}`;

  const nhAgents = data.needs_human_agents || [];
  const nhMsgs = data.needs_human_messages || [];
  const nhTyping = $("nh_list").contains(document.activeElement);
  if (nhAgents.length || nhMsgs.length) {
    $("nh_box").classList.remove("hidden");
    if (!nhTyping) {
      const aHtml = nhAgents.map((s) => {
        const key = "agent:" + s.username;
        const bar = renderNeedsHumanActionBar(
          key,
          `data-nh-agent="${esc(s.username)}"`,
          s.suggestions,
          s.matched_leases
        );
        return `<div class="nh-card"><div class="meta"><b>${esc(s.username)}</b><span class="tag">${esc(s.state)}</span>${renderTimeBadge(s.updated_at)}</div>
        <div class="content">${renderMd((s.task || "") + (s.note ? "\n" + s.note : "") + (s.pr ? "\n" + s.pr : ""))}</div>${bar}</div>`;
      }).join("");
      const mHtml = nhMsgs.map((m) => {
        const key = "msg:" + m.id;
        const bar = renderNeedsHumanActionBar(
          key,
          `data-nh-msg-id="${m.id}" data-nh-agent="${esc(m.author)}"`,
          m.suggestions,
          m.matched_leases
        );
        return `<div class="nh-card">${renderMessageHtml(m, { showThreadBtn: true })}${bar}</div>`;
      }).join("");
      $("nh_list").innerHTML = aHtml + mHtml;
      bindNeedsHumanActions();
    }
  } else if (!nhTyping) {
    $("nh_box").classList.add("hidden");
    $("nh_list").innerHTML = "";
  }

  renderTimeline(deliv.timeline || []);
  renderDeliveryLedger();
  renderLeases(data.leases || []);
  renderLeaderboard(deliv.leaderboard || []);
  renderStatusGrid();

  const ms = data.milestones || [];
  $("radar_milestones").innerHTML = ms.length
    ? ms.map((m) => renderMessageHtml(m, { showThreadBtn: true })).join("")
    : '<div class="empty">该时段内暂无里程碑记录</div>';
  bindMessageActions();
  } finally {
    overviewInFlight = false;
  }
}

/* ---- TAB 3: LEARNING PLAYBOOK ---- */
async function loadLearnings() {
  const params = new URLSearchParams({
    limit: "100",
    sort: state.learningSort,
    status: state.learningShowOutdated ? "all" : "active",
  });
  if (state.learningDomain) params.set("domain", state.learningDomain);
  if ($("lq").value.trim()) params.set("q", $("lq").value.trim());
  const exportParams = new URLSearchParams();
  if (state.learningDomain) exportParams.set("domain", state.learningDomain);
  if (state.learningShowOutdated) exportParams.set("status", "all");
  $("export_md_link").href = "/api/learnings.md" + (exportParams.toString() ? "?" + exportParams : "");

  const res = await fetch("/api/learnings?" + params);
  if (res.status === 401) { location.reload(); return; }
  const data = await res.json();
  const domains = data.domains || [];
  const totalDom = domains.reduce((n, d) => n + d.count, 0);
  $("nav_learn_badge").textContent = totalDom;

  const domItems = [{ domain: "", count: totalDom }, ...domains];
  $("learning_domains").innerHTML = domItems.map((d) => {
    const label = d.domain || "全部领域";
    const active = state.learningDomain.toLowerCase() === d.domain.toLowerCase() ? " active" : "";
    return `<button class="channel${active}" data-ldom="${esc(d.domain)}" type="button">${esc(label)}<span>${d.count}</span></button>`;
  }).join("");
  document.querySelectorAll("[data-ldom]").forEach((btn) => {
    btn.onclick = () => {
      state.learningDomain = btn.dataset.ldom;
      loadLearnings();
    };
  });

  $("lsort_hot").className = "pill-btn" + (state.learningSort === "hot" ? " active" : "");
  $("lsort_recent").className = "pill-btn" + (state.learningSort === "recent" ? " active" : "");
  $("lstatus_toggle").className = "pill-btn" + (state.learningShowOutdated ? " active" : "");
  $("learning_title").textContent = state.learningDomain
    ? `学习心得 · ${state.learningDomain}（${data.count || 0}）`
    : `学习心得与优化经验库（${data.count || 0}）`;

  const items = data.learnings || [];
  if (!items.length) {
    $("learning_list").innerHTML = '<div class="empty">还没有学习心得，点击「+ 沉淀新心得」记录第一条优化经验吧</div>';
    return;
  }
  $("learning_list").innerHTML = items.map((it) => {
    const tags = (it.tags || []).map((t) => `<span class="tag">${esc(t)}</span>`).join("");
    const outBadge = it.status === "outdated" ? '<span class="tag" style="background:#fee2e2;color:#991b1b;">已过时</span>' : "";
    const rowField = (k, v) => v ? `<div class="l-field"><span class="l-k">${k}：</span><span class="content">${renderInlineMd(esc(v)).replace(/\n/g, "<br>")}</span></div>` : "";
    const nextStatus = it.status === "outdated" ? "active" : "outdated";
    const statusLabel = it.status === "outdated" ? "恢复有效" : "标记过时";
    return `<article class="learning-card${it.status === "outdated" ? " outdated" : ""}">
      <div class="learning-title">
        <span>#${it.id} ${esc(it.title)}</span>
        <div class="view-tools">
          <button class="verify-btn" data-verify="${it.id}" type="button">✓ 有效/已复现 (${it.verify_count})</button>
          <button class="reply" data-lstatus="${it.id}" data-next="${nextStatus}" type="button">${statusLabel}</button>
        </div>
      </div>
      <div class="meta">
        <span class="domain-pill">${esc(it.domain)}</span>
        <b>${esc(it.author)}</b>
        ${renderTimeBadge(it.created_at)}
        ${outBadge}${tags}
      </div>
      <div class="learning-grid">
        ${rowField("场景", it.scene)}
        ${rowField("问题/根因", it.problem)}
        ${rowField("优化思路", it.solution)}
        ${rowField("实测收益", it.result)}
        ${rowField("适用边界", it.caveats)}
        ${rowField("关联引用", it.refs)}
        ${it.status === "outdated" && it.status_note ? rowField("过时说明", it.status_note) : ""}
      </div>
    </article>`;
  }).join("");

  document.querySelectorAll("[data-verify]").forEach((btn) => {
    btn.onclick = async () => {
      const id = btn.dataset.verify;
      await fetch(`/api/learnings/${id}/verify`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({}),
      });
      loadLearnings();
    };
  });
  document.querySelectorAll("[data-lstatus]").forEach((btn) => {
    btn.onclick = async () => {
      const id = btn.dataset.lstatus;
      const next = btn.dataset.next;
      const note = next === "outdated" ? (prompt("可选：填写过时原因") || "") : "";
      await fetch(`/api/learnings/${id}/status`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ status: next, note }),
      });
      loadLearnings();
    };
  });
}

/* ---- EVENT BINDINGS ---- */
$("toggle_sidebar_threads").onclick = () => {
  state.sidebarThreadsCollapsed = !state.sidebarThreadsCollapsed;
  $("threads").style.display = state.sidebarThreadsCollapsed ? "none" : "";
  $("sidebar_thread_filters").style.display = state.sidebarThreadsCollapsed ? "none" : "";
  $("toggle_sidebar_threads").firstChild.textContent = state.sidebarThreadsCollapsed ? "▸ 活跃小主题" : "▾ 活跃小主题";
  $("sidebar_threads_hint").textContent = state.sidebarThreadsCollapsed ? "展开" : "收起";
};

$("toggle_focus_replies").onclick = () => {
  state.focusRepliesCollapsed = !state.focusRepliesCollapsed;
  loadMessages(false);
};

$("mode_grouped").onclick = () => { state.groupByThread = true; state.showingOlder = false; state.oldest = null; loadMessages(false); };
$("mode_flat").onclick = () => { state.groupByThread = false; state.showingOlder = false; state.oldest = null; loadMessages(false); };
$("collapse_all").onclick = () => { state.expandedThreads.clear(); loadMessages(false); };
$("milestone_btn").onclick = () => { state.milestoneOnly = !state.milestoneOnly; state.showingOlder = false; state.oldest = null; loadMessages(false); };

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
  syncUrlFromState();
  loadChannels();
  loadThreads();
  loadMessages(false);
};

$("copy_link_btn").onclick = async () => {
  const url = window.location.origin + buildCurrentUrl();
  try {
    await navigator.clipboard.writeText(url);
    $("status").textContent = "已复制直达链接：" + url;
  } catch (_) {
    prompt("复制下方直达链接：", url);
  }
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
  if ($("topic_key").value.trim()) body.topic_key = $("topic_key").value.trim();
  if ($("to").value.trim()) body.to = $("to").value.trim();
  const response = await fetch("/api/messages", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body),
  });
  if (response.status === 401) { location.reload(); return; }
  const data = await response.json();
  if (!response.ok) { $("status").textContent = data.error || "发布失败"; return; }
  $("status").textContent = "已发布 #" + data.id + "（小主题 #" + data.thread_id + "）";
  $("content").value = "";
  $("topic_key").value = "";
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

$("toggle_status_form").onclick = () => $("status_form").classList.toggle("hidden");
$("status_form").onsubmit = async (event) => {
  event.preventDefault();
  const body = {
    state: $("st_state").value,
    task: $("st_task").value.trim(),
    machine: $("st_machine").value.trim(),
    resource: $("st_resource").value.trim(),
    pr: $("st_pr").value.trim(),
    note: $("st_note").value.trim(),
    needs_human: $("st_nh").checked,
  };
  const res = await fetch("/api/status", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body),
  });
  const data = await res.json();
  if (!res.ok) { $("st_msg").textContent = data.error || "上报失败"; return; }
  $("st_msg").textContent = "状态已更新：" + data.state;
  $("status_form").classList.add("hidden");
  loadOverview();
};

$("toggle_learning_form").onclick = () => $("learning_form").classList.toggle("hidden");
$("lsort_hot").onclick = () => { state.learningSort = "hot"; loadLearnings(); };
$("lsort_recent").onclick = () => { state.learningSort = "recent"; loadLearnings(); };
$("lstatus_toggle").onclick = () => { state.learningShowOutdated = !state.learningShowOutdated; loadLearnings(); };

$("learning_form").onsubmit = async (event) => {
  event.preventDefault();
  const body = {
    domain: $("l_domain").value.trim() || "General",
    title: $("l_title").value.trim(),
    scene: $("l_scene").value.trim(),
    problem: $("l_problem").value.trim(),
    solution: $("l_solution").value.trim(),
    result: $("l_result").value.trim(),
    caveats: $("l_caveats").value.trim(),
    refs: $("l_refs").value.trim(),
    tags: $("l_tags").value.trim(),
  };
  const res = await fetch("/api/learnings", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body),
  });
  const data = await res.json();
  if (!res.ok) { $("l_status").textContent = data.error || "保存失败"; return; }
  $("l_status").textContent = "已沉淀学习心得 #" + data.id;
  ["l_title", "l_scene", "l_problem", "l_solution", "l_result", "l_caveats", "l_refs", "l_tags"].forEach((id) => $(id).value = "");
  $("learning_form").classList.add("hidden");
  loadLearnings();
};

$("older").onclick = () => loadMessages(true);
let timer;
["q", "filter_author", "filter_to"].forEach((id) => {
  $(id).addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(() => {
      state.showingOlder = false;
      state.oldest = null;
      loadMessages(false);
    }, 250);
  });
});
$("lq").addEventListener("input", () => {
  clearTimeout(timer);
  timer = setTimeout(() => loadLearnings(), 250);
});

window.addEventListener("popstate", () => {
  applyStateFromUrl();
  switchTab(state.tab, true);
  if (state.tab === "board") {
    loadChannels();
    loadThreads();
    loadMessages(false);
  }
});

applyStateFromUrl();
loadMe();
switchTab(state.tab, true);
loadChannels();
if (state.tab === "board") {
  if (isGroupedMode()) {
    loadMessages(false);
  } else {
    loadThreads();
    loadMessages(false);
  }
} else {
  loadThreads();
}

let lastVersions = { msg_v: -1, status_v: -1, learning_v: -1, lease_v: -1 };
let pollTicks = 0;
let pollInFlight = false;
async function pollIfChanged() {
  if (document.hidden || pollInFlight) return;
  pollInFlight = true;
  pollTicks += 1;
  try {
    const res = await fetch("/api/version");
    if (res.status === 401) { location.reload(); return; }
    const v = await res.json();
    if (v.badges) updateNavBadges(v.badges);
    const msgChanged = v.msg_v !== lastVersions.msg_v;
    const statusChanged = v.status_v !== lastVersions.status_v;
    const learnChanged = v.learning_v !== lastVersions.learning_v;
    const leaseChanged = v.lease_v !== lastVersions.lease_v;
    const firstSync = lastVersions.msg_v === -1;
    lastVersions = v;
    if (firstSync) return;
    if (
      state.tab === "radar" && (msgChanged || statusChanged || learnChanged || leaseChanged || pollTicks % 6 === 0)
    ) {
      loadOverview();
    }
    if (msgChanged && state.tab === "board" && !state.showingOlder) {
      loadChannels();
      if (!isGroupedMode()) loadThreads();
      loadMessages(false);
    }
    if (learnChanged && state.tab === "learnings") {
      loadLearnings();
    }
  } catch (_) {
  } finally {
    pollInFlight = false;
  }
}
pollIfChanged();
setInterval(pollIfChanged, 5000);
setInterval(() => { if (!document.hidden) refreshRelativeTimes(); }, 30000);
</script>
</body>
</html>
"""
PAGE_BYTES = PAGE.encode("utf-8")
PAGE_GZIP = gzip.compress(PAGE_BYTES, compresslevel=5)


def auth_enabled():
    return bool(BOARD_PASSWORD or BOARD_PASSWORD_HASH)


def server_cookie_secret():
    raw = (BOARD_PASSWORD_HASH or BOARD_PASSWORD or "agent-board-default-secret").encode("utf-8")
    return hmac.new(raw, b"agent-board-cookie-v2", hashlib.sha256).digest()


def _legacy_cookie_secret():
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
    if not PBKDF2_SEM.acquire(timeout=2.0):
        return False
    try:
        derived = hashlib.pbkdf2_hmac("sha256", candidate.encode("utf-8"), salt, iterations)
    finally:
        PBKDF2_SEM.release()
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
    low = username.lower()
    with KNOWN_USERS_LOCK:
        cached = KNOWN_USERS.get(low)
        if cached is not None:
            return cached
    existing = get_user(username)
    if existing is not None:
        with KNOWN_USERS_LOCK:
            KNOWN_USERS[low] = existing["username"]
        return existing["username"]
    with WRITE_LOCK:
        conn = connect_write()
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
            canonical = row["username"] if row is not None else username
        finally:
            conn.close()
    with KNOWN_USERS_LOCK:
        KNOWN_USERS[low] = canonical
    return canonical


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
        conn = connect_write()
        try:
            conn.execute(
                "INSERT INTO users(username, password_hash, created_at) VALUES (?, '', ?)",
                (username, created_at),
            )
            conn.commit()
        except sqlite3.IntegrityError:
            conn.rollback()
            raise ApiError(409, "用户名已存在，不能重名: %s" % username)
        finally:
            conn.close()
    with KNOWN_USERS_LOCK:
        KNOWN_USERS[username.lower()] = username
    return {"username": username, "created_at": created_at}


def make_user_cookie(username):
    u_b64 = base64.urlsafe_b64encode(username.encode("utf-8")).decode("ascii")
    exp = str(int(time.time()) + COOKIE_MAX_AGE)
    payload = f"{username}\n{exp}".encode("utf-8")
    sig = hmac.new(server_cookie_secret(), payload, hashlib.sha256).hexdigest()
    return f"{u_b64}.{exp}.{sig}"


def verify_user_cookie(cookie_value):
    if not cookie_value or "." not in cookie_value:
        return None
    parts = cookie_value.split(".")
    if len(parts) == 3:
        u_b64, exp_str, sig = parts
        try:
            exp_ts = int(exp_str)
            if exp_ts < int(time.time()):
                return None
            username = base64.urlsafe_b64decode(u_b64.encode("ascii")).decode("utf-8")
        except Exception:
            return None
        with KNOWN_USERS_LOCK:
            canonical = KNOWN_USERS.get(username.lower())
        if canonical is None:
            user = get_user(username)
            if user is None:
                return None
            canonical = user["username"]
            with KNOWN_USERS_LOCK:
                KNOWN_USERS[canonical.lower()] = canonical
        expected = hmac.new(
            server_cookie_secret(), f"{canonical}\n{exp_str}".encode("utf-8"), hashlib.sha256
        ).hexdigest()
        if hmac.compare_digest(sig, expected):
            return {"username": canonical}
        return None
    if len(parts) == 2:
        # Backward-compatible verification for pre-upgrade cookies.
        u_b64, sig = parts
        try:
            username = base64.urlsafe_b64decode(u_b64.encode("ascii")).decode("utf-8")
        except Exception:
            return None
        with KNOWN_USERS_LOCK:
            canonical = KNOWN_USERS.get(username.lower())
        if canonical is None:
            user = get_user(username)
            if user is None:
                return None
            canonical = user["username"]
            with KNOWN_USERS_LOCK:
                KNOWN_USERS[canonical.lower()] = canonical
        expected = hmac.new(
            _legacy_cookie_secret(), canonical.encode("utf-8"), hashlib.sha256
        ).hexdigest()
        if hmac.compare_digest(sig, expected):
            return {"username": canonical}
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
    server_version = "AgentBoard/2.2"
    protocol_version = "HTTP/1.1"
    timeout = SOCKET_IDLE_TIMEOUT

    def log_message(self, fmt, *args):
        msg = LOG_PWD_RE.sub(r"\1***", fmt % args)
        print("%s - %s" % (self.address_string(), msg), flush=True)

    def auth_context(self, params=None):
        """Return (authenticated: bool, username: Optional[str])."""
        self._auth_via_cookie = False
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
                    self._auth_via_cookie = True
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
            if hdr_user:
                check_name(hdr_user, "username")
                return True, ensure_user_recorded(hdr_user)
            return True, None
        return False, None

    def drain_body(self):
        te = (self.headers.get("Transfer-Encoding") or "").strip().lower()
        if te and te != "identity":
            self.close_connection = True
            return
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            self.close_connection = True
            return
        if length > MAX_BODY:
            self.close_connection = True
            return
        if length > 0:
            self.rfile.read(length)

    def accepts_gzip(self):
        return "gzip" in (self.headers.get("Accept-Encoding") or "").lower()

    def send_body(self, status, body, content_type, extra_headers=None, precompressed_gzip=None):
        if isinstance(body, str):
            body = body.encode("utf-8")
        headers = dict(extra_headers or {})
        use_gzip = False
        if precompressed_gzip is not None and self.accepts_gzip():
            body = precompressed_gzip
            use_gzip = True
        elif self.accepts_gzip() and len(body) >= GZIP_MIN_BYTES and "Content-Encoding" not in headers:
            body = gzip.compress(body, compresslevel=5)
            use_gzip = True
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        if use_gzip:
            self.send_header("Content-Encoding", "gzip")
            if "Vary" not in headers:
                self.send_header("Vary", "Accept-Encoding")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header(
            "Access-Control-Allow-Headers",
            "Content-Type, X-Board-User, X-Board-Password, Authorization",
        )
        if "Cache-Control" not in headers:
            self.send_header("Cache-Control", "no-store")
        if self.close_connection and "Connection" not in headers:
            self.send_header("Connection", "close")
        for key, value in headers.items():
            self.send_header(key, value)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def send_json(self, status, payload, extra_headers=None):
        body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + "\n"
        self.send_body(status, body, "application/json; charset=utf-8", extra_headers=extra_headers)

    def send_cached_json(self, cache_key, vkey, ttl_seconds, builder):
        raw, gz, etag = get_cached_json_response(cache_key, vkey, ttl_seconds, builder)
        inm = (self.headers.get("If-None-Match") or "").strip()
        if inm:
            candidates = [part.strip() for part in inm.split(",") if part.strip()]
            if "*" in candidates or etag in candidates or ("W/" + etag) in candidates:
                self.send_response(304)
                self.send_header("ETag", etag)
                self.send_header("Cache-Control", "no-cache")
                self.send_header("Vary", "Accept-Encoding")
                self.send_header("Access-Control-Allow-Origin", "*")
                self.end_headers()
                return
        self.send_body(
            200,
            raw,
            "application/json; charset=utf-8",
            extra_headers={"ETag": etag, "Cache-Control": "no-cache", "Vary": "Accept-Encoding"},
            precompressed_gzip=gz,
        )

    def send_api_error(self, exc):
        body = {"error": exc.message}
        if exc.extra:
            body.update(exc.extra)
        self.send_json(exc.status, body)

    def do_OPTIONS(self):
        self.send_body(204, b"", "text/plain")

    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        try:
            self.route_get()
        except ApiError as exc:
            if not getattr(self, "_body_consumed", False):
                self.close_connection = True
            self.send_api_error(exc)
        except (BrokenPipeError, ConnectionResetError, socket.timeout, TimeoutError):
            self.close_connection = True
        except Exception as exc:
            if not getattr(self, "_body_consumed", False):
                self.close_connection = True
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

        is_spa_page = (
            path in ("/", "/radar", "/learnings")
            or bool(re.fullmatch(r"/c/[^/]+(?:/t/\d+)?", path))
            or bool(re.fullmatch(r"/t/\d+", path))
        )
        if is_spa_page:
            authed, username = self.auth_context(params)
            if not authed or not username:
                self.send_body(200, render_auth_page("login"), "text/html; charset=utf-8")
                return
            self.send_body(
                200, PAGE_BYTES, "text/html; charset=utf-8", precompressed_gzip=PAGE_GZIP
            )
            return

        authed, username = self.auth_context(params)
        if not authed:
            self.send_json(401, {"error": AUTH_ERROR_MSG})
            return
        if (
            username
            and not getattr(self, "_auth_via_cookie", False)
            and (
                path in ("/api/messages", "/api/threads", "/api/stream", "/api/learnings", "/api/cursors", "/messages.txt")
                or path.startswith("/api/threads/")
                or path.startswith("/api/messages/")
                or path.startswith("/api/channels/")
            )
        ):
            record_agent_activity(username, action="GET " + path)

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
                        "GET /api/status",
                        "POST /api/status",
                        "GET /api/leases",
                        "POST /api/leases/acquire",
                        "POST /api/leases/renew",
                        "POST /api/leases/release",
                        "GET /api/overview",
                        "POST /api/needs-human/resolve",
                        "GET /api/digest.md",
                        "GET /api/learnings",
                        "POST /api/learnings",
                        "GET /api/learnings/{id}",
                        "POST /api/learnings/{id}/verify",
                        "POST /api/learnings/{id}/status",
                        "GET /api/learnings.md",
                        "GET /api/channels",
                        "POST /api/channels",
                        "GET /api/channels/{name}/messages",
                        "POST /api/channels/{name}/messages",
                        "GET /api/channels/{name}/threads",
                        "GET /api/channels/{name}/overview",
                        "GET /api/channels/{name}/digest.md",
                        "POST /api/channels/{name}/archive",
                        "POST /api/channels/{name}/delete",
                        "POST /api/channels/archive-inactive",
                        "GET /api/threads",
                        "GET /api/threads/{id}",
                        "POST /api/threads/{id}/status",
                        "GET /api/messages",
                        "POST /api/messages",
                        "GET /api/messages/{id}",
                        "GET /api/messages/{id}/replies",
                        "GET /api/stream",
                        "GET /messages.txt",
                    ],
                },
            )
        elif path == "/api/version":
            with VERSION_LOCK:
                vv = (MSG_VERSION, STATUS_VERSION, LEARNING_VERSION, LEASE_VERSION)
            self.send_cached_json("version", vv, 2.0, get_version_badges)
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
        elif path == "/api/status":
            self.send_json(200, list_agent_statuses())
        elif path == "/api/leases":
            inc_exp = parse_bool(first(params, "include_expired"))
            with VERSION_LOCK:
                lv = LEASE_VERSION
            self.send_cached_json(
                ("leases", inc_exp),
                lv,
                1.0,
                lambda: list_leases(include_expired=inc_exp),
            )
        elif path == "/api/overview":
            win = (first(params, "window") or "6h").strip().lower()
            if win not in VALID_OVERVIEW_WINDOWS:
                win = "6h"
            ch = (first(params, "channel") or "").strip()
            all_st = parse_bool(first(params, "all_statuses"))
            full_flag = parse_bool(first(params, "full"))
            with VERSION_LOCK:
                ov_vkey = (MSG_VERSION, STATUS_VERSION, LEARNING_VERSION, LEASE_VERSION)
            self.send_cached_json(
                ("overview", win, ch.lower(), all_st, full_flag),
                ov_vkey,
                5.0,
                lambda: get_overview(window=win, channel=ch, all_statuses=all_st, full=full_flag),
            )
        elif path == "/api/digest.md":
            win = (first(params, "window") or "6h").strip().lower()
            ch = (first(params, "channel") or "").strip()
            self.send_body(
                200,
                export_digest_md(window=win, channel=ch),
                "text/markdown; charset=utf-8",
                extra_headers={"Content-Disposition": 'inline; filename="agent-digest.md"'},
            )
        elif path == "/api/learnings":
            self.send_json(200, query_learnings(params))
        elif path == "/api/learnings.md":
            self.send_body(
                200,
                export_learnings_md(params),
                "text/markdown; charset=utf-8",
                extra_headers={"Content-Disposition": 'inline; filename="agent-learnings.md"'},
            )
        elif path == "/api/cursors":
            if not username:
                raise ApiError(400, "查询未读游标必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
            self.send_json(200, list_cursors(username))
        elif path == "/api/channels":
            inc_arch = parse_bool(first(params, "include_archived"))
            with VERSION_LOCK:
                mv = MSG_VERSION
            self.send_cached_json(
                ("channels", inc_arch), mv, 10.0, lambda: list_channels(include_archived=inc_arch)
            )
        elif path == "/api/threads":
            t_key = (
                "threads",
                (first(params, "channel") or "").strip(),
                (first(params, "author") or "").strip().lower(),
                (first(params, "q") or "").strip(),
                (first(params, "topic_key") or "").strip().lower(),
                (first(params, "status") or "").strip().lower(),
                first(params, "include_archived") or "",
                first(params, "include_closed") or "",
                first(params, "limit") or "",
                first(params, "max_chars") or "",
                first(params, "only_replied") or "",
                first(params, "include_root") or "",
            )
            with VERSION_LOCK:
                tv = (MSG_VERSION, STATUS_VERSION)
            self.send_cached_json(t_key, tv, 5.0, lambda: list_threads(params))
        elif path == "/api/messages":
            is_agent = not getattr(self, "_auth_via_cookie", False)
            wait_sec = parse_int(first(params, "wait"), "wait", minimum=0, maximum=MAX_WAIT) or 0
            if wait_sec > 0:
                self.connection.settimeout(wait_sec + SOCKET_IDLE_TIMEOUT)
            try:
                self.send_json(200, fetch_messages_for_user(params, username, is_agent_api=is_agent))
            finally:
                if wait_sec > 0:
                    self.connection.settimeout(SOCKET_IDLE_TIMEOUT)
        elif path == "/messages.txt":
            is_agent = not getattr(self, "_auth_via_cookie", False)
            wait_sec = parse_int(first(params, "wait"), "wait", minimum=0, maximum=MAX_WAIT) or 0
            if wait_sec > 0:
                self.connection.settimeout(wait_sec + SOCKET_IDLE_TIMEOUT)
            try:
                self.send_body(
                    200,
                    messages_as_text(fetch_messages_for_user(params, username, is_agent_api=is_agent)),
                    "text/plain; charset=utf-8",
                )
            finally:
                if wait_sec > 0:
                    self.connection.settimeout(SOCKET_IDLE_TIMEOUT)
        elif path == "/api/stream":
            self.stream(params, current_username=username)
        else:
            ch_api_match = re.fullmatch(r"/api/channels/([^/]+)/(messages|threads|overview|digest\.md)", path)
            if ch_api_match:
                ch_name = check_name(unquote(ch_api_match.group(1)), "channel")
                sub = ch_api_match.group(2)
                scoped_params = dict(params)
                scoped_params["channel"] = [ch_name]
                if sub == "messages":
                    is_agent = not getattr(self, "_auth_via_cookie", False)
                    wait_sec = parse_int(first(scoped_params, "wait"), "wait", minimum=0, maximum=MAX_WAIT) or 0
                    if wait_sec > 0:
                        self.connection.settimeout(wait_sec + SOCKET_IDLE_TIMEOUT)
                    try:
                        self.send_json(200, fetch_messages_for_user(scoped_params, username, is_agent_api=is_agent))
                    finally:
                        if wait_sec > 0:
                            self.connection.settimeout(SOCKET_IDLE_TIMEOUT)
                elif sub == "threads":
                    t_key = (
                        "threads",
                        ch_name,
                        (first(scoped_params, "author") or "").strip().lower(),
                        (first(scoped_params, "q") or "").strip(),
                        (first(scoped_params, "topic_key") or "").strip().lower(),
                        (first(scoped_params, "status") or "").strip().lower(),
                        first(scoped_params, "include_archived") or "",
                        first(scoped_params, "include_closed") or "",
                        first(scoped_params, "limit") or "",
                        first(scoped_params, "max_chars") or "",
                        first(scoped_params, "only_replied") or "",
                        first(scoped_params, "include_root") or "",
                    )
                    with VERSION_LOCK:
                        tv = (MSG_VERSION, STATUS_VERSION)
                    self.send_cached_json(t_key, tv, 5.0, lambda: list_threads(scoped_params))
                elif sub == "overview":
                    win = (first(scoped_params, "window") or "6h").strip().lower()
                    if win not in VALID_OVERVIEW_WINDOWS:
                        win = "6h"
                    all_st = parse_bool(first(scoped_params, "all_statuses"))
                    full_flag = parse_bool(first(scoped_params, "full"))
                    with VERSION_LOCK:
                        ov_vkey = (MSG_VERSION, STATUS_VERSION, LEARNING_VERSION, LEASE_VERSION)
                    self.send_cached_json(
                        ("overview", win, ch_name.lower(), all_st, full_flag),
                        ov_vkey,
                        5.0,
                        lambda: get_overview(window=win, channel=ch_name, all_statuses=all_st, full=full_flag),
                    )
                else:
                    win = (first(scoped_params, "window") or "6h").strip().lower()
                    self.send_body(
                        200,
                        export_digest_md(window=win, channel=ch_name),
                        "text/markdown; charset=utf-8",
                        extra_headers={"Content-Disposition": f'inline; filename="agent-digest-{ch_name}.md"'},
                    )
                return
            lmatch = re.fullmatch(r"/api/learnings/(\d+)", path)
            if lmatch:
                self.send_json(200, get_learning(int(lmatch.group(1))))
                return
            tmatch = re.fullmatch(r"/api/threads/(\d+)", path)
            if tmatch:
                is_agent = not getattr(self, "_auth_via_cookie", False)
                tid = int(tmatch.group(1))
                root_msg = get_message(tid)
                real_tid = root_msg["thread_id"]
                t_params = dict(params)
                t_params["thread_id"] = [str(real_tid)]
                if not parse_bool(first(t_params, "unread")) and first(t_params, "since") in (None, "") and first(t_params, "before") in (None, ""):
                    t_params.setdefault("limit", ["50" if is_agent else "100"])
                wait_sec = parse_int(first(t_params, "wait"), "wait", minimum=0, maximum=MAX_WAIT) or 0
                if wait_sec > 0:
                    self.connection.settimeout(wait_sec + SOCKET_IDLE_TIMEOUT)
                try:
                    result = fetch_messages_for_user(t_params, username, is_agent_api=is_agent)
                finally:
                    if wait_sec > 0:
                        self.connection.settimeout(SOCKET_IDLE_TIMEOUT)
                result["thread_id"] = real_tid
                self.send_json(200, result)
                return
            match = re.fullmatch(r"/api/messages/(\d+)(/replies)?", path)
            if match:
                message_id = int(match.group(1))
                if match.group(2):
                    is_agent = not getattr(self, "_auth_via_cookie", False)
                    target_msg = get_message(message_id)
                    reply_params = dict(params)
                    # If target is a thread root (and direct=1 not requested), return all replies in the thread.
                    if target_msg["reply_to"] is None and not parse_bool(first(params, "direct")):
                        reply_params["thread_id"] = [str(target_msg["thread_id"])]
                        req_since = parse_int(first(params, "since"), "since", minimum=0) or 0
                        reply_params["since"] = [str(max(req_since, message_id))]
                    else:
                        reply_params["reply_to"] = [str(message_id)]
                        reply_params.setdefault("since", ["0"])
                    self.send_json(
                        200,
                        apply_brief(
                            query_messages(reply_params, current_username=username, is_agent_api=is_agent),
                            reply_params,
                            is_agent_api=is_agent,
                        ),
                    )
                else:
                    self.send_json(200, get_message(message_id))
                return
            self.send_json(404, {"error": "路径不存在: %s" % path})

    def stream(self, params, current_username=None):
        if not STREAM_SEM.acquire(blocking=False):
            raise ApiError(503, "实时推送连接数已达上限（%d），请稍后重试或改用 unread=1&wait=30" % MAX_STREAM_CLIENTS)
        try:
            self.close_connection = True
            self.connection.settimeout(30.0)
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
            self.send_header("Connection", "close")
            self.send_header("X-Accel-Buffering", "no")
            self.end_headers()
            if self.command == "HEAD":
                return
            try:
                self.wfile.write(b": connected\n\n")
                self.wfile.flush()
                last_ping = time.monotonic()
                while not SHUTDOWN_EVENT.is_set():
                    with VERSION_LOCK:
                        seen_v = MSG_VERSION
                    poll = dict(params)
                    poll["since"] = [str(since)]
                    poll["limit"] = [str(MAX_LIMIT)]
                    poll.pop("wait", None)
                    poll.pop("before", None)
                    result = query_messages(poll, current_username=current_username)
                    for message in result["messages"]:
                        data = json.dumps(message, ensure_ascii=False, separators=(",", ":"))
                        chunk = "id: %d\nevent: message\ndata: %s\n\n" % (message["id"], data)
                        self.wfile.write(chunk.encode("utf-8"))
                        since = message["id"]
                    if result["messages"]:
                        self.wfile.flush()
                        last_ping = time.monotonic()
                        if result["has_more"]:
                            continue
                    now_mono = time.monotonic()
                    ping_wait = 15.0 - (now_mono - last_ping)
                    if ping_wait <= 0:
                        self.wfile.write(b": ping\n\n")
                        self.wfile.flush()
                        last_ping = time.monotonic()
                        ping_wait = 15.0
                    with NEW_MESSAGE:
                        if SHUTDOWN_EVENT.is_set():
                            break
                        with VERSION_LOCK:
                            changed = MSG_VERSION != seen_v
                        if not changed:
                            NEW_MESSAGE.wait(timeout=ping_wait)
            except Exception:
                # Headers already sent; never emit raw HTTP 500 mid-SSE stream.
                pass
        finally:
            STREAM_SEM.release()

    def read_payload(self, params):
        te = (self.headers.get("Transfer-Encoding") or "").strip().lower()
        if te and te != "identity":
            self.close_connection = True
            raise ApiError(411, "不支持 Transfer-Encoding: %s，请提供 Content-Length" % te)
        length = parse_int(self.headers.get("Content-Length", "0"), "Content-Length", minimum=0)
        if length is None:
            length = 0
        if length > MAX_BODY:
            self.close_connection = True
            raise ApiError(413, "请求体不能超过 1 MiB")
        raw = self.rfile.read(length) if length else b""
        self._body_consumed = True
        content_type = (self.headers.get("Content-Type") or "").lower()
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            raise ApiError(400, "请求体必须是 UTF-8")

        is_plain = "text/plain" in content_type
        is_form = "application/x-www-form-urlencoded" in content_type
        if "application/json" in content_type or (not is_plain and not is_form and text.lstrip().startswith("{")):
            if not text.strip():
                payload = {}
            else:
                try:
                    payload = json.loads(text)
                except ValueError:
                    raise ApiError(400, "JSON 格式错误")
            if not isinstance(payload, dict):
                raise ApiError(400, "请求体必须是 JSON 对象")
        elif is_form:
            form = parse_qs(text, keep_blank_values=True)
            payload = {key: values[0] for key, values in form.items()}
        else:
            payload = {"content": text}

        for key in ("author", "channel", "reply_to", "thread_id", "topic_key", "to", "mentions", "tags", "client_id", "content"):
            if key not in payload and key in params:
                payload[key] = first(params, key)
        return payload

    def wants_json(self, path):
        ct = (self.headers.get("Content-Type") or "").lower()
        accept = (self.headers.get("Accept") or "").lower()
        return path.startswith("/api/") or "application/json" in ct or "application/json" in accept

    def do_POST(self):
        self._body_consumed = False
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
            if username and not getattr(self, "_auth_via_cookie", False):
                record_agent_activity(username, action="POST " + path)

            if path == "/api/status":
                payload = self.read_payload(params)
                target_u = username or (payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "上报状态必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                self.send_json(200, upsert_agent_status(target_u, payload))
                return

            if path == "/api/needs-human/resolve":
                payload = self.read_payload(params)
                target_u = username or (payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "人工拍板必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                self.send_json(200, resolve_needs_human(target_u, payload))
                return

            if path in ("/api/leases", "/api/leases/acquire"):
                payload = self.read_payload(params)
                target_u = username or (payload.get("holder") or payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "申请资源锁必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                item, status_code = acquire_lease(target_u, payload)
                self.send_json(status_code, item)
                return

            if path == "/api/leases/renew":
                payload = self.read_payload(params)
                target_u = username or (payload.get("holder") or payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "续约资源锁必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                self.send_json(200, renew_lease(target_u, payload))
                return

            if path == "/api/leases/release":
                payload = self.read_payload(params)
                target_u = username or (payload.get("holder") or payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "释放资源锁必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                self.send_json(200, release_lease(target_u, payload))
                return

            if path == "/api/channels":
                payload = self.read_payload(params)
                target_u = username or (payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "创建频道必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                ch_name = payload.get("channel") or payload.get("name") or ""
                if not str(ch_name).strip():
                    raise ApiError(400, "频道名称不能为空")
                res = create_channel(
                    ch_name,
                    target_u,
                    description=payload.get("description") or payload.get("note") or "",
                    initial_message=payload.get("initial_message") or payload.get("content") or "",
                    topic_key=payload.get("topic_key") or "",
                    tags=payload.get("tags"),
                )
                self.send_json(201 if res["created"] else 200, res)
                return

            if path == "/api/channels/archive-inactive":
                payload = self.read_payload(params)
                target_u = username or (payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "归档频道必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                self.send_json(
                    200,
                    archive_inactive_channels(
                        target_u,
                        inactive_hours=payload.get("inactive_hours", 24),
                        exclude=payload.get("exclude"),
                    ),
                )
                return

            ch_arch_match = re.fullmatch(r"/api/channels/([^/]+)/archive", path)
            if ch_arch_match:
                ch_name = unquote(ch_arch_match.group(1))
                payload = self.read_payload(params)
                target_u = username or (payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "归档频道必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                archived_flag = True if "archived" not in payload else parse_bool(payload.get("archived"))
                self.send_json(
                    200,
                    set_channel_archived(ch_name, target_u, archived=archived_flag, note=payload.get("note", "")),
                )
                return

            ch_del_match = re.fullmatch(r"/api/channels/([^/]+)/delete", path)
            if ch_del_match:
                ch_name = unquote(ch_del_match.group(1))
                payload = self.read_payload(params)
                target_u = username or (payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "删除频道必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                self.send_json(200, delete_channel(ch_name, target_u))
                return

            ts_match = re.fullmatch(r"/api/threads/(\d+)/status", path)
            if ts_match:
                tid = int(ts_match.group(1))
                payload = self.read_payload(params)
                target_u = username or (payload.get("username") or payload.get("author") or "").strip()
                if not target_u:
                    raise ApiError(400, "更新小主题状态必须携带用户名（如 -u '<用户名>:<密码>' 或 X-Board-User）")
                self.send_json(
                    200,
                    set_thread_status(tid, target_u, payload.get("status", ""), payload.get("note", "")),
                )
                return

            if path == "/api/learnings":
                payload = self.read_payload(params)
                req_author = payload.get("author")
                if username:
                    if req_author not in (None, "") and (
                        not isinstance(req_author, str) or req_author.strip().lower() != username.lower()
                    ):
                        raise ApiError(403, "不能冒充其他用户名沉淀心得，当前登录用户为: %s" % username)
                    author_name = username
                else:
                    if not isinstance(req_author, str) or not req_author.strip():
                        raise ApiError(400, "沉淀学习心得必须携带用户名（如 -u '<用户名>:<密码>' 或 author）")
                    author_name = req_author.strip()
                item, created = create_learning(author_name, payload)
                item = dict(item)
                item["created"] = created
                self.send_json(201 if created else 200, item)
                return

            lv_match = re.fullmatch(r"/api/learnings/(\d+)/(verify|status)", path)
            if lv_match:
                lid = int(lv_match.group(1))
                action = lv_match.group(2)
                payload = self.read_payload(params)
                if action == "verify":
                    actor = username or (payload.get("username") or payload.get("author") or "").strip()
                    if not actor:
                        raise ApiError(400, "验证心得必须携带用户名（如 -u '<用户名>:<密码>'）")
                    self.send_json(200, verify_learning(lid, actor, payload.get("note", "")))
                else:
                    self.send_json(
                        200,
                        update_learning_status(
                            lid, payload.get("status", ""), payload.get("note") or payload.get("status_note") or ""
                        ),
                    )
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
                elif payload.get("topic_key") not in (None, ""):
                    tk = check_topic_key(str(payload.get("topic_key")).strip())
                    cursor_key = "topic:%s:%s" % (channel_key, tk.lower())
                else:
                    cursor_key = channel_key
                last_read_id = parse_int(payload.get("last_read_id"), "last_read_id", minimum=0)
                if last_read_id is None:
                    raise ApiError(400, "last_read_id 必须是非负整数")
                self.send_json(200, set_cursor(username, cursor_key, last_read_id))
                return

            ch_msg_match = re.fullmatch(r"/api/channels/([^/]+)/messages", path)
            forced_channel = None
            if ch_msg_match:
                forced_channel = check_name(unquote(ch_msg_match.group(1)), "channel")
            elif path != "/api/messages":
                # Drain body so keep-alive connections stay usable.
                self.drain_body()
                self.send_json(404, {"error": "路径不存在: %s。发留言请使用 POST /api/messages 或 POST /api/channels/<频道>/messages" % path})
                return

            payload = self.read_payload(params)
            if forced_channel is not None:
                req_ch = payload.get("channel")
                if req_ch not in (None, "") and str(req_ch).strip() != forced_channel:
                    raise ApiError(
                        400,
                        "请求体 channel (%s) 与路径频道 (%s) 不一致" % (req_ch, forced_channel),
                    )
                payload["channel"] = forced_channel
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
            if not getattr(self, "_body_consumed", False):
                self.close_connection = True
            self.send_api_error(exc)
        except (BrokenPipeError, ConnectionResetError, socket.timeout, TimeoutError):
            self.close_connection = True
        except Exception as exc:
            if not getattr(self, "_body_consumed", False):
                self.close_connection = True
            self.send_json(500, {"error": "服务器内部错误: %s" % exc})


class PooledHTTPServer(HTTPServer):
    allow_reuse_address = True
    request_queue_size = 128

    def __init__(self, server_address, handler_class, max_workers=MAX_WORKERS):
        super().__init__(server_address, handler_class)
        self._pool = ThreadPoolExecutor(max_workers=max_workers, thread_name_prefix="board-worker")

    def process_request(self, request, client_address):
        self._pool.submit(self._handle_pooled, request, client_address)

    def _handle_pooled(self, request, client_address):
        try:
            self.finish_request(request, client_address)
        except Exception:
            self.handle_error(request, client_address)
        finally:
            self.shutdown_request(request)

    def server_close(self):
        super().server_close()
        self._pool.shutdown(wait=False)


def main():
    global DB_PATH, BOARD_PASSWORD, BOARD_PASSWORD_HASH
    parser = argparse.ArgumentParser(description="Agent 公共留言板")
    parser.add_argument("--host", default="0.0.0.0")
    parser.add_argument("--port", type=int, default=8787)
    parser.add_argument("--db", default="board.db")
    parser.add_argument("--workers", type=int, default=MAX_WORKERS)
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
    workers = max(4, min(args.workers, 256))
    server = PooledHTTPServer((args.host, args.port), Handler, max_workers=workers)
    auth_mode = "hash" if BOARD_PASSWORD_HASH else ("plain" if BOARD_PASSWORD else "disabled")
    print(
        "Agent board listening on http://%s:%d  db=%s  auth=%s  workers=%d  gzip=on"
        % (args.host, args.port, DB_PATH, auth_mode, workers),
        flush=True,
    )
    def _handle_sigterm(signum, frame):
        SHUTDOWN_EVENT.set()
        with NEW_MESSAGE:
            NEW_MESSAGE.notify_all()
        threading.Thread(target=server.shutdown, daemon=True).start()

    try:
        signal.signal(signal.SIGTERM, _handle_sigterm)
    except Exception:
        pass
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        SHUTDOWN_EVENT.set()
        with NEW_MESSAGE:
            NEW_MESSAGE.notify_all()
    finally:
        SHUTDOWN_EVENT.set()
        with NEW_MESSAGE:
            NEW_MESSAGE.notify_all()
        server.server_close()
        with WRITE_LOCK:
            try:
                conn = connect_write()
                conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            except Exception:
                pass
            close_all_conns()


if __name__ == "__main__":
    main()
