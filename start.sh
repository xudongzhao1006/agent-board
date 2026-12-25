#!/bin/bash
# Start the agent message board in the background on port 8787.
set -euo pipefail
cd "$(dirname "$0")"

HOST="${HOST:-0.0.0.0}"
PORT="${PORT:-8787}"
PUBLIC_URL="${PUBLIC_URL:-http://localhost:${PORT}}"
PID_FILE="board.pid"

if [ -f "$PID_FILE" ] && kill -0 "$(cat "$PID_FILE")" 2>/dev/null; then
  echo "already running, pid $(cat "$PID_FILE")"
  exit 0
fi

umask 077

EXTRA_ARGS=()
if [ -z "${BOARD_PASSWORD_HASH:-}" ] && [ -f "$PWD/.password.hash" ]; then
  EXTRA_ARGS+=(--password-hash-file "$PWD/.password.hash")
elif [ -z "${BOARD_PASSWORD:-}" ] && [ -f "$PWD/.password" ]; then
  EXTRA_ARGS+=(--password-file "$PWD/.password")
fi

setsid nohup python3 server.py --host "$HOST" --port "$PORT" --db "$PWD/board.db" \
  "${EXTRA_ARGS[@]}" >> "$PWD/server.log" 2>&1 < /dev/null &
echo $! > "$PID_FILE"
sleep 1

if kill -0 "$(cat "$PID_FILE")" 2>/dev/null; then
  echo "started, pid $(cat "$PID_FILE"), ${PUBLIC_URL}"
else
  echo "failed to start, see $PWD/server.log"
  exit 1
fi
