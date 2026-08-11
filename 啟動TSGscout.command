#!/bin/zsh
cd "$(dirname "$0")"

echo "TSGscout｜一鍵公開啟動器"
echo "正在檢查執行環境……"

if ! command -v python3 >/dev/null 2>&1; then
  echo "找不到 Python 3，無法啟動 TSGscout。"
  read "?按 Enter 關閉："
  exit 1
fi

CLOUDFLARED_BIN="$(command -v cloudflared 2>/dev/null)"
[ -z "$CLOUDFLARED_BIN" ] && [ -x /opt/homebrew/bin/cloudflared ] && CLOUDFLARED_BIN="/opt/homebrew/bin/cloudflared"
[ -z "$CLOUDFLARED_BIN" ] && [ -x /usr/local/bin/cloudflared ] && CLOUDFLARED_BIN="/usr/local/bin/cloudflared"

if [ -z "$CLOUDFLARED_BIN" ]; then
  echo "找不到 cloudflared。請先執行：brew install cloudflared"
  read "?按 Enter 關閉："
  exit 1
fi

if command -v openssl >/dev/null 2>&1; then
  ACCESS_PASSWORD="${TSGSCOUT_ACCESS_PASSWORD:-$(openssl rand -hex 4)}"
else
  ACCESS_PASSWORD="${TSGSCOUT_ACCESS_PASSWORD:-TSG$(date +%H%M%S)}"
fi

export CPBL_TOOL_HOST="127.0.0.1"
export CPBL_TOOL_PORT="0"
export CPBL_TOOL_PUBLIC="1"
export CPBL_TOOL_ACCESS_PASSWORD="$ACCESS_PASSWORD"
export CPBL_TOOL_COOKIE_SECURE="1"
export CPBL_TOOL_AUTO_OPEN="0"

APP_LOG="$(mktemp -t tsgscout-app)"
TUNNEL_LOG="$(mktemp -t tsgscout-tunnel)"
APP_PID=""
TUNNEL_PID=""

cleanup() {
  [ -n "$TUNNEL_PID" ] && kill "$TUNNEL_PID" 2>/dev/null
  [ -n "$APP_PID" ] && kill "$APP_PID" 2>/dev/null
  rm -f "$APP_LOG" "$TUNNEL_LOG"
}
trap cleanup EXIT INT TERM

echo "正在啟動 TSGscout 並尋找可用 Port……"
python3 -u app.py >"$APP_LOG" 2>&1 &
APP_PID=$!

LOCAL_URL=""
for i in {1..80}; do
  LOCAL_URL="$(grep -Eo 'http://127\.0\.0\.1:[0-9]+/' "$APP_LOG" | head -n 1)"
  [ -n "$LOCAL_URL" ] && break
  if ! kill -0 "$APP_PID" 2>/dev/null; then
    echo "TSGscout 啟動失敗："
    cat "$APP_LOG"
    read "?按 Enter 關閉："
    exit 1
  fi
  sleep 0.25
done

if [ -z "$LOCAL_URL" ]; then
  echo "無法取得 TSGscout 的本機 Port。"
  cat "$APP_LOG"
  read "?按 Enter 關閉："
  exit 1
fi

echo "本機服務已啟動：$LOCAL_URL"
echo "正在建立 Cloudflare Tunnel……"
"$CLOUDFLARED_BIN" tunnel --url "$LOCAL_URL" --no-autoupdate >"$TUNNEL_LOG" 2>&1 &
TUNNEL_PID=$!

PUBLIC_URL=""
for i in {1..120}; do
  PUBLIC_URL="$(grep -Eo 'https://[-a-zA-Z0-9.]+\.trycloudflare\.com' "$TUNNEL_LOG" | head -n 1)"
  [ -n "$PUBLIC_URL" ] && break
  if ! kill -0 "$TUNNEL_PID" 2>/dev/null; then
    echo "Cloudflare Tunnel 啟動失敗："
    tail -n 15 "$TUNNEL_LOG"
    read "?按 Enter 關閉："
    exit 1
  fi
  sleep 0.25
done

if [ -z "$PUBLIC_URL" ]; then
  echo "等待逾時，未取得 Cloudflare 公開網址。"
  tail -n 15 "$TUNNEL_LOG"
  read "?按 Enter 關閉："
  exit 1
fi

if command -v pbcopy >/dev/null 2>&1; then
  print -n "$PUBLIC_URL" | pbcopy
  COPY_STATUS="公開網址已複製到剪貼簿"
else
  COPY_STATUS="此系統沒有 pbcopy，請手動複製公開網址"
fi

clear
echo ""
echo "========================================================================"
echo ""
echo "                    TSGscout 已成功啟動！"
echo ""
echo "公開網址："
echo "$PUBLIC_URL"
echo ""
echo "工具進入密碼：$ACCESS_PASSWORD"
echo ""
echo "$COPY_STATUS"
echo "請將公開網址與工具進入密碼提供給可信任的使用者。"
echo "關閉此終端機視窗後，網站與公開網址將停止。"
echo ""
echo "========================================================================"
echo ""

open "$PUBLIC_URL" 2>/dev/null
wait "$APP_PID"
