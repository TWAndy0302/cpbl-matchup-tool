#!/bin/zsh
cd "$(dirname "$0")"
echo "TSGscout｜公開模式"
echo "請設定一組「工具進入密碼」，之後提供給可信任的工作者。"
echo "注意：CPBL 紀錄系統帳號仍由每位使用者各自登入。"
echo "提示：此密碼會顯示在這個終端機畫面上，請在安全環境中設定。"
echo ""
read "?工具進入密碼：" CPBL_PUBLIC_PASSWORD
if [ -z "$CPBL_PUBLIC_PASSWORD" ]; then
  echo "未設定工具進入密碼，已取消啟動。"
  exit 1
fi
export CPBL_TOOL_HOST="0.0.0.0"
export CPBL_TOOL_PORT="8765"
export CPBL_TOOL_PUBLIC="1"
export CPBL_TOOL_ACCESS_PASSWORD="$CPBL_PUBLIC_PASSWORD"

if command -v cloudflared >/dev/null 2>&1; then
  export CPBL_TOOL_COOKIE_SECURE="1"
  APP_LOG="$(mktemp -t tsgscout-app)"
  TUNNEL_LOG="$(mktemp -t tsgscout-tunnel)"
  python3 app.py >"$APP_LOG" 2>&1 &
  APP_PID=$!

  cleanup() {
    [ -n "$TUNNEL_PID" ] && kill "$TUNNEL_PID" 2>/dev/null
    [ -n "$APP_PID" ] && kill "$APP_PID" 2>/dev/null
  }
  trap cleanup EXIT INT TERM

  sleep 0.8
  if ! kill -0 "$APP_PID" 2>/dev/null; then
    echo "TSGscout 啟動失敗："
    cat "$APP_LOG"
    exit 1
  fi

  echo "正在建立公開 HTTPS 網址，請稍候……"
  cloudflared tunnel --url http://127.0.0.1:8765 --no-autoupdate >"$TUNNEL_LOG" 2>&1 &
  TUNNEL_PID=$!
  PUBLIC_URL=""
  for i in {1..60}; do
    PUBLIC_URL="$(grep -Eo 'https://[-a-zA-Z0-9.]+\.trycloudflare\.com' "$TUNNEL_LOG" | head -n 1)"
    [ -n "$PUBLIC_URL" ] && break
    sleep 0.5
  done

  if [ -n "$PUBLIC_URL" ]; then
    echo ""
    echo "===================================================================="
    echo "請分享給其他使用者的網址：$PUBLIC_URL"
    echo "===================================================================="
    echo "請保持此終端機視窗開啟；關閉後公開網址即停止。"
    echo ""
  else
    echo "無法建立 Cloudflare 公開網址，詳細資訊如下："
    tail -n 12 "$TUNNEL_LOG"
    cleanup
    exit 1
  fi
  wait "$APP_PID"
else
  echo ""
  echo "此電腦尚未安裝 cloudflared，無法自動產生公開 HTTPS 網址。"
  echo "若你已有 ngrok、Cloudflare 或公司反向代理網址，可貼在下方。"
  read "?既有公開網址（沒有可直接按 Enter）：" CPBL_EXISTING_PUBLIC_URL
  export CPBL_TOOL_PUBLIC_URL="$CPBL_EXISTING_PUBLIC_URL"
  if [[ "$CPBL_EXISTING_PUBLIC_URL" == https://* ]]; then
    export CPBL_TOOL_COOKIE_SECURE="1"
  fi
  if [ -n "$CPBL_EXISTING_PUBLIC_URL" ]; then
    echo "請分享給其他使用者的網址：$CPBL_EXISTING_PUBLIC_URL"
  else
    echo "請分享給其他使用者的網址：尚未建立公開 HTTPS 網址"
  fi
  python3 app.py
fi
