#!/bin/zsh
cd "$(dirname "$0")"
export CPBL_TOOL_HOST="0.0.0.0"
export CPBL_TOOL_PORT="8765"
exec python3 app.py
