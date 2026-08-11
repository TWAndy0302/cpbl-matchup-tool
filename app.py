#!/usr/bin/env python3
"""CPBL career matchup batch query tool (standard-library only)."""

from __future__ import annotations

import csv
import calendar
import copy
import base64
import html
import io
import json
import math
import os
import re
import secrets
import shutil
import socket
import ssl
import subprocess
import threading
import time
import webbrowser
import zipfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from dataclasses import dataclass
from html.parser import HTMLParser
from http import HTTPStatus
from http.cookies import SimpleCookie
from http.cookiejar import CookieJar
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.error import HTTPError, URLError
from urllib.parse import parse_qs, quote, urlencode, urljoin, urlparse
from urllib.request import HTTPCookieProcessor, HTTPSHandler, Request, build_opener
from typing import Callable


BASE_URL = "https://record.cpbl.com.tw/"
LOGIN_URL = urljoin(BASE_URL, "Default.aspx")
CAPTCHA_URL = urljoin(BASE_URL, "pic.aspx")
MAIN_FRAME_URL = urljoin(BASE_URL, "MainFrame.aspx")
PLAYER_URL = urljoin(BASE_URL, "Application/COM/POS001.aspx?CHOICE=1")
REPORT_URL = urljoin(BASE_URL, "Application/BBR/BBR47/BBR4710_01.aspx")
PINCH_HIT_REPORT_URL = urljoin(BASE_URL, "Application/BBR/BBR43/BBR4360_01.aspx")
PUBLIC_TEAMS = {
    "ACN": "中信兄弟",
    "ADD": "統一7-ELEVEn獅",
    "AEO": "富邦悍將",
    "AJL": "樂天桃猿",
    "AAA": "味全龍",
    "AKP": "台鋼雄鷹",
}
TEAM_SHORT_NAMES = {
    "ACN": "中信", "ADD": "統一", "AEO": "富邦",
    "AJL": "樂天", "AAA": "味全", "AKP": "台鋼",
}
TEAM_BADGES = {
    "ACN": ("兄", "#f4c400", "#182b4d"),
    "ADD": ("獅", "#f47b20", "#171717"),
    "AEO": ("悍", "#174a94", "#ffffff"),
    "AJL": ("猿", "#8b2030", "#ffffff"),
    "AAA": ("龍", "#b51f2e", "#ffffff"),
    "AKP": ("鷹", "#164b36", "#f0c95a"),
}
TEAM_GAME_COLORS = {
    "ACN": ("#fff4bd", "#d4a900", "#263858"),
    "ADD": ("#fff0e4", "#f47b20", "#6d2b00"),
    "AEO": ("#eaf1ff", "#174a94", "#16386b"),
    "AJL": ("#f8e9ed", "#8b2030", "#671827"),
    "AAA": ("#ffe9e9", "#c6202e", "#76121b"),
    "AKP": ("#e8f3ed", "#164b36", "#164b36"),
}
PUBLIC_TEAM_URLS = tuple(
    f"https://cpbl.com.tw/team?ClubNo={club}" for club in PUBLIC_TEAMS
)
BATTING_POSITIONS = {"捕手", "內野手", "外野手"}
FOREIGN_PITCHER_KEYWORDS = {
    "布雷克", "勝騎士", "羅昂", "羅戈", "後勁", "艾速特", "銳歐", "魔力藍",
    "鋼龍", "威能帝", "力亞士", "霸威斯", "飛力士", "德保拉", "猛登", "肯特",
    "羅力", "伍鐸", "羅曼", "霍爾", "象魔力", "泰樂", "克維斯", "賈西",
    "富藍戈", "魔神樂", "費爾本", "洛奇", "馬丁尼茲", "豪勁", "道博格",
    "蘭道爾", "米蘭達", "奧德銳", "赫雷拉", "卡斯帝", "史博威", "尼克斯",
    "艾璞樂", "奧斯丁", "柯威士", "艾士特", "雷公", "艾普勒", "羅薩",
    "羅根", "克迪", "波賽樂", "裴瑞茲", "羅伯森", "海瑟", "賽威瑟",
    "泰迪", "霸林爵", "瑞恩", "歐飛登", "安狄", "安得勝", "梅爾維爾",
    "銳力獅", "獅帝芬", "獅蒂芬", "蔣銲", "鈴木駿輔", "威戈神", "梅賽鍶", "喬登",
    "魔爾曼", "阿部雄大", "黎克", "菲力士", "艾菩樂", "麥斯威尼", "魔神龍", "坎南",
    "榊原元稀",
}
OPPONENT_STARTER_OVERRIDES = {
    ("AKP", "2026-06-26"): "羅戈",
    ("AKP", "2026-06-21"): "菲力士",
    ("AKP", "2026-07-08", 194): "蔣銲",
    ("AAA", "2026-07-08", 194): "黃子鵬",
    ("AKP", 8): "蔣銲",
    ("AKP", 229): "江承諺",
    ("2026-04-01", 8): "蔣銲",
    (8,): "蔣銲",
}


def opponent_starter_override(club: str, game_date: object, game_sno: object) -> str:
    """Return a manual opponent-starter override for known CPBL data issues."""
    date_key = ""
    if hasattr(game_date, "strftime"):
        date_key = game_date.strftime("%Y-%m-%d")
    else:
        date_key = normalize_text(str(game_date or ""))[:10]
    sno = CPBLClient._stat_number(game_sno) if "CPBLClient" in globals() else 0
    for key in (
        (club, date_key, sno),
        (club, sno),
        (club, date_key),
        (date_key, sno),
        (sno,),
    ):
        value = OPPONENT_STARTER_OVERRIDES.get(key)
        if value:
            return normalize_player_name(value)
    return ""
NATIVE_NATIONALITY_MARKERS = ("台灣", "臺灣", "中華民國", "本國", "本土", "TWN", "Taiwan")
FOREIGN_NATIONALITY_MARKERS = (
    "外籍", "外國", "美國", "日本", "多明尼加", "委內瑞拉", "墨西哥", "古巴",
    "波多黎各", "巴拿馬", "韓國", "澳洲", "加拿大", "荷蘭", "義大利",
    "USA", "United States", "Japan", "Dominican", "Venezuela", "Mexico",
    "Cuba", "Puerto Rico", "Panama", "Korea", "Australia", "Canada",
)
PITCHER_PROFILE_NATIONALITY_LABELS = {"國籍", "國家", "本外籍", "出生地", "出生國", "出生國家", "出身地"}
BIND_HOST = os.environ.get("CPBL_TOOL_HOST", "127.0.0.1")
BIND_PORT = int(os.environ.get("CPBL_TOOL_PORT", "0"))
SHARED_MODE = BIND_HOST not in {"127.0.0.1", "localhost", "::1"}
PUBLIC_MODE = os.environ.get("CPBL_TOOL_PUBLIC", "").strip().lower() in {"1", "true", "yes", "on"}
PUBLIC_URL = os.environ.get("CPBL_TOOL_PUBLIC_URL", "").strip()
ACCESS_PASSWORD = os.environ.get("CPBL_TOOL_ACCESS_PASSWORD", "")
COOKIE_SECURE = os.environ.get("CPBL_TOOL_COOKIE_SECURE", "").strip().lower() in {"1", "true", "yes", "on"}
AUTO_OPEN_BROWSER = os.environ.get("CPBL_TOOL_AUTO_OPEN", "1").strip().lower() not in {"0", "false", "no", "off"}
SESSION_MAX_AGE = 8 * 60 * 60
REPORT_CACHE_TTL = 15 * 60
COMMAND_CENTER_CACHE_TTL = 10 * 60
SCHEDULE_CACHE_TTL = 60 * 60
COMPLETED_BOX_CACHE_TTL = 30 * 24 * 60 * 60
PERSISTENT_CACHE_MAX_AGE = 45 * 24 * 60 * 60
TRACKMAN_PERSISTENT_CACHE_MAX_AGE = 90 * 24 * 60 * 60
TRACKMAN_SMART_MAX_NEW_SESSIONS = int(os.environ.get("TRACKMAN_SMART_MAX_NEW_SESSIONS", "4") or "4")
CACHE_CLEAN_INTERVAL = 6 * 60 * 60
CACHE_DIR = os.environ.get(
    "TSGSCOUT_CACHE_DIR",
    os.path.join(os.path.dirname(os.path.abspath(__file__)), ".tsgscout-cache"),
)
APP_DIR = os.path.dirname(os.path.abspath(__file__))
VIDEO_OUTPUT_DIR = os.path.join(APP_DIR, "generated_videos")
STATS_INSIGHT_VIDEO_AUTH_PATH = os.environ.get(
    "TSGSCOUT_STATS_INSIGHT_AUTH",
    os.path.join(CACHE_DIR, "stats_insight_video_auth.json"),
)
TRACKMAN_CONFIG_PATH = os.environ.get(
    "TSGSCOUT_TRACKMAN_CONFIG",
    os.path.join(APP_DIR, "trackman_config.json"),
)
TRACKMAN_TOKEN_URL_DEFAULT = "https://login.trackman.com/connect/token"
TRACKMAN_API_BASE_URL_DEFAULT = "https://dataapi.trackmanbaseball.com"
STATS_INSIGHT_BASE_URL = "https://scout.stats-insight.com/"
STATS_INSIGHT_PITCH_TYPES = [
    ("", "全部球種"),
    ("FB", "FB 直球"),
    ("SL", "SL 滑球"),
    ("CB", "CB 曲球"),
    ("CH", "CH 變速"),
    ("CT", "CT 卡特"),
    ("FS", "FS 指叉／Splitter"),
    ("SI", "SI 伸卡／Sinker"),
    ("SP", "SP Splitter"),
]
STATS_INSIGHT_RESULTS = [
    ("1B,2B,3B,HR", "被安打"),
    ("Strk-C", "見好球"),
]
STATS_INSIGHT_SAMPLE_VIDEO_URL = (
    "https://scout.stats-insight.com/?player_name=%E6%9E%97%E8%A9%A9%E7%BF%94&role=pitcher&team_name=%E5%8F%B0%E9%8B%BC%E9%9B%84%E9%B7%B9"
    "&player_id=fVrYXlKn7KI6ADAxqurTWg5mopbpGW15&GameCategory=%E4%B8%80%E8%BB%8D%E4%BE%8B%E8%A1%8C%E8%B3%BD"
    "&TaggedPitchType=FB&PitchCode=Strk-C&pid=8854211&vmode=pa&date_preset=year&date_year=2026"
)
STATS_INSIGHT_SAMPLE_VIDEO_CURL = (
    "curl 'https://scout.stats-insight.com/api/s3_video?object=GameVideo/2026/J61qWKmDQnVG3VoARPPgm4hAWuaCai0/G181/G181.m3u8' \\\n"
    "  -H 'Referer: https://scout.stats-insight.com/?player_name=%E6%9E%97%E8%A9%A9%E7%BF%94&role=pitcher&team_name=%E5%8F%B0%E9%8B%BC%E9%9B%84%E9%B7%B9&player_id=fVrYXlKn7KI6ADAxqurTWg5mopbpGW15&GameCategory=%E4%B8%80%E8%BB%8D%E4%BE%8B%E8%A1%8C%E8%B3%BD&TaggedPitchType=FB&PitchCode=Strk-C&pid=8840480&vmode=pa&date_preset=year&date_year=2026' \\\n"
    "  -H 'User-Agent: Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/150.0.0.0 Safari/537.36'"
)
STATS_INSIGHT_TEMPLATE_VIDEO_PATH = os.environ.get(
    "TSGSCOUT_VIDEO_TEMPLATE",
    "/Users/chenyuren/Desktop/#19 張奕.mp4",
)
VIDEO_SAMPLE_SECONDS = int(os.environ.get("TSGSCOUT_VIDEO_SAMPLE_SECONDS", "20"))
VIDEO_DOWNLOAD_TIMEOUT = int(os.environ.get("TSGSCOUT_VIDEO_DOWNLOAD_TIMEOUT", "600"))
VIDEO_JOBS: dict[str, dict] = {}
VIDEO_JOBS_LOCK = threading.Lock()
TRACKMAN_BUILTIN_ALIASES = {
    "勝騎士": ["Mario Sanchez", "M. Sanchez", "Sanchez"],
    "黃群": ["Huang Qun", "Qun Huang", "Huang Chun", "Chun Huang", "#46", "46"],
    "魔鷹": ["Steven Moya", "Moya"],
    "後勁": ["Bradin Hagens", "Hagens"],
    "艾速特": ["Austin Voth", "Voth"],
    "銳歐": ["Rio Gomez", "Gomez"],
    "布雷克": ["Brock Dykxhoorn", "Dykxhoorn"],
    "羅昂": ["Logan Ondrusek", "Ondrusek"],
    "羅戈": ["Nivaldo Rodriguez", "Rodriguez"],
    "力亞士": ["Roenis Elias", "Elias"],
    "威能帝": ["Pedro Fernandez", "Fernandez"],
    "鋼龍": ["Drew Gagnon", "Gagnon"],
}
TRACKMAN_BUILTIN_ALIAS_ROLES = {
    "勝騎士": "pitcher",
    "黃群": "pitcher",
    "魔鷹": "batter",
    "後勁": "pitcher",
    "艾速特": "pitcher",
    "銳歐": "pitcher",
    "布雷克": "pitcher",
    "羅昂": "pitcher",
    "羅戈": "pitcher",
    "力亞士": "pitcher",
    "威能帝": "pitcher",
    "鋼龍": "pitcher",
}


def load_trackman_config() -> dict[str, str | bool]:
    """Load local TrackMan credentials without exposing the client secret."""
    config: dict[str, str] = {}
    try:
        with open(TRACKMAN_CONFIG_PATH, "r", encoding="utf-8") as source:
            value = json.load(source)
        if isinstance(value, dict):
            config = {str(key): normalize_text(str(val)) for key, val in value.items() if val is not None}
    except (OSError, ValueError, TypeError):
        config = {}
    identifier = normalize_text(os.environ.get("TRACKMAN_IDENTIFIER", config.get("identifier", "")))
    client_secret = normalize_text(os.environ.get("TRACKMAN_CLIENT_SECRET", config.get("client_secret", "")))
    token_url = normalize_text(os.environ.get("TRACKMAN_TOKEN_URL", config.get("token_url", "")))
    api_base_url = normalize_text(os.environ.get("TRACKMAN_API_BASE_URL", config.get("api_base_url", "")))
    return {
        "identifier": identifier,
        "secret_set": bool(client_secret),
        "token_url": token_url or TRACKMAN_TOKEN_URL_DEFAULT,
        "api_base_url": (api_base_url or TRACKMAN_API_BASE_URL_DEFAULT).rstrip("/"),
        "configured": bool(identifier and client_secret),
        "path": TRACKMAN_CONFIG_PATH,
    }


def load_trackman_secret_config() -> dict[str, str]:
    """Load TrackMan API credentials for server-side requests only."""
    config: dict[str, str] = {}
    try:
        with open(TRACKMAN_CONFIG_PATH, "r", encoding="utf-8") as source:
            value = json.load(source)
        if isinstance(value, dict):
            config = {str(key): normalize_text(str(val)) for key, val in value.items() if val is not None}
    except (OSError, ValueError, TypeError):
        config = {}
    return {
        "identifier": normalize_text(os.environ.get("TRACKMAN_IDENTIFIER", config.get("identifier", ""))),
        "client_secret": normalize_text(os.environ.get("TRACKMAN_CLIENT_SECRET", config.get("client_secret", ""))),
        "token_url": normalize_text(os.environ.get("TRACKMAN_TOKEN_URL", config.get("token_url", ""))) or TRACKMAN_TOKEN_URL_DEFAULT,
        "api_base_url": (normalize_text(os.environ.get("TRACKMAN_API_BASE_URL", config.get("api_base_url", ""))) or TRACKMAN_API_BASE_URL_DEFAULT).rstrip("/"),
    }


def load_trackman_aliases() -> dict[str, list[str]]:
    aliases = {key: list(values) for key, values in TRACKMAN_BUILTIN_ALIASES.items()}
    try:
        with open(TRACKMAN_CONFIG_PATH, "r", encoding="utf-8") as source:
            value = json.load(source)
        custom = value.get("player_aliases", {}) if isinstance(value, dict) else {}
        if isinstance(custom, dict):
            for key, names in custom.items():
                clean_key = normalize_text(str(key))
                if not clean_key:
                    continue
                values = names if isinstance(names, list) else [names]
                aliases.setdefault(clean_key, [])
                for name in values:
                    text = normalize_text(str(name))
                    if text and text not in aliases[clean_key]:
                        aliases[clean_key].append(text)
    except (OSError, ValueError, TypeError):
        pass
    return aliases


def trackman_query_terms(query: str) -> list[str]:
    clean = normalize_text(query)
    if not clean:
        return []
    terms = [clean]
    aliases = load_trackman_aliases()
    for key, names in aliases.items():
        normalized_clean = normalize_player_name(clean)
        normalized_key = normalize_player_name(key)
        normalized_aliases = {normalize_player_name(name) for name in names if normalize_player_name(name)}
        clean_number = clean.lstrip("#")
        alias_numbers = {normalize_text(name).lstrip("#") for name in names if normalize_text(name).lstrip("#").isdigit()}
        if (
            normalized_clean == normalized_key
            or normalized_clean in normalized_key
            or normalized_clean in normalized_aliases
            or (clean_number.isdigit() and clean_number in alias_numbers)
        ):
            terms.extend(names)
    unique: list[str] = []
    for term in terms:
        text = normalize_text(term)
        if text and text not in unique:
            unique.append(text)
    return unique


def bundled_ssl_context() -> ssl.SSLContext:
    bundled_cafile = os.path.join(APP_DIR, "cacert.pem")
    cafile = bundled_cafile if os.path.exists(bundled_cafile) else (
        "/etc/ssl/cert.pem" if os.path.exists("/etc/ssl/cert.pem") else None
    )
    return ssl.create_default_context(cafile=cafile)

# Official statistical rows are identical for every authenticated user. Share
# only those rows (never credentials or cookies) briefly across app sessions,
# so coworkers repeating the same report do not all hit CPBL independently.
GLOBAL_PITCHER_REPORT_CACHE: dict[
    tuple[str, str, str, int, int], tuple[float, list[list[str]]]
] = {}
GLOBAL_PITCHER_REPORT_CACHE_LOCK = threading.Lock()
GLOBAL_SCHEDULE_CACHE: dict[tuple[int, str], tuple[float, list[dict]]] = {}
GLOBAL_SCHEDULE_CACHE_LOCK = threading.Lock()
GLOBAL_BOX_SCORE_CACHE: dict[tuple[int, str, int], tuple[float, dict]] = {}
GLOBAL_BOX_SCORE_CACHE_LOCK = threading.Lock()
GLOBAL_COMMAND_CENTER_CACHE: dict[tuple[str, str], tuple[float, dict]] = {}
GLOBAL_COMMAND_CENTER_CACHE_LOCK = threading.Lock()
GLOBAL_TEAM_VS_HAWKS_CACHE: dict[tuple[str, int, int], tuple[float, tuple[list[dict], str]]] = {}
GLOBAL_TEAM_VS_HAWKS_CACHE_LOCK = threading.Lock()
GLOBAL_FOREIGN_PITCHER_CACHE: dict[str, tuple[float, bool]] = {}
GLOBAL_FOREIGN_PITCHER_CACHE_LOCK = threading.Lock()
GLOBAL_TRACKMAN_TOKEN: tuple[float, str] | None = None
GLOBAL_TRACKMAN_TOKEN_LOCK = threading.Lock()
GLOBAL_TRACKMAN_GAME_CACHE: dict[tuple[str, str], tuple[float, object]] = {}
GLOBAL_TRACKMAN_GAME_CACHE_LOCK = threading.Lock()
GLOBAL_TRACKMAN_SEASON_CACHE: dict[tuple, tuple[float, dict]] = {}
GLOBAL_TRACKMAN_SEASON_CACHE_LOCK = threading.Lock()
GLOBAL_TRACKMAN_REQUEST_LOCK = threading.Lock()
GLOBAL_TRACKMAN_LAST_REQUEST_AT = 0.0
GLOBAL_TRACKMAN_BLOCKED_UNTIL = 0.0
GLOBAL_TRACKMAN_MIN_INTERVAL = float(os.environ.get("TRACKMAN_MIN_INTERVAL", "8.0") or "8.0")


class TrackManClient:
    """Minimal TrackMan Data API client for game sessions and game pitch data."""

    def __init__(self) -> None:
        self.config = load_trackman_secret_config()
        self.opener = build_opener(HTTPSHandler(context=bundled_ssl_context()))

    def configured(self) -> bool:
        return bool(self.config["identifier"] and self.config["client_secret"])

    def token(self) -> str:
        if not self.configured():
            raise RuntimeError("TrackMan 尚未完成本機設定。")
        global GLOBAL_TRACKMAN_TOKEN
        now = time.time()
        with GLOBAL_TRACKMAN_TOKEN_LOCK:
            if GLOBAL_TRACKMAN_TOKEN and GLOBAL_TRACKMAN_TOKEN[0] > now + 60:
                return GLOBAL_TRACKMAN_TOKEN[1]
        auth = base64.b64encode(
            f"{self.config['identifier']}:{self.config['client_secret']}".encode("utf-8")
        ).decode("ascii")
        body = urlencode({"grant_type": "client_credentials"}).encode("utf-8")
        request = Request(
            self.config["token_url"], body, method="POST",
            headers={
                "Authorization": f"Basic {auth}",
                "Content-Type": "application/x-www-form-urlencoded",
                "Accept": "application/json",
            },
        )
        try:
            with self.opener.open(request, timeout=30) as response:
                payload = json.loads(response.read().decode("utf-8"))
        except HTTPError as exc:
            detail = exc.read().decode("utf-8", errors="replace")[:300]
            raise RuntimeError(f"TrackMan 取得 token 失敗：HTTP {exc.code} {detail}") from exc
        except (URLError, OSError, ValueError) as exc:
            raise RuntimeError(f"TrackMan 取得 token 失敗：{exc}") from exc
        access_token = normalize_text(str(payload.get("access_token", "")))
        if not access_token:
            raise RuntimeError("TrackMan token 回應缺少 access_token。")
        expires_in = int(payload.get("expires_in", 3600) or 3600)
        with GLOBAL_TRACKMAN_TOKEN_LOCK:
            GLOBAL_TRACKMAN_TOKEN = (time.time() + max(60, expires_in - 120), access_token)
        return access_token

    def api_request(self, method: str, path: str, payload: dict | None = None) -> object:
        token = self.token()
        url = self.config["api_base_url"] + path
        data = json.dumps(payload, ensure_ascii=False).encode("utf-8") if payload is not None else None
        headers = {
            "Accept": "application/json",
            "Authorization": f"Bearer {token}",
        }
        if payload is not None:
            headers["Content-Type"] = "application/json-patch+json"
        request = Request(url, data, method=method, headers=headers)
        global GLOBAL_TRACKMAN_LAST_REQUEST_AT, GLOBAL_TRACKMAN_BLOCKED_UNTIL
        last_detail = ""
        for attempt in range(5):
            with GLOBAL_TRACKMAN_REQUEST_LOCK:
                blocked_wait = GLOBAL_TRACKMAN_BLOCKED_UNTIL - time.time()
                if blocked_wait > 0:
                    time.sleep(min(blocked_wait, 45))
                wait = GLOBAL_TRACKMAN_MIN_INTERVAL - (time.time() - GLOBAL_TRACKMAN_LAST_REQUEST_AT)
                if wait > 0:
                    time.sleep(wait)
                GLOBAL_TRACKMAN_LAST_REQUEST_AT = time.time()
            try:
                with self.opener.open(request, timeout=45) as response:
                    raw = response.read().decode("utf-8")
                break
            except HTTPError as exc:
                detail = exc.read().decode("utf-8", errors="replace")[:500]
                last_detail = detail
                if exc.code == 429 and attempt < 4:
                    try:
                        retry_after = float(exc.headers.get("Retry-After", "") or 0)
                    except ValueError:
                        retry_after = 0.0
                    backoff = min(max(retry_after or (15 * (attempt + 1)), 12), 75)
                    GLOBAL_TRACKMAN_BLOCKED_UNTIL = max(GLOBAL_TRACKMAN_BLOCKED_UNTIL, time.time() + backoff)
                    time.sleep(min(backoff, 45))
                    continue
                if exc.code == 429:
                    raise RuntimeError(
                        "TrackMan API 暫時限流（HTTP 429）。系統已自動退避重試但仍被限制；"
                        "請稍後再查，已完成的區間會優先使用快取，避免重複消耗 API 次數。"
                    ) from exc
                raise RuntimeError(f"TrackMan API 失敗：HTTP {exc.code} {detail}") from exc
            except (URLError, OSError) as exc:
                raise RuntimeError(f"TrackMan API 連線失敗：{exc}") from exc
        else:
            raise RuntimeError(f"TrackMan API 失敗：{last_detail}")
        try:
            return json.loads(raw) if raw else {}
        except ValueError:
            return raw

    def cached_api_request(self, method: str, path: str, payload: dict | None = None) -> object:
        key = (method + " " + path, json.dumps(payload, sort_keys=True, ensure_ascii=False) if payload else "")
        disk_key = json.dumps(key, ensure_ascii=False, sort_keys=True)
        now = time.time()
        with GLOBAL_TRACKMAN_GAME_CACHE_LOCK:
            cached = GLOBAL_TRACKMAN_GAME_CACHE.get(key)
            if cached and cached[0] > now:
                return copy.deepcopy(cached[1])
        disk_cached = PERSISTENT_TRACKMAN_CACHE.get(disk_key)
        if disk_cached is not None:
            with GLOBAL_TRACKMAN_GAME_CACHE_LOCK:
                GLOBAL_TRACKMAN_GAME_CACHE[key] = (time.time() + 6 * 60 * 60, copy.deepcopy(disk_cached))
            return copy.deepcopy(disk_cached)
        value = self.api_request(method, path, payload)
        ttl = 60 * 60 if path.endswith("/sessions") or "/discovery/" in path else 15 * 60
        with GLOBAL_TRACKMAN_GAME_CACHE_LOCK:
            GLOBAL_TRACKMAN_GAME_CACHE[key] = (time.time() + ttl, copy.deepcopy(value))
        PERSISTENT_TRACKMAN_CACHE.put(disk_key, value)
        return value

    def game_sessions(self, start: str, end: str, session_type: str = "All") -> list[dict]:
        payload = {"sessionType": session_type, "utcDateFrom": start, "utcDateTo": end}
        value = self.cached_api_request("POST", "/api/v1/discovery/game/sessions", payload)
        return value if isinstance(value, list) else []

    def game_bundle(self, session_id: str) -> dict:
        session_id = normalize_text(session_id)
        if not re.fullmatch(r"[0-9a-fA-F-]{32,40}", session_id):
            raise RuntimeError("TrackMan sessionId 格式不正確。")
        session = self.cached_api_request("GET", f"/api/v1/data/game/session/{quote(session_id)}")
        balls = self.cached_api_request("GET", f"/api/v1/data/game/balls/{quote(session_id)}")
        plays = self.cached_api_request("GET", f"/api/v1/data/game/plays/{quote(session_id)}")
        return {
            "session": session if isinstance(session, dict) else {},
            "balls": balls if isinstance(balls, list) else [],
            "plays": plays if isinstance(plays, list) else [],
        }


class PersistentPublicCache:
    """Small JSON cache for public CPBL data; never stores login state."""

    def __init__(self, directory: str) -> None:
        self.directory = directory
        self.path = os.path.join(directory, "public-data-v1.json")
        self.lock = threading.RLock()
        self.last_cleanup = 0.0
        self.data: dict[str, dict] = {"schedules": {}, "boxes": {}}
        self._load()
        self.cleanup(force=True)

    def _load(self) -> None:
        try:
            with open(self.path, "r", encoding="utf-8") as source:
                value = json.load(source)
            if isinstance(value, dict):
                self.data["schedules"] = value.get("schedules", {}) if isinstance(value.get("schedules"), dict) else {}
                self.data["boxes"] = value.get("boxes", {}) if isinstance(value.get("boxes"), dict) else {}
        except (OSError, ValueError, TypeError):
            pass

    def _save(self) -> None:
        try:
            os.makedirs(self.directory, exist_ok=True)
            temporary = self.path + ".tmp"
            with open(temporary, "w", encoding="utf-8") as target:
                json.dump(self.data, target, ensure_ascii=False, separators=(",", ":"))
            os.replace(temporary, self.path)
        except OSError:
            pass

    def get(self, group: str, key: str, max_age: int) -> tuple[float, object] | None:
        self.cleanup()
        with self.lock:
            item = self.data.get(group, {}).get(key)
            if not isinstance(item, dict):
                return None
            saved_at = float(item.get("saved_at", 0) or 0)
            if time.time() - saved_at > max_age:
                return None
            return saved_at, copy.deepcopy(item.get("value"))

    def put(self, group: str, key: str, value: object) -> None:
        with self.lock:
            self.data.setdefault(group, {})[key] = {"saved_at": time.time(), "value": value}
            self._save()

    def cleanup(self, force: bool = False) -> int:
        now = time.time()
        with self.lock:
            if not force and now - self.last_cleanup < CACHE_CLEAN_INTERVAL:
                return 0
            removed = 0
            for group in ("schedules", "boxes"):
                values = self.data.setdefault(group, {})
                for key, item in list(values.items()):
                    saved_at = float(item.get("saved_at", 0) or 0) if isinstance(item, dict) else 0
                    if now - saved_at > PERSISTENT_CACHE_MAX_AGE:
                        values.pop(key, None)
                        removed += 1
            self.last_cleanup = now
            if removed:
                self._save()
            return removed

    def clear(self) -> int:
        with self.lock:
            count = sum(len(self.data.get(group, {})) for group in ("schedules", "boxes"))
            self.data = {"schedules": {}, "boxes": {}}
            self.last_cleanup = time.time()
            self._save()
            return count

    def status(self) -> dict[str, object]:
        with self.lock:
            schedules = len(self.data.get("schedules", {}))
            boxes = len(self.data.get("boxes", {}))
            newest = max(
                [float(item.get("saved_at", 0) or 0) for group in self.data.values()
                 for item in group.values() if isinstance(item, dict)] or [0]
            )
        return {"schedules": schedules, "boxes": boxes, "newest": newest, "cleanup_days": 45}


PERSISTENT_PUBLIC_CACHE = PersistentPublicCache(CACHE_DIR)


class PersistentTrackManCache:
    """Persistent cache for TrackMan API responses.

    Stores only API payloads, never OAuth tokens or client secrets.  The goal is
    to avoid re-querying discovery / session / balls / plays every time the
    local web app is restarted.
    """

    def __init__(self, directory: str) -> None:
        self.directory = directory
        self.path = os.path.join(directory, "trackman-api-v1.json")
        self.lock = threading.RLock()
        self.last_cleanup = 0.0
        self.data: dict[str, dict] = {"api": {}}
        self._load()
        self.cleanup(force=True)

    def _load(self) -> None:
        try:
            with open(self.path, "r", encoding="utf-8") as source:
                value = json.load(source)
            if isinstance(value, dict) and isinstance(value.get("api"), dict):
                self.data["api"] = value.get("api", {})
        except (OSError, ValueError, TypeError):
            pass

    def _save(self) -> None:
        try:
            os.makedirs(self.directory, exist_ok=True)
            temporary = self.path + ".tmp"
            with open(temporary, "w", encoding="utf-8") as target:
                json.dump(self.data, target, ensure_ascii=False, separators=(",", ":"))
            os.replace(temporary, self.path)
        except OSError:
            pass

    def get(self, key: str, max_age: int = TRACKMAN_PERSISTENT_CACHE_MAX_AGE) -> object | None:
        self.cleanup()
        with self.lock:
            item = self.data.get("api", {}).get(key)
            if not isinstance(item, dict):
                return None
            saved_at = float(item.get("saved_at", 0) or 0)
            if time.time() - saved_at > max_age:
                return None
            return copy.deepcopy(item.get("value"))

    def put(self, key: str, value: object) -> None:
        with self.lock:
            self.data.setdefault("api", {})[key] = {"saved_at": time.time(), "value": value}
            self._save()

    def cleanup(self, force: bool = False) -> int:
        now = time.time()
        with self.lock:
            if not force and now - self.last_cleanup < CACHE_CLEAN_INTERVAL:
                return 0
            values = self.data.setdefault("api", {})
            removed = 0
            for key, item in list(values.items()):
                saved_at = float(item.get("saved_at", 0) or 0) if isinstance(item, dict) else 0
                if now - saved_at > TRACKMAN_PERSISTENT_CACHE_MAX_AGE:
                    values.pop(key, None)
                    removed += 1
            self.last_cleanup = now
            if removed:
                self._save()
            return removed

    def status(self) -> dict[str, object]:
        with self.lock:
            values = self.data.get("api", {})
            newest = max(
                [float(item.get("saved_at", 0) or 0) for item in values.values() if isinstance(item, dict)] or [0]
            )
            return {"api": len(values), "newest": newest}


PERSISTENT_TRACKMAN_CACHE = PersistentTrackManCache(CACHE_DIR)


def trackman_cached_api_has_path(path: str) -> bool:
    try:
        with PERSISTENT_TRACKMAN_CACHE.lock:
            keys = list(PERSISTENT_TRACKMAN_CACHE.data.get("api", {}).keys())
    except Exception:
        return False
    needle = "GET " + path
    for raw_key in keys:
        try:
            key_value = json.loads(raw_key)
        except (TypeError, ValueError):
            key_value = []
        request_key = str(key_value[0]) if isinstance(key_value, list) and key_value else raw_key
        if request_key == needle:
            return True
    return False


def trackman_game_bundle_is_cached(session_id: str) -> bool:
    session_id = quote(normalize_text(session_id))
    return all(
        trackman_cached_api_has_path(path)
        for path in (
            f"/api/v1/data/game/session/{session_id}",
            f"/api/v1/data/game/balls/{session_id}",
            f"/api/v1/data/game/plays/{session_id}",
        )
    )


def trackman_cached_game_bundles(start_text: str = "", end_text: str = "") -> list[dict]:
    """Rebuild game bundles from the local TrackMan API cache without network calls."""
    sessions_by_id: dict[str, dict] = {}
    balls_by_id: dict[str, list] = {}
    plays_by_id: dict[str, list] = {}
    try:
        start_date = datetime.strptime(start_text, "%Y-%m-%d").date() if start_text else None
        end_date = datetime.strptime(end_text, "%Y-%m-%d").date() if end_text else None
    except ValueError:
        start_date = None
        end_date = None
    try:
        with PERSISTENT_TRACKMAN_CACHE.lock:
            entries = copy.deepcopy(PERSISTENT_TRACKMAN_CACHE.data.get("api", {}))
    except Exception:
        entries = {}
    for raw_key, item in entries.items():
        if not isinstance(item, dict):
            continue
        value = item.get("value")
        try:
            key_value = json.loads(raw_key)
        except (TypeError, ValueError):
            key_value = []
        request_key = str(key_value[0]) if isinstance(key_value, list) and key_value else raw_key
        if request_key.startswith("POST /api/v1/discovery/game/sessions") and isinstance(value, list):
            for session in value:
                if isinstance(session, dict):
                    session_id = normalize_text(str(session.get("sessionId", "")))
                    if session_id:
                        sessions_by_id.setdefault(session_id, session)
            continue
        match = re.search(r"/api/v1/data/game/(session|balls|plays)/([0-9a-fA-F-]{32,40})", request_key)
        if not match:
            continue
        kind, session_id = match.group(1), match.group(2)
        if kind == "session" and isinstance(value, dict):
            sessions_by_id[session_id] = value
        elif kind == "balls" and isinstance(value, list):
            balls_by_id[session_id] = value
        elif kind == "plays" and isinstance(value, list):
            plays_by_id[session_id] = value
    bundles = []
    for session_id in sorted(set(sessions_by_id) | set(balls_by_id) | set(plays_by_id)):
        session = sessions_by_id.get(session_id, {})
        date_text = normalize_text(str(session.get("gameDateLocal") or session.get("gameDateUtc") or ""))
        if date_text and re.match(r"\d{4}-\d{2}-\d{2}", date_text) and (start_date or end_date):
            try:
                current_date = datetime.strptime(date_text[:10], "%Y-%m-%d").date()
                if start_date and current_date < start_date:
                    continue
                if end_date and current_date > end_date:
                    continue
            except ValueError:
                pass
        bundles.append({
            "session": session,
            "balls": balls_by_id.get(session_id, []),
            "plays": plays_by_id.get(session_id, []),
        })
    return bundles


def trackman_build_cached_player_period_report(
    query: str,
    role: str,
    start_text: str,
    end_text: str,
) -> dict:
    role = "batter" if role == "batter" else "pitcher"
    reports = trackman_cached_game_bundles(start_text, end_text)
    matched: list[tuple[dict, dict]] = []
    for report in reports:
        player_items, _ = trackman_player_balls(report, query, role)
        matched.extend(player_items)
    league = trackman_league_batter_metrics(reports) if role == "batter" else trackman_league_pitcher_metrics(reports)
    return {
        "season": True,
        "player_role": role,
        "year": int(start_text[:4]) if re.match(r"\d{4}", start_text) else datetime.now().year,
        "range_start": start_text,
        "range_end": end_text,
        "query": query,
        "session_count": len(reports),
        "matched": matched,
        "league_metrics": league,
        "warnings": [f"智慧快速模式已先搜尋本機 TrackMan 快取，共 {len(reports)} 場。"],
        "partial": True,
        "session": {"gameDateLocal": f"{start_text} ～ {end_text}", "sessionType": "CachedPlayerReport", "tagSet": "TrackMan"},
        "balls": [ball for ball, _ in matched],
        "plays": [play for _, play in matched if play],
    }


def trackman_extract_person_name(value: object, role: str) -> str:
    if not isinstance(value, dict):
        return ""
    role_obj = value.get(role)
    if isinstance(role_obj, dict):
        for key in ("name", "fullName", "playerName", "displayName"):
            text = normalize_text(str(role_obj.get(key, "")))
            if text:
                return text
    for key in (
        f"{role}.name", f"{role}Name", f"{role}_name", f"{role}FullName",
        f"{role}Fullname", f"{role}DisplayName",
    ):
        text = normalize_text(str(value.get(key, "")))
        if text:
            return text
    return ""


def trackman_walk_cached_payloads() -> list[object]:
    payloads: list[object] = []
    try:
        with PERSISTENT_TRACKMAN_CACHE.lock:
            for item in PERSISTENT_TRACKMAN_CACHE.data.get("api", {}).values():
                if isinstance(item, dict) and "value" in item:
                    payloads.append(copy.deepcopy(item.get("value")))
    except Exception:
        return []
    return payloads


def trackman_cached_player_candidates(role: str = "") -> list[dict]:
    """Return player-name suggestions from local TrackMan cache and aliases only.

    This intentionally never calls TrackMan.  It keeps the search box useful
    without burning API quota or triggering HTTP 429 while the user types.
    """
    role_filter = "batter" if role == "batter" else ("pitcher" if role == "pitcher" else "")
    seen: dict[tuple[str, str], dict] = {}

    def add_candidate(name: str, player_role: str, source: str = "", alias: str = "", number: str = "", priority: int = 50) -> None:
        clean_name = normalize_text(name)
        if not clean_name or clean_name.lower() in {"string", "unknown", "none", "null"}:
            return
        if role_filter and player_role != role_filter:
            return
        clean_number = normalize_text(number).lstrip("#")
        key = (player_role, clean_name.lower())
        item = seen.setdefault(key, {
            "name": clean_name,
            "display_name": clean_name,
            "role": player_role,
            "role_label": "打者" if player_role == "batter" else "投手",
            "source": source,
            "aliases": [],
            "number": clean_number,
            "priority": priority,
            "search": clean_name,
        })
        item["priority"] = min(int(item.get("priority", priority)), priority)
        if clean_number and not item.get("number"):
            item["number"] = clean_number
        if source and source not in item["source"]:
            item["source"] = source if not item["source"] else f"{item['source']}、{source}"
        if alias and alias not in item["aliases"]:
            item["aliases"].append(alias)
        if alias:
            prefix = f"#{item['number']} " if item.get("number") else ""
            item["display_name"] = f"{prefix}{alias}｜{item['name']}"
        search_parts = [item["name"], item.get("display_name", ""), item["source"], item.get("number", ""), f"#{item.get('number', '')}" if item.get("number") else "", *item["aliases"]]
        item["search"] = " ".join(part for part in search_parts if part)

    # Built-in / manually configured aliases let Chinese input show English choices
    # without guessing transliterations.
    for chinese_name, names in load_trackman_aliases().items():
        alias_role = TRACKMAN_BUILTIN_ALIAS_ROLES.get(chinese_name)
        target_roles = [alias_role] if alias_role else ["pitcher", "batter"]
        number_aliases = [normalize_text(name).lstrip("#") for name in names if normalize_text(name).lstrip("#").isdigit()]
        number = number_aliases[0] if number_aliases else ""
        for priority, english_name in enumerate(names):
            clean = normalize_text(english_name)
            if clean.startswith("#") or clean.isdigit():
                continue
            for candidate_role in target_roles:
                add_candidate(clean, candidate_role, "姓名對照", chinese_name, number, priority)

    def walk(value: object) -> None:
        if isinstance(value, dict):
            pitcher_name = trackman_extract_person_name(value, "pitcher")
            batter_name = trackman_extract_person_name(value, "batter")
            if pitcher_name:
                add_candidate(pitcher_name, "pitcher", "本機快取")
            if batter_name:
                add_candidate(batter_name, "batter", "本機快取")
            for child in value.values():
                if isinstance(child, (dict, list)):
                    walk(child)
        elif isinstance(value, list):
            for child in value:
                if isinstance(child, (dict, list)):
                    walk(child)

    for payload in trackman_walk_cached_payloads():
        walk(payload)

    candidates = list(seen.values())
    candidates.sort(key=lambda item: (item["role"], int(item.get("priority", 50)), item["name"].split(",")[-1].strip(), item["name"]))
    return candidates

# Commonly mistyped CPBL registered names. More aliases can be added here.
NAME_ALIASES = {"許峻揚": "許峻暘", "獅蒂芬": "獅帝芬"}

# Official record-system Acnt values.  These are the IDs returned by POS001
# and used directly by BBR4710; names are never re-searched for these players.
OFFICIAL_PLAYER_IDS = {
    # 台鋼雄鷹一軍投手（2026-07-01）
    "謝葆錡": "0000006917", "林詩翔": "0000006949",
    "陳宇宏": "0000006833", "李欣穎": "0000006918",
    "施子謙": "0000002348", "艾速特": "0000007053",
    "黃群": "0000006982", "韋宏亮": "0000007580",
    "陳柏清": "0000006832", "許峻暘": "0000005285",
    "坎南": "0000007570",
    # 統一7-ELEVEn獅一軍捕手、內野手、外野手（2026-07-01）
    "張翔": "0000006716", "柯育民": "0000003645",
    "潘磊": "0000006843", "陳重羽": "0000002298",
    "何恆佑": "0000006213", "許哲晏": "0000005306",
    "陳鏞基": "0000002661", "王翾祐": "0000007605",
    "潘傑楷": "0000002707", "林泓弦": "0000007071",
    "陳聖平": "0000007268", "李丞齡": "0000004641",
    "邱智呈": "0000005531", "陳傑憲": "0000001804",
    "蘇智傑": "0000001474", "田子杰": "0000006847",
    # Previously requested verified players
    "王柏融": "0000000935", "邱浩鈞": "0000000998",
    # 樂天桃猿投手；紀錄系統另有同名人員，必須以 Acnt 區分。
    "陳柏豪": "0000000779",
    # 統一獅外籍投手；常見誤植為「獅蒂芬」。
    "獅帝芬": "0000007597",
}

class FormParser(HTMLParser):
    """Collect the first HTML form's successful controls and defaults."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.in_form = False
        self.seen_form = False
        self.action = ""
        self.method = "post"
        self.values: dict[str, str] = {}
        self.select: dict | None = None
        self.option: dict | None = None

    def handle_starttag(self, tag: str, attrs_list: list[tuple[str, str | None]]) -> None:
        attrs = {k.lower(): (v or "") for k, v in attrs_list}
        if tag == "form" and not self.seen_form:
            self.in_form = self.seen_form = True
            self.action = attrs.get("action", "")
            self.method = attrs.get("method", "post").lower()
            return
        if not self.in_form:
            return
        if tag == "input":
            name = attrs.get("name", "")
            kind = attrs.get("type", "text").lower()
            # Disabled controls are not successful HTML form controls and a
            # real browser never includes them in the POST body. CPBL marks
            # all player picker fields disabled; posting those fields during
            # an unrelated ASP.NET postback causes the server to reject it.
            if "disabled" in attrs or not name or kind in {"button", "submit", "reset", "image", "file"}:
                return
            if kind in {"checkbox", "radio"} and "checked" not in attrs:
                return
            self.values[name] = attrs.get("value", "on" if kind in {"checkbox", "radio"} else "")
        elif tag == "select":
            self.select = None if "disabled" in attrs else {"name": attrs.get("name", ""), "options": []}
        elif tag == "option" and self.select is not None:
            self.option = {
                "value": attrs.get("value", ""),
                "has_value": "value" in attrs,
                "selected": "selected" in attrs,
                "text": [],
            }

    def handle_data(self, data: str) -> None:
        if self.option is not None:
            self.option["text"].append(data)

    def handle_endtag(self, tag: str) -> None:
        if tag == "option" and self.option is not None and self.select is not None:
            text_value = "".join(self.option["text"]).strip()
            # `<option value="">全部</option>` submits an empty string. Only
            # fall back to visible text when the value attribute is absent.
            value = self.option["value"] if self.option["has_value"] else text_value
            self.select["options"].append((value, self.option["selected"]))
            self.option = None
        elif tag == "select" and self.select is not None:
            name = self.select["name"]
            options = self.select["options"]
            chosen = next((value for value, selected in options if selected), options[0][0] if options else "")
            if name:
                self.values[name] = chosen
            self.select = None
        elif tag == "form" and self.in_form:
            self.in_form = False


class RowParser(HTMLParser):
    """Extract direct cells for every table row, including nested tables."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.stack: list[dict] = []
        self.rows: list[list[str]] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag == "tr":
            self.stack.append({"cells": [], "cell": None})
        elif tag in {"td", "th"} and self.stack:
            self.stack[-1]["cell"] = []
        elif tag == "br" and self.stack and self.stack[-1]["cell"] is not None:
            self.stack[-1]["cell"].append(" ")

    def handle_data(self, data: str) -> None:
        if self.stack and self.stack[-1]["cell"] is not None:
            self.stack[-1]["cell"].append(data)

    def handle_endtag(self, tag: str) -> None:
        if tag in {"td", "th"} and self.stack and self.stack[-1]["cell"] is not None:
            value = normalize_text("".join(self.stack[-1]["cell"]))
            self.stack[-1]["cells"].append(value)
            self.stack[-1]["cell"] = None
        elif tag == "tr" and self.stack:
            row = self.stack.pop()["cells"]
            if row:
                self.rows.append(row)


class PublicPlayerParser(HTMLParser):
    """Read official player names and account IDs from CPBL team pages."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.current_account = ""
        self.current_text: list[str] = []
        self.players: dict[str, set[str]] = {}

    def handle_starttag(self, tag: str, attrs_list: list[tuple[str, str | None]]) -> None:
        if tag != "a":
            return
        attrs = {key.lower(): (value or "") for key, value in attrs_list}
        match = re.search(r"(?:^|/)team/person\?(?:[^#]*&)?acnt=(\d{6,12})", attrs.get("href", ""), re.I)
        if match:
            self.current_account = match.group(1)
            self.current_text = []

    def handle_data(self, data: str) -> None:
        if self.current_account:
            self.current_text.append(data)

    def handle_endtag(self, tag: str) -> None:
        if tag == "a" and self.current_account:
            name = normalize_player_name("".join(self.current_text))
            if name:
                self.players.setdefault(name, set()).add(self.current_account)
            self.current_account = ""
            self.current_text = []


class PublicRosterParser(HTMLParser):
    """Read active roster players, position groups, and account IDs."""

    def __init__(self, club: str, level: str = "一軍") -> None:
        super().__init__(convert_charrefs=True)
        self.club = club
        self.level = level
        self.position = ""
        self.current_account = ""
        self.current_text: list[str] = []
        self.players: list[dict[str, str]] = []
        self.last_player: dict[str, str] | None = None

    def _set_position_from_text(self, text: str) -> None:
        compact = normalize_text(text)
        for position in ("投手", "捕手", "內野手", "外野手"):
            if position in compact:
                self.position = position
                return

    def handle_starttag(self, tag: str, attrs_list: list[tuple[str, str | None]]) -> None:
        if tag != "a":
            return
        attrs = {key.lower(): (value or "") for key, value in attrs_list}
        match = re.search(r"(?:^|/)team/person\?(?:[^#]*&)?acnt=(\d{6,12})", attrs.get("href", ""), re.I)
        if match:
            self.current_account = match.group(1)
            self.current_text = []

    def handle_data(self, data: str) -> None:
        if self.current_account:
            self.current_text.append(data)
        else:
            self._set_position_from_text(data)
            value = normalize_text(data)
            if self.last_player is not None and re.fullmatch(r"\d{1,3}", value):
                self.last_player["number"] = value
                self.last_player = None

    def handle_endtag(self, tag: str) -> None:
        if tag == "a" and self.current_account:
            name = normalize_player_name("".join(self.current_text))
            if name and self.position:
                player = {
                    "team": self.club,
                    "team_name": PUBLIC_TEAMS.get(self.club, self.club),
                    "level": self.level,
                    "position": self.position,
                    "name": name,
                    "number": "",
                    "account": self.current_account,
                }
                self.players.append(player)
                self.last_player = player
            self.current_account = ""
            self.current_text = []


def normalize_text(value: str) -> str:
    return re.sub(r"\s+", " ", html.unescape(value).replace("\xa0", " ")).strip()


def normalize_player_name(value: str) -> str:
    """Remove CPBL roster annotations that are not part of a player's name."""
    return re.sub(r"^[*✽◎#＃]+", "", normalize_text(value)).strip()


def player_name_key(value: object) -> str:
    """A stricter comparison key for names coming from roster vs box-score tables."""
    return re.sub(r"[\s·・．.、,，\-－_#＃*◎✽]+", "", normalize_player_name(str(value or "")))


def parse_form(source: str) -> tuple[dict[str, str], str, str]:
    parser = FormParser()
    parser.feed(source)
    return parser.values, parser.action, parser.method


def parse_rows(source: str) -> list[list[str]]:
    parser = RowParser()
    parser.feed(source)
    return parser.rows


@dataclass
class Player:
    requested_name: str
    canonical_name: str
    account: str
    number: str = ""


@dataclass
class Roster:
    players: list[dict[str, str]]
    loaded_at: float


class CPBLClient:
    def __init__(self) -> None:
        self.cookies = CookieJar()
        bundled_cafile = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cacert.pem")
        cafile = bundled_cafile if os.path.exists(bundled_cafile) else (
            "/etc/ssl/cert.pem" if os.path.exists("/etc/ssl/cert.pem") else None
        )
        context = ssl.create_default_context(cafile=cafile)
        self.opener = build_opener(HTTPCookieProcessor(self.cookies), HTTPSHandler(context=context))
        # Public roster pages never receive record-system credentials. Some
        # macOS Python installations cannot build CPBL's public certificate
        # chain, so keep a narrowly scoped last-resort opener for those public
        # GET requests only. Login and report requests always use `self.opener`.
        public_context = ssl.create_default_context(cafile=cafile)
        self.public_cookies = CookieJar()
        self.public_opener = build_opener(
            HTTPCookieProcessor(self.public_cookies), HTTPSHandler(context=public_context)
        )
        self.public_fallback_opener = build_opener(
            HTTPCookieProcessor(self.public_cookies), HTTPSHandler(context=ssl._create_unverified_context())
        )
        self.login_form: dict[str, str] = {}
        self.captcha = b""
        self.captcha_type = "image/jpeg"
        self.logged_in = False
        self.player_cache: dict[str, Player] = {}
        self.public_player_index: dict[str, set[str]] | None = None
        self.roster_cache: Roster | None = None
        # Official reports are immutable for the same players/level/year
        # range during a working session.  Reusing them makes overlapping and
        # repeated batch queries return immediately without contacting CPBL.
        self.matchup_cache: dict[tuple[str, str, str, int, int], list[list[str]]] = {}
        self.matchup_cache_lock = threading.Lock()
        self.starter_cache = GLOBAL_PITCHER_REPORT_CACHE
        self.starter_cache_lock = GLOBAL_PITCHER_REPORT_CACHE_LOCK
        self.pitcher_role_cache: dict[tuple[str, int], tuple[float, list[dict]]] = {}
        self.last_hawks_game_dates: list[datetime] = []
        self.hawks_batting_cache: dict[tuple[int, str, bool, str], list[dict]] = {}
        self.schedule_cache = GLOBAL_SCHEDULE_CACHE
        self.schedule_cache_lock = GLOBAL_SCHEDULE_CACHE_LOCK
        self.box_score_cache = GLOBAL_BOX_SCORE_CACHE
        self.box_score_cache_lock = GLOBAL_BOX_SCORE_CACHE_LOCK
        self.command_center_cache = GLOBAL_COMMAND_CENTER_CACHE
        self.command_center_cache_lock = GLOBAL_COMMAND_CENTER_CACHE_LOCK
        self.team_vs_hawks_cache = GLOBAL_TEAM_VS_HAWKS_CACHE
        self.team_vs_hawks_cache_lock = GLOBAL_TEAM_VS_HAWKS_CACHE_LOCK
        self.debug_reports: list[tuple[str, str]] = []

    def pitcher_roles_for_team(self, club: str, year: int) -> list[dict]:
        """Classify current pitchers from CPBL's official GS/relief counts."""
        if club not in PUBLIC_TEAMS:
            raise RuntimeError("球隊代碼不正確。")
        key = (club, year)
        cached = self.pitcher_role_cache.get(key)
        if cached and time.time() - cached[0] < 1800:
            return cached[1]
        roster = self.load_active_roster()
        pitchers = [
            player for player in roster.players
            if player["team"] == club and player.get("level") == "一軍" and player["position"] == "投手"
        ]

        def load(player: dict[str, str]) -> dict:
            worker = self._query_worker()
            try:
                _, source = worker._public_text(f"https://cpbl.com.tw/team/person?acnt={player['account']}")
                rows = parse_rows(source)
                nationality = ""
                for profile_row in rows:
                    cells = [normalize_text(cell) for cell in profile_row]
                    for cell_index, cell in enumerate(cells):
                        label = cell.replace("：", "").replace(":", "").strip()
                        if label not in {"國籍", "國家", "本外籍"}:
                            continue
                        nationality = next(
                            (value for value in cells[cell_index + 1:] if value and value not in {"國籍", "國家", "本外籍"}),
                            "",
                        )
                        break
                    if nationality:
                        break
                native_markers = ("台灣", "中華民國", "臺灣", "本國", "本土", "TWN", "Taiwan")
                foreign_markers = ("外籍", "外國", "美國", "日本", "多明尼加", "委內瑞拉", "墨西哥", "古巴", "波多黎各", "巴拿馬", "韓國", "澳洲", "USA", "Japan")
                is_foreign = bool(nationality) and (
                    any(marker.lower() in nationality.lower() for marker in foreign_markers)
                    and not any(marker.lower() in nationality.lower() for marker in native_markers)
                )
                header_at, indexes = -1, {}
                for row_index, row in enumerate(rows):
                    cells = [normalize_text(cell).replace(" ", "") for cell in row]
                    if "年度" in cells and "先發" in cells and "後援" in cells:
                        header_at = row_index
                        indexes = {label: cells.index(label) for label in ("年度", "先發", "後援")}
                        break
                starts = reliefs = 0
                if header_at >= 0:
                    for row in rows[header_at + 1:]:
                        if len(row) <= max(indexes.values()):
                            continue
                        row_year = normalize_text(row[indexes["年度"]])
                        if row_year == str(year):
                            starts = self._stat_number(row[indexes["先發"]])
                            reliefs = self._stat_number(row[indexes["後援"]])
                            break
                role = "先發投手" if starts > reliefs else ("後援投手" if starts + reliefs > 0 else "未分類")
                return {"account": player["account"], "starts": starts, "reliefs": reliefs, "role": role,
                        "is_foreign": is_foreign, "nationality": nationality}
            except Exception:
                return {"account": player["account"], "starts": 0, "reliefs": 0, "role": "未分類",
                        "is_foreign": False, "nationality": ""}

        with ThreadPoolExecutor(max_workers=min(4, max(1, len(pitchers)))) as executor:
            results = list(executor.map(load, pitchers))
        self.pitcher_role_cache[key] = (time.time(), results)
        return results

    def _query_worker(self) -> "CPBLClient":
        """Create an isolated HTTP worker that reuses this authenticated session.

        urllib's opener and CookieJar are not safe to mutate from several
        threads.  Each worker therefore gets its own cookie jar/opener, while
        immutable lookup data and the matchup cache remain shared.
        """
        worker = CPBLClient()
        for cookie in self.cookies:
            worker.cookies.set_cookie(copy.copy(cookie))
        worker.logged_in = self.logged_in
        worker.player_cache = self.player_cache
        worker.public_player_index = self.public_player_index
        worker.roster_cache = self.roster_cache
        worker.matchup_cache = self.matchup_cache
        worker.matchup_cache_lock = self.matchup_cache_lock
        worker.starter_cache = self.starter_cache
        worker.starter_cache_lock = self.starter_cache_lock
        worker.schedule_cache = self.schedule_cache
        worker.schedule_cache_lock = self.schedule_cache_lock
        worker.box_score_cache = self.box_score_cache
        worker.box_score_cache_lock = self.box_score_cache_lock
        worker.command_center_cache = self.command_center_cache
        worker.command_center_cache_lock = self.command_center_cache_lock
        worker.team_vs_hawks_cache = self.team_vs_hawks_cache
        worker.team_vs_hawks_cache_lock = self.team_vs_hawks_cache_lock
        worker.debug_reports = self.debug_reports
        return worker

    def _load_public_player_index(self) -> dict[str, set[str]]:
        if self.public_player_index is not None:
            return self.public_player_index
        index: dict[str, set[str]] = {}
        for team_url in PUBLIC_TEAM_URLS:
            try:
                _, source = self._public_text(team_url)
            except RuntimeError:
                continue
            parser = PublicPlayerParser()
            parser.feed(source)
            for name, accounts in parser.players.items():
                index.setdefault(name, set()).update(accounts)
        self.public_player_index = index
        return index

    def load_active_roster(self, force: bool = False) -> Roster:
        """Load current public CPBL roster list from all six team pages."""
        if self.roster_cache is not None and not force and time.time() - self.roster_cache.loaded_at < 3600:
            return self.roster_cache
        players_by_account: dict[str, dict[str, str]] = {}
        failed_teams: list[str] = []

        def load_club(club: str) -> tuple[str, list[tuple[str, str]], list[str]]:
            """Fetch explicit A/D roster pages with an isolated public opener."""
            worker = self._query_worker()
            team_url = f"https://cpbl.com.tw/team?ClubNo={club}"
            try:
                _, first_source = worker._public_text(team_url)
            except RuntimeError as exc:
                return club, [], [f"{PUBLIC_TEAMS[club]}（{exc}）"]
            first_form, action, _ = parse_form(first_source)
            sources: list[tuple[str, str]] = []
            errors: list[str] = []
            for level, kind_code in (("一軍", "A"), ("二軍", "D")):
                level_form = dict(first_form)
                level_form.update({"ClubNo": club, "KindCode": kind_code})
                try:
                    _, level_source = worker._public_text(
                        urljoin(team_url, action or "/team"), level_form, team_url
                    )
                    sources.append((level, level_source))
                except RuntimeError as exc:
                    # The initial team page is normally the A roster. Keep it
                    # as a narrow fallback if the explicit A postback fails.
                    if kind_code == "A" and first_form.get("KindCode", "A") in {"", "A"}:
                        sources.append((level, first_source))
                    else:
                        errors.append(f"{PUBLIC_TEAMS[club]}{level}（{exc}）")
            return club, sources, errors

        with ThreadPoolExecutor(max_workers=4, thread_name_prefix="roster-refresh") as executor:
            club_results = list(executor.map(load_club, PUBLIC_TEAMS))

        for club, sources, errors in club_results:
            failed_teams.extend(errors)
            for level, source in sources:
                try:
                    parser = PublicRosterParser(club, level)
                    parser.feed(source)
                    if not parser.players:
                        failed_teams.append(f"{PUBLIC_TEAMS[club]}{level}（官網頁面未解析到球員）")
                    for player in parser.players:
                        current = players_by_account.get(player["account"])
                        if current is None:
                            players_by_account[player["account"]] = player
                        elif level == "一軍" and current.get("level") != "一軍":
                            # A player can temporarily appear on both official
                            # pages during a transaction. The first-team page
                            # is authoritative for the picker.
                            players_by_account[player["account"]] = player
                        elif not current.get("number") and player.get("number"):
                            current["number"] = player["number"]
                except Exception as exc:
                    failed_teams.append(f"{PUBLIC_TEAMS[club]}{level}（解析失敗：{exc}）")
        players = list(players_by_account.values())
        position_order = {"投手": 0, "捕手": 1, "內野手": 2, "外野手": 3}
        players.sort(key=lambda item: (
            list(PUBLIC_TEAMS).index(item["team"]), position_order.get(item["position"], 9),
            0 if item["level"] == "一軍" else 1,
            int(item["number"]) if item.get("number", "").isdigit() else 999, item["name"],
        ))
        # Never cache an empty or incomplete list as a successful refresh.
        # This makes a CPBL URL/layout change visible instead of silently
        # showing every team's picker as empty.
        if failed_teams:
            detail = "、".join(failed_teams)
            raise RuntimeError(f"現役名單載入不完整：{detail}")
        if not players:
            raise RuntimeError("中職官網未回傳任何現役球員，請稍後重新整理。")
        self.roster_cache = Roster(players, time.time())

        # Reuse the roster as the official-name index for manual fallback.
        index: dict[str, set[str]] = {}
        for player in players:
            index.setdefault(player["name"], set()).add(player["account"])
        if index:
            self.public_player_index = index
        return self.roster_cache

    def players_from_accounts(self, accounts: list[str], allowed_positions: set[str] | None = None) -> list[Player]:
        roster = self.load_active_roster()
        by_account = {player["account"]: player for player in roster.players}
        selected: list[Player] = []
        missing: list[str] = []
        for account in accounts:
            account = normalize_text(account)
            player = by_account.get(account)
            if not player:
                missing.append(account)
                continue
            if allowed_positions and player["position"] not in allowed_positions:
                raise RuntimeError(f"{player['name']} 不是此欄位可選的位置。")
            selected.append(Player(player["name"], player["name"], player["account"], player.get("number", "")))
        if missing:
            raise RuntimeError(f"找不到已選球員編號：{', '.join(missing)}，請重新整理球員清單後再選。")
        return selected

    @staticmethod
    def _player_candidates(source: str, search_name: str) -> dict[str, str]:
        """Parse every matching POS001 row, independent of its table layout."""
        candidates: dict[str, str] = {}
        decoded_html = html.unescape(source)
        for match in re.finditer(
            r"(?:javascript:)?doBackX\s*\(\s*['\"]([^'\"]+)['\"]\s*\)",
            decoded_html,
            re.I,
        ):
            parts = [normalize_text(part) for part in match.group(1).split("|")]
            if len(parts) < 3:
                continue
            canonical = normalize_player_name(parts[1])
            account = parts[2] or parts[0]
            if canonical == search_name and re.fullmatch(r"\d{6,12}", account):
                candidates[account] = canonical
        for row in parse_rows(source):
            account = next(
                (
                    match.group(0)
                    for cell in row
                    if (match := re.search(r"(?<!\d)\d{6,12}(?!\d)", cell))
                ),
                "",
            )
            if account and any(normalize_player_name(cell) == search_name for cell in row):
                candidates[account] = search_name
        return candidates

    def _request(
        self,
        url: str,
        data: dict[str, str] | None = None,
        form_encoding: str = "utf-8",
        referer: str | None = None,
    ) -> tuple[str, bytes, str]:
        payload = urlencode(data, encoding=form_encoding).encode("ascii") if data is not None else None
        headers = {
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0 Safari/537.36",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "zh-TW,zh;q=0.9",
            "Referer": referer or url,
        }
        if payload is not None:
            # A normal HTML form POST. Do not add a charset parameter.
            headers["Content-Type"] = "application/x-www-form-urlencoded"
            parsed_url = urlparse(url)
            headers["Origin"] = f"{parsed_url.scheme}://{parsed_url.netloc}"
            headers["Sec-Fetch-Site"] = "same-origin"
            headers["Sec-Fetch-Mode"] = "navigate"
            headers["Sec-Fetch-User"] = "?1"
            headers["Sec-Fetch-Dest"] = "document"
        last_error: BaseException | None = None
        for attempt in range(3):
            request = Request(url, data=payload, headers=headers)
            try:
                with self.opener.open(request, timeout=35) as response:
                    return response.geturl(), response.read(), response.headers.get("Content-Type", "")
            except HTTPError as exc:
                raise RuntimeError(f"CPBL 回應錯誤：HTTP {exc.code}") from exc
            except (URLError, TimeoutError, ssl.SSLError, ConnectionError) as exc:
                last_error = exc
                reason = exc.reason if isinstance(exc, URLError) else exc
                text = str(reason).lower()
                transient = isinstance(reason, (TimeoutError, ssl.SSLError, ConnectionError)) or any(
                    marker in text for marker in ("timed out", "timeout", "connection reset", "temporarily unavailable", "remote end closed")
                )
                if transient and attempt < 2:
                    time.sleep(0.5 * (attempt + 1))
                    continue
                break
        reason = last_error.reason if isinstance(last_error, URLError) else last_error
        raise RuntimeError(f"無法連線 CPBL（已自動重試 3 次）：{reason}") from last_error

    def _text(
        self,
        url: str,
        data: dict[str, str] | None = None,
        form_encoding: str = "utf-8",
        referer: str | None = None,
    ) -> tuple[str, str]:
        final_url, raw, content_type = self._request(url, data, form_encoding, referer)
        match = re.search(r"charset=([\w-]+)", content_type, re.I)
        encoding = match.group(1) if match else "utf-8"
        return final_url, raw.decode(encoding, "replace")

    def _public_text(
        self, url: str, data: dict[str, str] | None = None, referer: str | None = None
    ) -> tuple[str, str]:
        """Fetch a CPBL public roster page without record-system cookies."""
        payload = urlencode(data, encoding="utf-8").encode("ascii") if data is not None else None
        headers = {
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0 Safari/537.36",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "zh-TW,zh;q=0.9",
            "Referer": referer or url,
        }
        if payload is not None:
            headers["Content-Type"] = "application/x-www-form-urlencoded"
            headers["Origin"] = "https://cpbl.com.tw"
        last_error: BaseException | None = None
        for attempt in range(3):
            request = Request(url, data=payload, headers=headers)
            try:
                try:
                    response = self.public_opener.open(request, timeout=35)
                except URLError as exc:
                    reason = exc.reason
                    if not isinstance(reason, ssl.SSLCertVerificationError) and "CERTIFICATE_VERIFY_FAILED" not in str(reason):
                        raise
                    # CPBL public roster only: no login cookies or submitted data.
                    response = self.public_fallback_opener.open(request, timeout=35)
                with response:
                    raw = response.read()
                    content_type = response.headers.get("Content-Type", "")
                    final_url = response.geturl()
                break
            except HTTPError as exc:
                raise RuntimeError(f"CPBL 公開名單回應錯誤：HTTP {exc.code}") from exc
            except (URLError, TimeoutError, ssl.SSLError, ConnectionError) as exc:
                last_error = exc
                reason = exc.reason if isinstance(exc, URLError) else exc
                text = str(reason).lower()
                transient = isinstance(reason, (TimeoutError, ssl.SSLError, ConnectionError)) or any(
                    marker in text for marker in ("timed out", "timeout", "connection reset", "temporarily unavailable", "remote end closed")
                )
                if transient and attempt < 2:
                    time.sleep(0.5 * (attempt + 1))
                    continue
                raise RuntimeError(f"無法連線 CPBL 公開名單：{reason}") from exc
        else:
            reason = last_error.reason if isinstance(last_error, URLError) else last_error
            raise RuntimeError(f"無法連線 CPBL 公開名單（已自動重試 3 次）：{reason}") from last_error
        match = re.search(r"charset=([\w-]+)", content_type, re.I)
        encoding = match.group(1) if match else "utf-8"
        return final_url, raw.decode(encoding, "replace")

    def refresh_captcha(self) -> None:
        _, login_html = self._text(LOGIN_URL)
        self.login_form, _, _ = parse_form(login_html)
        _, self.captcha, self.captcha_type = self._request(f"{CAPTCHA_URL}?rnd={time.time_ns()}")

    def login(self, account: str, password: str, captcha: str) -> None:
        if not self.login_form:
            self.refresh_captcha()
        data = dict(self.login_form)
        data.update(
            {
                "__EVENTTARGET": "LOGIN_BTN",
                "__EVENTARGUMENT": "",
                "M_PORTAL_LOGIN_ACNT": account.strip().upper(),
                "M_PASSWORD": password,
                "M_IMAGE_PROOF": captcha.strip().upper(),
            }
        )
        # A successful login returns JavaScript that opens MainFrame.aspx in a
        # popup. urllib intentionally does not execute JavaScript, so redirects
        # and response text are not reliable success signals. Probe the actual
        # report instead; this also confirms that the account has permission.
        self._text(LOGIN_URL, data)
        _, report_html = self._text(REPORT_URL)
        report_markers = ("Q_YEAR_S2", "Q_HITTER_ACNT", "QUERY_BTN1")
        if not all(marker in report_html for marker in report_markers):
            self.logged_in = False
            self.refresh_captcha()
            raise RuntimeError("登入未成功，請重新確認帳號、密碼與最新一張驗證碼。")
        self.logged_in = True

    def resolve_player(self, requested_name: str) -> Player:
        requested_name = normalize_player_name(requested_name)
        if requested_name in self.player_cache:
            return self.player_cache[requested_name]
        search_name = normalize_player_name(NAME_ALIASES.get(requested_name, requested_name))

        official_account = OFFICIAL_PLAYER_IDS.get(search_name)
        if official_account:
            player = Player(requested_name, search_name, official_account)
            self.player_cache[requested_name] = player
            return player

        # Current players are resolved from the public CPBL six-team rosters.
        # Their Acnt values are the same official IDs used by the record system,
        # so this avoids POS001's unreliable Chinese-name postback entirely.
        public_accounts = self._load_public_player_index().get(search_name, set())
        if len(public_accounts) == 1:
            player = Player(requested_name, search_name, next(iter(public_accounts)))
            self.player_cache[requested_name] = player
            return player
        if len(public_accounts) > 1:
            raise RuntimeError(f"「{requested_name}」對應多位現役球員，請洽管理者加入人員編號。")

        _, initial_html = self._text(PLAYER_URL)
        form, action, _ = parse_form(initial_html)
        # ASP.NET validates the complete submitted state.  Do not discard the
        # Crystal/hidden fields: some CPBL server nodes silently ignore the
        # query when any of them is absent.
        form.update({
            "Q_CH_NAME": search_name,
            "QUERY_BTN1": "查詢",
            "__EVENTTARGET": "",
            "__EVENTARGUMENT": "",
        })
        post_url = urljoin(PLAYER_URL, action or PLAYER_URL)
        _, result_html = self._text(post_url, form, "utf-8", PLAYER_URL)
        candidates = self._player_candidates(result_html, search_name)

        # Backup path: ask POS001 for its whole personnel index and match
        # locally. This avoids name-filter quirks on older CPBL server nodes.
        if not candidates:
            _, index_html = self._text(PLAYER_URL)
            index_form, index_action, _ = parse_form(index_html)
            index_form.update({
                "Q_CH_NAME": "",
                "Q_OJOB_STATUS": "",
                "PC$PageSize": "5000",
                "PC$PageNo": "1",
                "QUERY_BTN1": "查詢",
                "__EVENTTARGET": "",
                "__EVENTARGUMENT": "",
            })
            index_url = urljoin(PLAYER_URL, index_action or PLAYER_URL)
            _, index_result = self._text(index_url, index_form, "utf-8", PLAYER_URL)
            candidates = self._player_candidates(index_result, search_name)
        if not candidates:
            raise RuntimeError(f"找不到球員「{requested_name}」，請確認系統登錄字形。")
        if len(candidates) > 1:
            raise RuntimeError(f"「{requested_name}」對應多位球員，請改用完整且正確的姓名。")
        account, canonical = next(iter(candidates.items()))
        player = Player(requested_name, canonical, account)
        self.player_cache[requested_name] = player
        return player

    def _discover_record_report_urls(self, report_code: str, group_code: str = "") -> list[str]:
        """Find the actual report URL from the logged-in record-system menu.

        CPBL report filenames are not fully stable across report families.  Instead
        of hardcoding one guessed path, scan MainFrame/menu sources for the target
        report code and use the exact href/script URL when available.
        """
        found: list[str] = []
        visited: set[str] = set()
        queue = [MAIN_FRAME_URL]
        scanned_sources: list[tuple[str, str]] = []

        def add_candidate(raw_url: str, base_url: str) -> None:
            raw_url = html.unescape(normalize_text(raw_url))
            if not raw_url or raw_url.startswith(("javascript:", "#")):
                return
            absolute = urljoin(base_url, raw_url)
            if absolute not in found:
                found.append(absolute)

        while queue and len(visited) < 48:
            page_url = queue.pop(0)
            if page_url in visited:
                continue
            visited.add(page_url)
            try:
                _, source = self._text(page_url)
            except RuntimeError:
                continue
            scanned_sources.append((page_url, source))
            for match in re.finditer(
                rf"""(?:href|src)\s*=\s*(['"])([^'"]*{re.escape(report_code)}[^'"]*)\1""",
                source,
                re.I,
            ):
                add_candidate(match.group(2), page_url)
            for match in re.finditer(
                rf"""['"]([^'"]*{re.escape(report_code)}[^'"]*\.aspx(?:\?[^'"]*)?)['"]""",
                source,
                re.I,
            ):
                add_candidate(match.group(1), page_url)
            for match in re.finditer(r"""(?:href|src)\s*=\s*(['"])([^'"]+)\1""", source, re.I):
                linked = html.unescape(normalize_text(match.group(2)))
                if not linked or linked.startswith(("javascript:", "#")):
                    continue
                linked_url = urljoin(page_url, linked)
                lowered = linked_url.lower()
                parsed = urlparse(linked_url)
                if linked_url not in visited and len(queue) < 40 and parsed.netloc.endswith("record.cpbl.com.tw") and (
                    ".aspx" in lowered or "menu" in lowered or "main" in lowered or "application" in lowered
                ):
                    queue.append(linked_url)

        if not found:
            snippet_lines = [f"# {report_code} 報表網址探索", "", "## 已掃描頁面"]
            snippet_lines.extend(f"- {url}" for url, _ in scanned_sources)
            for url, source in scanned_sources:
                if report_code[:3] in source:
                    snippet = re.sub(r"\s+", " ", source[:20000])
                    snippet_lines.extend(["", f"## {url} 片段", snippet[:4000]])
            self.debug_reports = [
                item for item in self.debug_reports
                if item[0] != f"{report_code.lower()}_url_discovery.txt"
            ]
            self.debug_reports.append((f"{report_code.lower()}_url_discovery.txt", "\n".join(snippet_lines)))

        fallbacks = []
        if group_code:
            fallbacks.extend([
                urljoin(BASE_URL, f"Application/BBR/{group_code}/{report_code}_01.aspx"),
                urljoin(BASE_URL, f"Application/BBR/{group_code}/{report_code}.aspx"),
                urljoin(BASE_URL, f"Application/BBR/{group_code}/{report_code}_1.aspx"),
            ])
        # Do not add /Application/BBR/{report_code}.aspx here.  That broad
        # fallback is known to 404 for BBR4360 and hides the real issue from
        # diagnostics.  If CPBL moves the report, the menu discovery above should
        # surface the actual path.
        return list(dict.fromkeys(found + fallbacks))

    def query_matchup(
        self, hitter: Player, pitcher: Player, kind: str, year_start: int, year_end: int
    ) -> list[list[str]]:
        cache_key = (hitter.account, pitcher.account, kind, year_start, year_end)
        with self.matchup_cache_lock:
            cached = self.matchup_cache.get(cache_key)
        if cached is not None:
            return cached
        _, initial_html = self._text(REPORT_URL)
        form, action, _ = parse_form(initial_html)
        safe_name = re.sub(r"[^0-9A-Za-z_-]", "_", pitcher.account)
        # Keep diagnostics bounded: a 200-pair request used to retain over a
        # thousand full HTML pages and noticeably slow the browser/server.
        if len(self.debug_reports) < 24:
            self.debug_reports.append((f"initial_{safe_name}_{kind}.html", initial_html))

        def submit_stage(stage: str, changes: dict[str, str], event_target: str) -> str:
            nonlocal form, action
            form.update(changes)
            form.pop("QUERY_BTN1", None)
            form["__EVENTTARGET"] = event_target
            form["__EVENTARGUMENT"] = ""
            post_url = urljoin(REPORT_URL, action or REPORT_URL)
            _, source = self._text(post_url, form, "utf-8", REPORT_URL)
            if len(self.debug_reports) < 24:
                self.debug_reports.append((f"stage_{safe_name}_{kind}_{stage}.html", source))
            if "getMessage('403')" in source or 'getMessage("403")' in source or "系統發生錯誤" in source:
                raise RuntimeError(
                    f"中職系統在「{stage}」階段拒絕查詢"
                    f"（{hitter.canonical_name} 對 {pitcher.canonical_name}，錯誤 403），請下載診斷檔。"
                )
            form, action, _ = parse_form(source)
            return source

        # These selects use ASP.NET onchange postbacks. Reproduce the official
        # browser sequence so each new value receives a matching ViewState.
        if form.get("Q_YEAR_S2") != str(year_start):
            submit_stage("year_start", {"Q_YEAR_S2": str(year_start)}, "Q_YEAR_S2")
        if form.get("Q_YEAR_E2") != str(year_end):
            submit_stage("year_end", {"Q_YEAR_E2": str(year_end)}, "Q_YEAR_E2")
        if form.get("Q_KIND_CODE") != kind:
            submit_stage("kind", {"Q_KIND_CODE": kind}, "Q_KIND_CODE")

        # The official player picker calls ReSetOpen after returning a player.
        # Directly posting the final query skips that state transition and is
        # rejected by the report server.
        player_values = {
            "Q_HITTER_NAME": hitter.canonical_name,
            "Q_HITTER_ACNT": hitter.account,
            "Q_PITCHER_NAME": pitcher.canonical_name,
            "Q_PITCHER_ACNT": pitcher.account,
        }
        submit_stage("players", player_values, "ReSetOpen")
        form.update(
            {
                "Q_YEAR_S2": str(year_start),
                "Q_YEAR_E2": str(year_end),
                "Q_KIND_CODE": kind,
                **player_values,
                "QUERY_BTN1": "查詢",
                "__EVENTTARGET": "",
                "__EVENTARGUMENT": "",
            }
        )
        post_url = urljoin(REPORT_URL, action or REPORT_URL)
        _, result_html = self._text(post_url, form, "utf-8", REPORT_URL)
        if len(self.debug_reports) < 24:
            self.debug_reports.append((f"report_{safe_name}_{kind}.html", result_html))
        if "getMessage('403')" in result_html or 'getMessage("403")' in result_html or "系統發生錯誤" in result_html:
            raise RuntimeError(
                f"中職系統拒絕查詢「{hitter.canonical_name} 對 {pitcher.canonical_name}」"
                f"（{'一軍' if kind == 'A' else '二軍'}，錯誤 403），請下載診斷檔。"
            )
        rows = []
        for row in parse_rows(result_html):
            # CPBL has added/removed presentation columns on different server
            # nodes. Locate the hitter cell, then realign the 23 statistical
            # columns instead of requiring the whole row to be exactly 23.
            hitter_indexes = [
                index
                for index, cell in enumerate(row)
                if normalize_player_name(cell) == hitter.canonical_name
            ]
            for hitter_index in hitter_indexes:
                offset = hitter_index - 1
                if offset >= 0 and len(row) >= offset + 23:
                    aligned = row[offset : offset + 23]
                    aligned[1] = normalize_player_name(aligned[1])
                    aligned[3] = normalize_player_name(aligned[3])
                    rows.append(aligned)
                    break
        with self.matchup_cache_lock:
            self.matchup_cache[cache_key] = rows
        return rows

    def query_pitcher_rows(
        self, pitcher: Player, kind: str, habit: str, year_start: int, year_end: int
    ) -> list[list[str]]:
        """Return all official rows for one pitcher, optionally filtered by batter side.

        Leaving ``habit`` blank is the fast path used by batch matchups: CPBL
        returns every opposing hitter in one report, so the selected hitters
        can be filtered locally instead of submitting one report per pair.
        """
        cache_key = (pitcher.account, kind, habit, year_start, year_end)
        with self.starter_cache_lock:
            cached = self.starter_cache.get(cache_key)
        if cached is not None and time.time() - cached[0] < REPORT_CACHE_TTL:
            return cached[1]
        if cached is not None:
            with self.starter_cache_lock:
                self.starter_cache.pop(cache_key, None)
        _, source = self._text(REPORT_URL)
        form, action, _ = parse_form(source)

        def stage(changes: dict[str, str], target: str) -> None:
            nonlocal form, action, source
            form.update(changes)
            form.pop("QUERY_BTN1", None)
            form.update({"__EVENTTARGET": target, "__EVENTARGUMENT": ""})
            _, source = self._text(urljoin(REPORT_URL, action or REPORT_URL), form, "utf-8", REPORT_URL)
            form, action, _ = parse_form(source)

        if form.get("Q_YEAR_S2") != str(year_start):
            stage({"Q_YEAR_S2": str(year_start)}, "Q_YEAR_S2")
        if form.get("Q_YEAR_E2") != str(year_end):
            stage({"Q_YEAR_E2": str(year_end)}, "Q_YEAR_E2")
        if form.get("Q_KIND_CODE") != kind:
            stage({"Q_KIND_CODE": kind}, "Q_KIND_CODE")
        player_values = {
            "Q_HITTER_NAME": "", "Q_HITTER_ACNT": "",
            "Q_PITCHER_NAME": pitcher.canonical_name, "Q_PITCHER_ACNT": pitcher.account,
        }
        stage(player_values, "ReSetOpen")
        form.update({
            "Q_YEAR_S2": str(year_start), "Q_YEAR_E2": str(year_end), "Q_KIND_CODE": kind,
            "Q_STRIKE_HABBIT": habit, "Q_GROUP_YEAR": "1", "PC$PageSize": "100000", "PC$PageNo": "1",
            **player_values, "QUERY_BTN1": "查詢", "__EVENTTARGET": "", "__EVENTARGUMENT": "",
        })
        _, report = self._text(urljoin(REPORT_URL, action or REPORT_URL), form, "utf-8", REPORT_URL)
        page_form, page_action, _ = parse_form(report)
        if page_form.get("PC$PageSize") and page_form.get("PC$PageSize") != "100000":
            page_form.update({"PC$PageSize": "100000", "PC$PageNo": "1", "__EVENTTARGET": "ReQuery", "__EVENTARGUMENT": ""})
            page_form.pop("QUERY_BTN1", None)
            _, report = self._text(urljoin(REPORT_URL, page_action or REPORT_URL), page_form, "utf-8", REPORT_URL)
        if "getMessage('403')" in report or 'getMessage("403")' in report or "系統發生錯誤" in report:
            side = f"對{'左' if habit == 'L' else '右'}打" if habit else "全部打者"
            raise RuntimeError(f"中職系統拒絕查詢 {pitcher.canonical_name} {side}資料。")
        aligned_rows: list[list[str]] = []
        for row in parse_rows(report):
            for index, cell in enumerate(row):
                if normalize_player_name(cell) != pitcher.canonical_name:
                    continue
                offset = index - 3
                if offset >= 0 and len(row) >= offset + 23:
                    aligned = row[offset:offset + 23]
                    if normalize_player_name(aligned[3]) == pitcher.canonical_name:
                        aligned_rows.append(aligned)
                        break
        with self.starter_cache_lock:
            self.starter_cache[cache_key] = (time.time(), aligned_rows)
        return aligned_rows

    def query_pitcher_habit(
        self, pitcher: Player, kind: str, habit: str, year_start: int, year_end: int
    ) -> list[list[str]]:
        return self.query_pitcher_rows(pitcher, kind, habit, year_start, year_end)

    def query_starter_report(
        self, pitcher: Player, year_start: int, year_end: int, progress=None
    ) -> list[dict]:
        """Aggregate a pitcher's career results by official batter handedness."""
        cached_results = self.query_starter_report_from_complete_rows(
            pitcher, year_start, year_end, progress
        )
        if cached_results is not None:
            return cached_results
        jobs = [(habit, kind) for habit in ("L", "R") for kind in ("A", "D")]
        rows: dict[tuple[str, str], list[list[str]]] = {}
        local = threading.local()
        def run(job: tuple[str, str]) -> tuple[tuple[str, str], list[list[str]]]:
            if not hasattr(local, "client"):
                local.client = self._query_worker()
            habit, kind = job
            return job, local.client.query_pitcher_habit(pitcher, kind, habit, year_start, year_end)
        with ThreadPoolExecutor(max_workers=4, thread_name_prefix="starter-report") as executor:
            futures = [executor.submit(run, job) for job in jobs]
            for done, future in enumerate(as_completed(futures), 1):
                job, value = future.result()
                rows[job] = value
                if progress:
                    progress(done, len(jobs), f"{pitcher.canonical_name}｜{'左打' if job[0] == 'L' else '右打'}｜{'一軍' if job[1] == 'A' else '二軍'}")
        results = []
        for habit, label in (("R", "右打"), ("L", "左打")):
            fake_hitter = Player(label, label, habit)
            result = aggregate_player(fake_hitter, pitcher, rows.get((habit, "A"), []), rows.get((habit, "D"), []))
            result["side"] = label
            results.append(result)
        return results

    def query_starter_report_from_complete_rows(
        self, pitcher: Player, year_start: int, year_end: int, progress=None
    ) -> list[dict] | None:
        """Build left/right split from already fetched full pitcher reports.

        A starter report first needs the full first-team and farm-team pitcher
        tables for the selected TSG batters.  Those same BBR4710 rows include
        the opposing hitter's batting side, so when both full reports are in
        cache we can aggregate the left/right split locally and avoid four
        additional CPBL postbacks.
        """
        now = time.time()
        rows_by_kind: dict[str, list[list[str]]] = {}
        with self.starter_cache_lock:
            for kind in ("A", "D"):
                cache_key = (pitcher.account, kind, "", year_start, year_end)
                cached = self.starter_cache.get(cache_key)
                if cached is None or now - cached[0] >= REPORT_CACHE_TTL:
                    return None
                rows_by_kind[kind] = cached[1]
        grouped: dict[tuple[str, str], list[list[str]]] = {
            ("L", "A"): [], ("L", "D"): [], ("R", "A"): [], ("R", "D"): [],
        }
        total_pa = 0
        recognized_pa = 0
        for kind, rows in rows_by_kind.items():
            for row in rows:
                total_pa += self._stat_number(row[6] if len(row) > 6 else "")
                side = batter_side_from_pitcher_row(row)
                if side not in {"L", "R"}:
                    continue
                grouped[(side, kind)].append(row)
                recognized_pa += self._stat_number(row[6] if len(row) > 6 else "")
        if not total_pa or recognized_pa != total_pa:
            return None
        if progress:
            progress(4, 4, "左右打命中完整投手報表快取，本機整理完成")
        results = []
        for habit, label in (("R", "右打"), ("L", "左打")):
            fake_hitter = Player(label, label, habit)
            result = aggregate_player(fake_hitter, pitcher, grouped[(habit, "A")], grouped[(habit, "D")])
            result["side"] = label
            results.append(result)
        return results

    def query_pitcher_team_splits(
        self, pitchers: list[Player], year_start: int, year_end: int, progress=None,
    ) -> list[dict]:
        """Aggregate BBR4710 opponent-team and batter-side splits.

        BBR4710 exposes plate-appearance outcomes but not innings, earned runs,
        ground balls, or fly balls.  ERA and G/F therefore remain unavailable
        instead of being estimated from incomplete fields.
        """
        if not pitchers:
            return []
        jobs = [(pitcher, habit) for pitcher in pitchers for habit in ("", "L", "R")]
        reports: dict[tuple[str, str], list[list[str]]] = {}
        local = threading.local()
        def run(job: tuple[Player, str]) -> tuple[tuple[str, str], list[list[str]]]:
            if not hasattr(local, "client"):
                local.client = self._query_worker()
            pitcher, habit = job
            return (pitcher.account, habit), local.client.query_pitcher_rows(
                pitcher, "A", habit, year_start, year_end
            )
        with ThreadPoolExecutor(max_workers=min(4, len(jobs)), thread_name_prefix="team-splits") as executor:
            futures = [executor.submit(run, job) for job in jobs]
            for done, future in enumerate(as_completed(futures), 1):
                key, rows = future.result()
                reports[key] = rows
                if progress:
                    progress(done, len(jobs), "整理投手對各隊與左右打數據")

        indexes = {"PA": 6, "AB": 7, "H": 9, "SF": 15, "BB": 16, "IBB": 17, "HBP": 18}
        def totals(rows: list[list[str]], opponent: str) -> dict[str, int]:
            selected = [row for row in rows if self._team_code(normalize_text(row[0])) == opponent]
            return {key: sum(self._stat_number(row[index]) for row in selected) for key, index in indexes.items()}
        output = []
        for pitcher in pitchers:
            for opponent in PUBLIC_TEAMS:
                if opponent == "AKP":
                    continue
                overall = totals(reports.get((pitcher.account, ""), []), opponent)
                left = totals(reports.get((pitcher.account, "L"), []), opponent)
                right = totals(reports.get((pitcher.account, "R"), []), opponent)
                if not overall["PA"]:
                    continue
                def average(values: dict[str, int]) -> float | None:
                    return values["H"] / values["AB"] if values["AB"] else None
                walks = overall["BB"] + overall["IBB"]
                obp_den = overall["AB"] + walks + overall["HBP"] + overall["SF"]
                output.append({
                    "投手": pitcher.canonical_name, "對手": TEAM_SHORT_NAMES[opponent],
                    "PA": overall["PA"], "被防禦率": None,
                    "被打擊率": average(overall),
                    "被上壘率": ((overall["H"] + walks + overall["HBP"]) / obp_den if obp_den else None),
                    "對左被打擊率": average(left), "對右被打擊率": average(right),
                    "滾飛比": None,
                })
        return output

    def _query_pairs_parallel(
        self, pairs: list[tuple[Player, Player]], year_start: int, year_end: int, progress=None
    ) -> list[dict]:
        """Fetch two complete reports per pitcher, then filter selected hitters locally."""
        if not pairs:
            return []
        requested_workers = int(os.environ.get("TSGSCOUT_QUERY_WORKERS", "4") or "4")
        pitchers: dict[str, Player] = {}
        for _, pitcher in pairs:
            pitchers.setdefault(pitcher.account, pitcher)
        jobs = [(pitcher, kind) for pitcher in pitchers.values() for kind in ("A", "D")]
        reports: dict[tuple[str, str], list[list[str]]] = {}
        missing_jobs: list[tuple[Player, str]] = []
        now = time.time()
        with self.starter_cache_lock:
            for pitcher, kind in jobs:
                cache_key = (pitcher.account, kind, "", year_start, year_end)
                cached = self.starter_cache.get(cache_key)
                if cached is not None and now - cached[0] < REPORT_CACHE_TTL:
                    reports[(pitcher.account, kind)] = cached[1]
                else:
                    if cached is not None:
                        self.starter_cache.pop(cache_key, None)
                    missing_jobs.append((pitcher, kind))
        if progress and not missing_jobs and jobs:
            progress(len(jobs), len(jobs), "全部命中快取，整理對戰結果")
        worker_count = max(1, min(4, requested_workers, len(missing_jobs)))
        local = threading.local()

        def run(job: tuple[Player, str]) -> tuple[tuple[str, str], list[list[str]]]:
            pitcher, kind = job
            if not hasattr(local, "client"):
                local.client = self._query_worker()
            client: CPBLClient = local.client
            rows = client.query_pitcher_rows(pitcher, kind, "", year_start, year_end)
            return (pitcher.account, kind), rows

        if missing_jobs:
            with ThreadPoolExecutor(max_workers=worker_count, thread_name_prefix="cpbl-query") as executor:
                futures = {executor.submit(run, job): job for job in missing_jobs}
                cached_done = len(jobs) - len(missing_jobs)
                for completed, future in enumerate(as_completed(futures), 1):
                    key, rows = future.result()
                    reports[key] = rows
                    if progress:
                        pitcher, kind = futures[future]
                        progress(cached_done + completed, len(jobs), f"{pitcher.canonical_name}｜{'一軍' if kind == 'A' else '二軍'}投手報表")

        results: list[dict] = []
        for hitter, pitcher in pairs:
            def selected(kind: str) -> list[list[str]]:
                return [
                    row for row in reports.get((pitcher.account, kind), [])
                    if normalize_player_name(row[1]) == hitter.canonical_name
                    and normalize_player_name(row[3]) == pitcher.canonical_name
                ]
            result = aggregate_player(hitter, pitcher, selected("A"), selected("D"))
            if result["PA"] > 0:
                results.append(result)
        return results

    def query_batch(
        self, hitter_name: str, pitcher_names: list[str], year_start: int, year_end: int,
        progress=None,
    ) -> tuple[list[dict], list[str]]:
        if not self.logged_in:
            raise RuntimeError("登入狀態已失效，請重新登入。")
        self.debug_reports = []
        hitter = self.resolve_player(hitter_name)
        pitchers = [self.resolve_player(name) for name in dict.fromkeys(pitcher_names)]
        notes = []
        for pitcher in pitchers:
            if pitcher.requested_name != pitcher.canonical_name:
                notes.append(f"{pitcher.requested_name} 依系統登錄姓名改為 {pitcher.canonical_name}")
        results = self._query_pairs_parallel(
            [(hitter, pitcher) for pitcher in pitchers], year_start, year_end, progress
        )
        return results, notes

    def query_batch_players(
        self, hitters: list[Player], pitchers: list[Player], year_start: int, year_end: int,
        progress=None,
    ) -> tuple[list[dict], list[str]]:
        if not self.logged_in:
            raise RuntimeError("登入狀態已失效，請重新登入。")
        if not hitters or not pitchers:
            raise RuntimeError("請至少選擇一位投手與一位打者。")
        unique_hitters = list({player.account: player for player in hitters}.values())
        unique_pitchers = list({player.account: player for player in pitchers}.values())
        if len(unique_hitters) * len(unique_pitchers) > 200:
            raise RuntimeError("單次最多查詢 200 組投打對戰，請減少選取人數後再查。")
        self.debug_reports = []
        # Keep every pitcher's opposing hitters contiguous in the web table
        # and all downloads.  The previous hitter-major order interleaved the
        # same pitcher throughout a large report.
        pairs = [(hitter, pitcher) for pitcher in unique_pitchers for hitter in unique_hitters]
        results = self._query_pairs_parallel(pairs, year_start, year_end, progress)
        return results, []

    def team_batting_vs_hawks(
        self, club: str, year_start: int, year_end: int, progress=None,
    ) -> tuple[list[dict], str]:
        """Aggregate this year's first-team regular-season batting vs TSG as a team."""
        if club == "AKP":
            return [], "台鋼本隊不產生對戰台鋼打擊成績；請選擇其他球隊。"
        cache_key = (club, year_start, year_end)
        now = time.time()
        with self.team_vs_hawks_cache_lock:
            cached = self.team_vs_hawks_cache.get(cache_key)
            if cached is not None and now - cached[0] < COMMAND_CENTER_CACHE_TTL:
                if progress:
                    progress(1, 1, "對台鋼打擊成績快取命中")
                return copy.deepcopy(cached[1])
            if cached is not None:
                self.team_vs_hawks_cache.pop(cache_key, None)
        roster = self.load_active_roster()
        active_hitters = {
            player["name"]
            for player in roster.players
            if player["team"] == club
            and player.get("level") == "一軍"
            and player["position"] in BATTING_POSITIONS
        }
        if not active_hitters:
            return [], "所選球隊目前沒有可用的一軍野手名單。"
        schedule = self._official_schedule_games(year_end, "A")
        games: list[dict] = []
        seen: set[tuple[str, int]] = set()
        today_date = datetime.now().date()
        for game in schedule:
            visiting = normalize_text(str(self._game_field(game, "VisitingTeamName")))
            home = normalize_text(str(self._game_field(game, "HomeTeamName")))
            visiting_code = normalize_text(str(self._game_field(game, "VisitingTeamCode", "VisitingTeamNo")))
            home_code = normalize_text(str(self._game_field(game, "HomeTeamCode", "HomeTeamNo")))
            has_club = PUBLIC_TEAMS[club] in visiting or club in visiting_code or PUBLIC_TEAMS[club] in home or club in home_code
            has_hawks = PUBLIC_TEAMS["AKP"] in visiting or "AKP" in visiting_code or PUBLIC_TEAMS["AKP"] in home or "AKP" in home_code
            if not (has_club and has_hawks):
                continue
            game_date = (
                self._calendar_date(self._game_field(game, "GameDate"), year_end)
                or self._calendar_date(self._game_field(game, "PreExeDate", "Date"), year_end)
            )
            sno = self._stat_number(self._game_field(game, "GameSno"))
            if not game_date or not sno:
                continue
            if year_end >= today_date.year and game_date.date() > today_date:
                continue
            identity = (game_date.strftime("%Y-%m-%d"), sno)
            if identity in seen:
                continue
            seen.add(identity)
            games.append({"sno": sno})
        if not games:
            return [], f"{year_end} 年一軍例行賽尚未找到 {PUBLIC_TEAMS[club]} 對戰台鋼雄鷹的賽程。"
        totals: dict[str, dict] = {}
        completed = 0
        reports: list[dict] = []
        local = threading.local()

        def load(game: dict) -> dict | None:
            if not hasattr(local, "client"):
                local.client = self._query_worker()
            try:
                return local.client.query_game_report(year_end, "A", int(game["sno"]))
            except RuntimeError:
                return None

        public_workers = int(os.environ.get("TSGSCOUT_PUBLIC_WORKERS", "6") or "6")
        with ThreadPoolExecutor(max_workers=max(1, min(8, public_workers, len(games))), thread_name_prefix="vs-hawks") as executor:
            futures = [executor.submit(load, game) for game in games]
            for index, future in enumerate(as_completed(futures), 1):
                report = future.result()
                if report and int(report.get("status", 0)) == 3:
                    reports.append(report)
                if progress:
                    progress(index, len(games), f"讀取對台鋼賽事 {index}/{len(games)}")

        for report in reports:
            side = 1 if report.get("visiting_code") == club or PUBLIC_TEAMS[club] == report.get("visiting") else 2
            completed += 1
            for row in report.get("batting", {}).get(side, []):
                hitter = str(row.get("name", ""))
                if not hitter or hitter not in active_hitters:
                    continue
                total = totals.setdefault(hitter, {
                    "球員": hitter, "G": 0, "PA": 0, "AB": 0, "H": 0, "2B": 0, "3B": 0,
                    "HR": 0, "RBI": 0, "BB": 0, "IBB": 0, "HBP": 0, "SO": 0, "SH": 0, "SF": 0,
                })
                total["G"] += 1
                mapping = {
                    "AB": "HitCnt", "H": "HittingCnt", "2B": "TwoBaseHitCnt", "3B": "ThreeBaseHitCnt",
                    "HR": "HomeRunCnt", "RBI": "RunBattedINCnt", "BB": "BasesONBallsCnt",
                    "IBB": "IntentionalBasesONBallsCnt", "HBP": "HitBYPitchCnt", "SO": "StrikeOutCnt",
                    "SH": "SacrificeHitCnt", "SF": "SacrificeFlyCnt",
                }
                values = {key: self._stat_number(row.get(field)) for key, field in mapping.items()}
                values["BB"] += values["IBB"]
                for key, value in values.items():
                    total[key] += value
                total["PA"] += values["AB"] + values["BB"] + values["HBP"] + values["SH"] + values["SF"]
        output: list[dict] = []
        for total in totals.values():
            ab, hits = int(total["AB"]), int(total["H"])
            walks = int(total["BB"])
            hbp = int(total["HBP"])
            sf = int(total["SF"])
            tb = hits + int(total["2B"]) + 2 * int(total["3B"]) + 3 * int(total["HR"])
            obp_den = ab + walks + hbp + sf
            total["AVG"] = hits / ab if ab else None
            total["OBP"] = (hits + walks + hbp) / obp_den if obp_den else None
            total["SLG"] = tb / ab if ab else None
            output.append(total)
        output.sort(key=lambda item: (-int(item["AB"]), -(item.get("AVG") or -1), str(item["球員"])))
        note = "" if output else f"{year_end} 年已完成對台鋼賽事 {completed} 場，但目前一軍打者沒有可顯示的打擊資料。"
        result = (output, note)
        with self.team_vs_hawks_cache_lock:
            self.team_vs_hawks_cache[cache_key] = (time.time(), copy.deepcopy(result))
        return result

    @staticmethod
    def _is_pinch_hit_batting_row(row: dict) -> bool:
        """Return True when the official box-score batting row is marked PH."""
        focused_fields = (
            "DefendStation", "DefendStationName", "DefendStationCode",
            "Position", "PositionName", "FieldingPosition", "Station",
            "Lineup", "BatOrder", "BattingOrder", "Order", "Role",
            "Memo", "Remark", "Note", "Player", "PlayerName", "Name",
        )
        text = " ".join(normalize_text(str(row.get(field, ""))) for field in focused_fields)
        upper = text.upper()
        if "代打" in text:
            return True
        if re.search(r"(^|[^A-Z])P\.?H\.?([^A-Z]|$)", upper):
            return True
        for key, value in row.items():
            lowered = str(key).lower()
            value_text = normalize_text(str(value))
            value_upper = value_text.upper()
            if "pinch" in lowered and CPBLClient._stat_number(value):
                return True
            if any(token in lowered for token in ("role", "position", "station", "lineup", "memo", "remark", "note")):
                if "代打" in value_text or re.search(r"(^|[^A-Z])P\.?H\.?([^A-Z]|$)", value_upper):
                    return True
        return False

    @staticmethod
    def _box_batting_values(row: dict) -> dict[str, int]:
        """Map CPBL box-score batting fields to stable stat names."""
        mapping = {
            "AB": "HitCnt", "R": "ScoreCnt", "H": "HittingCnt",
            "2B": "TwoBaseHitCnt", "3B": "ThreeBaseHitCnt", "HR": "HomeRunCnt",
            "RBI": "RunBattedINCnt", "BB": "BasesONBallsCnt",
            "IBB": "IntentionalBasesONBallsCnt", "HBP": "HitBYPitchCnt",
            "SO": "StrikeOutCnt", "SH": "SacrificeHitCnt", "SF": "SacrificeFlyCnt",
        }
        values = {key: CPBLClient._stat_number(row.get(field)) for key, field in mapping.items()}
        values["BB"] += values.get("IBB", 0)
        values["PA"] = values["AB"] + values["BB"] + values["HBP"] + values["SH"] + values["SF"]
        return values

    @staticmethod
    def _is_foreign_pitcher_name(name: object) -> bool:
        """Best-effort foreign/local split from CPBL registered pitcher names."""
        text = normalize_player_name(str(name or ""))
        if not text:
            return False
        if re.search(r"[A-Za-z]", text) or "・" in text or "·" in text:
            return True
        return any(keyword in text for keyword in FOREIGN_PITCHER_KEYWORDS)

    @staticmethod
    def _pitcher_account_from_row(row: dict) -> str:
        for key in (
            "PitcherAcnt", "PitcherAcntNo", "PitcherAccount", "PitcherAccountId",
            "PlayerAcnt", "PlayerAcntNo", "Acnt", "Account", "AcntNo",
            "PitcherId", "PitcherID", "PlayerId", "PlayerID",
        ):
            value = normalize_text(str(row.get(key, "")))
            if value:
                return value
        return ""

    @staticmethod
    def _profile_foreign_flag(profile_values: list[str], fallback_name: object) -> bool:
        profile_text = " ".join(normalize_text(value) for value in profile_values if normalize_text(value))
        profile_lower = profile_text.lower()
        has_foreign_marker = any(marker.lower() in profile_lower for marker in FOREIGN_NATIONALITY_MARKERS)
        has_native_marker = any(marker.lower() in profile_lower for marker in NATIVE_NATIONALITY_MARKERS)
        if has_foreign_marker and not has_native_marker:
            return True
        if has_native_marker:
            return False
        return CPBLClient._is_foreign_pitcher_name(fallback_name)

    def _load_pitcher_foreign_flag_from_profile(self, account: str, name: object = "") -> bool:
        """Read CPBL player profile nationality/birthplace and cache the foreign flag."""
        now = time.time()
        with GLOBAL_FOREIGN_PITCHER_CACHE_LOCK:
            cached = GLOBAL_FOREIGN_PITCHER_CACHE.get(account)
        if cached is not None and now - cached[0] < 7 * 24 * 60 * 60:
            return cached[1]
        _, source = self._public_text(f"https://cpbl.com.tw/team/person?acnt={account}")
        rows = parse_rows(source)
        profile_values: list[str] = []
        for profile_row in rows:
            cells = [normalize_text(cell) for cell in profile_row]
            for cell_index, cell in enumerate(cells):
                label = cell.replace("：", "").replace(":", "").strip()
                if label not in PITCHER_PROFILE_NATIONALITY_LABELS:
                    continue
                value = next(
                    (
                        candidate for candidate in cells[cell_index + 1:]
                        if candidate and candidate.replace("：", "").replace(":", "").strip() not in PITCHER_PROFILE_NATIONALITY_LABELS
                    ),
                    "",
                )
                if value:
                    profile_values.append(value)
        is_foreign = self._profile_foreign_flag(profile_values, name)
        with GLOBAL_FOREIGN_PITCHER_CACHE_LOCK:
            GLOBAL_FOREIGN_PITCHER_CACHE[account] = (now, is_foreign)
        return is_foreign

    def _preload_pitcher_foreign_flags(self, rows: list[dict], progress=None) -> tuple[int, int]:
        """Preload nationality flags for unique pitcher accounts in parallel."""
        targets: dict[str, str] = {}
        for row in rows:
            account = self._pitcher_account_from_row(row)
            if not account:
                continue
            name = normalize_player_name(str(row.get("name", row.get("PitcherName", ""))))
            with GLOBAL_FOREIGN_PITCHER_CACHE_LOCK:
                cached = GLOBAL_FOREIGN_PITCHER_CACHE.get(account)
            if cached is not None and time.time() - cached[0] < 7 * 24 * 60 * 60:
                continue
            targets.setdefault(account, name)
        if not targets:
            return 0, 0

        loaded = 0

        def load(item: tuple[str, str]) -> bool:
            account, name = item
            worker = self._query_worker()
            try:
                worker._load_pitcher_foreign_flag_from_profile(account, name)
                return True
            except Exception:
                with GLOBAL_FOREIGN_PITCHER_CACHE_LOCK:
                    GLOBAL_FOREIGN_PITCHER_CACHE[account] = (time.time(), self._is_foreign_pitcher_name(name))
                return False

        max_workers = min(8, max(1, len(targets)))
        with ThreadPoolExecutor(max_workers=max_workers) as executor:
            futures = [executor.submit(load, item) for item in targets.items()]
            for done, future in enumerate(as_completed(futures), 1):
                if future.result():
                    loaded += 1
                if progress and done == len(futures):
                    progress(done, len(futures), f"投手國籍快取完成 {done}/{len(futures)}")
        return loaded, len(targets)

    def _is_foreign_pitcher_row(self, row: dict, allow_network: bool = True) -> bool:
        """Classify a pitcher row by cached nationality before name fallback.

        War-room pages call this with allow_network=False so dashboard generation
        never stalls on one profile request per opponent pitcher.
        """
        name = normalize_player_name(str(row.get("name", row.get("PitcherName", ""))))
        # Manual foreign-name aliases are authoritative.  This prevents an
        # older cached profile result from keeping known foreign pitchers in
        # the native bucket after the alias list is expanded.
        if self._is_foreign_pitcher_name(name):
            return True
        account = self._pitcher_account_from_row(row)
        if account:
            now = time.time()
            with GLOBAL_FOREIGN_PITCHER_CACHE_LOCK:
                cached = GLOBAL_FOREIGN_PITCHER_CACHE.get(account)
            if cached is not None and now - cached[0] < 7 * 24 * 60 * 60:
                return cached[1]
            if not allow_network:
                return self._is_foreign_pitcher_name(name)
            try:
                return self._load_pitcher_foreign_flag_from_profile(account, name)
            except Exception:
                pass
        return self._is_foreign_pitcher_name(name)

    @staticmethod
    def _box_pitching_allowed_values(row: dict) -> dict[str, int]:
        """Map a CPBL pitching row to batting-against totals."""
        bb = CPBLClient._stat_number(row.get("BasesONBallsCnt"))
        ibb = CPBLClient._stat_number(row.get("IntentionalBasesONBallsCnt"))
        hbp = CPBLClient._stat_number(row.get("HitBYPitchCnt"))
        sh = CPBLClient._stat_number(row.get("SacrificeHitCnt"))
        sf = CPBLClient._stat_number(row.get("SacrificeFlyCnt"))
        pa = CPBLClient._stat_number(row.get("PlateAppearances"))
        ab = (
            CPBLClient._stat_number(row.get("HitCnt"))
            or CPBLClient._stat_number(row.get("AtBatCnt"))
            or max(0, pa - bb - ibb - hbp - sh - sf)
        )
        hits = CPBLClient._stat_number(row.get("HittingCnt"))
        doubles = CPBLClient._stat_number(row.get("TwoBaseHitCnt"))
        triples = CPBLClient._stat_number(row.get("ThreeBaseHitCnt"))
        homers = CPBLClient._stat_number(row.get("HomeRunCnt"))
        return {
            "PA": pa, "AB": ab, "H": hits, "2B": doubles, "3B": triples, "HR": homers,
            "BB": bb + ibb, "HBP": hbp, "SO": CPBLClient._stat_number(row.get("StrikeOutCnt")),
            "SF": sf, "TB": CPBLClient._stat_number(row.get("TotalBaseCnt")) or hits + doubles + 2 * triples + 3 * homers,
        }

    def query_pinch_hit_batting(
        self,
        year: int,
        kind: str = "A",
        club: str = "",
        start_date: datetime | None = None,
        end_date: datetime | None = None,
        progress=None,
    ) -> list[dict]:
        """Aggregate pinch-hit batting.

        The record system backend has an explicit pinch-hit condition; use that
        source first because public box scores do not consistently expose PH
        rows.  Public box-score parsing remains only as a fallback when the user
        is not logged in or CPBL temporarily rejects the backend report.
        """
        if kind not in {"A", "D"}:
            raise RuntimeError("賽事層級不正確。")
        if club and club not in PUBLIC_TEAMS:
            raise RuntimeError("球隊選擇不正確。")
        record_error = ""
        if self.logged_in:
            try:
                if progress:
                    progress(1, 2, "讀取記錄系統 BBR4360 代打成績")
                return self._record_pinch_hit_batting(
                    year, start_date=start_date, end_date=end_date, kind=kind, club=club,
                )
            except RuntimeError as exc:
                record_error = str(exc)
                if "沒有查到代打身份打擊紀錄" not in record_error:
                    # Keep going only to give the older public-box fallback a
                    # chance.  If it also finds nothing, surface the backend
                    # reason instead of silently reporting a misleading zero.
                    pass
        schedule = self._official_schedule_games(year, kind)
        today_date = datetime.now().date()
        jobs: list[dict] = []
        seen: set[tuple[str, int]] = set()
        for game in schedule:
            status = self._stat_number(self._game_field(game, "GameStatus"))
            # The public schedule endpoint does not always expose GameStatus
            # consistently.  Treat a missing/zero status as "unknown" here and
            # let _box_batting_data validate the official box-score detail
            # status.  Otherwise every completed game can be filtered out
            # before we even try to read its box score.
            if status and status != 3:
                continue
            game_date = (
                self._calendar_date(self._game_field(game, "GameDate"), year)
                or self._calendar_date(self._game_field(game, "PreExeDate", "Date"), year)
            )
            sno = self._stat_number(self._game_field(game, "GameSno"))
            if not game_date or not sno or game_date.date() > today_date:
                continue
            if start_date and game_date.date() < start_date.date():
                continue
            if end_date and game_date.date() > end_date.date():
                continue
            visiting_name = normalize_text(str(self._game_field(game, "VisitingTeamName")))
            home_name = normalize_text(str(self._game_field(game, "HomeTeamName")))
            visiting_code = normalize_text(str(self._game_field(game, "VisitingTeamCode", "VisitingTeamNo")))
            home_code = normalize_text(str(self._game_field(game, "HomeTeamCode", "HomeTeamNo")))
            visiting_team = self._team_code(visiting_name, visiting_code)
            home_team = self._team_code(home_name, home_code)
            if club and club not in {visiting_team, home_team}:
                continue
            identity = (game_date.strftime("%Y-%m-%d"), sno)
            if identity in seen:
                continue
            seen.add(identity)
            jobs.append({
                "date": game_date, "sno": sno, "year": year, "kind": kind,
                "visiting_team": visiting_team, "home_team": home_team,
                "visiting_name": visiting_name, "home_name": home_name,
            })
        if not jobs:
            league = "一軍" if kind == "A" else "二軍"
            team = PUBLIC_TEAMS.get(club, "全部球隊")
            raise RuntimeError(f"{year} 年指定區間沒有可解析的{league}已完成賽事（{team}）。")

        roster = self.load_active_roster()
        roster_by_account = {p["account"]: p for p in roster.players}
        totals: dict[str, dict] = {}
        local = threading.local()

        def load(job: dict) -> tuple[dict, dict, list[dict]] | None:
            if not hasattr(local, "client"):
                local.client = self._query_worker()
            try:
                detail, rows = local.client._box_batting_data(str(job["year"]), job["kind"], int(job["sno"]))
                return job, detail, rows
            except RuntimeError:
                return None

        public_workers = int(os.environ.get("TSGSCOUT_PUBLIC_WORKERS", "6") or "6")
        with ThreadPoolExecutor(max_workers=max(1, min(8, public_workers, len(jobs))), thread_name_prefix="pinch-hit") as executor:
            futures = [executor.submit(load, job) for job in jobs]
            for index, future in enumerate(as_completed(futures), 1):
                loaded = future.result()
                if progress:
                    progress(index, len(jobs), f"讀取代打盒分數 {index}/{len(jobs)}")
                if not loaded:
                    continue
                job, detail, rows = loaded
                visiting_team = self._team_code(
                    normalize_text(str(detail.get("VisitingTeamName", job["visiting_name"]))),
                    normalize_text(str(detail.get("VisitingTeamCode", detail.get("VisitingTeamNo", job["visiting_team"])))),
                ) or job["visiting_team"]
                home_team = self._team_code(
                    normalize_text(str(detail.get("HomeTeamName", job["home_name"]))),
                    normalize_text(str(detail.get("HomeTeamCode", detail.get("HomeTeamNo", job["home_team"])))),
                ) or job["home_team"]
                for batting in rows:
                    if not self._is_pinch_hit_batting_row(batting):
                        continue
                    side = self._stat_number(batting.get("side"))
                    team_code = visiting_team if side == 1 else (home_team if side == 2 else "")
                    if club and team_code != club:
                        continue
                    account = normalize_text(str(batting.get("account", "")))
                    name = normalize_player_name(str(batting.get("name", "")))
                    if not name:
                        continue
                    player = roster_by_account.get(account, {})
                    key = account or f"{team_code}:{name}"
                    total = totals.setdefault(key, {
                        "球隊": PUBLIC_TEAMS.get(team_code, team_code or "未辨識"),
                        "球隊代碼": team_code,
                        "背號": player.get("number", ""),
                        "球員": name,
                        "G": 0, "PA": 0, "AB": 0, "R": 0, "H": 0, "2B": 0, "3B": 0,
                        "HR": 0, "RBI": 0, "BB": 0, "HBP": 0, "SO": 0, "SH": 0, "SF": 0,
                    })
                    values = self._box_batting_values(batting)
                    total["G"] += 1
                    for stat_key in ("PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO", "SH", "SF"):
                        total[stat_key] += values.get(stat_key, 0)

        results: list[dict] = []
        for total in totals.values():
            ab, hits = int(total["AB"]), int(total["H"])
            bb, hbp, sf = int(total["BB"]), int(total["HBP"]), int(total["SF"])
            tb = hits + int(total["2B"]) + 2 * int(total["3B"]) + 3 * int(total["HR"])
            total["AVG"] = hits / ab if ab else None
            obp_den = ab + bb + hbp + sf
            total["OBP"] = (hits + bb + hbp) / obp_den if obp_den else None
            total["SLG"] = tb / ab if ab else None
            results.append(total)
        results.sort(key=lambda item: (-int(item["AB"]), -(item.get("AVG") or -1), str(item.get("球隊", "")), str(item.get("球員", ""))))
        if not results and record_error:
            raise RuntimeError(f"{record_error}（公開盒分數備援也沒有解析到 PH／代打列。）")
        return results

    @staticmethod
    def _stat_number(value: object) -> int:
        match = re.search(r"-?\d+", normalize_text(str(value or "")))
        return int(match.group(0)) if match else 0

    def _hawks_season_table(self, year: int, kind: str = "A") -> list[dict]:
        """Read the official TSG team batting table for first or farm team."""
        url = "https://cpbl.com.tw/team/teamscore?ClubNo=AKP"
        _, source = self._public_text(url)
        form, action, _ = parse_form(source)
        form.update({"ClubNo": "AKP", "KindCode": kind, "Year": str(year), "Position": "01"})
        try:
            _, source = self._public_text(urljoin(url, action or "/team/teamscore"), form, url)
        except RuntimeError:
            pass
        rows = parse_rows(source)
        header_index = next((i for i, row in enumerate(rows) if any(x in row for x in ("球員", "姓名")) and "打數" in row), -1)
        if header_index < 0:
            raise RuntimeError("中職官網的台鋼打擊表格式已變更，暫時無法解析。")
        headers = [normalize_text(x) for x in rows[header_index]]
        aliases = {
            "name": ("球員", "姓名"), "PA": ("打席",), "AB": ("打數",), "R": ("得分",),
            "H": ("安打",), "2B": ("二壘安打", "二安"), "3B": ("三壘安打", "三安"),
            "HR": ("全壘打",), "RBI": ("打點",), "BB": ("四壞球", "四壞", "保送"),
            "HBP": ("觸身球", "觸身", "死球"), "SO": ("被三振", "三振"), "AVG": ("打擊率",),
            "OBP": ("上壘率",), "SLG": ("長打率",),
        }
        indexes: dict[str, int] = {}
        for key, names in aliases.items():
            for name in names:
                if name in headers:
                    indexes[key] = headers.index(name)
                    break
        if "name" not in indexes or "AB" not in indexes or "AVG" not in indexes:
            raise RuntimeError("中職官網的台鋼打擊欄位不完整，暫時無法解析。")
        roster = self.load_active_roster()
        hawks = {p["name"]: p for p in roster.players if p["team"] == "AKP" and p["position"] in BATTING_POSITIONS}
        results: list[dict] = []
        for row in rows[header_index + 1:]:
            if len(row) <= max(indexes.values()):
                continue
            name = normalize_player_name(row[indexes["name"]])
            if not name or name in {"合計", "總計"}:
                continue
            item: dict[str, object] = {"球員": name, "背號": hawks.get(name, {}).get("number", ""),
                                      "軍別": hawks.get(name, {}).get("level", "未分類")}
            for key in ("PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO"):
                item[key] = self._stat_number(row[indexes[key]]) if key in indexes else 0
            for key in ("AVG", "OBP", "SLG"):
                raw = normalize_text(row[indexes[key]]) if key in indexes else ""
                try:
                    item[key] = float(raw.replace("%", "")) / (100 if "%" in raw else 1)
                except ValueError:
                    item[key] = None
            results.append(item)
        if not results:
            raise RuntimeError("台鋼本季一軍例行賽尚無可用打擊資料。")
        return sorted(results, key=lambda x: (-int(x["AB"]), str(x["球員"])))

    def _public_json(
        self, url: str, data: dict[str, str], referer: str,
        extra_headers: dict[str, str] | None = None,
    ) -> dict:
        payload = urlencode(data, encoding="utf-8").encode("ascii")
        headers = {
            "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 Chrome/126 Safari/537.36",
            "Accept": "application/json, text/javascript, */*; q=0.01",
            "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
            "X-Requested-With": "XMLHttpRequest", "Referer": referer, "Origin": "https://cpbl.com.tw",
        }
        if extra_headers:
            headers.update(extra_headers)
        request = Request(url, data=payload, headers=headers)
        try:
            try:
                response = self.public_opener.open(request, timeout=35)
            except URLError as exc:
                if "CERTIFICATE_VERIFY_FAILED" not in str(exc.reason):
                    raise
                response = self.public_fallback_opener.open(request, timeout=35)
            with response:
                return json.loads(response.read().decode("utf-8", "replace"))
        except (HTTPError, URLError, json.JSONDecodeError) as exc:
            raise RuntimeError(f"無法讀取中職逐場資料：{exc}") from exc

    @staticmethod
    def _json_value(value: object) -> object:
        while isinstance(value, str):
            try:
                value = json.loads(value)
            except json.JSONDecodeError:
                break
        return value

    @classmethod
    def _batting_events(cls, value: object) -> list[dict]:
        value = cls._json_value(value)
        found: list[dict] = []
        if isinstance(value, dict):
            if "HitterAcnt" in value and "BattingActionName" in value:
                found.append(value)
            for child in value.values():
                found.extend(cls._batting_events(child))
        elif isinstance(value, list):
            for child in value:
                found.extend(cls._batting_events(child))
        return found

    @classmethod
    def _schedule_games(cls, value: object) -> list[dict]:
        """Flatten every game record from CPBL's occasionally nested payload."""
        value = cls._json_value(value)
        found: list[dict] = []
        if isinstance(value, dict):
            lowered = {str(key).lower() for key in value}
            if "gamesno" in lowered:
                found.append(value)
            for child in value.values():
                found.extend(cls._schedule_games(child))
        elif isinstance(value, list):
            for child in value:
                found.extend(cls._schedule_games(child))
        return found

    @staticmethod
    def _game_field(game: dict, *names: str) -> object:
        fields = {str(key).lower(): value for key, value in game.items()}
        for name in names:
            if name.lower() in fields:
                value = fields[name.lower()]
                # CPBL often includes PreExeDate as an empty field. Continue
                # to GameDate instead of treating the empty value as a date.
                if value is not None and normalize_text(str(value)):
                    return value
        return ""

    def _official_schedule_games(self, year: int, kind: str = "A") -> list[dict]:
        """Return a season schedule, refreshing and merging only its changed records."""
        key = (year, kind)
        with self.schedule_cache_lock:
            cached = self.schedule_cache.get(key)
        if cached and time.time() - cached[0] < SCHEDULE_CACHE_TTL:
            return cached[1]
        disk_key = f"{year}:{kind}"
        persisted = PERSISTENT_PUBLIC_CACHE.get("schedules", disk_key, SCHEDULE_CACHE_TTL)
        if persisted and isinstance(persisted[1], list):
            games = persisted[1]
            with self.schedule_cache_lock:
                self.schedule_cache[key] = (persisted[0], games)
            return games
        schedule_url = "https://cpbl.com.tw/schedule"
        _, schedule = self._public_text(schedule_url)
        token_match = re.search(
            r"url\s*:\s*['\"]/?schedule/getgamedatas['\"][\s\S]{0,1200}?"
            r"RequestVerificationToken\s*:\s*['\"]([^'\"]+)['\"]", schedule, re.I,
        )
        if not token_match:
            raise RuntimeError("中職官網賽程驗證格式已變更，無法取得賽程。")
        payload = self._public_json(
            "https://cpbl.com.tw/schedule/getgamedatas",
            {"calendar": f"{year}/01/01", "location": "", "kindCode": kind},
            schedule_url,
            {"RequestVerificationToken": token_match.group(1)},
        )
        fresh_games = self._schedule_games(self._json_value(payload.get("GameDatas", [])))
        # CPBL returns a season payload rather than a true delta. Merge by
        # game number so revised dates/status overwrite old rows while stable
        # completed games remain reusable by the local cache.
        old = PERSISTENT_PUBLIC_CACHE.get("schedules", disk_key, PERSISTENT_CACHE_MAX_AGE)
        merged: dict[str, dict] = {}
        for game in (old[1] if old and isinstance(old[1], list) else []) + fresh_games:
            if not isinstance(game, dict):
                continue
            sno = normalize_text(str(self._game_field(game, "GameSno")))
            date = normalize_text(str(self._game_field(game, "GameDate", "PreExeDate")))
            merged[sno or f"unknown:{date[:10]}:{len(merged)}"] = game
        games = list(merged.values())
        with self.schedule_cache_lock:
            self.schedule_cache[key] = (time.time(), games)
        PERSISTENT_PUBLIC_CACHE.put("schedules", disk_key, games)
        return games

    @staticmethod
    def _schedule_time(value: object) -> str:
        text = normalize_text(str(value or ""))
        epoch = re.search(r"/Date\((\d{10,13})", text)
        if epoch:
            stamp = int(epoch.group(1))
            if stamp > 10_000_000_000:
                stamp //= 1000
            return datetime.fromtimestamp(stamp).strftime("%H:%M")
        match = re.search(r"(?:T|\s)(\d{1,2}):(\d{2})", text)
        return f"{int(match.group(1)):02d}:{match.group(2)}" if match else ""

    @staticmethod
    def _team_code(name: str, raw_code: str = "") -> str:
        for club, team_name in PUBLIC_TEAMS.items():
            if club in raw_code or team_name == name or team_name in name:
                return club
        return ""

    def team_calendar(self, club: str, year: int, month: int) -> list[dict]:
        """Build one selected team's first-team schedule for one month."""
        if club not in PUBLIC_TEAMS:
            raise RuntimeError("球隊選擇不正確。")
        if not 2024 <= year <= datetime.now().year + 2 or not 1 <= month <= 12:
            raise RuntimeError("賽程月份不正確。")
        output: list[dict] = []
        seen: set[tuple[str, int]] = set()
        for game in self._official_schedule_games(year, "A"):
            visiting = normalize_text(str(self._game_field(game, "VisitingTeamName")))
            home = normalize_text(str(self._game_field(game, "HomeTeamName")))
            visiting_code = normalize_text(str(self._game_field(game, "VisitingTeamCode", "VisitingTeamNo")))
            home_code = normalize_text(str(self._game_field(game, "HomeTeamCode", "HomeTeamNo")))
            team_name = PUBLIC_TEAMS[club]
            team_away = team_name in visiting or club in visiting_code
            team_home = team_name in home or club in home_code
            if not (team_away or team_home):
                continue
            raw_time = self._game_field(game, "PreExeDate", "GameDate", "Date")
            # Match the official calendar: GameDate is the date shown in its
            # day cell. PreExeDate is primarily the planned execution time and
            # can move after a postponement; choosing the later value used to
            # hide the original postponed game on the wrong date.
            game_date = (
                self._calendar_date(self._game_field(game, "GameDate"), year)
                or self._calendar_date(self._game_field(game, "PreExeDate", "Date"), year)
            )
            if not game_date or game_date.year != year or game_date.month != month:
                continue
            sno = self._stat_number(self._game_field(game, "GameSno"))
            identity = (game_date.strftime("%Y-%m-%d"), sno)
            if identity in seen:
                continue
            seen.add(identity)
            visiting_score = normalize_text(str(self._game_field(game, "VisitingScore")))
            home_score = normalize_text(str(self._game_field(game, "HomeScore")))
            status = self._stat_number(self._game_field(game, "GameStatus"))
            status_text = " ".join(
                normalize_text(str(self._game_field(game, field)))
                for field in (
                    "PresentStatus", "GameStatusName", "StatusName", "GameResult",
                    "Remark", "Note", "GameNote", "StatusText",
                )
            )
            completed = status == 3
            delay_flags = [
                normalize_text(str(self._game_field(game, field))).lower()
                for field in (
                    "IsPostponed", "IsDelay", "IsDelayed", "DelayFlag",
                    "PostponeFlag", "GameDelay", "DelayStatus",
                )
            ]
            explicit_delay = any(marker in status_text for marker in ("延賽", "延期", "延後", "比賽延後"))
            flagged_delay = any(value in {"1", "y", "yes", "true", "delay", "postponed"} for value in delay_flags)
            no_decision = not normalize_text(str(self._game_field(
                game, "WinningPitcherName", "WinnerPitcherName", "LoserPitcherName"
            )))
            score_is_zero = visiting_score in {"", "0"} and home_score in {"", "0"}
            past_unplayed = (
                game_date.date() < datetime.now().date()
                and not completed and score_is_zero and no_decision
                and not any(marker in status_text for marker in ("比賽中", "保留"))
            )
            postponed = explicit_delay or flagged_delay or past_unplayed
            output.append({
                "date": game_date.strftime("%Y-%m-%d"),
                "day": game_date.day,
                "time": self._schedule_time(raw_time),
                "game_sno": sno,
                "team": club,
                "team_name": team_name,
                "opponent": home if team_away else visiting,
                "opponent_team": self._team_code(
                    home if team_away else visiting,
                    home_code if team_away else visiting_code,
                ),
                "opponent_pitcher": normalize_player_name(str(self._game_field(
                    game, "HomePitcherName" if team_away else "VisitingPitcherName"
                ))),
                "team_pitcher": normalize_player_name(str(self._game_field(
                    game, "VisitingPitcherName" if team_away else "HomePitcherName"
                ))),
                "visiting_pitcher": normalize_player_name(str(self._game_field(game, "VisitingPitcherName"))),
                "home_pitcher": normalize_player_name(str(self._game_field(game, "HomePitcherName"))),
                "venue": normalize_text(str(self._game_field(game, "FieldAbbe", "FieldName", "Location"))),
                "home_away": "客場" if team_away else "主場",
                "completed": completed,
                "team_score": visiting_score if team_away else home_score,
                "opponent_score": home_score if team_away else visiting_score,
                "status": status_text,
                "postponed": postponed,
                "year": year,
                "kind": "A",
            })
        sorted_output = sorted(output, key=lambda item: (item["date"], int(item["game_sno"])))
        # The schedule API can carry an incorrect starter name.  For finished
        # games, the first pitcher shown in each team's pitching table is the
        # official starter, so use the box score to correct the calendar.
        for item in sorted_output:
            if not item.get("completed") or item.get("postponed") or not item.get("game_sno"):
                continue
            try:
                report = self.query_game_report(int(item.get("year") or year), str(item.get("kind") or "A"), int(item["game_sno"]))
            except Exception:
                continue
            visiting_pitcher = normalize_player_name(str(report.get("visiting_pitcher", "")))
            home_pitcher = normalize_player_name(str(report.get("home_pitcher", "")))
            if visiting_pitcher:
                item["visiting_pitcher"] = visiting_pitcher
            if home_pitcher:
                item["home_pitcher"] = home_pitcher
            if item.get("home_away") == "客場":
                item["team_pitcher"] = visiting_pitcher or item.get("team_pitcher", "")
                item["opponent_pitcher"] = home_pitcher or item.get("opponent_pitcher", "")
            else:
                item["team_pitcher"] = home_pitcher or item.get("team_pitcher", "")
                item["opponent_pitcher"] = visiting_pitcher or item.get("opponent_pitcher", "")
            override_starter = opponent_starter_override(club, item.get("date"), item.get("game_sno"))
            if override_starter:
                item["opponent_pitcher"] = normalize_player_name(override_starter)
        return sorted_output

    @staticmethod
    def _lineup_name(lineup_text: str, roster_names: list[str]) -> str:
        matched = [name for name in roster_names if name and name in lineup_text]
        if matched:
            return max(matched, key=len)
        # A recently moved player can still appear in a recent box score even
        # when no longer present in today's active roster.
        text = normalize_text(lineup_text)
        match = re.match(
            r"^\s*\d*\s*(.+?)\s+(?:P|C|1B|2B|3B|SS|LF|CF|RF|DH|PH|PR)(?:\s|$)",
            text, re.I,
        )
        return normalize_player_name(match.group(1)) if match else ""

    def _box_batting_data(self, year: str, kind: str, sno: int) -> tuple[dict, list[dict]]:
        """Use the JSON endpoint that powers the official rendered box page."""
        disk_key = f"batting:{year}:{kind}:{sno}"
        persisted = PERSISTENT_PUBLIC_CACHE.get("boxes", disk_key, COMPLETED_BOX_CACHE_TTL)
        if persisted and isinstance(persisted[1], dict):
            value = persisted[1]
            return value.get("detail", {}), value.get("rows", [])
        box_url = f"https://cpbl.com.tw/box/index?year={year}&kindCode={kind}&gameSno={sno}"
        _, source = self._public_text(box_url)
        form, _, _ = parse_form(source)
        form.update({"Year": str(year), "KindCode": kind, "GameSno": str(sno)})
        payload = self._public_json("https://cpbl.com.tw/box/getlive", form, box_url)
        if not payload.get("Success"):
            return {}, []
        detail = self._json_value(payload.get("CurtGameDetailJson", {}))
        battings = self._json_value(payload.get("BattingJson", []))
        first_snos = self._json_value(payload.get("FirstSnoJson", []))
        if not isinstance(detail, dict) or self._stat_number(detail.get("GameStatus")) != 3:
            return detail if isinstance(detail, dict) else {}, []
        if not isinstance(battings, list) or not isinstance(first_snos, list):
            return detail, []
        people: dict[str, dict] = {}
        for item in first_snos:
            if not isinstance(item, dict):
                continue
            account = normalize_text(str(item.get("Acnt", "")))
            name = normalize_player_name(str(item.get("CHName", "")))
            if account and name:
                people.setdefault(account, {"name": name, "side": self._stat_number(item.get("VisitingHomeType"))})
        rows = []
        for batting in battings:
            if not isinstance(batting, dict):
                continue
            account = normalize_text(str(batting.get("HitterAcnt", "")))
            person = people.get(account)
            if not person:
                continue
            rows.append({"account": account, **person, **batting})
        PERSISTENT_PUBLIC_CACHE.put("boxes", disk_key, {"detail": detail, "rows": rows})
        return detail, rows

    @classmethod
    def _nested_dicts(cls, value: object) -> list[dict]:
        value = cls._json_value(value)
        found: list[dict] = []
        if isinstance(value, dict):
            found.append(value)
            for child in value.values():
                found.extend(cls._nested_dicts(child))
        elif isinstance(value, list):
            for child in value:
                found.extend(cls._nested_dicts(child))
        return found

    @staticmethod
    def _apply_pitching_table_starters(report: dict) -> dict:
        """Use the first pitcher row as the starter for each team."""
        pitching = report.get("pitching", {})
        if isinstance(pitching, dict):
            visiting_rows = pitching.get(1, []) or pitching.get("1", [])
            home_rows = pitching.get(2, []) or pitching.get("2", [])
            if visiting_rows:
                report["visiting_pitcher"] = normalize_player_name(str(visiting_rows[0].get("name", "")))
            if home_rows:
                report["home_pitcher"] = normalize_player_name(str(home_rows[0].get("name", "")))
        return report

    def query_game_report(self, year: int, kind: str, sno: int) -> dict:
        """Load one official box score only when a calendar game is opened."""
        key = (year, kind, sno)
        with self.box_score_cache_lock:
            cached = self.box_score_cache.get(key)
        if cached and time.time() - cached[0] < COMPLETED_BOX_CACHE_TTL:
            return cached[1]
        disk_key = f"report:{year}:{kind}:{sno}"
        persisted = PERSISTENT_PUBLIC_CACHE.get("boxes", disk_key, COMPLETED_BOX_CACHE_TTL)
        if persisted and isinstance(persisted[1], dict):
            report = persisted[1]
            for group in ("batting", "pitching"):
                if isinstance(report.get(group), dict):
                    report[group] = {int(side): rows for side, rows in report[group].items()}
            self._apply_pitching_table_starters(report)
            with self.box_score_cache_lock:
                self.box_score_cache[key] = (persisted[0], report)
            return report
        box_url = f"https://cpbl.com.tw/box/index?year={year}&kindCode={kind}&gameSno={sno}"
        _, source = self._public_text(box_url)
        form, _, _ = parse_form(source)
        form.update({"Year": str(year), "KindCode": kind, "GameSno": str(sno)})
        payload = self._public_json("https://cpbl.com.tw/box/getlive", form, box_url)
        if not payload.get("Success"):
            raise RuntimeError("中職官網尚未提供這場比賽的計分板資料。")
        detail = self._json_value(payload.get("CurtGameDetailJson", {}))
        if not isinstance(detail, dict):
            detail = {}
        first_snos = self._json_value(payload.get("FirstSnoJson", []))
        people: dict[str, dict] = {}
        if isinstance(first_snos, list):
            for item in first_snos:
                if not isinstance(item, dict):
                    continue
                account = normalize_text(str(item.get("Acnt", "")))
                if account:
                    people[account] = {
                        "name": normalize_player_name(str(item.get("CHName", ""))),
                        "side": self._stat_number(item.get("VisitingHomeType")),
                        "lineup": self._stat_number(item.get("Lineup")),
                        "position": normalize_text(str(item.get("DefendStationCode", ""))),
                    }

        batting_source = self._json_value(payload.get("BattingJson", []))
        batting_by_player: dict[tuple[int, str], dict] = {}
        seen_batting_rows: set[str] = set()
        batting_numeric_fields = (
            "HitCnt", "ScoreCnt", "HittingCnt", "TwoBaseHitCnt", "ThreeBaseHitCnt",
            "HomeRunCnt", "RunBattedINCnt", "BasesONBallsCnt",
            "IntentionalBasesONBallsCnt", "HitBYPitchCnt", "StrikeOutCnt",
            "SacrificeHitCnt", "SacrificeFlyCnt",
        )
        for item in batting_source if isinstance(batting_source, list) else []:
            if not isinstance(item, dict) or "HitCnt" not in item:
                continue
            row_identity = json.dumps(item, ensure_ascii=False, sort_keys=True, default=str)
            if row_identity in seen_batting_rows:
                continue
            seen_batting_rows.add(row_identity)
            account = normalize_text(str(item.get("HitterAcnt", item.get("Acnt", ""))))
            person = people.get(account, {})
            name = normalize_player_name(str(item.get("HitterName", person.get("name", ""))))
            side = self._stat_number(item.get("VisitingHomeType")) or int(person.get("side", 0))
            if not name or side not in {1, 2}:
                continue
            # The rendered CPBL box score marks starters with a batting-order
            # number on the batting record itself.  A substitute can inherit
            # the same defensive/lineup slot in FirstSnoJson, so never use
            # that initial-list number when BattingJson explicitly supplies a
            # blank/zero Lineup value.
            lineup = self._stat_number(item.get("Lineup"))
            record = {
                **item, "name": name, "side": side,
                "lineup": lineup,
                "position": normalize_text(str(item.get("DefendStation", person.get("position", "")))),
            }
            record["is_starter"] = 1 <= int(record["lineup"]) <= 9
            signature = (side, account or name)
            current = batting_by_player.get(signature)
            if current is None:
                batting_by_player[signature] = record
            else:
                # CPBL's BattingJson can contain more than one row for the same
                # player in one game (for example after substitutions/position
                # changes).  The previous implementation kept only the row with
                # the larger AB, which could drop HR/RBI/BB from another row and
                # make team totals differ from the official team batting table.
                for field in batting_numeric_fields:
                    current[field] = self._stat_number(current.get(field)) + self._stat_number(record.get(field))
                if not self._stat_number(current.get("lineup")) and self._stat_number(record.get("lineup")):
                    current["lineup"] = record.get("lineup")
                if not normalize_text(str(current.get("position", ""))) and normalize_text(str(record.get("position", ""))):
                    current["position"] = record.get("position")
                current["is_starter"] = bool(current.get("is_starter")) or bool(record.get("is_starter"))

        pitching_source = self._json_value(payload.get("PitchingJson", []))
        pitching_items = [
            item for item in pitching_source
            if isinstance(item, dict) and "InningPitchedCnt" in item and any(key in item for key in ("PitcherName", "PitcherAcnt"))
        ] if isinstance(pitching_source, list) else []
        if not pitching_items:
            pitching_items = [
                item for item in self._nested_dicts(payload)
                if "InningPitchedCnt" in item and any(key in item for key in ("PitcherName", "PitcherAcnt"))
            ]

        pitcher_by_player: dict[tuple[int, str], dict] = {}
        for order, item in enumerate(pitching_items):
            if "InningPitchedCnt" not in item or not any(key in item for key in ("PitcherName", "PitcherAcnt")):
                continue
            account = normalize_text(str(item.get("PitcherAcnt", item.get("Acnt", ""))))
            person = people.get(account, {})
            name = normalize_player_name(str(item.get("PitcherName", person.get("name", ""))))
            side = self._stat_number(item.get("VisitingHomeType")) or int(person.get("side", 0))
            if not name or side not in {1, 2}:
                continue
            record = {**item, "name": name, "side": side, "_order": order}
            signature = (side, account or name)
            current = pitcher_by_player.get(signature)
            if current is None or self._stat_number(record.get("PitchCnt")) >= self._stat_number(current.get("PitchCnt")):
                if current is not None:
                    record["_order"] = min(self._stat_number(current.get("_order")), order)
                pitcher_by_player[signature] = record

        visiting = normalize_text(str(detail.get("VisitingTeamName", "客隊")))
        home = normalize_text(str(detail.get("HomeTeamName", "主隊")))
        report = {
            "year": year, "kind": kind, "game_sno": sno,
            "date": normalize_text(str(detail.get("GameDate", detail.get("PreExeDate", ""))))[:10],
            "venue": normalize_text(str(detail.get("FieldAbbe", ""))),
            "status": self._stat_number(detail.get("GameStatus")),
            "visiting": visiting, "home": home,
            "visiting_code": self._team_code(visiting, normalize_text(str(detail.get("VisitingTeamCode", "")))),
            "home_code": self._team_code(home, normalize_text(str(detail.get("HomeTeamCode", "")))),
            "visiting_score": self._stat_number(detail.get("VisitingTotalScore", detail.get("VisitingScore"))),
            "home_score": self._stat_number(detail.get("HomeTotalScore", detail.get("HomeScore"))),
            "winning_pitcher": normalize_player_name(str(self._game_field(detail, "WinningPitcherName", "WinnerPitcherName"))),
            "losing_pitcher": normalize_player_name(str(self._game_field(detail, "LosingPitcherName", "LoserPitcherName"))),
            "visiting_hits": self._stat_number(detail.get("VisitingTotalHits", detail.get("VisitingHittingCnt"))),
            "home_hits": self._stat_number(detail.get("HomeTotalHits", detail.get("HomeHittingCnt"))),
            "visiting_errors": self._stat_number(detail.get("VisitingTotalErrors", detail.get("VisitingErrorCnt"))),
            "home_errors": self._stat_number(detail.get("HomeTotalErrors", detail.get("HomeErrorCnt"))),
            "visiting_pitcher": normalize_player_name(str(detail.get("VisitingPitcherName", ""))),
            "home_pitcher": normalize_player_name(str(detail.get("HomePitcherName", ""))),
            "batting": {
                1: sorted((r for r in batting_by_player.values() if r["side"] == 1), key=lambda r: (int(r["lineup"] or 99), r["name"])),
                2: sorted((r for r in batting_by_player.values() if r["side"] == 2), key=lambda r: (int(r["lineup"] or 99), r["name"])),
            },
            "pitching": {
                1: sorted((r for r in pitcher_by_player.values() if r["side"] == 1), key=lambda r: (self._stat_number(r.get("_order")), r["name"])),
                2: sorted((r for r in pitcher_by_player.values() if r["side"] == 2), key=lambda r: (self._stat_number(r.get("_order")), r["name"])),
            },
        }
        self._apply_pitching_table_starters(report)
        with self.box_score_cache_lock:
            self.box_score_cache[key] = (time.time(), report)
        if int(report.get("status", 0)) == 3:
            PERSISTENT_PUBLIC_CACHE.put("boxes", disk_key, report)
        return report

    def team_command_center(
        self, club: str, today: datetime | None = None,
        batting_start: datetime | None = None, batting_end: datetime | None = None,
        progress=None,
    ) -> dict:
        """Build four scouting views from one shared schedule/box-score pipeline."""
        if club not in PUBLIC_TEAMS:
            raise RuntimeError("球隊選擇不正確。")
        today = today or datetime.now()
        day0 = datetime(today.year, today.month, today.day)
        batting_start = batting_start or (day0 - timedelta(days=13))
        batting_end = batting_end or day0
        batting_start = datetime(batting_start.year, batting_start.month, batting_start.day)
        batting_end = datetime(batting_end.year, batting_end.month, batting_end.day)
        if batting_start > batting_end:
            raise RuntimeError("近況打擊起始日期不可晚於結束日期。")
        start7 = day0 - timedelta(days=6)
        cache_key = (
            club, day0.strftime("%Y-%m-%d"),
            batting_start.strftime("%Y-%m-%d"), batting_end.strftime("%Y-%m-%d"),
        )
        now = time.time()
        with self.command_center_cache_lock:
            cached = self.command_center_cache.get(cache_key)
            if cached is not None and now - cached[0] < COMMAND_CENTER_CACHE_TTL:
                data = copy.deepcopy(cached[1])
                data.setdefault("quality", {})["戰情中心快取"] = "命中"
                if progress:
                    progress(1, 1, "戰情中心快取命中")
                return data
            if cached is not None:
                self.command_center_cache.pop(cache_key, None)
        schedule = self._official_schedule_games(today.year, "A")
        scheduled: list[dict] = []
        seen_schedule: set[tuple[str, int]] = set()
        for game in schedule:
            visiting = normalize_text(str(self._game_field(game, "VisitingTeamName")))
            home = normalize_text(str(self._game_field(game, "HomeTeamName")))
            visiting_code = normalize_text(str(self._game_field(game, "VisitingTeamCode", "VisitingTeamNo")))
            home_code = normalize_text(str(self._game_field(game, "HomeTeamCode", "HomeTeamNo")))
            away = PUBLIC_TEAMS[club] in visiting or club in visiting_code
            home_team = PUBLIC_TEAMS[club] in home or club in home_code
            if not (away or home_team):
                continue
            game_date = (
                self._calendar_date(self._game_field(game, "GameDate"), today.year)
                or self._calendar_date(self._game_field(game, "PreExeDate", "Date"), today.year)
            )
            sno = self._stat_number(self._game_field(game, "GameSno"))
            if not game_date or not sno:
                continue
            identity = (game_date.strftime("%Y-%m-%d"), sno)
            if identity in seen_schedule:
                continue
            seen_schedule.add(identity)
            status_text = " ".join(
                normalize_text(str(self._game_field(game, field)))
                for field in ("PresentStatus", "GameStatusName", "StatusName", "Remark", "Note")
            )
            scheduled.append({
                "date": game_date, "sno": sno, "raw": game, "away": away,
                "starter": normalize_player_name(str(self._game_field(
                    game, "VisitingPitcherName" if away else "HomePitcherName"
                ))),
                "opponent": home if away else visiting,
                "postponed": any(marker in status_text for marker in ("延賽", "延期", "延後")),
            })
        scheduled.sort(key=lambda item: (item["date"], item["sno"]))

        recent_games = [
            item for item in scheduled
            if (batting_start <= item["date"] <= batting_end)
            or (start7 <= item["date"] <= day0)
        ]
        cache_hits = 0
        for item in recent_games:
            key = (today.year, "A", item["sno"])
            with self.box_score_cache_lock:
                cached = self.box_score_cache.get(key)
            if cached and time.time() - cached[0] < COMPLETED_BOX_CACHE_TTL:
                cache_hits += 1

        reports: list[tuple[dict, dict]] = []
        failures = 0
        local = threading.local()
        def load(item: dict) -> tuple[dict, dict | None]:
            if not hasattr(local, "client"):
                local.client = self._query_worker()
            try:
                return item, local.client.query_game_report(today.year, "A", item["sno"])
            except RuntimeError:
                return item, None
        if recent_games:
            with ThreadPoolExecutor(max_workers=min(4, len(recent_games)), thread_name_prefix="command-center") as executor:
                futures = [executor.submit(load, item) for item in recent_games]
                for done, future in enumerate(as_completed(futures), 1):
                    item, report = future.result()
                    if report and int(report.get("status", 0)) == 3:
                        reports.append((item, report))
                    else:
                        failures += 1
                    if progress:
                        progress(done, len(recent_games), f"讀取近況賽事 {done}/{len(recent_games)}")
        reports.sort(key=lambda pair: pair[0]["date"])

        roster = self.load_active_roster()
        pitcher_account_by_name = {
            normalize_player_name(player["name"]): player["account"]
            for player in roster.players
            if player["position"] == "投手" and player.get("account")
        }

        def with_pitcher_account(row: dict) -> dict:
            if self._pitcher_account_from_row(row):
                return row
            name = normalize_player_name(str(row.get("name", row.get("PitcherName", ""))))
            account = pitcher_account_by_name.get(name)
            if not account:
                return row
            enriched = dict(row)
            enriched["Acnt"] = account
            return enriched

        opponent_pitcher_rows_for_split: list[dict] = []
        for game, report in reports:
            if not (batting_start <= game["date"] <= batting_end):
                continue
            side = 1 if report.get("visiting_code") == club or PUBLIC_TEAMS[club] == report.get("visiting") else 2
            opponent_side = 2 if side == 1 else 1
            opponent_pitcher_rows_for_split.extend(
                with_pitcher_account(row)
                for row in report.get("pitching", {}).get(opponent_side, [])
            )
            starter_name = normalize_player_name(str(
                report.get("visiting_pitcher" if opponent_side == 1 else "home_pitcher", "")
            ))
            starter_name = opponent_starter_override(club, game["date"], game.get("sno")) or starter_name
            if starter_name:
                opponent_pitcher_rows_for_split.append(with_pitcher_account({"name": starter_name}))
        foreign_cache_loaded, foreign_cache_total = self._preload_pitcher_foreign_flags(
            opponent_pitcher_rows_for_split,
            progress=progress,
        )

        batter_totals: dict[str, dict] = {}
        pitcher_role_totals: dict[str, dict] = {
            "洋投先發": {"分類": "洋投先發", "G": 0, "PA": 0, "AB": 0, "H": 0, "2B": 0, "3B": 0, "HR": 0, "BB": 0, "HBP": 0, "SO": 0, "SF": 0, "TB": 0},
            "本土先發": {"分類": "本土先發", "G": 0, "PA": 0, "AB": 0, "H": 0, "2B": 0, "3B": 0, "HR": 0, "BB": 0, "HBP": 0, "SO": 0, "SF": 0, "TB": 0},
            "本土牛棚": {"分類": "本土牛棚", "G": 0, "PA": 0, "AB": 0, "H": 0, "2B": 0, "3B": 0, "HR": 0, "BB": 0, "HBP": 0, "SO": 0, "SF": 0, "TB": 0},
        }
        pitcher_role_seen_games: dict[str, set[tuple[str, int]]] = {
            "洋投先發": set(), "本土先發": set(), "本土牛棚": set(),
        }
        pitcher_role_games: list[dict] = []
        relief_usage: dict[str, dict] = {}
        starters_seen: set[str] = set()
        for game, report in reports:
            side = 1 if report.get("visiting_code") == club or PUBLIC_TEAMS[club] == report.get("visiting") else 2
            if batting_start <= game["date"] <= batting_end:
                batting = report.get("batting", {}).get(side, [])
                for row in batting:
                    name = str(row.get("name", ""))
                    if not name:
                        continue
                    total = batter_totals.setdefault(name, {
                        "球員": name, "G": 0, "PA": 0, "AB": 0, "R": 0, "H": 0,
                        "2B": 0, "3B": 0, "HR": 0, "RBI": 0, "BB": 0, "HBP": 0, "SO": 0,
                    })
                    total["G"] += 1
                    mapping = {
                        "AB": "HitCnt", "R": "ScoreCnt", "H": "HittingCnt", "2B": "TwoBaseHitCnt",
                        "3B": "ThreeBaseHitCnt", "HR": "HomeRunCnt", "RBI": "RunBattedINCnt",
                        "BB": "BasesONBallsCnt", "HBP": "HitBYPitchCnt", "SO": "StrikeOutCnt",
                    }
                    values = {key: self._stat_number(row.get(field)) for key, field in mapping.items()}
                    values["BB"] += self._stat_number(row.get("IntentionalBasesONBallsCnt"))
                    for key, value in values.items():
                        total[key] += value
                    total["PA"] += values["AB"] + values["BB"] + values["HBP"] + self._stat_number(row.get("SacrificeHitCnt")) + self._stat_number(row.get("SacrificeFlyCnt"))
                opponent_side = 2 if side == 1 else 1
                game_identity = (game["date"].strftime("%Y-%m-%d"), int(game["sno"]))
                opponent_starter_name = normalize_player_name(str(
                    report.get("visiting_pitcher" if opponent_side == 1 else "home_pitcher", "")
                ))
                override_starter_name = opponent_starter_override(club, game["date"], game.get("sno"))
                starter_source = "投手表第一位"
                if override_starter_name:
                    opponent_starter_name = normalize_player_name(override_starter_name)
                    starter_source = "手動修正"
                pitching_rows = [
                    with_pitcher_account(row)
                    for row in report.get("pitching", {}).get(opponent_side, [])
                ]
                starter_row_name = ""
                for row in pitching_rows:
                    row_name = normalize_player_name(str(row.get("name", "")))
                    if opponent_starter_name and row_name == opponent_starter_name:
                        starter_row_name = row_name
                        break
                if not starter_row_name and pitching_rows:
                    starter_row_name = normalize_player_name(str(pitching_rows[0].get("name", "")))
                game_role = ""
                for index, row in enumerate(pitching_rows):
                    pitcher_name = normalize_player_name(str(row.get("name", "")))
                    if not pitcher_name:
                        continue
                    # This is the opponent-side pitching table.  Classify the
                    # pitchers that the selected club actually batted against,
                    # never the selected club's own pitchers.  The starter is
                    # resolved from CPBL's explicit starter field first, not by
                    # blindly trusting the pitching-table row order.
                    is_foreign = self._is_foreign_pitcher_row(row, allow_network=False)
                    is_explicit_starter = bool(starter_row_name and pitcher_name == starter_row_name)
                    if is_explicit_starter or (not starter_row_name and index == 0):
                        role = "洋投先發" if is_foreign else "本土先發"
                    elif is_foreign:
                        continue
                    else:
                        role = "本土牛棚"
                    if role in {"洋投先發", "本土先發"}:
                        game_role = role
                    values = self._box_pitching_allowed_values(row)
                    total = pitcher_role_totals[role]
                    pitcher_role_seen_games[role].add(game_identity)
                    for key in ("PA", "AB", "H", "2B", "3B", "HR", "BB", "HBP", "SO", "SF", "TB"):
                        total[key] += values.get(key, 0)
                if not game_role and opponent_starter_name:
                    starter_row = with_pitcher_account({"name": opponent_starter_name})
                    game_role = "洋投先發" if self._is_foreign_pitcher_row(starter_row, allow_network=False) else "本土先發"
                    pitcher_role_seen_games[game_role].add(game_identity)
                if opponent_starter_name:
                    pitcher_role_games.append({
                        "日期": game["date"].strftime("%Y/%m/%d"),
                        "場次": int(game["sno"]),
                        "對方先發": opponent_starter_name,
                        "分類": game_role or "未判斷",
                        "來源": starter_source,
                    })
            if start7 <= game["date"] <= day0:
                pitching = report.get("pitching", {}).get(side, [])
                if pitching:
                    starters_seen.add(str(pitching[0].get("name", "")))
                for row in pitching[1:]:
                    name = str(row.get("name", ""))
                    if not name:
                        continue
                    usage = relief_usage.setdefault(name, {"球員": name, "dates": [], "pitches": {}, "IP_outs": 0})
                    date_key = game["date"].strftime("%Y-%m-%d")
                    if date_key not in usage["dates"]:
                        usage["dates"].append(date_key)
                    usage["pitches"][date_key] = usage["pitches"].get(date_key, 0) + self._stat_number(row.get("PitchCnt"))
                    usage["IP_outs"] += self._stat_number(row.get("InningPitchedCnt")) * 3 + self._stat_number(row.get("InningPitchedDiv3Cnt"))

        active_batter_names = {
            player["name"]
            for player in roster.players
            if player["team"] == club
            and player.get("level") == "一軍"
            and player["position"] in BATTING_POSITIONS
        }
        team_pitchers = [
            player
            for player in roster.players
            if player["team"] == club
            and player.get("level") == "一軍"
            and player["position"] == "投手"
        ]

        batter_status = []
        for total in batter_totals.values():
            if total["球員"] not in active_batter_names:
                continue
            ab, hits = int(total["AB"]), int(total["H"])
            total["AVG"] = hits / ab if ab else None
            obp_den = ab + int(total["BB"]) + int(total["HBP"])
            total["OBP"] = (hits + int(total["BB"]) + int(total["HBP"])) / obp_den if obp_den else None
            total["SLG"] = (hits + int(total["2B"]) + 2 * int(total["3B"]) + 3 * int(total["HR"])) / ab if ab else None
            avg = total["AVG"]
            total["狀態"] = "火熱" if avg is not None and avg >= .300 else ("低潮" if avg is not None and avg < .180 else "穩定")
            batter_status.append(total)
        batter_status.sort(key=lambda item: (-int(item["PA"]), item["球員"]))

        pitcher_role_splits: list[dict] = []
        for role in ("洋投先發", "本土先發", "本土牛棚"):
            item = pitcher_role_totals[role]
            item["G"] = len(pitcher_role_seen_games[role])
            ab, hits = int(item["AB"]), int(item["H"])
            bb, hbp, sf = int(item["BB"]), int(item["HBP"]), int(item["SF"])
            item["AVG"] = hits / ab if ab else None
            obp_den = ab + bb + hbp + sf
            item["OBP"] = (hits + bb + hbp) / obp_den if obp_den else None
            item["SLG"] = int(item["TB"]) / ab if ab else None
            pitcher_role_splits.append(item)

        rotation_starters = {item["starter"] for item in scheduled if item["starter"]}
        bullpen = []
        bullpen_dates = [start7 + timedelta(days=offset) for offset in range(7)]
        for player in team_pitchers:
            name = player["name"]
            if name in rotation_starters and name not in relief_usage:
                continue
            usage = relief_usage.get(name, {"球員": name, "dates": [], "pitches": {}, "IP_outs": 0})
            dates = sorted(datetime.strptime(value, "%Y-%m-%d") for value in usage["dates"] if datetime.strptime(value, "%Y-%m-%d") >= start7)
            pitches7 = sum(usage["pitches"].get(value.strftime("%Y-%m-%d"), 0) for value in dates)
            recent3 = [value for value in dates if value >= day0 - timedelta(days=2)]
            last_date = max(dates) if dates else None
            yesterday = day0 - timedelta(days=1)
            back_to_back = day0 in dates and yesterday in dates
            if last_date == day0 and (back_to_back or usage["pitches"].get(day0.strftime("%Y-%m-%d"), 0) >= 25):
                availability = "建議休息"
            elif back_to_back or len(recent3) >= 2 or pitches7 >= 45:
                availability = "注意"
            else:
                availability = "可用"
            outs = int(usage["IP_outs"])
            bullpen.append({
                "背號": player.get("number", ""), "球員": name, "APP": len(dates),
                "IP": f"{outs // 3}.{outs % 3}", "P": pitches7,
                "最後登板": last_date.strftime("%m/%d") if last_date else "近7天未登板",
                "每日用球": {
                    date.strftime("%Y-%m-%d"): usage["pitches"].get(date.strftime("%Y-%m-%d"))
                    for date in bullpen_dates
                },
                "可用性": availability,
            })
        order = {"建議休息": 0, "注意": 1, "可用": 2}
        bullpen.sort(key=lambda item: (order[item["可用性"]], -int(item["P"]), item["球員"]))

        against_hawks: list[dict] = []
        against_hawks_note = ""
        try:
            def matchup_progress(done: int, total: int, label: str) -> None:
                if progress:
                    progress(done, total, f"對台鋼打擊成績｜{label}")
            against_hawks, against_hawks_note = self.team_batting_vs_hawks(
                club, today.year, today.year, matchup_progress
            )
        except Exception as exc:
            against_hawks_note = f"無法產生對台鋼打擊成績：{exc}"

        schedule_cached = self.schedule_cache.get((today.year, "A"))
        quality = {
            "產生時間": datetime.now().strftime("%Y/%m/%d %H:%M:%S"),
            "名單時間": time.strftime("%Y/%m/%d %H:%M:%S", time.localtime(roster.loaded_at)),
            "賽程時間": time.strftime("%Y/%m/%d %H:%M:%S", time.localtime(schedule_cached[0])) if schedule_cached else "本次即時讀取",
            "近況打擊區間": f"{batting_start.strftime('%Y/%m/%d')}～{batting_end.strftime('%Y/%m/%d')}",
            "候選場次": len(recent_games), "成功盒分數": len(reports),
            "缺漏場次": failures, "盒分數快取命中": cache_hits,
            "投手國籍快取": f"{foreign_cache_loaded}/{foreign_cache_total}",
            "投手類型判斷": "優先使用 CPBL 個人頁國籍／出生地快取；缺漏時才用登錄姓名判斷。",
        }
        data = {
            "club": club, "batters": batter_status, "bullpen": bullpen,
            "batting_range": f"{batting_start.strftime('%Y/%m/%d')}～{batting_end.strftime('%Y/%m/%d')}",
            "bullpen_dates": [
                {"key": date.strftime("%Y-%m-%d"), "label": date.strftime("%m/%d")}
                for date in bullpen_dates
            ],
            "pitcher_role_splits": pitcher_role_splits,
            "pitcher_role_games": pitcher_role_games,
            "against_hawks": against_hawks, "against_hawks_note": against_hawks_note,
            "quality": quality,
        }
        with self.command_center_cache_lock:
            self.command_center_cache[cache_key] = (time.time(), copy.deepcopy(data))
        return data

    def pregame_roster_preview(self, opponent: str, year: int) -> dict:
        """Return editable first-team roster groups without running matchups."""
        if opponent not in PUBLIC_TEAMS or opponent == "AKP":
            raise RuntimeError("請選擇台鋼以外的對戰球隊。")
        roster = self.load_active_roster(force=True)
        teams: dict[str, dict] = {}
        for club in ("AKP", opponent):
            roles = {item["account"]: item for item in self.pitcher_roles_for_team(club, year)}
            pitchers, hitters = [], []
            reserve_pitchers, reserve_hitters = [], []
            for player in roster.players:
                if player["team"] != club:
                    continue
                item = dict(player)
                if player["position"] == "投手":
                    role = roles.get(player["account"], {"role": "未分類", "starts": 0, "reliefs": 0})
                    item.update(role)
                    item["selected"] = (
                        player.get("level") == "一軍"
                        and role["role"] != "先發投手"
                        and not role.get("is_foreign", False)
                    )
                    (pitchers if player.get("level") == "一軍" else reserve_pitchers).append(item)
                elif player["position"] in BATTING_POSITIONS:
                    item["selected"] = player.get("level") == "一軍"
                    (hitters if player.get("level") == "一軍" else reserve_hitters).append(item)
            pitchers.sort(key=lambda p: (0 if p.get("role") == "後援投手" else 1, int(p.get("number") or 999), p["name"]))
            hitters.sort(key=lambda p: (int(p.get("number") or 999), p["name"]))
            reserve_pitchers.sort(key=lambda p: (int(p.get("number") or 999), p["name"]))
            reserve_hitters.sort(key=lambda p: (int(p.get("number") or 999), p["name"]))
            teams[club] = {
                "pitchers": pitchers, "hitters": hitters,
                "reserve_pitchers": reserve_pitchers, "reserve_hitters": reserve_hitters,
            }
        return {"opponent": opponent, "year": year, "teams": teams, "loaded_at": roster.loaded_at}

    def generate_pregame_report(
        self, opponent: str, hawks_pitcher_accounts: list[str], opponent_hitter_accounts: list[str],
        opponent_pitcher_accounts: list[str], hawks_hitter_accounts: list[str],
        hawks_pitcher_manual: list[str], opponent_hitter_manual: list[str],
        opponent_pitcher_manual: list[str], hawks_hitter_manual: list[str],
        include_team_splits: bool, year_start: int, year_end: int, progress=None,
    ) -> dict:
        """Run both bullpen matchup directions and six TSG batting views."""
        if opponent not in PUBLIC_TEAMS or opponent == "AKP":
            raise RuntimeError("戰前報告對戰球隊不正確。")
        roster = self.load_active_roster()
        roster_by_account = {p["account"]: p for p in roster.players}

        def checked(accounts: list[str], club: str, positions: set[str]) -> list[Player]:
            valid = []
            for account in dict.fromkeys(accounts):
                player = roster_by_account.get(account)
                if player and player["team"] == club and player["position"] in positions:
                    valid.append(Player(player["name"], player["name"], player["account"], player.get("number", "")))
            return valid

        def manual(values: list[str], club: str, positions: set[str]) -> list[Player]:
            output: list[Player] = []
            for raw in dict.fromkeys(normalize_player_name(value) for value in values if normalize_player_name(value)):
                number = raw.lstrip("#＃")
                matches = [
                    player for player in roster.players
                    if player["team"] == club and player["position"] in positions
                    and (player["name"] == raw or (number.isdigit() and player.get("number") == number))
                ]
                if len(matches) > 1:
                    raise RuntimeError(f"手動輸入「{raw}」對應多位球員，請改輸入完整姓名。")
                if matches:
                    player = matches[0]
                    output.append(Player(player["name"], player["name"], player["account"], player.get("number", "")))
                elif number.isdigit():
                    raise RuntimeError(f"找不到背號「{raw}」，請改輸入球員完整姓名。")
                else:
                    output.append(self.resolve_player(raw))
            return output

        def combine(selected: list[Player], extra: list[Player]) -> list[Player]:
            return list({player.account: player for player in selected + extra}.values())

        hawks_pitchers = combine(checked(hawks_pitcher_accounts, "AKP", {"投手"}), manual(hawks_pitcher_manual, "AKP", {"投手"}))
        opponent_hitters = combine(checked(opponent_hitter_accounts, opponent, BATTING_POSITIONS), manual(opponent_hitter_manual, opponent, BATTING_POSITIONS))
        opponent_pitchers = combine(checked(opponent_pitcher_accounts, opponent, {"投手"}), manual(opponent_pitcher_manual, opponent, {"投手"}))
        hawks_hitters = combine(checked(hawks_hitter_accounts, "AKP", BATTING_POSITIONS), manual(hawks_hitter_manual, "AKP", BATTING_POSITIONS))
        if not all((hawks_pitchers, opponent_hitters, opponent_pitchers, hawks_hitters)):
            raise RuntimeError("雙方牛棚投手與一軍打者都至少要勾選一位。")
        if len(hawks_pitchers) * len(opponent_hitters) > 200 or len(opponent_pitchers) * len(hawks_hitters) > 200:
            raise RuntimeError("任一方向最多 200 組對戰，請在預覽名單取消部分球員。")

        split_pitchers = [
            Player(player["name"], player["name"], player["account"], player.get("number", ""))
            for player in roster.players
            if player["team"] == "AKP" and player.get("level") == "一軍" and player["position"] == "投手"
        ] if include_team_splits else []
        total = len(hawks_pitchers) * 2 + len(opponent_pitchers) * 2 + len(split_pitchers) * 3 + 6
        completed = 0
        def phase(done: int, phase_total: int, label: str) -> None:
            if progress:
                progress(min(total, completed + done), total, label)

        hawks_vs_opponent, _ = self.query_batch_players(
            opponent_hitters, hawks_pitchers, year_start, year_end, phase
        )
        completed += len(hawks_pitchers) * 2
        opponent_vs_hawks, _ = self.query_batch_players(
            hawks_hitters, opponent_pitchers, year_start, year_end, phase
        )
        completed += len(opponent_pitchers) * 2

        split_warning = ""
        try:
            def split_progress(done: int, split_total: int, label: str) -> None:
                if progress:
                    progress(min(total, completed + done), total, label)
            team_splits = (
                self.query_pitcher_team_splits(split_pitchers, year_start, year_end, split_progress)
                if split_pitchers else []
            )
        except Exception as exc:
            team_splits = []
            split_warning = f"投手對各隊拆分：{exc}"
        completed += len(split_pitchers) * 3

        batting: dict[str, list[dict]] = {}
        warnings: list[str] = [split_warning] if split_warning else []
        # A game-day report must not reuse a season total captured before the
        # latest completed game in the same long-running app session.
        self.hawks_batting_cache.pop((year_end, "season", False, "A"), None)
        for period in ("season", "last5", "last10"):
            for risp in (False, True):
                key = f"{period}_{'risp' if risp else 'all'}"
                try:
                    if risp and period in {"last5", "last10"} and self.last_hawks_game_dates:
                        dates = self.last_hawks_game_dates
                        batting[key] = self._record_team_batting(
                            year_end, min(dates), max(dates), risp=True, kind="A"
                        )
                    else:
                        batting[key] = self.query_hawks_batting(period, year_end, risp, "A")
                except Exception as exc:
                    batting[key] = []
                    warnings.append(f"{key}：{exc}")
                completed += 1
                if progress:
                    progress(completed, total, f"整理台鋼{'得點圈' if risp else ''}{period}打擊")
        return {
            "opponent": opponent, "year_start": year_start, "year_end": year_end,
            "hawks_vs_opponent": hawks_vs_opponent,
            "opponent_vs_hawks": opponent_vs_hawks,
            "team_splits": team_splits,
            "team_splits_included": include_team_splits,
            "batting": batting, "warnings": warnings,
            "data_notes": [
                "被打擊率、被上壘率及左右打被打擊率取自 BBR4710 官方投打結果。",
                "BBR4710 未提供投球局數、自責分、滾地球與飛球原始欄位，因此被防禦率與滾飛比不推估，顯示為「—」。",
            ],
            "generated_at": datetime.now().strftime("%Y/%m/%d %H:%M:%S"),
            "selections": {
                "hawks_pitchers": [p.canonical_name for p in hawks_pitchers],
                "opponent_hitters": [p.canonical_name for p in opponent_hitters],
                "opponent_pitchers": [p.canonical_name for p in opponent_pitchers],
                "hawks_hitters": [p.canonical_name for p in hawks_hitters],
            },
        }

    @staticmethod
    def _detail_team_side(detail: dict, club: str) -> int:
        names = PUBLIC_TEAMS.get(club, "")
        for side, prefix in ((1, "Visiting"), (2, "Home")):
            code = normalize_text(str(detail.get(prefix + "TeamCode", detail.get(prefix + "TeamNo", ""))))
            name = normalize_text(str(detail.get(prefix + "TeamName", "")))
            if club in code or names in name:
                return side
        return 0

    def _hawks_recent_games(self, year: int, game_count: int, kind: str = "A") -> list[dict]:
        # The public schedule is a Vue page. Its HTML only contains the current
        # month shell; the official endpoint below returns the entire selected
        # year, including March through June when the page currently shows July.
        schedule_url = "https://cpbl.com.tw/schedule"
        _, schedule = self._public_text(schedule_url)
        token_match = re.search(
            r"url\s*:\s*['\"]/?schedule/getgamedatas['\"][\s\S]{0,1200}?"
            r"RequestVerificationToken\s*:\s*['\"]([^'\"]+)['\"]",
            schedule, re.I,
        )
        if not token_match:
            raise RuntimeError("中職官網賽程驗證格式已變更，無法取得全年賽程。")
        try:
            payload = self._public_json(
                "https://cpbl.com.tw/schedule/getgamedatas",
                {"calendar": f"{year}/01/01", "location": "", "kindCode": kind},
                schedule_url,
                {"RequestVerificationToken": token_match.group(1)},
            )
            game_data = self._json_value(payload.get("GameDatas", []))
        except RuntimeError as exc:
            raise RuntimeError(f"無法取得中職全年賽程：{exc}") from exc
        games: list[tuple[datetime, int, str, str]] = []
        game_positions: dict[tuple[str, str, int], int] = {}
        for game in self._schedule_games(game_data):
            visiting = normalize_text(str(self._game_field(game, "VisitingTeamName")))
            home = normalize_text(str(self._game_field(game, "HomeTeamName")))
            visiting_code = normalize_text(str(self._game_field(game, "VisitingTeamCode", "VisitingTeamNo")))
            home_code = normalize_text(str(self._game_field(game, "HomeTeamCode", "HomeTeamNo")))
            is_hawks = any("台鋼雄鷹" in name for name in (visiting, home)) or any("AKP" in code for code in (visiting_code, home_code))
            game_kind = normalize_text(str(self._game_field(game, "KindCode") or kind))
            if not is_hawks or game_kind != kind:
                continue
            sno = self._stat_number(self._game_field(game, "GameSno"))
            game_year = normalize_text(str(self._game_field(game, "Year", "SeasonYear") or year)) or str(year)
            # PreExeDate is the actual/rescheduled start and is the best
            # anchor for locating the newest completed game.
            # Makeup games retain their original PreExeDate while GameDate is
            # the actual played date. For "last N games", use the later valid
            # date so a 6/26 makeup is not incorrectly sorted back to 6/16.
            date_candidates = [
                self._calendar_date(self._game_field(game, field), int(game_year))
                for field in ("GameDate", "PreExeDate", "Date")
            ]
            valid_dates = [value for value in date_candidates if value and value.date() <= datetime.now().date()]
            game_date = max(valid_dates) if valid_dates else None
            identity = (game_year, game_kind, sno)
            if sno and game_date and game_date.date() <= datetime.now().date():
                item = (game_date, sno, game_kind, game_year)
                if identity in game_positions:
                    index = game_positions[identity]
                    if game_date > games[index][0]:
                        games[index] = item
                else:
                    game_positions[identity] = len(games)
                    games.append(item)
        if not games:
            raise RuntimeError("中職官網未列出台鋼本季賽程，無法計算近場成績。")
        roster = self.load_active_roster()
        hawks = {p["name"]: p for p in roster.players if p["team"] == "AKP" and p["position"] in BATTING_POSITIONS}
        totals: dict[str, dict] = {}
        completed = 0
        used_dates: list[datetime] = []
        for game_date, sno, kind, game_year in sorted(games, key=lambda item: (item[0], item[1]), reverse=True):
            try:
                detail, batting_rows = self._box_batting_data(game_year, kind, sno)
            except RuntimeError:
                continue
            hawks_side = self._detail_team_side(detail, "AKP")
            if not hawks_side:
                continue
            parsed_in_game = 0
            # CPBL's naming is counter-intuitive: HitCnt is at-bats while
            # HittingCnt is hits (confirmed against the rendered box score).
            field_names = {"AB": "HitCnt", "R": "ScoreCnt", "H": "HittingCnt", "2B": "TwoBaseHitCnt",
                           "3B": "ThreeBaseHitCnt", "HR": "HomeRunCnt", "RBI": "RunBattedINCnt",
                           "BB": "BasesONBallsCnt", "HBP": "HitBYPitchCnt", "SO": "StrikeOutCnt",
                           "IBB": "IntentionalBasesONBallsCnt", "SH": "SacrificeHitCnt", "SF": "SacrificeFlyCnt"}
            for batting in batting_rows:
                if batting.get("side") != hawks_side:
                    continue
                name = normalize_player_name(str(batting.get("name", "")))
                if not name:
                    continue
                p = hawks.get(name, {})
                t = totals.setdefault(name, {"球員": name, "背號": p.get("number", ""), "軍別": p.get("level", "未分類"),
                    "PA": 0, "AB": 0, "R": 0, "H": 0, "2B": 0, "3B": 0, "HR": 0,
                    "RBI": 0, "BB": 0, "HBP": 0, "SO": 0, "SF": 0})
                values = {key: self._stat_number(batting.get(field)) for key, field in field_names.items()}
                # CPBL exposes ordinary and intentional walks separately.
                # Both are plate appearances and both belong in total BB/OBP.
                values["BB"] += values.get("IBB", 0)
                for key in ("AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO"):
                    t[key] += values.get(key, 0)
                t["PA"] += values.get("AB", 0) + values.get("BB", 0) + values.get("HBP", 0) + values.get("SH", 0) + values.get("SF", 0)
                t["SF"] += values.get("SF", 0)
                parsed_in_game += 1
            if not parsed_in_game:
                continue
            completed += 1
            used_dates.append(game_date)
            if completed >= game_count:
                break
        if completed < game_count:
            raise RuntimeError(f"只解析到 {completed} 場台鋼已完成比賽，無法產生近 {game_count} 場。")
        self.last_hawks_game_dates = used_dates
        results = []
        for t in totals.values():
            ab, h = int(t["AB"]), int(t["H"])
            t["AVG"] = h / ab if ab else None
            obp_den = ab + int(t["BB"]) + int(t["HBP"]) + int(t["SF"])
            t["OBP"] = (h + int(t["BB"]) + int(t["HBP"])) / obp_den if obp_den else None
            tb = h + int(t["2B"]) + 2 * int(t["3B"]) + 3 * int(t["HR"])
            t["SLG"] = tb / ab if ab else None
            results.append(t)
        return sorted(results, key=lambda x: (-int(x["AB"]), str(x["球員"])))

    def _record_pinch_hit_batting(
        self, year: int, start_date: datetime | None = None, end_date: datetime | None = None,
        kind: str = "A", club: str = "",
    ) -> list[dict]:
        """Query BBR4360, the CPBL record-system pinch-hit batting report."""
        if not self.logged_in:
            raise RuntimeError("登入狀態已失效，請重新登入後查詢代打成績。")

        report_urls = self._discover_record_report_urls("BBR4360", "BBR43")
        attempted_urls: list[str] = []
        last_error = ""
        fallback_urls = {
            urljoin(BASE_URL, "Application/BBR/BBR43/BBR4360_01.aspx"),
            urljoin(BASE_URL, "Application/BBR/BBR43/BBR4360.aspx"),
            urljoin(BASE_URL, "Application/BBR/BBR43/BBR4360_1.aspx"),
        }
        discovered = [url for url in report_urls if url not in fallback_urls]

        def strip_tags(value: str) -> str:
            return normalize_text(re.sub(r"<[^>]+>", "", html.unescape(value)))

        def parse_batting_report(report: str) -> list[dict]:
            rows = parse_rows(report)

            def header_has(row: list[str], *labels: str) -> bool:
                cells = [normalize_text(cell).replace(" ", "") for cell in row]
                return all(any(label in cell for cell in cells) for label in labels)

            candidates = [
                (i, len(row)) for i, row in enumerate(rows)
                if len(row) >= 6 and (
                    header_has(row, "球員", "打數", "安打")
                    or header_has(row, "打者", "打數", "安打")
                    or header_has(row, "打擊選手", "打數", "安打")
                )
            ]
            header_at = min(candidates, key=lambda item: item[1])[0] if candidates else -1
            if header_at < 0:
                raise RuntimeError("中職紀錄系統 BBR4360 未回傳代打打擊表，請下載診斷檔協助確認。")

            headers = [
                normalize_text(value)
                .replace(" ", "")
                .replace("擊球員姓名", "球員")
                .replace("打擊選手", "球員")
                .replace("姓名", "球員")
                for value in rows[header_at]
            ]
            aliases = {
                "team": ("球隊",), "number": ("背號",), "name": ("球員", "打者"),
                "G": ("場數", "出賽"), "PA": ("打席",), "AB": ("打數",),
                "R": ("得分",), "H": ("安打",), "2B": ("二壘打", "二安"),
                "3B": ("三壘打", "三安"), "HR": ("全壘打",), "RBI": ("打點",),
                "BB": ("四壞", "四壞球"), "IBB": ("（故四）", "故四"),
                "HBP": ("死球", "觸身球"), "SO": ("被三振", "三振"),
                "SH": ("犧短", "犠短", "犧打", "犠打"), "SF": ("犧飛", "犠飛"),
            }
            indexes: dict[str, int] = {}
            for key, labels in aliases.items():
                for label in labels:
                    if label in headers:
                        indexes[key] = headers.index(label)
                        break
                    fuzzy = next((i for i, cell in enumerate(headers) if label in cell and len(cell) <= len(label) + 4), None)
                    if fuzzy is not None:
                        indexes[key] = fuzzy
                        break
            if not all(key in indexes for key in ("name", "AB", "H")):
                raise RuntimeError("中職紀錄系統 BBR4360 代打欄位不完整。")

            roster = self.load_active_roster()
            roster_by_name = {p["name"]: p for p in roster.players}
            club_players = {p["name"]: p for p in roster.players if not club or p["team"] == club}
            totals: dict[str, dict] = {}
            max_index = max(indexes.values()) if indexes else -1
            for row in rows[header_at + 1:]:
                if len(row) <= max_index:
                    continue
                name = normalize_player_name(row[indexes["name"]])
                if not name or name in {"合計", "總計", "Total"}:
                    continue

                def value(key: str) -> int:
                    return self._stat_number(row[indexes[key]]) if key in indexes and indexes[key] < len(row) else 0

                player = club_players.get(name) or roster_by_name.get(name, {})
                team_code = str(player.get("team", "")) if player else ""
                if not team_code and "team" in indexes and indexes["team"] < len(row):
                    team_code = self._team_code(normalize_text(row[indexes["team"]]))
                if club:
                    if team_code and team_code != club:
                        continue
                    if club_players and not team_code and name not in club_players:
                        continue
                total = totals.setdefault(name, {
                    "球隊": PUBLIC_TEAMS.get(team_code, PUBLIC_TEAMS.get(club, "全聯盟")),
                    "球隊代碼": team_code or club,
                    "背號": value("number") or player.get("number", ""), "球員": name,
                    "軍別": player.get("level", "未分類"), "PA": 0, "AB": 0, "R": 0, "H": 0,
                    "2B": 0, "3B": 0, "HR": 0, "RBI": 0, "BB": 0, "HBP": 0, "SO": 0,
                    "SF": 0, "SH": 0, "G": 0,
                })
                total["G"] += value("G") or 1
                for key in ("PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "HBP", "SO", "SF", "SH"):
                    total[key] += value(key)
                total["BB"] += value("BB") + value("IBB")

            results = []
            for total in totals.values():
                ab, hits = int(total["AB"]), int(total["H"])
                walks, hbp, sf, sh = int(total["BB"]), int(total["HBP"]), int(total.pop("SF")), int(total.pop("SH"))
                if not total["PA"]:
                    total["PA"] = ab + walks + hbp + sf + sh
                obp_den = ab + walks + hbp + sf
                total["AVG"] = hits / ab if ab else None
                total["OBP"] = (hits + walks + hbp) / obp_den if obp_den else None
                total["SLG"] = (hits + int(total["2B"]) + 2 * int(total["3B"]) + 3 * int(total["HR"])) / ab if ab else None
                results.append(total)
            if not results:
                raise RuntimeError("指定區間沒有查到代打身份打擊紀錄。")
            return sorted(results, key=lambda item: (-int(item["AB"]), -(item.get("AVG") or -1), str(item["球員"])))

        def select_options(source: str, name: str) -> list[tuple[str, str]]:
            match = re.search(
                rf"<select\b[^>]*name=['\"]{re.escape(name)}['\"][^>]*>([\s\S]*?)</select>",
                source, re.I,
            )
            if not match:
                return []
            return [
                (option_value, strip_tags(option_text))
                for option_value, option_text in re.findall(
                    r"<option\b[^>]*value=['\"]([^'\"]*)['\"][^>]*>([\s\S]*?)</option>",
                    match.group(1), re.I,
                )
            ]

        def team_option_value(source: str, target_club: str) -> str:
            if not target_club:
                return ""
            target_name = PUBLIC_TEAMS.get(target_club, "")
            target_short = TEAM_SHORT_NAMES.get(target_club, "")
            for field_name in ("Q_TEAM_NO", "Q_TEAM_NO2", "Q_CLUB_NO", "Q_TEAM_CODE"):
                for option_value, option_text in select_options(source, field_name):
                    clean = normalize_text(option_text)
                    if target_club in option_value or (target_name and target_name in clean) or (target_short and target_short in clean):
                        return option_value
            return "AKP011" if target_club == "AKP" else ""

        def put_existing(form: dict[str, str], names: tuple[str, ...], value: str) -> None:
            for name in names:
                if name in form:
                    form[name] = value
                    return
            form[names[0]] = value

        for report_url in report_urls:
            attempted_urls.append(report_url)
            try:
                _, source = self._text(report_url)
                form, action, _ = parse_form(source)
                if not form:
                    raise RuntimeError("BBR4360 沒有可送出的查詢表單。")
                team_no = team_option_value(source, club)
                put_existing(form, ("Q_YEAR_S2", "Q_YEAR", "YEAR"), str(year))
                put_existing(form, ("Q_YEAR_E2", "Q_YEAR_E", "YEAR_E"), str(year))
                put_existing(form, ("Q_KIND_CODE", "Q_KIND", "KIND_CODE"), kind)
                if club:
                    put_existing(form, ("Q_TEAM_NO", "Q_TEAM_NO2", "Q_CLUB_NO", "Q_TEAM_CODE"), team_no)
                if "Q_TEAM_NO2" in form:
                    form["Q_TEAM_NO2"] = ""
                start_text = start_date.strftime("%Y/%m/%d") if start_date else ""
                end_text = end_date.strftime("%Y/%m/%d") if end_date else ""
                put_existing(form, ("Q_A_GAME_DATETIME_S", "Q_GAME_DATETIME_S", "Q_DATE_S", "DATE_S"), start_text)
                put_existing(form, ("Q_B_GAME_DATETIME_S", "Q_GAME_DATETIME_E", "Q_DATE_E", "DATE_E"), end_text)
                form.update({
                    "Q_GROUP_YEAR": form.get("Q_GROUP_YEAR", "1"),
                    "PC$PageSize": "100000", "PC$PageNo": "1",
                    "QUERY_BTN1": "查詢", "__EVENTTARGET": "", "__EVENTARGUMENT": "",
                })
                _, report = self._text(urljoin(report_url, action or report_url), form, "utf-8", report_url)
                page_form, page_action, _ = parse_form(report)
                if page_form.get("PC$PageSize") and page_form.get("PC$PageSize") != "100000":
                    page_form.update({
                        "PC$PageSize": "100000", "PC$PageNo": "1",
                        "__EVENTTARGET": "ReQuery", "__EVENTARGUMENT": "",
                    })
                    page_form.pop("QUERY_BTN1", None)
                    _, report = self._text(
                        urljoin(report_url, page_action or report_url), page_form, "utf-8", report_url
                    )
                self.debug_reports = [
                    item for item in self.debug_reports
                    if item[0] not in {
                        "pinch_hit_bbr4360_report.html",
                        "pinch_hit_bbr4360_form.html",
                        "pinch_hit_bbr4360_attempted_urls.txt",
                    }
                ]
                self.debug_reports.append(("pinch_hit_bbr4360_form.html", source))
                self.debug_reports.append(("pinch_hit_bbr4360_report.html", report))
                self.debug_reports.append((
                    "pinch_hit_bbr4360_attempted_urls.txt",
                    "\n".join(["# BBR4360 attempted URLs", *attempted_urls]),
                ))
                if "getMessage('403')" in report or 'getMessage("403")' in report or "系統發生錯誤" in report:
                    raise RuntimeError("中職紀錄系統拒絕 BBR4360 代打查詢，請重新登入後再試。")
                return parse_batting_report(report)
            except RuntimeError as exc:
                last_error = f"{report_url}: {exc}"
                continue
        self.debug_reports = [
            item for item in self.debug_reports
            if item[0] != "pinch_hit_bbr4360_attempted_urls.txt"
        ]
        self.debug_reports.append((
            "pinch_hit_bbr4360_attempted_urls.txt",
            "\n".join([
                "# BBR4360 attempted URLs",
                *attempted_urls,
                "",
                "# Menu-discovered URLs",
                *(discovered or ["（未從 MainFrame/選單掃到 BBR4360 連結）"]),
                "",
                "# Last error",
                last_error,
            ]),
        ))
        if not discovered:
            raise RuntimeError("中職紀錄系統選單沒有掃到 BBR4360 真實連結，請下載診斷檔協助確認後台路徑。")
        raise RuntimeError(last_error or "中職紀錄系統 BBR4360 代打查詢失敗。")

    def _record_team_batting(
        self, year: int, start_date: datetime | None = None, end_date: datetime | None = None,
        risp: bool = False, kind: str = "A", club: str = "AKP", pinch_hit: bool = False,
    ) -> list[dict]:
        """Query the record system's official team batting report.

        Q_BASE_STATUS=4 is CPBL's own scoring-position definition, so this
        avoids inferring base occupancy from play-by-play prose.
        """
        if not self.logged_in:
            raise RuntimeError("登入狀態已失效，請重新登入後查詢後台打擊成績。")
        _, source = self._text(REPORT_URL)
        form, action, _ = parse_form(source)

        def submit_stage(changes: dict[str, str], event_target: str) -> None:
            nonlocal form, action, source
            form.update(changes)
            form.pop("QUERY_BTN1", None)
            form["__EVENTTARGET"] = event_target
            form["__EVENTARGUMENT"] = ""
            _, source = self._text(urljoin(REPORT_URL, action or REPORT_URL), form, "utf-8", REPORT_URL)
            form, action, _ = parse_form(source)

        if form.get("Q_YEAR_S2") != str(year):
            submit_stage({"Q_YEAR_S2": str(year)}, "Q_YEAR_S2")
        if form.get("Q_YEAR_E2") != str(year):
            submit_stage({"Q_YEAR_E2": str(year)}, "Q_YEAR_E2")
        if form.get("Q_KIND_CODE") != kind:
            submit_stage({"Q_KIND_CODE": kind}, "Q_KIND_CODE")
        def strip_tags(value: str) -> str:
            return normalize_text(re.sub(r"<[^>]+>", "", html.unescape(value)))

        def select_options(name: str) -> list[tuple[str, str]]:
            match = re.search(
                rf"<select\b[^>]*name=['\"]{re.escape(name)}['\"][^>]*>([\s\S]*?)</select>",
                source, re.I,
            )
            if not match:
                return []
            return [
                (option_value, strip_tags(option_text))
                for option_value, option_text in re.findall(
                    r"<option\b[^>]*value=['\"]([^'\"]*)['\"][^>]*>([\s\S]*?)</option>",
                    match.group(1), re.I,
                )
            ]

        def find_select_option(labels: tuple[str, ...], value_labels: tuple[str, ...] = ()) -> tuple[str, str, str] | None:
            for select_match in re.finditer(
                r"<select\b[^>]*name=['\"]([^'\"]+)['\"][^>]*>([\s\S]*?)</select>", source, re.I
            ):
                select_name, select_body = select_match.group(1), select_match.group(2)
                for option_value, option_text in re.findall(
                    r"<option\b[^>]*value=['\"]([^'\"]*)['\"][^>]*>([\s\S]*?)</option>",
                    select_body, re.I,
                ):
                    text = strip_tags(option_text)
                    value = normalize_text(option_value)
                    if any(label in text for label in labels) or any(label.upper() == value.upper() for label in value_labels):
                        return select_name, option_value, text
            return None

        def tag_attr(tag: str, name: str) -> str:
            match = re.search(rf"\b{name}\s*=\s*(['\"])(.*?)\1", tag, re.I | re.S)
            return html.unescape(match.group(2)) if match else ""

        def find_control_near_label(labels: tuple[str, ...], value_labels: tuple[str, ...] = ()) -> tuple[str, str, str] | None:
            """Find non-select controls (radio/checkbox/hidden) used by CPBL condition popups.

            The record system sometimes renders filters as a "選擇條件" block instead
            of a normal select.  The stable clue is the label text around the input,
            not the input name itself.
            """
            candidates: list[tuple[int, str, str, str]] = []
            label_positions: list[int] = []
            for label in labels:
                label_positions.extend(match.start() for match in re.finditer(re.escape(label), source, re.I))
            if any(label.upper() == "PH" for label in value_labels):
                label_positions.extend(match.start() for match in re.finditer(r"(^|[^A-Z])P\.?H\.?([^A-Z]|$)", source, re.I))
            for pos in label_positions:
                snippet_start = max(0, pos - 1400)
                snippet_end = min(len(source), pos + 1400)
                snippet = source[snippet_start:snippet_end]
                for tag_match in re.finditer(r"<input\b[^>]*>|<select\b[^>]*>", snippet, re.I | re.S):
                    tag = tag_match.group(0)
                    name = tag_attr(tag, "name")
                    if not name or name.startswith("__"):
                        continue
                    value = tag_attr(tag, "value") or ("on" if tag.lower().startswith("<input") else "")
                    input_type = (tag_attr(tag, "type") or "text").lower()
                    context_start = max(0, tag_match.start() - 180)
                    context_end = min(len(snippet), tag_match.end() + 180)
                    context = strip_tags(snippet[context_start:context_end])
                    score = 0
                    if any(label in context for label in labels):
                        score += 100
                    if any(label in strip_tags(tag) for label in labels):
                        score += 80
                    if any(label.upper() == normalize_text(value).upper() for label in value_labels):
                        score += 70
                    if name.startswith("Q_"):
                        score += 25
                    if any(token in name.upper() for token in ("COND", "STATUS", "BAT", "HIT", "ROLE", "SUB", "POSITION", "PLAYER")):
                        score += 12
                    if input_type in {"radio", "checkbox"}:
                        score += 10
                    if name.upper() in {"QUERY_BTN1", "PC$PAGESIZE", "PC$PAGENO"}:
                        score -= 100
                    if score > 0:
                        candidates.append((score, name, value, context or name))

                for label_for in re.finditer(
                    r"<label\b[^>]*for=['\"]([^'\"]+)['\"][^>]*>([\s\S]*?)</label>", snippet, re.I
                ):
                    label_text = strip_tags(label_for.group(2))
                    if not any(label in label_text for label in labels):
                        continue
                    control_id = re.escape(label_for.group(1))
                    input_match = re.search(rf"<input\b[^>]*\bid=['\"]{control_id}['\"][^>]*>", snippet, re.I | re.S)
                    if input_match:
                        tag = input_match.group(0)
                        name = tag_attr(tag, "name")
                        if name and not name.startswith("__"):
                            candidates.append((220, name, tag_attr(tag, "value") or "on", label_text))
            if not candidates:
                return None
            candidates.sort(key=lambda item: (-item[0], item[1]))
            _, name, value, label = candidates[0]
            return name, value, normalize_text(label)

        def form_field_diagnostics() -> str:
            rows = ["# CPBL 代打條件欄位診斷", "", "## select 選項"]
            for select_match in re.finditer(
                r"<select\b[^>]*name=['\"]([^'\"]+)['\"][^>]*>([\s\S]*?)</select>", source, re.I
            ):
                select_name, select_body = select_match.group(1), select_match.group(2)
                options = []
                for option_value, option_text in re.findall(
                    r"<option\b[^>]*value=['\"]([^'\"]*)['\"][^>]*>([\s\S]*?)</option>",
                    select_body, re.I,
                ):
                    text = strip_tags(option_text)
                    if text or option_value:
                        options.append(f"{option_value}={text}")
                rows.append(f"- {select_name}: " + " | ".join(options[:80]))
            rows.extend(["", "## input/radio/checkbox 欄位"])
            for tag in re.findall(r"<input\b[^>]*>", source, re.I | re.S):
                name = tag_attr(tag, "name")
                if not name or name.startswith("__"):
                    continue
                input_type = tag_attr(tag, "type") or "text"
                value = tag_attr(tag, "value")
                if any(token in name.upper() for token in ("Q_", "COND", "STATUS", "BAT", "HIT", "ROLE", "SUB", "POSITION", "PLAYER")):
                    rows.append(f"- {name} ({input_type}) = {value}")
            rows.extend(["", "## 代打文字附近片段"])
            for match in re.finditer("代打", source):
                snippet = strip_tags(source[max(0, match.start() - 500): min(len(source), match.end() + 500)])
                rows.append("- " + snippet[:1000])
            return "\n".join(rows)

        def team_option_value(target_club: str) -> str:
            if not target_club:
                return ""
            target_name = PUBLIC_TEAMS.get(target_club, "")
            target_short = TEAM_SHORT_NAMES.get(target_club, "")
            for option_value, option_text in select_options("Q_TEAM_NO"):
                clean = normalize_text(option_text)
                if target_club in option_value or (target_name and target_name in clean) or (target_short and target_short in clean):
                    return option_value
            return "AKP011" if target_club == "AKP" else ""

        team_no = team_option_value(club)
        select_match = re.search(r"<select\b[^>]*name=['\"]Q_TEAM_NO['\"][^>]*>([\s\S]*?)</select>", source, re.I)
        if select_match and club == "AKP" and not team_no:
            for option_value, option_text in re.findall(
                r"<option\b[^>]*value=['\"]([^'\"]*)['\"][^>]*>([\s\S]*?)</option>",
                select_match.group(1), re.I,
            ):
                if "台鋼雄鷹" in normalize_text(re.sub(r"<[^>]+>", "", html.unescape(option_text))):
                    team_no = option_value
                    break
        pinch_field: tuple[str, str, str] | None = None
        if pinch_hit:
            pinch_field = find_select_option(("代打",), ("PH",))
            if not pinch_field:
                pinch_field = find_control_near_label(("代打",), ("PH",))
            if not pinch_field:
                self.debug_reports = [item for item in self.debug_reports if not item[0].startswith("pinch_hit_")]
                self.debug_reports.append(("pinch_hit_form_fields.txt", form_field_diagnostics()))
                self.debug_reports.append(("pinch_hit_form_missing.html", source))
                raise RuntimeError("中職紀錄系統後台表單沒有解析到「代打」條件，請下載診斷檔協助確認欄位。")
            submit_stage({pinch_field[0]: pinch_field[1]}, pinch_field[0])

        form.update({
            "Q_YEAR_S2": str(year), "Q_YEAR_E2": str(year), "Q_KIND_CODE": kind,
            "Q_TEAM_NO": team_no, "Q_TEAM_NO2": "", "Q_BASE_STATUS": "4" if risp else "1",
            "Q_A_GAME_DATETIME_S": start_date.strftime("%Y/%m/%d") if start_date else "",
            "Q_B_GAME_DATETIME_S": end_date.strftime("%Y/%m/%d") if end_date else "",
            "Q_GROUP_YEAR": "1", "PC$PageSize": "100000", "PC$PageNo": "1",
            "QUERY_BTN1": "查詢", "__EVENTTARGET": "", "__EVENTARGUMENT": "",
        })
        if pinch_field:
            form[pinch_field[0]] = pinch_field[1]
        _, report = self._text(urljoin(REPORT_URL, action or REPORT_URL), form, "utf-8", REPORT_URL)
        # Pagination controls only appear after the first query. If the server
        # ignored PageSize on that first POST, reproduce its ReQuery postback
        # with the returned ViewState and request every pitcher row at once.
        page_form, page_action, _ = parse_form(report)
        if page_form.get("PC$PageSize") and page_form.get("PC$PageSize") != "100000":
            page_form.update({
                "PC$PageSize": "100000", "PC$PageNo": "1",
                "__EVENTTARGET": "ReQuery", "__EVENTARGUMENT": "",
            })
            page_form.pop("QUERY_BTN1", None)
            _, report = self._text(
                urljoin(REPORT_URL, page_action or REPORT_URL), page_form, "utf-8", REPORT_URL
            )
        # Keep the actual situational report in the downloadable diagnostic so
        # future CPBL layout changes can be inspected without another query.
        diagnostic_name = "pinch_hit_report.html" if pinch_hit else "hawks_risp_report.html"
        self.debug_reports = [item for item in self.debug_reports if item[0] != diagnostic_name]
        self.debug_reports.append((diagnostic_name, report))
        if "getMessage('403')" in report or 'getMessage("403")' in report or "系統發生錯誤" in report:
            raise RuntimeError("中職紀錄系統拒絕後台打擊查詢，請重新登入後再試。")
        rows = parse_rows(report)
        def header_has(row: list[str], *labels: str) -> bool:
            cells = [normalize_text(cell).replace(" ", "") for cell in row]
            return all(any(label in cell for cell in cells) for label in labels)
        candidates = [
            (i, len(row)) for i, row in enumerate(rows)
            if len(row) >= 8 and (header_has(row, "球員", "打席", "打數", "安打")
                or header_has(row, "打者", "打席", "打數", "安打")
                or header_has(row, "打擊選手", "打席", "打數", "安打"))
        ]
        # Nested tables can produce both a wide wrapper row and the real header;
        # the real header is the shortest matching row.
        header_at = min(candidates, key=lambda item: item[1])[0] if candidates else -1
        if header_at < 0:
            label = "代打身份" if pinch_hit else "得點圈"
            raise RuntimeError(f"中職紀錄系統未回傳{label}打擊表，請下載診斷檔協助確認。")
        headers = [normalize_text(value).replace(" ", "").replace("擊球員姓名", "球員").replace("打擊選手", "球員") for value in rows[header_at]]
        aliases = {
            "team": ("球隊",), "number": ("背號",), "name": ("球員", "打者"), "G": ("場數", "出賽"),
            "PA": ("打席",), "AB": ("打數",),
            "R": ("得分",), "H": ("安打",), "2B": ("二壘打", "二安"), "3B": ("三壘打", "三安"),
            "HR": ("全壘打",), "RBI": ("打點",), "BB": ("四壞", "四壞球"),
            "IBB": ("（故四）", "故四"), "HBP": ("死球", "觸身球"), "SO": ("被三振", "三振"),
            "SH": ("犧短", "犠短", "犧打", "犠打"), "SF": ("犧飛", "犠飛"),
        }
        indexes: dict[str, int] = {}
        for key, labels in aliases.items():
            for label in labels:
                if label in headers:
                    indexes[key] = headers.index(label)
                    break
                fuzzy = next((i for i, cell in enumerate(headers) if label in cell and len(cell) <= len(label) + 4), None)
                if fuzzy is not None:
                    indexes[key] = fuzzy
                    break
        if not all(key in indexes for key in ("name", "PA", "AB", "H")):
            label = "代打身份" if pinch_hit else "得點圈"
            raise RuntimeError(f"中職紀錄系統的{label}欄位不完整。")
        roster = self.load_active_roster()
        roster_by_name = {p["name"]: p for p in roster.players}
        club_players = {p["name"]: p for p in roster.players if not club or p["team"] == club}
        totals: dict[str, dict] = {}
        for row in rows[header_at + 1:]:
            if len(row) <= max(indexes.values()):
                continue
            name = normalize_player_name(row[indexes["name"]])
            if not name or name in {"合計", "總計"}:
                continue
            if club and club_players and name not in club_players:
                continue
            def value(key: str) -> int:
                return self._stat_number(row[indexes[key]]) if key in indexes else 0
            player = club_players.get(name) or roster_by_name.get(name, {})
            team_code = str(player.get("team", "")) if player else ""
            if not team_code and "team" in indexes:
                team_code = self._team_code(normalize_text(row[indexes["team"]]))
            if club and team_code and team_code != club:
                continue
            total = totals.setdefault(name, {
                "球隊": PUBLIC_TEAMS.get(team_code, PUBLIC_TEAMS.get(club, "全聯盟")),
                "球隊代碼": team_code or club,
                "背號": value("number") or player.get("number", ""), "球員": name,
                "軍別": player.get("level", "未分類"), "PA": 0, "AB": 0, "R": 0, "H": 0,
                "2B": 0, "3B": 0, "HR": 0, "RBI": 0, "BB": 0, "HBP": 0, "SO": 0, "SF": 0,
                "G": 0,
            })
            total["G"] += value("G") or (1 if pinch_hit else 0)
            for key in ("PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "HBP", "SO", "SF"):
                total[key] += value(key)
            total["BB"] += value("BB") + value("IBB")
        results = []
        for total in totals.values():
            ab, hits = int(total["AB"]), int(total["H"])
            walks, hbp, sf = int(total["BB"]), int(total["HBP"]), int(total.pop("SF"))
            obp_den = ab + walks + hbp + sf
            total["AVG"] = hits / ab if ab else None
            total["OBP"] = (hits + walks + hbp) / obp_den if obp_den else None
            total["SLG"] = (hits + int(total["2B"]) + 2 * int(total["3B"]) + 3 * int(total["HR"])) / ab if ab else None
            results.append(total)
        if not results:
            if pinch_hit:
                raise RuntimeError("指定區間沒有查到代打身份打擊紀錄。")
            raise RuntimeError("指定區間沒有台鋼雄鷹得點圈打擊紀錄。")
        return sorted(results, key=lambda item: (-int(item["AB"]), -(item.get("AVG") or -1), str(item["球員"])))

    def query_hawks_batting(self, period: str, year: int, risp: bool = False, kind: str = "A") -> list[dict]:
        """Current-season official team batting; recent windows are derived
        from the cumulative official table only when CPBL exposes that view.
        """
        if period not in {"season", "last5", "last10"}:
            raise RuntimeError("台鋼打擊查詢區間不正確。")
        if kind not in {"A", "D"}:
            raise RuntimeError("台鋼軍別選擇不正確。")
        key = (year, period, risp, kind)
        if period == "season" and not risp and key in self.hawks_batting_cache:
            return self.hawks_batting_cache[key]
        if period == "season":
            self.last_hawks_game_dates = []
        if risp:
            if period == "season":
                results = self._record_team_batting(year, risp=True, kind=kind)
            else:
                self._hawks_recent_games(year, 5 if period == "last5" else 10, kind)
                dates = self.last_hawks_game_dates
                results = self._record_team_batting(year, min(dates), max(dates), risp=True, kind=kind)
        else:
            results = (self._hawks_season_table(year, kind) if period == "season" else
                       self._hawks_recent_games(year, 5 if period == "last5" else 10, kind))
        self.hawks_batting_cache[key] = results
        return results

    def query_hawks_pitching_vs_teams(
        self,
        year: int,
        kind: str = "A",
        progress=None,
        pitcher_tokens: list[str] | None = None,
    ) -> list[dict]:
        """Aggregate TSG pitchers' current-season box-score pitching vs other teams."""
        if kind != "A":
            raise RuntimeError("台鋼投手對五隊目前僅支援一軍例行賽。")
        requested_order: dict[str, int] = {}
        requested_set: set[str] = set()
        tokens = []
        for raw_token in pitcher_tokens or []:
            token = normalize_player_name(raw_token)
            mixed_label = re.fullmatch(r"\d{1,3}\s*(\D.+)", token)
            if mixed_label:
                token = normalize_player_name(mixed_label.group(1))
            if token:
                tokens.append(token)
        if tokens:
            roster_players: list[dict[str, str]] = []
            roster_error = ""
            try:
                roster_players = [
                    player for player in self.load_active_roster().players
                    if player.get("team") == "AKP" and player.get("position") == "投手"
                ]
            except RuntimeError as exc:
                roster_error = str(exc)
            for token in tokens:
                matches: list[dict[str, str]] = []
                if token.isdigit():
                    if not roster_players:
                        raise RuntimeError(f"無法用背號「{token}」查詢台鋼投手；現役名單暫時無法載入：{roster_error or '未知原因'}")
                    matches = [player for player in roster_players if normalize_text(player.get("number", "")) == token]
                    if not matches:
                        raise RuntimeError(f"找不到背號「{token}」的台鋼投手，請確認目前官網名單或改用姓名。")
                    if len(matches) > 1:
                        names = "、".join(player.get("name", "") for player in matches)
                        raise RuntimeError(f"背號「{token}」對應多位台鋼投手：{names}，請改用姓名。")
                    pitcher_name = normalize_player_name(matches[0].get("name", ""))
                else:
                    normalized = normalize_player_name(token)
                    matches = [player for player in roster_players if normalize_player_name(player.get("name", "")) == normalized]
                    pitcher_name = normalize_player_name(matches[0].get("name", "")) if matches else normalized
                if pitcher_name and pitcher_name not in requested_order:
                    requested_order[pitcher_name] = len(requested_order)
                    requested_set.add(pitcher_name)
        schedule = self._official_schedule_games(year, kind)
        today_date = datetime.now().date()
        games: list[dict] = []
        seen: set[tuple[str, int]] = set()
        for game in schedule:
            visiting = normalize_text(str(self._game_field(game, "VisitingTeamName")))
            home = normalize_text(str(self._game_field(game, "HomeTeamName")))
            visiting_code = normalize_text(str(self._game_field(game, "VisitingTeamCode", "VisitingTeamNo")))
            home_code = normalize_text(str(self._game_field(game, "HomeTeamCode", "HomeTeamNo")))
            hawks_away = PUBLIC_TEAMS["AKP"] in visiting or "AKP" in visiting_code
            hawks_home = PUBLIC_TEAMS["AKP"] in home or "AKP" in home_code
            if not (hawks_away or hawks_home):
                continue
            game_date = (
                self._calendar_date(self._game_field(game, "GameDate"), year)
                or self._calendar_date(self._game_field(game, "PreExeDate", "Date"), year)
            )
            sno = self._stat_number(self._game_field(game, "GameSno"))
            if not game_date or not sno or game_date.date() > today_date:
                continue
            identity = (game_date.strftime("%Y-%m-%d"), sno)
            if identity in seen:
                continue
            seen.add(identity)
            games.append({"sno": sno})
        if not games:
            return []

        reports: list[dict] = []
        local = threading.local()

        def load(game: dict) -> dict | None:
            if not hasattr(local, "client"):
                local.client = self._query_worker()
            try:
                return local.client.query_game_report(year, kind, int(game["sno"]))
            except RuntimeError:
                return None

        public_workers = int(os.environ.get("TSGSCOUT_PUBLIC_WORKERS", "6") or "6")
        with ThreadPoolExecutor(max_workers=max(1, min(8, public_workers, len(games))), thread_name_prefix="hawks-pitching") as executor:
            futures = [executor.submit(load, game) for game in games]
            for index, future in enumerate(as_completed(futures), 1):
                report = future.result()
                if report and int(report.get("status", 0)) == 3:
                    reports.append(report)
                if progress:
                    progress(index, len(games), f"讀取台鋼投手賽事 {index}/{len(games)}")

        totals: dict[tuple[str, str], dict] = {}
        for report in reports:
            visiting_code = str(report.get("visiting_code", ""))
            home_code = str(report.get("home_code", ""))
            if visiting_code == "AKP":
                side = 1
                opponent_code = home_code
                opponent_name = str(report.get("home", ""))
            elif home_code == "AKP":
                side = 2
                opponent_code = visiting_code
                opponent_name = str(report.get("visiting", ""))
            else:
                continue
            if opponent_code not in PUBLIC_TEAMS or opponent_code == "AKP":
                continue
            winning_pitcher = normalize_player_name(str(report.get("winning_pitcher", "")))
            losing_pitcher = normalize_player_name(str(report.get("losing_pitcher", "")))
            for row in report.get("pitching", {}).get(side, []):
                pitcher = normalize_player_name(str(row.get("name", "")))
                if not pitcher:
                    continue
                key = (opponent_code, pitcher)
                total = totals.setdefault(key, {
                    "對手代碼": opponent_code,
                    "對手": TEAM_SHORT_NAMES.get(opponent_code, opponent_name or opponent_code),
                    "投手": pitcher, "W": 0, "L": 0, "OUTS": 0, "PA": 0, "H": 0,
                    "HR": 0, "BB": 0, "HBP": 0, "ER": 0,
                })
                total["W"] += 1 if pitcher and pitcher == winning_pitcher else 0
                total["L"] += 1 if pitcher and pitcher == losing_pitcher else 0
                total["OUTS"] += self._stat_number(row.get("InningPitchedCnt")) * 3 + self._stat_number(row.get("InningPitchedDiv3Cnt"))
                total["PA"] += self._stat_number(row.get("PlateAppearances"))
                total["H"] += self._stat_number(row.get("HittingCnt"))
                total["HR"] += self._stat_number(row.get("HomeRunCnt"))
                total["BB"] += self._stat_number(row.get("BasesONBallsCnt"))
                total["HBP"] += self._stat_number(row.get("HitBYPitchCnt"))
                total["ER"] += self._stat_number(row.get("EarnedRunCnt"))

        output: list[dict] = []
        team_order = {club: idx for idx, club in enumerate(PUBLIC_TEAMS)}
        for item in totals.values():
            if requested_set and str(item.get("投手", "")) not in requested_set:
                continue
            outs = int(item["OUTS"])
            reached = int(item["H"]) + int(item["BB"])
            item["IP"] = f"{outs // 3}.{outs % 3}"
            item["ERA"] = (int(item["ER"]) * 27 / outs) if outs else None
            # 投手表的「被上壘率」採 WHIP：每局被安打與保送上壘數。
            # 之前以 PA 當分母會比較像被 OBP，容易和官方投手整季表不一致。
            item["被上壘率"] = (reached * 3 / outs) if outs else None
            output.append(item)
        if requested_set and not output:
            raise RuntimeError("所選台鋼投手今年尚未查到一軍例行賽對五隊投球資料。")
        return sorted(output, key=lambda item: (
            requested_order.get(str(item["投手"]), 999),
            str(item["投手"]) if not requested_order else "",
            team_order.get(str(item["對手代碼"]), 99),
        ))

    def query_team_pitching_season(
        self,
        club: str,
        year: int,
        kind: str = "A",
        progress=None,
        pitcher_tokens: list[str] | None = None,
    ) -> list[dict]:
        """Aggregate one team's season pitching line from official completed box scores."""
        club = normalize_text(club)
        kind = normalize_text(kind or "A").upper()
        if club not in PUBLIC_TEAMS:
            raise RuntimeError("投手成績球隊選擇不正確。")
        if kind not in {"A", "D"}:
            raise RuntimeError("投手整季成績請選擇一軍或二軍例行賽。")

        requested_order: dict[str, int] = {}
        requested_key_order: dict[str, int] = {}
        requested_set: set[str] = set()
        requested_keys: set[str] = set()
        roster_number_by_name: dict[str, str] = {}
        roster_players: list[dict[str, str]] = []
        roster_error = ""
        try:
            roster_players = [
                player for player in self.load_active_roster().players
                if player.get("team") == club and player.get("position") == "投手"
            ]
            roster_number_by_name = {
                normalize_player_name(player.get("name", "")): normalize_text(player.get("number", ""))
                for player in roster_players
            }
            roster_number_by_name.update({
                player_name_key(player.get("name", "")): normalize_text(player.get("number", ""))
                for player in roster_players
            })
        except RuntimeError as exc:
            roster_error = str(exc)

        tokens: list[str] = []
        for raw_token in pitcher_tokens or []:
            token = normalize_player_name(raw_token)
            mixed_label = re.fullmatch(r"\d{1,3}\s*(\D.+)", token)
            if mixed_label:
                token = normalize_player_name(mixed_label.group(1))
            if token:
                tokens.append(token)
        for token in tokens:
            if token.isdigit():
                if not roster_players:
                    raise RuntimeError(f"無法用背號「{token}」查詢投手；現役名單暫時無法載入：{roster_error or '未知原因'}")
                matches = [player for player in roster_players if normalize_text(player.get("number", "")) == token]
                if not matches:
                    raise RuntimeError(f"找不到背號「{token}」的投手，請確認目前官網名單或改用姓名。")
                if len(matches) > 1:
                    names = "、".join(player.get("name", "") for player in matches)
                    raise RuntimeError(f"背號「{token}」對應多位投手：{names}，請改用姓名。")
                pitcher_name = normalize_player_name(matches[0].get("name", ""))
            else:
                normalized = normalize_player_name(token)
                matches = [player for player in roster_players if normalize_player_name(player.get("name", "")) == normalized]
                pitcher_name = normalize_player_name(matches[0].get("name", "")) if matches else normalized
            if pitcher_name and pitcher_name not in requested_order:
                requested_order[pitcher_name] = len(requested_order)
                requested_set.add(pitcher_name)
                key_name = player_name_key(pitcher_name)
                requested_keys.add(key_name)
                requested_key_order[key_name] = requested_order[pitcher_name]

        schedule = self._official_schedule_games(year, kind)
        today_date = datetime.now().date()
        games: list[dict] = []
        seen: set[tuple[str, int]] = set()
        club_name = PUBLIC_TEAMS[club]
        for game in schedule:
            visiting = normalize_text(str(self._game_field(game, "VisitingTeamName")))
            home = normalize_text(str(self._game_field(game, "HomeTeamName")))
            visiting_code = normalize_text(str(self._game_field(game, "VisitingTeamCode", "VisitingTeamNo")))
            home_code = normalize_text(str(self._game_field(game, "HomeTeamCode", "HomeTeamNo")))
            belongs = club_name in visiting or club in visiting_code or club_name in home or club in home_code
            if not belongs:
                continue
            game_date = (
                self._calendar_date(self._game_field(game, "GameDate"), year)
                or self._calendar_date(self._game_field(game, "PreExeDate", "Date"), year)
            )
            sno = self._stat_number(self._game_field(game, "GameSno"))
            if not game_date or not sno or game_date.date() > today_date:
                continue
            identity = (game_date.strftime("%Y-%m-%d"), sno)
            if identity in seen:
                continue
            seen.add(identity)
            games.append({"sno": sno})
        if not games:
            if requested_set:
                level = "一軍" if kind == "A" else "二軍"
                raise RuntimeError(f"沒有解析到 {PUBLIC_TEAMS[club]} {year} 年{level}例行賽已完成賽事，無法查詢所選投手。")
            return []

        reports: list[dict] = []
        local = threading.local()

        def load(game: dict) -> dict | None:
            if not hasattr(local, "client"):
                local.client = self._query_worker()
            try:
                return local.client.query_game_report(year, kind, int(game["sno"]))
            except RuntimeError:
                return None

        public_workers = int(os.environ.get("TSGSCOUT_PUBLIC_WORKERS", "6") or "6")
        with ThreadPoolExecutor(max_workers=max(1, min(8, public_workers, len(games))), thread_name_prefix="season-pitching") as executor:
            futures = [executor.submit(load, game) for game in games]
            for index, future in enumerate(as_completed(futures), 1):
                report = future.result()
                if report and int(report.get("status", 0)) == 3:
                    reports.append(report)
                if progress:
                    progress(index, len(games), f"讀取投手整季賽事 {index}/{len(games)}")

        totals: dict[str, dict] = {}
        for report in reports:
            visiting_code = str(report.get("visiting_code", ""))
            home_code = str(report.get("home_code", ""))
            visiting_name = normalize_text(str(report.get("visiting", "")))
            home_name = normalize_text(str(report.get("home", "")))
            if visiting_code == club or PUBLIC_TEAMS[club] in visiting_name:
                side = 1
            elif home_code == club or PUBLIC_TEAMS[club] in home_name:
                side = 2
            else:
                continue
            winning_pitcher = normalize_player_name(str(report.get("winning_pitcher", "")))
            losing_pitcher = normalize_player_name(str(report.get("losing_pitcher", "")))
            for row in report.get("pitching", {}).get(side, []):
                pitcher = normalize_player_name(str(row.get("name", "")))
                pitcher_key = player_name_key(pitcher)
                if not pitcher or (requested_set and pitcher not in requested_set and pitcher_key not in requested_keys):
                    continue
                total = totals.setdefault(pitcher, {
                    "球隊代碼": club,
                    "球隊": TEAM_SHORT_NAMES.get(club, club_name),
                    "軍別": "一軍" if kind == "A" else "二軍",
                    "背號": roster_number_by_name.get(pitcher, roster_number_by_name.get(pitcher_key, "")),
                    "投手": pitcher,
                    "G": 0, "W": 0, "L": 0, "OUTS": 0, "PA": 0, "H": 0,
                    "HR": 0, "BB": 0, "HBP": 0, "SO": 0, "R": 0, "ER": 0, "用球": 0,
                })
                total["G"] += 1
                total["W"] += 1 if pitcher and pitcher == winning_pitcher else 0
                total["L"] += 1 if pitcher and pitcher == losing_pitcher else 0
                total["OUTS"] += self._stat_number(row.get("InningPitchedCnt")) * 3 + self._stat_number(row.get("InningPitchedDiv3Cnt"))
                total["PA"] += self._stat_number(row.get("PlateAppearances"))
                total["H"] += self._stat_number(row.get("HittingCnt"))
                total["HR"] += self._stat_number(row.get("HomeRunCnt"))
                total["BB"] += self._stat_number(row.get("BasesONBallsCnt"))
                total["HBP"] += self._stat_number(row.get("HitBYPitchCnt"))
                total["SO"] += self._stat_number(row.get("StrikeOutCnt"))
                total["R"] += self._stat_number(row.get("RunCnt"))
                total["ER"] += self._stat_number(row.get("EarnedRunCnt"))
                total["用球"] += self._stat_number(row.get("PitchCnt"))

        output: list[dict] = []
        for item in totals.values():
            outs = int(item["OUTS"])
            reached = int(item["H"]) + int(item["BB"])
            item["IP"] = f"{outs // 3}.{outs % 3}"
            item["ERA"] = (int(item["ER"]) * 27 / outs) if outs else None
            # 投手整季表的「被上壘率」採 WHIP：每局被安打與保送上壘數。
            item["被上壘率"] = (reached * 3 / outs) if outs else None
            output.append(item)
        if requested_set and not output:
            level = "一軍" if kind == "A" else "二軍"
            raise RuntimeError(f"所選投手在 {year} 年{level}例行賽尚未查到投球成績。")
        return sorted(output, key=lambda item: (
            min(
                requested_order.get(str(item["投手"]), 999),
                requested_key_order.get(player_name_key(item.get("投手", "")), 999),
            ),
            -int(item.get("OUTS", 0)),
            str(item.get("投手", "")),
        ))

    @staticmethod
    def _calendar_date(value: object, default_year: int | None = None) -> datetime | None:
        text = normalize_text(str(value or ""))
        epoch = re.search(r"/Date\((\d{10,13})", text)
        if epoch:
            stamp = int(epoch.group(1))
            if stamp > 10_000_000_000:
                stamp //= 1000
            return datetime.fromtimestamp(stamp)
        match = re.search(r"(20\d{2})\D+(\d{1,2})\D+(\d{1,2})", text)
        if match:
            parts = (int(match.group(1)), int(match.group(2)), int(match.group(3)))
        else:
            short = re.search(r"(?:^|\D)(\d{1,2})\D+(\d{1,2})(?:\D|$)", text)
            if not short or not default_year:
                return None
            parts = (default_year, int(short.group(1)), int(short.group(2)))
        try:
            return datetime(*parts)
        except ValueError:
            return None

    def query_two_week_batting(self, club: str, today: datetime | None = None) -> list[dict]:
        if club not in PUBLIC_TEAMS:
            raise RuntimeError("球隊選擇不正確。")
        today = today or datetime.now()
        year = today.year
        schedule_url = "https://cpbl.com.tw/schedule"
        _, schedule = self._public_text(schedule_url)
        token_match = re.search(
            r"url\s*:\s*['\"]/?schedule/getgamedatas['\"][\s\S]{0,1200}?"
            r"RequestVerificationToken\s*:\s*['\"]([^'\"]+)['\"]", schedule, re.I,
        )
        if not token_match:
            raise RuntimeError("中職官網賽程驗證格式已變更。")
        payload = self._public_json(
            "https://cpbl.com.tw/schedule/getgamedatas",
            {"calendar": f"{year}/01/01", "location": "", "kindCode": "A"}, schedule_url,
            {"RequestVerificationToken": token_match.group(1)},
        )
        raw_games = self._schedule_games(self._json_value(payload.get("GameDatas", [])))
        start = datetime(today.year, today.month, today.day) - timedelta(days=13)
        end = datetime(today.year, today.month, today.day)
        candidates = []
        seen = set()
        for game in raw_games:
            visiting_name = normalize_text(str(self._game_field(game, "VisitingTeamName")))
            home_name = normalize_text(str(self._game_field(game, "HomeTeamName")))
            visiting_code = normalize_text(str(self._game_field(game, "VisitingTeamCode", "VisitingTeamNo")))
            home_code = normalize_text(str(self._game_field(game, "HomeTeamCode", "HomeTeamNo")))
            belongs = PUBLIC_TEAMS[club] in {visiting_name, home_name} or club in visiting_code or club in home_code
            game_date = self._calendar_date(
                self._game_field(game, "PreExeDate", "GameDate", "Date"), year
            )
            sno = self._stat_number(self._game_field(game, "GameSno"))
            if belongs and game_date and start <= game_date <= end and sno and sno not in seen:
                seen.add(sno)
                candidates.append((game_date, sno))
        totals: dict[str, dict] = {}
        roster = self.load_active_roster()
        roster_by_account = {p["account"]: p for p in roster.players if p["team"] == club}
        completed_games = 0
        for _, sno in sorted(candidates):
            detail, rows = self._box_batting_data(str(year), "A", sno)
            side = self._detail_team_side(detail, club)
            if not side:
                continue
            completed_games += 1
            for batting in rows:
                if batting.get("side") != side:
                    continue
                account = str(batting.get("account", ""))
                name = normalize_player_name(str(batting.get("name", "")))
                player = roster_by_account.get(account, {})
                t = totals.setdefault(account or name, {"球員": name, "背號": player.get("number", ""),
                    "軍別": player.get("level", "未分類"),
                    "PA": 0, "AB": 0, "R": 0, "H": 0, "2B": 0, "3B": 0, "HR": 0,
                    "RBI": 0, "BB": 0, "HBP": 0, "SO": 0, "SF": 0})
                values = {
                    "AB": self._stat_number(batting.get("HitCnt")), "R": self._stat_number(batting.get("ScoreCnt")),
                    "H": self._stat_number(batting.get("HittingCnt")), "2B": self._stat_number(batting.get("TwoBaseHitCnt")),
                    "3B": self._stat_number(batting.get("ThreeBaseHitCnt")), "HR": self._stat_number(batting.get("HomeRunCnt")),
                    "RBI": self._stat_number(batting.get("RunBattedINCnt")), "BB": self._stat_number(batting.get("BasesONBallsCnt")),
                    "HBP": self._stat_number(batting.get("HitBYPitchCnt")), "SO": self._stat_number(batting.get("StrikeOutCnt")),
                    "IBB": self._stat_number(batting.get("IntentionalBasesONBallsCnt")),
                    "SH": self._stat_number(batting.get("SacrificeHitCnt")), "SF": self._stat_number(batting.get("SacrificeFlyCnt")),
                }
                values["BB"] += values["IBB"]
                for key in ("AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO"):
                    t[key] += values[key]
                t["PA"] += values["AB"] + values["BB"] + values["HBP"] + values["SH"] + values["SF"]
                t["SF"] += values["SF"]
        if not completed_games:
            raise RuntimeError(f"最近兩週沒有解析到 {PUBLIC_TEAMS[club]} 的已完成一軍例行賽。")
        results = []
        for t in totals.values():
            ab, h = int(t["AB"]), int(t["H"])
            t["AVG"] = h / ab if ab else None
            obp_den = ab + int(t["BB"]) + int(t["HBP"]) + int(t["SF"])
            t["OBP"] = (h + int(t["BB"]) + int(t["HBP"])) / obp_den if obp_den else None
            t["SLG"] = (h + int(t["2B"]) + 2 * int(t["3B"]) + 3 * int(t["HR"])) / ab if ab else None
            results.append(t)
        return sorted(results, key=lambda x: (-int(x["AB"]), str(x["球員"])))


def batter_side_from_pitcher_row(row: list[str]) -> str:
    """Return official hitter batting side from an aligned BBR4710 pitcher row.

    In the aligned row layout used by ``query_pitcher_rows``:
    index 1 is the hitter, index 2 is the hitter batting habit, and index 3 is
    the pitcher.  Keep the parser defensive so a future CPBL layout change
    falls back to the slower official left/right queries instead of silently
    producing incorrect splits.
    """
    if len(row) < 4:
        return ""
    value = normalize_text(row[2]).upper().replace(" ", "")
    explicit = {
        "L": "L", "LEFT": "L", "左": "L", "左打": "L", "左打者": "L",
        "R": "R", "RIGHT": "R", "右": "R", "右打": "R", "右打者": "R",
    }
    if value in explicit:
        return explicit[value]
    return ""


def aggregate_player(hitter: Player, pitcher: Player, rows_a: list[list[str]], rows_d: list[list[str]]) -> dict:
    indexes = {
        "PA": 6,
        "AB": 7,
        "RBI": 8,
        "H": 9,
        "2B": 10,
        "3B": 11,
        "HR": 12,
        "TB": 13,
        "SH": 14,
        "SF": 15,
        "BB": 16,
        "IBB": 17,
        "HBP": 18,
        "SO": 20,
    }
    totals = {key: 0 for key in indexes}
    for row in rows_a + rows_d:
        for key, index in indexes.items():
            totals[key] += int(row[index] or 0)
    ab, h, tb = totals["AB"], totals["H"], totals["TB"]
    obp_den = ab + totals["BB"] + totals["HBP"] + totals["SF"]
    totals.update(
        {
            "pitcher": pitcher.canonical_name,
            "hitter": hitter.canonical_name,
            "pitcher_account": pitcher.account,
            "hitter_account": hitter.account,
            "pitcher_number": pitcher.number,
            "hitter_number": hitter.number,
            "PA_1A": sum(int(row[6] or 0) for row in rows_a),
            "PA_2A": sum(int(row[6] or 0) for row in rows_d),
            "AVG": h / ab if ab else None,
            "OBP": (h + totals["BB"] + totals["HBP"]) / obp_den if obp_den else None,
            "SLG": tb / ab if ab else None,
        }
    )
    return totals


def stat(value: float | None) -> str:
    return "—" if value is None else f"{value:.3f}"


def fmt_number(value: float | int | None, digits: int = 1) -> str:
    number = safe_float(value)
    return "—" if number is None else f"{number:.{digits}f}"


def fmt_integer(value: float | int | None) -> str:
    number = safe_float(value)
    return "—" if number is None else f"{number:.0f}"


def mph_to_kmh(value: float | int | None) -> float | None:
    number = safe_float(value)
    return None if number is None else number * 1.609344


def fmt_kmh(value: float | int | None) -> str:
    return fmt_number(mph_to_kmh(value), 1)


def player_label(name: object, number: object = "") -> str:
    clean_name = str(name or "")
    clean_number = normalize_text(str(number or ""))
    return f"#{clean_number} {clean_name}" if clean_number else clean_name


def avg_gradient_color(value: float | None) -> str:
    """Continuous green → yellow → red scale for batter advantage."""
    if value is None:
        return "#F2F4F3"
    anchors = ((0.0, (182, 215, 168)), (0.25, (255, 242, 204)), (0.5, (244, 204, 204)))
    bounded = max(0.0, min(0.5, float(value)))
    left, right = (anchors[0], anchors[1]) if bounded <= .25 else (anchors[1], anchors[2])
    ratio = (bounded - left[0]) / (right[0] - left[0])
    rgb = tuple(round(a + (b - a) * ratio) for a, b in zip(left[1], right[1]))
    return "#" + "".join(f"{channel:02X}" for channel in rgb)


def ordered_by_avg(results: list[dict]) -> list[dict]:
    """Highest batting average first; PA and name provide stable tie-breaks."""
    return sorted(
        results,
        key=lambda item: (
            item.get("AVG") is None,
            -(float(item.get("AVG")) if item.get("AVG") is not None else -1.0),
            -int(item.get("PA", 0)),
            str(item.get("hitter", item.get("side", ""))),
        ),
    )


def report_filename(title: str, extension: str) -> str:
    """RFC 5987 download header using the visible report title."""
    clean = re.sub(r'[\\/:*?"<>|\x00-\x1f]+', "－", normalize_text(title)).strip(" .－") or "TSGscout報告"
    filename = f"{clean}.{extension.lstrip('.')}"
    return f"attachment; filename=TSGscout.{extension.lstrip('.')}; filename*=UTF-8''{quote(filename)}"


def pregame_report_title(report: dict) -> str:
    opponent = TEAM_SHORT_NAMES.get(str(report.get("opponent", "")), str(report.get("opponent", "")))
    return f"戰前報告－台鋼對戰{opponent}"


def batting_level_order(kind: str) -> tuple[str, ...]:
    return ("一軍", "二軍", "未分類") if kind == "A" else ("二軍", "一軍", "未分類")


def ordered_batting_results(results: list[dict], kind: str) -> list[dict]:
    rank = {level: index for index, level in enumerate(batting_level_order(kind))}
    return sorted(
        results,
        key=lambda item: (
            rank.get(str(item.get("軍別", "未分類")), len(rank)),
            -int(item.get("AB", 0)), str(item.get("球員", "")),
        ),
    )


CSS = """
:root{font-family:Inter,-apple-system,BlinkMacSystemFont,"Segoe UI","Noto Sans TC",sans-serif;color:#153027;background:#f1f6f3;--green:#0b5038;--green2:#18704e;--green3:#073b2a;--green-soft:#e8f3ed;--yellow:#f3c543;--yellow-soft:#fff5c9;--line:#d7e5dc;--ink-soft:#5e7168;--shadow:0 18px 55px #073b2a12}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;min-height:100vh;background:radial-gradient(circle at 85% 0,#e5f0e9 0,transparent 34%),linear-gradient(180deg,#f7faf8 0,#edf4f0 100%);font-size:15px;line-height:1.55}.wrap{max-width:1240px;margin:0 auto;padding:32px 24px 64px}
.hero{position:relative;overflow:hidden;display:flex;align-items:center;justify-content:space-between;gap:30px;background:linear-gradient(125deg,#063727 0,#0b5038 52%,#18704e 100%);color:white;border-radius:26px;padding:30px 36px;box-shadow:0 22px 60px #073b2a36;border:1px solid #ffffff1f;border-bottom:6px solid var(--yellow)}.hero::after{content:'';position:absolute;width:330px;height:330px;border-radius:50%;right:-110px;top:-190px;border:55px solid #ffffff09}.brand{display:flex;align-items:center;gap:18px;position:relative;z-index:1}.brand-mark{width:58px;height:58px;border-radius:17px;background:var(--yellow);color:var(--green3);display:grid;place-items:center;font-size:17px;font-weight:950;letter-spacing:-1px;box-shadow:inset 0 -4px #00000012,0 10px 25px #0003}.hero h1{margin:0;font-size:32px;line-height:1.1;letter-spacing:-.5px}.hero p{margin:7px 0 0;color:#e4f0e9}.hero-meta{display:flex;gap:8px;flex-wrap:wrap;justify-content:flex-end;position:relative;z-index:1}.hero-chip{padding:7px 11px;border:1px solid #ffffff2b;border-radius:999px;background:#ffffff0f;color:#f8fbf9;font-size:12px;font-weight:750;backdrop-filter:blur(4px)}
.card{background:#fffffff5;border:1px solid var(--line);border-radius:20px;padding:26px 28px;margin-top:20px;box-shadow:var(--shadow);backdrop-filter:blur(8px)}.card h2{margin:0 0 6px;font-size:23px;letter-spacing:-.3px;color:#102b22}.card h3{color:#163f31;font-size:18px;margin-bottom:12px}.grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:18px}.full{grid-column:1/-1}
label{font-weight:800;display:block;margin-bottom:8px;color:#193e31;font-size:14px}input,textarea,select{width:100%;padding:13px 14px;border:1px solid #b8cfc1;border-radius:11px;font:inherit;color:#17352b;background:#fff;box-shadow:inset 0 1px 2px #0b50380a;transition:border-color .18s,box-shadow .18s,transform .18s}input:hover,textarea:hover,select:hover{border-color:#7fa892}input:focus,textarea:focus,select:focus{outline:0;border-color:var(--green2);box-shadow:0 0 0 4px #18704e18}textarea{min-height:140px;resize:vertical}
button,.button{display:inline-flex;align-items:center;justify-content:center;gap:7px;border:1px solid transparent;border-radius:11px;padding:12px 18px;background:var(--green);color:white;font-weight:850;cursor:pointer;text-decoration:none;box-shadow:0 5px 14px #0b503824;transition:transform .16s,box-shadow .16s,background .16s}button:hover,.button:hover{background:var(--green2);transform:translateY(-1px);box-shadow:0 8px 20px #0b50382e}button:active,.button:active{transform:translateY(0)}.secondary{background:#fffaf0;color:#584500;border-color:#e7c964;box-shadow:none}.secondary:hover{background:var(--yellow-soft);color:#493a00}.row{display:flex;gap:10px;align-items:center;flex-wrap:wrap;margin-top:20px}
.captcha{height:64px;border:1px solid #cbdad1;border-radius:10px;background:#fff}.notice{padding:14px 16px;border:1px solid #ebd27a;border-radius:12px;margin:18px 0;background:#fff8df;color:#66500b;box-shadow:0 4px 12px #715c1110}.error{border-color:#efb7b7;background:#fff0f0;color:#8b1c1c}.ok{border-color:#b8dfc8;background:#edf9f2;color:#17663b}
.tablebox{overflow:auto;border:1px solid #cadfd2;border-radius:14px;background:#fff;box-shadow:0 5px 16px #0b50380c}table{border-collapse:separate;border-spacing:0;width:100%;font-size:14px;font-variant-numeric:tabular-nums}th,td{padding:11px 10px;border-bottom:1px solid #e1ebe5;text-align:right;white-space:nowrap}th:first-child,td:first-child{text-align:left}th{background:#e6f1ea;color:#153f30;position:sticky;top:0;z-index:1;font-size:12px;letter-spacing:.25px;text-transform:uppercase}tbody tr{transition:background .13s}tbody tr:hover{background:#fff9df}tbody tr:last-child td{border-bottom:0}.sortable-table th[data-sort]{cursor:pointer;user-select:none}.sortable-table th[data-sort]:hover{background:#f7e7a7}.sort-mark{font-size:11px;opacity:.5;margin-left:4px}
.mode-tabs{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px;margin-top:22px;padding:8px;background:#ffffffb8;border:1px solid var(--line);border-radius:18px;box-shadow:0 10px 30px #073b2a0e;backdrop-filter:blur(8px)}.mode-tab{min-height:62px;background:transparent;color:#315b4b;text-align:left;border:1px solid transparent;box-shadow:none;padding:11px 14px}.mode-tab:hover{background:#edf5f0;box-shadow:none;transform:none}.mode-tab.active{background:var(--green);color:white;border-color:#0b5038;box-shadow:inset 0 -4px var(--yellow),0 7px 18px #0b503828}.tab-no{display:block;font-size:10px;letter-spacing:1.5px;opacity:.65;margin-bottom:2px}.tab-label{display:block;font-size:14px}.tool-panel,.result-panel{display:none}.tool-panel.active,.result-panel.active{display:block}
.small{font-size:13px;color:var(--ink-soft);margin-top:5px}.topline{display:flex;justify-content:space-between;gap:18px;align-items:flex-start}.pill{display:inline-flex;align-items:center;gap:6px;background:#e2f4e9;color:#17663b;border:1px solid #c5e7d2;border-radius:999px;padding:6px 10px;font-size:12px;font-weight:850}.pill::before{content:'';width:7px;height:7px;border-radius:50%;background:#27a35e;box-shadow:0 0 0 3px #27a35e20}.hot{background:#fff08a!important;color:#624700;font-weight:900}
.picker{border:1px solid #cfe0d6;border-radius:13px;background:#fbfdfc;padding:8px 12px;max-height:360px;overflow:auto}.check{display:flex;gap:11px;align-items:center;padding:8px;border-bottom:1px solid #e7efea;font-weight:650;border-radius:10px}.check:hover{background:#eef6f1}.check:last-child{border-bottom:0}.check input{width:auto;accent-color:var(--green)}.player-avatar{--avatar-x:0%;--avatar-y:0%;flex:0 0 auto;width:58px;height:58px;border-radius:16px;background-color:#eaf3ed;background-image:url('/assets/player-avatars.png');background-repeat:no-repeat;background-size:600% 300%;background-position:var(--avatar-x) var(--avatar-y);border:1px solid #c5d9cc;box-shadow:0 4px 10px #073b2a18}.player-avatar.small-avatar{width:42px;height:42px;border-radius:12px}.player-copy{min-width:0}.muted{opacity:.62;font-weight:500}.toolbar{display:flex;gap:8px;align-items:center;justify-content:space-between;margin:12px 0 9px}.count{font-size:12px;color:#547064;font-weight:850;background:#eef5f1;border-radius:999px;padding:4px 9px}
.roster-filter{margin:7px 0 11px;background:#fff}.starter-hitter-picker{max-height:315px}
.picker-actions{display:flex;gap:7px;align-items:center;margin-left:auto}.mini-button{padding:7px 10px;border-radius:8px;font-size:12px;box-shadow:none;background:#edf5f0;color:#194b38;border-color:#cfe0d6}.mini-button:hover{background:#dfeee5;color:#123f2d;box-shadow:none}.mini-button.clear{background:#fff;color:#6b4b3e;border-color:#e4d3ca}.mini-button.clear:hover{background:#fff4ef}
.player-search{position:relative}.player-suggestions{display:none;position:absolute;z-index:20;left:0;right:0;top:calc(100% + 6px);max-height:320px;overflow:auto;background:#fff;border:1px solid #b9d0c2;border-radius:12px;box-shadow:0 18px 40px #073b2a25;padding:6px}.player-suggestions.open{display:block}.player-suggestion{width:100%;display:flex;justify-content:space-between;align-items:center;gap:12px;text-align:left;padding:9px 11px;background:#fff;color:#173c2f;border:0;border-radius:9px;box-shadow:none}.player-suggestion:hover,.player-suggestion.focused{background:#edf6f1;transform:none;box-shadow:none}.suggestion-player{display:flex;align-items:center;gap:10px;min-width:0}.suggestion-badge{flex:0 0 auto;width:34px;height:34px;border-radius:10px;display:grid;place-items:center;border:2px solid currentColor;font-size:14px;font-weight:950;box-shadow:0 3px 8px #15302718}.suggestion-name{font-weight:850}.suggestion-meta{font-size:12px;color:#60756a;font-weight:650;white-space:nowrap}.no-suggestion{padding:12px;color:#65786f;font-size:13px}
.selected-player-list{display:flex;flex-wrap:wrap;gap:8px;margin-top:10px}.selected-chip{display:inline-flex;align-items:center;gap:8px;border:1px solid #9bc0ad;background:#eef7f2;color:#123d2d;border-radius:999px;padding:7px 10px;font-weight:850}.selected-chip button{width:22px;height:22px;border-radius:50%;padding:0;margin:0;background:#d7ebe1;color:#164b36;box-shadow:none;font-size:14px;line-height:1}.selected-chip button:hover{background:#164b36;color:#fff}.selected-empty{color:#65786f;font-size:13px;padding:8px 0}
.team-grid{display:grid;grid-template-columns:repeat(6,minmax(0,1fr));gap:10px}.team-card{padding:12px 6px;background:#fbfdfc;color:#254437;border:1px solid #d3e2d9;box-shadow:none;min-width:0;display:flex;flex-direction:column;align-items:center;gap:8px;font-size:12px;line-height:1.2}.team-card:hover{background:#eff7f2;color:#123f2d;border-color:#9bbbaa;box-shadow:0 5px 13px #0b503814}.team-card.selected{border-color:var(--green);background:var(--yellow-soft);color:#133e2d;box-shadow:0 0 0 3px #f3c54345}.team-mark{width:48px;height:48px;border-radius:15px;display:grid;place-items:center;font-size:20px;font-weight:950;border:2px solid currentColor;box-shadow:0 4px 10px #15302718}.selector-panel{border:1px solid #cfe0d6;border-radius:14px;background:#fbfdfc;overflow:hidden}.selector-panel>summary{cursor:pointer;list-style:none;padding:15px 17px;font-weight:850;display:flex;justify-content:space-between;gap:10px;background:#f4f8f5}.selector-panel>summary::-webkit-details-marker{display:none}.selector-panel>summary::after{content:'展開選擇';font-size:11px;color:#547064;background:#fff;border:1px solid #d5e4db;border-radius:999px;padding:3px 8px}.selector-panel[open]>summary::after{content:'收合'}.selector-body{padding:15px}.done-picker{width:100%;margin-top:11px}.progress-wrap{display:none;margin-top:18px;padding:17px;background:#edf6f1;border:1px solid #d0e5d8;border-radius:13px}.progress-track{height:12px;background:#cedfd5;border-radius:999px;overflow:hidden}.progress-bar{height:100%;width:0;background:linear-gradient(90deg,var(--green),var(--yellow));transition:width .3s}.progress-text{margin-top:9px;font-weight:800;color:#174b37;font-size:13px}.recent-team-card{height:100%}.toggle{display:flex;align-items:center;gap:9px;background:var(--yellow-soft);border:1px solid #e8c555;border-radius:11px;padding:12px 13px;margin:0}.toggle input{width:auto;accent-color:var(--green);transform:scale(1.12)}
.calendar-heading{display:flex;justify-content:center;align-items:center;gap:24px;margin:22px 0 4px}.calendar-title{text-align:center;min-width:220px}.calendar-title strong{display:block;font-size:30px;letter-spacing:1px;color:#173b2d}.calendar-title span{display:block;font-size:12px;color:#60756a;font-weight:700}.calendar-arrow{width:48px;height:48px;padding:0;border-radius:50%;background:#fff;color:#183e31;border:1px solid #cddfd4;box-shadow:0 5px 14px #073b2a14;font-size:38px;line-height:1}.calendar-arrow:hover{background:var(--yellow);color:#173b2d}.schedule-calendar{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));gap:7px;margin-top:13px}.calendar-weekday{padding:8px;text-align:center;font-size:12px;font-weight:900;color:#4f6d5e;background:#eaf3ed;border-radius:9px}.calendar-day{min-height:132px;padding:9px;border:1px solid #d7e5dc;border-radius:12px;background:#fff;overflow:hidden}.calendar-day.empty{background:#f4f7f5;border-style:dashed}.calendar-day.today{border:2px solid var(--yellow);box-shadow:0 0 0 3px #f3c54324}.calendar-date{display:inline-grid;place-items:center;width:27px;height:27px;border-radius:9px;font-weight:900;color:#315b4b}.today .calendar-date{background:var(--yellow);color:#173b2d}.calendar-game{display:flex;flex-direction:column;gap:3px;margin-top:7px;padding:8px;border-radius:9px;border-left:4px solid var(--green);font-size:11px;line-height:1.35;text-decoration:none;box-shadow:none;transition:transform .14s,box-shadow .14s}.calendar-game:hover{transform:translateY(-2px);box-shadow:0 7px 15px #073b2a1c}.calendar-game strong{font-size:12px;color:inherit}.calendar-game .game-score{color:inherit}.calendar-off{display:block;margin-top:9px;color:#a4b3ab;font-size:11px}.calendar-source{margin-top:12px}.game-report{margin-top:24px;padding-top:22px;border-top:1px solid #d7e5dc}.scoreboard{display:grid;grid-template-columns:1fr auto 1fr;align-items:center;gap:18px;padding:22px;background:linear-gradient(135deg,#073b2a,#0d5c40);color:#fff;border-radius:18px;border-bottom:5px solid var(--yellow)}.score-team{display:flex;flex-direction:column;gap:4px;text-align:center}.score-team>span{font-size:11px;opacity:.68}.score-team>strong{font-size:21px}.score-team small,.score-main small{color:#dbeae2}.score-main{display:flex;flex-direction:column;align-items:center;min-width:130px}.score-main>strong{font-size:34px;color:var(--yellow)}.score-main>span{font-size:12px;font-weight:800}.box-tabs-note{margin:13px 0 20px;text-align:center;padding:9px;border-radius:10px;background:#eef5f1;color:#456457;font-size:12px;font-weight:750}.game-report h3{margin-top:24px}.empty-report{text-align:center!important;color:#7b8d84;padding:20px}
.calendar-arrow:disabled{opacity:.3;cursor:not-allowed;transform:none;background:#f2f5f3}
.calendar-team-control{width:230px;flex:0 0 auto;padding:12px;background:#f4f8f5;border:1px solid #d3e2d9;border-radius:13px}.calendar-team-control label{font-size:11px;margin-bottom:5px;color:#60756a}.calendar-team-control select{padding:9px 11px;font-size:13px;font-weight:800}.calendar-game{cursor:default}.calendar-game:hover{transform:none;box-shadow:none}
.mode-tabs{grid-template-columns:repeat(auto-fit,minmax(132px,1fr))}.dashboard-control{display:flex;align-items:end;gap:12px;margin:20px 0}.dashboard-control>div{width:260px}.dashboard-control button{height:49px}.dashboard-empty{display:flex;flex-direction:column;align-items:center;gap:5px;padding:42px 20px;border:1px dashed #bdd2c5;border-radius:16px;background:#f7faf8;color:#5f7469}.dashboard-empty strong{font-size:17px;color:#284c3d}.dashboard-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:16px}.dashboard-section{padding:19px;border:1px solid #d7e5dc;border-radius:16px;background:#fbfdfc}.dashboard-section.wide{grid-column:1/-1}.section-title{display:flex;justify-content:space-between;gap:14px;align-items:end;margin-bottom:13px}.section-title h3{margin:1px 0 0}.eyebrow{font-size:10px;letter-spacing:1.6px;font-weight:950;color:#168052}.source-tag,.form-tag,.availability{display:inline-flex;padding:4px 8px;border-radius:999px;font-size:11px;font-weight:900;white-space:nowrap}.source-tag.official{background:#e2f4e9;color:#17663b}.source-tag.predicted{background:#fff0bd;color:#7b5900}.form-火熱{background:#ffe5b8;color:#874b00}.form-穩定{background:#e4f1ea;color:#296046}.form-低潮{background:#f8e1e1;color:#8c2929}.availability-可用{background:#dff4e8;color:#17663b}.availability-注意{background:#fff0bd;color:#7b5900}.availability-建議休息{background:#f8dddd;color:#942a2a}.dashboard-disclaimer{font-size:11px;color:#7a8b82;margin:10px 2px 0}.quality-grid{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:10px}.quality-item{padding:13px;border-radius:12px;background:#eef5f1;border:1px solid #d8e5dd}.quality-item span{display:block;font-size:11px;color:#60756a;margin-bottom:4px}.quality-item strong{font-size:14px;color:#183d30;word-break:break-word}
.check-row{display:flex;gap:10px;flex-wrap:wrap}.check-row label{display:inline-flex;align-items:center;gap:7px;border:1px solid #cfe2d7;background:#f3faf6;border-radius:999px;padding:10px 13px;font-weight:900;color:#164b37}.check-row input{width:auto;accent-color:#138a57}
.advanced-box{border:1px dashed #c9ddd2;border-radius:14px;background:#fbfdfc;padding:13px 15px}.advanced-box>summary{cursor:pointer;font-weight:950;color:#164b37}.advanced-box textarea{font-family:ui-monospace,SFMono-Regular,Menlo,Monaco,Consolas,monospace;font-size:12px}
.tm-profile{display:grid;grid-template-columns:1.05fr 1fr 1.05fr;gap:16px;margin:20px 0}.tm-card{border:2px solid #2c91a0;background:#fff;border-radius:4px;padding:18px;min-height:360px;box-shadow:0 8px 24px #073b2a10}.tm-player-card{text-align:center}.tm-hero{height:140px;background:linear-gradient(135deg,#0b5038,#0f7a5a);border-radius:3px;display:grid;place-items:end center;margin:-18px -18px 18px;position:relative;overflow:hidden}.tm-hero:before{content:'';position:absolute;inset:0;background:radial-gradient(circle at 20% 0,#ffffff45,transparent 35%),linear-gradient(45deg,#0000,#ffffff14)}.tm-avatar{position:relative;z-index:1;width:78px;height:78px;border-radius:50%;display:grid;place-items:center;background:#f3c543;color:#073b2a;font-size:34px;font-weight:950;border:5px solid #fff;transform:translateY(24px);box-shadow:0 10px 24px #0003}.tm-player-card h3{font-size:30px;margin:32px 0 4px;color:#111}.tm-player-card p{margin:0 0 18px;color:#5d6e67}.tm-stat-grid{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin:14px 0 18px}.tm-stat-grid div{background:#eef6f2;border:1px solid #d6e7de;border-radius:10px;padding:9px}.tm-stat-grid strong{display:block;font-size:20px;color:#073b2a}.tm-stat-grid span{font-size:11px;color:#60756a;font-weight:800}.tm-bars{display:flex;flex-direction:column;gap:12px;margin-top:18px}.tm-bar-row{display:grid;grid-template-columns:140px 1fr 58px;gap:10px;align-items:center}.tm-bar-row span{text-align:right;font-weight:850;color:#455a52}.tm-bar-row em{font-style:normal;color:#576b62;font-weight:800}.tm-bar{position:relative;height:25px;background:linear-gradient(90deg,#9fb9d4,#c2d9da 45%,#f3c543 70%,#e84d4d);border-radius:4px;overflow:visible}.tm-bar i{display:block;height:100%;background:#d71920cc;border-right:2px solid #fff}.tm-bar b{position:absolute;top:50%;transform:translate(-50%,-50%);width:34px;height:34px;border-radius:50%;display:grid;place-items:center;background:#fff;color:#c72d2d;border:3px solid #d71920;font-size:12px}.tm-zone{position:relative;height:285px;border:1px solid #d4e2da;background:radial-gradient(circle at 50% 68%,#d7f0eb 0 22%,transparent 23%),linear-gradient(#fff,#f7fbf9);overflow:hidden}.tm-zone:before{content:'';position:absolute;left:14%;right:14%;top:18%;bottom:10%;background:#b7e2dc;border-radius:46% 46% 34% 34%;opacity:.75}.tm-zone span{position:absolute;width:12px;height:12px;border-radius:50%;background:#ff6a00;border:2px solid #9b3100;z-index:3}.tm-cross-x,.tm-cross-y{position:absolute;background:#6f878040;z-index:2}.tm-cross-x{height:1px;left:0;right:0;top:50%}.tm-cross-y{width:1px;top:0;bottom:0;left:50%}.tm-raw{margin-top:18px;border:1px solid #d7e5dc;border-radius:15px;background:#fbfdfc;padding:12px}.tm-raw summary{cursor:pointer;font-weight:950;color:#0b5038}.tm-search-layout{display:grid;grid-template-columns:1fr auto;gap:12px;align-items:end}.tm-player-input{min-width:280px}.tm-gamebar{display:grid;grid-template-columns:126px 1fr;gap:14px;margin:14px 0 20px}.tm-calendar{border:1px solid #b9d0c4;border-radius:16px;background:#fff;padding:14px;box-shadow:0 10px 24px #073b2a0d}.tm-calendar .date-big{font-size:34px;font-weight:950;color:#073b2a;text-align:center;margin-bottom:8px}.tm-calendar input{font-size:14px;padding:10px}.tm-session-strip{display:flex;gap:10px;overflow:auto;padding:2px 2px 10px}.tm-session-card{min-width:245px;border:1px solid #4aa1b1;border-left:5px solid #0b5038;border-radius:12px;background:#f7fbf9;padding:12px;text-align:left;cursor:pointer;box-shadow:0 4px 12px #073b2a0b}.tm-session-card input{display:none}.tm-session-card:has(input:checked){background:#fff8d8;border-color:#f3c543;box-shadow:inset 0 -3px #f3c543,0 8px 18px #073b2a14}.tm-session-card strong{display:block;font-size:15px;color:#073b2a;margin-bottom:5px}.tm-session-card span{display:block;font-size:12px;color:#50675d;line-height:1.55}.tm-session-empty{display:grid;place-items:center;min-height:92px;border:1px dashed #bdd2c5;border-radius:12px;color:#60756a;background:#fbfdfc}.tm-player-search-card{padding:18px;border:1px solid #d7e5dc;border-radius:18px;background:linear-gradient(135deg,#ffffff,#f4faf7);margin-top:14px}
.tm-split-view{display:grid;grid-template-columns:minmax(480px,1.1fr) minmax(420px,.9fr);gap:18px;align-items:start}.tm-split-view .tm-zone{height:320px}.tm-split-view h4{margin:0 0 10px;color:#143b2e;font-size:17px}.tm-axis-label{position:absolute;z-index:2;color:#5b7d70;font-size:11px;font-weight:850;background:#ffffffc9;border:1px solid #d7e5dc;border-radius:999px;padding:1px 5px;pointer-events:none}.tm-axis-label.xl{left:4%;top:51%}.tm-axis-label.xr{right:4%;top:51%}.tm-axis-label.yt{left:51%;top:5%}.tm-axis-label.yb{left:51%;bottom:5%}.tm-axis-label.xm1{left:23%;top:51%}.tm-axis-label.xp1{right:23%;top:51%}.tm-axis-label.ym1{left:51%;top:27%}.tm-axis-label.yp1{left:51%;bottom:27%}.tm-legend-pill{display:inline-flex;align-items:center;gap:7px;background:#e2f4e9;color:#17663b;border:1px solid #c5e7d2;border-radius:999px;padding:6px 10px;font-size:12px;font-weight:850}.tm-legend-pill i{display:inline-block;width:10px;height:10px;border-radius:50%;border:2px solid}.tm-team-tabs{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:10px;margin:12px 0 16px}.tm-team-tabs input{display:none}.tm-team-tabs label{margin:0;cursor:pointer;text-align:center;border:1px solid #cfe0d6;border-radius:14px;padding:12px 14px;background:#fff;color:#244e3c;box-shadow:0 4px 12px #073b2a0b}.tm-team-tabs label strong{display:block;font-size:17px}.tm-team-tabs label span{font-size:11px;color:#60756a}.tm-team-tabs input:checked+label{background:linear-gradient(90deg,#073b2a,#0b6044);color:#fff;border-color:#073b2a;box-shadow:inset 0 -4px var(--yellow),0 8px 18px #073b2a1c}.tm-team-tabs input:checked+label span{color:#dfeee7}.tm-team-panel{display:none}.tm-team-section{padding:18px;border:1px solid #d7e5dc;border-radius:18px;background:#fbfdfc}.tm-team-section>h3{margin:0 0 14px;padding:10px 14px;border-radius:12px;background:linear-gradient(90deg,#073b2a,#0b6044);color:#fff;border-bottom:3px solid var(--yellow)}
.tm-spray-zone{position:relative;height:360px;border:1px solid #d4e2da;background:linear-gradient(#fff,#f7fbf9);overflow:hidden}.tm-spray-zone .tm-field-shape{position:absolute;left:18%;right:18%;top:12%;bottom:18%;background:#b7e2dc;border-radius:48% 48% 34% 34%;opacity:.75;clip-path:polygon(50% 100%,0 34%,18% 6%,82% 6%,100% 34%)}.tm-spray-zone span{position:absolute;width:11px;height:11px;border-radius:50%;border:2px solid #123;z-index:3}.tm-spray-zone em{position:absolute;inset:0;display:grid;place-items:center;color:#60756a;font-style:normal;font-weight:850}
.home-overview{display:grid;grid-template-columns:1.2fr .8fr;gap:18px}.home-lead{padding:25px;border-radius:18px;background:linear-gradient(135deg,#073b2a,#116746);color:white;box-shadow:0 14px 34px #073b2a24}.home-lead .eyebrow{color:#f3c543}.home-lead h2{font-size:28px;margin:5px 0 8px}.home-lead p{color:#dfeee7}.quick-grid{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:12px;margin-top:18px}.quick-card{display:block;text-align:left;background:#fff;color:#173d2d;border:1px solid #d5e4db;border-radius:15px;padding:17px;box-shadow:0 7px 20px #073b2a0c}.quick-card:hover{border-color:#5ba47e;transform:translateY(-2px)}.quick-card b{display:block;font-size:15px;margin-bottom:5px}.quick-card small{display:block;color:#698076;line-height:1.45}.cache-card{padding:22px;border:1px solid #d7e5dc;border-radius:18px;background:#f7faf8}.cache-stat{display:grid;grid-template-columns:repeat(2,1fr);gap:9px;margin:14px 0}.cache-stat div{padding:12px;background:white;border:1px solid #dce8e1;border-radius:12px}.cache-stat strong{display:block;font-size:21px;color:#0b5038}.cache-stat span{font-size:11px;color:#6b7e74}.report-center{margin-top:18px;padding-top:18px;border-top:1px solid #dbe7df}.report-list{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:11px}.report-item{padding:15px;border-radius:14px;border:1px solid #d9e6de;background:#fff}.report-item.ready{border-left:5px solid #e7b91e}.report-item span{display:block;font-size:11px;color:#71837a;margin-bottom:5px}.report-item strong{display:block;margin-bottom:10px}.report-item .button{padding:8px 11px;font-size:12px}.report-empty{padding:18px;border:1px dashed #bfd1c6;border-radius:14px;color:#71837a;background:#f9fbfa}
.pregame-confirm{margin-top:22px;padding-top:20px;border-top:1px solid #d7e5dc}.pregame-directions{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:16px}.pregame-team{padding:18px;border:1px solid #d6e5dc;border-radius:16px;background:#f9fcfa}.pregame-team>h3{margin:0 0 14px;padding-bottom:10px;border-bottom:4px solid var(--yellow)}.pregame-team h4{margin:15px 0 8px;color:#315b4b}.pregame-list{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:7px}.pregame-player{display:flex;align-items:center;gap:9px;margin:0;padding:10px;border:1px solid #dce8e1;border-radius:11px;background:#fff;cursor:pointer}.pregame-player:has(input:checked){border-color:#6ba184;background:#eef8f2;box-shadow:inset 4px 0 #168052}.pregame-player input{width:auto;accent-color:var(--green)}.pregame-player span{min-width:0}.pregame-player strong,.pregame-player small{display:block}.pregame-player small{margin-top:2px;color:#718078;font-size:10px}.pregame-player:hover{border-color:#90b6a2}
.manual-add{margin-top:10px;border:1px dashed #b8cfc1;border-radius:12px;background:#fff}.manual-add>summary{cursor:pointer;padding:11px 13px;font-size:12px;font-weight:900;color:#315b4b}.manual-add[open]{padding:0 12px 12px}.manual-add[open]>summary{margin:0 -12px 10px;background:#eef5f1;border-radius:12px 12px 0 0}.manual-add textarea{min-height:76px;font-size:12px}.manual-add label:not(.pregame-player){margin-top:12px}.pregame-player.reserve{background:#fffaf0}.reserve-list{margin-top:8px}
.bullpen-grid th,.bullpen-grid td{text-align:center}.bullpen-grid th:first-child,.bullpen-grid td:first-child{text-align:center}.bullpen-grid th:nth-child(2),.bullpen-grid td:nth-child(2){text-align:left}.bullpen-date{min-width:72px}.bullpen-day{min-width:72px;height:54px}.bullpen-day.pitched{background:#fff7d7;color:#654b00}.bullpen-day.pitched strong{font-size:18px}.bullpen-day.pitched small{display:block;font-size:10px;color:#8a7025}.bullpen-day.empty{color:#b4c1ba;background:#fafcfb}
@media(max-width:700px){.calendar-team-control{width:100%;margin-top:12px}.dashboard-control{display:block}.dashboard-control>div{width:100%}.dashboard-control button{width:100%;margin-top:10px}.quality-grid{grid-template-columns:repeat(2,minmax(0,1fr))}.dashboard-section{padding:14px}.section-title{display:block}.pregame-directions{grid-template-columns:1fr}.pregame-list{grid-template-columns:1fr}}
@media(max-width:1000px){.tm-profile,.tm-split-view{grid-template-columns:1fr}.tm-card{min-height:auto}.tm-bar-row{grid-template-columns:105px 1fr 52px}}
.postponed-game{align-items:center;justify-content:center;min-height:64px!important;background:#f1f2f2!important;border:1px dashed #9aa7a1!important;color:#59665f!important;text-align:center}.postponed-game strong{font-size:18px!important;letter-spacing:2px}.rhe-board{display:grid;grid-template-columns:minmax(180px,1fr) repeat(3,72px);margin:16px auto 24px;max-width:680px;border:1px solid #cadfd2;border-radius:15px;overflow:hidden;background:#fff;box-shadow:0 8px 22px #073b2a10}.rhe-board>div,.rhe-board>strong{min-height:48px;display:flex;align-items:center;justify-content:center;padding:10px;border-bottom:1px solid #e3ebe7}.rhe-board>strong{font-size:20px;color:#173b2d;font-variant-numeric:tabular-nums}.rhe-head{background:#e7f0eb;color:#527064;font-size:12px;font-weight:900;letter-spacing:1px}.rhe-head.team-col{justify-content:flex-start;padding-left:18px}.rhe-team{justify-content:flex-start!important;gap:10px;font-weight:900;color:#183d30;background:linear-gradient(90deg,var(--team-soft),#fff)}.rhe-team span{width:10px;height:30px;border-radius:999px;background:var(--team-accent)}.rhe-board>*:nth-last-child(-n+4){border-bottom:0}.team-box-section{margin-top:28px;padding:20px;border:1px solid #d7e5dc;border-radius:16px;background:#fbfdfc}.team-box-section>h3{margin:0 0 16px;padding-bottom:10px;border-bottom:3px solid var(--yellow)}.lineup-heading{display:flex;align-items:center;justify-content:space-between;margin:18px 2px 9px}.lineup-heading h4{margin:0;color:#214b3a;font-size:15px}.lineup-heading span{font-size:11px;font-weight:850;color:#60756a;background:#eaf2ed;border-radius:999px;padding:4px 9px}.lineup-table th:first-child,.lineup-table td:first-child{text-align:center}.lineup-table tbody tr:nth-child(even){background:#f6f9f7}
@media(max-width:500px){.rhe-board{grid-template-columns:minmax(130px,1fr) repeat(3,50px)}.rhe-board>div,.rhe-board>strong{padding:7px}.team-box-section{padding:14px}}
@media(max-width:900px){.hero{align-items:flex-start}.hero-meta{max-width:260px}.team-grid{grid-template-columns:repeat(3,minmax(0,1fr))}.mode-tabs{grid-template-columns:repeat(2,1fr)}.schedule-calendar{grid-template-columns:repeat(2,minmax(0,1fr))}.calendar-weekday{display:none}.calendar-day.empty{display:none}.home-overview{grid-template-columns:1fr}.quick-grid,.report-list{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media(max-width:700px){.wrap{padding:18px 14px 40px}.grid{grid-template-columns:1fr}.hero{padding:24px;display:block;border-radius:20px}.hero-meta{justify-content:flex-start;max-width:none;margin-top:18px}.brand-mark{width:50px;height:50px}.hero h1{font-size:27px}.card{padding:20px 17px;border-radius:16px}.topline{display:block}.topline>.row{margin-top:14px!important}.team-grid{grid-template-columns:repeat(2,minmax(0,1fr))}.mode-tabs{gap:7px;padding:7px}.mode-tab{min-height:58px;padding:10px}.toolbar{align-items:flex-start;flex-wrap:wrap}.picker-actions{order:3;width:100%;margin-left:0}.mini-button{flex:1}.row .button,.row button{flex-grow:1}.calendar-heading{gap:12px}.calendar-title{min-width:150px}.calendar-title strong{font-size:25px}.calendar-arrow{width:42px;height:42px}.scoreboard{grid-template-columns:1fr;gap:12px}.score-main{order:-1}}
/* v10.12 workspace polish */
.wrap{max-width:1440px;padding:22px 28px 70px}.hero{padding:20px 28px;border-radius:19px;border-bottom-width:4px;box-shadow:0 14px 38px #073b2a2b}.brand-mark{width:49px;height:49px;border-radius:14px;font-size:15px}.hero h1{font-size:28px}.hero p{margin-top:4px;font-size:13px}.hero-chip{padding:5px 9px;font-size:11px}.mode-tabs{position:sticky;top:10px;z-index:12;grid-template-columns:repeat(6,minmax(0,1fr));gap:6px;margin-top:16px;padding:6px;border-radius:15px;background:#fffffff2;box-shadow:0 10px 28px #073b2a18}.mode-tab{min-height:54px;padding:8px 11px;border-radius:10px}.mode-tab.active{box-shadow:inset 0 -3px var(--yellow),0 5px 13px #0b503824}.tab-no{font-size:9px}.tab-label{font-size:13px}.card{margin-top:16px;border-radius:18px;padding:24px 26px;box-shadow:0 12px 36px #073b2a10}.tool-panel.active{animation:workspace-in .18s ease-out}.tool-panel>.topline{padding-bottom:14px;margin-bottom:16px;border-bottom:1px solid #e0ebe4}.dashboard-section{box-shadow:0 5px 16px #073b2a0a}.section-title h3{font-size:17px}.quick-card{min-height:104px;border-radius:13px}.tablebox{box-shadow:0 4px 13px #073b2a0a}.perf-strip{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:9px;margin-top:15px}.perf-strip div{background:#ffffff1c;border:1px solid #ffffff38;border-radius:13px;padding:10px}.perf-strip strong{display:block;color:#fff;font-size:18px}.perf-strip span{font-size:11px;color:#dfeee7}.result-panel.active,.dashboard-section,.tablebox{content-visibility:auto;contain-intrinsic-size:1px 520px}.tablebox{max-width:100%;overflow:auto}.tablebox table{min-width:max-content}@keyframes workspace-in{from{opacity:.45;transform:translateY(4px)}to{opacity:1;transform:none}}
@media(max-width:1100px){.mode-tabs{grid-template-columns:repeat(3,minmax(0,1fr))}.wrap{padding-left:20px;padding-right:20px}}
@media(max-width:700px){.wrap{padding:12px 12px 42px}.hero{padding:18px;border-radius:16px}.hero-meta{margin-top:13px}.mode-tabs{top:5px;grid-template-columns:repeat(2,minmax(0,1fr));gap:5px}.mode-tab{min-height:50px}.card{padding:18px 15px;border-radius:15px}.quick-grid,.report-list{grid-template-columns:1fr}}
/* v10.73 information architecture polish */
.hero{background:linear-gradient(120deg,#052f22 0,#0b5038 50%,#0f6b4b 100%)}.hero h1{letter-spacing:.2px}.hero p{font-weight:650;color:#dcebe4}.mode-tabs{grid-template-columns:repeat(5,minmax(0,1fr));align-items:stretch}.mode-tab{position:relative;overflow:hidden}.mode-tab::before{content:'';position:absolute;left:0;top:10px;bottom:10px;width:3px;border-radius:999px;background:#d7e5dc}.mode-tab.active::before{background:var(--yellow)}.tab-label{font-weight:900}.tab-no{font-weight:950}
.home-overview{grid-template-columns:minmax(0,1.35fr) minmax(320px,.65fr);align-items:stretch}.home-lead{display:flex;flex-direction:column}.home-lead p{max-width:820px}.quick-grid{grid-template-columns:repeat(3,minmax(0,1fr));margin-top:14px}.module-group{margin-top:18px}.module-group-title{display:flex;align-items:center;gap:10px;margin:0 0 10px;color:#f8fbf9;font-weight:950;letter-spacing:.5px}.module-group-title::before{content:'';width:8px;height:8px;border-radius:50%;background:var(--yellow)}.quick-card{min-height:112px;padding:18px;border-radius:16px;border-color:#e1ebe5;background:linear-gradient(180deg,#ffffff,#f7fbf8)}.quick-card b{font-size:16px;color:#082f23}.quick-card small{font-size:12px}.quick-card::after{content:'開啟';display:inline-flex;margin-top:14px;padding:4px 9px;border-radius:999px;background:#e9f5ee;color:#17663b;font-size:11px;font-weight:950}.quick-card:hover::after{background:var(--yellow-soft);color:#624700}.cache-card{display:flex;flex-direction:column}.cache-card form{margin-top:auto}.report-center{background:#fbfdfc;border:1px solid #d7e5dc;border-radius:18px;padding:18px;margin-top:18px}.report-list{grid-template-columns:repeat(auto-fit,minmax(210px,1fr))}.report-item{box-shadow:0 5px 14px #073b2a0a}.tool-panel>.topline h2{font-size:25px}.tool-panel>.topline p.small{max-width:820px}.selector-panel,.advanced-box,.tm-player-search-card,.dashboard-section{box-shadow:0 6px 18px #073b2a08}.advanced-box{margin-top:6px}.advanced-box:not([open]){background:#f7fbf8}.advanced-box>summary{display:flex;align-items:center;gap:8px}.advanced-box>summary::before{content:'▸';color:#60756a}.advanced-box[open]>summary::before{content:'▾'}.actions{display:flex;gap:10px;align-items:center;flex-wrap:wrap;margin-top:16px}.actions button{min-height:44px}.tablebox{border-radius:16px}th{font-weight:950}.notice{line-height:1.65}.dashboard-control{background:#fbfdfc;border:1px solid #d7e5dc;border-radius:16px;padding:16px}.tm-player-search-card .grid{align-items:end}
@media(max-width:1280px){.mode-tabs{grid-template-columns:repeat(4,minmax(0,1fr))}.home-overview{grid-template-columns:1fr}.quick-grid{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media(max-width:760px){.mode-tabs{grid-template-columns:repeat(2,minmax(0,1fr))}.quick-grid{grid-template-columns:1fr}.home-lead{padding:20px}.module-group-title{font-size:13px}}
/* v11.09 batting row sum fix */
.mode-tabs{grid-template-columns:repeat(auto-fit,minmax(150px,1fr))}
.quick-card{box-shadow:none}.quick-card:hover{box-shadow:0 10px 22px #073b2a12}
.tool-panel>.topline{align-items:center}
.report-center .section-title{margin-bottom:14px}
@media(min-width:1180px){.mode-tabs{grid-template-columns:repeat(5,minmax(0,1fr))}}
"""


def page(title: str, body: str) -> bytes:
    return (
        "<!doctype html><html lang='zh-Hant'><head><meta charset='utf-8'>"
        "<meta name='viewport' content='width=device-width,initial-scale=1'>"
        f"<title>{html.escape(title)}</title><style>{CSS}</style></head><body>"
        f"<main class='wrap'><section class='hero'><div class='brand'><div class='brand-mark'>TSG</div><div><h1>TSGscout</h1>"
        "<p>中華職棒投打對戰、台鋼數據與戰情中心工作台</p></div></div><div class='hero-meta'><span class='hero-chip'>Scouting Workspace</span><span class='hero-chip'>智慧快取</span><span class='hero-chip'>v12.4</span></div></section>"
        f"{body}</main></body></html>"
    ).encode("utf-8")


def removed_video_feature_page() -> bytes:
    body = """
    <section class='card'>
      <div class='topline'>
        <div>
          <span class='eyebrow'>VIDEO TOOL REMOVED</span>
          <h2>影片剪輯功能已移除</h2>
          <p class='small'>目前 TSGscout 已整理為投打對戰、台鋼數據與戰情中心；影片下載與剪輯流程不再執行。</p>
        </div>
        <a class='button secondary' href='/'>回首頁</a>
      </div>
      <div class='notice'>若之後需要重新加入影片工具，建議改成獨立工具，避免登入憑證、影片下載與情蒐報表流程混在同一頁面。</div>
    </section>
    """
    return page("影片剪輯已移除｜TSGscout", body)


class AppState:
    def __init__(self) -> None:
        self.client = CPBLClient()
        self.authorized = not bool(ACCESS_PASSWORD)
        self.message = ""
        self.error = ""
        self.results: list[dict] = []
        self.hawks_results: list[dict] = []
        self.hawks_period = ""
        self.hawks_risp = False
        self.hawks_kind = "A"
        self.hawks_range = ""
        self.hawks_pitching_results: list[dict] = []
        self.hawks_pitching_year = datetime.now().year
        self.hawks_pitching_pitchers = ""
        self.season_pitching_results: list[dict] = []
        self.season_pitching_year = datetime.now().year
        self.season_pitching_kind = "A"
        self.season_pitching_team = "AKP"
        self.season_pitching_pitchers = ""
        self.recent_results: list[dict] = []
        self.recent_team = ""
        self.recent_range = ""
        self.calendar_games: list[dict] = []
        self.calendar_year = datetime.now().year
        self.calendar_month = datetime.now().month
        self.calendar_team = "AKP"
        self.calendar_loaded = False
        self.game_report: dict = {}
        self.dashboard_team = "AKP"
        self.dashboard_data: dict = {}
        self.dashboard_start = (datetime.now() - timedelta(days=13)).strftime("%Y-%m-%d")
        self.dashboard_end = datetime.now().strftime("%Y-%m-%d")
        self.trackman_start = (datetime.now() - timedelta(days=30)).strftime("%Y-%m-%d")
        self.trackman_end = datetime.now().strftime("%Y-%m-%d")
        self.trackman_sessions: list[dict] = []
        self.trackman_session_id = ""
        self.trackman_report: dict = {}
        self.trackman_player_query = ""
        self.trackman_mode = "player"
        self.trackman_player_role = "pitcher"
        self.trackman_season_year = datetime.now().year
        self.video_player_name = ""
        self.video_role = "pitcher"
        self.video_team = "AKP"
        self.video_team_name = PUBLIC_TEAMS.get("AKP", "台鋼雄鷹")
        self.video_player_id = ""
        self.video_pitch_type = ""
        self.video_result = "1B,2B,3B,HR"
        self.video_year = datetime.now().year
        self.video_game_limit = 5
        self.video_max_clips = 6
        self.video_sample_url = STATS_INSIGHT_SAMPLE_VIDEO_URL
        self.video_sample_curl = STATS_INSIGHT_SAMPLE_VIDEO_CURL
        self.video_template_path = STATS_INSIGHT_TEMPLATE_VIDEO_PATH
        self.pregame_opponent = "ADD"
        self.pregame_year_start = "1999"
        self.pregame_year_end = str(datetime.now().year)
        self.pregame_preview: dict = {}
        self.pregame_report: dict = {}
        self.starter_results: list[dict] = []
        self.starter_matchups: list[dict] = []
        self.starter_pitcher = ""
        self.starter_hitter_accounts: list[str] = []
        self.starter_team = ""
        self.starter_year_start = "1999"
        self.starter_year_end = "2026"
        self.progress_done = 0
        self.progress_total = 0
        self.progress_label = ""
        self.progress_running = False
        self.last_mode = "home"
        self.notes: list[str] = []
        self.last_query = {
            "hitter": "陳傑憲",
            "pitchers": "",
            "year_start": "1999",
            "year_end": "2026",
            "pitcher_team": "",
            "hitter_team": "",
            "pitcher_accounts": "",
            "hitter_accounts": "",
        }
        self.lock = threading.RLock()
        self.last_seen = time.time()


SESSIONS: dict[str, AppState] = {}
SESSIONS_LOCK = threading.RLock()


def sharing_notice() -> str:
    if PUBLIC_MODE:
        return (
            "<div class='notice'><strong>公開使用模式</strong>：每位使用者的登入狀態彼此隔離。"
            "請只把網址提供給可信任的工作者，並建議透過 HTTPS 或安全隧道公開。</div>"
        )
    if not SHARED_MODE:
        return ""
    return (
        "<div class='notice'><strong>區網共享模式</strong>：每位使用者的登入狀態彼此隔離。"
        "僅限信任的家庭或辦公室 Wi‑Fi；請勿直接開放到網際網路。</div>"
    )


def access_view(state: AppState) -> bytes:
    alert = f"<div class='notice error'>{html.escape(state.error)}</div>" if state.error else ""
    body = f"""
    <section class='card'><h2>進入 TSGscout</h2>
    <p class='small'>此頁是公開網址的第一層保護。通過後，仍需各自登入 CPBL 紀錄系統。</p>{sharing_notice()}{alert}
    <form method='post' action='/access' autocomplete='off'>
      <div><label>工具進入密碼</label><input name='access_password' type='password' required autofocus></div>
      <div class='row'><button type='submit'>進入工具</button></div>
    </form></section>"""
    return page("進入｜TSGscout", body)


def login_view(state: AppState) -> bytes:
    alert = f"<div class='notice error'>{html.escape(state.error)}</div>" if state.error else ""
    body = f"""
    <section class='card'><h2>登入 CPBL 紀錄系統</h2>
    <p class='small'>帳號與密碼只用於這次工作階段，不會寫入檔案，也不會與其他使用者共用。</p>{sharing_notice()}{alert}
    <form method='post' action='/login' autocomplete='off'><div class='grid'>
      <div><label>帳號</label><input name='account' required autocapitalize='characters'></div>
      <div><label>密碼</label><input name='password' type='password' required></div>
      <div><label>驗證碼</label><input name='captcha' required maxlength='10' autocapitalize='characters'></div>
      <div><label>驗證碼圖片</label><div class='row' style='margin-top:0'><img class='captcha' src='/captcha?t={time.time_ns()}' alt='驗證碼'><a class='button secondary' href='/refresh-captcha'>換一張</a></div></div>
    </div><div class='row'><button type='submit'>登入</button></div></form></section>"""
    return page("登入｜TSGscout", body)


def team_options(selected: str = "") -> str:
    options = ["<option value=''>請選擇球隊</option>"]
    for club, name in PUBLIC_TEAMS.items():
        mark = " selected" if club == selected else ""
        options.append(f"<option value='{html.escape(club)}'{mark}>{html.escape(name)}</option>")
    return "".join(options)


def stats_insight_pitch_options(selected: str = "") -> str:
    parts = []
    for value, label in STATS_INSIGHT_PITCH_TYPES:
        mark = " selected" if value == selected else ""
        parts.append(f"<option value='{html.escape(value)}'{mark}>{html.escape(label)}</option>")
    return "".join(parts)


def stats_insight_result_options(selected: str = "") -> str:
    parts = []
    for value, label in STATS_INSIGHT_RESULTS:
        mark = " selected" if value == selected else ""
        parts.append(f"<option value='{html.escape(value)}'{mark}>{html.escape(label)}</option>")
    return "".join(parts)


def stats_insight_url(params: dict[str, str]) -> str:
    role = normalize_text(params.get("role", "pitcher")) or "pitcher"
    role = "batter" if role == "batter" else "pitcher"
    team_name = normalize_text(params.get("team_name", ""))
    team_code = normalize_text(params.get("team_code", ""))
    if not team_name and team_code in PUBLIC_TEAMS:
        team_name = PUBLIC_TEAMS[team_code]
    query: dict[str, str] = {
        "player_name": normalize_text(params.get("player_name", "")),
        "role": role,
        "team_name": team_name,
        "GameCategory": normalize_text(params.get("GameCategory", "一軍例行賽")) or "一軍例行賽",
        "date_preset": normalize_text(params.get("date_preset", "year")) or "year",
        "date_year": normalize_text(params.get("date_year", str(datetime.now().year))) or str(datetime.now().year),
    }
    game_limit = normalize_text(params.get("game_limit", ""))
    if game_limit and game_limit.isdigit():
        query["game_limit"] = game_limit
        query["last_n_games"] = game_limit
        query["date_games"] = game_limit
        query["near_n_games"] = game_limit
    player_id = normalize_text(params.get("player_id", ""))
    pitch_type = normalize_text(params.get("TaggedPitchType", ""))
    result = normalize_text(params.get("SimplifiedResult", ""))
    pitch_code = normalize_text(params.get("PitchCode", ""))
    if player_id:
        query["player_id"] = player_id
    if pitch_type:
        query["TaggedPitchType"] = pitch_type
    if pitch_code:
        query["PitchCode"] = pitch_code
    elif result:
        if result == "Strk-C":
            query["PitchCode"] = result
        else:
            query["SimplifiedResult"] = result
    return STATS_INSIGHT_BASE_URL + "?" + urlencode(query)


def stats_insight_clip_url(params: dict[str, str], clip_type: str) -> str:
    clip_params = dict(params)
    clip_params.pop("SimplifiedResult", None)
    clip_params.pop("PitchCode", None)
    if clip_type == "called":
        clip_params["PitchCode"] = "Strk-C"
    else:
        clip_params["SimplifiedResult"] = "1B,2B,3B,HR"
    return stats_insight_url(clip_params)


def stats_insight_has_auth(headers: dict[str, str]) -> bool:
    return any(key.lower() in {"cookie", "authorization"} and normalize_text(value) for key, value in headers.items())


def load_stats_insight_video_auth() -> dict[str, str]:
    try:
        with open(STATS_INSIGHT_VIDEO_AUTH_PATH, "r", encoding="utf-8") as source:
            data = json.load(source)
        headers = data.get("headers", {}) if isinstance(data, dict) else {}
        if isinstance(headers, dict):
            return {str(key): str(value) for key, value in headers.items() if value}
    except Exception:
        pass
    return {}


def save_stats_insight_video_auth(headers: dict[str, str], source_url: str = "") -> bool:
    if not stats_insight_has_auth(headers):
        return False
    kept_headers = {
        key: value for key, value in headers.items()
        if key.lower() in {
            "accept",
            "accept-language",
            "authorization",
            "cookie",
            "origin",
            "range",
            "referer",
            "user-agent",
        } or key.lower().startswith("sec-") or key.lower().startswith("x-")
    }
    saved_sources: list[str] = []
    try:
        with open(STATS_INSIGHT_VIDEO_AUTH_PATH, "r", encoding="utf-8") as source:
            old_data = json.load(source)
        old_sources = old_data.get("sources", []) if isinstance(old_data, dict) else []
        if isinstance(old_sources, list):
            saved_sources = [str(value) for value in old_sources if value]
    except Exception:
        saved_sources = []
    source_url = normalize_text(source_url)
    if source_url and "/api/s3_video" in source_url and source_url not in saved_sources:
        saved_sources.insert(0, source_url)
    saved_sources = saved_sources[:50]
    try:
        os.makedirs(os.path.dirname(STATS_INSIGHT_VIDEO_AUTH_PATH), exist_ok=True)
        with open(STATS_INSIGHT_VIDEO_AUTH_PATH, "w", encoding="utf-8") as target:
            json.dump(
                {"saved_at": datetime.now().isoformat(timespec="seconds"), "headers": kept_headers, "sources": saved_sources},
                target,
                ensure_ascii=False,
                indent=2,
            )
        try:
            os.chmod(STATS_INSIGHT_VIDEO_AUTH_PATH, 0o600)
        except OSError:
            pass
        return True
    except Exception:
        return False


def load_stats_insight_video_sources() -> list[str]:
    try:
        with open(STATS_INSIGHT_VIDEO_AUTH_PATH, "r", encoding="utf-8") as source:
            data = json.load(source)
        sources = data.get("sources", []) if isinstance(data, dict) else []
        if isinstance(sources, list):
            return [str(value) for value in sources if "/api/s3_video" in str(value)]
    except Exception:
        pass
    return []


def stats_insight_parse_curl(curl_text: str) -> dict:
    text = html.unescape(curl_text or "").strip()
    if not text:
        return {"ok": False, "message": "尚未提供影片 cURL。", "url": "", "headers": {}}
    url = ""
    urls = re.findall(r"https://scout\.stats-insight\.com/[^\s'\"\\]+", text)
    if urls:
        api_urls = [value for value in urls if "/api/s3_video" in value]
        url = api_urls[0] if api_urls else urls[0]
    headers: dict[str, str] = {}
    allowed_headers = {
        "accept",
        "accept-language",
        "authorization",
        "cookie",
        "origin",
        "range",
        "referer",
        "user-agent",
    }
    for header_match in re.finditer(r"-H\s+(['\"])(.*?)\1", text, flags=re.S):
        header = header_match.group(2).strip()
        if ":" not in header:
            continue
        key, value = header.split(":", 1)
        key = key.strip()
        lower_key = key.lower()
        if lower_key in allowed_headers or lower_key.startswith("sec-") or lower_key.startswith("x-"):
            headers[key] = value.strip()
    cookie_match = re.search(r"(?:-b|--cookie)\s+(['\"])(.*?)\1", text, flags=re.S)
    if cookie_match and not any(key.lower() == "cookie" for key in headers):
        headers["Cookie"] = cookie_match.group(2).strip()
    if not url:
        return {"ok": False, "message": "cURL 中沒有找到 scout.stats-insight.com 網址。", "url": "", "headers": headers}
    return {"ok": True, "message": "已從 cURL 解析出影片請求。", "url": url, "headers": headers}


def stats_insight_probe_from_curl(curl_text: str) -> dict:
    parsed = stats_insight_parse_curl(curl_text)
    if not parsed.get("ok"):
        return {"ok": False, "message": parsed.get("message", "cURL 解析失敗。"), "sources": [], "headers": parsed.get("headers", {})}
    url = parsed.get("url", "")
    headers = parsed.get("headers", {})
    saved_auth = False
    reused_auth = False
    if stats_insight_has_auth(headers):
        saved_auth = save_stats_insight_video_auth(headers, url)
    else:
        stored_headers = load_stats_insight_video_auth()
        if stats_insight_has_auth(stored_headers):
            merged_headers = dict(stored_headers)
            merged_headers.update({key: value for key, value in headers.items() if value})
            headers = merged_headers
            reused_auth = True
    if stats_insight_is_valid_video_source(url):
        message = "已從 cURL 直接取得 Stats Insight m3u8 影片來源。"
        if saved_auth:
            message += " 已將登入憑證儲存在本機，之後可自動沿用。"
        elif reused_auth:
            message += " 已套用本機已儲存的登入憑證。"
        elif not stats_insight_has_auth(headers):
            message += " 但目前沒有 Cookie / Authorization，下載會被 Stats Insight 拒絕；請先貼一次含 Cookie 的完整 cURL。"
        return {
            "ok": True,
            "message": message,
            "sources": [url],
            "headers": headers,
            "has_auth": stats_insight_has_auth(headers),
        }
    if "/api/s3_video" in url or ".m3u8" in url:
        return {"ok": False, "message": "cURL 中的影片網址不是已展開的真實 Stats Insight s3_video 來源，請複製 Network 中實際送出的 s3_video 請求。", "sources": [], "headers": headers}
    return stats_insight_probe_video_sources(url)


def stats_insight_sources_from_curls(curl_text: str, headers: dict[str, str] | None = None) -> tuple[list[str], dict[str, str]]:
    text = html.unescape(curl_text or "")
    sources: list[str] = []
    merged_headers = dict(headers or {})
    parsed_all = stats_insight_parse_curl(text)
    parsed_all_headers = parsed_all.get("headers", {}) if isinstance(parsed_all, dict) else {}
    if isinstance(parsed_all_headers, dict):
        merged_headers.update({str(key): str(value) for key, value in parsed_all_headers.items() if value})
    for match in re.finditer(r"https://scout\.stats-insight\.com/api/s3_video\?object=[^\"'<>\\\s]+?\.m3u8", text, flags=re.I):
        url = normalize_text(match.group(0).replace("\\u0026", "&").replace("\\/", "/"))
        if stats_insight_is_valid_video_source(url):
            sources.append(url)
    curl_blocks = re.split(r"(?=curl\s+['\"]?https://scout\.stats-insight\.com/)", text)
    for block in curl_blocks:
        parsed = stats_insight_parse_curl(block)
        if not parsed.get("ok"):
            continue
        url = normalize_text(str(parsed.get("url", "")))
        parsed_headers = parsed.get("headers", {})
        if isinstance(parsed_headers, dict):
            merged_headers.update({str(key): str(value) for key, value in parsed_headers.items() if value})
        if stats_insight_is_valid_video_source(url):
            sources.append(url)
            if stats_insight_has_auth(merged_headers):
                save_stats_insight_video_auth(merged_headers, url)
    unique: list[str] = []
    seen: set[str] = set()
    for source in sources:
        if source in seen:
            continue
        seen.add(source)
        unique.append(source)
    return unique, merged_headers


def stats_video_need_sources_page(tasks: list[dict], headers: dict[str, str], player_name: str, max_clips: int) -> str:
    has_auth = stats_insight_has_auth(headers)
    auth_note = (
        "目前已記住 Stats Insight 登入憑證；這次可只貼 s3_video 網址或完整 cURL。"
        if has_auth else
        "目前尚未記住 Stats Insight 登入憑證；第一次請貼完整 cURL，內容必須包含 Cookie 或 Authorization。成功一次後會存到本機。"
    )
    hidden = [
        f"<input type='hidden' name='headers_json' value='{html.escape(json.dumps(headers, ensure_ascii=False))}'>",
        f"<input type='hidden' name='player_name' value='{html.escape(player_name or 'TSGscout')}'>",
        f"<input type='hidden' name='max_clips' value='{html.escape(str(max_clips))}'>",
    ]
    rows = []
    for index, task in enumerate(tasks):
        label = normalize_text(str(task.get("label", "影片"))) or "影片"
        pitch_label = normalize_text(str(task.get("pitch_label", "全部球種"))) or "全部球種"
        task_url = normalize_text(str(task.get("url", "")))
        hidden.extend([
            f"<input type='hidden' name='task_index' value='{index}'>",
            f"<input type='hidden' name='task_label_{index}' value='{html.escape(label)}'>",
            f"<input type='hidden' name='task_pitch_label_{index}' value='{html.escape(pitch_label)}'>",
            f"<input type='hidden' name='task_url_{index}' value='{html.escape(task_url)}'>",
        ])
        rows.append(
            "<tr>"
            f"<td>{html.escape(label)}</td>"
            f"<td>{html.escape(pitch_label)}</td>"
            f"<td><a href='{html.escape(task_url)}' target='_blank' rel='noopener'>開啟影片清單</a></td>"
            "</tr>"
        )
    body = f"""
    <section class='card'>
      <div class='topline'>
        <div>
          <p class='eyebrow'>VIDEO SOURCE</p>
          <h2>需要補充影片來源</h2>
          <p class='small'>Stats Insight 的清單頁沒有直接提供 m3u8 來源，工具無法自行判斷要下載哪幾球。</p>
        </div>
        <a class='button secondary' href='/'>回 TSGscout</a>
      </div>
      <div class='notice error'>這不是帳號或 ffmpeg 的問題；目前缺少真正的 <code>s3_video</code> 影片請求。請先在外部頁面播放目標球，再把 Network 裡的 <code>s3_video</code> cURL 貼回來。</div>
      <div class='notice ok'>{html.escape(auth_note)}</div>
      <div class='grid two'>
        <div class='notice'>
          <strong>操作方式</strong>
          <ol>
            <li>點下面的「開啟影片清單」。</li>
            <li>在 Stats Insight 播放你要剪的球，至少讓影片開始載入。</li>
            <li>Chrome DevTools → Network 搜尋 <code>s3_video</code>。</li>
            <li>右鍵該請求 → Copy → Copy as cURL。</li>
            <li>回到本頁貼上；可一次貼多筆。</li>
          </ol>
        </div>
        <div class='notice ok'>
          <strong>工具會做的事</strong>
          <p>解析每筆 cURL 的真實 m3u8 來源與登入 Cookie，下載後用 ffmpeg 剪成 MP4，最後打包成 ZIP。</p>
        </div>
      </div>
      <div class='tablebox' style='margin-top:14px'><table><thead><tr><th>影片類型</th><th>球種</th><th>來源清單</th></tr></thead><tbody>{''.join(rows)}</tbody></table></div>
      <form method='post' action='/stats-video-batch-download' target='_blank' style='margin-top:18px'>
        {''.join(hidden)}
        <label>貼上 s3_video 來源或 cURL</label>
        <textarea name='manual_video_curls' rows='10' required placeholder='可一次貼多筆 s3_video 網址或完整 cURL；第一次建議貼完整 cURL，需包含 Cookie 或 Authorization。'></textarea>
        <div class='actions'><button type='submit'>使用這些 cURL 下載剪輯</button></div>
      </form>
    </section>
    """
    return page("需要補充影片來源｜TSGscout", body)


def stats_insight_is_valid_video_source(source: str) -> bool:
    source = normalize_text(source)
    if not source:
        return False
    if "${" in source or "}" in source or "cleanGameNo" in source or "camId" in source or "plateId" in source or "pitchId" in source:
        return False
    parsed = urlparse(source)
    if parsed.scheme not in {"http", "https"}:
        return False
    if parsed.netloc != "scout.stats-insight.com":
        return False
    if parsed.path != "/api/s3_video":
        return False
    query = parse_qs(parsed.query)
    obj = normalize_text((query.get("object") or [""])[0])
    if not obj.startswith("GameVideo/") or not obj.endswith(".m3u8"):
        return False
    if "${" in obj or "}" in obj:
        return False
    return True


def stats_insight_page_sources(page_url: str, headers: dict[str, str], limit: int = 6) -> list[str]:
    page_url = normalize_text(page_url)
    if "scout.stats-insight.com" not in page_url:
        return []
    request_headers = dict(headers or {})
    request_headers.setdefault("User-Agent", "Mozilla/5.0 TSGscout video probe")
    request_headers.setdefault("Accept", "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8")
    request = Request(page_url, headers=request_headers)
    try:
        opener = build_opener(HTTPSHandler(context=bundled_ssl_context()))
        with opener.open(request, timeout=20) as response:
            raw = response.read(5_000_000).decode("utf-8", errors="replace")
    except Exception:
        return []
    text = html.unescape(raw).replace("\\/", "/")
    sources: list[str] = []
    patterns = [
        r"https://scout\.stats-insight\.com/api/s3_video\?object=[^\"'<>\\\s]+?\.m3u8",
        r"/api/s3_video\?object=[^\"'<>\\\s]+?\.m3u8",
        r"https?://[^\"'<>\\\s]+?\.(?:mp4|m3u8)(?:\?[^\"'<>\\\s]*)?",
    ]
    for pattern in patterns:
        for match in re.finditer(pattern, text, flags=re.I):
            value = match.group(0).replace("\\u0026", "&")
            candidate = urljoin(page_url, value)
            if stats_insight_is_valid_video_source(candidate):
                sources.append(candidate)
    unique: list[str] = []
    seen: set[str] = set()
    for source in sources:
        if source in seen:
            continue
        seen.add(source)
        unique.append(source)
        if len(unique) >= limit:
            break
    return unique


def find_ffmpeg_binary() -> str:
    candidates = [
        shutil.which("ffmpeg"),
        "/opt/homebrew/bin/ffmpeg",
        "/usr/local/bin/ffmpeg",
        "/usr/bin/ffmpeg",
    ]
    for candidate in candidates:
        if candidate and os.path.exists(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return ""


def safe_video_filename(name: str) -> str:
    text = normalize_text(name) or "TSGscout"
    text = re.sub(r"[\\/:*?\"<>|\s]+", "_", text).strip("._")
    return text[:80] or "TSGscout"


def video_job_snapshot(job_id: str) -> dict:
    with VIDEO_JOBS_LOCK:
        return dict(VIDEO_JOBS.get(job_id, {}))


def video_job_status_view(job_id: str) -> bytes:
    job = video_job_snapshot(job_id)
    if not job:
        body = "<section class='card'><div class='notice error'>找不到影片下載任務。</div><a class='button secondary' href='/'>回 TSGscout</a></section>"
        return page("影片下載任務｜TSGscout", body)
    status = job.get("status", "queued")
    status_label = {
        "queued": "排隊中",
        "running": "下載中",
        "done": "完成",
        "error": "失敗",
    }.get(status, status)
    refresh = "<meta http-equiv='refresh' content='2'>" if status in {"queued", "running"} else ""
    elapsed = max(0, int(time.time() - float(job.get("created_at", time.time()))))
    message = html.escape(str(job.get("message", "")))
    detail = html.escape(str(job.get("detail", ""))[-2000:])
    download = ""
    if status == "done" and job.get("filename"):
        filename = str(job["filename"])
        label = "下載 ZIP" if filename.lower().endswith(".zip") else "下載 MP4"
        download = f"<a class='button' href='/video-output?name={quote(filename)}'>{label}</a>"
    detail_block = f"<pre><code>{detail}</code></pre>" if detail else ""
    body = f"""
    {refresh}
    <section class='card'>
      <div class='topline'><div><h2>影片下載任務</h2><p class='small'>測試下載只抓前 {VIDEO_SAMPLE_SECONDS} 秒，用來確認 Cookie 與 m3u8 讀取是否正常。</p></div><a class='button secondary' href='/'>回 TSGscout</a></div>
      <div class='notice {"ok" if status == "done" else "error" if status == "error" else ""}'>
        狀態：{html.escape(status_label)}｜已等待 {elapsed} 秒<br>{message}
      </div>
      {detail_block}
      {download}
    </section>
    """
    return page("影片下載任務｜TSGscout", body)


def start_video_download_job(source_url: str, headers: dict[str, str], player_name: str) -> str:
    job_id = secrets.token_urlsafe(10)
    os.makedirs(VIDEO_OUTPUT_DIR, exist_ok=True)
    filename = f"{safe_video_filename(player_name)}_{int(time.time())}.mp4"
    output_path = os.path.join(VIDEO_OUTPUT_DIR, filename)
    job = {
        "id": job_id,
        "status": "queued",
        "message": "已建立下載任務，等待 ffmpeg 開始處理。",
        "detail": "",
        "filename": "",
        "created_at": time.time(),
    }
    with VIDEO_JOBS_LOCK:
        VIDEO_JOBS[job_id] = job

    def runner() -> None:
        ffmpeg_bin = find_ffmpeg_binary()
        if not ffmpeg_bin:
            with VIDEO_JOBS_LOCK:
                VIDEO_JOBS[job_id].update({"status": "error", "message": "找不到 ffmpeg，請確認已安裝。"})
            return
        header_text = "".join(f"{key}: {value}\r\n" for key, value in headers.items() if value)
        command = [
            ffmpeg_bin,
            "-nostdin",
            "-y",
            "-loglevel", "error",
            "-rw_timeout", "15000000",
            "-http_persistent", "0",
            "-protocol_whitelist", "file,http,https,tcp,tls,crypto",
            "-allowed_extensions", "ALL",
        ]
        user_agent = next((value for key, value in headers.items() if key.lower() == "user-agent" and value), "")
        if user_agent:
            command.extend(["-user_agent", user_agent])
        if header_text:
            command.extend(["-headers", header_text])
        command.extend([
            "-i", source_url,
            "-t", str(max(3, VIDEO_SAMPLE_SECONDS)),
            "-c", "copy",
            "-bsf:a", "aac_adtstoasc",
            output_path,
        ])
        with VIDEO_JOBS_LOCK:
            VIDEO_JOBS[job_id].update({"status": "running", "message": "ffmpeg 下載中；頁面會自動更新，請不要重複按下載。"})
        try:
            completed = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=VIDEO_DOWNLOAD_TIMEOUT)
        except subprocess.TimeoutExpired as exc:
            detail = (exc.stderr or exc.stdout or "") if isinstance((exc.stderr or exc.stdout), str) else ""
            with VIDEO_JOBS_LOCK:
                VIDEO_JOBS[job_id].update({
                    "status": "error",
                    "message": f"ffmpeg 超過 {VIDEO_DOWNLOAD_TIMEOUT} 秒仍未完成。通常代表來源是整場影片、伺服器回應太慢，或 Cookie 已失效。",
                    "detail": detail,
                })
            return
        except Exception as exc:
            with VIDEO_JOBS_LOCK:
                VIDEO_JOBS[job_id].update({"status": "error", "message": f"ffmpeg 執行失敗：{exc}"})
            return
        if completed.returncode != 0 or not os.path.exists(output_path) or os.path.getsize(output_path) <= 0:
            raw_detail = completed.stderr or completed.stdout or "未知錯誤"
            guidance = "ffmpeg 下載失敗。"
            if "401" in raw_detail or "Unauthorized" in raw_detail:
                guidance = "Stats Insight 回傳 401。Cookie 已失效或 cURL 不完整，請重新複製含 Cookie 的 s3_video cURL。"
            with VIDEO_JOBS_LOCK:
                VIDEO_JOBS[job_id].update({"status": "error", "message": guidance, "detail": raw_detail[-4000:]})
            try:
                if os.path.exists(output_path):
                    os.remove(output_path)
            except OSError:
                pass
            return
        size_mb = os.path.getsize(output_path) / 1024 / 1024
        with VIDEO_JOBS_LOCK:
            VIDEO_JOBS[job_id].update({
                "status": "done",
                "message": f"測試影片已下載完成（{size_mb:.1f} MB）。",
                "filename": filename,
            })

    threading.Thread(target=runner, daemon=True).start()
    return job_id


def start_stats_video_batch_job(
    tasks: list[dict],
    headers: dict[str, str],
    player_name: str,
    max_clips: int,
    manual_sources: list[str] | None = None,
) -> str:
    job_id = secrets.token_urlsafe(10)
    os.makedirs(VIDEO_OUTPUT_DIR, exist_ok=True)
    zip_name = f"{safe_video_filename(player_name)}_影片剪輯_{int(time.time())}.zip"
    zip_path = os.path.join(VIDEO_OUTPUT_DIR, zip_name)
    job = {
        "id": job_id,
        "status": "queued",
        "message": "已建立批次剪輯任務。",
        "detail": "",
        "filename": "",
        "created_at": time.time(),
    }
    with VIDEO_JOBS_LOCK:
        VIDEO_JOBS[job_id] = job

    def runner() -> None:
        ffmpeg_bin = find_ffmpeg_binary()
        if not ffmpeg_bin:
            with VIDEO_JOBS_LOCK:
                VIDEO_JOBS[job_id].update({"status": "error", "message": "找不到 ffmpeg，請確認已安裝。"})
            return
        if not stats_insight_has_auth(headers):
            with VIDEO_JOBS_LOCK:
                VIDEO_JOBS[job_id].update({"status": "error", "message": "缺少 Stats Insight Cookie / Authorization，無法自動讀取影片清單。"})
            return
        work_dir = os.path.join(VIDEO_OUTPUT_DIR, f"job_{job_id}")
        os.makedirs(work_dir, exist_ok=True)
        user_agent = next((value for key, value in headers.items() if key.lower() == "user-agent" and value), "")
        header_text = "".join(f"{key}: {value}\r\n" for key, value in headers.items() if value)
        downloaded: list[str] = []
        logs: list[str] = []
        total_tasks = len(tasks)
        spare_sources = list(manual_sources or [])
        for task_index, task in enumerate(tasks, start=1):
            label = normalize_text(str(task.get("label", "影片")))
            pitch_label = normalize_text(str(task.get("pitch_label", "全部球種")))
            task_url = normalize_text(str(task.get("url", "")))
            with VIDEO_JOBS_LOCK:
                VIDEO_JOBS[job_id].update({
                    "status": "running",
                    "message": f"正在讀取影片清單 {task_index}/{total_tasks}：{label}｜{pitch_label}",
                })
            sources = stats_insight_page_sources(task_url, headers, limit=max_clips)
            if not sources:
                if spare_sources:
                    sources = [source for source in spare_sources if stats_insight_is_valid_video_source(source)][:max_clips]
                    spare_sources = spare_sources[max_clips:]
                    logs.append(f"{label}｜{pitch_label}：清單頁未暴露來源，已改用補充的 s3_video cURL 來源。")
                else:
                    logs.append(f"{label}｜{pitch_label}：清單頁沒有解析到 mp4/m3u8 來源；請在開啟影片清單後，從 Network 複製 s3_video cURL 貼到補充欄位。")
                    continue
            for source_index, source in enumerate(sources[:max_clips], start=1):
                if not stats_insight_is_valid_video_source(source):
                    logs.append(f"{label}｜{pitch_label} 第 {source_index} 顆：略過無效影片來源。")
                    continue
                clip_name = f"{safe_video_filename(player_name)}_{safe_video_filename(label)}_{safe_video_filename(pitch_label)}_{source_index}.mp4"
                clip_path = os.path.join(work_dir, clip_name)
                command = [
                    ffmpeg_bin,
                    "-nostdin",
                    "-y",
                    "-loglevel", "error",
                    "-rw_timeout", "15000000",
                    "-http_persistent", "0",
                    "-protocol_whitelist", "file,http,https,tcp,tls,crypto",
                    "-allowed_extensions", "ALL",
                ]
                if user_agent:
                    command.extend(["-user_agent", user_agent])
                if header_text:
                    command.extend(["-headers", header_text])
                command.extend(["-i", source, "-t", str(max(3, VIDEO_SAMPLE_SECONDS)), "-c", "copy", "-bsf:a", "aac_adtstoasc", clip_path])
                with VIDEO_JOBS_LOCK:
                    VIDEO_JOBS[job_id].update({"message": f"正在下載 {label}｜{pitch_label} 第 {source_index}/{min(max_clips, len(sources))} 顆。"})
                try:
                    completed = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=VIDEO_DOWNLOAD_TIMEOUT)
                except Exception as exc:
                    logs.append(f"{clip_name}：ffmpeg 失敗：{exc}")
                    continue
                if completed.returncode == 0 and os.path.exists(clip_path) and os.path.getsize(clip_path) > 0:
                    downloaded.append(clip_path)
                else:
                    logs.append(f"{clip_name}：下載失敗：{(completed.stderr or completed.stdout or '')[-300:]}")
                    try:
                        if os.path.exists(clip_path):
                            os.remove(clip_path)
                    except OSError:
                        pass
        if not downloaded:
            with VIDEO_JOBS_LOCK:
                VIDEO_JOBS[job_id].update({
                    "status": "error",
                    "message": "沒有成功下載任何影片。Stats Insight 清單頁沒有直接暴露影片來源；請貼上 s3_video cURL 後再執行。",
                    "detail": "\n".join(logs[-20:]),
                })
            return
        with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
            for clip_path in downloaded:
                zf.write(clip_path, os.path.basename(clip_path))
            if logs:
                zf.writestr("TSGscout_剪輯紀錄.txt", "\n".join(logs))
        with VIDEO_JOBS_LOCK:
            VIDEO_JOBS[job_id].update({
                "status": "done",
                "message": f"批次剪輯完成，共輸出 {len(downloaded)} 支測試影片。",
                "filename": zip_name,
                "detail": "\n".join(logs[-20:]),
            })

    threading.Thread(target=runner, daemon=True).start()
    return job_id


def stats_insight_probe_video_sources(sample_url: str) -> dict:
    sample_url = normalize_text(sample_url)
    if not sample_url:
        return {"ok": False, "message": "尚未提供單球範例網址。", "sources": []}
    if "scout.stats-insight.com" not in sample_url:
        return {"ok": False, "message": "範例網址不是 scout.stats-insight.com。", "sources": []}
    if "/api/s3_video" in sample_url and ".m3u8" in sample_url:
        return {
            "ok": True,
            "message": "已辨識為 Stats Insight m3u8 API 影片來源。",
            "sources": [sample_url],
            "headers": {
                "Referer": STATS_INSIGHT_BASE_URL,
                "User-Agent": "Mozilla/5.0 TSGscout video probe",
            },
        }
    request = Request(
        sample_url,
        headers={
            "User-Agent": "Mozilla/5.0 TSGscout video probe",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        },
    )
    try:
        opener = build_opener(HTTPSHandler(context=bundled_ssl_context()))
        with opener.open(request, timeout=12) as response:
            raw = response.read(2_000_000).decode("utf-8", errors="replace")
    except Exception as exc:
        return {"ok": False, "message": f"無法讀取單球頁面：{exc}", "sources": []}
    text = html.unescape(raw)
    sources: list[str] = []
    patterns = [
        r"https?://[^\"'<>\\\s]+?\.(?:mp4|m3u8)(?:\?[^\"'<>\\\s]*)?",
        r"(?:src|url|videoUrl|video_url)[\"']?\s*[:=]\s*[\"']([^\"']+?\.(?:mp4|m3u8)(?:\?[^\"']*)?)[\"']",
    ]
    for pattern in patterns:
        for match in re.finditer(pattern, text, flags=re.I):
            value = match.group(1) if match.lastindex else match.group(0)
            value = value.replace("\\/", "/")
            sources.append(urljoin(sample_url, value))
    unique = []
    seen = set()
    for source in sources:
        if source not in seen:
            seen.add(source)
            unique.append(source)
    if unique:
        return {"ok": True, "message": f"已找到 {len(unique)} 個疑似影片來源。", "sources": unique[:10]}
    if "pid=" in sample_url:
        return {
            "ok": False,
            "message": "已確認網址含 pid，但頁面 HTML 未直接暴露 .mp4/.m3u8；可能需要登入 cookie 或由前端播放器另行請求。",
            "sources": [],
        }
    return {"ok": False, "message": "頁面中未找到影片來源，且網址不含 pid。", "sources": []}


def stats_video_plan_view(state: AppState, tasks: list[dict], settings: dict[str, str]) -> bytes:
    rows = []
    for index, task in enumerate(tasks):
        rows.append(
            "<tr>"
            f"<td><input type='checkbox' name='task_index' value='{index}' checked></td>"
            f"<td>{html.escape(task['label'])}</td>"
            f"<td>{html.escape(task['pitch_label'])}</td>"
            f"<td>最近 {html.escape(str(settings['game_limit']))} 場</td>"
            f"<td>最多 {html.escape(str(settings['max_clips']))} 顆</td>"
            f"<td><a class='button secondary' target='_blank' rel='noopener' href='{html.escape(task['url'])}'>檢查清單</a>"
            f"<input type='hidden' name='task_label_{index}' value='{html.escape(task['label'])}'>"
            f"<input type='hidden' name='task_pitch_label_{index}' value='{html.escape(task['pitch_label'])}'>"
            f"<input type='hidden' name='task_url_{index}' value='{html.escape(task['url'])}'></td>"
            "</tr>"
        )
    probe = settings.get("probe", {})
    probe_sources = probe.get("sources", []) if isinstance(probe, dict) else []
    probe_class = "ok" if isinstance(probe, dict) and probe.get("ok") else ""
    probe_message = probe.get("message", "") if isinstance(probe, dict) else ""
    source_list = (
        "<ul>" + "".join(f"<li><code>{html.escape(src)}</code></li>" for src in probe_sources) + "</ul>"
        if probe_sources else ""
    )
    headers = probe.get("headers", {}) if isinstance(probe, dict) else {}
    if not stats_insight_has_auth(headers):
        saved_headers = load_stats_insight_video_auth()
        if saved_headers:
            headers = {**headers, **saved_headers}
    ffmpeg_command = ""
    if probe_sources:
        has_video_auth = stats_insight_has_auth(headers)
        header_text = "".join(f"{key}: {value}\\r\\n" for key, value in headers.items() if value)
        public_headers = {
            key: value for key, value in headers.items()
            if key.lower() not in {"cookie", "authorization"}
        }
        public_header_text = "".join(f"{key}: {value}\\r\\n" for key, value in public_headers.items() if value)
        header_arg = f"-headers {json.dumps(public_header_text, ensure_ascii=False)} " if public_header_text else ""
        output_name = f"{settings.get('player_name', 'TSGscout')}_sample.mp4".replace("/", "_").replace(":", "_")
        if has_video_auth:
            download_form = (
                "<form method='post' action='/stats-video-sample-download' target='_blank' style='margin-top:12px'>"
                f"<input type='hidden' name='source_url' value='{html.escape(probe_sources[0])}'>"
                f"<input type='hidden' name='headers_json' value='{html.escape(json.dumps(headers, ensure_ascii=False))}'>"
                f"<input type='hidden' name='player_name' value='{html.escape(settings.get('player_name', 'TSGscout'))}'>"
                "<button type='submit'>下載測試影片 MP4</button>"
                "</form>"
            )
        else:
            download_form = "<div class='notice error' style='margin-top:12px'>尚未取得 Stats Insight 登入憑證。請先貼一次 Network 裡 s3_video 的完整 cURL，內容必須包含 Cookie，工具才會開放下載。</div>"
        ffmpeg_bin = find_ffmpeg_binary() or "ffmpeg"
        sensitive_note = ""
        if any(key.lower() in {"cookie", "authorization"} for key in headers):
            sensitive_note = "<p class='small'>已偵測到登入 Cookie / Authorization；基於安全，下面的指令範例不顯示完整登入標頭，但「下載測試影片」會使用你貼上的完整 cURL 資訊。</p>"
        ffmpeg_command = (
            "<details class='notice'><summary>單球影片下載指令範例</summary>"
            + sensitive_note +
            "<pre><code>"
            + html.escape(f"{json.dumps(ffmpeg_bin, ensure_ascii=False)} {header_arg}-i {json.dumps(probe_sources[0], ensure_ascii=False)} -c copy {json.dumps(output_name, ensure_ascii=False)}")
            + "</code></pre>"
            + download_form
            + "</details>"
        )
    ffmpeg_path = find_ffmpeg_binary()
    ffmpeg_status = f"已偵測到 ffmpeg：{ffmpeg_path}，可支援本機下載與合併剪輯。" if ffmpeg_path else "尚未偵測到 ffmpeg；若要自動合併影片，需先安裝 ffmpeg。"
    template_status = "已找到範本影片。" if os.path.exists(settings.get("template_path", "")) else "找不到範本影片，請確認路徑。"
    body = f"""
    <section class='card'>
      <div class='topline'><div><h2>影片剪輯工作清單</h2><p class='small'>連結會優先帶入最近出賽場數；日期下方有紅點的場次才會被納入。</p></div><a class='button secondary' href='/'>回 TSGscout</a></div>
      <div class='notice ok'>球員：{html.escape(settings['player_name'])}｜球隊：{html.escape(settings['team_name'])}｜年度：{html.escape(settings['date_year'])}｜剪輯規則：最近 {html.escape(str(settings['game_limit']))} 場有出賽的比賽，每種類型最多 {html.escape(str(settings['max_clips']))} 顆。</div>
      <div class='notice {probe_class}'><strong>影片來源偵測</strong><br>{html.escape(probe_message)}<br>{html.escape(template_status)}<br>{html.escape(ffmpeg_status)}{source_list}</div>
      {ffmpeg_command}
      <form method='post' action='/stats-video-batch-download' target='_blank'>
        <input type='hidden' name='headers_json' value='{html.escape(json.dumps(headers, ensure_ascii=False))}'>
        <input type='hidden' name='player_name' value='{html.escape(settings.get('player_name', 'TSGscout'))}'>
        <input type='hidden' name='max_clips' value='{html.escape(str(settings.get('max_clips', 6)))}'>
        <div class='tablebox'><table><thead><tr><th>剪輯</th><th>影片類型</th><th>球種</th><th>範圍</th><th>上限</th><th>操作</th></tr></thead><tbody>{''.join(rows)}</tbody></table></div>
        <details class='advanced-box' style='margin-top:14px'>
          <summary>補充影片來源 cURL（清單頁抓不到時使用）</summary>
          <div style='margin-top:12px'>
            <label>可一次貼多個 s3_video 網址或 Network cURL</label>
            <textarea name='manual_video_curls' rows='6' placeholder='第一次建議貼完整 cURL，工具會記住 Cookie。之後如果憑證還有效，可只貼 s3_video 網址。'></textarea>
            <p class='small'>Stats Insight 的清單頁有時不會把 m3u8 暴露在 HTML；這種情況需要使用 s3_video 裡的 object 來源，工具才知道要下載哪幾球。登入憑證成功解析一次後會存到本機，下次不用重貼 Cookie。</p>
          </div>
        </details>
        <div class='notice' style='margin-top:12px'>若未貼上 s3_video cURL，下一步會先進入「補充影片來源」頁，不會再啟動無法完成的下載任務。</div>
        <div class='actions'>
          <button type='submit'>下載剪輯勾選影片</button>
          <button type='button' class='secondary' onclick="document.querySelectorAll('input[name=task_index]').forEach(x=>x.checked=true)">全選</button>
          <button type='button' class='secondary' onclick="document.querySelectorAll('input[name=task_index]').forEach(x=>x.checked=false)">取消全選</button>
        </div>
      </form>
      <p class='small'>剪輯會在背景執行；完成後會提供 ZIP。若狀態頁顯示找不到影片來源，代表 Stats Insight 沒在清單 HTML 直接暴露影片網址，需再提供「影片清單 API」的 Network cURL 才能精準批次下載。</p>
    </section>
    """
    return page("影片剪輯工作清單｜TSGscout", body)


def team_cards(kind: str, selected: str = "") -> str:
    cards = []
    for club, name in PUBLIC_TEAMS.items():
        mark, background, foreground = TEAM_BADGES[club]
        active = " selected" if club == selected else ""
        cards.append(
            f"<button type='button' class='team-card{active}' data-kind='{kind}' data-team='{club}' "
            f"aria-pressed='{'true' if active else 'false'}'>"
            f"<span class='team-mark' style='background:{background};color:{foreground}'>{mark}</span>"
            f"<span>{html.escape(name)}</span></button>"
        )
    return "".join(cards)


def recent_team_buttons(selected: str = "") -> str:
    cards = []
    for club, name in PUBLIC_TEAMS.items():
        mark, background, foreground = TEAM_BADGES[club]
        active = " selected" if club == selected else ""
        cards.append(
            f"<button type='submit' name='club' value='{club}' class='team-card recent-team-card{active}'>"
            f"<span class='team-mark' style='background:{background};color:{foreground}'>{mark}</span>"
            f"<span>{html.escape(name)}</span></button>"
        )
    return "".join(cards)


def selected_accounts(data: dict[str, str], key: str) -> list[str]:
    raw = data.get(key, "")
    return list(dict.fromkeys(
        value for value in raw.split(",") if re.fullmatch(r"\d{6,12}", value)
    ))


def starter_hitter_selection(roster: Roster, requested: list[str]) -> list[str]:
    """Keep selected current Hawks hitters; default to the official first team."""
    available = {
        player["account"]: player for player in roster.players
        if player["team"] == "AKP" and player["position"] in BATTING_POSITIONS
    }
    if requested:
        return [account for account in requested if account in available]
    return [account for account, player in available.items() if player.get("level") == "一軍"]


def roster_json(roster: Roster) -> str:
    return json.dumps(roster.players, ensure_ascii=False).replace("</", "<\\/")


def starter_options(roster: Roster, selected: str = "") -> str:
    groups = []
    for club, team_name in PUBLIC_TEAMS.items():
        players = [p for p in roster.players if p["team"] == club and p["position"] == "投手"]
        options = []
        for player in players:
            mark = " selected" if player["account"] == selected else ""
            label = f"#{player.get('number', '')} " if player.get("number") else ""
            options.append(f"<option value='{html.escape(player['account'])}'{mark}>{html.escape(label + player['name'] + '｜' + player['level'])}</option>")
        if options:
            groups.append(f"<optgroup label='{html.escape(team_name)}'>{''.join(options)}</optgroup>")
    return "<option value=''>請選擇先發投手</option>" + "".join(groups)


def results_table(results: list[dict]) -> str:
    if not results:
        return ""
    columns = ["投手", "打者", "PA", "AB", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO", "AVG", "OBP", "SLG"]
    numeric = set(columns) - {"打者", "投手"}
    header = "".join(f"<th data-sort='{'number' if col in numeric else 'text'}'>{col}<span class='sort-mark'>↕</span></th>" for col in columns)
    rows = []
    for r in results:
        values = [
            player_label(r["pitcher"], r.get("pitcher_number", "")), r["hitter"], r["PA"], r["AB"], r["H"], r["2B"], r["3B"],
            r["HR"], r["RBI"], r["BB"], r["HBP"], r["SO"], stat(r["AVG"]), stat(r["OBP"]), stat(r["SLG"]),
        ]
        rows.append("<tr>" + "".join(f"<td>{html.escape(str(value))}</td>" for value in values) + "</tr>")
    return f"<div class='tablebox'><table class='sortable-table'><thead><tr>{header}</tr></thead><tbody>{''.join(rows)}</tbody></table></div>"


def starter_matchup_table(results: list[dict]) -> str:
    columns = ["投手", "對戰選手", "打席", "打數", "被安打", "被全壘打", "四壞", "三振", "被打擊率"]
    keys = ["pitcher", "hitter", "PA", "AB", "H", "HR", "BB", "SO", "AVG"]
    rows = []
    for result in ordered_by_avg(results):
        cells = []
        for column, key in zip(columns, keys):
            value = stat(result.get(key)) if key == "AVG" else result.get(key, 0)
            if key == "AVG":
                cells.append(f"<td style='background:{avg_gradient_color(result.get('AVG'))};font-weight:800'>{html.escape(str(value))}</td>")
            else:
                cells.append(f"<td>{html.escape(str(value))}</td>")
        rows.append("<tr>" + "".join(cells) + "</tr>")
    header = "".join(f"<th data-sort='{'text' if key in {'pitcher', 'hitter'} else 'number'}'>{column}<span class='sort-mark'>↕</span></th>" for column, key in zip(columns, keys))
    return f"<div class='tablebox'><table class='sortable-table'><thead><tr>{header}</tr></thead><tbody>{''.join(rows)}</tbody></table></div>"


def hawks_table(results: list[dict]) -> str:
    columns = ["背號", "球員", "PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO", "AVG", "OBP", "SLG"]
    rows = []
    for r in results:
        cells = []
        for col in columns:
            value = stat(r.get(col)) if col in {"AVG", "OBP", "SLG"} else r.get(col, 0)
            klass = " class='hot'" if col == "AVG" and r.get("AVG") is not None and r["AVG"] >= .269 else ""
            cells.append(f"<td{klass}>{html.escape(str(value))}</td>")
        rows.append("<tr>" + "".join(cells) + "</tr>")
    header = "".join(f"<th data-sort='{'text' if c == '球員' else 'number'}'>{c}<span class='sort-mark'>↕</span></th>" for c in columns)
    return f"<div class='tablebox'><table class='sortable-table'><thead><tr>{header}</tr></thead><tbody>{''.join(rows)}</tbody></table></div>"


def pinch_hit_table(results: list[dict]) -> str:
    columns = ["球隊", "背號", "球員", "G", "PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO", "AVG", "OBP", "SLG"]
    if not results:
        return "<p class='small'>目前沒有可顯示的代打成績。</p>"
    rows = []
    for item in results:
        cells = []
        for col in columns:
            value = stat(item.get(col)) if col in {"AVG", "OBP", "SLG"} else item.get(col, "")
            klass = " class='hot'" if col == "AVG" and item.get("AVG") is not None and item["AVG"] >= .300 else ""
            cells.append(f"<td{klass}>{html.escape(str(value))}</td>")
        rows.append("<tr>" + "".join(cells) + "</tr>")
    numeric = set(columns) - {"球隊", "球員"}
    header = "".join(f"<th data-sort='{'number' if c in numeric else 'text'}'>{c}<span class='sort-mark'>↕</span></th>" for c in columns)
    return f"<div class='tablebox'><table class='sortable-table'><thead><tr>{header}</tr></thead><tbody>{''.join(rows)}</tbody></table></div>"


def hawks_pitching_table(results: list[dict]) -> str:
    columns = ["投手", "對手", "W", "L", "ERA", "被上壘率", "IP", "H", "HR", "BB"]
    if not results:
        return "<p class='small'>目前沒有可顯示的台鋼投手對五隊資料。</p>"
    rows = []
    for item in results:
        cells = []
        for col in columns:
            value = item.get(col, "")
            if col in {"ERA", "被上壘率"}:
                value = stat(value)
            cells.append(f"<td>{html.escape(str(value))}</td>")
        rows.append("<tr>" + "".join(cells) + "</tr>")
    header = "".join(f"<th data-sort='{'text' if c in {'投手', '對手', 'IP'} else 'number'}'>{c}<span class='sort-mark'>↕</span></th>" for c in columns)
    return f"<div class='tablebox'><table class='sortable-table'><thead><tr>{header}</tr></thead><tbody>{''.join(rows)}</tbody></table></div>"


def season_pitching_table(results: list[dict]) -> str:
    columns = ["背號", "投手", "G", "W", "L", "ERA", "被上壘率", "IP", "H", "HR", "BB", "HBP", "SO", "R", "ER", "用球"]
    if not results:
        return "<p class='small'>目前沒有可顯示的投手整季成績。</p>"
    rows = []
    for item in results:
        cells = []
        for col in columns:
            value = item.get(col, "")
            if col in {"ERA", "被上壘率"}:
                value = stat(value)
            cells.append(f"<td>{html.escape(str(value))}</td>")
        rows.append("<tr>" + "".join(cells) + "</tr>")
    numeric = set(columns) - {"投手", "IP"}
    header = "".join(f"<th data-sort='{'number' if c in numeric else 'text'}'>{c}<span class='sort-mark'>↕</span></th>" for c in columns)
    return f"<div class='tablebox'><table class='sortable-table'><thead><tr>{header}</tr></thead><tbody>{''.join(rows)}</tbody></table></div>"


def season_pitching_report_title(results: list[dict], fallback_team: str = "球隊", fallback_year: int | None = None, fallback_kind: str = "A") -> str:
    if results:
        team = str(results[0].get("球隊", fallback_team))
        year = fallback_year or datetime.now().year
        kind = str(results[0].get("軍別", "一軍"))
        return f"{team}{year}年{kind}例行賽投手整季成績"
    level = "一軍" if fallback_kind == "A" else "二軍"
    return f"{fallback_team}{fallback_year or datetime.now().year}年{level}例行賽投手整季成績"


def hawks_pitching_report_title(results: list[dict]) -> str:
    pitchers: list[str] = []
    for item in results:
        pitcher = normalize_text(str(item.get("投手", "")))
        if pitcher and pitcher not in pitchers:
            pitchers.append(pitcher)
    if len(pitchers) == 1:
        return f"{pitchers[0]}對戰五隊投球成績"
    if pitchers:
        return "所選投手對戰五隊投球成績"
    return "台鋼投手對戰五隊投球成績"


def team_calendar_html(
    games: list[dict], year: int, month: int, club: str,
    action: str = "/dashboard-calendar",
) -> str:
    games_by_day: dict[int, list[dict]] = {}
    for game in games:
        games_by_day.setdefault(int(game["day"]), []).append(game)
    weekday_names = ("一", "二", "三", "四", "五", "六", "日")
    headers = "".join(f"<div class='calendar-weekday'>週{name}</div>" for name in weekday_names)
    cells = []
    today = datetime.now().date()
    for week in calendar.monthcalendar(year, month):
        for day in week:
            if day == 0:
                cells.append("<div class='calendar-day empty' aria-hidden='true'></div>")
                continue
            classes = "calendar-day"
            if datetime(year, month, day).date() == today:
                classes += " today"
            cards = []
            for game in games_by_day.get(day, []):
                if game.get("postponed"):
                    cards.append("<div class='calendar-game postponed-game'><strong>延賽</strong></div>")
                    continue
                background, border, foreground = TEAM_GAME_COLORS.get(
                    str(game.get("opponent_team", "")), ("#e9f4ed", "#164b36", "#103e2c")
                )
                if game["completed"]:
                    score = (
                        f"<strong class='game-score'>{html.escape(TEAM_SHORT_NAMES.get(club, PUBLIC_TEAMS.get(club, '球隊')))} {html.escape(str(game['team_score']))}："
                        f"{html.escape(str(game['opponent_score']))} {html.escape(str(game['opponent']))}</strong>"
                    )
                else:
                    score = f"<strong>{html.escape(TEAM_SHORT_NAMES.get(club, PUBLIC_TEAMS.get(club, '球隊')))} vs {html.escape(str(game['opponent']))}</strong>"
                selected_starter = html.escape(str(game.get("team_pitcher") or "待公布"))
                cards.append(
                    f"<div class='calendar-game' "
                    f"style='background:{background};border-left-color:{border};color:{foreground}'>"
                    f"{score}<span>{html.escape(str(game['home_away']))}｜{html.escape(str(game['venue'] or '球場待定'))}</span>"
                    f"<span>{html.escape(TEAM_SHORT_NAMES.get(club, '本隊'))}先發：{selected_starter}</span></div>"
                )
            cells.append(
                f"<div class='{classes}'><span class='calendar-date'>{day}</span>"
                f"{''.join(cards) if cards else '<span class=\"calendar-off\">休兵日</span>'}</div>"
            )
    current = datetime(year, month, 1)
    previous = current - timedelta(days=1)
    following = (current + timedelta(days=32)).replace(day=1)
    previous_disabled = " disabled" if previous.year < 2024 else ""
    following_disabled = " disabled" if following.year > datetime.now().year + 2 else ""
    return (
        f"<form class='calendar-heading' method='post' action='{html.escape(action)}'>"
        f"<input type='hidden' name='club' value='{html.escape(club)}'>"
        f"<button class='calendar-arrow' type='submit' name='month' value='{previous:%Y-%m}' aria-label='上一個月'{previous_disabled}>‹</button>"
        f"<div class='calendar-title'><strong>{year} / {month:02d}</strong><span>{html.escape(PUBLIC_TEAMS.get(club, ''))}一軍例行賽｜共 {len(games)} 場</span></div>"
        f"<button class='calendar-arrow' type='submit' name='month' value='{following:%Y-%m}' aria-label='下一個月'{following_disabled}>›</button></form>"
        f"<div class='schedule-calendar'>{headers}{''.join(cells)}</div>"
    )


def game_report_html(report: dict) -> str:
    if not report:
        return ""

    def batting_table(side: int, team: str, starters: bool) -> str:
        columns = ["棒次", "球員", "守位", "AB", "R", "H", "RBI", "2B", "3B", "HR", "BB", "HBP", "SO", "AVG"]
        rows = []
        selected = [
            item for item in report.get("batting", {}).get(side, [])
            if bool(item.get("is_starter")) is starters
        ]
        for item in selected:
            ab = CPBLClient._stat_number(item.get("HitCnt"))
            hits = CPBLClient._stat_number(item.get("HittingCnt"))
            values = [
                item.get("lineup", "—") if starters else "—",
                item.get("name", ""), item.get("position", ""), ab,
                CPBLClient._stat_number(item.get("ScoreCnt")), hits,
                CPBLClient._stat_number(item.get("RunBattedINCnt")),
                CPBLClient._stat_number(item.get("TwoBaseHitCnt")),
                CPBLClient._stat_number(item.get("ThreeBaseHitCnt")),
                CPBLClient._stat_number(item.get("HomeRunCnt")),
                CPBLClient._stat_number(item.get("BasesONBallsCnt")),
                CPBLClient._stat_number(item.get("HitBYPitchCnt")),
                CPBLClient._stat_number(item.get("StrikeOutCnt")),
                f"{hits / ab:.3f}" if ab else "0.000",
            ]
            rows.append("<tr>" + "".join(f"<td>{html.escape(str(value))}</td>" for value in values) + "</tr>")
        label = "先發打線" if starters else "替補／非先發"
        body = "".join(rows) if rows else f"<tr><td colspan='{len(columns)}' class='empty-report'>尚無{label}資料</td></tr>"
        return (
            f"<div class='lineup-heading'><h4>{label}</h4><span>{len(selected)} 人</span></div>"
            f"<div class='tablebox lineup-table'><table><thead><tr>{''.join(f'<th>{col}</th>' for col in columns)}</tr></thead><tbody>{body}</tbody></table></div>"
        )

    def pitching_table(side: int, team: str) -> str:
        columns = ["投手", "IP", "PA", "用球", "好球", "H", "HR", "BB", "HBP", "SO", "R", "ER"]
        rows = []
        for item in report.get("pitching", {}).get(side, []):
            innings = CPBLClient._stat_number(item.get("InningPitchedCnt"))
            outs = CPBLClient._stat_number(item.get("InningPitchedDiv3Cnt"))
            values = [
                item.get("name", ""), f"{innings}.{outs}",
                CPBLClient._stat_number(item.get("PlateAppearances")),
                CPBLClient._stat_number(item.get("PitchCnt")),
                CPBLClient._stat_number(item.get("StrikeCnt")),
                CPBLClient._stat_number(item.get("HittingCnt")),
                CPBLClient._stat_number(item.get("HomeRunCnt")),
                CPBLClient._stat_number(item.get("BasesONBallsCnt")),
                CPBLClient._stat_number(item.get("HitBYPitchCnt")),
                CPBLClient._stat_number(item.get("StrikeOutCnt")),
                CPBLClient._stat_number(item.get("RunCnt")),
                CPBLClient._stat_number(item.get("EarnedRunCnt")),
            ]
            rows.append("<tr>" + "".join(f"<td>{html.escape(str(value))}</td>" for value in values) + "</tr>")
        body = "".join(rows) if rows else f"<tr><td colspan='{len(columns)}' class='empty-report'>尚無投手資料</td></tr>"
        return f"<h3>{html.escape(team)}｜投手成績</h3><div class='tablebox'><table><thead><tr>{''.join(f'<th>{col}</th>' for col in columns)}</tr></thead><tbody>{body}</tbody></table></div>"

    visiting = str(report.get("visiting", "客隊"))
    home = str(report.get("home", "主隊"))
    completed = int(report.get("status", 0)) == 3
    visiting_palette = TEAM_GAME_COLORS.get(str(report.get("visiting_code", "")), ("#e8f3ed", "#164b36", "#164b36"))
    home_palette = TEAM_GAME_COLORS.get(str(report.get("home_code", "")), ("#e8f3ed", "#164b36", "#164b36"))
    score_middle = (
        f"<strong>{int(report.get('visiting_score', 0))}：{int(report.get('home_score', 0))}</strong><span>比賽結束</span>"
        if completed else "<strong>VS.</strong><span>比賽尚未結束</span>"
    )
    return f"""
    <section class='game-report' id='game-report'>
      <div class='scoreboard'>
        <div class='score-team'><span>客隊</span><strong>{html.escape(visiting)}</strong><small>先發：{html.escape(str(report.get('visiting_pitcher') or '待公布'))}</small></div>
        <div class='score-main'>{score_middle}<small>{html.escape(str(report.get('date') or ''))}｜{html.escape(str(report.get('venue') or '球場待定'))}</small></div>
        <div class='score-team'><span>主隊</span><strong>{html.escape(home)}</strong><small>先發：{html.escape(str(report.get('home_pitcher') or '待公布'))}</small></div>
      </div>
      <div class='rhe-board' aria-label='比賽得分安打失誤'>
        <div class='rhe-head team-col'>球隊</div><div class='rhe-head'>R</div><div class='rhe-head'>H</div><div class='rhe-head'>E</div>
        <div class='rhe-team' style='--team-accent:{visiting_palette[1]};--team-soft:{visiting_palette[0]}'><span></span>{html.escape(visiting)}</div><strong>{int(report.get('visiting_score', 0))}</strong><strong>{int(report.get('visiting_hits', 0))}</strong><strong>{int(report.get('visiting_errors', 0))}</strong>
        <div class='rhe-team' style='--team-accent:{home_palette[1]};--team-soft:{home_palette[0]}'><span></span>{html.escape(home)}</div><strong>{int(report.get('home_score', 0))}</strong><strong>{int(report.get('home_hits', 0))}</strong><strong>{int(report.get('home_errors', 0))}</strong>
      </div>
      <section class='team-box-section'><h3>{html.escape(visiting)}｜打擊成績</h3>{batting_table(1, visiting, True)}{batting_table(1, visiting, False)}{pitching_table(1, visiting)}</section>
      <section class='team-box-section'><h3>{html.escape(home)}｜打擊成績</h3>{batting_table(2, home, True)}{batting_table(2, home, False)}{pitching_table(2, home)}</section>
    </section>"""


def dashboard_html(
    data: dict, calendar_games: list[dict] | None = None,
    calendar_year: int | None = None, calendar_month: int | None = None,
    club: str = "",
) -> str:
    if not data:
        return "<div class='dashboard-empty'><strong>選擇球隊後產生戰情中心</strong><span>資料只在主動查詢時載入，不影響其他功能速度。</span></div>"
    against_rows = []
    for item in data.get("against_hawks", []):
        against_rows.append(
            f"<tr><td><strong>{html.escape(str(item['球員']))}</strong></td>"
            f"<td>{int(item.get('G', 0))}</td><td>{int(item['PA'])}</td><td>{int(item['AB'])}</td><td>{int(item['H'])}</td>"
            f"<td>{int(item['HR'])}</td><td>{int(item['SO'])}</td>"
            f"<td>{stat(item.get('AVG'))}</td><td>{stat(item.get('OBP'))}</td><td>{stat(item.get('SLG'))}</td></tr>"
        )
    against_note = str(data.get("against_hawks_note") or "")
    if against_rows:
        against_table = "".join(against_rows)
    else:
        message = against_note or "目前沒有可用的對戰台鋼打擊資料。"
        against_table = f"<tr><td colspan='10' class='empty-report'>{html.escape(message)}</td></tr>"

    batter_rows = []
    for item in data.get("batters", []):
        label = str(item["狀態"])
        batter_rows.append(
            f"<tr><td><strong>{html.escape(str(item['球員']))}</strong></td><td>{int(item['G'])}</td><td>{int(item['PA'])}</td>"
            f"<td>{int(item['AB'])}</td><td>{int(item['H'])}</td><td>{int(item['HR'])}</td><td>{int(item['RBI'])}</td>"
            f"<td>{stat(item.get('AVG'))}</td><td>{stat(item.get('OBP'))}</td><td>{stat(item.get('SLG'))}</td>"
            f"<td><span class='form-tag form-{html.escape(label)}'>{html.escape(label)}</span></td></tr>"
        )
    batting_range_label = str(data.get("batting_range") or "自訂區間")
    batter_table = "".join(batter_rows) or f"<tr><td colspan='11' class='empty-report'>{html.escape(batting_range_label)} 沒有可用的完成賽事打擊資料。</td></tr>"

    role_rows = []
    for item in data.get("pitcher_role_splits", []):
        role_rows.append(
            f"<tr><td><strong>{html.escape(str(item.get('分類', '')))}</strong></td>"
            f"<td>{int(item.get('G', 0))}</td><td>{int(item.get('PA', 0))}</td><td>{int(item.get('AB', 0))}</td>"
            f"<td>{int(item.get('H', 0))}</td><td>{int(item.get('2B', 0))}</td><td>{int(item.get('3B', 0))}</td>"
            f"<td>{int(item.get('HR', 0))}</td><td>{int(item.get('BB', 0))}</td><td>{int(item.get('HBP', 0))}</td>"
            f"<td>{int(item.get('SO', 0))}</td><td>{stat(item.get('AVG'))}</td><td>{stat(item.get('OBP'))}</td><td>{stat(item.get('SLG'))}</td></tr>"
        )
    role_table = "".join(role_rows) or "<tr><td colspan='14' class='empty-report'>目前沒有可用的投手類型打擊資料。</td></tr>"
    role_game_rows = []
    for item in data.get("pitcher_role_games", []):
        role_game_rows.append(
            f"<tr><td>{html.escape(str(item.get('日期', '')))}</td><td>{html.escape(str(item.get('場次', '')))}</td>"
            f"<td>{html.escape(str(item.get('對方先發', '')))}</td><td><strong>{html.escape(str(item.get('分類', '')))}</strong></td>"
            f"<td>{html.escape(str(item.get('來源', 'CPBL')))}</td></tr>"
        )
    role_game_table = "".join(role_game_rows) or "<tr><td colspan='5' class='empty-report'>目前沒有先發分類明細。</td></tr>"

    bullpen_dates = data.get("bullpen_dates", [])
    bullpen_headers = "".join(
        f"<th class='bullpen-date'>{html.escape(str(item['label']))}</th>"
        for item in bullpen_dates
    )
    bullpen_rows = []
    for item in data.get("bullpen", []):
        availability = str(item["可用性"])
        daily = item.get("每日用球", {})
        daily_cells = "".join(
            (
                f"<td class='bullpen-day pitched'><strong>{int(daily[date['key']])}</strong><small>球</small></td>"
                if daily.get(date["key"]) is not None
                else "<td class='bullpen-day empty'>—</td>"
            )
            for date in bullpen_dates
        )
        bullpen_rows.append(
            f"<tr><td>{html.escape(str(item['背號']))}</td><td><strong>{html.escape(str(item['球員']))}</strong></td>"
            f"{daily_cells}<td><span class='availability availability-{html.escape(availability)}'>{html.escape(availability)}</span></td></tr>"
        )
    bullpen_table = "".join(bullpen_rows) or f"<tr><td colspan='{len(bullpen_dates) + 3}' class='empty-report'>目前沒有可用牛棚名單。</td></tr>"

    quality = data.get("quality", {})
    quality_cards = "".join(
        f"<div class='quality-item'><span>{html.escape(str(key))}</span><strong>{html.escape(str(value))}</strong></div>"
        for key, value in quality.items()
    )
    calendar_section = ""
    if club in PUBLIC_TEAMS and calendar_year and calendar_month is not None:
        calendar_section = (
            "<section class='dashboard-section wide'><div class='section-title'><div>"
            "<span class='eyebrow'>SCHEDULE</span><h3>球隊賽程行事曆</h3></div>"
            "<span class='small'>僅顯示所選球隊先發投手</span></div>"
            + team_calendar_html(calendar_games or [], calendar_year, calendar_month, club)
            + "<p class='calendar-source small'>資料來源：中華職棒官方賽程；月份切換會保留目前球隊。</p></section>"
        )
    return f"""
    <div class='dashboard-grid'>
      {calendar_section}
      <section class='dashboard-section wide'><div class='section-title'><div><span class='eyebrow'>VS TSG</span><h3>{html.escape(PUBLIC_TEAMS.get(club, '所選球隊'))}今年對戰台鋼打擊成績</h3></div><span class='small'>目前一軍野手；只統計今年一軍例行賽對台鋼雄鷹的實際出賽</span></div>
        <div class='tablebox'><table><thead><tr><th>球員</th><th>G</th><th>PA</th><th>AB</th><th>H</th><th>HR</th><th>SO</th><th>AVG</th><th>OBP</th><th>SLG</th></tr></thead><tbody>{against_table}</tbody></table></div>
      </section>
      <section class='dashboard-section wide'><div class='section-title'><div><span class='eyebrow'>PLAYER FORM</span><h3>球員狀態儀表板｜{html.escape(batting_range_label)}</h3></div><span class='small'>依上方自訂日期區間統計目前一軍打者</span></div>
        <div class='tablebox'><table><thead><tr><th>球員</th><th>G</th><th>PA</th><th>AB</th><th>H</th><th>HR</th><th>RBI</th><th>AVG</th><th>OBP</th><th>SLG</th><th>狀態</th></tr></thead><tbody>{batter_table}</tbody></table></div>
      </section>
      <section class='dashboard-section wide'><div class='section-title'><div><span class='eyebrow'>PITCHER TYPE</span><h3>{html.escape(PUBLIC_TEAMS.get(club, '所選球隊'))}打對方投手類型｜{html.escape(batting_range_label)}</h3></div><span class='small'>統計所選球隊面對「對方投手」的結果：先發投手優先讀取 CPBL 先發欄位；本土牛棚不含洋投後援。</span></div>
        <div class='tablebox'><table><thead><tr><th>投手類型</th><th>G</th><th>PA</th><th>AB</th><th>H</th><th>2B</th><th>3B</th><th>HR</th><th>BB</th><th>HBP</th><th>SO</th><th>AVG</th><th>OBP</th><th>SLG</th></tr></thead><tbody>{role_table}</tbody></table></div>
        <details class='quality-box' style='margin-top:12px'><summary>查看先發投手分類明細</summary><div class='tablebox compact'><table><thead><tr><th>日期</th><th>場次</th><th>對方先發</th><th>分類</th><th>來源</th></tr></thead><tbody>{role_game_table}</tbody></table></div></details>
      </section>
      <section class='dashboard-section wide'><div class='section-title'><div><span class='eyebrow'>BULLPEN</span><h3>牛棚可用性｜近 7 天</h3></div><span class='small'>依登板密度與用球數判斷</span></div>
        <div class='tablebox bullpen-grid'><table><thead><tr><th>背號</th><th>投手</th>{bullpen_headers}<th>狀態</th></tr></thead><tbody>{bullpen_table}</tbody></table></div>
      </section>
      <section class='dashboard-section wide'><div class='section-title'><div><span class='eyebrow'>DATA HEALTH</span><h3>資料品質提示</h3></div></div><div class='quality-grid'>{quality_cards}</div></section>
    </div>"""


def pregame_preview_html(preview: dict, year_start: str, year_end: str) -> str:
    return ""


def pregame_result_html(report: dict, active_class: str = "") -> str:
    return ""


def trackman_iso_utc(date_text: str, end: bool = False) -> str:
    date = datetime.strptime(date_text, "%Y-%m-%d")
    if end:
        date = date.replace(hour=23, minute=59, second=59, microsecond=999000)
    return date.strftime("%Y-%m-%dT%H:%M:%S.%f")[:-3] + "Z"


def deep_get(data: object, path: str, default: object = "") -> object:
    value = data
    for part in path.split("."):
        if isinstance(value, dict) and part in value:
            value = value[part]
        else:
            return default
    return value


def safe_float(value: object) -> float | None:
    try:
        if value in {"", None, "—"}:
            return None
        return float(value)
    except (TypeError, ValueError):
        return None


def trackman_numeric_path(data: object, paths: tuple[str, ...]) -> float | None:
    for path in paths:
        value = safe_float(deep_get(data, path, None))
        if value is not None:
            return value
    return None


def trackman_movement_value(ball: dict, axis: str) -> float | None:
    """Read TrackMan movement from the most stable known field names.

    TrackMan payloads differ by source/version. The official Excel export used
    by the staff labels the chart axes as horizontal movement and vertical
    movement. Keep induced vertical break separate so the UI does not confuse
    the two.
    """
    if axis == "hb":
        paths = (
            "pitch.movement.horizontalBreak",
            "pitch.movement.horzBreak",
            "pitch.movement.horizontalMovement",
            "pitch.movement.horzMovement",
            "movement.horizontalBreak",
            "movement.horzBreak",
            "movement.horizontalMovement",
            "movement.horzMovement",
        )
    elif axis == "vb":
        paths = (
            "pitch.movement.verticalBreak",
            "pitch.movement.vertBreak",
            "pitch.movement.verticalMovement",
            "pitch.movement.vertMovement",
            "movement.verticalBreak",
            "movement.vertBreak",
            "movement.verticalMovement",
            "movement.vertMovement",
        )
    elif axis == "ivb":
        paths = (
            "pitch.movement.inducedVerticalBreak",
            "pitch.movement.inducedVertBreak",
            "pitch.movement.ivb",
            "movement.inducedVerticalBreak",
            "movement.inducedVertBreak",
            "movement.ivb",
        )
    else:
        return None
    return trackman_numeric_path(ball, paths)


def trackman_ball_row(ball: dict) -> dict:
    hb = trackman_movement_value(ball, "hb")
    vb = trackman_movement_value(ball, "vb")
    ivb = trackman_movement_value(ball, "ivb")
    return {
        "時間": deep_get(ball, "trackStartTime", ""),
        "PlayId": deep_get(ball, "playId", ""),
        "TrackId": deep_get(ball, "trackId", ""),
        "類型": deep_get(ball, "kind", ""),
        "球速": safe_float(deep_get(ball, "pitch.release.relSpeed", None)),
        "轉速": safe_float(deep_get(ball, "pitch.release.spinRate", None)),
        "延伸": safe_float(deep_get(ball, "pitch.release.extension", None)),
        "出手高度": safe_float(deep_get(ball, "pitch.release.relHeight", None)),
        "出手側向": safe_float(deep_get(ball, "pitch.release.relSide", None)),
        "垂直角": safe_float(deep_get(ball, "pitch.release.vertRelAngle", None)),
        "水平角": safe_float(deep_get(ball, "pitch.release.horzRelAngle", None)),
        "水平位移": hb,
        "垂直位移": vb,
        "誘導垂直位移": ivb,
        "旋轉軸": safe_float(deep_get(ball, "pitch.movement.spinAxis", None)),
        "傾斜": deep_get(ball, "pitch.movement.tilt", ""),
        "信心": deep_get(ball, "pitch.release.confidence", deep_get(ball, "pitch.movement.confidence", "")),
    }


def trackman_session_label(session: dict) -> str:
    date = str(session.get("gameDateLocal") or session.get("gameDateUtc") or "")
    venue = deep_get(session, "location.venue.name", "")
    tag = session.get("tagSet", "")
    session_type = session.get("sessionType", "")
    return "｜".join(str(item) for item in (date, session_type, tag, venue) if item)


def trackman_sessions_table(sessions: list[dict], selected: str = "") -> str:
    if not sessions:
        return "<p class='small'>尚未查詢 TrackMan 比賽 session。</p>"
    rows = []
    for item in sessions:
        session_id = str(item.get("sessionId", ""))
        checked = " checked" if session_id == selected else ""
        rows.append(
            "<tr>"
            f"<td><input type='radio' name='session_id' value='{html.escape(session_id)}'{checked} required></td>"
            f"<td>{html.escape(str(item.get('gameDateLocal') or item.get('gameDateUtc') or ''))}</td>"
            f"<td>{html.escape(str(item.get('sessionType', '')))}</td>"
            f"<td>{html.escape(str(item.get('tagSet', '')))}</td>"
            f"<td>{html.escape(str(deep_get(item, 'location.venue.name', '')))}</td>"
            f"<td><code>{html.escape(session_id)}</code></td>"
            "</tr>"
        )
    return (
        "<div class='tablebox'><table><thead><tr><th>選</th><th>日期</th><th>類型</th><th>Tag</th><th>場地</th><th>SessionId</th></tr></thead>"
        f"<tbody>{''.join(rows)}</tbody></table></div>"
    )


def trackman_short_date(date_text: str) -> str:
    try:
        date = datetime.strptime(date_text, "%Y-%m-%d")
        return f"{date.month}/{date.day}"
    except ValueError:
        return html.escape(date_text)


def trackman_session_cards(sessions: list[dict], selected: str = "") -> str:
    if not sessions:
        return "<div class='tm-session-empty'>該日期尚未查到 TrackMan Game session</div>"
    cards = []
    for index, item in enumerate(sessions, 1):
        session_id = str(item.get("sessionId", ""))
        checked = " checked" if session_id == selected or (not selected and index == 1) else ""
        date = str(item.get("gameDateLocal") or item.get("gameDateUtc") or "")
        session_type = str(item.get("sessionType", ""))
        tag = str(item.get("tagSet", ""))
        venue = str(deep_get(item, "location.venue.name", ""))
        label = "｜".join(part for part in (session_type, tag) if part)
        cards.append(
            "<label class='tm-session-card'>"
            f"<input type='radio' name='session_id' value='{html.escape(session_id)}'{checked} required>"
            f"<strong>{html.escape(tag or session_type or f'Game {index}')}</strong>"
            f"<span>{html.escape(date)}</span>"
            f"<span>{html.escape(label or 'Game Session')}</span>"
            f"<span>{html.escape(venue)}</span>"
            "</label>"
        )
    return f"<div class='tm-session-strip'>{''.join(cards)}</div>"


def trackman_balls_table(report: dict) -> str:
    balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
    plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
    play_map = trackman_play_map(plays)
    if not balls:
        return "<p class='small'>尚未載入逐球資料。</p>"
    rows = []
    for index, ball in enumerate(balls[:200], 1):
        row = trackman_ball_row(ball)
        play = trackman_linked_play_at(ball, play_map, plays, index - 1, len(balls))
        pitcher = trackman_pitcher_name(ball, play)
        batter = trackman_batter_name(ball, play)
        pitch_type = trackman_pitch_type(ball, play)
        rows.append(
            "<tr>"
            f"<td>{index}</td><td>{html.escape(pitcher)}</td><td>{html.escape(batter)}</td><td>{html.escape(pitch_type)}</td>"
            f"<td>{html.escape(str(row['時間']))}</td><td>{html.escape(str(row['類型']))}</td>"
            f"<td>{fmt_kmh(row['球速'])}</td>"
            f"<td>{fmt_integer(row['轉速'])}</td>"
            f"<td>{fmt_number(row['延伸'], 1)}</td>"
            f"<td>{fmt_number(row['水平位移'], 1)}</td>"
            f"<td>{fmt_number(row['垂直位移'], 1)}</td>"
            f"<td>{html.escape(str(row['傾斜']))}</td>"
            "</tr>"
        )
    note = f"<p class='small'>共 {len(balls)} 球；網頁先顯示前 200 球，Excel 會完整輸出。</p>"
    return (
        note + "<div class='tablebox'><table class='sortable-table'><thead><tr>"
        "<th data-sort='number'>#<span class='sort-mark'>↕</span></th><th data-sort='text'>投手<span class='sort-mark'>↕</span></th>"
        "<th data-sort='text'>打者<span class='sort-mark'>↕</span></th><th data-sort='text'>球種<span class='sort-mark'>↕</span></th>"
        "<th data-sort='text'>時間<span class='sort-mark'>↕</span></th>"
        "<th data-sort='text'>類型<span class='sort-mark'>↕</span></th><th data-sort='number'>球速 KM/H<span class='sort-mark'>↕</span></th>"
        "<th data-sort='number'>轉速<span class='sort-mark'>↕</span></th><th data-sort='number'>延伸<span class='sort-mark'>↕</span></th>"
        "<th data-sort='number'>水平位移<span class='sort-mark'>↕</span></th><th data-sort='number'>垂直位移<span class='sort-mark'>↕</span></th><th>傾斜</th>"
        f"</tr></thead><tbody>{''.join(rows)}</tbody></table></div>"
    )


def trackman_object_text(data: object) -> str:
    values: list[str] = []
    def walk(value: object) -> None:
        if isinstance(value, dict):
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)
        elif isinstance(value, (str, int, float)):
            text = normalize_text(str(value))
            if text:
                values.append(text)
    walk(data)
    return " ".join(values)


def trackman_field_paths(data: object, limit: int = 120) -> list[str]:
    paths: list[str] = []

    def walk(value: object, path: str = "", depth: int = 0) -> None:
        if len(paths) >= limit or depth > 4:
            return
        if isinstance(value, dict):
            for key, child in value.items():
                next_path = f"{path}.{key}" if path else str(key)
                key_l = str(key).lower()
                if any(token in key_l for token in ("pitcher", "pitching", "thrower", "batter", "hitter", "batting", "play", "track", "pitch", "ball", "name")):
                    paths.append(next_path)
                walk(child, next_path, depth + 1)
        elif isinstance(value, list):
            for index, child in enumerate(value[:2]):
                walk(child, f"{path}[{index}]", depth + 1)

    walk(data)
    unique: list[str] = []
    seen: set[str] = set()
    for item in paths:
        if item not in seen:
            seen.add(item)
            unique.append(item)
    return unique[:limit]


def trackman_compact_text(value: object) -> str:
    return re.sub(r"[^a-z0-9\u4e00-\u9fff]+", "", normalize_player_name(str(value)).lower())


def trackman_clean_person_name(value: object) -> str:
    text = normalize_text(str(value))
    if not text or text.lower() in {"none", "null", "pitch", "ball"}:
        return ""
    if re.fullmatch(r"\d+(\.\d+)?", text):
        return ""
    if re.fullmatch(r"[0-9a-fA-F-]{24,40}", text):
        return ""
    if len(text) > 80:
        return ""
    return text


def trackman_person_name_from_object(data: object) -> str:
    if isinstance(data, dict):
        lower_map = {str(key).lower(): value for key, value in data.items()}
        for key in ("fullname", "displayname", "playername", "name", "shortname"):
            if key in lower_map:
                clean = trackman_clean_person_name(lower_map.get(key, ""))
                if clean:
                    return clean
        first = trackman_clean_person_name(lower_map.get("firstname", ""))
        last = trackman_clean_person_name(lower_map.get("lastname", ""))
        if first and last:
            return f"{first} {last}"
        for child in data.values():
            clean = trackman_person_name_from_object(child)
            if clean:
                return clean
    elif isinstance(data, list):
        for child in data:
            clean = trackman_person_name_from_object(child)
            if clean:
                return clean
    elif isinstance(data, str):
        return trackman_clean_person_name(data)
    return ""


def trackman_team_name_from_object(data: object, allow_name: bool = False) -> str:
    if isinstance(data, dict):
        lower_map = {str(key).lower().replace("_", ""): value for key, value in data.items()}
        direct_keys = ("teamname", "clubname", "organizationname")
        if allow_name:
            direct_keys = direct_keys + ("displayname", "shortname", "name")
        for key in direct_keys:
            clean = trackman_clean_person_name(lower_map.get(key, ""))
            if "_" in clean:
                clean = ""
            if clean:
                return clean
        for key, value in data.items():
            key_l = str(key).lower().replace("_", "")
            if any(token in key_l for token in ("team", "club", "organization")):
                clean = trackman_team_name_from_object(value, True)
                if "_" in clean:
                    clean = ""
                if clean:
                    return clean
                if isinstance(value, str):
                    clean = trackman_clean_person_name(value)
                    if "_" in clean:
                        clean = ""
                    if clean:
                        return clean
    elif isinstance(data, str):
        clean = trackman_clean_person_name(data)
        return "" if "_" in clean else clean
    return ""


def trackman_role_name(data: object, role_words: tuple[str, ...]) -> str:
    if isinstance(data, dict):
        for key, value in data.items():
            key_l = str(key).lower()
            if any(word in key_l for word in role_words) and not any(
                skip in key_l for skip in ("id", "uid", "uuid", "team", "club", "organization", "throws", "hand", "side")
            ):
                clean = trackman_person_name_from_object(value)
                if clean:
                    return clean
                if isinstance(value, str):
                    clean = trackman_clean_person_name(value)
                    if clean:
                        return clean
            clean = trackman_role_name(value, role_words)
            if clean:
                return clean
    elif isinstance(data, list):
        for child in data:
            clean = trackman_role_name(child, role_words)
            if clean:
                return clean
    return ""


def trackman_role_team(data: object, role_words: tuple[str, ...]) -> str:
    if isinstance(data, dict):
        for key, value in data.items():
            key_l = str(key).lower()
            if any(word in key_l for word in role_words):
                team = trackman_team_name_from_object(value)
                if team:
                    return team
            team = trackman_role_team(value, role_words)
            if team:
                return team
    elif isinstance(data, list):
        for child in data:
            team = trackman_role_team(child, role_words)
            if team:
                return team
    return ""


def trackman_pitcher_name(ball: dict, play: dict | None = None) -> str:
    for source in (play or {}, ball):
        clean = trackman_role_name(source, ("pitcher", "pitching", "thrower", "throwing"))
        if clean:
            return clean
    return "未辨識投手"


def trackman_pitcher_team(ball: dict, play: dict | None = None) -> str:
    for source in (play or {}, ball):
        team = trackman_role_team(source, ("pitcher", "pitching", "thrower", "throwing"))
        if team:
            return team
    return ""


def trackman_batter_team(ball: dict, play: dict | None = None) -> str:
    for source in (play or {}, ball):
        team = trackman_role_team(source, ("batter", "hitter", "batting"))
        if team:
            return team
    return ""


TRACKMAN_TEAM_CODE_LABELS = {
    "FUB": "富邦悍將",
    "GUA": "統一7-ELEVEn獅",
    "UNI": "統一7-ELEVEn獅",
    "UL": "統一7-ELEVEn獅",
    "BRO": "中信兄弟",
    "CTB": "中信兄弟",
    "TSG": "台鋼雄鷹",
    "HAWKS": "台鋼雄鷹",
    "RKM": "樂天桃猿",
    "MON": "樂天桃猿",
    "DRG": "味全龍",
    "WDR": "味全龍",
}


def trackman_team_label(code: str) -> str:
    clean = normalize_text(code).strip()
    return TRACKMAN_TEAM_CODE_LABELS.get(clean.upper(), clean)


def trackman_session_team_codes(session: dict) -> list[str]:
    candidates = [
        session.get("tagSet", ""),
        session.get("externalSessionId", ""),
        deep_get(session, "location.field.shortName", ""),
    ]
    for value in candidates:
        text = normalize_text(str(value))
        if "_" in text:
            parts = [part.strip() for part in text.split("_") if part.strip()]
            if len(parts) >= 2:
                return parts[:2]
    return []


def trackman_pitcher_team_for_item(ball: dict, play: dict | None, session_teams: list[str]) -> str:
    team = trackman_pitcher_team(ball, play)
    if team:
        return trackman_team_label(team)
    batter_team = trackman_batter_team(ball, play)
    if batter_team and len(session_teams) == 2:
        batter_key = normalize_text(batter_team).upper()
        for code in session_teams:
            label = trackman_team_label(code)
            if batter_key in {normalize_text(code).upper(), normalize_text(label).upper()}:
                other = session_teams[1] if code == session_teams[0] else session_teams[0]
                return trackman_team_label(other)
    half = trackman_inning_half(play or ball)
    if half and len(session_teams) == 2:
        # tagSet is normally Away_Home. Top inning: home team pitches.
        return trackman_team_label(session_teams[1] if half == "top" else session_teams[0])
    return ""


def trackman_inning_half(data: object) -> str:
    value = ""
    for path in ("gameState.inningHalf", "gameState.halfInning", "gameState.topBottom", "gameState.isTopInning"):
        value = deep_get(data, path, "")
        if value not in {"", None}:
            break
    if value in {"", None}:
        value = trackman_first_value(data, (
            "inningHalf", "halfInning", "inningSide", "topBottom", "topOrBottom", "isTopInning",
        ))
    text = normalize_text(str(value)).lower()
    if text in {"true", "1", "top", "topinning", "upper", "上", "上半", "表"}:
        return "top"
    if text in {"false", "0", "bottom", "bottominning", "lower", "下", "下半", "裏", "里"}:
        return "bottom"
    if "top" in text or "上" in text:
        return "top"
    if "bottom" in text or "下" in text:
        return "bottom"
    return ""


def trackman_batter_name(ball: dict, play: dict | None = None) -> str:
    for source in (play or {}, ball):
        clean = trackman_role_name(source, ("batter", "hitter", "batting"))
        if clean:
            return clean
    return "未辨識打者"


def trackman_play_id(data: object) -> str:
    value = trackman_first_value(data, ("playId", "playID", "PlayId", "PlayID", "id", "Id", "ID"))
    return normalize_text(str(value))


def trackman_candidate_ids(data: object) -> list[str]:
    """Collect IDs that can safely link TrackMan balls to play rows.

    TrackMan exports are not fully consistent across Game / Adhoc sessions:
    some payloads use playId, some trackId, and some keep the useful value in a
    nested pitchId.  Player IDs are intentionally ignored to avoid linking every
    pitch from the same player to one unrelated play row.
    """
    output: list[str] = []

    def add(value: object) -> None:
        if isinstance(value, (dict, list)):
            return
        text = normalize_text(str(value))
        if not text or text.lower() in {"none", "null", "0"} or len(text) > 96:
            return
        output.append(text)

    blocked_context = ("session", "player", "pitcher", "batter", "hitter", "team", "field", "venue", "organization", "club")

    def walk(value: object, depth: int = 0, context: tuple[str, ...] = ()) -> None:
        if depth > 4:
            return
        if isinstance(value, dict):
            for key, child in value.items():
                key_l = str(key).lower().replace("_", "")
                child_context = context + (key_l,)
                parent_is_player_context = any(
                    any(blocked in part for blocked in blocked_context)
                    for part in context
                )
                is_link_id = key_l in {"id", "playid", "trackid", "pitchid", "ballid"} or any(
                    token in key_l for token in ("playid", "trackid", "pitchid", "ballid")
                )
                key_is_session_or_player = any(token in key_l for token in blocked_context)
                if is_link_id and not key_is_session_or_player and not parent_is_player_context:
                    add(child)
                walk(child, depth + 1, child_context)
        elif isinstance(value, list):
            for child in value:
                walk(child, depth + 1, context)

    walk(data)
    unique: list[str] = []
    seen: set[str] = set()
    for item in output:
        if item not in seen:
            seen.add(item)
            unique.append(item)
    return unique


def trackman_play_map(plays: list[dict]) -> dict[str, dict]:
    mapping: dict[str, dict] = {}
    for play in plays:
        for key in trackman_candidate_ids(play) or [trackman_play_id(play)]:
            if key:
                mapping.setdefault(key, play)
    return mapping


def trackman_linked_play(ball: dict, play_map: dict[str, dict]) -> dict:
    for key in trackman_candidate_ids(ball) or [trackman_play_id(ball)]:
        play = play_map.get(key)
        if play:
            return play
    return {}


def trackman_linked_play_at(ball: dict, play_map: dict[str, dict], plays: list[dict], index: int, balls_count: int | None = None) -> dict:
    linked = trackman_linked_play(ball, play_map)
    if linked:
        return linked
    # Some TrackMan exports keep balls and plays as parallel arrays without a
    # shared key.  Use row order only when both arrays are truly parallel.  In
    # Game exports, balls are often pitch-level and plays are PA/event-level;
    # applying row-order there incorrectly inflates one pitcher's pitch count.
    if len(plays) == 1:
        return plays[0]
    if balls_count is not None and plays and len(plays) == balls_count and index < len(plays):
        return plays[index]
    return {}


TRACKMAN_EXACT_ID_KEYS = {"pitchuid", "pitchid", "trackid", "ballid"}


def trackman_exact_pitch_ids(data: object) -> list[str]:
    """IDs that are safe enough to link one TrackMan ball to one play.

    Do not include playId/playID here.  In multiple exports playId is PA/event
    scoped, so using it as a pitch key can assign many balls to the same play
    and inflate a pitcher's count.
    """
    output: list[str] = []

    def add(value: object) -> None:
        if isinstance(value, (dict, list)):
            return
        text = normalize_text(str(value))
        if text and text.lower() not in {"none", "null", "0"} and len(text) <= 96:
            output.append(text)

    def walk(value: object, depth: int = 0) -> None:
        if depth > 5:
            return
        if isinstance(value, dict):
            for key, child in value.items():
                key_l = str(key).lower().replace("_", "")
                if key_l in TRACKMAN_EXACT_ID_KEYS or any(token in key_l for token in TRACKMAN_EXACT_ID_KEYS):
                    add(child)
                walk(child, depth + 1)
        elif isinstance(value, list):
            for child in value:
                walk(child, depth + 1)

    walk(data)
    unique: list[str] = []
    seen: set[str] = set()
    for item in output:
        if item not in seen:
            seen.add(item)
            unique.append(item)
    return unique


def trackman_exact_ball_map(balls: list[dict]) -> dict[str, dict]:
    mapping: dict[str, dict] = {}
    collisions: set[str] = set()
    for ball in balls:
        for key in trackman_exact_pitch_ids(ball):
            if key in mapping and mapping[key] is not ball:
                collisions.add(key)
            else:
                mapping[key] = ball
    for key in collisions:
        mapping.pop(key, None)
    return mapping


def trackman_linked_ball_for_play(play: dict, exact_ball_map: dict[str, dict]) -> dict:
    for key in trackman_exact_pitch_ids(play):
        ball = exact_ball_map.get(key)
        if ball:
            return ball
    return {}


def trackman_ball_matches_play_exact(ball: dict, play: dict) -> bool:
    if not ball or not play or ball is play:
        return False
    return bool(set(trackman_exact_pitch_ids(ball)) & set(trackman_exact_pitch_ids(play)))


def trackman_has_pitch_measurements(ball: dict) -> bool:
    if not isinstance(ball, dict):
        return False
    row = trackman_ball_row(ball)
    return any(
        safe_float(row.get(key)) is not None
        for key in ("球速", "轉速", "延伸", "水平位移", "垂直位移")
    )


def trackman_playid_pitch_items(report: dict) -> list[tuple[dict, dict]]:
    balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
    plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
    play_by_id: dict[str, dict] = {}
    for play in plays:
        play_id = trackman_play_id(play)
        if play_id:
            play_by_id.setdefault(play_id, play)
    items: list[tuple[dict, dict]] = []
    for ball in balls:
        if not trackman_has_pitch_measurements(ball):
            continue
        play = play_by_id.get(trackman_play_id(ball), {})
        if not play:
            continue
        pitcher = trackman_pitcher_name({}, play)
        if pitcher != "未辨識投手":
            items.append((ball, play))
    return items


def trackman_play_pitch_items(report: dict) -> tuple[list[tuple[dict, dict]], int, int]:
    balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
    plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
    exact_ball_map = trackman_exact_ball_map(balls)
    items: list[tuple[dict, dict]] = []
    linked = 0
    unresolved = 0
    for index, play in enumerate(plays):
        pitcher = trackman_pitcher_name({}, play)
        if pitcher == "未辨識投手":
            unresolved += 1
            continue
        ball = trackman_linked_ball_for_play(play, exact_ball_map)
        if ball:
            linked += 1
        # Preserve pitch count from plays, but only use exact ball links for
        # tracking metrics.  Row-order fallback can assign another pitcher's
        # movement to the current pitcher when a session has missing balls.
        items.append((ball or play, play))
    return items, linked, unresolved


def trackman_first_value(data: object, keys: tuple[str, ...]) -> object:
    if isinstance(data, dict):
        lower_map = {str(key).lower(): value for key, value in data.items()}
        for key in keys:
            if key in data and data[key] not in {"", None}:
                return data[key]
            value = lower_map.get(str(key).lower())
            if value not in {"", None}:
                return value
        for child in data.values():
            found = trackman_first_value(child, keys)
            if found not in {"", None}:
                return found
    elif isinstance(data, list):
        for child in data:
            found = trackman_first_value(child, keys)
            if found not in {"", None}:
                return found
    return ""


def trackman_pitch_type(ball: dict, play: dict | None = None) -> str:
    keys = (
        "pitchType", "taggedPitchType", "autoPitchType", "pitchName", "pitchClassification",
        "classification", "pitchClass", "pitchGroup", "pitchCode", "pitchTypeName", "type",
    )
    value = trackman_first_value(ball, keys)
    if not value and play:
        value = trackman_first_value(play, keys)
    if isinstance(value, (dict, list)):
        nested = trackman_first_value(value, ("name", "displayName", "value", "code", "shortName"))
        value = nested if nested else ""
    text = normalize_text(str(value))
    return text if text and text.lower() not in {"pitch", "ball", "none", "null"} else "未分類"


TRACKMAN_PITCH_COLORS = [
    ("#e60026", "#7a0014"),  # red
    ("#006bd6", "#003a75"),  # blue
    ("#ff8c00", "#8a4b00"),  # orange
    ("#00a878", "#006445"),  # green
    ("#7b2cbf", "#3c096c"),  # purple
    ("#ffcc00", "#8a6f00"),  # yellow
    ("#00b4d8", "#00606f"),  # cyan
    ("#111827", "#000000"),  # black
    ("#f72585", "#8a0f4d"),  # magenta
    ("#8f5f00", "#4d3300"),  # brown
]

TRACKMAN_PITCH_COLOR_BY_TYPE = {
    "fastball": ("#e60026", "#7a0014"),
    "fourseam": ("#e60026", "#7a0014"),
    "4seam": ("#e60026", "#7a0014"),
    "sinker": ("#006bd6", "#003a75"),
    "twoseam": ("#006bd6", "#003a75"),
    "2seam": ("#006bd6", "#003a75"),
    "cutter": ("#7b2cbf", "#3c096c"),
    "slider": ("#ff8c00", "#8a4b00"),
    "sweeper": ("#00a878", "#006445"),
    "curveball": ("#ffcc00", "#8a6f00"),
    "changeup": ("#00b4d8", "#00606f"),
    "splitter": ("#111827", "#000000"),
    "forkball": ("#111827", "#000000"),
}


def trackman_pitch_color(pitch_type: str) -> tuple[str, str]:
    key = re.sub(r"[^a-z0-9]+", "", normalize_text(pitch_type).lower())
    for token, color in TRACKMAN_PITCH_COLOR_BY_TYPE.items():
        if token and token in key:
            return color
    index = sum(ord(char) for char in key) % len(TRACKMAN_PITCH_COLORS)
    return TRACKMAN_PITCH_COLORS[index]


def trackman_movement_scale(rows: list[dict]) -> float:
    values: list[float] = []
    for row in rows:
        hb = safe_float(row.get("水平位移"))
        vb = safe_float(row.get("垂直位移"))
        if hb is not None:
            values.append(abs(hb))
        if vb is not None:
            values.append(abs(vb))
    max_value = max(values or [24.0])
    for scale in (12.0, 18.0, 24.0, 30.0, 36.0, 42.0):
        if max_value <= scale * 0.92:
            return scale
    return min(60.0, math.ceil(max_value / 6.0) * 6.0)


def trackman_pitch_dot(row: dict, pitch_type: str, scale: float = 24.0) -> str:
    hb = safe_float(row["水平位移"])
    vb = safe_float(row["垂直位移"])
    if hb is None or vb is None:
        return ""
    scale = max(8.0, float(scale or 24.0))
    x = max(4, min(96, 50 + hb / scale * 43))
    y = max(5, min(95, 50 - vb / scale * 43))
    fill, border = trackman_pitch_color(pitch_type)
    return f"<span title='{html.escape(pitch_type)}' style='left:{x:.1f}%;top:{y:.1f}%;background:{fill};border-color:{border}'></span>"


def trackman_zone_axis_html(scale: float = 24.0) -> str:
    scale = max(8.0, float(scale or 24.0))
    half = scale / 2
    def fmt(value: float) -> str:
        return str(int(value)) if float(value).is_integer() else f"{value:.1f}"
    return (
        f"<b class='tm-axis-label xl'>-{fmt(scale)}&quot;</b><b class='tm-axis-label xm1'>-{fmt(half)}&quot;</b>"
        f"<b class='tm-axis-label xp1'>{fmt(half)}&quot;</b><b class='tm-axis-label xr'>{fmt(scale)}&quot;</b>"
        f"<b class='tm-axis-label yt'>{fmt(scale)}&quot;</b><b class='tm-axis-label ym1'>{fmt(half)}&quot;</b>"
        f"<b class='tm-axis-label yp1'>-{fmt(half)}&quot;</b><b class='tm-axis-label yb'>-{fmt(scale)}&quot;</b>"
    )


def trackman_pitch_legend(pitch_types: list[str]) -> str:
    items = []
    for pitch_type in sorted(set(pitch_types)):
        fill, border = trackman_pitch_color(pitch_type)
        items.append(
            f"<span class='tm-legend-pill'><i style='background:{fill};border-color:{border}'></i>{html.escape(pitch_type)}</span>"
        )
    return f"<div class='row' style='gap:6px;margin:8px 0 0'>{''.join(items)}</div>" if items else ""


def trackman_player_balls(report: dict, query: str, role: str = "pitcher") -> tuple[list[tuple[dict, dict]], list[dict]]:
    terms = trackman_query_terms(query)
    normalized_terms = [normalize_player_name(term) for term in terms if normalize_player_name(term)]
    compact_terms = [trackman_compact_text(term) for term in terms]
    if not normalized_terms:
        return [], []
    plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
    balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
    play_map = trackman_play_map(plays)
    def matched_text(raw: str) -> bool:
        normalized = normalize_player_name(raw)
        compact = trackman_compact_text(normalized)
        return any(term in normalized for term in normalized_terms) or any(term and term in compact for term in compact_terms)
    def matched_record(ball: dict | None, play: dict | None) -> bool:
        if role == "batter":
            combined_parts = [
                trackman_batter_name(ball or {}, play or {}),
                trackman_object_text(play or {}),
                trackman_object_text(ball or {}),
            ]
        else:
            combined_parts = [
                trackman_pitcher_name(ball or {}, play or {}),
                trackman_object_text(play or {}),
                trackman_object_text(ball or {}),
            ]
        return matched_text(" ".join(combined_parts))
    matched_plays = [play for play in plays if matched_record(None, play)]
    matched_direct_balls: list[tuple[dict, dict]] = []
    for index, ball in enumerate(balls):
        linked_play = trackman_linked_play_at(ball, play_map, plays, index, len(balls))
        if matched_record(ball, linked_play) and (role == "batter" or trackman_has_pitch_measurements(ball)):
            matched_direct_balls.append((ball, linked_play))
    if matched_plays:
        exact_ball_map = trackman_exact_ball_map(balls)
        matched_from_plays: list[tuple[dict, dict]] = []
        seen_ball_ids: set[int] = set()
        for play in matched_plays:
            ball = trackman_linked_ball_for_play(play, exact_ball_map)
            if ball:
                seen_ball_ids.add(id(ball))
                matched_from_plays.append((ball, play))
        for ball, play in matched_direct_balls:
            if id(ball) not in seen_ball_ids:
                seen_ball_ids.add(id(ball))
                matched_from_plays.append((ball, play))
        return matched_from_plays, matched_plays
    matched_play_ids: set[str] = set()
    for play in matched_plays:
        matched_play_ids.update(trackman_candidate_ids(play) or [trackman_play_id(play)])
    matched: list[tuple[dict, dict]] = []
    for index, ball in enumerate(balls):
        ball_ids = set(trackman_candidate_ids(ball) or [trackman_play_id(ball)])
        linked_play = trackman_linked_play_at(ball, play_map, plays, index, len(balls))
        if ball_ids & matched_play_ids or matched_record(ball, linked_play):
            matched.append((ball, linked_play))
    return matched, matched_plays


def trackman_avg(values: list[float | None]) -> float | None:
    numbers = [float(value) for value in values if value is not None]
    return (sum(numbers) / len(numbers)) if numbers else None


def trackman_percent(value: float | None, low: float, high: float) -> int:
    if value is None or high <= low:
        return 0
    return max(0, min(100, round((value - low) / (high - low) * 100)))


def trackman_metric_bar(label: str, value: float | None, suffix: str, pct: int) -> str:
    if value is None:
        shown = "—"
    elif "轉速" in label:
        shown = f"{value:.0f}{suffix}"
    else:
        shown = f"{value:.1f}{suffix}"
    return (
        "<div class='tm-bar-row'>"
        f"<span>{html.escape(label)}</span><div class='tm-bar'><i style='width:{pct}%'></i><b style='left:{pct}%'>{pct}</b></div>"
        f"<em>{html.escape(shown)}</em></div>"
    )


def trackman_player_profile_html(report: dict, query: str) -> str:
    matched, matched_plays = trackman_player_balls(report, query)
    if not normalize_text(query):
        return ""
    if not matched and not matched_plays:
        return f"<div class='notice error'>TrackMan 這場資料中找不到「{html.escape(query)}」。若球員姓名沒有出現在 plays 內容，請先改用整場逐球資料確認欄位。</div>"
    if matched_plays and not matched:
        return (
            f"<div class='notice error'>TrackMan plays 找得到「{html.escape(query)}」，但沒有可精準對應的 ball 測量值；"
            "因此暫不顯示球速、轉速與垂直 / 水平位移，避免使用錯誤資料。</div>"
        )
    ball_rows = [trackman_ball_row(ball) for ball, _ in matched]
    speeds = [row["球速"] for row in ball_rows]
    spins = [row["轉速"] for row in ball_rows]
    extensions = [row["延伸"] for row in ball_rows]
    vbs = [row["垂直位移"] for row in ball_rows]
    hbs = [row["水平位移"] for row in ball_rows]
    avg_speed, max_speed = trackman_avg(speeds), (max([v for v in speeds if v is not None]) if any(v is not None for v in speeds) else None)
    avg_spin, avg_extension = trackman_avg(spins), trackman_avg(extensions)
    avg_vb, avg_hb = trackman_avg(vbs), trackman_avg(hbs)
    pitch_groups: dict[str, list[dict]] = {}
    for ball, play in matched:
        pitch_groups.setdefault(trackman_pitch_type(ball, play), []).append(trackman_ball_row(ball))
    mix_rows = []
    for pitch_type, rows in sorted(pitch_groups.items(), key=lambda item: (-len(item[1]), item[0])):
        pct = round(len(rows) / len(matched) * 100) if matched else 0
        row_speeds = [safe_float(r["球速"]) for r in rows]
        row_max_speed = max([v for v in row_speeds if v is not None]) if any(v is not None for v in row_speeds) else None
        mix_rows.append(
            "<tr>"
            f"<td>{html.escape(pitch_type)}</td><td>{len(rows)}</td><td>{pct}%</td>"
            f"<td>{fmt_kmh(trackman_avg([r['球速'] for r in rows]))}</td>"
            f"<td>{fmt_kmh(row_max_speed)}</td>"
            f"<td>{fmt_integer(trackman_avg([r['轉速'] for r in rows]))}</td>"
            f"<td>{fmt_number(trackman_avg([r['垂直位移'] for r in rows]), 1)}</td>"
            f"<td>{fmt_number(trackman_avg([r['水平位移'] for r in rows]), 1)}</td>"
            "</tr>"
        )
    dots = []
    dot_types = []
    movement_scale = trackman_movement_scale(ball_rows)
    for ball, play in matched[:120]:
        pitch_type = trackman_pitch_type(ball, play)
        dot_types.append(pitch_type)
        dot = trackman_pitch_dot(trackman_ball_row(ball), pitch_type, movement_scale)
        if dot:
            dots.append(dot)
    bars = "".join([
        trackman_metric_bar("平均球速 KM/H", mph_to_kmh(avg_speed), "", trackman_percent(avg_speed, 70, 95)),
        trackman_metric_bar("最高球速 KM/H", mph_to_kmh(max_speed), "", trackman_percent(max_speed, 75, 100)),
        trackman_metric_bar("平均轉速", avg_spin, "", trackman_percent(avg_spin, 1500, 2800)),
        trackman_metric_bar("延伸", avg_extension, "", trackman_percent(avg_extension, 4, 7)),
        trackman_metric_bar("垂直位移", avg_vb, "", trackman_percent(avg_vb, -80, 40)),
        trackman_metric_bar("水平位移", avg_hb, "", trackman_percent(abs(avg_hb) if avg_hb is not None else None, 0, 20)),
    ])
    session = report.get("session", {}) if isinstance(report.get("session"), dict) else {}
    label = trackman_session_label(session)
    return f"""
    <div class='tm-profile'>
      <section class='tm-card tm-player-card'>
        <div class='tm-hero'><div class='tm-avatar'>{html.escape(query[:1] or 'P')}</div></div>
        <h3>{html.escape(query)}</h3>
        <p>{html.escape(label)}</p>
        <div class='tm-stat-grid'>
          <div><strong>{len(matched)}</strong><span>球數</span></div>
          <div><strong>{len(pitch_groups)}</strong><span>球種</span></div>
          <div><strong>{fmt_kmh(avg_speed)}</strong><span>平均球速 KM/H</span></div>
          <div><strong>{fmt_integer(avg_spin)}</strong><span>平均轉速</span></div>
        </div>
        <div class='tablebox'><table><thead><tr><th>球種</th><th>球數</th><th>使用率</th><th>均速 KM/H</th><th>最快 KM/H</th><th>轉速</th><th>垂直位移</th><th>水平位移</th></tr></thead><tbody>{''.join(mix_rows) or '<tr><td colspan="8">尚無可整理球路</td></tr>'}</tbody></table></div>
      </section>
      <section class='tm-card'><h3>TrackMan 指標</h3><p class='small'>目前以本場 TrackMan 數值做視覺化，不代表聯盟百分位。</p><div class='tm-bars'>{bars}</div></section>
      <section class='tm-card'><h3>Pitch Movement</h3><div class='tm-zone'><div class='tm-cross-x'></div><div class='tm-cross-y'></div>{trackman_zone_axis_html(movement_scale)}{''.join(dots)}</div>{trackman_pitch_legend(dot_types)}<p class='small'>以水平位移與垂直位移繪製；刻度依本次資料自動調整。</p></section>
    </div>
    """


def trackman_metric_summary(items: list[tuple[dict, dict]]) -> dict[str, float | int | None]:
    rows = [trackman_ball_row(ball) for ball, _ in items]
    speeds = [row["球速"] for row in rows]
    spins = [row["轉速"] for row in rows]
    extensions = [row["延伸"] for row in rows]
    vbs = [row["垂直位移"] for row in rows]
    hbs = [row["水平位移"] for row in rows]
    speed_numbers = [v for v in speeds if v is not None]
    return {
        "球數": len(items),
        "平均球速": trackman_avg(speeds),
        "最快球速": max(speed_numbers) if speed_numbers else None,
        "平均轉速": trackman_avg(spins),
        "延伸": trackman_avg(extensions),
        "垂直位移": trackman_avg(vbs),
        "水平位移": trackman_avg(hbs),
    }


def trackman_percentile(value: float | int | None, league_values: list[float | int | None], higher_better: bool = True) -> int:
    if value is None:
        return 0
    numbers = sorted(float(item) for item in league_values if item is not None)
    if not numbers:
        return 0
    lower_equal = sum(1 for item in numbers if item <= float(value))
    pct = round(lower_equal / len(numbers) * 100)
    return pct if higher_better else 100 - pct


def trackman_league_pitcher_metrics(reports: list[dict]) -> dict[str, dict[str, float | int | None]]:
    grouped: dict[str, list[tuple[dict, dict]]] = {}
    for report in reports:
        play_items, _, _ = trackman_play_pitch_items(report)
        if play_items:
            source_items = play_items
        else:
            plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
            play_map = trackman_play_map(plays)
            report_balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
            source_items = []
            for index, ball in enumerate(report_balls):
                play = trackman_linked_play_at(ball, play_map, plays, index, len(report_balls))
                source_items.append((ball, play))
        for ball, play in source_items:
            pitcher = trackman_pitcher_name(ball, play)
            if pitcher == "未辨識投手":
                continue
            grouped.setdefault(pitcher, []).append((ball, play))
    return {
        pitcher: trackman_metric_summary(items)
        for pitcher, items in grouped.items()
        if len(items) >= 20
    }


def trackman_first_numeric(data: object, keys: tuple[str, ...]) -> float | None:
    lower_keys = tuple(key.lower().replace("_", "") for key in keys)
    found: list[float] = []
    def walk(value: object) -> None:
        if found:
            return
        if isinstance(value, dict):
            for key, child in value.items():
                clean_key = str(key).lower().replace("_", "")
                if clean_key in lower_keys:
                    number = safe_float(child)
                    if number is not None:
                        found.append(number)
                        return
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)
    walk(data)
    return found[0] if found else None


def trackman_batted_ball_row(ball: dict, play: dict | None = None) -> dict[str, float | str | None]:
    sources = [ball, play or {}]
    merged = {"ball": ball, "play": play or {}}
    exit_speed = next((trackman_first_numeric(src, (
        "exitSpeed", "exitVelocity", "launchSpeed", "hitSpeed", "exitVelo", "battedBallSpeed",
    )) for src in sources if trackman_first_numeric(src, (
        "exitSpeed", "exitVelocity", "launchSpeed", "hitSpeed", "exitVelo", "battedBallSpeed",
    )) is not None), None)
    launch_angle = next((trackman_first_numeric(src, (
        "launchAngle", "vertAngle", "verticalAngle", "angle", "launchVertAngle",
    )) for src in sources if trackman_first_numeric(src, (
        "launchAngle", "vertAngle", "verticalAngle", "angle", "launchVertAngle",
    )) is not None), None)
    distance = next((trackman_first_numeric(src, (
        "distance", "carryDistance", "hitDistance", "projectedDistance",
    )) for src in sources if trackman_first_numeric(src, (
        "distance", "carryDistance", "hitDistance", "projectedDistance",
    )) is not None), None)
    spray_x = trackman_first_numeric(merged, ("x", "landingX", "hitX", "sprayX", "hcX"))
    spray_y = trackman_first_numeric(merged, ("y", "landingY", "hitY", "sprayY", "hcY"))
    result = normalize_text(str(trackman_first_value(play or ball, (
        "playResult", "pitchCall", "result", "hitType", "event", "call",
    ))))
    return {
        "擊球初速": exit_speed,
        "仰角": launch_angle,
        "距離": distance,
        "x": spray_x,
        "y": spray_y,
        "結果": result,
    }


def trackman_batter_metric_summary(items: list[tuple[dict, dict]]) -> dict[str, float | int | None]:
    rows = [trackman_batted_ball_row(ball, play) for ball, play in items]
    evs = [row["擊球初速"] for row in rows]
    angles = [row["仰角"] for row in rows]
    distances = [row["距離"] for row in rows]
    ev_numbers = [safe_float(v) for v in evs if safe_float(v) is not None]
    hard_hit = [v for v in ev_numbers if v >= 95]
    return {
        "事件數": len(items),
        "打球數": len(ev_numbers),
        "平均擊球初速": trackman_avg(evs),
        "最快擊球初速": max(ev_numbers) if ev_numbers else None,
        "平均仰角": trackman_avg(angles),
        "平均距離": trackman_avg(distances),
        "HardHit%": (len(hard_hit) / len(ev_numbers) * 100) if ev_numbers else None,
    }


def trackman_league_batter_metrics(reports: list[dict]) -> dict[str, dict[str, float | int | None]]:
    grouped: dict[str, list[tuple[dict, dict]]] = {}
    for report in reports:
        plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
        play_map = trackman_play_map(plays)
        report_balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
        for index, ball in enumerate(report_balls):
            play = trackman_linked_play_at(ball, play_map, plays, index, len(report_balls))
            batter = trackman_batter_name(ball, play)
            if batter == "未辨識打者":
                continue
            grouped.setdefault(batter, []).append((ball, play))
    return {
        batter: trackman_batter_metric_summary(items)
        for batter, items in grouped.items()
        if len(items) >= 10
    }


def trackman_spray_dot(row: dict) -> str:
    x = safe_float(row.get("x"))
    y = safe_float(row.get("y"))
    if x is None or y is None:
        return ""
    # TrackMan 場地座標不同來源差異大；先用相對位置壓到圖面中。
    px = max(6, min(94, 50 + x / 250 * 42))
    py = max(8, min(92, 84 - y / 250 * 70))
    result = normalize_text(str(row.get("結果", ""))).lower()
    color = "#ff6d00"
    if "home" in result or "hr" in result or "全壘" in result:
        color = "#d33682"
    elif "double" in result or "二壘" in result:
        color = "#6c5ce7"
    elif "triple" in result or "三壘" in result:
        color = "#f4b400"
    return f"<span title='{html.escape(str(row.get('結果') or 'BIP'))}' style='left:{px:.1f}%;top:{py:.1f}%;background:{color};border-color:#194b3b'></span>"


def trackman_player_role_label(role: str) -> str:
    return "打者" if role == "batter" else "投手"


def trackman_plate_location(ball: dict, play: dict | None = None) -> tuple[float | None, float | None]:
    side_paths = (
        "pitch.location.plateLocSide", "pitch.location.plateLocationSide",
        "pitch.location.plateSide", "pitch.plateLocSide", "pitch.plateSide",
        "location.plateLocSide", "location.plateSide", "plateLocSide", "plateSide",
        "plateLocation.side", "plateLocation.x",
    )
    height_paths = (
        "pitch.location.plateLocHeight", "pitch.location.plateLocationHeight",
        "pitch.location.plateHeight", "pitch.plateLocHeight", "pitch.plateHeight",
        "location.plateLocHeight", "location.plateHeight", "plateLocHeight", "plateHeight",
        "plateLocation.height", "plateLocation.z",
    )
    side = trackman_numeric_path(ball, side_paths)
    height = trackman_numeric_path(ball, height_paths)
    if (side is None or height is None) and play:
        side = side if side is not None else trackman_numeric_path(play, side_paths)
        height = height if height is not None else trackman_numeric_path(play, height_paths)
    return side, height


def trackman_batter_side(ball: dict, play: dict | None = None) -> str:
    value = trackman_first_value(play or ball, (
        "batterSide", "batter.side", "batter.batSide", "batter.handedness",
        "batterHandedness", "hitterSide", "hitter.side", "stand", "bats",
    ))
    text = normalize_text(str(value)).lower()
    if text in {"r", "right", "右", "右打", "右打者", "rhh"} or "right" in text:
        return "RHH"
    if text in {"l", "left", "左", "左打", "左打者", "lhh"} or "left" in text:
        return "LHH"
    return "未辨識"


def trackman_count_label(ball: dict, play: dict | None = None) -> str:
    source = {"ball": ball, "play": play or {}}
    balls = trackman_first_numeric(source, ("balls", "ballCount", "preBalls", "countBalls"))
    strikes = trackman_first_numeric(source, ("strikes", "strikeCount", "preStrikes", "countStrikes"))
    if balls is None or strikes is None:
        value = normalize_text(str(trackman_first_value(source, ("count", "pitchCount", "ballsStrikes"))))
        match = re.search(r"([0-3])\s*[-/]\s*([0-2])", value)
        if match:
            balls = float(match.group(1))
            strikes = float(match.group(2))
    if balls is None or strikes is None:
        return "未知"
    return f"{int(max(0, min(3, balls)))}-{int(max(0, min(2, strikes)))}"


def trackman_pitch_outcome(ball: dict, play: dict | None = None) -> str:
    value = trackman_first_value(play or ball, (
        "pitchCall", "call", "pitchResult", "result", "description", "outcome",
        "playResult", "event", "korBB",
    ))
    return normalize_text(str(value))


def trackman_is_whiff(outcome: str) -> bool:
    text = normalize_text(outcome).lower()
    return any(token in text for token in ("swinging", "whiff", "miss", "strk-s", "揮空", "空振"))


def trackman_is_chase(ball: dict, play: dict | None, outcome: str) -> bool:
    side, height = trackman_plate_location(ball, play)
    swung = any(token in normalize_text(outcome).lower() for token in ("swing", "foul", "inplay", "hit", "strk-s", "揮", "界外"))
    if side is None or height is None or not swung:
        return False
    return abs(side) > 0.83 or height < 1.5 or height > 3.5


def trackman_is_strike(outcome: str) -> bool:
    text = normalize_text(outcome).lower()
    return any(token in text for token in ("strike", "strk", "foul", "inplay", "in play", "called", "swinging", "好球", "界外", "揮空"))


def trackman_date_key(ball: dict, play: dict | None = None) -> str:
    for source in (ball, play or {}):
        value = trackman_first_value(source, ("trackStartTime", "pitchTime", "time", "date", "gameDateLocal", "gameDateUtc"))
        text = normalize_text(str(value))
        if re.match(r"\d{4}-\d{2}-\d{2}", text):
            return text[:10]
    return "未知日期"


def trackman_pitcher_items(report: dict) -> list[tuple[dict, dict]]:
    matched = report.get("matched", [])
    if isinstance(matched, list) and matched:
        return [
            (ball, play if isinstance(play, dict) else {})
            for ball, play in matched
            if isinstance(ball, dict)
        ]
    balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
    plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
    play_map = trackman_play_map(plays)
    return [
        (ball, trackman_linked_play_at(ball, play_map, plays, index, len(balls)))
        for index, ball in enumerate(balls)
        if trackman_has_pitch_measurements(ball)
    ]


def trackman_location_dot(ball: dict, play: dict | None, pitch_type: str) -> str:
    side, height = trackman_plate_location(ball, play)
    if side is None or height is None:
        return ""
    x = max(4, min(96, 50 + side / 2.2 * 43))
    y = max(4, min(96, 86 - height / 5.0 * 72))
    fill, border = trackman_pitch_color(pitch_type)
    title = f"{pitch_type}｜{side:.2f}, {height:.2f}"
    return f"<span title='{html.escape(title)}' style='left:{x:.1f}%;top:{y:.1f}%;background:{fill};border-color:{border}'></span>"


def trackman_location_zone_html(items: list[tuple[dict, dict]], side_filter: str = "All", strike_filter: str = "All") -> str:
    dots = []
    dot_types = []
    for ball, play in items:
        side = trackman_batter_side(ball, play)
        count = trackman_count_label(ball, play)
        if side_filter != "All" and side != side_filter:
            continue
        if strike_filter != "All" and not count.endswith(f"-{strike_filter}"):
            continue
        pitch_type = trackman_pitch_type(ball, play)
        dot_types.append(pitch_type)
        dot = trackman_location_dot(ball, play, pitch_type)
        if dot:
            dots.append(dot)
    zone = (
        "<div class='tm-location-zone'><div class='tm-strike-box'></div>"
        f"{''.join(dots) or '<em>此拆分沒有 Plate Location 欄位</em>'}</div>"
        f"{trackman_pitch_legend(dot_types)}"
    )
    return zone


def trackman_pitcher_scouting_html(report: dict, query: str) -> str:
    items = trackman_pitcher_items(report)
    if not items:
        warnings = report.get("warnings", [])
        warning_text = " ".join(str(item) for item in warnings if item) if isinstance(warnings, list) else ""
        if "429" in warning_text or "限流" in warning_text or "分批" in warning_text:
            return (
                f"<div class='notice error'>TrackMan 目前還沒有找到投手「{html.escape(query)}」的逐球資料。"
                "系統已改用分批建立快取以降低 429 風險；請稍後用相同日期區間再查一次，"
                "或先把日期縮小到最近 7～14 天。</div>"
            )
        return f"<div class='notice error'>TrackMan 區間資料中找不到投手「{html.escape(query)}」。請確認 TrackMan 使用的英文名，或補入中英文對照。</div>"
    metrics = trackman_metric_summary(items)
    league_metrics = report.get("league_metrics", {})
    league_rows = [value for value in league_metrics.values() if isinstance(value, dict)]
    def league_values(key: str) -> list[float | int | None]:
        return [row.get(key) for row in league_rows]
    bars = "".join([
        trackman_metric_bar("平均球速 KM/H", mph_to_kmh(metrics.get("平均球速")), "", trackman_percentile(metrics.get("平均球速"), league_values("平均球速"))),
        trackman_metric_bar("最快球速 KM/H", mph_to_kmh(metrics.get("最快球速")), "", trackman_percentile(metrics.get("最快球速"), league_values("最快球速"))),
        trackman_metric_bar("平均轉速", safe_float(metrics.get("平均轉速")), "", trackman_percentile(metrics.get("平均轉速"), league_values("平均轉速"))),
        trackman_metric_bar("延伸", safe_float(metrics.get("延伸")), "", trackman_percentile(metrics.get("延伸"), league_values("延伸"))),
        trackman_metric_bar("垂直位移", safe_float(metrics.get("垂直位移")), "", trackman_percentile(metrics.get("垂直位移"), league_values("垂直位移"))),
        trackman_metric_bar("水平位移", abs(safe_float(metrics.get("水平位移")) or 0), "", trackman_percentile(abs(metrics.get("水平位移")) if metrics.get("水平位移") is not None else None, [abs(v) if v is not None else None for v in league_values("水平位移")])),
    ])
    pitch_groups: dict[str, list[tuple[dict, dict]]] = {}
    count_groups: dict[str, dict[str, int]] = {}
    side_groups: dict[str, dict[str, int]] = {"RHH": {}, "LHH": {}, "未辨識": {}}
    date_groups: dict[str, list[tuple[dict, dict]]] = {}
    sequence_pairs: dict[tuple[str, str], dict[str, int]] = {}
    prev_key = ""
    prev_pitch = ""
    for ball, play in items:
        pitch_type = trackman_pitch_type(ball, play)
        pitch_groups.setdefault(pitch_type, []).append((ball, play))
        count = trackman_count_label(ball, play)
        count_groups.setdefault(count, {})
        count_groups[count][pitch_type] = count_groups[count].get(pitch_type, 0) + 1
        batter_side = trackman_batter_side(ball, play)
        side_groups.setdefault(batter_side, {})
        side_groups[batter_side][pitch_type] = side_groups[batter_side].get(pitch_type, 0) + 1
        date_groups.setdefault(trackman_date_key(ball, play), []).append((ball, play))
        play_key = trackman_play_id(play) or trackman_date_key(ball, play)
        outcome = trackman_pitch_outcome(ball, play)
        if prev_key and play_key == prev_key and prev_pitch:
            pair = (prev_pitch, pitch_type)
            entry = sequence_pairs.setdefault(pair, {"count": 0, "whiff": 0, "chase": 0, "strike": 0})
            entry["count"] += 1
            entry["whiff"] += 1 if trackman_is_whiff(outcome) else 0
            entry["chase"] += 1 if trackman_is_chase(ball, play, outcome) else 0
            entry["strike"] += 1 if trackman_is_strike(outcome) else 0
        prev_key = play_key
        prev_pitch = pitch_type

    movement_rows = [trackman_ball_row(ball) for ball, _ in items]
    movement_scale = trackman_movement_scale(movement_rows)
    movement_dots = []
    dot_types = []
    for ball, play in items[:280]:
        pitch_type = trackman_pitch_type(ball, play)
        dot_types.append(pitch_type)
        dot = trackman_pitch_dot(trackman_ball_row(ball), pitch_type, movement_scale)
        if dot:
            movement_dots.append(dot)
    mix_rows = []
    arsenal_notes = []
    pitch_averages: dict[str, dict[str, float | None]] = {}
    for pitch_type, pitch_items in sorted(pitch_groups.items(), key=lambda item: (-len(item[1]), item[0])):
        item_metrics = trackman_metric_summary(pitch_items)
        pitch_averages[pitch_type] = {
            "hb": safe_float(item_metrics.get("水平位移")),
            "vb": safe_float(item_metrics.get("垂直位移")),
            "velo": safe_float(item_metrics.get("平均球速")),
        }
        pct = len(pitch_items) / len(items) * 100 if items else 0
        mix_rows.append(
            "<tr>"
            f"<td>{html.escape(pitch_type)}</td><td>{len(pitch_items)}</td><td>{pct:.0f}%</td>"
            f"<td>{fmt_kmh(item_metrics.get('平均球速'))}</td><td>{fmt_kmh(item_metrics.get('最快球速'))}</td>"
            f"<td>{fmt_integer(item_metrics.get('平均轉速'))}</td><td>{fmt_number(item_metrics.get('垂直位移'), 1)}</td>"
            f"<td>{fmt_number(item_metrics.get('水平位移'), 1)}</td><td>{fmt_number(item_metrics.get('延伸'), 1)}</td>"
            "</tr>"
        )
    primary_pitch = next(iter(sorted(pitch_groups, key=lambda key: len(pitch_groups[key]), reverse=True)), "")
    if primary_pitch:
        primary = pitch_averages.get(primary_pitch, {})
        for pitch_type, avg in pitch_averages.items():
            if pitch_type == primary_pitch:
                continue
            hb1, vb1 = primary.get("hb"), primary.get("vb")
            hb2, vb2 = avg.get("hb"), avg.get("vb")
            if hb1 is not None and vb1 is not None and hb2 is not None and vb2 is not None:
                separation = math.hypot(hb1 - hb2, vb1 - vb2)
                arsenal_notes.append(f"{primary_pitch} vs {pitch_type}：Movement Separation {separation:.1f}\"")
    count_order = ["0-0", "0-1", "0-2", "1-0", "1-1", "1-2", "2-0", "2-1", "2-2", "3-0", "3-1", "3-2", "未知"]
    pitch_types = [pitch for pitch, _ in sorted(pitch_groups.items(), key=lambda item: (-len(item[1]), item[0]))][:7]
    count_rows = []
    for count in [item for item in count_order if item in count_groups]:
        total = sum(count_groups[count].values())
        cells = "".join(f"<td>{(count_groups[count].get(pitch, 0) / total * 100):.0f}%</td>" for pitch in pitch_types)
        leader = max(count_groups[count].items(), key=lambda item: item[1])[0] if total else "—"
        count_rows.append(f"<tr><td>{html.escape(count)}</td><td>{html.escape(leader)}</td>{cells}</tr>")
    side_rows = []
    for side in ("RHH", "LHH", "未辨識"):
        total = sum(side_groups.get(side, {}).values())
        cells = "".join(f"<td>{(side_groups.get(side, {}).get(pitch, 0) / total * 100):.0f}%</td>" if total else "<td>—</td>" for pitch in pitch_types)
        side_rows.append(f"<tr><td>{html.escape(side)}</td><td>{total}</td>{cells}</tr>")
    sequence_rows = []
    for (first, second), data in sorted(sequence_pairs.items(), key=lambda item: (-item[1]["count"], item[0]))[:12]:
        total = data["count"]
        sequence_rows.append(
            f"<tr><td>{html.escape(first)} → {html.escape(second)}</td><td>{total}</td>"
            f"<td>{data['whiff'] / total * 100:.0f}%</td><td>{data['chase'] / total * 100:.0f}%</td><td>{data['strike'] / total * 100:.0f}%</td></tr>"
        )
    trend_rows = []
    for date, date_items in sorted(date_groups.items())[-12:]:
        date_metrics = trackman_metric_summary(date_items)
        trend_rows.append(
            f"<tr><td>{html.escape(date)}</td><td>{len(date_items)}</td><td>{fmt_kmh(date_metrics.get('平均球速'))}</td>"
            f"<td>{fmt_integer(date_metrics.get('平均轉速'))}</td><td>{fmt_number(date_metrics.get('垂直位移'), 1)}</td>"
            f"<td>{fmt_number(date_metrics.get('水平位移'), 1)}</td><td>{fmt_number(date_metrics.get('延伸'), 1)}</td></tr>"
        )
    first_pitch = count_groups.get("0-0", {})
    two_strike: dict[str, int] = {}
    for count, values in count_groups.items():
        if count.endswith("-2"):
            for pitch, amount in values.items():
                two_strike[pitch] = two_strike.get(pitch, 0) + amount
    first_pitch_leader = max(first_pitch.items(), key=lambda item: item[1])[0] if first_pitch else "資料不足"
    two_strike_leader = max(two_strike.items(), key=lambda item: item[1])[0] if two_strike else "資料不足"
    key_points = [
        f"主要球種：{primary_pitch or '資料不足'}，整體使用率最高。",
        f"第一球傾向：{first_pitch_leader}。",
        f"兩好球傾向：{two_strike_leader}。",
    ]
    if arsenal_notes:
        key_points.append(arsenal_notes[0])
    range_start = report.get("range_start", "")
    range_end = report.get("range_end", "")
    session_count = report.get("session_count", 0)
    league_count = len(league_rows)
    scouting_items = "".join(f"<li>{html.escape(item)}</li>" for item in key_points)
    return f"""
    <style>
    .tm-workbench{{display:grid;gap:18px;margin-top:18px}}.tm-wide-grid{{display:grid;grid-template-columns:1.1fr .9fr;gap:16px}}.tm-mini-grid{{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:10px}}.tm-mini-grid div{{background:#eef6f2;border:1px solid #d6e7de;border-radius:8px;padding:10px;text-align:center}}.tm-mini-grid strong{{display:block;font-size:20px;color:#073b2a}}.tm-mini-grid span{{font-size:11px;color:#60756a;font-weight:850}}.tm-location-zone{{position:relative;height:330px;border:1px solid #d4e2da;background:linear-gradient(#fff,#f8fbf9);overflow:hidden}}.tm-location-zone .tm-strike-box{{position:absolute;left:31%;right:31%;top:29%;bottom:24%;border:2px solid #173b2d66;background:#f3c54318;z-index:1}}.tm-location-zone span{{position:absolute;width:12px;height:12px;border-radius:50%;border:2px solid #123;z-index:3}}.tm-location-zone em{{position:absolute;inset:0;display:grid;place-items:center;color:#60756a;font-style:normal;font-weight:850}}.tm-report-list{{margin:0;padding-left:20px;line-height:1.85;font-weight:800;color:#244e3c}}@media(max-width:1000px){{.tm-wide-grid,.tm-mini-grid{{grid-template-columns:1fr}}}}
    </style>
    <div class='tm-workbench'>
      <section class='tm-card' style='min-height:auto'>
        <div class='topline'><div><h3>{html.escape(query)}｜Pitcher Profile</h3><p class='small'>{html.escape(str(range_start))} ～ {html.escape(str(range_end))}｜{session_count} 場 session｜聯盟基準 {league_count} 位投手</p></div></div>
        <div class='tm-mini-grid'>
          <div><strong>{metrics.get('球數', 0)}</strong><span>球數</span></div>
          <div><strong>{len(pitch_groups)}</strong><span>球種</span></div>
          <div><strong>{fmt_kmh(metrics.get('平均球速'))}</strong><span>平均球速 KM/H</span></div>
          <div><strong>{fmt_integer(metrics.get('平均轉速'))}</strong><span>平均轉速</span></div>
        </div>
        <div class='tablebox' style='margin-top:14px'><table><thead><tr><th>球種</th><th>球數</th><th>使用率</th><th>均速 KM/H</th><th>最快 KM/H</th><th>轉速</th><th>垂直位移</th><th>水平位移</th><th>延伸</th></tr></thead><tbody>{''.join(mix_rows)}</tbody></table></div>
      </section>
      <div class='tm-wide-grid'>
        <section class='tm-card'><h3>Pitch Arsenal / Movement</h3><div class='tm-zone'><div class='tm-cross-x'></div><div class='tm-cross-y'></div>{trackman_zone_axis_html(movement_scale)}{''.join(movement_dots)}</div>{trackman_pitch_legend(dot_types)}<p class='small'>{html.escape('；'.join(arsenal_notes[:3]) or 'Movement Separation 會在主要球種與其他球種都有位移欄位時顯示。')}</p></section>
        <section class='tm-card'><h3>Stuff / League PR</h3><div class='tm-bars'>{bars}</div></section>
      </div>
      <div class='tm-wide-grid'>
        <section class='tm-card'><h3>Location Heatmap</h3><div class='tm-wide-grid' style='grid-template-columns:1fr 1fr'><div><h4>vs RHH</h4>{trackman_location_zone_html(items, 'RHH')}</div><div><h4>vs LHH</h4>{trackman_location_zone_html(items, 'LHH')}</div></div></section>
        <section class='tm-card'><h3>Count Tendencies</h3><div class='tablebox'><table><thead><tr><th>Count</th><th>主球種</th>{''.join(f'<th>{html.escape(pitch)}</th>' for pitch in pitch_types)}</tr></thead><tbody>{''.join(count_rows) or '<tr><td colspan="9">缺少 Balls / Strikes 欄位</td></tr>'}</tbody></table></div></section>
      </div>
      <div class='tm-wide-grid'>
        <section class='tm-card'><h3>左右打拆分</h3><div class='tablebox'><table><thead><tr><th>打者側</th><th>球數</th>{''.join(f'<th>{html.escape(pitch)}</th>' for pitch in pitch_types)}</tr></thead><tbody>{''.join(side_rows)}</tbody></table></div></section>
        <section class='tm-card'><h3>Pitch Sequence</h3><div class='tablebox'><table><thead><tr><th>Sequence</th><th>次數</th><th>Whiff%</th><th>Chase%</th><th>Strike%</th></tr></thead><tbody>{''.join(sequence_rows) or '<tr><td colspan="5">缺少同一打席內可排序的 pitch 資料</td></tr>'}</tbody></table></div></section>
      </div>
      <div class='tm-wide-grid'>
        <section class='tm-card'><h3>Trend Dashboard</h3><div class='tablebox'><table><thead><tr><th>日期</th><th>球數</th><th>均速 KM/H</th><th>轉速</th><th>垂直位移</th><th>水平位移</th><th>延伸</th></tr></thead><tbody>{''.join(trend_rows)}</tbody></table></div></section>
        <section class='tm-card'><h3>Scouting Report</h3><ul class='tm-report-list'>{scouting_items}</ul><p class='small'>此區依目前 TrackMan 欄位自動整理，適合當作會議草稿；位置策略仍建議搭配影片與教練判讀。</p></section>
      </div>
    </div>
    """


def trackman_player_season_html(report: dict, query: str) -> str:
    matched = report.get("matched", [])
    if not isinstance(matched, list):
        matched = []
    if not matched:
        return f"<div class='notice error'>TrackMan 整季資料中找不到「{html.escape(query)}」。請確認 TrackMan 使用的英文名或補入中英文對照。</div>"
    metrics = trackman_metric_summary(matched)
    league_metrics = report.get("league_metrics", {})
    league_rows = [value for value in league_metrics.values() if isinstance(value, dict)]
    def league_values(key: str) -> list[float | int | None]:
        return [row.get(key) for row in league_rows]
    pr_rows = [
        ("平均球速", metrics.get("平均球速"), trackman_percentile(metrics.get("平均球速"), league_values("平均球速"))),
        ("最快球速", metrics.get("最快球速"), trackman_percentile(metrics.get("最快球速"), league_values("最快球速"))),
        ("平均轉速", metrics.get("平均轉速"), trackman_percentile(metrics.get("平均轉速"), league_values("平均轉速"))),
        ("延伸", metrics.get("延伸"), trackman_percentile(metrics.get("延伸"), league_values("延伸"))),
        ("垂直位移", metrics.get("垂直位移"), trackman_percentile(metrics.get("垂直位移"), league_values("垂直位移"))),
        ("水平位移", metrics.get("水平位移"), trackman_percentile(abs(metrics.get("水平位移")) if metrics.get("水平位移") is not None else None, [abs(v) if v is not None else None for v in league_values("水平位移")])),
    ]
    bars = "".join(
        trackman_metric_bar(
            f"{label} KM/H" if label in {"平均球速", "最快球速"} else label,
            mph_to_kmh(value) if label in {"平均球速", "最快球速"} else safe_float(value),
            "",
            pct,
        )
        for label, value, pct in pr_rows
    )
    pitch_groups: dict[str, list[tuple[dict, dict]]] = {}
    for ball, play in matched:
        pitch_groups.setdefault(trackman_pitch_type(ball, play), []).append((ball, play))
    mix_rows = []
    dots = []
    dot_types = []
    movement_rows = [trackman_ball_row(ball) for ball, _ in matched]
    movement_scale = trackman_movement_scale(movement_rows)
    for pitch_type, items in sorted(pitch_groups.items(), key=lambda item: (-len(item[1]), item[0])):
        item_metrics = trackman_metric_summary(items)
        pct = round(len(items) / len(matched) * 100) if matched else 0
        mix_rows.append(
            "<tr>"
            f"<td>{html.escape(pitch_type)}</td><td>{len(items)}</td><td>{pct}%</td>"
            f"<td>{fmt_kmh(safe_float(item_metrics.get('平均球速')))}</td>"
            f"<td>{fmt_kmh(safe_float(item_metrics.get('最快球速')))}</td>"
            f"<td>{fmt_integer(safe_float(item_metrics.get('平均轉速')))}</td>"
            f"<td>{fmt_number(safe_float(item_metrics.get('垂直位移')), 1)}</td>"
            f"<td>{fmt_number(safe_float(item_metrics.get('水平位移')), 1)}</td>"
            "</tr>"
        )
    for ball, play in matched[:260]:
        pitch_type = trackman_pitch_type(ball, play)
        dot_types.append(pitch_type)
        dot = trackman_pitch_dot(trackman_ball_row(ball), pitch_type, movement_scale)
        if dot:
            dots.append(dot)
    year = report.get("year", datetime.now().year)
    range_start = report.get("range_start", f"{year}-01-01")
    range_end = report.get("range_end", f"{year} 整季")
    session_count = report.get("session_count", 0)
    league_count = len(league_rows)
    return f"""
    <div class='tm-profile'>
      <section class='tm-card tm-player-card'>
        <div class='tm-hero'><div class='tm-avatar'>{html.escape(query[:1] or 'P')}</div></div>
        <h3>{html.escape(query)}</h3>
        <p>{html.escape(str(range_start))} ～ {html.escape(str(range_end))} TrackMan 投球資料｜{session_count} 場 session｜聯盟基準 {league_count} 位投手</p>
        <div class='tm-stat-grid'>
          <div><strong>{metrics.get('球數', 0)}</strong><span>球數</span></div>
          <div><strong>{len(pitch_groups)}</strong><span>球種</span></div>
          <div><strong>{fmt_kmh(metrics.get('平均球速'))}</strong><span>平均球速 KM/H</span></div>
          <div><strong>{fmt_integer(metrics.get('平均轉速'))}</strong><span>平均轉速</span></div>
        </div>
        <div class='tablebox'><table><thead><tr><th>球種</th><th>球數</th><th>使用率</th><th>均速 KM/H</th><th>最快 KM/H</th><th>轉速</th><th>垂直位移</th><th>水平位移</th></tr></thead><tbody>{''.join(mix_rows) or '<tr><td colspan="8">尚無可整理球路</td></tr>'}</tbody></table></div>
      </section>
      <section class='tm-card'><h3>聯盟 PR 值</h3><p class='small'>以本系統本次掃到的 {year} TrackMan 投手樣本比較；PR 越高代表在該指標排名越前面。</p><div class='tm-bars'>{bars}</div></section>
      <section class='tm-card'><h3>Pitch Movement</h3><div class='tm-zone'><div class='tm-cross-x'></div><div class='tm-cross-y'></div>{trackman_zone_axis_html(movement_scale)}{''.join(dots)}</div>{trackman_pitch_legend(dot_types)}<p class='small'>不同顏色代表不同球種；刻度依本次資料自動調整。</p></section>
    </div>
    """


def trackman_batter_report_html(report: dict, query: str) -> str:
    matched = report.get("matched", [])
    if not isinstance(matched, list):
        matched = []
    if not matched:
        return f"<div class='notice error'>TrackMan 區間資料中找不到打者「{html.escape(query)}」。請確認 TrackMan 使用的英文名，或補入中英文對照。</div>"
    metrics = trackman_batter_metric_summary(matched)
    league_metrics = report.get("league_metrics", {})
    league_rows = [value for value in league_metrics.values() if isinstance(value, dict)]
    def league_values(key: str) -> list[float | int | None]:
        return [row.get(key) for row in league_rows]
    pr_source = [
        ("平均擊球初速 KM/H", metrics.get("平均擊球初速"), "平均擊球初速", True, True),
        ("最快擊球初速 KM/H", metrics.get("最快擊球初速"), "最快擊球初速", True, True),
        ("平均仰角", metrics.get("平均仰角"), "平均仰角", False, False),
        ("平均距離", metrics.get("平均距離"), "平均距離", False, False),
        ("Hard Hit %", metrics.get("HardHit%"), "HardHit%", False, True),
    ]
    bars = ""
    for label, value, key, convert_speed, percent_suffix in pr_source:
        if value is None:
            continue
        pct_value = trackman_percentile(value, league_values(key))
        shown_value = mph_to_kmh(value) if convert_speed else safe_float(value)
        suffix = "%" if percent_suffix and key == "HardHit%" else ""
        bars += trackman_metric_bar(label, shown_value, suffix, pct_value)
    rows = [trackman_batted_ball_row(ball, play) for ball, play in matched]
    spray_dots = "".join(trackman_spray_dot(row) for row in rows)
    range_start = report.get("range_start", "")
    range_end = report.get("range_end", "")
    session_count = report.get("session_count", 0)
    league_count = len(league_rows)
    return f"""
    <div class='tm-profile'>
      <section class='tm-card tm-player-card'>
        <div class='tm-hero'><div class='tm-avatar'>{html.escape(query[:1] or 'B')}</div></div>
        <h3>{html.escape(query)}</h3>
        <p>{html.escape(str(range_start))} ～ {html.escape(str(range_end))} TrackMan 打擊資料｜{session_count} 場 session｜聯盟基準 {league_count} 位打者</p>
        <div class='tm-stat-grid'>
          <div><strong>{metrics.get('事件數', 0)}</strong><span>事件數</span></div>
          <div><strong>{metrics.get('打球數', 0)}</strong><span>打球測量</span></div>
          <div><strong>{fmt_kmh(metrics.get('平均擊球初速'))}</strong><span>平均擊球初速 KM/H</span></div>
          <div><strong>{fmt_number(metrics.get('平均仰角'), 1)}</strong><span>平均仰角</span></div>
        </div>
        <div class='tablebox'><table><thead><tr><th>指標</th><th>數值</th></tr></thead><tbody>
          <tr><td>最快擊球初速 KM/H</td><td>{fmt_kmh(metrics.get('最快擊球初速'))}</td></tr>
          <tr><td>平均距離</td><td>{fmt_number(metrics.get('平均距離'), 1)}</td></tr>
          <tr><td>Hard Hit %</td><td>{fmt_number(metrics.get('HardHit%'), 1)}%</td></tr>
        </tbody></table></div>
      </section>
      <section class='tm-card'><h3>聯盟 PR 值</h3><p class='small'>只顯示 TrackMan 有回傳且可計算的打擊指標。</p><div class='tm-bars'>{bars or '<p class="small">此區間缺少可比較的打擊測量欄位。</p>'}</div></section>
      <section class='tm-card'><h3>Batted Ball / Spray</h3><div class='tm-spray-zone'><div class='tm-field-shape'></div>{spray_dots or '<em>此區間沒有可繪製的擊球落點欄位</em>'}</div><p class='small'>有落點座標時才顯示；不同結果會以不同顏色標示。</p></section>
    </div>
    """


def trackman_date_chunks(start: datetime, end: datetime, days: int = 28) -> list[tuple[datetime, datetime]]:
    chunks = []
    current = start
    while current <= end:
        chunk_end = min(end, current + timedelta(days=days - 1))
        chunks.append((current, chunk_end))
        current = chunk_end + timedelta(days=1)
    return chunks


def trackman_build_player_season_report(
    client: TrackManClient,
    query: str,
    year: int,
    progress: Callable[[int, int, str], None] | None = None,
) -> dict:
    cache_key = (year, normalize_player_name(query), time.strftime("%Y-%m-%d"))
    now = time.time()
    with GLOBAL_TRACKMAN_SEASON_CACHE_LOCK:
        cached = GLOBAL_TRACKMAN_SEASON_CACHE.get(cache_key)
        if cached and cached[0] > now:
            return copy.deepcopy(cached[1])
    start = datetime(year, 1, 1)
    end = min(datetime.now(), datetime(year, 12, 31))
    chunks = trackman_date_chunks(start, end, 28)
    sessions: list[dict] = []
    for index, (chunk_start, chunk_end) in enumerate(chunks, 1):
        if progress:
            progress(index, len(chunks) + 1, f"查詢 TrackMan sessions：{chunk_start:%m/%d}～{chunk_end:%m/%d}")
        sessions.extend(client.game_sessions(trackman_iso_utc(chunk_start.strftime("%Y-%m-%d")), trackman_iso_utc(chunk_end.strftime("%Y-%m-%d"), True), "All"))
    unique_sessions: dict[str, dict] = {}
    for session in sessions:
        session_id = normalize_text(str(session.get("sessionId", "")))
        if session_id:
            unique_sessions[session_id] = session
    reports: list[dict] = []
    matched: list[tuple[dict, dict]] = []
    total = len(unique_sessions) + len(chunks) + 1
    for index, session_id in enumerate(unique_sessions, 1):
        if progress:
            progress(len(chunks) + index, total, f"載入 TrackMan 逐球資料 {index}/{len(unique_sessions)}")
        try:
            report = client.game_bundle(session_id)
        except Exception:
            continue
        reports.append(report)
        player_items, _ = trackman_player_balls(report, query)
        matched.extend(player_items)
    if progress:
        progress(total, total, "計算聯盟 PR 與球種分布")
    result = {
        "season": True,
        "year": year,
        "query": query,
        "session_count": len(reports),
        "matched": matched,
        "league_metrics": trackman_league_pitcher_metrics(reports),
        "session": {"gameDateLocal": f"{year} 整季", "sessionType": "Season", "tagSet": "TrackMan"},
        "balls": [ball for ball, _ in matched],
        "plays": [play for _, play in matched if play],
    }
    with GLOBAL_TRACKMAN_SEASON_CACHE_LOCK:
        GLOBAL_TRACKMAN_SEASON_CACHE[cache_key] = (time.time() + 6 * 60 * 60, copy.deepcopy(result))
    return result


def trackman_build_player_period_report(
    client: TrackManClient,
    query: str,
    role: str,
    start_text: str,
    end_text: str,
    progress: Callable[[int, int, str], None] | None = None,
    max_new_sessions: int | None = None,
) -> dict:
    role = "batter" if role == "batter" else "pitcher"
    start = datetime.strptime(start_text, "%Y-%m-%d")
    end = datetime.strptime(end_text, "%Y-%m-%d")
    if start > end:
        raise RuntimeError("TrackMan 日期區間不正確。")
    cache_key = ("period", role, normalize_player_name(query), start_text, end_text)
    now = time.time()
    with GLOBAL_TRACKMAN_SEASON_CACHE_LOCK:
        cached = GLOBAL_TRACKMAN_SEASON_CACHE.get(cache_key)
        if cached and cached[0] > now:
            return copy.deepcopy(cached[1])
    chunks = trackman_date_chunks(start, end, 28)
    sessions: list[dict] = []
    warnings: list[str] = []
    for index, (chunk_start, chunk_end) in enumerate(chunks, 1):
        if progress:
            progress(index, len(chunks) + 1, f"查詢 TrackMan sessions：{chunk_start:%m/%d}～{chunk_end:%m/%d}")
        try:
            sessions.extend(client.game_sessions(trackman_iso_utc(chunk_start.strftime("%Y-%m-%d")), trackman_iso_utc(chunk_end.strftime("%Y-%m-%d"), True), "All"))
        except RuntimeError as exc:
            if "429" in str(exc) and sessions:
                warnings.append(f"TrackMan 在 {chunk_start:%m/%d}～{chunk_end:%m/%d} 區間限流，已先使用前面成功抓到的資料。")
                break
            raise
    unique_sessions: dict[str, dict] = {}
    for session in sessions:
        session_id = normalize_text(str(session.get("sessionId", "")))
        if session_id:
            unique_sessions[session_id] = session
    reports: list[dict] = []
    matched: list[tuple[dict, dict]] = []
    def session_sort_key(item: tuple[str, dict]) -> str:
        session = item[1] if isinstance(item[1], dict) else {}
        return normalize_text(str(session.get("gameDateLocal") or session.get("gameDateUtc") or ""))
    ordered_sessions = list(unique_sessions.items())
    if max_new_sessions is not None:
        ordered_sessions.sort(key=session_sort_key, reverse=True)
    total = len(ordered_sessions) + len(chunks) + 1
    new_session_loads = 0
    skipped_new_sessions = 0
    for index, (session_id, _) in enumerate(ordered_sessions, 1):
        already_cached = trackman_game_bundle_is_cached(session_id)
        if max_new_sessions is not None and not already_cached and new_session_loads >= max_new_sessions:
            skipped_new_sessions += 1
            continue
        if progress:
            progress(len(chunks) + index, total, f"載入 TrackMan session {index}/{len(ordered_sessions)}")
        try:
            if not already_cached:
                new_session_loads += 1
            report = client.game_bundle(session_id)
        except RuntimeError as exc:
            if "429" in str(exc) and reports:
                warnings.append(f"TrackMan 在載入第 {index} 場 session 時限流，已停止後續 API 請求並保留已抓資料。")
                break
            if "429" in str(exc):
                warnings.append("TrackMan API 目前限流，這次沒有新增 session 快取；請稍後再查，或縮小日期區間。")
                break
            continue
        except Exception:
            continue
        reports.append(report)
        player_items, _ = trackman_player_balls(report, query, role)
        matched.extend(player_items)
    if skipped_new_sessions:
        warnings.append(
            f"智慧模式本次只新增 {new_session_loads} 場未快取 TrackMan sessions，另有 {skipped_new_sessions} 場留待下次分批建立快取，以降低 429 風險。"
        )
    if progress:
        progress(total, total, "計算聯盟 PR 與分布")
    league = trackman_league_batter_metrics(reports) if role == "batter" else trackman_league_pitcher_metrics(reports)
    result = {
        "season": True,
        "player_role": role,
        "year": start.year,
        "range_start": start_text,
        "range_end": end_text,
        "query": query,
        "session_count": len(reports),
        "matched": matched,
        "league_metrics": league,
        "warnings": warnings,
        "partial": bool(warnings),
        "session": {"gameDateLocal": f"{start_text} ～ {end_text}", "sessionType": "PlayerReport", "tagSet": "TrackMan"},
        "balls": [ball for ball, _ in matched],
        "plays": [play for _, play in matched if play],
    }
    with GLOBAL_TRACKMAN_SEASON_CACHE_LOCK:
        GLOBAL_TRACKMAN_SEASON_CACHE[cache_key] = (time.time() + 6 * 60 * 60, copy.deepcopy(result))
    return result


def trackman_pitch_dashboard_html(report: dict) -> str:
    balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
    plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
    play_map = trackman_play_map(plays)
    ball_rows = [trackman_ball_row(ball) for ball in balls]
    movement_scale = trackman_movement_scale(ball_rows)
    speeds = [row["球速"] for row in ball_rows]
    spins = [row["轉速"] for row in ball_rows]
    extensions = [row["延伸"] for row in ball_rows]
    vbs = [row["垂直位移"] for row in ball_rows]
    hbs = [row["水平位移"] for row in ball_rows]
    avg_speed = trackman_avg(speeds)
    max_speed = max([v for v in speeds if v is not None]) if any(v is not None for v in speeds) else None
    avg_spin, avg_extension = trackman_avg(spins), trackman_avg(extensions)
    avg_vb, avg_hb = trackman_avg(vbs), trackman_avg(hbs)
    groups: dict[str, list[dict]] = {}
    for index, ball in enumerate(balls):
        play = trackman_linked_play_at(ball, play_map, plays, index, len(balls))
        groups.setdefault(trackman_pitch_type(ball, play), []).append(trackman_ball_row(ball))
    mix_rows = []
    for pitch_type, rows in sorted(groups.items(), key=lambda item: (-len(item[1]), item[0])):
        pct = round(len(rows) / len(balls) * 100) if balls else 0
        row_speeds = [safe_float(r["球速"]) for r in rows]
        row_max_speed = max([v for v in row_speeds if v is not None]) if any(v is not None for v in row_speeds) else None
        mix_rows.append(
            "<tr>"
            f"<td>{html.escape(pitch_type)}</td><td>{len(rows)}</td><td>{pct}%</td>"
            f"<td>{fmt_kmh(trackman_avg([r['球速'] for r in rows]))}</td>"
            f"<td>{fmt_kmh(row_max_speed)}</td>"
            f"<td>{fmt_integer(trackman_avg([r['轉速'] for r in rows]))}</td>"
            f"<td>{fmt_number(trackman_avg([r['垂直位移'] for r in rows]), 1)}</td>"
            f"<td>{fmt_number(trackman_avg([r['水平位移'] for r in rows]), 1)}</td>"
            "</tr>"
        )
    dots = []
    dot_types = []
    for index, ball in enumerate(balls[:220]):
        play = trackman_linked_play_at(ball, play_map, plays, index, len(balls))
        pitch_type = trackman_pitch_type(ball, play)
        dot_types.append(pitch_type)
        dot = trackman_pitch_dot(trackman_ball_row(ball), pitch_type, movement_scale)
        if dot:
            dots.append(dot)
    bars = "".join([
        trackman_metric_bar("平均球速 KM/H", mph_to_kmh(avg_speed), "", trackman_percent(avg_speed, 70, 95)),
        trackman_metric_bar("最高球速 KM/H", mph_to_kmh(max_speed), "", trackman_percent(max_speed, 75, 100)),
        trackman_metric_bar("平均轉速", avg_spin, "", trackman_percent(avg_spin, 1500, 2800)),
        trackman_metric_bar("延伸", avg_extension, "", trackman_percent(avg_extension, 4, 7)),
        trackman_metric_bar("垂直位移", avg_vb, "", trackman_percent(avg_vb, -80, 40)),
        trackman_metric_bar("水平位移", avg_hb, "", trackman_percent(abs(avg_hb) if avg_hb is not None else None, 0, 20)),
    ])
    return f"""
    <div class='tm-profile'>
      <section class='tm-card tm-player-card'>
        <div class='tm-hero'><div class='tm-avatar'>TM</div></div>
        <h3>整場 TrackMan</h3>
        <p>TrackMan 投球摘要</p>
        <div class='tm-stat-grid'>
          <div><strong>{len(balls)}</strong><span>球數</span></div>
          <div><strong>{len(groups)}</strong><span>球種</span></div>
          <div><strong>{fmt_kmh(avg_speed)}</strong><span>平均球速 KM/H</span></div>
          <div><strong>{fmt_integer(avg_spin)}</strong><span>平均轉速</span></div>
        </div>
        <div class='tablebox'><table><thead><tr><th>球種</th><th>球數</th><th>使用率</th><th>均速 KM/H</th><th>最快 KM/H</th><th>轉速</th><th>垂直位移</th><th>水平位移</th></tr></thead><tbody>{''.join(mix_rows) or '<tr><td colspan="8">尚無可整理球路</td></tr>'}</tbody></table></div>
      </section>
      <section class='tm-card'><h3>TrackMan 指標</h3><p class='small'>整場所有 pitch 的平均值與區間視覺化。</p><div class='tm-bars'>{bars}</div></section>
      <section class='tm-card'><h3>Pitch Movement</h3><div class='tm-zone'><div class='tm-cross-x'></div><div class='tm-cross-y'></div>{trackman_zone_axis_html(movement_scale)}{''.join(dots)}</div>{trackman_pitch_legend(dot_types)}<p class='small'>以水平位移與垂直位移繪製；刻度依本次資料自動調整。</p></section>
    </div>
    """


def trackman_pitcher_gamefeed_html(report: dict) -> str:
    session = report.get("session", {}) if isinstance(report.get("session"), dict) else {}
    session_team_codes = trackman_session_team_codes(session)
    balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
    plays = [item for item in report.get("plays", []) if isinstance(item, dict)]
    grouped: dict[str, list[tuple[dict, dict]]] = {}
    ball_pitcher_items: list[tuple[dict, dict]] = []
    for ball in balls:
        pitcher = trackman_pitcher_name(ball, None)
        if pitcher != "未辨識投手" and trackman_has_pitch_measurements(ball):
            ball_pitcher_items.append((ball, {}))
    use_ball_pitcher_source = len(ball_pitcher_items) >= max(1, int(len(balls) * 0.5))
    playid_items = trackman_playid_pitch_items(report)
    use_playid_source = (not use_ball_pitcher_source) and len(playid_items) >= max(1, int(len(balls) * 0.25))
    play_items, exact_linked_count, unresolved_play_count = trackman_play_pitch_items(report)
    if use_ball_pitcher_source:
        for ball, play in ball_pitcher_items:
            pitcher = trackman_pitcher_name(ball, play)
            grouped.setdefault(pitcher, []).append((ball, play))
        source_note = (
            f"投手用球數以 TrackMan ball 逐球資料內的投手欄位分組；"
            f"已採用 {len(ball_pitcher_items)}/{len(balls)} 筆有投手姓名與測量值的逐球資料。"
            "速度、轉速、延伸、垂直/水平位移皆直接使用逐球資料。"
        )
    elif use_playid_source:
        for ball, play in playid_items:
            pitcher = trackman_pitcher_name({}, play)
            grouped.setdefault(pitcher, []).append((ball, play))
        source_note = (
            f"投手用球數以 TrackMan ball.playId 對應 plays.playId 後分組；"
            f"已採用 {len(playid_items)}/{len(balls)} 筆有 playId、投手姓名與測量值的逐球資料。"
            "速度、轉速、延伸、垂直/水平位移皆直接使用 ball 逐球資料。"
        )
    elif play_items:
        for ball, play in play_items:
            pitcher = trackman_pitcher_name({}, play)
            grouped.setdefault(pitcher, []).append((ball, play))
        source_note = (
            f"投手用球數以 TrackMan plays.pitcher.name 分組；已補入逐球測量值 {exact_linked_count}/{len(play_items)} 球。"
            "只有成功連到 ball 的資料會用於速度、轉速與 movement，避免 PA 或 play 層級資料污染。"
        )
    else:
        play_map = trackman_play_map(plays)
        linked_count = 0
        for index, ball in enumerate(balls):
            play = trackman_linked_play_at(ball, play_map, plays, index, len(balls))
            if play:
                linked_count += 1
            pitcher = trackman_pitcher_name(ball, play)
            if pitcher == "未辨識投手":
                batter = trackman_batter_name(ball, play)
                if batter != "未辨識打者":
                    pitcher = f"未辨識投手｜打者 {batter}"
            grouped.setdefault(pitcher, []).append((ball, play))
        source_note = (
            f"TrackMan 連結狀態：逐球 {len(balls)} 筆，plays {len(plays)} 筆，成功連到 play 的逐球 {linked_count} 筆。"
            "此場 plays 無法讀到 pitcher.name，因此改用逐球備援分組。"
        )
    if not grouped:
        return "<div class='notice error'>這場資料無法依投手分組，請確認 TrackMan plays 是否有 pitcher 欄位。</div>"
    sections = []
    team_groups: dict[str, list[tuple[str, list[tuple[dict, dict]]]]] = {}
    for pitcher, items in grouped.items():
        team_name = ""
        for ball, play in items:
            team_name = trackman_pitcher_team_for_item(ball, play, session_team_codes)
            if team_name:
                break
        team_groups.setdefault(team_name or "本場投手", []).append((pitcher, items))
    preferred_order = [trackman_team_label(code) for code in session_team_codes]
    team_names = [name for name in preferred_order if name in team_groups]
    team_names.extend(sorted(name for name in team_groups if name not in team_names))
    team_styles = []
    tabs = []
    for index, team_name in enumerate(team_names):
        tab_id = f"tm-team-tab-{index}"
        panel_id = f"tm-team-panel-{index}"
        checked = " checked" if index == 0 else ""
        pitcher_count = len(team_groups.get(team_name, []))
        pitch_count = sum(len(items) for _, items in team_groups.get(team_name, []))
        tabs.append(
            f"<input type='radio' id='{tab_id}' name='tm-team-tab'{checked}>"
            f"<label for='{tab_id}'><strong>{html.escape(team_name)}</strong><span>{pitcher_count} 位投手｜{pitch_count} 球</span></label>"
        )
        team_styles.append(f"#{tab_id}:checked ~ .tm-team-panels #{panel_id}{{display:block}}")
    for index, team_name in enumerate(team_names):
        pitchers = team_groups[team_name]
        sections.append(f"<section class='tm-team-section tm-team-panel' id='tm-team-panel-{index}'><h3>{html.escape(team_name)}</h3>")
        for pitcher, items in sorted(pitchers, key=lambda item: (-len(item[1]), item[0])):
            if use_ball_pitcher_source or use_playid_source:
                display_items = [
                    (ball, play) for ball, play in items
                    if trackman_has_pitch_measurements(ball)
                ]
            else:
                display_items = [
                    (ball, play) for ball, play in items
                    if (
                        ball is not play and trackman_ball_matches_play_exact(ball, play)
                    ) or (
                        ball is play and trackman_has_pitch_measurements(ball)
                    )
                ]
            skipped_play_count = len(items) - len(display_items)
            ball_rows = [trackman_ball_row(ball) for ball, _ in display_items]
            movement_scale = trackman_movement_scale(ball_rows)
            speeds = [row["球速"] for row in ball_rows]
            spins = [row["轉速"] for row in ball_rows]
            extensions = [row["延伸"] for row in ball_rows]
            vbs = [row["垂直位移"] for row in ball_rows]
            hbs = [row["水平位移"] for row in ball_rows]
            avg_speed = trackman_avg(speeds)
            max_speed = max([v for v in speeds if v is not None]) if any(v is not None for v in speeds) else None
            avg_spin = trackman_avg(spins)
            pitch_groups: dict[str, list[dict]] = {}
            for ball, play in display_items:
                pitch_groups.setdefault(trackman_pitch_type(ball, play), []).append(trackman_ball_row(ball))
            mix_rows = []
            for pitch_type, rows in sorted(pitch_groups.items(), key=lambda item: (-len(item[1]), item[0])):
                pct = round(len(rows) / len(display_items) * 100) if display_items else 0
                row_speeds = [safe_float(r["球速"]) for r in rows]
                row_max_speed = max([v for v in row_speeds if v is not None]) if any(v is not None for v in row_speeds) else None
                mix_rows.append(
                    "<tr>"
                    f"<td>{html.escape(pitch_type)}</td><td>{len(rows)}</td><td>{pct}%</td>"
                    f"<td>{fmt_kmh(trackman_avg([r['球速'] for r in rows]))}</td>"
                    f"<td>{fmt_kmh(row_max_speed)}</td>"
                    f"<td>{fmt_integer(trackman_avg([r['轉速'] for r in rows]))}</td>"
                    f"<td>{fmt_number(trackman_avg([r['垂直位移'] for r in rows]), 1)}</td>"
                    f"<td>{fmt_number(trackman_avg([r['水平位移'] for r in rows]), 1)}</td>"
                    "</tr>"
                )
            dots = []
            dot_types = []
            for ball, play in display_items[:160]:
                pitch_type = trackman_pitch_type(ball, play)
                dot_types.append(pitch_type)
                dot = trackman_pitch_dot(trackman_ball_row(ball), pitch_type, movement_scale)
                if dot:
                    dots.append(dot)
            bars = "".join([
                trackman_metric_bar("平均球速 KM/H", mph_to_kmh(avg_speed), "", trackman_percent(avg_speed, 70, 95)),
                trackman_metric_bar("最高球速 KM/H", mph_to_kmh(max_speed), "", trackman_percent(max_speed, 75, 100)),
                trackman_metric_bar("平均轉速", avg_spin, "", trackman_percent(avg_spin, 1500, 2800)),
                trackman_metric_bar("延伸", trackman_avg(extensions), "", trackman_percent(trackman_avg(extensions), 4, 7)),
                trackman_metric_bar("垂直位移", trackman_avg(vbs), "", trackman_percent(trackman_avg(vbs), -80, 40)),
                trackman_metric_bar("水平位移", trackman_avg(hbs), "", trackman_percent(abs(trackman_avg(hbs)) if trackman_avg(hbs) is not None else None, 0, 20)),
            ])
            unresolved = pitcher.startswith("未辨識投手")
            warning = (
                "<div class='notice error' style='margin:0 0 12px'>此組逐球尚未在 TrackMan 原始資料中找到可辨識投手欄位，"
                "不應直接視為單一投手用球數。請下載 TrackMan Excel 查看「欄位診斷」。</div>"
                if unresolved else ""
            )
            source_badge = (
                f"<p class='small'>本卡片以可精準對應的逐球測量值計算；另有 {skipped_play_count} 筆 play 事件沒有可用 ball 測量值，未納入速度、轉速與 movement。</p>"
                if skipped_play_count else ""
            )
            no_metrics = (
                "<div class='notice' style='margin:0 0 12px'>此投手目前只有 play 事件，沒有可精準對應的 TrackMan ball 測量值，因此不顯示垂直 / 水平位移圖表。</div>"
                if not display_items else ""
            )
            sections.append(f"""
            <section class='tm-card' style='min-height:auto'>
              {warning}
              {no_metrics}
              <div class='topline'><div><h3>{html.escape(pitcher)}</h3></div>
              <div class='row' style='margin-top:0'><span class='pill'>{len(display_items)} 球</span><span class='pill'>{len(pitch_groups)} 球種</span></div></div>
              {source_badge}
              <div class='tm-stat-grid'>
                <div><strong>{len(display_items)}</strong><span>球數</span></div>
                <div><strong>{fmt_kmh(avg_speed)}</strong><span>平均球速 KM/H</span></div>
                <div><strong>{fmt_kmh(max_speed)}</strong><span>最快 KM/H</span></div>
                <div><strong>{fmt_integer(avg_spin)}</strong><span>平均轉速</span></div>
              </div>
              <div class='tm-split-view'>
                <div>
                  <div class='tablebox'><table><thead><tr><th>球種</th><th>球數</th><th>使用率</th><th>均速 KM/H</th><th>最快 KM/H</th><th>轉速</th><th>垂直位移</th><th>水平位移</th></tr></thead><tbody>{''.join(mix_rows) or '<tr><td colspan="8">尚無可整理球路</td></tr>'}</tbody></table></div>
                  <div class='tm-bars'>{bars}</div>
                </div>
                <div><h4>Pitch Movement</h4><div class='tm-zone'><div class='tm-cross-x'></div><div class='tm-cross-y'></div>{trackman_zone_axis_html(movement_scale)}{''.join(dots)}</div>{trackman_pitch_legend(dot_types)}<p class='small'>刻度依本投手資料自動調整。</p></div>
              </div>
            </section>
            """)
        sections.append("</section>")
    extra = f"；另有 {unresolved_play_count} 筆 play 未帶 pitcher.name，已排除於投手卡片之外" if play_items and unresolved_play_count else ""
    quality = (
        f"<div class='notice' style='margin-top:0'>TrackMan 連結狀態：逐球 {len(balls)} 筆，plays {len(plays)} 筆。"
        f"{html.escape(source_note + extra)}</div>"
    )
    team_switcher = (
        f"<style>{''.join(team_styles)}</style><div class='tm-team-tabs'>{''.join(tabs)}"
        f"<div class='tm-team-panels' style='grid-column:1/-1'>{''.join(sections)}</div></div>"
        if tabs else f"<div class='dashboard-grid' style='grid-template-columns:1fr'>{''.join(sections)}</div>"
    )
    return f"{quality}{team_switcher}"


def trackman_result_html(state: AppState) -> str:
    if not state.trackman_report:
        return ""
    active_class = " active" if state.last_mode == "trackman" else ""
    session = state.trackman_report.get("session", {})
    title = trackman_session_label(session) or state.trackman_session_id
    role = state.trackman_report.get("player_role", state.trackman_player_role)
    main_panel = (
        trackman_batter_report_html(state.trackman_report, state.trackman_player_query)
        if role == "batter" else
        trackman_pitcher_scouting_html(state.trackman_report, state.trackman_player_query)
    )
    result_note = (
        "選手報告模式：打者｜PR 值以本次掃到的 TrackMan 聯盟樣本比較。"
        if role == "batter" else
        "選手報告模式：投手｜Pitcher Profile、Movement、Location、Count、左右打、Sequence、Trend 與 Scouting Report。"
    )
    warnings = state.trackman_report.get("warnings", [])
    warning_html = "".join(f"<div class='notice warn'>{html.escape(str(item))}</div>" for item in warnings if item)
    return f"""
    <section class='card result-panel{active_class}' data-result-mode='trackman'>
      <div class='topline'><div><h2>選手 TRACKMAN 數據報告</h2><p class='small'>{html.escape(title)}｜{html.escape(result_note)}</p></div></div>
      {warning_html}
      {main_panel}
    </section>"""


def query_view(state: AppState) -> bytes:
    q = state.last_query
    active_mode = state.last_mode if state.last_mode in {"home", "matchup", "starter", "hawks", "dashboard"} else "home"
    def active(name: str) -> str:
        return " active" if active_mode == name else ""
    try:
        roster = state.client.load_active_roster()
        roster_data = roster_json(roster)
        roster_status = f"現役名單已載入：{len(roster.players)} 人，更新時間 {time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(roster.loaded_at))}"
    except Exception as exc:
        roster = Roster([], time.time())
        roster_data = "[]"
        roster_status = f"無法載入現役球員清單，可改用手動姓名備援。原因：{exc}"
    alert = ""
    if state.error:
        alert = f"<div class='notice error'>{html.escape(state.error)}</div>"
    elif state.message:
        alert = f"<div class='notice ok'>{html.escape(state.message)}</div>"
    notes = "".join(f"<li>{html.escape(note)}</li>" for note in state.notes)
    note_block = f"<div class='notice'><strong>姓名提醒</strong><ul>{notes}</ul></div>" if notes else ""
    debug_link = (
        "<a class='button secondary' href='/debug.zip'>下載診斷檔</a>"
        if state.client.debug_reports else ""
    )
    result_block = ""
    if state.results:
        result_block = f"""
        <section class='card result-panel{active('matchup')}' data-result-mode='matchup'><div class='topline'><div><h2>查詢結果</h2><p class='small'>每組打者 × 投手分別加總一、二軍例行賽；未曾對戰的組合已自動略過。</p></div><div class='row' style='margin-top:0'><a class='button secondary' href='/download.csv'>下載 CSV</a><a class='button secondary' href='/download.xls'>下載彩色 Excel</a><a class='button secondary' href='/debug.zip'>下載診斷檔</a></div></div>
        {note_block}{results_table(state.results)}</section>"""
    hawks_result = ""
    if state.hawks_results or state.hawks_pitching_results or state.season_pitching_results:
        parts = []
        if state.hawks_results:
            label = {"season": "整季", "last5": "近五場", "last10": "近十場"}.get(state.hawks_period, "")
            league_label = "一軍例行賽" if state.hawks_kind == "A" else "二軍例行賽"
            situation = "得點圈 " if state.hawks_risp else ""
            range_text = f"｜{html.escape(state.hawks_range)}" if state.hawks_range else ""
            parts.append(f"""<section><div class='topline'><div><h2>台鋼雄鷹 {league_label} {situation}{label}打擊成績{range_text}</h2><p class='small'>已依打數由高至低排序，打擊率 .269 以上以黃色標示。</p></div><div class='row' style='margin-top:0'><a class='button secondary' href='/hawks.csv'>下載分組 CSV</a><a class='button secondary' href='/hawks.xls'>下載含色彩分組 Excel</a></div></div>{hawks_table(state.hawks_results)}</section>""")
        if state.hawks_pitching_results:
            parts.append(f"""<section style='margin-top:{'0' if not state.hawks_results else '28px'}'><div class='topline'><div><h2>台鋼投手 {state.hawks_pitching_year} 年一軍例行賽對五隊投球成績</h2><p class='small'>依官方已完成盒分數彙整；網頁與 Excel 以投手優先排列，被上壘率採 WHIP（H+BB ÷ IP）。</p></div><div class='row' style='margin-top:0'><a class='button secondary' href='/hawks-pitching.xls'>下載彩色 Excel</a></div></div>{hawks_pitching_table(state.hawks_pitching_results)}</section>""")
        if state.season_pitching_results:
            team_label = TEAM_SHORT_NAMES.get(state.season_pitching_team, PUBLIC_TEAMS.get(state.season_pitching_team, "球隊"))
            level_label = "一軍" if state.season_pitching_kind == "A" else "二軍"
            margin_top = "0" if not (state.hawks_results or state.hawks_pitching_results) else "28px"
            parts.append(f"""<section style='margin-top:{margin_top}'><div class='topline'><div><h2>{html.escape(team_label)}投手 {state.season_pitching_year} 年{level_label}例行賽整季成績</h2><p class='small'>依官方已完成盒分數彙整；被上壘率採 WHIP（H+BB ÷ IP），可用球隊、年度與一二軍例行賽分開查詢。</p></div><div class='row' style='margin-top:0'><a class='button secondary' href='/season-pitching.xls'>下載彩色 Excel</a></div></div>{season_pitching_table(state.season_pitching_results)}</section>""")
        hawks_result = f"<section class='card result-panel{active('hawks')}' data-result-mode='hawks'>{''.join(parts)}</section>"
    starter_result = ""
    if state.starter_results:
        pitcher_name = state.starter_results[0].get("pitcher", state.starter_pitcher)
        starter_result = f"""<section class='card result-panel{active('starter')}' data-result-mode='starter'><div class='topline'><div><h2>{html.escape(str(pitcher_name))}｜先發投手報告</h2><p class='small'>上方為生涯對戰本次勾選的台鋼打者；下方依官方打擊習慣加總生涯左右打。</p></div><div class='row' style='margin-top:0'><a class='button secondary' href='/starter.csv'>下載 CSV</a><a class='button secondary' href='/starter.xls'>下載彩色 Excel</a></div></div>
        <h3>{html.escape(str(pitcher_name))}生涯對戰所選台鋼打者</h3>{starter_matchup_table(state.starter_matchups) if state.starter_matchups else '<p class="small">目前沒有對戰紀錄。</p>'}
        <h3 style='margin-top:28px'>{html.escape(str(pitcher_name))}生涯對戰左右打</h3>{starter_matchup_table(state.starter_results)}</section>"""
    pregame_result = ""
    cache_status = PERSISTENT_PUBLIC_CACHE.status()
    cache_updated = (
        time.strftime("%Y/%m/%d %H:%M", time.localtime(float(cache_status["newest"])))
        if cache_status["newest"] else "尚未建立"
    )
    with GLOBAL_PITCHER_REPORT_CACHE_LOCK:
        report_cache_count = len(GLOBAL_PITCHER_REPORT_CACHE)
    with GLOBAL_COMMAND_CENTER_CACHE_LOCK:
        command_cache_count = len(GLOBAL_COMMAND_CENTER_CACHE)
    with GLOBAL_BOX_SCORE_CACHE_LOCK:
        memory_box_count = len(GLOBAL_BOX_SCORE_CACHE)
    report_items = []
    if state.results:
        report_items.append(("生涯投打對戰", f"{len(state.results)} 組有效對戰", "/download.xls"))
    if state.starter_results:
        report_items.append(("先發投手報告", str(state.starter_results[0].get("pitcher", "已完成")), "/starter.xls"))
    if state.hawks_results:
        report_items.append(("台鋼區間打擊", f"{len(state.hawks_results)} 位打者", "/hawks.xls"))
    if state.hawks_pitching_results:
        report_items.append(("台鋼投手對五隊", f"{len(state.hawks_pitching_results)} 筆投手對戰", "/hawks-pitching.xls"))
    if state.season_pitching_results:
        report_items.append(("投手整季成績", f"{len(state.season_pitching_results)} 位投手", "/season-pitching.xls"))
    if state.dashboard_data:
        report_items.append(("戰情中心近況打擊", PUBLIC_TEAMS.get(state.dashboard_team, "已完成"), "/dashboard.xls"))
    report_center = (
        "".join(
            f"<div class='report-item ready'><span>已產生</span><strong>{html.escape(title)}</strong>"
            f"<small>{html.escape(detail)}</small><div style='margin-top:10px'><a class='button secondary' href='{url}'>下載 Excel</a></div></div>"
            for title, detail, url in report_items
        )
        if report_items else "<div class='report-empty'>本次登入尚未產生報告；完成查詢後，下載入口會集中顯示在這裡。</div>"
    )
    body = f"""
    {sharing_notice()}{alert}
    <nav class='mode-tabs' aria-label='功能選單'>
      <button type='button' class='mode-tab{active('home')}' data-mode='home'><span><span class='tab-no'>HOME</span><span class='tab-label'>首頁</span></span></button>
      <button type='button' class='mode-tab{active('matchup')}' data-mode='matchup'><span><span class='tab-no'>MATCHUP</span><span class='tab-label'>投打對戰</span></span></button>
      <button type='button' class='mode-tab{active('starter')}' data-mode='starter'><span><span class='tab-no'>STARTER</span><span class='tab-label'>先發報告</span></span></button>
      <button type='button' class='mode-tab{active('hawks')}' data-mode='hawks'><span><span class='tab-no'>HAWKS</span><span class='tab-label'>台鋼數據</span></span></button>
      <button type='button' class='mode-tab{active('dashboard')}' data-mode='dashboard'><span><span class='tab-no'>HUB</span><span class='tab-label'>戰情中心</span></span></button>
    </nav>
    <section class='card tool-panel{active('home')}' id='homeTool'>
      <div class='home-overview'>
        <div class='home-lead'><span class='eyebrow'>TSG SCOUTING DESK</span><h2>今天要先看哪一份資料？</h2>
          <p>常用工作集中在首頁；只有點選功能後才讀取官方資料，避免不必要的網路查詢。</p>
          <div class='perf-strip'>
            <div><strong>{report_cache_count}</strong><span>投手報表快取</span></div>
            <div><strong>{command_cache_count}</strong><span>戰情中心快取</span></div>
            <div><strong>{memory_box_count}</strong><span>記憶體盒分數</span></div>
          </div>
          <div class='module-group'>
            <div class='module-group-title'>賽前工作</div>
            <div class='quick-grid'>
              <button type='button' class='quick-card' data-open-mode='dashboard'><b>球隊戰情中心</b><small>賽程、今年對台鋼打擊、近況與牛棚可用性。</small></button>
              <button type='button' class='quick-card' data-open-mode='starter'><b>先發投手報告</b><small>先發投手對台鋼打者，並拆分左右打。</small></button>
              <button type='button' class='quick-card' data-open-mode='matchup'><b>生涯投打對戰</b><small>批次選擇投手與打者，產出彩色 Excel。</small></button>
            </div>
          </div>
          <div class='module-group'>
            <div class='module-group-title'>球隊與選手追蹤</div>
            <div class='quick-grid'>
              <button type='button' class='quick-card' data-open-mode='hawks'><b>台鋼區間數據</b><small>整季、近五場、近十場與得點圈打擊。</small></button>
              <button type='button' class='quick-card' data-open-mode='hawks'><b>投手整季成績</b><small>依球隊、年度與一二軍例行賽查詢投手成績。</small></button>
              <button type='button' class='quick-card' data-open-mode='dashboard'><b>近況與牛棚</b><small>快速檢查對手近況、牛棚負荷與資料品質。</small></button>
            </div>
          </div>
        </div>
        <aside class='cache-card'><span class='eyebrow'>DATA HEALTH</span><h3>資料快取狀態</h3>
          <div class='cache-stat'><div><strong>{cache_status['boxes']}</strong><span>已完成盒分數</span></div><div><strong>{cache_status['schedules']}</strong><span>球季賽程</span></div></div>
          <p class='small'>最新更新：{html.escape(cache_updated)}</p>
          <p class='small'>賽程每小時檢查異動；已完成比賽採增量保存。快取每 6 小時檢查一次，超過 {cache_status['cleanup_days']} 天自動清除。</p>
          <form method='post' action='/cache-clear'><button type='submit' class='secondary'>立即清理快取</button></form>
        </aside>
      </div>
      <div class='report-center'><div class='section-title'><div><span class='eyebrow'>REPORT CENTER</span><h3>本次工作階段報告</h3></div><span class='small'>只顯示已完成、可下載的內容</span></div><div class='report-list'>{report_center}</div></div>
    </section>
    <section class='card tool-panel{active('matchup')}' id='matchupTool'><div class='topline'><h2>生涯投打對戰</h2><span class='pill'>已登入</span></div>
    <p class='small'>{html.escape(roster_status)}</p>
    <form method='post' action='/query' id='queryForm'><p class='small'>單次最多 200 組投打組合；相同條件再次查詢會直接使用快取。</p><div class='grid'>
      <div class='full'><label>年度</label><div class='grid'><input name='year_start' type='number' min='1990' max='2026' value='{html.escape(q['year_start'])}' required><input name='year_end' type='number' min='1990' max='2026' value='{html.escape(q['year_end'])}' required></div></div>
      <div class='full'><details class='selector-panel' id='pitcherPanel' open><summary><span>選擇投手</span><span class='count' id='pitcherSummary'>尚未選擇</span></summary><div class='selector-body'>
        <label>投手球隊</label><div class='team-grid'>{team_cards('pitcher', q.get('pitcher_team', ''))}</div>
        <div class='toolbar'><label style='margin:0'>投手清單</label><div class='picker-actions'><button type='button' class='mini-button' data-select-first='pitcher'>勾選本隊全部一軍</button><button type='button' class='mini-button clear' data-clear-kind='pitcher'>清除</button></div><span class='count' id='pitcherCount'>已選 0 位</span></div><input id='pitcherFilter' class='roster-filter' type='search' placeholder='搜尋投手姓名或背號' autocomplete='off'><div class='picker' id='pitcherList'><p class='small'>請先選擇投手球隊。</p></div>
        <button type='button' class='done-picker' data-done='pitcher'>完成投手選擇並收合</button>
      </div></details></div>
      <div class='full'><details class='selector-panel' id='hitterPanel' open><summary><span>選擇打者</span><span class='count' id='hitterSummary'>尚未選擇</span></summary><div class='selector-body'>
        <label>打者球隊</label><div class='team-grid'>{team_cards('hitter', q.get('hitter_team', ''))}</div>
        <p class='small'>包含目前在職捕手、內野手、外野手。</p>
        <div class='toolbar'><label style='margin:0'>打者清單</label><div class='picker-actions'><button type='button' class='mini-button' data-select-first='hitter'>勾選本隊全部一軍</button><button type='button' class='mini-button clear' data-clear-kind='hitter'>清除</button></div><span class='count' id='hitterCount'>已選 0 位</span></div><input id='hitterFilter' class='roster-filter' type='search' placeholder='搜尋打者姓名或背號' autocomplete='off'><div class='picker' id='hitterList'><p class='small'>請先選擇打者球隊。</p></div>
        <button type='button' class='done-picker' data-done='hitter'>完成打者選擇並收合</button>
      </div></details></div>
      <input type='hidden' name='pitcher_team' id='pitcherTeam' value='{html.escape(q.get('pitcher_team', ''))}'>
      <input type='hidden' name='hitter_team' id='hitterTeam' value='{html.escape(q.get('hitter_team', ''))}'>
      <input type='hidden' name='pitcher_accounts' id='pitcherAccounts'>
      <input type='hidden' name='hitter_accounts' id='hitterAccounts'>
      <div class='full'><details><summary>手動姓名備援</summary><div class='grid' style='margin-top:12px'>
        <div><label>打者姓名</label><input name='hitter' value='{html.escape(q['hitter'])}'></div>
        <div class='full'><label>投手名單</label><textarea name='pitchers' placeholder='每行一位，或用逗號分隔'>{html.escape(q['pitchers'])}</textarea><p class='small'>若上方清單無法載入，才使用這裡手動輸入。</p></div>
      </div></details></div>
    </div><div class='row'><button type='submit'>查詢並加總</button><span class='count' id='comboCount'>共 0 組</span><a class='button secondary' href='/logout'>登出</a>{debug_link}</div>
    <div class='progress-wrap' id='progressWrap'><div class='progress-track'><div class='progress-bar' id='progressBar'></div></div><div class='progress-text' id='progressText'>準備查詢…</div></div></form></section>
    <script>
    const roster = {roster_data};
    const teamOrder = {json.dumps(list(PUBLIC_TEAMS), ensure_ascii=False)};
    const battingPositions = new Set(["捕手","內野手","外野手"]);
    function avatarStyle(player) {{
      const teamIndex = Math.max(0, teamOrder.indexOf(player.team));
      const roleY = player.position === "投手" ? 0 : (player.position === "捕手" ? 50 : 100);
      return `--avatar-x:${{teamIndex * 20}}%;--avatar-y:${{roleY}}%`;
    }}
    const selected = {{
      pitcher: new Set({json.dumps([value for value in q.get('pitcher_accounts', '').split(',') if value])}),
      hitter: new Set({json.dumps([value for value in q.get('hitter_accounts', '').split(',') if value])})
    }};
    function render(kind) {{
      const team = document.getElementById(kind + "Team").value;
      const box = document.getElementById(kind + "List");
      const filter = document.getElementById(kind + "Filter").value.trim().replace(/^#/, "").toLowerCase();
      const allowed = kind === "pitcher" ? (p) => p.position === "投手" : (p) => battingPositions.has(p.position);
      const players = roster.filter(p => p.team === team && allowed(p) && (!filter || p.name.toLowerCase().includes(filter) || String(p.number || "").includes(filter)));
      if (!team) {{ box.innerHTML = "<p class='small'>請先選擇" + (kind === "pitcher" ? "投手" : "打者") + "球隊。</p>"; update(kind); return; }}
      if (!players.length) {{ box.innerHTML = "<p class='small'>沒有符合搜尋條件的球員；已勾選名單不受影響。</p>"; update(kind); return; }}
      box.innerHTML = players.map(p => `<label class="check"><input type="checkbox" value="${{p.account}}" data-kind="${{kind}}"><span class="player-avatar" style="${{avatarStyle(p)}}" aria-hidden="true"></span><span class="player-copy">${{p.number ? "#" + p.number + " " : ""}}${{p.name}}<br><span class="muted">${{p.level}}｜${{p.position}}</span></span></label>`).join("");
      box.querySelectorAll("input").forEach(input => {{
        input.checked = selected[kind].has(input.value);
        input.addEventListener("change", () => {{
          if (input.checked) selected[kind].add(input.value); else selected[kind].delete(input.value);
          update(kind);
        }});
      }});
      update(kind);
    }}
    function update(kind) {{
      document.getElementById(kind + "Accounts").value = Array.from(selected[kind]).join(",");
      document.getElementById(kind + "Count").textContent = "已選 " + selected[kind].size + " 位";
      const teamCode = document.getElementById(kind + "Team").value;
      const teamName = (document.querySelector(`.team-card[data-kind="${{kind}}"][data-team="${{teamCode}}"] span:last-child`) || {{textContent:""}}).textContent;
      document.getElementById(kind + "Summary").textContent = selected[kind].size ? teamName + "｜已選 " + selected[kind].size + " 位" : "尚未選擇";
      document.getElementById("comboCount").textContent = "共 " + (selected.pitcher.size * selected.hitter.size) + " 組（上限 200）";
    }}
    document.querySelectorAll(".team-card[data-kind]").forEach(card => card.addEventListener("click", () => {{
      const kind = card.dataset.kind;
      const input = document.getElementById(kind + "Team");
      if (input.value !== card.dataset.team) selected[kind].clear();
      input.value = card.dataset.team;
      document.getElementById(kind + "Filter").value = "";
      document.querySelectorAll(`.team-card[data-kind="${{kind}}"]`).forEach(item => {{
        const active = item === card; item.classList.toggle("selected", active); item.setAttribute("aria-pressed", active ? "true" : "false");
      }});
      document.getElementById(kind + "Panel").open = true;
      render(kind);
    }}));
    document.querySelectorAll("[data-done]").forEach(button => button.addEventListener("click", () => {{
      const kind = button.dataset.done;
      if (!selected[kind].size) {{ alert("請至少選擇一位" + (kind === "pitcher" ? "投手" : "打者") + "。"); return; }}
      update(kind); document.getElementById(kind + "Panel").open = false;
    }}));
    document.querySelectorAll("[data-select-first]").forEach(button => button.addEventListener("click", () => {{
      const kind = button.dataset.selectFirst;
      const team = document.getElementById(kind + "Team").value;
      if (!team) {{ alert("請先選擇球隊。"); return; }}
      const allowed = kind === "pitcher" ? (p) => p.position === "投手" : (p) => battingPositions.has(p.position);
      selected[kind].clear();
      roster.filter(p => p.team === team && p.level === "一軍" && allowed(p)).forEach(p => selected[kind].add(p.account));
      render(kind);
    }}));
    document.querySelectorAll("[data-clear-kind]").forEach(button => button.addEventListener("click", () => {{
      const kind = button.dataset.clearKind;
      selected[kind].clear(); render(kind);
    }}));
    document.getElementById("pitcherFilter").addEventListener("input", () => render("pitcher"));
    document.getElementById("hitterFilter").addEventListener("input", () => render("hitter"));
    document.getElementById("queryForm").addEventListener("submit", async (event) => {{
      update("pitcher"); update("hitter");
      if (selected.pitcher.size * selected.hitter.size > 200) {{ event.preventDefault(); alert("單次最多查詢 200 組投打對戰，請減少選取人數。"); return; }}
      event.preventDefault();
      const wrap=document.getElementById("progressWrap"), bar=document.getElementById("progressBar"), text=document.getElementById("progressText"); wrap.style.display="block";
      const poll=setInterval(async()=>{{try{{const p=await (await fetch('/progress')).json(); const pct=p.total?Math.round(p.done*100/p.total):0; bar.style.width=pct+'%'; text.textContent=(p.label||'準備查詢…')+'｜'+p.done+' / '+p.total+'（'+pct+'%）';}}catch(e){{}}}},500);
      try {{ await fetch('/query',{{method:'POST',headers:{{'Content-Type':'application/x-www-form-urlencoded'}},body:new URLSearchParams(new FormData(event.target))}}); }} finally {{ clearInterval(poll); location.reload(); }}
    }});
    render("pitcher"); render("hitter");
    if (selected.pitcher.size) document.getElementById("pitcherPanel").open = false;
    if (selected.hitter.size) document.getElementById("hitterPanel").open = false;
    </script>
    <section class='card tool-panel{active('starter')}' id='starterTool'><div class='topline'><h2>先發投手報告</h2><span class='pill'>生涯左右打</span></div>
      <p class='small'>輸入投手後，台鋼目前一軍打者會預設勾選；也可搜尋並加入二軍或尚未更新至一軍名單的現役選手。</p>
      <form method='post' action='/starter' id='starterForm'><div class='grid'>
        <div class='full'><label>投手姓名或背號</label><div class='player-search'><input name='pitcher_name' id='starterName' placeholder='輸入姓名，例如「曾」；或輸入背號，例如「42」' autocomplete='off' required autofocus><input type='hidden' name='pitcher_account' id='starterAccount'><div class='player-suggestions' id='starterSuggestions' role='listbox'></div></div><p class='small'>輸入姓名任一字或背號即可顯示現役投手建議；點選後會使用正式人員編號查詢。</p></div>
        <div><label>起始年度</label><input name='year_start' type='number' min='1990' max='2026' value='{html.escape(state.starter_year_start)}' required></div>
        <div><label>結束年度</label><input name='year_end' type='number' min='1990' max='2026' value='{html.escape(state.starter_year_end)}' required></div>
        <div class='full'><details class='selector-panel' open><summary><span>選擇台鋼對戰打者</span><span class='count' id='starterHitterCount'>已選 0 位</span></summary><div class='selector-body'>
          <div class='toolbar'><label style='margin:0'>台鋼現役一、二軍野手</label><div class='picker-actions'><button type='button' class='mini-button' id='starterSelectFirst'>重選目前一軍</button><button type='button' class='mini-button clear' id='starterClearHitters'>清除</button></div></div>
          <input id='starterHitterFilter' class='roster-filter' type='search' placeholder='搜尋姓名或背號，例如：曾、1、#24' autocomplete='off'>
          <div class='picker starter-hitter-picker' id='starterHitterList'></div>
          <input type='hidden' name='starter_hitter_accounts' id='starterHitterAccounts'>
          <p class='small'>一軍選手預設勾選；二軍選手可自行加入。搜尋不會取消目前已勾選的選手。</p>
        </div></details></div>
      </div><div class='row'><button type='submit'>產生先發投手報告</button></div></form>
    </section>
    <script>
    (() => {{
      const nameInput = document.getElementById('starterName');
      const accountInput = document.getElementById('starterAccount');
      const suggestionBox = document.getElementById('starterSuggestions');
      const pitchers = roster.filter(player => player.position === '投手');
      const starterHitters = roster.filter(player => player.team === 'AKP' && battingPositions.has(player.position));
      const starterSelected = new Set({json.dumps(state.starter_hitter_accounts, ensure_ascii=False)});
      if (!starterSelected.size) starterHitters.filter(player => player.level === '一軍').forEach(player => starterSelected.add(player.account));
      const hitterFilter = document.getElementById('starterHitterFilter');
      const hitterList = document.getElementById('starterHitterList');
      const hitterAccounts = document.getElementById('starterHitterAccounts');
      const hitterCount = document.getElementById('starterHitterCount');
      let shown = [], focused = -1;
      function syncStarterHitters() {{
        hitterAccounts.value = Array.from(starterSelected).join(',');
        hitterCount.textContent = '已選 ' + starterSelected.size + ' 位';
      }}
      function drawStarterHitters() {{
        const raw = hitterFilter.value.trim().replace(/^#/, '').toLowerCase();
        const visible = starterHitters.filter(player => !raw || player.name.toLowerCase().includes(raw) || String(player.number || '').includes(raw));
        hitterList.innerHTML = visible.length ? visible.map(player => `<label class="check"><input type="checkbox" value="${{player.account}}"><span class="player-avatar" style="${{avatarStyle(player)}}" aria-hidden="true"></span><span class="player-copy">${{player.number ? '#' + player.number + ' ' : ''}}${{player.name}}<br><span class="muted">${{player.level}}｜${{player.position}}</span></span></label>`).join('') : "<p class='small'>沒有符合搜尋條件的台鋼野手；已勾選名單不受影響。</p>";
        hitterList.querySelectorAll('input').forEach(input => {{
          input.checked = starterSelected.has(input.value);
          input.addEventListener('change', () => {{ if (input.checked) starterSelected.add(input.value); else starterSelected.delete(input.value); syncStarterHitters(); }});
        }});
        syncStarterHitters();
      }}
      function choose(player) {{
        nameInput.value = player.name;
        accountInput.value = player.account;
        suggestionBox.classList.remove('open');
        suggestionBox.innerHTML = '';
        shown = []; focused = -1;
      }}
      function drawSuggestions() {{
        const raw = nameInput.value.trim();
        accountInput.value = '';
        focused = -1;
        if (!raw) {{ suggestionBox.classList.remove('open'); suggestionBox.innerHTML = ''; return; }}
        const numberQuery = raw.replace(/^#/, '');
        const isNumberOnly = /^#?\\d+$/.test(raw);
        shown = pitchers.filter(player => {{
          const number = String(player.number || '').replace(/^#/, '');
          if (isNumberOnly) return number === numberQuery;
          return player.name.includes(raw);
        }}).sort((a, b) => {{
          if (isNumberOnly) return String(a.number || '').localeCompare(String(b.number || ''), 'zh-Hant', {{numeric:true}});
          const aPrefix = a.name.startsWith(raw) ? 0 : 1, bPrefix = b.name.startsWith(raw) ? 0 : 1;
          if (aPrefix !== bPrefix) return aPrefix - bPrefix;
          if (a.level !== b.level) return a.level === '一軍' ? -1 : 1;
          return a.name.localeCompare(b.name, 'zh-Hant');
        }}).slice(0, 14);
        if (!shown.length) {{
          suggestionBox.innerHTML = "<div class='no-suggestion'>沒有符合的現役投手；仍可輸入完整正式姓名查詢歷史球員。</div>";
        }} else {{
          suggestionBox.innerHTML = shown.map((player, index) => {{
            return `<button type="button" class="player-suggestion" data-player-index="${{index}}" role="option"><span class="suggestion-player"><span class="player-avatar small-avatar" style="${{avatarStyle(player)}}" aria-hidden="true"></span><span class="suggestion-name">${{player.number ? '#' + player.number + ' ' : ''}}${{player.name}}</span></span><span class="suggestion-meta">${{player.team_name}}｜${{player.level}}</span></button>`;
          }}).join('');
          suggestionBox.querySelectorAll('[data-player-index]').forEach(button => button.addEventListener('click', () => choose(shown[Number(button.dataset.playerIndex)])));
        }}
        suggestionBox.classList.add('open');
      }}
      nameInput.addEventListener('input', drawSuggestions);
      hitterFilter.addEventListener('input', drawStarterHitters);
      document.getElementById('starterSelectFirst').addEventListener('click', () => {{ starterSelected.clear(); starterHitters.filter(player => player.level === '一軍').forEach(player => starterSelected.add(player.account)); drawStarterHitters(); }});
      document.getElementById('starterClearHitters').addEventListener('click', () => {{ starterSelected.clear(); drawStarterHitters(); }});
      document.getElementById('starterForm').addEventListener('submit', event => {{ syncStarterHitters(); if (!starterSelected.size) {{ event.preventDefault(); alert('請至少選擇一位台鋼打者。'); }} }});
      nameInput.addEventListener('focus', () => {{ if (nameInput.value.trim()) drawSuggestions(); }});
      nameInput.addEventListener('keydown', event => {{
        if (!shown.length || !suggestionBox.classList.contains('open')) return;
        if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {{
          event.preventDefault();
          focused = event.key === 'ArrowDown' ? (focused + 1) % shown.length : (focused - 1 + shown.length) % shown.length;
          suggestionBox.querySelectorAll('.player-suggestion').forEach((item, index) => item.classList.toggle('focused', index === focused));
        }} else if (event.key === 'Enter' && focused >= 0) {{
          event.preventDefault(); choose(shown[focused]);
        }} else if (event.key === 'Escape') {{
          suggestionBox.classList.remove('open');
        }}
      }});
      document.addEventListener('click', event => {{ if (!event.target.closest('.player-search')) suggestionBox.classList.remove('open'); }});
      drawStarterHitters();
    }})();
    </script>
    <section class='card tool-panel{active('hawks')}' id='hawksTool'><h2>台鋼雄鷹區間資料</h2><p class='small'>查詢台鋼打擊區間，或彙整台鋼投手今年對其他五隊的投球成績。</p>
      <h3>台鋼雄鷹區間打擊成績</h3>
      <form method='post' action='/hawks'><div class='grid'><div><label>球季</label><input name='year' type='number' min='2022' max='2026' value='2026'></div><div><label>賽事層級</label><select name='kind'><option value='A'{' selected' if state.hawks_kind == 'A' else ''}>一軍例行賽</option><option value='D'{' selected' if state.hawks_kind == 'D' else ''}>二軍例行賽</option></select></div><div><label>查詢區間</label><select name='period'><option value='season'{' selected' if state.hawks_period in {'', 'season'} else ''}>整季</option><option value='last5'{' selected' if state.hawks_period == 'last5' else ''}>近五場</option><option value='last10'{' selected' if state.hawks_period == 'last10' else ''}>近十場</option></select></div><div><label class='toggle'><input type='checkbox' name='risp' value='1'{' checked' if state.hawks_risp else ''}> 僅計算得點圈打擊（二壘或三壘有人）</label></div></div><div class='row'><button type='submit'>查詢台鋼打擊</button>{debug_link}</div></form>
      <div style='margin-top:26px;padding-top:20px;border-top:1px solid #d7e5dc'>
        <h3>球隊投手整季成績</h3>
        <p class='small'>可分開查詢一軍、二軍例行賽；留空投手欄位會列出該隊全部投手。</p>
        <form method='post' action='/season-pitching'>
          <div class='grid'>
            <div><label>球隊</label><select name='team' required>{team_options(state.season_pitching_team)}</select></div>
            <div><label>球季</label><input name='year' type='number' min='2022' max='2026' value='{html.escape(str(state.season_pitching_year))}'></div>
            <div><label>賽事層級</label><select name='kind'><option value='A'{' selected' if state.season_pitching_kind == 'A' else ''}>一軍例行賽</option><option value='D'{' selected' if state.season_pitching_kind == 'D' else ''}>二軍例行賽</option></select></div>
            <div class='full'><label>投手姓名或背號（可留空）</label><textarea name='pitchers' rows='3' placeholder='例如：17、後勁、林詩翔；每行一位或用逗號分隔'>{html.escape(state.season_pitching_pitchers)}</textarea><p class='small'>若只想查特定投手，可輸入姓名或背號；若要查全隊請留空。</p></div>
          </div>
          <div class='row'><button type='submit'>查詢投手整季成績</button></div>
        </form>
      </div>
      <div style='margin-top:26px;padding-top:20px;border-top:1px solid #d7e5dc'>
        <h3>台鋼投手今年對其他五隊投球成績</h3>
        <p class='small'>從官方已完成一軍例行賽盒分數彙整，包含勝敗、防禦率、WHIP、局數、被安打、全壘打與保送。</p>
        <form method='post' action='/hawks-pitching'>
          <div class='grid'>
            <div><label>球季</label><input name='year' type='number' min='2022' max='2026' value='{html.escape(str(state.hawks_pitching_year))}'></div>
            <div class='full'><label>投手姓名或背號</label><div class='player-search'><input id='hawksPitcherSearch' placeholder='輸入姓名，例如「後」；或輸入背號，例如「17」' autocomplete='off'><div class='player-suggestions' id='hawksPitcherSuggestions' role='listbox'></div></div><input type='hidden' name='pitchers' id='hawksPitchers'><div class='selected-player-list' id='hawksPitcherSelected'></div><p class='small'>輸入姓名任一字或背號即可顯示台鋼現役投手建議；點選後加入查詢名單。留空則查詢全部台鋼投手。</p></div>
          </div>
          <div class='row'><button type='submit'>查詢台鋼投手對五隊</button></div>
        </form>
        <script>
        (() => {{
          const input = document.getElementById('hawksPitcherSearch');
          const suggestions = document.getElementById('hawksPitcherSuggestions');
          const hidden = document.getElementById('hawksPitchers');
          const selectedBox = document.getElementById('hawksPitcherSelected');
          const form = input.closest('form');
          const hawksPitchers = roster.filter(player => player.team === 'AKP' && player.position === '投手');
          const selected = [];
          let shown = [], focused = -1;
          function label(player) {{ return `${{player.number ? '#' + player.number + ' ' : ''}}${{player.name}}`; }}
          function sync() {{
            hidden.value = selected.map(player => player.raw || player.name).join('\\n');
            selectedBox.innerHTML = selected.length
              ? selected.map((player, index) => `<span class="selected-chip"><span>${{label(player)}}</span><button type="button" data-remove="${{index}}" aria-label="移除 ${{player.name}}">×</button></span>`).join('')
              : "<span class='selected-empty'>尚未指定投手；直接查詢會列出全部台鋼投手。</span>";
            selectedBox.querySelectorAll('[data-remove]').forEach(button => button.addEventListener('click', () => {{
              selected.splice(Number(button.dataset.remove), 1);
              sync();
            }}));
          }}
          function addPlayer(player) {{
            if (!player) return;
            const key = player.account || player.name || player.raw;
            if (!selected.some(item => (item.account || item.name || item.raw) === key)) selected.push(player);
            input.value = '';
            suggestions.classList.remove('open');
            suggestions.innerHTML = '';
            shown = []; focused = -1;
            sync();
          }}
          function addRawText() {{
            const raw = input.value.trim();
            if (!raw) return;
            const normalized = raw.replace(/^#/, '');
            const exact = hawksPitchers.find(player => player.name === raw || player.number === normalized || (`#${{player.number}} ${{player.name}}`) === raw);
            addPlayer(exact || {{name: raw, raw}});
          }}
          function drawSuggestions() {{
            const raw = input.value.trim();
            focused = -1;
            if (!raw) {{ suggestions.classList.remove('open'); suggestions.innerHTML = ''; return; }}
            const numberQuery = raw.replace(/^#/, '');
            const isNumberOnly = /^#?\\d+$/.test(raw);
            shown = hawksPitchers.filter(player => {{
              const number = String(player.number || '').replace(/^#/, '');
              if (isNumberOnly) return number === numberQuery;
              return player.name.includes(raw);
            }}).sort((a, b) => {{
              if (isNumberOnly) return String(a.number || '').localeCompare(String(b.number || ''), 'zh-Hant', {{numeric:true}});
              const aPrefix = a.name.startsWith(raw) ? 0 : 1, bPrefix = b.name.startsWith(raw) ? 0 : 1;
              if (aPrefix !== bPrefix) return aPrefix - bPrefix;
              if (a.level !== b.level) return a.level === '一軍' ? -1 : 1;
              return String(a.number || '999').localeCompare(String(b.number || '999'), 'zh-Hant', {{numeric:true}});
            }}).slice(0, 14);
            if (!shown.length) {{
              suggestions.innerHTML = "<div class='no-suggestion'>沒有符合的台鋼現役投手；按 Enter 或直接送出可用目前輸入文字查詢。</div>";
            }} else {{
              suggestions.innerHTML = shown.map((player, index) => `<button type="button" class="player-suggestion" data-hawks-pitcher-index="${{index}}" role="option"><span class="suggestion-player"><span class="player-avatar small-avatar" style="${{avatarStyle(player)}}" aria-hidden="true"></span><span class="suggestion-name">${{label(player)}}</span></span><span class="suggestion-meta">${{player.level}}｜${{player.position}}</span></button>`).join('');
              suggestions.querySelectorAll('[data-hawks-pitcher-index]').forEach(button => button.addEventListener('click', () => addPlayer(shown[Number(button.dataset.hawksPitcherIndex)])));
            }}
            suggestions.classList.add('open');
          }}
          input.addEventListener('input', drawSuggestions);
          input.addEventListener('focus', () => {{ if (input.value.trim()) drawSuggestions(); }});
          input.addEventListener('keydown', event => {{
            if (event.key === 'Enter') {{
              event.preventDefault();
              if (shown.length && focused >= 0) addPlayer(shown[focused]); else addRawText();
            }} else if ((event.key === 'ArrowDown' || event.key === 'ArrowUp') && suggestions.classList.contains('open') && shown.length) {{
              event.preventDefault();
              focused = event.key === 'ArrowDown' ? (focused + 1) % shown.length : (focused - 1 + shown.length) % shown.length;
              suggestions.querySelectorAll('.player-suggestion').forEach((item, index) => item.classList.toggle('focused', index === focused));
            }} else if (event.key === 'Escape') {{
              suggestions.classList.remove('open');
            }}
          }});
          form.addEventListener('submit', () => {{ addRawText(); sync(); }});
          document.addEventListener('click', event => {{ if (!event.target.closest('#hawksPitcherSearch') && !event.target.closest('#hawksPitcherSuggestions')) suggestions.classList.remove('open'); }});
          const initial = {json.dumps(state.hawks_pitching_pitchers, ensure_ascii=False)};
          initial.split(/[\\n,，;；、]+/).map(value => value.trim()).filter(Boolean).forEach(value => {{
            const normalized = value.replace(/^#/, '');
            const nameFromLabel = normalized.replace(/^\\d{{1,3}}\\s*/, '');
            const player = hawksPitchers.find(item => item.name === value || item.name === nameFromLabel || item.number === normalized);
            addPlayer(player || {{name: value, raw: value}});
          }});
          sync();
        }})();
        </script>
      </div>
    </section>
    <section class='card tool-panel{active('dashboard')}' id='dashboardTool'>
      <div class='topline'><div><h2>球隊戰情中心</h2><p class='small'>所選球隊的行事曆、今年對台鋼打擊成績、近況打擊、牛棚可用性與資料品質一次完成。</p></div><div class='row' style='margin-top:0'>{'<a class="button secondary" href="/dashboard.xls">下載近況打擊 Excel</a>' if state.dashboard_data else ''}<span class='pill'>智慧快取</span></div></div>
      <form method='post' action='/dashboard' class='dashboard-control'>
        <div><label>選擇球隊</label><select name='club' required>{team_options(state.dashboard_team)}</select></div>
        <div><label>近況打擊起始日</label><input name='batting_start' type='date' value='{html.escape(state.dashboard_start)}' required></div>
        <div><label>近況打擊結束日</label><input name='batting_end' type='date' value='{html.escape(state.dashboard_end)}' required></div>
        <button type='submit'>產生戰情中心</button>
      </form>
      {dashboard_html(state.dashboard_data, state.calendar_games, state.calendar_year, state.calendar_month, state.dashboard_team)}
    </section>
    {result_block}{starter_result}{hawks_result}{pregame_result}
    <script>
    document.querySelectorAll('.mode-tab').forEach(tab => tab.addEventListener('click', () => {{
      document.querySelectorAll('.mode-tab').forEach(x => x.classList.toggle('active', x === tab));
      document.querySelectorAll('.tool-panel').forEach(panel => panel.classList.toggle('active', panel.id === tab.dataset.mode + 'Tool'));
      document.querySelectorAll('.result-panel').forEach(panel => panel.classList.toggle('active', panel.dataset.resultMode === tab.dataset.mode));
    }}));
    document.querySelectorAll('[data-open-mode]').forEach(button => button.addEventListener('click', () => {{
      const tab=document.querySelector(`.mode-tab[data-mode="${{button.dataset.openMode}}"]`); if(tab) tab.click();
    }}));
    document.querySelectorAll('.sortable-table th[data-sort]').forEach(header => header.addEventListener('click', () => {{
      const table=header.closest('table'), body=table.tBodies[0], direction=header.dataset.direction === 'desc' ? 'asc' : 'desc';
      const column=header.cellIndex;
      table.querySelectorAll('th').forEach(x => {{x.dataset.direction=''; const mark=x.querySelector('.sort-mark'); if(mark) mark.textContent='↕';}});
      header.dataset.direction=direction; header.querySelector('.sort-mark').textContent=direction === 'desc' ? '↓' : '↑';
      const rows=Array.from(body.rows), type=header.dataset.sort;
      rows.sort((a,b) => {{
        let av=a.cells[column].textContent.trim(), bv=b.cells[column].textContent.trim();
        if(type==='number') {{av=parseFloat(av.replace(/,/g,'')); bv=parseFloat(bv.replace(/,/g,'')); av=Number.isNaN(av)?-Infinity:av; bv=Number.isNaN(bv)?-Infinity:bv; return direction==='desc'?bv-av:av-bv;}}
        return direction==='desc'?bv.localeCompare(av,'zh-Hant'):av.localeCompare(bv,'zh-Hant');
      }});
      rows.forEach(row => body.appendChild(row));
    }}));
    </script>"""
    return page("批次查詢｜TSGscout", body)


def csv_bytes(results: list[dict], title: str = "") -> bytes:
    output = io.StringIO()
    writer = csv.writer(output)
    header = ["投手", "打者", "AB", "H", "2B", "3B", "HR", "RBI", "BB", "IBB", "HBP", "SO", "AVG", "SLG"]
    if title:
        writer.writerow([title])
        writer.writerow([])
    groups: dict[str, list[dict]] = {}
    for result in results:
        groups.setdefault(player_label(result["pitcher"], result.get("pitcher_number", "")), []).append(result)
    for group_index, (pitcher, rows) in enumerate(groups.items()):
        if group_index:
            writer.writerow([])
        writer.writerow([f"投手：{pitcher}"])
        writer.writerow(header)
        for r in rows:
            writer.writerow([
                player_label(r["pitcher"], r.get("pitcher_number", "")), r["hitter"], r["AB"], r["H"], r["2B"], r["3B"], r["HR"],
                r["RBI"], r["BB"], r["IBB"], r["HBP"], r["SO"], stat(r["AVG"]), stat(r["SLG"]),
            ])
    return ("\ufeff" + output.getvalue()).encode("utf-8")


def starter_csv_bytes(matchups: list[dict], splits: list[dict]) -> bytes:
    output = io.StringIO()
    writer = csv.writer(output)
    pitcher = (splits or matchups)[0]["pitcher"] if (splits or matchups) else "先發投手"
    writer.writerow([f"{pitcher}先發投手報告"])
    writer.writerow([])
    header = ["投手", "對戰選手", "打席", "打數", "被安打", "被全壘打", "四壞", "三振", "被打擊率"]
    writer.writerow([f"{pitcher}生涯對戰所選台鋼打者"])
    writer.writerow(header)
    for r in ordered_by_avg(matchups):
        writer.writerow([r["pitcher"], r["hitter"], r["PA"], r["AB"], r["H"], r["HR"], r["BB"], r["SO"], stat(r["AVG"])])
    writer.writerow([])
    writer.writerow([f"{pitcher}生涯對戰左右打"])
    writer.writerow(header)
    for r in ordered_by_avg(splits):
        writer.writerow([r["pitcher"], r.get("side", r["hitter"]), r["PA"], r["AB"], r["H"], r["HR"], r["BB"], r["SO"], stat(r["AVG"])])
    return ("\ufeff" + output.getvalue()).encode("utf-8")


def starter_xls_bytes(matchups: list[dict], splits: list[dict]) -> bytes:
    pitcher = (splits or matchups)[0]["pitcher"] if (splits or matchups) else "先發投手"
    columns = ["投手", "對戰選手", "打席", "打數", "被安打", "被全壘打", "四壞", "三振", "被打擊率"]
    keys = ["pitcher", "hitter", "PA", "AB", "H", "HR", "BB", "SO", "AVG"]
    rows: list[str] = [f"<tr class='report-title'><td colspan='9'>{html.escape(pitcher)}先發投手報告</td></tr>"]
    def section(title: str, data: list[dict]) -> None:
        rows.append(f"<tr class='title'><td colspan='9'>{html.escape(title)}</td></tr>")
        rows.append("<tr>" + "".join(f"<th>{html.escape(column)}</th>" for column in columns) + "</tr>")
        for index, result in enumerate(ordered_by_avg(data)):
            cells = []
            for key in keys:
                value = stat(result.get(key)) if key == "AVG" else result.get(key, 0)
                if key == "AVG":
                    color = avg_gradient_color(result.get("AVG"))
                    cells.append(f"<td style='mso-number-format:0.000;background-color:{color};font-weight:bold'>{html.escape(str(value))}</td>")
                else:
                    cells.append(f"<td>{html.escape(str(value))}</td>")
            rows.append(f"<tr class='row{index % 2}'>" + "".join(cells) + "</tr>")
        rows.append("<tr class='space'><td colspan='9'></td></tr>")
    section(f"{pitcher}生涯對戰所選台鋼打者", matchups)
    section(f"{pitcher}生涯對戰左右打", splits)
    source = """<html><head><meta charset='utf-8'><style>
    @page{margin:0in;mso-header-margin:0in;mso-footer-margin:0in;mso-page-orientation:landscape;mso-horizontal-page-align:center;mso-vertical-page-align:center}
    body{font-family:'Microsoft JhengHei',Arial,sans-serif;color:#111;margin:0}table{border-collapse:collapse;width:100%}
    th,td{border:1px solid #111;padding:8px;text-align:center;font-size:16px;line-height:1.18}th{background:#00b050;color:#fff;font-weight:bold;font-size:17px}
    .report-title td{background:#073b2a;color:#fff;text-align:center;font-size:26px;font-weight:bold;padding:14px}.title td{border:0;background:#fff;text-align:left;font-size:23px;font-weight:bold;padding:13px 4px 8px}.space td{height:18px;border:0;background:#fff}
    .row0 td{background:#fff}.row1 td{background:#f7faf8}.hot{background:#ffc7ce!important;color:#9c0006;font-weight:bold}
    </style></head><body><table>""" + "".join(rows) + "</table></body></html>"
    return ("\ufeff" + source).encode("utf-8")


def matchup_xls_bytes(results: list[dict], title: str) -> bytes:
    columns = ["投手", "打者", "AB", "H", "SO", "AVG", "BB", "SLG"]
    pitcher_groups: dict[str, tuple[str, list[dict]]] = {}
    for result in results:
        pitcher_key = str(result.get("pitcher_account") or result.get("pitcher") or "")
        pitcher_label = player_label(result.get("pitcher", ""), result.get("pitcher_number", ""))
        pitcher_groups.setdefault(pitcher_key, (pitcher_label, []))[1].append(result)
    groups = [
        (pitcher_label, sorted(group, key=lambda item: (
            item.get("AVG") is None, -(item.get("AVG") if item.get("AVG") is not None else -1),
            -int(item.get("AB", 0)), str(item.get("hitter", "")),
        )))
        for pitcher_label, group in pitcher_groups.values()
    ]
    block_count = min(3, len(groups)) if groups else 1
    rows = [f"<tr class='title'><td colspan='{len(columns) * block_count}'>{html.escape(title)}</td></tr>"]
    for band_start in range(0, len(groups), block_count):
        band = groups[band_start:band_start + block_count]
        rows.append("<tr class='header'>" + "".join(f"<th>{column}</th>" for _ in range(len(band)) for column in columns) + "</tr>")
        max_rows = max((len(group) for _, group in band), default=0)
        for row_index in range(max_rows):
            cells = []
            for pitcher, group in band:
                if row_index >= len(group):
                    cells.extend("<td class='blank'></td>" for _ in columns)
                    continue
                result = group[row_index]
                if row_index == 0:
                    cells.append(f"<td class='pitcher-name' rowspan='{len(group)}'>{html.escape(pitcher)}</td>")
                cells.append(f"<td>{html.escape(str(result.get('hitter', '')))}</td>")
                cells.extend(f"<td>{int(result.get(key, 0))}</td>" for key in ("AB", "H", "SO"))
                value = result.get("AVG")
                color = avg_gradient_color(value)
                cells.append(
                    f"<td style='mso-number-format:0.000;background:{color};font-weight:bold;'>"
                    f"{html.escape(stat(value))}</td>"
                )
                cells.append(f"<td>{int(result.get('BB', 0))}</td>")
                value = result.get("SLG")
                cells.append(
                    f"<td style='mso-number-format:0.000;background:#FFFFFF;'>"
                    f"{html.escape(stat(value))}</td>"
                )
            rows.append("<tr class='data'>" + "".join(cells) + "</tr>")
        if band_start + block_count < len(groups):
            rows.append(f"<tr class='space'><td colspan='{len(columns) * block_count}'></td></tr>")
    widths = [128, 96, 42, 42, 42, 58, 58, 58] * block_count
    colgroup = "<colgroup>" + "".join(f"<col style='width:{width}px;mso-width-source:userset'>" for width in widths) + "</colgroup>"
    table = "<table>" + colgroup + "".join(rows) + "</table>"
    source = """<html><head><meta charset='utf-8'><style>
    @page{margin:0in;mso-header-margin:0in;mso-footer-margin:0in;mso-page-orientation:landscape;mso-horizontal-page-align:center;mso-vertical-page-align:center}
    body{font-family:Arial,'Microsoft JhengHei',sans-serif;color:#153027;margin:0}table{border-collapse:collapse;table-layout:fixed;width:100%}
    th,td{border:1px solid #9db9aa;padding:7px 8px;text-align:center;vertical-align:middle;white-space:nowrap;height:26px;font-size:16px;line-height:1.15}
    th{background:#f3c543;color:#173d2d;font-weight:bold;height:28pt;font-size:17px}.data td{height:27pt}
    .pitcher-name{background:#eef5f1!important;font-weight:bold;min-width:128px;width:128px;white-space:normal;word-break:keep-all;padding-left:12px;padding-right:12px}.title td{background:#073b2a;color:#fff;font-size:24px;font-weight:bold;text-align:center;height:39pt;padding:10px}
    .space td{height:10px;border:0;background:#fff}.blank{border:0!important;background:#fff!important}
    </style></head><body>""" + table + "</body></html>"
    return ("\ufeff" + source).encode("utf-8")


def pregame_xls_bytes(report: dict) -> bytes:
    """Create a multi-sheet SpreadsheetML workbook without extra runtime dependencies."""
    gradient_styles: dict[str, str] = {}
    def avg_style(value: float | None) -> str:
        if value is None:
            return "Rate"
        color = avg_gradient_color(value)
        style_id = "Avg" + color.lstrip("#")
        gradient_styles[style_id] = color
        return style_id

    def esc(value: object) -> str:
        return html.escape(str(value), quote=True)

    def cell(
        value: object = "", style: str = "Body", number: bool = False,
        merge_across: int = 0, merge_down: int = 0, index: int | None = None,
    ) -> str:
        kind = "Number" if number and value not in {"", None} else "String"
        attrs = [f'ss:StyleID="{style}"']
        if merge_across:
            attrs.append(f'ss:MergeAcross="{merge_across}"')
        if merge_down:
            attrs.append(f'ss:MergeDown="{merge_down}"')
        if index is not None:
            attrs.append(f'ss:Index="{index}"')
        return f'<Cell {" ".join(attrs)}><Data ss:Type="{kind}">{esc(value if value is not None else "")}</Data></Cell>'

    def row(cells: list[str], height: int | None = None) -> str:
        attr = f' ss:Height="{height}"' if height else ""
        return f"<Row{attr}>{''.join(cells)}</Row>"

    def worksheet(name: str, rows: list[str], widths: list[int]) -> str:
        columns = "".join(f'<Column ss:AutoFitWidth="0" ss:Width="{width}"/>' for width in widths)
        return (
            f'<Worksheet ss:Name="{esc(name[:31])}"><Table>{columns}{"".join(rows)}</Table>'
            '<WorksheetOptions xmlns="urn:schemas-microsoft-com:office:excel">'
            '<PageSetup><Layout x:Orientation="Landscape" x:CenterHorizontal="1" x:CenterVertical="1"/><Header x:Margin="0"/><Footer x:Margin="0"/>'
            '<PageMargins x:Bottom="0" x:Left="0" x:Right="0" x:Top="0"/></PageSetup>'
            '<FitToPage/><Print><FitWidth>1</FitWidth><FitHeight>0</FitHeight></Print>'
            '<FreezePanes/><FrozenNoSplit/><SplitHorizontal>2</SplitHorizontal><TopRowBottomPane>2</TopRowBottomPane>'
            '<DoNotDisplayGridlines/></WorksheetOptions></Worksheet>'
        )

    sheets: list[str] = []
    opponent = str(report.get("opponent", ""))
    opponent_name = TEAM_SHORT_NAMES.get(opponent, opponent)
    summary_rows = [
        row([cell(pregame_report_title(report), "Title", merge_across=1)], 34),
        row([cell("產生時間", "Header"), cell(report.get("generated_at", ""))]),
        row([cell("生涯對戰年度", "Header"), cell(f"{report.get('year_start')}～{report.get('year_end')}")]),
    ]
    selections = report.get("selections", {})
    for label, key in (
        ("台鋼牛棚投手", "hawks_pitchers"), (f"{opponent_name}一軍打者", "opponent_hitters"),
        (f"{opponent_name}牛棚投手", "opponent_pitchers"), ("台鋼一軍打者", "hawks_hitters"),
    ):
        summary_rows.append(row([cell(label, "Header"), cell("、".join(selections.get(key, [])))]))
    summary_rows.append(row([cell("報告內容", "Header"), cell("雙向牛棚生涯對戰＋台鋼整季／近五場／近十場一般與得點圈打擊")]))
    for warning in report.get("warnings", []):
        summary_rows.append(row([cell("資料提醒", "Warning"), cell(warning, "Warning")]))
    sheets.append(worksheet("報告摘要", summary_rows, [110, 520]))

    matchup_columns = ["投手", "打者", "PA", "H", "SO", "AVG", "OBP", "SLG"]
    def matchup_sheet(name: str, title: str, results: list[dict]) -> None:
        pitcher_groups: dict[str, list[dict]] = {}
        for result in results:
            pitcher_groups.setdefault(str(result.get("pitcher", "")), []).append(result)
        groups = [
            (pitcher, sorted(group, key=lambda item: (
                item.get("AVG") is None, -(item.get("AVG") if item.get("AVG") is not None else -1),
                -int(item.get("PA", 0)), str(item.get("hitter", "")),
            )))
            for pitcher, group in pitcher_groups.items()
        ]
        pitcher_count = len(groups)
        # Use one, two, or at most three cards according to the actual number
        # of pitchers. A final incomplete band only receives headers for its
        # real cards, so it leaves clean whitespace rather than blank tables.
        block_count = min(3, pitcher_count) if pitcher_count else 1
        total_columns = len(matchup_columns) * block_count
        rows = [row([cell(title, "Title", merge_across=total_columns - 1)], 34)]
        if not results:
            rows.append(row([cell("沒有生涯對戰紀錄", "Warning", merge_across=total_columns - 1)]))
        for band_start in range(0, len(groups), block_count):
            band = groups[band_start:band_start + block_count]
            header_cells = []
            for block_index in range(len(band)):
                header_cells.extend(cell(col, "Header") for col in matchup_columns)
            rows.append(row(header_cells, 26))
            max_rows = max((len(group) for _, group in band), default=0)
            for row_index in range(max_rows):
                cells = []
                for block_index, (pitcher, group) in enumerate(band):
                    if row_index >= len(group):
                        continue
                    result = group[row_index]
                    base_column = block_index * len(matchup_columns) + 1
                    if row_index == 0:
                        cells.append(cell(pitcher, "Pitcher", merge_down=len(group) - 1, index=base_column))
                        cells.append(cell(result.get("hitter", "")))
                    else:
                        cells.append(cell(result.get("hitter", ""), index=base_column + 1))
                    cells.extend(cell(result.get(key, 0), "Integer", True) for key in ("PA", "H", "SO"))
                    for key in ("AVG", "OBP", "SLG"):
                        value = result.get(key)
                        style = avg_style(value) if key == "AVG" else "Rate"
                        cells.append(cell(value if value is not None else "", style, value is not None))
                rows.append(row(cells, 22))
            if band_start + block_count < len(groups):
                rows.append(row([cell("", "Body", merge_across=total_columns - 1)], 10))
        block_widths = [78, 92, 42, 42, 42, 58, 58, 58]
        sheets.append(worksheet(name, rows, block_widths * block_count))
    matchup_sheet("台鋼牛棚對對手", f"台鋼投手對戰{opponent_name}打者", report.get("hawks_vs_opponent", []))
    matchup_sheet("對手牛棚對台鋼", f"{opponent_name}投手對戰台鋼打者", report.get("opponent_vs_hawks", []))

    if report.get("team_splits_included") or report.get("team_splits"):
        split_columns = ["投手", "對手", "PA", "被防禦率", "被打擊率", "被上壘率", "對左被打擊率", "對右被打擊率", "滾飛比"]
        split_rows = [
            row([cell("台鋼一軍投手對各隊拆分", "Title", merge_across=len(split_columns) - 1)], 34),
            row([cell(col, "Header") for col in split_columns], 26),
        ]
        split_groups: dict[str, list[dict]] = {}
        for result in report.get("team_splits", []):
            split_groups.setdefault(str(result.get("投手", "")), []).append(result)
        if not split_groups:
            split_rows.append(row([cell("沒有可用的投手對各隊拆分資料", "Warning", merge_across=len(split_columns) - 1)]))
        for pitcher, group in split_groups.items():
            for group_index, result in enumerate(group):
                cells = []
                if group_index == 0:
                    cells.append(cell(pitcher, "Pitcher", merge_down=len(group) - 1))
                    cells.append(cell(result.get("對手", "")))
                else:
                    cells.append(cell(result.get("對手", ""), index=2))
                cells.append(cell(result.get("PA", 0), "Integer", True))
                for key in ("被防禦率", "被打擊率", "被上壘率", "對左被打擊率", "對右被打擊率", "滾飛比"):
                    value = result.get(key)
                    cells.append(cell(value if value is not None else "—", "Rate", value is not None))
                split_rows.append(row(cells))
        for note in report.get("data_notes", []):
            split_rows.append(row([cell(note, "Note", merge_across=len(split_columns) - 1)], 28))
        sheets.append(worksheet("投手對各隊拆分", split_rows, [88, 68, 45, 70, 70, 75, 85, 85, 62]))

    batting_columns = ["球員", "PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO", "AVG", "OBP", "SLG"]
    labels = {
        "season_all": "整季打擊", "last5_all": "近五場打擊", "last10_all": "近十場打擊",
        "season_risp": "整季得點圈", "last5_risp": "近五場得點圈", "last10_risp": "近十場得點圈",
    }
    for key, sheet_name in labels.items():
        title = f"台鋼雄鷹一軍例行賽{sheet_name}成績"
        rows = [row([cell(title, "Title", merge_across=len(batting_columns) - 1)], 34), row([cell(col, "Header") for col in batting_columns], 26)]
        data = ordered_batting_results(report.get("batting", {}).get(key, []), "A")
        if not data:
            rows.append(row([cell("資料未取得，請查看報告摘要的資料提醒", "Warning", merge_across=len(batting_columns) - 1)]))
        for result in data:
            cells = [cell(result.get("球員", ""))]
            cells.extend(cell(result.get(col, 0), "Integer", True) for col in batting_columns[1:12])
            for col in ("AVG", "OBP", "SLG"):
                value = result.get(col)
                style = "HotRate" if col == "AVG" and value is not None and value >= .269 else "Rate"
                cells.append(cell(value if value is not None else "", style, value is not None))
            rows.append(row(cells))
        sheets.append(worksheet(sheet_name, rows, [105] + [52] * 11 + [65, 65, 65]))

    gradient_style_xml = "".join(
        f'<Style ss:ID="{style_id}" ss:Parent="Rate"><Interior ss:Color="{color}" ss:Pattern="Solid"/><Font ss:Bold="1"/></Style>'
        for style_id, color in gradient_styles.items()
    )
    styles = """<Styles>
      <Style ss:ID="Default" ss:Name="Normal"><Alignment ss:Vertical="Center"/><Font ss:FontName="Microsoft JhengHei" ss:Size="14"/></Style>
      <Style ss:ID="Body"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Borders><Border ss:Position="Top" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Bottom" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Left" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Right" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/></Borders></Style>
      <Style ss:ID="Pitcher" ss:Parent="Body"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:Bold="1"/><Interior ss:Color="#EEF5F1" ss:Pattern="Solid"/></Style>
      <Style ss:ID="Integer" ss:Parent="Body"><Alignment ss:Horizontal="Center"/><NumberFormat ss:Format="0"/></Style>
      <Style ss:ID="Rate" ss:Parent="Body"><Alignment ss:Horizontal="Center"/><NumberFormat ss:Format="0.000"/></Style>
      <Style ss:ID="HotRate" ss:Parent="Rate"><Interior ss:Color="#FFF08A" ss:Pattern="Solid"/><Font ss:Bold="1" ss:Color="#604700"/></Style>
      <Style ss:ID="Title"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:Bold="1" ss:Size="22" ss:Color="#FFFFFF"/><Interior ss:Color="#073B2A" ss:Pattern="Solid"/></Style>
      <Style ss:ID="Header"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:Bold="1" ss:Size="15" ss:Color="#173D2D"/><Interior ss:Color="#F3C543" ss:Pattern="Solid"/><Borders><Border ss:Position="Top" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Bottom" ss:LineStyle="Continuous" ss:Weight="2" ss:Color="#6F9D87"/><Border ss:Position="Left" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Right" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/></Borders></Style>
      <Style ss:ID="Warning"><Font ss:Color="#8B1C1C"/><Interior ss:Color="#FFF0F0" ss:Pattern="Solid"/></Style>
      <Style ss:ID="Note"><Alignment ss:WrapText="1" ss:Vertical="Center"/><Font ss:Color="#66500B"/><Interior ss:Color="#FFF8DF" ss:Pattern="Solid"/></Style>
    """ + gradient_style_xml + "</Styles>"
    source = (
        '<?xml version="1.0" encoding="UTF-8"?><?mso-application progid="Excel.Sheet"?>'
        '<Workbook xmlns="urn:schemas-microsoft-com:office:spreadsheet" '
        'xmlns:o="urn:schemas-microsoft-com:office:office" xmlns:x="urn:schemas-microsoft-com:office:excel" '
        'xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet" xmlns:html="http://www.w3.org/TR/REC-html40">'
        + styles + "".join(sheets) + "</Workbook>"
    )
    return source.encode("utf-8")


def dashboard_xls_bytes(data: dict, calendar_games: list[dict], club: str, year: int, month: int) -> bytes:
    """Create a multi-sheet Excel workbook for the current command center."""
    team_name = PUBLIC_TEAMS.get(club, "所選球隊")
    short_name = TEAM_SHORT_NAMES.get(club, team_name)

    def esc(value: object) -> str:
        return html.escape(str(value if value is not None else ""), quote=True)

    def cell(
        value: object = "", style: str = "Body", number: bool = False,
        merge_across: int = 0, index: int | None = None,
    ) -> str:
        kind = "Number" if number and value not in {"", None, "—"} else "String"
        attrs = [f'ss:StyleID="{style}"']
        if merge_across:
            attrs.append(f'ss:MergeAcross="{merge_across}"')
        if index is not None:
            attrs.append(f'ss:Index="{index}"')
        return f'<Cell {" ".join(attrs)}><Data ss:Type="{kind}">{esc(value)}</Data></Cell>'

    def row(cells: list[str], height: int | None = None) -> str:
        attr = f' ss:Height="{height}"' if height else ""
        return f"<Row{attr}>{''.join(cells)}</Row>"

    def worksheet(name: str, rows: list[str], widths: list[int], freeze_rows: int = 2) -> str:
        columns = "".join(f'<Column ss:AutoFitWidth="0" ss:Width="{width}"/>' for width in widths)
        freeze = (
            f"<FreezePanes/><FrozenNoSplit/><SplitHorizontal>{freeze_rows}</SplitHorizontal>"
            f"<TopRowBottomPane>{freeze_rows}</TopRowBottomPane>"
            if freeze_rows else ""
        )
        return (
            f'<Worksheet ss:Name="{esc(name[:31])}"><Table>{columns}{"".join(rows)}</Table>'
            '<WorksheetOptions xmlns="urn:schemas-microsoft-com:office:excel">'
            '<PageSetup><Layout x:Orientation="Landscape" x:CenterHorizontal="1" x:CenterVertical="1"/><Header x:Margin="0"/><Footer x:Margin="0"/>'
            '<PageMargins x:Bottom="0" x:Left="0" x:Right="0" x:Top="0"/></PageSetup>'
            '<FitToPage/><Print><FitWidth>1</FitWidth><FitHeight>0</FitHeight></Print>'
            f'{freeze}<DoNotDisplayGridlines/></WorksheetOptions></Worksheet>'
        )

    def rate_cell(value: object, style: str = "Rate") -> str:
        return cell(value if value is not None else "", style, value is not None)

    sheets: list[str] = []
    quality = data.get("quality", {})
    title = f"{short_name}戰情中心"
    summary_rows = [
        row([cell(title, "Title", merge_across=3)], 36),
        row([cell("球隊", "Header"), cell(team_name), cell("產生時間", "Header"), cell(quality.get("產生時間", ""))], 25),
        row([cell("近況打擊區間", "Header"), cell(data.get("batting_range", "")), cell("行事曆月份", "Header"), cell(f"{year}/{month:02d}")], 25),
        row([cell("對台鋼打擊筆數", "Header"), cell(len(data.get("against_hawks", [])), "Integer", True), cell("近況打者筆數", "Header"), cell(len(data.get("batters", [])), "Integer", True)], 25),
        row([cell("牛棚投手筆數", "Header"), cell(len(data.get("bullpen", [])), "Integer", True), cell("行事曆場次", "Header"), cell(len(calendar_games), "Integer", True)], 25),
    ]
    for key, value in quality.items():
        summary_rows.append(row([cell(key, "Header"), cell(value, merge_across=2)], 24))
    sheets.append(worksheet("摘要", summary_rows, [120, 210, 120, 210], 0))

    schedule_columns = ["日期", "主客", "對手", "球場", "狀態", "比分", "本隊先發"]
    schedule_rows = [
        row([cell(f"{short_name}{year}/{month:02d}賽程行事曆", "Title", merge_across=len(schedule_columns) - 1)], 34),
        row([cell(col, "Header") for col in schedule_columns], 28),
    ]
    for game in sorted(calendar_games, key=lambda item: (int(item.get("day", 0)), str(item.get("opponent", "")))):
        score = (
            f"{game.get('team_score', '')}:{game.get('opponent_score', '')}"
            if game.get("completed") and not game.get("postponed") else ""
        )
        status = "延賽" if game.get("postponed") else ("已完成" if game.get("completed") else "未完成")
        schedule_rows.append(row([
            cell(f"{year}/{month:02d}/{int(game.get('day', 0)):02d}"),
            cell(game.get("home_away", "")), cell(game.get("opponent", "")),
            cell(game.get("venue", "")), cell(status), cell(score),
            cell(game.get("team_pitcher") or "待公布"),
        ], 24))
    if not calendar_games:
        schedule_rows.append(row([cell("本月沒有可顯示賽程", "Warning", merge_across=len(schedule_columns) - 1)]))
    sheets.append(worksheet("賽程行事曆", schedule_rows, [88, 58, 118, 100, 72, 70, 105]))

    against_columns = ["球員", "G", "PA", "AB", "H", "HR", "SO", "AVG", "OBP", "SLG"]
    against_rows = [
        row([cell(f"{short_name}今年對戰台鋼打擊成績", "Title", merge_across=len(against_columns) - 1)], 34),
        row([cell(col, "Header") for col in against_columns], 28),
    ]
    for item in data.get("against_hawks", []):
        against_rows.append(row([
            cell(item.get("球員", "")),
            *(cell(item.get(col, 0), "Integer", True) for col in ("G", "PA", "AB", "H", "HR", "SO")),
            rate_cell(item.get("AVG"), "HotRate" if item.get("AVG") is not None and item.get("AVG") >= .300 else "Rate"),
            rate_cell(item.get("OBP")), rate_cell(item.get("SLG")),
        ], 24))
    if not data.get("against_hawks"):
        against_rows.append(row([cell(data.get("against_hawks_note") or "沒有可用的對台鋼打擊資料", "Warning", merge_across=len(against_columns) - 1)]))
    sheets.append(worksheet("今年對戰台鋼", against_rows, [112, 45, 52, 52, 52, 52, 52, 66, 66, 66]))

    form_columns = ["球員", "G", "PA", "AB", "H", "HR", "RBI", "AVG", "OBP", "SLG", "狀態"]
    form_rows = [
        row([cell(f"{short_name}近況打擊｜{data.get('batting_range', '')}", "Title", merge_across=len(form_columns) - 1)], 34),
        row([cell(col, "Header") for col in form_columns], 28),
    ]
    for item in data.get("batters", []):
        avg_style = "HotRate" if item.get("AVG") is not None and item.get("AVG") >= .300 else ("ColdRate" if item.get("AVG") is not None and item.get("AVG") < .180 else "Rate")
        status_style = {"火熱": "HotStatus", "低潮": "ColdStatus"}.get(str(item.get("狀態")), "Body")
        form_rows.append(row([
            cell(item.get("球員", "")),
            *(cell(item.get(col, 0), "Integer", True) for col in ("G", "PA", "AB", "H", "HR", "RBI")),
            rate_cell(item.get("AVG"), avg_style), rate_cell(item.get("OBP")), rate_cell(item.get("SLG")),
            cell(item.get("狀態", ""), status_style),
        ], 24))
    if not data.get("batters"):
        form_rows.append(row([cell("此日期區間沒有可用的完成賽事打擊資料", "Warning", merge_across=len(form_columns) - 1)]))
    sheets.append(worksheet("近況打擊", form_rows, [112, 45, 52, 52, 52, 52, 52, 66, 66, 66, 66]))

    bullpen_dates = data.get("bullpen_dates", [])
    bullpen_columns = ["背號", "投手"] + [str(item.get("label", "")) for item in bullpen_dates] + ["狀態"]
    bullpen_rows = [
        row([cell(f"{short_name}牛棚可用性｜近7天", "Title", merge_across=len(bullpen_columns) - 1)], 34),
        row([cell(col, "Header") for col in bullpen_columns], 28),
    ]
    for item in data.get("bullpen", []):
        daily = item.get("每日用球", {})
        availability = str(item.get("可用性", ""))
        availability_style = {"可用": "Available", "注意": "Caution", "建議休息": "Rest"}.get(availability, "Body")
        bullpen_rows.append(row([
            cell(item.get("背號", "")), cell(item.get("球員", "")),
            *(cell(daily.get(date.get("key")) if daily.get(date.get("key")) is not None else "—", "Integer" if daily.get(date.get("key")) is not None else "Body", daily.get(date.get("key")) is not None) for date in bullpen_dates),
            cell(availability, availability_style),
        ], 26))
    if not data.get("bullpen"):
        bullpen_rows.append(row([cell("目前沒有可用牛棚名單", "Warning", merge_across=len(bullpen_columns) - 1)]))
    sheets.append(worksheet("牛棚可用性", bullpen_rows, [54, 112] + [62] * len(bullpen_dates) + [82]))

    quality_rows = [
        row([cell(f"{short_name}資料品質提示", "Title", merge_across=1)], 34),
        row([cell("項目", "Header"), cell("內容", "Header")], 28),
    ]
    for key, value in quality.items():
        quality_rows.append(row([cell(key), cell(value)], 24))
    sheets.append(worksheet("資料品質", quality_rows, [150, 360], 1))

    styles = """<Styles>
      <Style ss:ID="Default" ss:Name="Normal"><Alignment ss:Vertical="Center"/><Font ss:FontName="Microsoft JhengHei" ss:Size="14"/></Style>
      <Style ss:ID="Body"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Borders><Border ss:Position="Top" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Bottom" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Left" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Right" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/></Borders></Style>
      <Style ss:ID="Integer" ss:Parent="Body"><NumberFormat ss:Format="0"/></Style>
      <Style ss:ID="Rate" ss:Parent="Body"><NumberFormat ss:Format="0.000"/></Style>
      <Style ss:ID="HotRate" ss:Parent="Rate"><Interior ss:Color="#FFF08A" ss:Pattern="Solid"/><Font ss:Bold="1" ss:Color="#604700"/></Style>
      <Style ss:ID="ColdRate" ss:Parent="Rate"><Interior ss:Color="#E6F1EA" ss:Pattern="Solid"/><Font ss:Bold="1" ss:Color="#315B4B"/></Style>
      <Style ss:ID="HotStatus" ss:Parent="Body"><Interior ss:Color="#FFE5B8" ss:Pattern="Solid"/><Font ss:Bold="1" ss:Color="#874B00"/></Style>
      <Style ss:ID="ColdStatus" ss:Parent="Body"><Interior ss:Color="#F8DDDD" ss:Pattern="Solid"/><Font ss:Bold="1" ss:Color="#942A2A"/></Style>
      <Style ss:ID="Available" ss:Parent="Body"><Interior ss:Color="#DFF4E8" ss:Pattern="Solid"/><Font ss:Bold="1" ss:Color="#17663B"/></Style>
      <Style ss:ID="Caution" ss:Parent="Body"><Interior ss:Color="#FFF0BD" ss:Pattern="Solid"/><Font ss:Bold="1" ss:Color="#7B5900"/></Style>
      <Style ss:ID="Rest" ss:Parent="Body"><Interior ss:Color="#F8DDDD" ss:Pattern="Solid"/><Font ss:Bold="1" ss:Color="#942A2A"/></Style>
      <Style ss:ID="Title"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:Bold="1" ss:Size="22" ss:Color="#FFFFFF"/><Interior ss:Color="#073B2A" ss:Pattern="Solid"/></Style>
      <Style ss:ID="Header"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:Bold="1" ss:Size="15" ss:Color="#173D2D"/><Interior ss:Color="#F3C543" ss:Pattern="Solid"/><Borders><Border ss:Position="Top" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Bottom" ss:LineStyle="Continuous" ss:Weight="2" ss:Color="#6F9D87"/><Border ss:Position="Left" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Right" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/></Borders></Style>
      <Style ss:ID="Warning"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:Color="#8B1C1C" ss:Bold="1"/><Interior ss:Color="#FFF0F0" ss:Pattern="Solid"/></Style>
    </Styles>"""
    source = (
        '<?xml version="1.0" encoding="UTF-8"?><?mso-application progid="Excel.Sheet"?>'
        '<Workbook xmlns="urn:schemas-microsoft-com:office:spreadsheet" '
        'xmlns:o="urn:schemas-microsoft-com:office:office" xmlns:x="urn:schemas-microsoft-com:office:excel" '
        'xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet" xmlns:html="http://www.w3.org/TR/REC-html40">'
        + styles + "".join(sheets) + "</Workbook>"
    )
    return source.encode("utf-8")


def dashboard_xls_bytes(data: dict, calendar_games: list[dict], club: str, year: int, month: int) -> bytes:
    """Export only the command-center batting form table as Excel."""
    short_name = TEAM_SHORT_NAMES.get(club, PUBLIC_TEAMS.get(club, "球隊"))
    batting_range = str(data.get("batting_range") or "")
    columns = ["球員", "G", "PA", "AB", "H", "HR", "RBI", "AVG", "OBP", "SLG"]
    rows_data = sorted(
        data.get("batters", []),
        key=lambda item: (
            item.get("AVG") is None,
            -(float(item.get("AVG")) if item.get("AVG") is not None else -1.0),
            -int(item.get("AB", 0)),
            str(item.get("球員", "")),
        ),
    )
    gradient_styles: dict[str, str] = {}

    def esc(value: object) -> str:
        return html.escape(str(value if value is not None else ""), quote=True)

    def avg_style(value: float | None) -> str:
        if value is None:
            return "Rate"
        color = avg_gradient_color(value)
        style_id = "Avg" + color.lstrip("#")
        gradient_styles[style_id] = color
        return style_id

    def cell(value: object = "", style: str = "Body", number: bool = False, merge_across: int = 0) -> str:
        kind = "Number" if number and value not in {"", None, "—"} else "String"
        attrs = [f'ss:StyleID="{style}"']
        if merge_across:
            attrs.append(f'ss:MergeAcross="{merge_across}"')
        return f'<Cell {" ".join(attrs)}><Data ss:Type="{kind}">{esc(value)}</Data></Cell>'

    def row(cells: list[str], height: int | None = None) -> str:
        attr = f' ss:Height="{height}"' if height else ""
        return f"<Row{attr}>{''.join(cells)}</Row>"

    sheet_rows = [
        row([cell(f"{short_name}近況打擊｜{batting_range}", "Title", merge_across=len(columns) - 1)], 42),
        row([cell(col, "Header") for col in columns], 34),
    ]
    for item in rows_data:
        sheet_rows.append(row([
            cell(item.get("球員", ""), "Name"),
            *(cell(item.get(col, 0), "Integer", True) for col in ("G", "PA", "AB", "H", "HR", "RBI")),
            cell(item.get("AVG") if item.get("AVG") is not None else "", avg_style(item.get("AVG")), item.get("AVG") is not None),
            cell(item.get("OBP") if item.get("OBP") is not None else "", "Rate", item.get("OBP") is not None),
            cell(item.get("SLG") if item.get("SLG") is not None else "", "Rate", item.get("SLG") is not None),
        ], 31))
    if not rows_data:
        sheet_rows.append(row([cell("此日期區間沒有可用的完成賽事打擊資料", "Warning", merge_across=len(columns) - 1)], 30))

    widths = [150, 56, 66, 66, 66, 66, 66, 82, 82, 82]
    columns_xml = "".join(f'<Column ss:AutoFitWidth="0" ss:Width="{width}"/>' for width in widths)
    gradient_style_xml = "".join(
        f'<Style ss:ID="{style_id}" ss:Parent="Rate"><Interior ss:Color="{color}" ss:Pattern="Solid"/><Font ss:FontName="Microsoft JhengHei" ss:Size="18" ss:Bold="1" ss:Color="#153027"/></Style>'
        for style_id, color in gradient_styles.items()
    )
    styles = """<Styles>
      <Style ss:ID="Default" ss:Name="Normal"><Alignment ss:Vertical="Center"/><Font ss:FontName="Microsoft JhengHei" ss:Size="18"/></Style>
      <Style ss:ID="Body"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:FontName="Microsoft JhengHei" ss:Size="18"/><Borders><Border ss:Position="Top" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Bottom" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Left" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Right" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/></Borders></Style>
      <Style ss:ID="Name" ss:Parent="Body"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:FontName="Microsoft JhengHei" ss:Size="18"/></Style>
      <Style ss:ID="Integer" ss:Parent="Body"><NumberFormat ss:Format="0"/></Style>
      <Style ss:ID="Rate" ss:Parent="Body"><NumberFormat ss:Format="0.000"/></Style>
      <Style ss:ID="Title"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:FontName="Microsoft JhengHei" ss:Bold="1" ss:Size="30" ss:Color="#FFFFFF"/><Interior ss:Color="#073B2A" ss:Pattern="Solid"/></Style>
      <Style ss:ID="Header"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:FontName="Microsoft JhengHei" ss:Bold="1" ss:Size="19" ss:Color="#173D2D"/><Interior ss:Color="#F3C543" ss:Pattern="Solid"/><Borders><Border ss:Position="Top" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Bottom" ss:LineStyle="Continuous" ss:Weight="2" ss:Color="#6F9D87"/><Border ss:Position="Left" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Right" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/></Borders></Style>
      <Style ss:ID="Warning" ss:Parent="Body"><Font ss:FontName="Microsoft JhengHei" ss:Size="18" ss:Color="#8B1C1C" ss:Bold="1"/><Interior ss:Color="#FFF0F0" ss:Pattern="Solid"/></Style>
    """ + gradient_style_xml + "</Styles>"
    sheet = (
        f'<Worksheet ss:Name="近況打擊"><Table>{columns_xml}{"".join(sheet_rows)}</Table>'
        '<WorksheetOptions xmlns="urn:schemas-microsoft-com:office:excel">'
        '<PageSetup><Layout x:Orientation="Landscape" x:CenterHorizontal="1" x:CenterVertical="1"/><Header x:Margin="0"/><Footer x:Margin="0"/>'
        '<PageMargins x:Bottom="0" x:Left="0" x:Right="0" x:Top="0"/></PageSetup>'
        '<FitToPage/><Print><FitWidth>1</FitWidth><FitHeight>0</FitHeight></Print>'
        '<FreezePanes/><FrozenNoSplit/><SplitHorizontal>2</SplitHorizontal><TopRowBottomPane>2</TopRowBottomPane>'
        '<DoNotDisplayGridlines/></WorksheetOptions></Worksheet>'
    )
    source = (
        '<?xml version="1.0" encoding="UTF-8"?><?mso-application progid="Excel.Sheet"?>'
        '<Workbook xmlns="urn:schemas-microsoft-com:office:spreadsheet" '
        'xmlns:o="urn:schemas-microsoft-com:office:office" xmlns:x="urn:schemas-microsoft-com:office:excel" '
        'xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet" xmlns:html="http://www.w3.org/TR/REC-html40">'
        + styles + sheet + "</Workbook>"
    )
    return source.encode("utf-8")


def trackman_xls_bytes(report: dict, title: str = "TrackMan資料") -> bytes:
    session = report.get("session", {}) if isinstance(report.get("session"), dict) else {}
    balls = [item for item in report.get("balls", []) if isinstance(item, dict)]
    plays = [item for item in report.get("plays", []) if isinstance(item, dict)]

    def esc(value: object) -> str:
        return html.escape(str(value if value is not None else ""), quote=True)

    def cell(value: object = "", style: str = "Body", number: bool = False, merge_across: int = 0) -> str:
        kind = "Number" if number and value not in {"", None, "—"} else "String"
        attrs = [f'ss:StyleID="{style}"']
        if merge_across:
            attrs.append(f'ss:MergeAcross="{merge_across}"')
        return f'<Cell {" ".join(attrs)}><Data ss:Type="{kind}">{esc(value)}</Data></Cell>'

    def row(cells: list[str], height: int | None = None) -> str:
        attr = f' ss:Height="{height}"' if height else ""
        return f"<Row{attr}>{''.join(cells)}</Row>"

    def worksheet(name: str, rows: list[str], widths: list[int], freeze_rows: int = 2) -> str:
        columns = "".join(f'<Column ss:AutoFitWidth="0" ss:Width="{width}"/>' for width in widths)
        freeze = (
            f"<FreezePanes/><FrozenNoSplit/><SplitHorizontal>{freeze_rows}</SplitHorizontal>"
            f"<TopRowBottomPane>{freeze_rows}</TopRowBottomPane>"
            if freeze_rows else ""
        )
        return (
            f'<Worksheet ss:Name="{esc(name[:31])}"><Table>{columns}{"".join(rows)}</Table>'
            '<WorksheetOptions xmlns="urn:schemas-microsoft-com:office:excel">'
            '<PageSetup><Layout x:Orientation="Landscape" x:CenterHorizontal="1" x:CenterVertical="1"/><Header x:Margin="0"/><Footer x:Margin="0"/>'
            '<PageMargins x:Bottom="0" x:Left="0" x:Right="0" x:Top="0"/></PageSetup>'
            '<FitToPage/><Print><FitWidth>1</FitWidth><FitHeight>0</FitHeight></Print>'
            f'{freeze}<DoNotDisplayGridlines/></WorksheetOptions></Worksheet>'
        )

    summary_rows = [
        row([cell(title, "Title", merge_across=3)], 36),
        row([cell("SessionId", "Header"), cell(session.get("sessionId", ""), merge_across=2)], 26),
        row([cell("日期", "Header"), cell(session.get("gameDateLocal") or session.get("gameDateUtc") or ""), cell("類型", "Header"), cell(session.get("sessionType", ""))], 26),
        row([cell("場地", "Header"), cell(deep_get(session, "location.venue.name", "")), cell("Tag", "Header"), cell(session.get("tagSet", ""))], 26),
        row([cell("逐球筆數", "Header"), cell(len(balls), "Integer", True), cell("Play 筆數", "Header"), cell(len(plays), "Integer", True)], 26),
    ]

    play_map_for_balls = trackman_play_map(plays)
    ball_columns = ["#", "投手", "打者", "球種", "時間", "類型", "球速", "轉速", "延伸", "出手高度", "出手側向", "垂直角", "水平角", "水平位移", "垂直位移", "旋轉軸", "傾斜", "信心", "PlayId", "TrackId"]
    ball_rows = [
        row([cell("TrackMan逐球資料", "Title", merge_across=len(ball_columns) - 1)], 36),
        row([cell(col, "Header") for col in ball_columns], 28),
    ]
    for index, ball in enumerate(balls, 1):
        item = trackman_ball_row(ball)
        linked_play = trackman_linked_play_at(ball, play_map_for_balls, plays, index - 1, len(balls))
        values = [
            index, trackman_pitcher_name(ball, linked_play), trackman_batter_name(ball, linked_play),
            trackman_pitch_type(ball, linked_play), item["時間"], item["類型"], item["球速"], item["轉速"], item["延伸"],
            item["出手高度"], item["出手側向"], item["垂直角"], item["水平角"],
            item["水平位移"], item["垂直位移"], item["旋轉軸"],
            item["傾斜"], item["信心"], item["PlayId"], item["TrackId"],
        ]
        ball_rows.append(row([
            cell(value, "Integer" if pos in {0} else ("Rate" if isinstance(value, float) else "Body"), isinstance(value, (int, float)))
            for pos, value in enumerate(values)
        ], 24))
    if not balls:
        ball_rows.append(row([cell("此 session 沒有逐球資料", "Warning", merge_across=len(ball_columns) - 1)], 30))

    play_rows = [
        row([cell("TrackMan Plays 原始摘要", "Title", merge_across=5)], 36),
        row([cell(col, "Header") for col in ["#", "PlayId", "類型", "結果", "投手", "打者"]], 28),
    ]
    for index, play in enumerate(plays, 1):
        play_rows.append(row([
            cell(index, "Integer", True),
            cell(trackman_play_id(play)),
            cell(play.get("kind") or play.get("type") or ""),
            cell(play.get("result") or play.get("playResult") or play.get("pitchCall") or ""),
            cell(trackman_pitcher_name({}, play)),
            cell(trackman_batter_name({}, play)),
        ], 24))
    if not plays:
        play_rows.append(row([cell("此 session 沒有 plays 資料", "Warning", merge_across=5)], 30))

    linked_play_count = 0
    play_map = trackman_play_map(plays)
    for index, ball in enumerate(balls):
        if trackman_linked_play_at(ball, play_map, plays, index, len(balls)):
            linked_play_count += 1
    diagnostic_rows = [
        row([cell("TrackMan欄位診斷", "Title", merge_across=3)], 36),
        row([cell("項目", "Header"), cell("數值", "Header"), cell("說明", "Header"), cell("備註", "Header")], 28),
        row([cell("逐球筆數"), cell(len(balls), "Integer", True), cell("balls 回傳筆數"), cell("")], 24),
        row([cell("Play 筆數"), cell(len(plays), "Integer", True), cell("plays 回傳筆數"), cell("")], 24),
        row([cell("成功連到 play 的逐球"), cell(linked_play_count, "Integer", True), cell("用 playId / trackId / pitchId / ballId 或安全順序備援連結"), cell("")], 24),
        row([cell("第一筆 ball 可辨識投手"), cell(trackman_pitcher_name(balls[0], {}) if balls else ""), cell("若為未辨識，代表 ball 本身通常沒有投手欄位"), cell("")], 24),
        row([cell("第一筆 play 可辨識投手"), cell(trackman_pitcher_name({}, plays[0]) if plays else ""), cell("若為未辨識，代表 plays 欄位名稱需再對應"), cell("")], 24),
        row([cell("第一筆 ball 可辨識打者"), cell(trackman_batter_name(balls[0], {}) if balls else ""), cell(""), cell("")], 24),
        row([cell("第一筆 play 可辨識打者"), cell(trackman_batter_name({}, plays[0]) if plays else ""), cell(""), cell("")], 24),
        row([cell("疑似 ball 欄位路徑", "Header"), cell(""), cell(""), cell("")], 26),
    ]
    for path in trackman_field_paths(balls[0] if balls else {}):
        diagnostic_rows.append(row([cell(path), cell("ball"), cell(""), cell("")], 22))
    diagnostic_rows.append(row([cell("疑似 play 欄位路徑", "Header"), cell(""), cell(""), cell("")], 26))
    for path in trackman_field_paths(plays[0] if plays else {}):
        diagnostic_rows.append(row([cell(path), cell("play"), cell(""), cell("")], 22))

    styles = """<Styles>
      <Style ss:ID="Default" ss:Name="Normal"><Alignment ss:Vertical="Center"/><Font ss:FontName="Microsoft JhengHei" ss:Size="14"/></Style>
      <Style ss:ID="Body"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Borders><Border ss:Position="Top" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Bottom" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Left" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Right" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/></Borders></Style>
      <Style ss:ID="Integer" ss:Parent="Body"><NumberFormat ss:Format="0"/></Style>
      <Style ss:ID="Rate" ss:Parent="Body"><NumberFormat ss:Format="0.000"/></Style>
      <Style ss:ID="Title"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:Bold="1" ss:Size="22" ss:Color="#FFFFFF"/><Interior ss:Color="#073B2A" ss:Pattern="Solid"/></Style>
      <Style ss:ID="Header"><Alignment ss:Horizontal="Center" ss:Vertical="Center"/><Font ss:Bold="1" ss:Size="15" ss:Color="#173D2D"/><Interior ss:Color="#F3C543" ss:Pattern="Solid"/><Borders><Border ss:Position="Top" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Bottom" ss:LineStyle="Continuous" ss:Weight="2" ss:Color="#6F9D87"/><Border ss:Position="Left" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/><Border ss:Position="Right" ss:LineStyle="Continuous" ss:Weight="1" ss:Color="#9DB9AA"/></Borders></Style>
      <Style ss:ID="Warning" ss:Parent="Body"><Font ss:Color="#8B1C1C" ss:Bold="1"/><Interior ss:Color="#FFF0F0" ss:Pattern="Solid"/></Style>
    </Styles>"""
    source = (
        '<?xml version="1.0" encoding="UTF-8"?><?mso-application progid="Excel.Sheet"?>'
        '<Workbook xmlns="urn:schemas-microsoft-com:office:spreadsheet" '
        'xmlns:o="urn:schemas-microsoft-com:office:office" xmlns:x="urn:schemas-microsoft-com:office:excel" '
        'xmlns:ss="urn:schemas-microsoft-com:office:spreadsheet" xmlns:html="http://www.w3.org/TR/REC-html40">'
        + styles
        + worksheet("摘要", summary_rows, [110, 240, 110, 180], 0)
        + worksheet("逐球資料", ball_rows, [42, 110, 110, 90, 170, 70, 70, 70, 70, 76, 76, 76, 76, 82, 82, 76, 58, 70, 190, 190])
        + worksheet("Plays", play_rows, [42, 190, 85, 120, 110, 110])
        + worksheet("欄位診斷", diagnostic_rows, [180, 190, 320, 160], 1)
        + "</Workbook>"
    )
    return source.encode("utf-8")


def pinch_hit_xls_bytes(results: list[dict], title: str) -> bytes:
    columns = ["球隊", "背號", "球員", "G", "PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO", "AVG", "OBP", "SLG"]
    rows = [f"<tr class='title'><td colspan='{len(columns)}'>{html.escape(title)}</td></tr>",
            "<tr>" + "".join(f"<th>{html.escape(col)}</th>" for col in columns) + "</tr>"]
    stripe = 0
    for item in results:
        cells = []
        for col in columns:
            if col in {"AVG", "OBP", "SLG"}:
                value = stat(item.get(col))
                number_style = " style='mso-number-format:0.000'"
            else:
                value = item.get(col, "")
                number_style = ""
            klass = ""
            if col == "AVG" and item.get("AVG") is not None:
                klass = f" class='avg' style='background:{avg_gradient_color(item.get('AVG'))};mso-number-format:0.000'"
                number_style = ""
            cells.append(f"<td{klass or number_style}>{html.escape(str(value))}</td>")
        rows.append(f"<tr class='data row{stripe % 2}'>" + "".join(cells) + "</tr>")
        stripe += 1
    if not results:
        rows.append(f"<tr><td colspan='{len(columns)}'>目前沒有可顯示代打成績</td></tr>")
    table = "<table>" + "".join(rows) + "</table>"
    source = """<html><head><meta charset='utf-8'><style>
    @page{margin:0in;mso-header-margin:0in;mso-footer-margin:0in;mso-page-orientation:landscape;mso-horizontal-page-align:center;mso-vertical-page-align:center}
    body{font-family:Arial,'Microsoft JhengHei',sans-serif;color:#153027;margin:0}table{border-collapse:collapse;width:100%}
    th,td{border:1px solid #9db9aa;padding:8px;text-align:right;font-size:16px;line-height:1.15}th{background:#f3c543;color:#173d2d;font-weight:bold;font-size:17px}
    th:first-child,td:first-child,th:nth-child(3),td:nth-child(3){text-align:left}.title td{background:#073b2a;color:#fff;font-size:26px;font-weight:bold;text-align:center;padding:14px}
    .row0 td{background:#f3f8f5}.row1 td{background:#fff}.avg{font-weight:bold;color:#153027}
    </style></head><body>""" + table + "</body></html>"
    return ("\ufeff" + source).encode("utf-8")


def hawks_csv_bytes(results: list[dict], title: str = "", kind: str = "A") -> bytes:
    columns = ["軍別", "背號", "球員", "PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO", "AVG", "OBP", "SLG"]
    output = io.StringIO()
    writer = csv.writer(output)
    if title:
        writer.writerow([title])
        writer.writerow([])
    writer.writerow(columns)
    for level in batting_level_order(kind):
        group = [item for item in results if item.get("軍別", "未分類") == level]
        if not group:
            continue
        writer.writerow([f"{level}選手"] + [""] * (len(columns) - 1))
        for r in sorted(group, key=lambda x: (-int(x["AB"]), str(x["球員"]))):
            writer.writerow([stat(r.get(c)) if c in {"AVG", "OBP", "SLG"} else r.get(c, 0) for c in columns])
    return ("\ufeff" + output.getvalue()).encode("utf-8")


def hawks_xls_bytes(results: list[dict], title: str, kind: str = "A") -> bytes:
    # Excel opens HTML tables natively; unlike CSV this format preserves the
    # requested highlight without adding a third-party dependency.
    columns = ["球員", "PA", "AB", "R", "H", "2B", "3B", "HR", "RBI", "BB", "HBP", "SO", "AVG", "OBP", "SLG"]
    rows = [f"<tr class='title'><td colspan='{len(columns)}'>{html.escape(title)}</td></tr>",
            "<tr>" + "".join(f"<th>{html.escape(col)}</th>" for col in columns) + "</tr>"]
    stripe = 0
    for level in batting_level_order(kind):
        group = [item for item in results if item.get("軍別", "未分類") == level]
        if not group:
            continue
        rows.append(f"<tr class='group'><td colspan='{len(columns)}'>{html.escape(level)}選手</td></tr>")
        for item in sorted(group, key=lambda x: (-int(x["AB"]), str(x["球員"]))):
            cells = []
            for col in columns:
                value = stat(item.get(col)) if col in {"AVG", "OBP", "SLG"} else item.get(col, 0)
                klass = " class='hot'" if col == "AVG" and item.get("AVG") is not None and item["AVG"] >= .269 else ""
                number_style = " style='mso-number-format:0.000'" if col in {"AVG", "OBP", "SLG"} else ""
                cells.append(f"<td{klass}{number_style}>{html.escape(str(value))}</td>")
            rows.append(f"<tr class='data row{stripe % 2}'>" + "".join(cells) + "</tr>")
            stripe += 1
    table = "<table>" + "".join(rows) + "</table>"
    source = """<html><head><meta charset='utf-8'><style>
    @page{margin:0in;mso-header-margin:0in;mso-footer-margin:0in;mso-page-orientation:landscape;mso-horizontal-page-align:center;mso-vertical-page-align:center}
    body{font-family:Arial,'Microsoft JhengHei',sans-serif;color:#153027;margin:0}table{border-collapse:collapse;width:100%}
    th,td{border:1px solid #9db9aa;padding:8px;text-align:right;font-size:16px;line-height:1.15}th{background:#0b5038;color:#fff;font-weight:bold;font-size:17px}
    th:first-child,td:first-child{text-align:left}.title td{background:#073b2a;color:#fff;font-size:25px;font-weight:bold;text-align:center;padding:14px}
    .group td{background:#f3c543;color:#173d2d;font-weight:bold;font-size:18px;text-align:center;vertical-align:middle}
    .row0 td{background:#f3f8f5}.row1 td{background:#fff}.hot{background:#fff08a!important;color:#604700;font-weight:bold}
    </style></head><body>""" + table + "</body></html>"
    return ("\ufeff" + source).encode("utf-8")


def hawks_pitching_xls_bytes(results: list[dict], title: str) -> bytes:
    columns = ["投手", "對手", "W", "L", "ERA", "被上壘率", "IP", "H", "HR", "BB"]
    rows = [f"<tr class='title'><td colspan='{len(columns)}'>{html.escape(title)}</td></tr>"]
    current_pitcher = None
    stripe = 0
    for item in results:
        pitcher = str(item.get("投手", ""))
        if pitcher != current_pitcher:
            rows.append(f"<tr class='group'><td colspan='{len(columns)}'>{html.escape(pitcher)}</td></tr>")
            rows.append("<tr>" + "".join(f"<th>{html.escape(col)}</th>" for col in columns) + "</tr>")
            current_pitcher = pitcher
            stripe = 0
        cells = []
        for col in columns:
            value = item.get(col, "")
            if col in {"ERA", "被上壘率"}:
                value = stat(value)
            style = " style='mso-number-format:0.000'" if col in {"ERA", "被上壘率"} and value != "—" else ""
            cells.append(f"<td{style}>{html.escape(str(value))}</td>")
        rows.append(f"<tr class='data row{stripe % 2}'>" + "".join(cells) + "</tr>")
        stripe += 1
    if not results:
        rows.append(f"<tr><td colspan='{len(columns)}'>目前沒有可顯示資料</td></tr>")
    table = "<table>" + "".join(rows) + "</table>"
    source = """<html><head><meta charset='utf-8'><style>
    @page{margin:0in;mso-header-margin:0in;mso-footer-margin:0in;mso-page-orientation:landscape;mso-horizontal-page-align:center;mso-vertical-page-align:center}
    body{font-family:Arial,'Microsoft JhengHei',sans-serif;color:#153027;margin:0}table{border-collapse:collapse;width:100%}
    th,td{border:1px solid #9db9aa;padding:8px;text-align:right;font-size:17px;line-height:1.15}th{background:#0b5038;color:#fff;font-weight:bold;font-size:18px}
    th:first-child,td:first-child,th:nth-child(2),td:nth-child(2){text-align:left}.title td{background:#073b2a;color:#fff;font-size:26px;font-weight:bold;text-align:center;padding:14px}
    .group td{background:#f3c543;color:#173d2d;font-weight:bold;font-size:19px;text-align:center;vertical-align:middle}
    .row0 td{background:#f3f8f5}.row1 td{background:#fff}
    </style></head><body>""" + table + "</body></html>"
    return ("\ufeff" + source).encode("utf-8")


def season_pitching_xls_bytes(results: list[dict], title: str) -> bytes:
    columns = ["背號", "投手", "G", "W", "L", "ERA", "被上壘率", "IP", "H", "HR", "BB", "HBP", "SO", "R", "ER", "用球"]
    rows = [f"<tr class='title'><td colspan='{len(columns)}'>{html.escape(title)}</td></tr>",
            "<tr>" + "".join(f"<th>{html.escape(col)}</th>" for col in columns) + "</tr>"]
    stripe = 0
    for item in results:
        cells = []
        for col in columns:
            value = item.get(col, "")
            if col in {"ERA", "被上壘率"}:
                value = stat(value)
            style = " style='mso-number-format:0.000'" if col in {"ERA", "被上壘率"} and value != "—" else ""
            align = " class='name'" if col == "投手" else ""
            cells.append(f"<td{align}{style}>{html.escape(str(value))}</td>")
        rows.append(f"<tr class='data row{stripe % 2}'>" + "".join(cells) + "</tr>")
        stripe += 1
    if not results:
        rows.append(f"<tr><td colspan='{len(columns)}'>目前沒有可顯示資料</td></tr>")
    table = "<table>" + "".join(rows) + "</table>"
    source = """<html><head><meta charset='utf-8'><style>
    @page{margin:0in;mso-header-margin:0in;mso-footer-margin:0in;mso-page-orientation:landscape;mso-horizontal-page-align:center;mso-vertical-page-align:center}
    body{font-family:Arial,'Microsoft JhengHei',sans-serif;color:#153027;margin:0}table{border-collapse:collapse;width:100%}
    th,td{border:1px solid #9db9aa;padding:7px;text-align:right;font-size:16px;line-height:1.12}th{background:#0b5038;color:#fff;font-weight:bold;font-size:17px}
    .name,th:nth-child(2){text-align:left}.title td{background:#073b2a;color:#fff;font-size:25px;font-weight:bold;text-align:center;padding:14px}
    .row0 td{background:#f3f8f5}.row1 td{background:#fff}
    </style></head><body>""" + table + "</body></html>"
    return ("\ufeff" + source).encode("utf-8")


def debug_zip_bytes(client: CPBLClient) -> bytes:
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", zipfile.ZIP_DEFLATED) as archive:
        archive.writestr(
            "README.txt",
            "TSGscout 10.13 診斷檔\ninitial：原始表單；stage：官方欄位回傳階段；report：最終結果。\n",
        )
        for filename, source in client.debug_reports:
            archive.writestr(filename, source.encode("utf-8"))
    return output.getvalue()


def local_share_addresses() -> list[str]:
    """Return likely LAN IP addresses for phones/computers on the same Wi-Fi."""
    addresses: set[str] = set()

    # On macOS, Wi-Fi is commonly en0.  USB/LAN adapters are often en1+.
    # `ipconfig getifaddr` avoids hostname records that can point at routers.
    for interface in ("en0", "en1", "en2", "en3", "en4"):
        try:
            output = subprocess.check_output(
                ["ipconfig", "getifaddr", interface],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=1,
            ).strip()
        except (OSError, subprocess.SubprocessError):
            continue
        if output:
            addresses.add(output)

    try:
        source = subprocess.check_output(
            ["ifconfig"],
            text=True,
            stderr=subprocess.DEVNULL,
            timeout=2,
        )
    except (OSError, subprocess.SubprocessError):
        source = ""

    current_interface = ""
    block_lines: list[str] = []
    skipped_prefixes = ("lo", "awdl", "llw", "utun", "bridge", "gif", "stf", "ap")

    def collect_ifconfig_block(interface: str, lines: list[str]) -> None:
        if not interface or interface.startswith(skipped_prefixes):
            return
        block = "\n".join(lines)
        if "status: active" not in block:
            return
        for match in re.finditer(r"\binet\s+(\d+\.\d+\.\d+\.\d+)\b", block):
            addresses.add(match.group(1))

    for line in source.splitlines():
        header = re.match(r"^([A-Za-z0-9_]+):", line)
        if header:
            collect_ifconfig_block(current_interface, block_lines)
            current_interface = header.group(1)
            block_lines = []
            continue
        block_lines.append(line)
    collect_ifconfig_block(current_interface, block_lines)

    try:
        addresses.update(
            address
            for address in socket.gethostbyname_ex(socket.gethostname())[2]
            if address
        )
    except OSError:
        pass

    def usable(address: str) -> bool:
        if address.startswith(("127.", "169.254.")):
            return False
        parts = address.split(".")
        if len(parts) != 4:
            return False
        if parts[-1] in {"0", "1", "255"}:
            return False
        return (
            address.startswith("10.")
            or address.startswith("192.168.")
            or (
                parts[0] == "172"
                and parts[1].isdigit()
                and 16 <= int(parts[1]) <= 31
            )
        )

    return sorted(address for address in addresses if usable(address))


class Handler(BaseHTTPRequestHandler):
    server_version = "CPBLMatchupTool/2.0"

    def state(self) -> AppState:
        cookie = SimpleCookie(self.headers.get("Cookie", ""))
        sid = cookie.get("cpbl_tool_sid").value if cookie.get("cpbl_tool_sid") else ""
        now = time.time()
        with SESSIONS_LOCK:
            for old_sid, old_state in list(SESSIONS.items()):
                if now - old_state.last_seen > SESSION_MAX_AGE:
                    del SESSIONS[old_sid]
            if not sid or sid not in SESSIONS:
                sid = secrets.token_urlsafe(24)
                SESSIONS[sid] = AppState()
                self._new_session_cookie = sid
            state = SESSIONS[sid]
            state.last_seen = now
            self._session_id = sid
            return state

    def reset_state(self) -> AppState:
        state = AppState()
        with SESSIONS_LOCK:
            SESSIONS[self._session_id] = state
        return state

    def session_header(self) -> str | None:
        sid = getattr(self, "_new_session_cookie", "")
        if not sid:
            return None
        secure = "; Secure" if COOKIE_SECURE else ""
        return f"cpbl_tool_sid={sid}; Path=/; HttpOnly; SameSite=Lax; Max-Age={SESSION_MAX_AGE}{secure}"

    def log_message(self, format: str, *args) -> None:
        # Avoid logging form contents. Only method/path/status are visible here.
        print(f"[{self.log_date_time_string()}] {self.command} {self.path}")

    def send_bytes(
        self, content: bytes, content_type: str, status: int = 200,
        headers: dict | None = None, cache_control: str = "no-store",
    ) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(content)))
        self.send_header("Cache-Control", cache_control)
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        if self.session_header():
            self.send_header("Set-Cookie", self.session_header())
        if headers:
            for key, value in headers.items():
                self.send_header(key, value)
        self.end_headers()
        self.wfile.write(content)

    def redirect(self, location: str) -> None:
        self.send_response(HTTPStatus.SEE_OTHER)
        self.send_header("Location", location)
        if self.session_header():
            self.send_header("Set-Cookie", self.session_header())
        self.end_headers()

    def form(self) -> dict[str, str]:
        length = int(self.headers.get("Content-Length", "0"))
        raw = self.rfile.read(length).decode("utf-8", "replace")
        parsed = parse_qs(raw, keep_blank_values=True)
        self._last_form_multi = parsed
        return {key: values[0] for key, values in parsed.items()}

    def send_stats_video_page(self, state: AppState, params: dict[str, str], parsed_params: dict[str, list[str]]) -> None:
        player_name = normalize_text(params.get("player_name", ""))
        if not player_name:
            state.last_mode = "video"
            state.error = "請先輸入要搜尋影片的選手。"
            self.redirect("/")
            return
        team_code = normalize_text(params.get("team_code", state.video_team))
        if team_code not in PUBLIC_TEAMS:
            team_code = ""
        team_name = normalize_text(params.get("team_name", ""))
        if not team_name and team_code in PUBLIC_TEAMS:
            team_name = PUBLIC_TEAMS[team_code]
        state.last_mode = "video"
        state.video_player_name = player_name
        state.video_role = "batter" if normalize_text(params.get("role", "")) == "batter" else "pitcher"
        state.video_team = team_code or state.video_team
        state.video_team_name = team_name or state.video_team_name
        state.video_player_id = normalize_text(params.get("player_id", ""))
        state.video_pitch_type = normalize_text(params.get("TaggedPitchType", ""))
        clip_types = [
            clip for clip in parsed_params.get("clip_type", [])
            if normalize_text(clip) in {"hit", "called"}
        ]
        if not clip_types:
            clip_types = ["hit"]
        try:
            state.video_game_limit = max(1, min(10, int(normalize_text(params.get("game_limit", "5")) or "5")))
        except ValueError:
            state.video_game_limit = 5
        try:
            state.video_max_clips = max(1, min(20, int(normalize_text(params.get("max_clips_per_type", "6")) or "6")))
        except ValueError:
            state.video_max_clips = 6
        try:
            state.video_year = int(normalize_text(params.get("date_year", str(datetime.now().year))) or datetime.now().year)
        except ValueError:
            state.video_year = datetime.now().year
        state.video_template_path = normalize_text(params.get("template_path", state.video_template_path)) or state.video_template_path
        state.video_sample_url = normalize_text(params.get("sample_video_url", state.video_sample_url)) or state.video_sample_url
        state.video_sample_curl = params.get("sample_video_curl", state.video_sample_curl).strip()
        params["team_name"] = state.video_team_name
        params["date_year"] = str(state.video_year)
        params["game_limit"] = str(state.video_game_limit)
        pitch_label = dict(STATS_INSIGHT_PITCH_TYPES).get(state.video_pitch_type, state.video_pitch_type or "全部球種")
        label_map = {"hit": "被安打", "called": "見好球"}
        if state.video_sample_curl:
            probe = stats_insight_probe_from_curl(state.video_sample_curl)
        elif "/api/s3_video" in state.video_sample_url and ".m3u8" in state.video_sample_url:
            probe = stats_insight_probe_video_sources(state.video_sample_url)
        else:
            saved_headers = load_stats_insight_video_auth()
            probe = {
                "ok": bool(saved_headers),
                "message": "已沿用本機儲存的 Stats Insight 影片憑證；未額外連線偵測範例頁面。" if saved_headers else "尚未取得 Stats Insight 影片憑證；請先貼一次含 Cookie 的 s3_video cURL。",
                "sources": [],
                "headers": saved_headers,
            }
        tasks = [
            {
                "label": label_map[clip],
                "pitch_label": pitch_label,
                "url": stats_insight_clip_url(params, clip),
            }
            for clip in clip_types
        ]
        self.send_bytes(
            stats_video_plan_view(state, tasks, {
                "player_name": player_name,
                "team_name": state.video_team_name,
                "date_year": str(state.video_year),
                "game_limit": str(state.video_game_limit),
                "max_clips": str(state.video_max_clips),
                "template_path": state.video_template_path,
                "sample_url": state.video_sample_url,
                "probe": probe,
            }),
            "text/html; charset=utf-8",
        )

    def do_GET(self) -> None:
        path = urlparse(self.path).path
        state = self.state()
        if path == "/assets/player-avatars.png":
            asset_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets", "player-avatars.png")
            try:
                with open(asset_path, "rb") as source:
                    self.send_bytes(
                        source.read(), "image/png",
                        cache_control="public, max-age=31536000, immutable",
                    )
            except OSError:
                self.send_bytes(b"Asset not found", "text/plain; charset=utf-8", 404)
            return
        if path in {"/stats-video", "/video-output", "/video-job"}:
            self.send_bytes(removed_video_feature_page(), "text/html; charset=utf-8")
            return
        if path == "/video-output":
            params = parse_qs(urlparse(self.path).query, keep_blank_values=True)
            name = os.path.basename(normalize_text((params.get("name") or [""])[0]))
            file_path = os.path.join(VIDEO_OUTPUT_DIR, name)
            if not name or not os.path.exists(file_path):
                self.send_bytes("找不到檔案。".encode("utf-8"), "text/plain; charset=utf-8", 404)
                return
            content_type = "application/zip" if name.lower().endswith(".zip") else "video/mp4"
            try:
                with open(file_path, "rb") as source:
                    self.send_bytes(
                        source.read(),
                        content_type,
                        headers={"Content-Disposition": f"attachment; filename*=UTF-8''{quote(name)}"},
                    )
            except OSError as exc:
                self.send_bytes(f"無法讀取檔案：{exc}".encode("utf-8"), "text/plain; charset=utf-8", 500)
            return
        if path == "/video-job":
            params = parse_qs(urlparse(self.path).query, keep_blank_values=True)
            job_id = normalize_text((params.get("id") or [""])[0])
            self.send_bytes(video_job_status_view(job_id), "text/html; charset=utf-8")
            return
        if path == "/progress":
            payload = json.dumps({"done": state.progress_done, "total": state.progress_total,
                                  "label": state.progress_label, "running": state.progress_running}, ensure_ascii=False)
            self.send_bytes(payload.encode("utf-8"), "application/json; charset=utf-8")
            return
        with state.lock:
            try:
                if ACCESS_PASSWORD and not state.authorized:
                    if path == "/":
                        self.send_bytes(access_view(state), "text/html; charset=utf-8")
                    else:
                        self.redirect("/")
                    return
                if path == "/":
                    if not state.client.logged_in and not state.client.captcha:
                        state.client.refresh_captcha()
                    self.send_bytes(query_view(state) if state.client.logged_in else login_view(state), "text/html; charset=utf-8")
                elif path == "/pitcher-roles" and state.client.logged_in:
                    params = parse_qs(urlparse(self.path).query)
                    club = normalize_text((params.get("team") or [""])[0])
                    year = int((params.get("year") or [str(datetime.now().year)])[0])
                    roles = state.client.pitcher_roles_for_team(club, year)
                    self.send_bytes(json.dumps(roles, ensure_ascii=False).encode("utf-8"), "application/json; charset=utf-8")
                elif path == "/captcha":
                    if not state.client.captcha:
                        state.client.refresh_captcha()
                    self.send_bytes(state.client.captcha, state.client.captcha_type or "image/jpeg")
                elif path == "/refresh-captcha":
                    state.client.refresh_captcha()
                    state.error = ""
                    self.redirect("/")
                elif path == "/logout":
                    authorized = state.authorized
                    new_state = self.reset_state()
                    new_state.authorized = authorized
                    self.redirect("/")
                elif path == "/stats-video":
                    parsed_params = parse_qs(urlparse(self.path).query, keep_blank_values=True)
                    params = {key: values[0] for key, values in parsed_params.items()}
                    self.send_stats_video_page(state, params, parsed_params)
                elif path == "/download.csv" and state.results:
                    pitcher_team = state.last_query.get("pitcher_team", "")
                    hitter_team = state.last_query.get("hitter_team", "")
                    title = (
                        f"{TEAM_SHORT_NAMES[pitcher_team]}投手對戰{TEAM_SHORT_NAMES[hitter_team]}打者"
                        if pitcher_team in TEAM_SHORT_NAMES and hitter_team in TEAM_SHORT_NAMES
                        else "生涯投打對戰成績"
                    )
                    self.send_bytes(
                        csv_bytes(state.results, title),
                        "text/csv; charset=utf-8",
                        headers={"Content-Disposition": report_filename(title, "csv")},
                    )
                elif path == "/download.xls" and state.results:
                    pitcher_team = state.last_query.get("pitcher_team", "")
                    hitter_team = state.last_query.get("hitter_team", "")
                    if pitcher_team in TEAM_SHORT_NAMES and hitter_team in TEAM_SHORT_NAMES:
                        title = f"{TEAM_SHORT_NAMES[pitcher_team]}投手對戰{TEAM_SHORT_NAMES[hitter_team]}打者"
                    else:
                        title = "生涯投打對戰成績"
                    self.send_bytes(
                        matchup_xls_bytes(state.results, title),
                        "application/vnd.ms-excel; charset=utf-8",
                        headers={"Content-Disposition": report_filename(title, "xls")},
                    )
                elif path == "/starter.csv" and state.starter_results:
                    pitcher = str(state.starter_results[0].get("pitcher", "先發投手"))
                    title = f"{pitcher}先發投手報告"
                    self.send_bytes(
                        starter_csv_bytes(state.starter_matchups, state.starter_results), "text/csv; charset=utf-8",
                        headers={"Content-Disposition": report_filename(title, "csv")},
                    )
                elif path == "/starter.xls" and state.starter_results:
                    pitcher = str(state.starter_results[0].get("pitcher", "先發投手"))
                    title = f"{pitcher}先發投手報告"
                    self.send_bytes(
                        starter_xls_bytes(state.starter_matchups, state.starter_results),
                        "application/vnd.ms-excel; charset=utf-8",
                        headers={"Content-Disposition": report_filename(title, "xls")},
                    )
                elif path == "/hawks.csv" and state.hawks_results:
                    period_name = {"season": "整季", "last5": "近五場", "last10": "近十場"}.get(state.hawks_period, "")
                    situation_name = "得點圈" if state.hawks_risp else ""
                    league_name = "一軍例行賽" if state.hawks_kind == "A" else "二軍例行賽"
                    title = f"台鋼雄鷹{league_name}{period_name}{situation_name}打擊成績"
                    self.send_bytes(hawks_csv_bytes(state.hawks_results, title, state.hawks_kind), "text/csv; charset=utf-8",
                                    headers={"Content-Disposition": report_filename(title, "csv")})
                elif path == "/hawks.xls" and state.hawks_results:
                    period_name = {"season": "整季", "last5": "近五場", "last10": "近十場"}.get(state.hawks_period, "")
                    situation_name = "得點圈" if state.hawks_risp else ""
                    league_name = "一軍例行賽" if state.hawks_kind == "A" else "二軍例行賽"
                    excel_title = f"台鋼雄鷹{league_name}{period_name}{situation_name}打擊成績"
                    self.send_bytes(hawks_xls_bytes(state.hawks_results, excel_title, state.hawks_kind), "application/vnd.ms-excel; charset=utf-8",
                                    headers={"Content-Disposition": report_filename(excel_title, "xls")})
                elif path == "/hawks-pitching.xls" and state.hawks_pitching_results:
                    title = hawks_pitching_report_title(state.hawks_pitching_results)
                    self.send_bytes(
                        hawks_pitching_xls_bytes(state.hawks_pitching_results, title),
                        "application/vnd.ms-excel; charset=utf-8",
                        headers={"Content-Disposition": report_filename(title, "xls")},
                    )
                elif path == "/season-pitching.xls" and state.season_pitching_results:
                    fallback_team = TEAM_SHORT_NAMES.get(state.season_pitching_team, PUBLIC_TEAMS.get(state.season_pitching_team, "球隊"))
                    title = season_pitching_report_title(
                        state.season_pitching_results,
                        fallback_team,
                        state.season_pitching_year,
                        state.season_pitching_kind,
                    )
                    self.send_bytes(
                        season_pitching_xls_bytes(state.season_pitching_results, title),
                        "application/vnd.ms-excel; charset=utf-8",
                        headers={"Content-Disposition": report_filename(title, "xls")},
                    )
                elif path == "/dashboard.xls" and state.dashboard_data:
                    title = f"{TEAM_SHORT_NAMES.get(state.dashboard_team, PUBLIC_TEAMS.get(state.dashboard_team, '球隊'))}近況打擊"
                    self.send_bytes(
                        dashboard_xls_bytes(
                            state.dashboard_data, state.calendar_games,
                            state.dashboard_team, state.calendar_year, state.calendar_month,
                        ),
                        "application/vnd.ms-excel; charset=utf-8",
                        headers={"Content-Disposition": report_filename(title, "xls")},
                    )
                elif path == "/debug.zip" and state.client.debug_reports:
                    self.send_bytes(
                        debug_zip_bytes(state.client),
                        "application/zip",
                        headers={"Content-Disposition": report_filename("TSGscout診斷檔", "zip")},
                    )
                else:
                    self.send_bytes(b"Not found", "text/plain; charset=utf-8", 404)
            except Exception as exc:
                state.error = str(exc)
                self.send_bytes(login_view(state) if not state.client.logged_in else query_view(state), "text/html; charset=utf-8", 500)

    def do_POST(self) -> None:
        path = urlparse(self.path).path
        data = self.form()
        state = self.state()
        with state.lock:
            if path == "/access":
                if ACCESS_PASSWORD and secrets.compare_digest(data.get("access_password", ""), ACCESS_PASSWORD):
                    state.authorized = True
                    state.error = ""
                else:
                    state.authorized = False
                    state.error = "工具進入密碼不正確，請重新輸入。"
                self.redirect("/")
                return
            if ACCESS_PASSWORD and not state.authorized:
                self.redirect("/")
                return
            if path in {"/stats-video", "/stats-video-sample-download", "/stats-video-batch-download"}:
                self.send_bytes(removed_video_feature_page(), "text/html; charset=utf-8")
                return
            if path == "/stats-video":
                self.send_stats_video_page(state, data, getattr(self, "_last_form_multi", {key: [value] for key, value in data.items()}))
                return
            if path == "/stats-video-sample-download":
                source_url = normalize_text(data.get("source_url", ""))
                if "scout.stats-insight.com" not in source_url or ".m3u8" not in source_url:
                    self.send_bytes(page("影片下載失敗｜TSGscout", "<section class='card'><div class='notice error'>影片來源不正確，請重新產生工作清單。</div><a class='button secondary' href='/'>回 TSGscout</a></section>"), "text/html; charset=utf-8")
                    return
                try:
                    headers = json.loads(data.get("headers_json", "{}") or "{}")
                except json.JSONDecodeError:
                    headers = {}
                if not stats_insight_has_auth(headers):
                    saved_headers = load_stats_insight_video_auth()
                    if saved_headers:
                        headers = {**headers, **saved_headers}
                if not stats_insight_has_auth(headers):
                    self.send_bytes(page("影片下載失敗｜TSGscout", "<section class='card'><div class='notice error'>尚未取得 Stats Insight 登入憑證。請回影片剪輯頁，貼上 Network 裡 s3_video 的完整 cURL，內容必須包含 Cookie 或 Authorization。</div><a class='button secondary' href='/'>回 TSGscout</a></section>"), "text/html; charset=utf-8")
                    return
                job_id = start_video_download_job(source_url, headers, data.get("player_name", "TSGscout"))
                self.redirect(f"/video-job?id={quote(job_id)}")
                return
            if path == "/stats-video-batch-download":
                try:
                    headers = json.loads(data.get("headers_json", "{}") or "{}")
                except json.JSONDecodeError:
                    headers = {}
                multi = getattr(self, "_last_form_multi", {key: [value] for key, value in data.items()})
                selected = multi.get("task_index", [])
                tasks = []
                for raw_index in selected:
                    raw_index = normalize_text(raw_index)
                    label = normalize_text(data.get(f"task_label_{raw_index}", ""))
                    pitch_label = normalize_text(data.get(f"task_pitch_label_{raw_index}", ""))
                    task_url = normalize_text(data.get(f"task_url_{raw_index}", ""))
                    if task_url.startswith("https://scout.stats-insight.com/"):
                        tasks.append({
                            "label": label or "影片",
                            "pitch_label": pitch_label or "全部球種",
                            "url": task_url,
                        })
                if not tasks:
                    self.send_bytes(page("影片剪輯失敗｜TSGscout", "<section class='card'><div class='notice error'>請至少勾選一個影片類型。</div><a class='button secondary' href='/'>回 TSGscout</a></section>"), "text/html; charset=utf-8")
                    return
                try:
                    max_clips = max(1, min(20, int(data.get("max_clips", "6"))))
                except ValueError:
                    max_clips = 6
                manual_sources, merged_headers = stats_insight_sources_from_curls(data.get("manual_video_curls", ""), headers)
                headers = merged_headers
                if not stats_insight_has_auth(headers):
                    saved_headers = load_stats_insight_video_auth()
                    if saved_headers:
                        for key, value in saved_headers.items():
                            if value and not headers.get(key):
                                headers[key] = value
                if not manual_sources:
                    self.send_bytes(stats_video_need_sources_page(tasks, headers, data.get("player_name", "TSGscout"), max_clips), "text/html; charset=utf-8")
                    return
                if not stats_insight_has_auth(headers):
                    self.send_bytes(page("影片剪輯失敗｜TSGscout", "<section class='card'><div class='notice error'>已取得影片來源，但尚未取得 Stats Insight 登入憑證。請貼完整 s3_video cURL，內容必須包含 Cookie 或 Authorization；成功一次後工具會記住到本機，下次不用重貼憑證。</div><a class='button secondary' href='/'>回 TSGscout</a></section>"), "text/html; charset=utf-8")
                    return
                job_id = start_stats_video_batch_job(tasks, headers, data.get("player_name", "TSGscout"), max_clips, manual_sources)
                self.redirect(f"/video-job?id={quote(job_id)}")
                return
            if path == "/cache-clear":
                removed = PERSISTENT_PUBLIC_CACHE.clear()
                with GLOBAL_SCHEDULE_CACHE_LOCK:
                    GLOBAL_SCHEDULE_CACHE.clear()
                with GLOBAL_BOX_SCORE_CACHE_LOCK:
                    GLOBAL_BOX_SCORE_CACHE.clear()
                with GLOBAL_COMMAND_CENTER_CACHE_LOCK:
                    GLOBAL_COMMAND_CENTER_CACHE.clear()
                state.last_mode = "home"
                state.error = ""
                state.message = f"已清理 {removed} 筆公開賽程／盒分數快取，並清空戰情中心快取；登入資料未受影響。"
                self.redirect("/")
                return
            if path == "/login":
                try:
                    state.client.login(data.get("account", ""), data.get("password", ""), data.get("captcha", ""))
                except Exception as exc:
                    state.error = str(exc)
                else:
                    try:
                        roster = state.client.load_active_roster(force=True)
                        updated = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(roster.loaded_at))
                        state.error = ""
                        state.message = f"登入成功；已更新六隊一、二軍現役名單，共 {len(roster.players)} 人（{updated}）。"
                    except Exception as exc:
                        state.error = f"登入成功，但現役名單更新失敗：{exc}"
                        state.message = ""
                self.redirect("/")
                return
            if path == "/query":
                state.last_mode = "matchup"
                state.hawks_results = []
                state.hawks_pitching_results = []
                state.recent_results = []
                state.starter_results = []
                state.starter_matchups = []
                try:
                    state.progress_done = 0
                    state.progress_total = 0
                    state.progress_label = "解析選取名單"
                    state.progress_running = True
                    def report_progress(done: int, total: int, label: str) -> None:
                        state.progress_done, state.progress_total, state.progress_label = done, total, label
                    hitter = normalize_text(data.get("hitter", ""))
                    pitcher_text = data.get("pitchers", "")
                    pitcher_names = list(dict.fromkeys(
                        normalize_text(name)
                        for name in re.split(r"[,，;；\n]+", pitcher_text)
                        if normalize_text(name)
                    ))
                    pitcher_accounts = selected_accounts(data, "pitcher_accounts")
                    hitter_accounts = selected_accounts(data, "hitter_accounts")
                    year_start = int(data.get("year_start", "1999"))
                    year_end = int(data.get("year_end", "2026"))
                    if not (1990 <= year_start <= year_end <= 2026):
                        raise RuntimeError("年度範圍不正確。")
                    state.last_query = {
                        "hitter": hitter,
                        "pitchers": pitcher_text,
                        "year_start": str(year_start),
                        "year_end": str(year_end),
                        "pitcher_team": data.get("pitcher_team", ""),
                        "hitter_team": data.get("hitter_team", ""),
                        "pitcher_accounts": ",".join(pitcher_accounts),
                        "hitter_accounts": ",".join(hitter_accounts),
                    }
                    if pitcher_accounts or hitter_accounts:
                        if not pitcher_accounts or not hitter_accounts:
                            raise RuntimeError("使用清單模式時，投手與打者都至少要選擇一位。")
                        pitchers = state.client.players_from_accounts(pitcher_accounts, {"投手"})
                        hitters = state.client.players_from_accounts(hitter_accounts, BATTING_POSITIONS)
                        state.results, state.notes = state.client.query_batch_players(
                            hitters, pitchers, year_start, year_end, report_progress
                        )
                        total_pairs = len(hitters) * len(pitchers)
                        state.message = (
                            f"完成：查詢 {total_pairs} 組，顯示 {len(state.results)} 組有對戰紀錄的結果，"
                            f"略過 {total_pairs - len(state.results)} 組未曾對戰；"
                            f"本次最多只需讀取 {len(pitchers) * 2} 份投手報表。"
                        )
                    else:
                        if not hitter or not pitcher_names:
                            raise RuntimeError("請從清單選擇投手與打者，或使用手動姓名備援。")
                        if len(pitcher_names) > 50:
                            raise RuntimeError("單次最多查詢 50 位投手。")
                        state.results, state.notes = state.client.query_batch(
                            hitter, pitcher_names, year_start, year_end, report_progress
                        )
                        state.message = (
                            f"完成：查詢 {len(pitcher_names)} 組，顯示 {len(state.results)} 組有對戰紀錄的結果，"
                            f"略過 {len(pitcher_names) - len(state.results)} 組未曾對戰；"
                            f"本次最多只需讀取 {len(pitcher_names) * 2} 份投手報表。"
                        )
                    state.error = ""
                except Exception as exc:
                    state.results = []
                    state.notes = []
                    state.error = str(exc)
                    if "登入" in state.error and "失效" in state.error:
                        state.client.logged_in = False
                        state.client.refresh_captcha()
                finally:
                    state.progress_running = False
                self.redirect("/")
                return
            if path == "/starter":
                state.last_mode = "starter"
                state.results = []
                state.hawks_results = []
                state.hawks_pitching_results = []
                state.recent_results = []
                try:
                    account = normalize_text(data.get("pitcher_account", ""))
                    pitcher_name = normalize_player_name(data.get("pitcher_name", ""))
                    year_start = int(data.get("year_start", "1999"))
                    year_end = int(data.get("year_end", "2026"))
                    if not (1990 <= year_start <= year_end <= 2026):
                        raise RuntimeError("年度範圍不正確。")
                    if account:
                        pitchers = state.client.players_from_accounts([account], {"投手"})
                    elif pitcher_name:
                        roster = state.client.load_active_roster()
                        if re.fullmatch(r"\d{1,3}", pitcher_name):
                            matches = [
                                Player(player["name"], player["name"], player["account"], player.get("number", ""))
                                for player in roster.players
                                if player["position"] == "投手" and player.get("number", "") == pitcher_name
                            ]
                        else:
                            matches = [
                                Player(player["name"], player["name"], player["account"], player.get("number", ""))
                                for player in roster.players
                                if player["position"] == "投手" and normalize_player_name(player["name"]) == pitcher_name
                            ]
                        if len(matches) > 1:
                            detail = "背號" if re.fullmatch(r"\d{1,3}", pitcher_name) else "姓名"
                            raise RuntimeError(f"{detail}「{pitcher_name}」對應多位投手，請從即時建議名單點選正確球員。")
                        pitchers = matches or ([] if re.fullmatch(r"\d{1,3}", pitcher_name) else [state.client.resolve_player(pitcher_name)])
                    else:
                        pitchers = []
                    if len(pitchers) != 1:
                        raise RuntimeError(f"找不到投手「{pitcher_name}」，請確認姓名或改用球隊清單。" if pitcher_name else "請選擇一位先發投手。")
                    state.starter_pitcher = pitchers[0].account
                    state.starter_team = ""
                    state.starter_year_start = str(year_start)
                    state.starter_year_end = str(year_end)
                    state.progress_done = 0
                    roster = state.client.load_active_roster()
                    requested_hawks_accounts = selected_accounts(data, "starter_hitter_accounts")
                    # Backward-compatible fallback for old saved pages:
                    # current first-team hitters remain the default.
                    hawks_accounts = starter_hitter_selection(roster, requested_hawks_accounts)
                    if not hawks_accounts:
                        raise RuntimeError("請至少選擇一位台鋼一軍或二軍打者。")
                    state.starter_hitter_accounts = hawks_accounts
                    hawks_hitters = state.client.players_from_accounts(hawks_accounts, BATTING_POSITIONS)
                    state.progress_total = len(hawks_hitters) + 4
                    state.progress_running = True
                    def starter_progress(done: int, total: int, label: str) -> None:
                        state.progress_done, state.progress_label = done, label
                    state.starter_matchups, _ = state.client.query_batch_players(
                        hawks_hitters, pitchers, year_start, year_end, starter_progress
                    )
                    state.starter_matchups = ordered_by_avg(state.starter_matchups)
                    matchup_count = len(hawks_hitters)
                    def split_progress(done: int, total: int, label: str) -> None:
                        state.progress_done, state.progress_label = matchup_count + done, label
                    state.starter_results = state.client.query_starter_report(
                        pitchers[0], year_start, year_end, split_progress
                    )
                    state.starter_results = ordered_by_avg(state.starter_results)
                    state.message = f"完成 {pitchers[0].canonical_name} 對戰所選 {len(hawks_hitters)} 位台鋼打者及生涯左右打報告。"
                    state.error = ""
                except Exception as exc:
                    state.starter_results = []
                    state.starter_matchups = []
                    state.error = str(exc)
                finally:
                    state.progress_running = False
                self.redirect("/")
                return
            if path == "/hawks":
                state.last_mode = "hawks"
                state.results = []
                state.recent_results = []
                state.starter_results = []
                state.starter_matchups = []
                state.hawks_pitching_results = []
                state.season_pitching_results = []
                try:
                    year = int(data.get("year", "2026"))
                    if not 2022 <= year <= 2026:
                        raise RuntimeError("台鋼球季年度不正確。")
                    period = data.get("period", "season")
                    kind = data.get("kind", "A")
                    risp = data.get("risp", "") == "1"
                    state.hawks_results = ordered_batting_results(
                        state.client.query_hawks_batting(period, year, risp, kind), kind
                    )
                    state.hawks_period = period
                    state.hawks_risp = risp
                    state.hawks_kind = kind
                    dates = state.client.last_hawks_game_dates
                    state.hawks_range = (f"{min(dates):%Y/%m/%d}～{max(dates):%Y/%m/%d}" if dates else "")
                    state.message = f"完成台鋼雄鷹 {year} 年{'一軍' if kind == 'A' else '二軍'}例行賽打擊成績。"
                    state.error = ""
                except Exception as exc:
                    state.hawks_results = []
                    state.error = str(exc)
                self.redirect("/")
                return
            if path == "/season-pitching":
                state.last_mode = "hawks"
                state.results = []
                state.hawks_results = []
                state.hawks_pitching_results = []
                state.recent_results = []
                state.starter_results = []
                state.starter_matchups = []
                try:
                    year = int(data.get("year", str(datetime.now().year)))
                    if not 2022 <= year <= 2026:
                        raise RuntimeError("投手整季成績年度不正確。")
                    kind = normalize_text(data.get("kind", "A")).upper()
                    club = normalize_text(data.get("team", "AKP"))
                    if club not in PUBLIC_TEAMS:
                        raise RuntimeError("投手整季成績球隊選擇不正確。")
                    pitchers_text = data.get("pitchers", "")
                    pitcher_tokens = [
                        normalize_text(token)
                        for token in re.split(r"[\n,，;；、]+", pitchers_text)
                        if normalize_text(token)
                    ]
                    state.season_pitching_team = club
                    state.season_pitching_year = year
                    state.season_pitching_kind = kind
                    state.season_pitching_pitchers = pitchers_text
                    state.progress_done = 0
                    state.progress_total = 0
                    level_label = "一軍" if kind == "A" else "二軍"
                    state.progress_label = f"準備{PUBLIC_TEAMS[club]}{level_label}投手整季成績"
                    state.progress_running = True
                    def season_pitching_progress(done: int, total: int, label: str) -> None:
                        state.progress_done, state.progress_total, state.progress_label = done, total, label
                    state.season_pitching_results = state.client.query_team_pitching_season(
                        club, year, kind, season_pitching_progress, pitcher_tokens
                    )
                    selected_note = f"（指定 {len(pitcher_tokens)} 位投手）" if pitcher_tokens else ""
                    state.message = f"完成 {PUBLIC_TEAMS[club]} {year} 年{level_label}例行賽投手整季成績{selected_note}，共 {len(state.season_pitching_results)} 位投手。"
                    state.error = ""
                except Exception as exc:
                    state.season_pitching_results = []
                    state.error = str(exc)
                finally:
                    state.progress_running = False
                self.redirect("/")
                return
            if path == "/hawks-pitching":
                state.last_mode = "hawks"
                state.results = []
                state.hawks_results = []
                state.season_pitching_results = []
                state.recent_results = []
                state.starter_results = []
                state.starter_matchups = []
                try:
                    year = int(data.get("year", str(datetime.now().year)))
                    if not 2022 <= year <= 2026:
                        raise RuntimeError("台鋼投手年度不正確。")
                    pitchers_text = data.get("pitchers", "")
                    pitcher_tokens = [
                        normalize_text(token)
                        for token in re.split(r"[\n,，;；、]+", pitchers_text)
                        if normalize_text(token)
                    ]
                    state.hawks_pitching_pitchers = pitchers_text
                    state.progress_done = 0
                    state.progress_total = 0
                    state.progress_label = "準備台鋼投手對五隊資料"
                    state.progress_running = True
                    def pitching_progress(done: int, total: int, label: str) -> None:
                        state.progress_done, state.progress_total, state.progress_label = done, total, label
                    state.hawks_pitching_results = state.client.query_hawks_pitching_vs_teams(
                        year, "A", pitching_progress, pitcher_tokens
                    )
                    state.hawks_pitching_year = year
                    selected_note = f"（指定 {len(pitcher_tokens)} 位投手）" if pitcher_tokens else ""
                    state.message = f"完成台鋼投手 {year} 年一軍例行賽對五隊投球成績{selected_note}，共 {len(state.hawks_pitching_results)} 筆。"
                    state.error = ""
                except Exception as exc:
                    state.hawks_pitching_results = []
                    state.error = str(exc)
                finally:
                    state.progress_running = False
                self.redirect("/")
                return
            if path == "/dashboard-calendar":
                state.last_mode = "dashboard"
                try:
                    month_value = normalize_text(data.get("month", ""))
                    match = re.fullmatch(r"(20\d{2})-(\d{2})", month_value)
                    if not match:
                        raise RuntimeError("請選擇正確的賽程月份。")
                    year, month = int(match.group(1)), int(match.group(2))
                    club = normalize_text(data.get("club", state.dashboard_team))
                    if club not in PUBLIC_TEAMS:
                        raise RuntimeError("球隊選擇不正確。")
                    if club != state.dashboard_team or not state.dashboard_data:
                        raise RuntimeError("請先從戰情中心選擇球隊並產生資料。")
                    state.calendar_games = state.client.team_calendar(club, year, month)
                    state.calendar_year, state.calendar_month = year, month
                    state.calendar_team = club
                    state.dashboard_team = club
                    state.message = f"已切換至 {PUBLIC_TEAMS[club]} {year} 年 {month} 月行事曆。"
                    state.error = ""
                except Exception as exc:
                    state.error = str(exc)
                self.redirect("/")
                return
            if path == "/dashboard":
                state.last_mode = "dashboard"
                state.results = []
                state.hawks_results = []
                state.hawks_pitching_results = []
                state.recent_results = []
                state.starter_results = []
                state.starter_matchups = []
                try:
                    club = normalize_text(data.get("club", ""))
                    batting_start_text = normalize_text(data.get("batting_start", state.dashboard_start))
                    batting_end_text = normalize_text(data.get("batting_end", state.dashboard_end))
                    batting_start = datetime.strptime(batting_start_text, "%Y-%m-%d")
                    batting_end = datetime.strptime(batting_end_text, "%Y-%m-%d")
                    state.progress_done = 0
                    state.progress_total = 0
                    state.progress_label = "準備戰情資料"
                    state.progress_running = True
                    def dashboard_progress(done: int, total: int, label: str) -> None:
                        state.progress_done, state.progress_total, state.progress_label = done, total, label
                    state.dashboard_data = state.client.team_command_center(
                        club, batting_start=batting_start, batting_end=batting_end,
                        progress=dashboard_progress,
                    )
                    state.dashboard_team = club
                    state.dashboard_start = batting_start_text
                    state.dashboard_end = batting_end_text
                    state.calendar_team = club
                    state.calendar_games = state.client.team_calendar(club, state.calendar_year, state.calendar_month)
                    quality = state.dashboard_data.get("quality", {})
                    state.message = (
                        f"完成 {PUBLIC_TEAMS[club]} 戰情中心；"
                        f"盒分數 {quality.get('成功盒分數', 0)} 場，快取命中 {quality.get('盒分數快取命中', 0)} 場。"
                    )
                    state.error = ""
                except Exception as exc:
                    state.dashboard_data = {}
                    state.error = str(exc)
                finally:
                    state.progress_running = False
                self.redirect("/")
                return
            if path == "/trackman-sessions":
                state.last_mode = "home"
                state.trackman_sessions = []
                state.trackman_report = {}
                state.progress_running = False
                state.message = "TrackMan 功能已從此版本移除。"
                state.error = ""
                self.redirect("/")
                return
            if path == "/trackman-player-report":
                state.last_mode = "home"
                state.trackman_report = {}
                state.progress_running = False
                state.message = "TrackMan 功能已從此版本移除。"
                state.error = ""
                self.redirect("/")
                return
            if path == "/trackman-season-player":
                state.last_mode = "home"
                state.trackman_report = {}
                state.progress_running = False
                state.message = "TrackMan 功能已從此版本移除。"
                state.error = ""
                self.redirect("/")
                return
            if path == "/trackman-load":
                state.last_mode = "home"
                state.trackman_report = {}
                state.progress_running = False
                state.message = "TrackMan 功能已從此版本移除。"
                state.error = ""
                self.redirect("/")
                return
            if path == "/pregame-preview":
                state.last_mode = "home"
                state.pregame_report = {}
                state.pregame_preview = {}
                state.message = "戰前報告功能已移除；請改用戰情中心、先發投手報告或生涯投打對戰。"
                state.error = ""
                self.redirect("/")
                return
            if path == "/pregame-generate":
                state.last_mode = "home"
                state.pregame_report = {}
                state.pregame_preview = {}
                state.progress_running = False
                state.message = "戰前報告功能已移除；請改用戰情中心、先發投手報告或生涯投打對戰。"
                state.error = ""
                self.redirect("/")
                return
        self.send_bytes(b"Not found", "text/plain; charset=utf-8", 404)


def main() -> None:
    if PUBLIC_MODE and not ACCESS_PASSWORD:
        raise SystemExit("公開模式必須設定工具進入密碼：請使用「啟動公開模式.command」，或設定 CPBL_TOOL_ACCESS_PASSWORD。")
    server = ThreadingHTTPServer((BIND_HOST, BIND_PORT), Handler)
    def maintain_cache() -> None:
        while True:
            time.sleep(CACHE_CLEAN_INTERVAL)
            PERSISTENT_PUBLIC_CACHE.cleanup(force=True)
    threading.Thread(target=maintain_cache, name="tsgscout-cache-cleaner", daemon=True).start()
    port = server.server_address[1]
    url = f"http://127.0.0.1:{port}/"
    print(f"TSGscout 已啟動：{url}")
    if PUBLIC_MODE:
        print("公開使用模式已啟用：請透過 HTTPS 反向代理、Cloudflare Tunnel 或 ngrok 對外提供網址。")
        if PUBLIC_URL:
            print("")
            print("=" * 68)
            print(f"請分享給其他使用者的網址：{PUBLIC_URL}")
            print("=" * 68)
            print("")
        else:
            print("請分享給其他使用者的網址：尚未建立公開 HTTPS 網址")
        print("工具進入密碼已設定；每位使用者仍需各自登入 CPBL 紀錄系統。")
        if COOKIE_SECURE:
            print("Cookie Secure 已啟用，適合放在 HTTPS 代理後方。")
    elif SHARED_MODE:
        addresses = local_share_addresses()
        print("同一 Wi-Fi 的其他人可開啟：")
        if addresses:
            for address in addresses:
                print(f"  http://{address}:{port}/")
        else:
            print("  找不到可分享的區網 IP。請到 Mac「系統設定 > Wi‑Fi > 詳細資訊」查看 IP 位址。")
        print("請只在信任的家庭或辦公室 Wi-Fi 使用區網共享。")
    print("關閉此視窗即可停止工具。")
    if AUTO_OPEN_BROWSER:
        threading.Timer(0.7, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
