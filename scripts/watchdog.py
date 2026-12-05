#!/usr/bin/env python3
"""
HasProject Watchdog & FFmpeg 9.1 GPL Orchestrator
Implements all 8 backend safety locks:
1. AES-256-GCM (PBKDF2-HMAC-SHA256 100k, v1||salt16||iv12||ct+tag) compatible with Native Android
2. ffprobe codec/resolution check with independent Video Copy vs Audio Copy
3. Even-dimension rounding (trunc(W/2)*2) on canvas & overlays
4. -reconnect* strictly on HTTP/HTTPS URLs only (never local files)
5. Live + VOD mixing safety (PTS-STARTPTS, eof_action=repeat, amix normalize=0 + alimiter, anullsrc)
6. Multi-stream tee muxer (+global_header, [f=flv:onfail=ignore], URL escaping)
7. Atomic .txt cloud overlay updates + textfile= for all texts + safe 404 image omission
8. Watchdog Fast Restart (ETag Gist polling, pre-swap probe, freeze detect 30s, SIGTERM->SIGKILL, Log Sanitizer)
"""

import os
import re
import sys
import time
import json
import math
import base64
import signal
import shutil
import hashlib
import threading
import subprocess
from datetime import datetime, timezone
from pathlib import Path

try:
    import requests
except ImportError:
    requests = None

try:
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
except ImportError:
    AESGCM = None

WORK_DIR = Path("/tmp/hasproject")
COOKIES_PATH = Path("/tmp/cookies.txt")
FONT_CANDIDATES = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
]
MAX_JOB_SECONDS = 21000  # 5h 50m (safe margin before 6h GitHub limit)
FREEZE_THRESHOLD_SEC = 35
GIST_POLL_SEC = 12

SENSITIVE_STRINGS = set()
RTMP_REGEX = re.compile(r"rtmps?://[^\s'\"|\]]+", re.IGNORECASE)


def now_iso():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def register_secret(val):
    if not val:
        return
    s = str(val).strip()
    if len(s) >= 4:
        SENSITIVE_STRINGS.add(s)
        print(f"::add-mask::{s}", flush=True)


def sanitize_log(text):
    if not text:
        return ""
    out = RTMP_REGEX.sub("[RTMP-REDACTED]", str(text))
    for s in sorted(SENSITIVE_STRINGS, key=len, reverse=True):
        if s in out:
            out = out.replace(s, "[REDACTED]")
    return out


def log(msg):
    print(f"[{datetime.now(timezone.utc).strftime('%H:%M:%S')}] {sanitize_log(msg)}", flush=True)


def even_int(v, minimum=2):
    n = int(round(float(v)))
    n = max(minimum, n)
    return n - (n % 2)


def find_font():
    for fp in FONT_CANDIDATES:
        if os.path.exists(fp):
            return fp
    return FONT_CANDIDATES[0]


# ==============================================================================
# AES-256-GCM DECRYPTION (Matches Java HasNativeBridge byte-for-byte)
# Format: base64( 0x01 || salt(16) || iv(12) || ciphertext+tag(16) )
# ==============================================================================
def decrypt_aes_gcm(b64_payload, secret):
    if AESGCM is None:
        raise RuntimeError("cryptography library not installed")
    raw = base64.b64decode(b64_payload.strip())
    if len(raw) < 1 + 16 + 12 + 16:
        raise ValueError("Payload terlalu pendek atau rusak")
    version = raw[0]
    if version != 1:
        raise ValueError(f"Versi enkripsi tidak didukung: {version}")
    salt = raw[1:17]
    iv = raw[17:29]
    ct_and_tag = raw[29:]
    key = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), salt, 100000, dklen=32)
    aesgcm = AESGCM(key)
    plain = aesgcm.decrypt(iv, ct_and_tag, None)
    return json.loads(plain.decode("utf-8"))


def encrypt_aes_gcm(obj, secret):
    if AESGCM is None:
        raise RuntimeError("cryptography library not installed")
    salt = os.urandom(16)
    iv = os.urandom(12)
    key = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), salt, 100000, dklen=32)
    aesgcm = AESGCM(key)
    ct_and_tag = aesgcm.encrypt(iv, json.dumps(obj, separators=(",", ":")).encode("utf-8"), None)
    return base64.b64encode(b"\x01" + salt + iv + ct_and_tag).decode("ascii")


# ==============================================================================
# GIST CONTROL PLANE (ETag polling = 0 rate limit on 304)
# ==============================================================================
class GistClient:
    def __init__(self, gist_id, token, secret):
        self.gist_id = gist_id.strip()
        self.token = (token or "").strip()
        self.secret = secret
        self.etag = None
        self.last_payload_raw = None
        self.last_live_texts_raw = None
        self.live_texts = {}
        if self.token:
            register_secret(self.token)

    def _headers(self, use_etag=False):
        h = {
            "Accept": "application/vnd.github+json",
            "User-Agent": "HasStudio-Watchdog/5.0",
        }
        if self.token:
            h["Authorization"] = f"Bearer {self.token}"
        if use_etag and self.etag:
            h["If-None-Match"] = self.etag
        return h

    def poll_all(self, use_etag=False):
        """Reads payload.enc AND live_texts.json in ONE ETag-cached GitHub Gist request.
        Returns (cfg_changed, cfg_or_None, texts_changed, live_texts_dict)"""
        url = f"https://api.github.com/gists/{self.gist_id}"
        r = requests.get(url, headers=self._headers(use_etag=use_etag), timeout=20)
        if r.status_code == 304:
            return False, None, False, self.live_texts
        if r.status_code != 200:
            raise RuntimeError(f"Gagal membaca Gist (HTTP {r.status_code})")
        if "ETag" in r.headers:
            self.etag = r.headers["ETag"]
        files = r.json().get("files", {})

        # Check live_texts.json (in-app instant live text updates without FFmpeg restart)
        texts_changed = False
        ltf = files.get("live_texts.json")
        if ltf:
            lt_raw = ltf.get("content", "")
            if ltf.get("truncated") and ltf.get("raw_url"):
                lt_raw = requests.get(ltf["raw_url"], timeout=15).text
            if lt_raw != self.last_live_texts_raw:
                try:
                    parsed_lt = json.loads(lt_raw) if lt_raw.strip() else {}
                    if isinstance(parsed_lt, dict):
                        self.live_texts = parsed_lt
                        self.last_live_texts_raw = lt_raw
                        texts_changed = True
                except Exception:
                    pass

        pf = files.get("payload.enc")
        if not pf:
            raise RuntimeError("File payload.enc tidak ditemukan di Gist")
        enc_content = pf.get("content", "")
        if pf.get("truncated") and pf.get("raw_url"):
            rr = requests.get(pf["raw_url"], timeout=20)
            enc_content = rr.text
        if use_etag and enc_content == self.last_payload_raw:
            return False, None, texts_changed, self.live_texts
        cfg = decrypt_aes_gcm(enc_content, self.secret)
        self.last_payload_raw = enc_content
        # Register sensitive fields immediately
        for t in cfg.get("targets", []):
            register_secret(t.get("key", ""))
            register_secret(t.get("url", ""))
        for v in cfg.get("videos", []):
            hdr = v.get("headers") or {}
            register_secret(hdr.get("cookie", ""))
        return True, cfg, texts_changed, self.live_texts

    def fetch_config(self, use_etag=False):
        changed, cfg, _, _ = self.poll_all(use_etag=use_etag)
        return changed, cfg

    def push_status(self, status_obj):
        """Overwrites compact <2KB status.json on Gist (skipped gracefully if no GIST_TOKEN)"""
        if not self.token:
            return
        try:
            url = f"https://api.github.com/gists/{self.gist_id}"
            body = {
                "files": {
                    "status.json": {
                        "content": json.dumps(status_obj, ensure_ascii=False, indent=2)[:1950]
                    }
                }
            }
            requests.patch(url, headers=self._headers(use_etag=False), json=body, timeout=15)
        except Exception:
            pass


# ==============================================================================
# MEDIA RESOLVER (Direct, Cloud, HLS, DASH, yt-dlp) & FFPROBE
# ==============================================================================
DIRECT_EXTS = (".mp4", ".mkv", ".mov", ".webm", ".flv", ".ts", ".m3u8", ".mpd", ".mp3", ".aac", ".m4a", ".ogg", ".wav", ".opus")


def normalize_cloud_url(url):
    url = (url or "").strip()
    if not url:
        return ""
    # GitHub blob -> raw
    m = re.match(r"^https?://github\.com/([^/]+)/([^/]+)/blob/(.+)$", url)
    if m:
        return f"https://raw.githubusercontent.com/{m.group(1)}/{m.group(2)}/{m.group(3)}"
    # Google Docs -> export txt
    m = re.search(r"docs\.google\.com/document/d/([a-zA-Z0-9_-]+)", url)
    if m:
        return f"https://docs.google.com/document/d/{m.group(1)}/export?format=txt"
    # Google Drive file/d/ID
    m = re.search(r"drive\.google\.com/file/d/([a-zA-Z0-9_-]+)", url)
    if m:
        return f"https://drive.google.com/uc?export=download&id={m.group(1)}"
    # Dontpad -> .txt endpoint
    m = re.match(r"^(https?://(?:www\.)?dontpad\.com/.+?)/?$", url, re.IGNORECASE)
    if m:
        base = m.group(1)
        return base if base.lower().endswith(".txt") else base + ".txt"
    # Dropbox dl=0 -> dl=1
    if "dropbox.com" in url and "dl=0" in url:
        return url.replace("dl=0", "dl=1")
    return url


_FFMPEG_CAPS_CACHE = None


def probe_ffmpeg_caps():
    """Detect supported HLS demuxer & FIFO muxer flags on the installed FFmpeg build."""
    global _FFMPEG_CAPS_CACHE
    if _FFMPEG_CAPS_CACHE is not None:
        return _FFMPEG_CAPS_CACHE
    caps = {"hls_persistent": False, "hls_multiple": False, "hls_live_start": False, "hls_max_reload": False, "fifo_muxer": False, "drawtext_text_align": False}
    try:
        r = subprocess.run(["ffmpeg", "-hide_banner", "-h", "demuxer=hls"], capture_output=True, text=True, timeout=10)
        out = (r.stdout or "") + (r.stderr or "")
        caps["hls_persistent"] = "http_persistent" in out
        caps["hls_multiple"] = "http_multiple" in out
        caps["hls_live_start"] = "live_start_index" in out
        caps["hls_max_reload"] = "max_reload" in out
    except Exception:
        pass
    try:
        r2 = subprocess.run(["ffmpeg", "-hide_banner", "-h", "muxer=fifo"], capture_output=True, text=True, timeout=10)
        out2 = (r2.stdout or "") + (r2.stderr or "")
        caps["fifo_muxer"] = "fifo_format" in out2 and "drop_pkts_on_overflow" in out2
    except Exception:
        pass
    try:
        r3 = subprocess.run(["ffmpeg", "-hide_banner", "-h", "filter=drawtext"], capture_output=True, text=True, timeout=10)
        out3 = (r3.stdout or "") + (r3.stderr or "")
        caps["drawtext_text_align"] = "text_align" in out3
    except Exception:
        pass
    _FFMPEG_CAPS_CACHE = caps
    return caps


_STREAMLINK_CAPS_CACHE = None


def probe_streamlink_caps():
    global _STREAMLINK_CAPS_CACHE
    if _STREAMLINK_CAPS_CACHE is not None:
        return _STREAMLINK_CAPS_CACHE
    caps = {"seg_attempts": False, "seg_timeout": False}
    try:
        r = subprocess.run(["streamlink", "--help"], capture_output=True, text=True, timeout=10)
        out = (r.stdout or "") + (r.stderr or "")
        caps["seg_attempts"] = "--stream-segment-attempts" in out
        caps["seg_timeout"] = "--stream-segment-timeout" in out
    except Exception:
        pass
    _STREAMLINK_CAPS_CACHE = caps
    return caps


def is_hls_url(path):
    low = str(path or "").lower()
    clean = low.split("?")[0]
    return clean.endswith(".m3u8") or ".m3u8" in low or "hls_playlist" in low or "hls_chunklist" in low


def is_http_url(path):
    return str(path).lower().startswith(("http://", "https://"))


COOKIE_ENV_VARS = (
    "YT_COOKIES",
    "COOKIE_TIKTOK",
    "COOKIE_X",
    "COOKIE_KICK",
    "COOKIE_IG",
    "COOKIE_OTHER",
)


def setup_cookies_file():
    dedup = {}
    active_names = []
    for env_name in COOKIE_ENV_VARS:
        raw = os.environ.get(env_name, "").strip()
        if not raw:
            continue
        added = 0
        for ln in raw.splitlines():
            s = ln.strip()
            if not s:
                continue
            if s.startswith("#") and not s.startswith("#HttpOnly_"):
                continue
            parts = s.split("\t")
            if len(parts) >= 7:
                dom = parts[0].replace("#HttpOnly_", "").lower()
                key = (dom, parts[2], parts[5])
                dedup[key] = "\t".join(parts[:7])
                added += 1
        if added > 0:
            active_names.append(env_name)
    if not dedup:
        return None, []
    try:
        content = "# Netscape HTTP Cookie File\n" + "\n".join(dedup.values()) + "\n"
        COOKIES_PATH.write_text(content, encoding="utf-8")
        return str(COOKIES_PATH), active_names
    except Exception:
        return None, []


def extract_domain_cookie_header(url):
    """Extract only domain-matching cookies from /tmp/cookies.txt to prevent HTTP 431 or leaks."""
    if not COOKIES_PATH.exists():
        return ""
    m = re.match(r"^https?://([^/:]+)", str(url or "").strip(), re.IGNORECASE)
    if not m:
        return ""
    host = m.group(1).lower()
    pairs = {}
    try:
        for line in COOKIES_PATH.read_text(encoding="utf-8", errors="ignore").splitlines():
            line = line.strip()
            if not line or (line.startswith("#") and not line.startswith("#HttpOnly_")):
                continue
            if line.startswith("#HttpOnly_"):
                line = line[len("#HttpOnly_"):]
            parts = line.split("\t")
            if len(parts) < 7:
                continue
            dom = parts[0].lstrip(".").lower()
            name, val = parts[5].strip(), parts[6].strip()
            if not dom or not name:
                continue
            if host == dom or host.endswith("." + dom):
                pairs[name] = val
    except Exception:
        return ""
    if not pairs:
        return ""
    out = "; ".join(f"{k}={v}" for k, v in pairs.items())
    return out[:3500]


def auto_fill_headers(url, headers_dict, header_mode="auto"):
    """Safe whitelist auto-headers: only exclusive anti-hotlink CDNs get auto Referer/Origin."""
    if str(header_mode or "auto").lower() == "none":
        return {}
    hdr = {k: v for k, v in dict(headers_dict or {}).items() if v}
    low = str(url or "").lower()
    if not hdr.get("referer"):
        # Strict whitelist: ONLY exclusive single-platform CDNs known to require anti-hotlink headers
        if "pstatic.net" in low or "chzzk.naver.com" in low:
            hdr["referer"] = "https://chzzk.naver.com/"
            hdr.setdefault("origin", "https://chzzk.naver.com")
        elif "bilivideo.com" in low or "bilivideo.cn" in low:
            hdr["referer"] = "https://www.bilibili.com/"
            hdr.setdefault("origin", "https://www.bilibili.com")
        elif "vidio.com" in low or "vidio-com.akamaized.net" in low:
            hdr["referer"] = "https://www.vidio.com/"
            hdr.setdefault("origin", "https://www.vidio.com")
    if hdr.get("referer") and not hdr.get("origin"):
        m = re.match(r"^(https?://[^/]+)", hdr["referer"])
        if m:
            hdr["origin"] = m.group(1)
    if not hdr.get("cookie") and is_http_url(url):
        dom_ck = extract_domain_cookie_header(url)
        if dom_ck:
            hdr["cookie"] = dom_ck
    return hdr


def guess_fallback_headers(url, existing_headers=None):
    """Fallback headers used ONLY if initial clean probe fails (e.g., 403 on Kick/TikTok/X direct CDN)."""
    hdr = dict(existing_headers or {})
    low = str(url or "").lower()
    added = False
    if not hdr.get("referer"):
        if "kick.com" in low or "live-video.net" in low:
            hdr["referer"] = "https://kick.com/"
            hdr["origin"] = "https://kick.com"
            added = True
        elif "tiktok" in low:
            hdr["referer"] = "https://www.tiktok.com/"
            hdr["origin"] = "https://www.tiktok.com"
            added = True
        elif "twimg.com" in low or "pscp.tv" in low or "periscope" in low:
            hdr["referer"] = "https://x.com/"
            hdr["origin"] = "https://x.com"
            added = True
        elif "cdninstagram" in low or "instagram" in low:
            hdr["referer"] = "https://www.instagram.com/"
            hdr["origin"] = "https://www.instagram.com"
            added = True
        elif "fbcdn" in low or "facebook" in low:
            hdr["referer"] = "https://www.facebook.com/"
            hdr["origin"] = "https://www.facebook.com"
            added = True
    if not hdr.get("userAgent"):
        hdr["userAgent"] = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
        added = True
    return hdr if added else None


def build_header_string(headers_dict):
    if not headers_dict:
        return ""
    lines = []
    if headers_dict.get("referer"):
        lines.append(f"Referer: {headers_dict['referer']}")
    if headers_dict.get("origin"):
        lines.append(f"Origin: {headers_dict['origin']}")
    if headers_dict.get("userAgent"):
        lines.append(f"User-Agent: {headers_dict['userAgent']}")
    if headers_dict.get("cookie"):
        lines.append(f"Cookie: {headers_dict['cookie']}")
    return "\r\n".join(lines) + ("\r\n" if lines else "")


def detect_live_from_manifest(url, headers_dict=None):
    low = url.lower().split("?")[0]
    req_headers = {"User-Agent": (headers_dict or {}).get("userAgent") or "Mozilla/5.0"}
    if (headers_dict or {}).get("referer"):
        req_headers["Referer"] = headers_dict["referer"]
    if (headers_dict or {}).get("cookie"):
        req_headers["Cookie"] = headers_dict["cookie"]
    try:
        if low.endswith(".m3u8"):
            r = requests.get(url, headers=req_headers, timeout=12)
            txt = r.text
            if "#EXT-X-STREAM-INF" in txt:
                # Master playlist; peek first variant if relative/absolute
                for line in txt.splitlines():
                    line = line.strip()
                    if line and not line.startswith("#"):
                        sub = line if line.startswith("http") else requests.compat.urljoin(url, line)
                        r2 = requests.get(sub, headers=req_headers, timeout=12)
                        return "#EXT-X-ENDLIST" not in r2.text
            return "#EXT-X-ENDLIST" not in txt
        if low.endswith(".mpd"):
            r = requests.get(url, headers=req_headers, timeout=12)
            return 'type="dynamic"' in r.text.lower()
    except Exception:
        pass
    return False


def needs_ytdlp(url):
    low = url.lower().split("?")[0]
    if low.endswith(DIRECT_EXTS):
        return False
    if any(k in low for k in ("drive.google.com", "raw.githubusercontent.com", "dropbox.com", "dl.dropboxusercontent.com")):
        return False
    return is_http_url(url)


def is_youtube_page_url(url):
    low = str(url or "").lower()
    return "youtube.com/" in low or "youtu.be/" in low


def build_ytdlp_format_selector(ph, pfps, is_audio_only=False, hls_only=False):
    if is_audio_only or ph == -1:
        if hls_only:
            if ph > 0:
                return f"b[height<={ph}][protocol*=m3u8]/w[protocol*=m3u8]/b[protocol*=m3u8]"
            return "b[height<=360][protocol*=m3u8]/b[height<=480][protocol*=m3u8]/w[protocol*=m3u8]/b[protocol*=m3u8]"
        if ph > 0:
            return f"bestaudio[ext=m4a]/bestaudio/b[height<={ph}][protocol*=m3u8]/best[height<={ph}]/b"
        return "bestaudio[ext=m4a]/bestaudio/b[height<=360][protocol*=m3u8]/best"
    if hls_only:
        if ph > 0 and pfps > 0 and pfps <= 35:
            return f"b[height<={ph}][fps<=?35][protocol*=m3u8]/b[height<={ph}][protocol*=m3u8]/b[protocol*=m3u8]"
        if ph > 0:
            return f"b[height<={ph}][protocol*=m3u8]/b[protocol*=m3u8]"
        return "b[height<=1080][protocol*=m3u8]/b[protocol*=m3u8]"
    if ph > 0 and pfps > 0 and pfps <= 35:
        return (
            f"b[height<={ph}][fps<=?35][protocol*=m3u8]/"
            f"b[height<={ph}][protocol*=m3u8]/"
            f"bestvideo[height<={ph}][fps<=?35][vcodec^=avc1][ext=mp4]+bestaudio[ext=m4a]/"
            f"bestvideo[height<={ph}][ext=mp4]+bestaudio[ext=m4a]/"
            f"best[height<={ph}]/b"
        )
    if ph > 0:
        return (
            f"b[height<={ph}][protocol*=m3u8]/"
            f"bestvideo[height<={ph}][vcodec^=avc1][ext=mp4]+bestaudio[ext=m4a]/"
            f"bestvideo[height<={ph}][ext=mp4]+bestaudio[ext=m4a]/"
            f"best[height<={ph}]/b"
        )
    return (
        "b[height<=1080][protocol*=m3u8]/"
        "b[protocol*=m3u8]/"
        "bestvideo[height<=1080][vcodec^=avc1][ext=mp4]+bestaudio[ext=m4a]/"
        "bestvideo[height<=1080][ext=mp4]+bestaudio[ext=m4a]/"
        "best[height<=1080][ext=mp4]/best[ext=mp4]/b"
    )


def _parse_yt_meta_line(line):
    """Parse yt-dlp --print line: is_live|width|height|fps|vcodec|acodec"""
    parts = [p.strip() for p in (line or "").split("|")]
    if len(parts) < 6:
        return None, None
    first = parts[0].lower()
    if first not in ("true", "false", "none", "na"):
        return None, None
    det_live = (first == "true")
    def _to_int(s, d):
        try:
            v = int(float(s))
            return v if v > 0 else d
        except Exception:
            return d
    def _to_fps(s):
        try:
            v = float(s)
            return round(v, 2) if 5.0 <= v <= 120.0 else 30.0
        except Exception:
            return 30.0
    vc_raw = parts[4].lower()
    ac_raw = parts[5].lower()
    vcodec = "h264" if ("avc" in vc_raw or "h264" in vc_raw) else ("" if vc_raw in ("none", "na", "") else vc_raw.split(".")[0])
    acodec = "aac" if ("mp4a" in ac_raw or "aac" in ac_raw) else ("" if ac_raw in ("none", "na", "") else ac_raw.split(".")[0])
    meta = {
        "has_video": True,
        "has_audio": True,
        "vcodec": vcodec or "h264",
        "acodec": acodec or "aac",
        "width": _to_int(parts[1], 1280),
        "height": _to_int(parts[2], 720),
        "fps": _to_fps(parts[3]),
        "bitrate": 0,
    }
    return det_live, meta


def run_ytdlp_resolve(page_url, fmt_str, hmode, hdr, raw_headers_dict=None, extra_args=None, use_cookies=True, use_impersonate=False):
    cmd = ["yt-dlp", "--no-playlist", "--no-warnings", "--print", "%(is_live)s|%(width)s|%(height)s|%(fps)s|%(vcodec)s|%(acodec)s", "-g"]
    if use_cookies and COOKIES_PATH.exists() and COOKIES_PATH.stat().st_size > 20:
        cmd += ["--cookies", str(COOKIES_PATH)]
    if shutil.which("node"):
        cmd += ["--js-runtimes", "node"]
    if use_impersonate:
        cmd += ["--impersonate", "chrome"]
    if extra_args:
        cmd += list(extra_args)
    cmd += ["-f", fmt_str]
    if hmode != "none":
        if hdr.get("referer"):
            cmd += ["--add-header", f"Referer:{hdr['referer']}"]
        if hdr.get("userAgent"):
            cmd += ["--user-agent", hdr["userAgent"]]
        if (raw_headers_dict or {}).get("cookie"):
            cmd += ["--add-header", f"Cookie:{raw_headers_dict['cookie']}"]
    cmd.append(page_url)
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=35)
    if proc.returncode != 0:
        err_line = next((ln.strip() for ln in (proc.stderr or "").splitlines() if ln.strip()), "")
        return False, False, [], err_line, None
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    det_live = False
    yt_meta = None
    urls = []
    for ln in lines:
        if ln.startswith("http"):
            urls.append(ln)
        elif yt_meta is None and "|" in ln:
            dl, ym = _parse_yt_meta_line(ln)
            if ym is not None:
                det_live = dl
                yt_meta = ym
        elif yt_meta is None and ln.lower() in ("true", "false", "none", "na"):
            det_live = (ln.lower() == "true")
    return bool(urls), det_live, urls, "", yt_meta


def resolve_media_url(url, mode="auto", headers_dict=None, is_audio_only=False, preferred_height=0, preferred_fps=0, source_url="", header_mode="auto", probe_recipe=None):
    """
    Returns dict: {url, auto_audio_url, is_live, headers, ytdlp_pipe_cmd, source_page_url}
    Fixes YouTube Live DASH 2.8s EOF by prioritizing HLS (.m3u8) via web_safari/tv clients
    and falling back to continuous yt-dlp stdout pipe if a live stream is DASH-only.
    """
    url = normalize_cloud_url(url)
    # If URL is IP-locked googlevideo.com and we have original YouTube page URL, resolve fresh from runner IP
    if source_url and "googlevideo.com" in url.lower():
        url = normalize_cloud_url(source_url)
    orig_page_url = url
    hmode = str(header_mode or "auto").lower()
    hdr = auto_fill_headers(url, headers_dict, hmode)
    auto_audio = ""
    detected_live = False
    ytdlp_pipe_cmd = None
    yt_meta = None
    rec = probe_recipe if isinstance(probe_recipe, dict) else {}
    rec_use_ck = rec.get("useCookies", True) if rec else True
    rec_use_imp = bool(rec.get("useImpersonate", False))
    rec_yt_cli = (rec.get("ytClient") or "").strip()

    # Twitch live video is handled natively by streamlink (faster & more reliable than yt-dlp);
    # for audio-only BG music, let yt-dlp resolve the direct HLS/audio_only URL so FFmpeg can mix it!
    is_twitch = "twitch.tv/" in url.lower() and "/videos/" not in url.lower()
    if is_twitch and not is_audio_only and shutil.which("streamlink"):
        return {
            "url": url,
            "auto_audio_url": "",
            "is_live": True,
            "headers": hdr,
            "ytdlp_pipe_cmd": None,
            "source_page_url": orig_page_url,
        }

    if needs_ytdlp(url) and shutil.which("yt-dlp"):
        ph = int(preferred_height or 0)
        pfps = int(preferred_fps or 0)
        is_yt = is_youtube_page_url(url)
        fmt_main = build_ytdlp_format_selector(ph, pfps, is_audio_only=is_audio_only, hls_only=False)
        fmt_hls = build_ytdlp_format_selector(ph, pfps, is_audio_only=is_audio_only, hls_only=True)

        resolved_urls = []
        last_err = ""
        try:
            # 0. If user applied a verified Server Probe recipe with specific ytClient or impersonate, try it first!
            if rec and (rec_yt_cli or rec_use_imp):
                ex = ["--extractor-args", f"youtube:player_client={rec_yt_cli}"] if rec_yt_cli else None
                ok_p, dl_p, u_p, err_p, ym_p = run_ytdlp_resolve(
                    url, fmt_hls if (is_yt and (mode == "live" or "/live/" in url.lower())) else fmt_main,
                    hmode, hdr, headers_dict, extra_args=ex,
                    use_cookies=bool(rec_use_ck), use_impersonate=rec_use_imp
                )
                if ok_p and u_p:
                    detected_live = dl_p
                    resolved_urls = u_p
                    yt_meta = ym_p
                    log(f"[Resolver] Memakai resep Tes Server (imp={rec_use_imp}, client={rec_yt_cli or 'default'}).")
                elif err_p:
                    last_err = err_p

            # For YouTube live links (both Video & BG Audio), try HLS-friendly clients first so yt-dlp returns .m3u8
            if not resolved_urls and is_yt and (mode == "live" or "/live/" in url.lower()):
                ok_h, dl_h, u_h, err_h, ym_h = run_ytdlp_resolve(
                    url, fmt_hls, hmode, hdr, headers_dict,
                    extra_args=["--extractor-args", "youtube:player_client=web_safari,tv,web"],
                    use_cookies=bool(rec_use_ck), use_impersonate=rec_use_imp
                )
                if ok_h and u_h and is_hls_url(u_h[0]):
                    detected_live = dl_h or True
                    resolved_urls = u_h
                    yt_meta = ym_h
                    log(f"[Resolver] YouTube Live {'Audio ' if is_audio_only else ''}HLS (.m3u8) berhasil diambil via web_safari/tv.")
                elif err_h:
                    last_err = err_h

            # Standard yt-dlp resolve
            if not resolved_urls:
                ok_s, dl_s, u_s, err_s, ym_s = run_ytdlp_resolve(
                    url, fmt_main, hmode, hdr, headers_dict,
                    use_cookies=bool(rec_use_ck), use_impersonate=rec_use_imp
                )
                if ok_s and u_s:
                    detected_live = dl_s
                    resolved_urls = u_s
                    yt_meta = ym_s
                elif err_s:
                    last_err = err_s

            # Critical anti-2.8s-EOF guard: if YouTube Live returned non-HLS DASH videoplayback URL, force HLS retry!
            if is_yt and resolved_urls and (detected_live or mode == "live") and not is_hls_url(resolved_urls[0]):
                log("[Resolver] YouTube Live mengembalikan DASH (rawan EOF 3 detik) — mencoba ulang paksa HLS (.m3u8)...")
                for client_arg in ("youtube:player_client=web_safari,tv", "youtube:player_client=ios,mweb", "youtube:player_client=tv,web"):
                    ok_r, dl_r, u_r, _, ym_r = run_ytdlp_resolve(
                        url, fmt_hls, hmode, hdr, headers_dict,
                        extra_args=["--extractor-args", client_arg],
                        use_cookies=bool(rec_use_ck), use_impersonate=rec_use_imp
                    )
                    if ok_r and u_r and is_hls_url(u_r[0]):
                        detected_live = dl_r or True
                        resolved_urls = u_r
                        yt_meta = ym_r or yt_meta
                        log(f"[Resolver] Sukses dapat HLS (.m3u8) via {client_arg}!")
                        break

            if resolved_urls:
                url = resolved_urls[0]
                if len(resolved_urls) >= 2 and not is_audio_only:
                    auto_audio = resolved_urls[1]
            elif last_err:
                log(f"[Resolver] Peringatan yt-dlp: {last_err[:180]}")
        except Exception as e:
            log(f"Info yt-dlp fallback ke URL langsung: {e}")

    if mode == "live":
        is_live = True
    elif mode == "vod":
        is_live = False
    else:
        is_live = detected_live or detect_live_from_manifest(url, hdr)

    # If STILL a live YouTube DASH videoplayback URL (not HLS), use continuous yt-dlp stdout pipe instead of raw FFmpeg!
    low_u = url.lower()
    if (
        is_live
        and not is_hls_url(url)
        and ("googlevideo.com/videoplayback" in low_u or "source=yt_live_broadcast" in low_u)
        and is_youtube_page_url(orig_page_url)
        and shutil.which("yt-dlp")
    ):
        ph = int(preferred_height or 0)
        pfps = int(preferred_fps or 0)
        fmt_pipe = build_ytdlp_format_selector(ph, pfps, is_audio_only=is_audio_only, hls_only=False)
        p_cmd = ["yt-dlp", "--no-playlist", "--no-part", "--quiet", "--no-warnings", "-f", fmt_pipe, "-o", "-"]
        if COOKIES_PATH.exists() and COOKIES_PATH.stat().st_size > 20:
            p_cmd += ["--cookies", str(COOKIES_PATH)]
        if shutil.which("node"):
            p_cmd += ["--js-runtimes", "node"]
        p_cmd.append(orig_page_url)
        ytdlp_pipe_cmd = p_cmd
        auto_audio = ""
        log("[Resolver] Stream live DASH-only terdeteksi — mengaktifkan pipa kontinu yt-dlp -> FFmpeg.")

    hdr = auto_fill_headers(url, hdr, hmode)
    return {
        "url": url,
        "auto_audio_url": auto_audio,
        "is_live": is_live,
        "headers": hdr,
        "ytdlp_pipe_cmd": ytdlp_pipe_cmd,
        "source_page_url": orig_page_url,
        "yt_meta": yt_meta,
    }


def ffprobe_media(url, headers_dict=None, timeout=18):
    cmd = ["ffprobe", "-v", "error", "-analyzeduration", "3000000", "-probesize", "3000000", "-print_format", "json", "-show_streams", "-show_format"]
    if is_http_url(url):
        hstr = build_header_string(headers_dict)
        if hstr:
            cmd += ["-headers", hstr]
        cmd += ["-rw_timeout", "10000000"]
    cmd.append(url)
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        if p.returncode != 0:
            err_msg = (p.stderr or "").strip().splitlines()
            if err_msg:
                log(f"[ffprobe] Gagal ({p.returncode}): {err_msg[0][:140]}")
            return None
        data = json.loads(p.stdout)
        v_stream = next((s for s in data.get("streams", []) if s.get("codec_type") == "video"), None)
        a_stream = next((s for s in data.get("streams", []) if s.get("codec_type") == "audio"), None)
        fps = 30.0
        if v_stream:
            rfr = v_stream.get("avg_frame_rate") or v_stream.get("r_frame_rate") or "30/1"
            try:
                num, den = rfr.split("/")
                if float(den) > 0:
                    val = float(num) / float(den)
                    if 5.0 <= val <= 120.0:
                        fps = round(val, 2)
            except Exception:
                pass
        return {
            "has_video": v_stream is not None,
            "has_audio": a_stream is not None,
            "vcodec": (v_stream or {}).get("codec_name", ""),
            "acodec": (a_stream or {}).get("codec_name", ""),
            "width": int((v_stream or {}).get("width") or 1280),
            "height": int((v_stream or {}).get("height") or 720),
            "fps": fps,
            "bitrate": int((data.get("format") or {}).get("bit_rate") or 0),
        }
    except subprocess.TimeoutExpired:
        log(f"[ffprobe] Timeout ({timeout}s) membaca metadata stream.")
        return None
    except Exception as e:
        log(f"[ffprobe] Exception: {str(e)[:120]}")
        return None


def download_asset(url, dest_path, headers_dict=None, timeout=20):
    url = normalize_cloud_url(url)
    if not url:
        return False
    req_h = {"User-Agent": (headers_dict or {}).get("userAgent") or "Mozilla/5.0"}
    if (headers_dict or {}).get("referer"):
        req_h["Referer"] = headers_dict["referer"]
    if (headers_dict or {}).get("cookie"):
        req_h["Cookie"] = headers_dict["cookie"]
    try:
        with requests.get(url, headers=req_h, stream=True, timeout=timeout) as r:
            if r.status_code != 200:
                return False
            tmp = str(dest_path) + ".tmp"
            with open(tmp, "wb") as f:
                for chunk in r.iter_content(chunk_size=65536):
                    if chunk:
                        f.write(chunk)
            if os.path.getsize(tmp) == 0:
                os.remove(tmp)
                return False
            os.replace(tmp, dest_path)
            return True
    except Exception:
        return False


def atomic_write_text(dest_path, content):
    tmp = str(dest_path) + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(content)
    os.replace(tmp, dest_path)


# ==============================================================================
# CLOUD TEXT SYNC THREAD (Atomic write every 10s)
# ==============================================================================
class CloudTextSyncer:
    """Fast cache-free cloud text syncer:
    - GitHub Repo & Gist -> GitHub API + ETag (zero 5-min Fastly CDN cache!)
    - Google Docs -> /export?format=txt + BOM strip
    - Dontpad & others -> cache-buster query param + no-cache headers
    - Per-item interval (1..120s), writes exact 0-byte file when empty for 100% transparency.
    """
    def __init__(self, github_token=""):
        self.github_token = (github_token or "").strip()
        self.items = []  # list of dicts
        self.stop_event = threading.Event()
        self.thread = None

    def register(self, raw_url, path, interval=5):
        iv = max(1, min(120, int(interval or 5)))
        self.items.append({
            "raw_url": (raw_url or "").strip(),
            "norm_url": normalize_cloud_url(raw_url),
            "path": path,
            "interval": iv,
            "next_run": 0.0,
            "etag": None,
            "last_text": None,
        })

    def _fetch_text_for_item(self, it):
        raw = it["raw_url"]
        norm = it["norm_url"]
        gh_hdr = {"User-Agent": "HasStudio-Watchdog/5.0"}
        if self.github_token:
            gh_hdr["Authorization"] = f"Bearer {self.github_token}"
        if it["etag"]:
            gh_hdr["If-None-Match"] = it["etag"]

        # 1. GitHub Repo (github.com/owner/repo/blob/branch/path or raw.githubusercontent.com/owner/repo/branch/path)
        m_gh = re.match(r"^https?://github\.com/([^/]+)/([^/]+)/blob/([^/]+)/(.+)$", raw) or                re.match(r"^https?://raw\.githubusercontent\.com/([^/]+)/([^/]+)/([^/]+)/(.+)$", norm)
        if m_gh:
            owner, repo, branch, fpath = m_gh.group(1), m_gh.group(2), m_gh.group(3), m_gh.group(4).split("?")[0]
            api_url = f"https://api.github.com/repos/{owner}/{repo}/contents/{fpath}?ref={branch}"
            h = dict(gh_hdr)
            h["Accept"] = "application/vnd.github.raw+json"
            r = requests.get(api_url, headers=h, timeout=10)
            if r.status_code == 304:
                return None  # unchanged
            if r.status_code == 200:
                if "ETag" in r.headers:
                    it["etag"] = r.headers["ETag"]
                return r.text

        # 2. GitHub Gist raw or page URL
        m_gist = re.search(r"gist\.githubusercontent\.com/[^/]+/([a-f0-9]+)/(?:raw(?:/[^/]+)?/)?([^?]+)?", raw, re.I) or                  re.search(r"gist\.github\.com/[^/]+/([a-f0-9]+)", raw, re.I)
        if m_gist:
            gid = m_gist.group(1)
            fname = (m_gist.group(2) if m_gist.lastindex and m_gist.lastindex >= 2 else "") or ""
            h = dict(gh_hdr)
            h["Accept"] = "application/vnd.github+json"
            r = requests.get(f"https://api.github.com/gists/{gid}", headers=h, timeout=10)
            if r.status_code == 304:
                return None
            if r.status_code == 200:
                if "ETag" in r.headers:
                    it["etag"] = r.headers["ETag"]
                gfiles = r.json().get("files") or {}
                if fname and fname in gfiles:
                    return gfiles[fname].get("content", "")
                for _, fobj in gfiles.items():
                    return fobj.get("content", "")

        # 3. Google Docs, Dontpad, Dropbox, Custom HTTP (with cache-buster)
        sep = "&" if "?" in norm else "?"
        bust_url = f"{norm}{sep}_cb={int(time.time() * 1000)}"
        r = requests.get(bust_url, timeout=10, headers={
            "Cache-Control": "no-cache, no-store, max-age=0",
            "Pragma": "no-cache",
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/131.0.0.0 Safari/537.36",
        })
        if r.status_code == 200:
            return r.text
        return None

    def sync_once(self, force=False):
        now = time.time()
        for it in self.items:
            if not force and now < it["next_run"]:
                continue
            it["next_run"] = now + it["interval"]
            try:
                txt = self._fetch_text_for_item(it)
                if txt is not None:
                    clean = txt.lstrip("\ufeff").strip()
                    if clean != it["last_text"] or not os.path.exists(it["path"]):
                        atomic_write_text(it["path"], clean)
                        it["last_text"] = clean
                elif not os.path.exists(it["path"]):
                    atomic_write_text(it["path"], "")
            except Exception:
                if not os.path.exists(it["path"]):
                    atomic_write_text(it["path"], "")

    def start(self):
        if not self.items:
            return
        self.sync_once(force=True)
        self.stop_event.clear()
        self.thread = threading.Thread(target=self._loop, daemon=True)
        self.thread.start()

    def _loop(self):
        while not self.stop_event.wait(1):
            self.sync_once(force=False)

    def stop(self):
        self.stop_event.set()
        if self.thread and self.thread.is_alive():
            self.thread.join(timeout=2)


# ==============================================================================
# TEE MUXER URL ESCAPING & RTMP BUILDER
# ==============================================================================
def build_rtmp_url(target):
    base = (target.get("url") or "").strip().rstrip("/")
    key = (target.get("key") or "").strip().lstrip("/")
    if not base:
        return ""
    if not key:
        return base
    return f"{base}/{key}"


def escape_tee_url(url):
    # Escape characters special to FFmpeg tee muxer option parser
    out = url.replace("\\", "\\\\")
    for ch in (":", "|", "[", "]", "'"):
        out = out.replace(ch, "\\" + ch)
    return out


# ==============================================================================
# FFMPEG COMMAND BUILDER
# ==============================================================================
def compute_canvas_size(cfg, primary_probe):
    canvas = cfg.get("canvas") or {}
    quality = cfg.get("quality") or {}
    ratio = canvas.get("ratio", "source")
    res_pref = quality.get("resolution", "source")

    src_w = primary_probe["width"] if primary_probe else 1280
    src_h = primary_probe["height"] if primary_probe else 720
    src_ar = src_w / max(1, src_h)

    target_ar = src_ar
    if ratio == "16:9":
        target_ar = 16 / 9
    elif ratio == "9:16":
        target_ar = 9 / 16
    elif ratio == "1:1":
        target_ar = 1.0
    elif ratio == "4:5":
        target_ar = 4 / 5
    elif ratio == "4:3":
        target_ar = 4 / 3
    elif ratio == "custom":
        cw = float(canvas.get("customW") or 16)
        ch = float(canvas.get("customH") or 9)
        target_ar = max(0.2, min(5.0, cw / max(1.0, ch)))

    if res_pref == "source":
        if ratio == "source":
            w, h = src_w, src_h
        else:
            # Keep similar pixel height/long edge as source
            base_short = min(src_w, src_h)
            if target_ar >= 1.0:
                h = base_short
                w = h * target_ar
            else:
                w = base_short
                h = w / target_ar
    else:
        preset_short = {"360p": 360, "480p": 480, "720p": 720, "1080p": 1080}.get(res_pref, 720)
        if target_ar >= 1.0:
            h = preset_short
            w = h * target_ar
        else:
            w = preset_short
            h = w / target_ar

    return even_int(w), even_int(h)


def add_input_flags(cmd, path_or_url, is_live, loop_vod, headers_dict, reconnect_enabled, dry_run=False):
    http = is_http_url(path_or_url)
    hls = http and is_hls_url(path_or_url)
    caps = {"hls_persistent": True, "hls_multiple": True, "hls_live_start": True, "hls_max_reload": True, "fifo_muxer": True} if dry_run else probe_ffmpeg_caps()

    cmd += ["-fflags", "+genpts+discardcorrupt"]
    if is_live:
        cmd += ["-analyzeduration", "3000000", "-probesize", "3000000"]

    if http:
        hstr = build_header_string(headers_dict)
        if hstr:
            cmd += ["-headers", hstr]
        if hls:
            if caps["hls_persistent"]:
                cmd += ["-http_persistent", "1"]
            if caps["hls_multiple"]:
                cmd += ["-http_multiple", "1"]
            if is_live and caps["hls_live_start"]:
                cmd += ["-live_start_index", "-1"]
            if is_live and caps["hls_max_reload"]:
                cmd += ["-max_reload", "10"]
        if reconnect_enabled:
            cmd += [
                "-reconnect", "1",
                "-reconnect_streamed", "1",
                "-reconnect_delay_max", "5",
                "-rw_timeout", "15000000",
            ]
    if not is_live:
        cmd += ["-re"]
        if loop_vod:
            cmd += ["-stream_loop", "-1"]
    cmd += ["-i", path_or_url]


def build_audio_filter_chain(in_label, out_label, mixer):
    m = mixer or {}
    vol = max(0.0, min(2.0, float(m.get("volume", 100)) / 100.0))
    delay_ms = int(m.get("delayMs") or 0)
    normalize = bool(m.get("normalize", False))
    fade_in = float(m.get("fadeIn") or 0)
    fade_out = float(m.get("fadeOut") or 0)

    parts = ["asetpts=PTS-STARTPTS", "aresample=async=1:first_pts=0", "aformat=sample_rates=44100:channel_layouts=stereo"]
    if abs(vol - 1.0) > 0.005:
        parts.append(f"volume={vol:.3f}")
    if delay_ms > 0:
        parts.append(f"adelay={delay_ms}|{delay_ms}")
    if normalize:
        parts.append("dynaudnorm=f=150:g=15")
    if fade_in > 0:
        parts.append(f"afade=t=in:st=0:d={fade_in:.2f}")
    if fade_out > 0:
        parts.append(f"afade=t=out:st=0:d={fade_out:.2f}")
    return f"[{in_label}]{','.join(parts)}[{out_label}]"


def build_color_filters(vis):
    if not vis or not vis.get("enabled"):
        return []
    flts = []
    br = max(-1.0, min(1.0, float(vis.get("brightness", 0)) / 100.0))
    ct = max(0.1, min(3.0, float(vis.get("contrast", 100)) / 100.0))
    sa = max(0.0, min(3.0, float(vis.get("saturation", 100)) / 100.0))
    gm = max(0.1, min(3.0, float(vis.get("gamma", 100)) / 100.0))
    if any([abs(br) > 0.005, abs(ct - 1.0) > 0.005, abs(sa - 1.0) > 0.005, abs(gm - 1.0) > 0.005]):
        flts.append(f"eq=brightness={br:.3f}:contrast={ct:.3f}:saturation={sa:.3f}:gamma={gm:.3f}")
    hue = float(vis.get("hue", 0))
    if abs(hue) > 0.5:
        flts.append(f"hue=h={hue:.1f}")
    blur = float(vis.get("blur", 0))
    if blur > 0.1:
        flts.append(f"gblur=sigma={min(20.0, blur):.2f}")
    op = max(0.0, min(1.0, float(vis.get("opacity", 100)) / 100.0))
    if op < 0.995:
        flts.append(f"format=rgba,colorchannelmixer=aa={op:.3f}")
    return flts


def prepare_and_build_ffmpeg(cfg, text_syncer, progress_path, dry_run=False, disable_streamlink=False, live_texts=None):
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    videos_cfg = [v for v in (cfg.get("videos") or []) if (v.get("url") or "").strip()]
    if not videos_cfg:
        raise RuntimeError("Link Video Utama kosong!")

    targets_raw = [build_rtmp_url(t) for t in (cfg.get("targets") or [])]
    targets = [u for u in targets_raw if u]
    if not targets:
        raise RuntimeError("Belum ada tujuan RTMP / Stream Key yang valid!")

    wd_cfg = cfg.get("watchdog") or {}
    reconnect_enabled = bool(wd_cfg.get("reconnect", True))
    quality = cfg.get("quality") or {}
    canvas = cfg.get("canvas") or {}
    bg_mode = canvas.get("bgMode", "direct")

    # 1. Resolve & probe primary video (v5.0: full probeRecipe + safe yt_meta fallback anti-timeout)
    v0 = dict(videos_cfg[0])
    rec0 = v0.get("probeRecipe") if (v0.get("probeApplied") and isinstance(v0.get("probeRecipe"), dict)) else None
    if rec0:
        log(f"[ProbeRecipe] Memakai resep teruji untuk Video Utama: engine={rec0.get('engine')} hdr={rec0.get('headerMode')} imp={rec0.get('useImpersonate', False)}")
        if rec0.get("headerMode"):
            v0["headerMode"] = rec0["headerMode"]
        if isinstance(rec0.get("headers"), dict) and rec0["headers"]:
            v0["headers"] = rec0["headers"]
        if rec0.get("engine") == "ffmpeg":
            disable_streamlink = True
    hmode0 = v0.get("headerMode", "auto")
    res0 = {"url": v0["url"], "auto_audio_url": "", "is_live": v0.get("mode") == "live", "headers": auto_fill_headers(v0["url"], v0.get("headers"), hmode0), "ytdlp_pipe_cmd": None, "source_page_url": v0["url"], "yt_meta": None} if dry_run else resolve_media_url(v0["url"], v0.get("mode", "auto"), v0.get("headers"), preferred_height=v0.get("preferredHeight", 0), preferred_fps=v0.get("preferredFps", 0), source_url=v0.get("sourceUrl", ""), header_mode=hmode0, probe_recipe=rec0)
    is_twitch0 = "twitch.tv/" in res0["url"].lower() and "/videos/" not in res0["url"].lower()
    if dry_run or is_twitch0:
        probe0 = {"has_video": True, "has_audio": True, "vcodec": "h264", "acodec": "aac", "width": 1920, "height": 1080, "fps": 60.0, "bitrate": 6000000}
    else:
        probe0 = ffprobe_media(res0["url"], res0["headers"])
        if (not probe0 or not probe0["has_video"]) and hmode0 != "none":
            fb_hdr = guess_fallback_headers(res0["url"], res0["headers"])
            if fb_hdr:
                log("Probe polos gagal, mencoba ulang otomatis dengan Header Fallback...")
                probe_fb = ffprobe_media(res0["url"], fb_hdr)
                if probe_fb and probe_fb["has_video"]:
                    res0["headers"] = fb_hdr
                    probe0 = probe_fb
        if (not probe0 or not probe0["has_video"]) and (res0.get("yt_meta") or res0.get("ytdlp_pipe_cmd")):
            probe0 = res0.get("yt_meta") or {"has_video": True, "has_audio": True, "vcodec": "h264", "acodec": "aac", "width": 1280, "height": 720, "fps": 30.0, "bitrate": 0}
            log(f"[Fallback] ffprobe timeout/gagal pada URL yt-dlp — lanjut memakai metadata yt-dlp ({probe0['width']}x{probe0['height']}@{probe0['fps']}fps).")
    if not probe0 or not probe0["has_video"]:
        raise RuntimeError("Video Utama gagal dibaca / tidak memiliki aliran video valid.")

    out_w, out_h = compute_canvas_size(cfg, probe0)
    fps_pref = quality.get("fps", "source")
    out_fps = probe0["fps"] if fps_pref == "source" else float(fps_pref)

    # 2. Validate secondary videos
    resolved_videos = [(v0, res0, probe0)]
    for idx, v_raw in enumerate(videos_cfg[1:], start=1):
        v = dict(v_raw)
        recv = v.get("probeRecipe") if (v.get("probeApplied") and isinstance(v.get("probeRecipe"), dict)) else None
        if recv:
            if recv.get("headerMode"):
                v["headerMode"] = recv["headerMode"]
            if isinstance(recv.get("headers"), dict) and recv["headers"]:
                v["headers"] = recv["headers"]
        hm = v.get("headerMode", "auto")
        rv = {"url": v["url"], "auto_audio_url": "", "is_live": v.get("mode") == "live", "headers": auto_fill_headers(v["url"], v.get("headers"), hm), "yt_meta": None} if dry_run else resolve_media_url(v["url"], v.get("mode", "auto"), v.get("headers"), preferred_height=v.get("preferredHeight", 0), preferred_fps=v.get("preferredFps", 0), source_url=v.get("sourceUrl", ""), header_mode=hm, probe_recipe=recv)
        pv = probe0 if dry_run else ffprobe_media(rv["url"], rv["headers"], timeout=15)
        if (not pv or not pv["has_video"]) and rv.get("yt_meta"):
            pv = rv["yt_meta"]
        if pv and pv["has_video"]:
            resolved_videos.append((v, rv, pv))
        else:
            log(f"Peringatan: Video {idx + 1} gagal diakses — layer dilewati, siaran tetap jalan.")

    # 3. Download & verify images (skip 404/broken cleanly -> zero black box)
    valid_images = []
    for idx, img in enumerate(cfg.get("images") or []):
        url = (img.get("url") or "").strip()
        if not url:
            continue
        dest = WORK_DIR / f"img_{idx}"
        if dry_run:
            valid_images.append((img, str(dest)))
        elif download_asset(url, dest, img.get("headers")) and ffprobe_media(str(dest), timeout=10):
            valid_images.append((img, str(dest)))
        else:
            log(f"Peringatan: Gambar {idx + 1} tidak ditemukan/rusak (404) — dilewati bersih transparan.")

    # 4. Prepare text files (ALL texts use textfile= + reload=1; 0-byte empty = 100% transparent)
    valid_texts = []
    live_text_paths = {}
    font_file = find_font()
    lt_map = live_texts if isinstance(live_texts, dict) else {}
    for idx, txt in enumerate(cfg.get("texts") or []):
        src_type = txt.get("sourceType", "static")
        tpath = WORK_DIR / f"text_{idx}.txt"
        tid = str(txt.get("id") or f"t{idx + 1}")
        if src_type == "live":
            init_val = lt_map[tid] if tid in lt_map else (txt.get("content") or "")
            atomic_write_text(tpath, str(init_val).lstrip("\ufeff").strip())
            live_text_paths[tid] = str(tpath)
            valid_texts.append((txt, str(tpath)))
        elif src_type == "cloud":
            curl = (txt.get("url") or "").strip()
            if not curl:
                continue
            atomic_write_text(tpath, "")
            iv = int(txt.get("syncInterval") or 5)
            text_syncer.register(curl, str(tpath), interval=iv)
            valid_texts.append((txt, str(tpath)))
        else:
            content = (txt.get("content") or "").strip()
            if not content:
                continue
            atomic_write_text(tpath, content)
            valid_texts.append((txt, str(tpath)))

    # 5. Resolve standalone BG audios (skip broken cleanly, supports probeRecipe, quality & header fallback)
    valid_bg_audios = []
    for idx, au_raw in enumerate(cfg.get("audios") or []):
        au = dict(au_raw)
        url = (au.get("url") or "").strip()
        if not url:
            continue
        reca = au.get("probeRecipe") if (au.get("probeApplied") and isinstance(au.get("probeRecipe"), dict)) else None
        if reca:
            if reca.get("headerMode"):
                au["headerMode"] = reca["headerMode"]
            if isinstance(reca.get("headers"), dict) and reca["headers"]:
                au["headers"] = reca["headers"]
        ahm = au.get("headerMode", "auto")
        ra = {"url": url, "is_live": au.get("mode") == "live", "headers": auto_fill_headers(url, au.get("headers"), ahm), "yt_meta": None} if dry_run else resolve_media_url(
            url, au.get("mode", "auto"), au.get("headers"), is_audio_only=True,
            preferred_height=au.get("preferredHeight", 0), preferred_fps=au.get("preferredFps", 0),
            source_url=au.get("sourceUrl", ""), header_mode=ahm, probe_recipe=reca
        )
        pa = {"has_audio": True} if dry_run else ffprobe_media(ra["url"], ra["headers"], timeout=15)
        if (not pa or not pa["has_audio"]) and not dry_run and ra.get("yt_meta"):
            pa = ra["yt_meta"]
        if (not pa or not pa["has_audio"]) and not dry_run and ahm != "none":
            fb_ah = guess_fallback_headers(ra["url"], ra["headers"])
            if fb_ah:
                pa_fb = ffprobe_media(ra["url"], fb_ah, timeout=15)
                if pa_fb and pa_fb["has_audio"]:
                    ra["headers"] = fb_ah
                    pa = pa_fb
        if pa and pa["has_audio"]:
            valid_bg_audios.append((au, ra))
        else:
            log(f"Peringatan: Audio BG {idx + 1} gagal diakses — dilewati, siaran tetap jalan.")

    # 6. Separate audio links per video (manual or yt-dlp split DASH)
    video_sep_audios = {}
    for idx, (v, rv, pv) in enumerate(resolved_videos):
        man_audio = (v.get("audioUrl") or "").strip()
        cand_audio = normalize_cloud_url(man_audio) if man_audio else rv.get("auto_audio_url", "")
        if cand_audio:
            pa = {"has_audio": True} if dry_run else ffprobe_media(cand_audio, rv["headers"], timeout=15)
            if pa and pa["has_audio"]:
                video_sep_audios[idx] = cand_audio
            else:
                log(f"Peringatan: Link audio terpisah pada Video {idx + 1} gagal dibaca — fallback audio bawaan.")

    # 7. Independent Video Copy & Audio Copy checks
    v0_rect = v0.get("rect") or {"x": 0, "y": 0, "w": 100, "h": 100}
    v0_full = (abs(float(v0_rect.get("x", 0))) < 0.5 and abs(float(v0_rect.get("y", 0))) < 0.5 and abs(float(v0_rect.get("w", 100)) - 100) < 0.5 and abs(float(v0_rect.get("h", 100)) - 100) < 0.5)
    v0_color_on = bool((v0.get("visual") or {}).get("enabled", False))
    can_video_copy = (
        bg_mode == "direct"
        and len(resolved_videos) == 1
        and len(valid_images) == 0
        and len(valid_texts) == 0
        and v0_full
        and not v0_color_on
        and canvas.get("ratio", "source") == "source"
        and quality.get("resolution", "source") == "source"
        and quality.get("fps", "source") == "source"
        and quality.get("bitrate", "source") == "source"
        and probe0["vcodec"] == "h264"
    )

    v0_mix = v0.get("audio") or {}
    v0_mix_clean = (
        not v0_mix.get("mute", False)
        and abs(float(v0_mix.get("volume", 100)) - 100.0) < 0.5
        and int(v0_mix.get("delayMs") or 0) == 0
        and not v0_mix.get("normalize", False)
        and float(v0_mix.get("fadeIn") or 0) == 0
        and float(v0_mix.get("fadeOut") or 0) == 0
    )
    can_audio_copy = (
        len(resolved_videos) == 1
        and len(valid_bg_audios) == 0
        and 0 not in video_sep_audios
        and probe0["has_audio"]
        and probe0["acodec"] == "aac"
        and v0_mix_clean
        and quality.get("audioBitrate", "source") == "source"
    )

    # 8. Assemble FFmpeg command
    cmd = ["ffmpeg", "-hide_banner", "-loglevel", "warning", "-nostats", "-progress", str(progress_path)]
    input_idx = 0
    vid_in_map = {}
    sep_aud_in_map = {}
    img_in_map = {}
    bg_aud_in_map = {}

    streamlink_cmd = None
    pipe_name = None
    use_ytdlp_pipe = bool(resolved_videos and resolved_videos[0][1].get("ytdlp_pipe_cmd"))
    use_sl_primary = (
        not use_ytdlp_pipe
        and not disable_streamlink
        and (dry_run or bool(shutil.which("streamlink")))
        and len(resolved_videos) >= 1
        and resolved_videos[0][1]["is_live"]
        and (is_hls_url(resolved_videos[0][1]["url"]) or ("twitch.tv/" in resolved_videos[0][1]["url"].lower() and "/videos/" not in resolved_videos[0][1]["url"].lower()))
        and 0 not in video_sep_audios
    )

    for idx, (v, rv, pv) in enumerate(resolved_videos):
        if idx == 0 and use_ytdlp_pipe:
            streamlink_cmd = rv["ytdlp_pipe_cmd"]
            pipe_name = "yt-dlp"
            cmd += ["-fflags", "+genpts+discardcorrupt", "-i", "pipe:0"]
        elif idx == 0 and use_sl_primary:
            sl_caps = {"seg_attempts": True, "seg_timeout": True} if dry_run else probe_streamlink_caps()
            sl = [
                "streamlink", "--stdout",
                "--stream-segment-threads", "4",
                "--hls-live-edge", "2",
                "--ringbuffer-size", "32M",
                "--retry-open", "5",
            ]
            if sl_caps.get("seg_attempts"):
                sl += ["--stream-segment-attempts", "3"]
            if sl_caps.get("seg_timeout"):
                sl += ["--stream-segment-timeout", "10"]
            h0 = rv.get("headers") or {}
            if h0.get("referer"):
                sl += ["--http-header", f"Referer={h0['referer']}"]
            if h0.get("origin"):
                sl += ["--http-header", f"Origin={h0['origin']}"]
            if h0.get("userAgent"):
                sl += ["--http-header", f"User-Agent={h0['userAgent']}"]
            if h0.get("cookie"):
                sl += ["--http-header", f"Cookie={h0['cookie']}"]
            sl_url = f"hls://{rv['url']}" if is_hls_url(rv["url"]) else rv["url"]
            sl += [sl_url, "best"]
            streamlink_cmd = sl
            pipe_name = "Streamlink"
            cmd += ["-fflags", "+genpts+discardcorrupt", "-i", "pipe:0"]
        else:
            add_input_flags(cmd, rv["url"], rv["is_live"], bool(v.get("loop", True)), rv["headers"], reconnect_enabled, dry_run=dry_run)
        vid_in_map[idx] = input_idx
        input_idx += 1

        if idx in video_sep_audios:
            add_input_flags(cmd, video_sep_audios[idx], rv["is_live"], bool(v.get("loop", True)), rv["headers"], reconnect_enabled, dry_run=dry_run)
            sep_aud_in_map[idx] = input_idx
            input_idx += 1

    for idx, (img, ipath) in enumerate(valid_images):
        cmd += ["-i", ipath]
        img_in_map[idx] = input_idx
        input_idx += 1

    for idx, (au, ra) in enumerate(valid_bg_audios):
        add_input_flags(cmd, ra["url"], ra["is_live"], bool(au.get("loop", True)), ra["headers"], reconnect_enabled, dry_run=dry_run)
        bg_aud_in_map[idx] = input_idx
        input_idx += 1

    # Check if we need silent audio fallback
    active_audio_sources = []
    for idx, (v, rv, pv) in enumerate(resolved_videos):
        m = v.get("audio") or {}
        if m.get("mute", False):
            continue
        if idx in sep_aud_in_map:
            active_audio_sources.append((f"{sep_aud_in_map[idx]}:a:0", m))
        elif pv["has_audio"]:
            active_audio_sources.append((f"{vid_in_map[idx]}:a:0", m))

    for idx, (au, ra) in enumerate(valid_bg_audios):
        m = au.get("audio") or au
        if m.get("mute", False):
            continue
        active_audio_sources.append((f"{bg_aud_in_map[idx]}:a:0", m))

    anull_idx = None
    if len(active_audio_sources) == 0:
        cmd += ["-f", "lavfi", "-i", "anullsrc=channel_layout=stereo:sample_rate=44100"]
        anull_idx = input_idx
        input_idx += 1
        can_audio_copy = False

    # Build filter_complex if needed
    fc = []
    video_map = f"{vid_in_map[0]}:v:0"
    audio_map = f"{vid_in_map[0]}:a:0" if anull_idx is None else f"{anull_idx}:a:0"

    if not can_video_copy:
        # Build base canvas
        if bg_mode == "black":
            fc.append(f"color=c=black:s={out_w}x{out_h}:r={out_fps:.2f}[base0]")
            cur_v = "base0"
            start_overlay_idx = 0
        else:
            # Direct Video Utama as base (scaled to canvas or positioned on black if moved/resized)
            if v0_full:
                v0_flts = ["setpts=PTS-STARTPTS", f"scale={out_w}:{out_h}:force_original_aspect_ratio=decrease", f"pad={out_w}:{out_h}:(ow-iw)/2:(oh-ih)/2:black", "setsar=1"]
                v0_flts += build_color_filters(v0.get("visual"))
                fc.append(f"[{vid_in_map[0]}:v:0]{','.join(v0_flts)}[base0]")
                cur_v = "base0"
                start_overlay_idx = 1
            else:
                fc.append(f"color=c=black:s={out_w}x{out_h}:r={out_fps:.2f}[base0]")
                cur_v = "base0"
                start_overlay_idx = 0

        # Collect visual overlay layers sorted by zIndex
        layers = []
        for idx in range(start_overlay_idx, len(resolved_videos)):
            v, rv, pv = resolved_videos[idx]
            layers.append((int(v.get("zIndex", 10 + idx)), "video", idx, v))
        for idx, (img, ipath) in enumerate(valid_images):
            layers.append((int(img.get("zIndex", 30 + idx)), "image", idx, img))
        layers.sort(key=lambda x: x[0])

        step = 1
        for _, kind, idx, item in layers:
            rect = item.get("rect") or {"x": 0, "y": 0, "w": 100, "h": 100}
            lx = int(round(out_w * float(rect.get("x", 0)) / 100.0))
            ly = int(round(out_h * float(rect.get("y", 0)) / 100.0))
            lw = even_int(out_w * max(2.0, float(rect.get("w", 30))) / 100.0)
            lh = even_int(out_h * max(2.0, float(rect.get("h", 30))) / 100.0)

            if kind == "video":
                flts = ["setpts=PTS-STARTPTS", f"scale={lw}:{lh}", "setsar=1"]
                flts += build_color_filters(item.get("visual"))
                fc.append(f"[{vid_in_map[idx]}:v:0]{','.join(flts)}[lv{step}]")
                fc.append(f"[{cur_v}][lv{step}]overlay=x={lx}:y={ly}:eof_action=repeat:shortest=0[v{step}]")
            else:
                flts = [f"scale={lw}:{lh}", "format=rgba"]
                op = max(0.0, min(1.0, float(item.get("opacity", 100)) / 100.0))
                if op < 0.995:
                    flts.append(f"colorchannelmixer=aa={op:.3f}")
                fc.append(f"[{img_in_map[idx]}:v]{','.join(flts)}[li{step}]")
                fc.append(f"[{cur_v}][li{step}]overlay=x={lx}:y={ly}:shortest=0[v{step}]")
            cur_v = f"v{step}"
            step += 1

        # Apply texts (all via textfile= + reload=1 + expansion=none + accurate box alignment)
        ff_caps = {"drawtext_text_align": True} if dry_run else probe_ffmpeg_caps()
        for idx, (txt, tpath) in enumerate(valid_texts):
            rect = txt.get("rect") or {"x": 5, "y": 82, "w": 90, "h": 12}
            bx = int(round(out_w * float(rect.get("x", 5)) / 100.0))
            by = int(round(out_h * float(rect.get("y", 82)) / 100.0))
            bw = max(16, int(round(out_w * float(rect.get("w", 90)) / 100.0)))
            bh = max(16, int(round(out_h * float(rect.get("h", 12)) / 100.0)))
            fsize = max(12, int(round(float(txt.get("fontSize", 32)) * (out_h / 720.0))))
            color = (txt.get("color") or "#ffffff").strip()
            align = (txt.get("align") or "center").strip().lower()
            running = bool(txt.get("running", False))
            speed = max(20, int(txt.get("speed", 90)))
            if running:
                x_expr = f"w-mod(t*{speed}\\,w+tw)"
                ta_part = ""
            elif align == "left":
                x_expr = str(bx)
                ta_part = ":text_align=L" if ff_caps.get("drawtext_text_align") else ""
            elif align == "right":
                x_expr = f"{bx}+{bw}-tw"
                ta_part = ":text_align=R" if ff_caps.get("drawtext_text_align") else ""
            else:
                x_expr = f"{bx}+({bw}-tw)/2"
                ta_part = ":text_align=C" if ff_caps.get("drawtext_text_align") else ""
            y_expr = f"{by}+({bh}-th)/2"
            box_part = ""
            if txt.get("box", False):
                bcol = (txt.get("boxColor") or "black@0.55").strip()
                box_part = f":box=1:boxcolor={bcol}:boxborderw=8"
            esc_path = tpath.replace("\\", "/").replace(":", "\\:")
            esc_font = font_file.replace("\\", "/").replace(":", "\\:")
            fc.append(
                f"[{cur_v}]drawtext=fontfile={esc_font}:textfile={esc_path}:reload=1:expansion=none"
                f":fontsize={fsize}:fontcolor={color}:x={x_expr}:y={y_expr}{ta_part}"
                f":shadowcolor=black@0.7:shadowx=2:shadowy=2{box_part}[v{step}]"
            )
            cur_v = f"v{step}"
            step += 1

        # Final yuv420p normalization
        fc.append(f"[{cur_v}]format=yuv420p[vout]")
        video_map = "[vout]"

    if not can_audio_copy:
        if anull_idx is not None:
            audio_map = f"{anull_idx}:a:0"
        elif len(active_audio_sources) == 1:
            src_ref, mix_cfg = active_audio_sources[0]
            fc.append(build_audio_filter_chain(src_ref, "aout", mix_cfg))
            audio_map = "[aout]"
        else:
            mix_inputs = []
            for i, (src_ref, mix_cfg) in enumerate(active_audio_sources):
                lbl = f"am{i}"
                fc.append(build_audio_filter_chain(src_ref, lbl, mix_cfg))
                mix_inputs.append(f"[{lbl}]")
            fc.append(f"{''.join(mix_inputs)}amix=inputs={len(mix_inputs)}:duration=first:dropout_transition=2:normalize=0,alimiter=limit=0.95[aout]")
            audio_map = "[aout]"

    if fc:
        cmd += ["-filter_complex", ";".join(fc)]

    cmd += ["-map", video_map, "-map", audio_map]

    # Encoding parameters
    if can_video_copy:
        cmd += ["-c:v", "copy"]
    else:
        preset = quality.get("preset", "veryfast")
        if preset not in ("ultrafast", "superfast", "veryfast", "faster", "fast", "medium"):
            preset = "veryfast"
        br_pref = quality.get("bitrate", "source")
        if br_pref == "source":
            k = max(1200, min(8000, int(probe0["bitrate"] / 1000))) if probe0["bitrate"] > 0 else (4500 if out_h >= 1080 else 2800)
            vbr = f"{k}k"
            buf = f"{k * 2}k"
        else:
            k = int(str(br_pref).lower().replace("k", "").replace("kbps", "").strip() or "3000")
            vbr = f"{k}k"
            buf = f"{k * 2}k"
        gop = max(24, int(round(out_fps * 2)))
        cmd += [
            "-c:v", "libx264",
            "-preset", preset,
            "-tune", "zerolatency",
            "-pix_fmt", "yuv420p",
            "-r", f"{out_fps:.2f}",
            "-fps_mode", "cfr",
            "-g", str(gop),
            "-keyint_min", str(gop),
            "-sc_threshold", "0",
            "-b:v", vbr,
            "-maxrate", vbr,
            "-bufsize", buf,
        ]

    if can_audio_copy:
        cmd += ["-c:a", "copy"]
    else:
        abr = quality.get("audioBitrate", "source")
        abr_val = "128k" if abr == "source" else (abr if str(abr).endswith("k") else f"{abr}k")
        cmd += ["-c:a", "aac", "-b:a", abr_val, "-ar", "44100", "-ac", "2"]

    # Output target(s): direct FLV (100% compatible with fMP4/CMAF avc1 copy on FFmpeg 9.1) + large muxing queue
    cmd += ["-max_muxing_queue_size", "4096", "-avoid_negative_ts", "make_zero"]
    if len(targets) == 1:
        cmd += ["-flvflags", "no_duration_filesize", "-f", "flv", targets[0]]
    else:
        tee_entries = [f"[f=flv:onfail=ignore]{escape_tee_url(u)}" for u in targets]
        cmd += ["-flags", "+global_header", "-tag:v", "0", "-tag:a", "0", "-f", "tee", "|".join(tee_entries)]

    mode_label = "COPY" if (can_video_copy and can_audio_copy) else ("V-COPY/A-ENC" if can_video_copy else "ENCODE")
    src_kind = "HLS" if is_hls_url(res0["url"]) else ("Twitch" if is_twitch0 else ("YT-DASH" if "googlevideo.com/videoplayback" in res0["url"].lower() else "Direct"))
    enc_reasons = []
    if not can_video_copy:
        if probe0["vcodec"] != "h264":
            enc_reasons.append(f"vcodec={probe0['vcodec'] or 'unknown'}")
        if quality.get("resolution", "source") != "source" or quality.get("fps", "source") != "source" or quality.get("bitrate", "source") != "source":
            enc_reasons.append("quality_override")
        if canvas.get("ratio", "source") != "source" or bg_mode != "direct" or not v0_full:
            enc_reasons.append("canvas")
        if len(valid_images) or len(valid_texts) or len(resolved_videos) > 1 or v0_color_on:
            enc_reasons.append("overlay/filter")
    if not can_audio_copy and 0 in video_sep_audios:
        enc_reasons.append("sep_audio")
    meta = {
        "mode": mode_label,
        "resolution": f"{out_w}x{out_h}",
        "fps": out_fps,
        "targets": len(targets),
        "is_live_primary": res0["is_live"],
        "streamlink_cmd": streamlink_cmd,
        "pipe_name": pipe_name,
        "live_text_paths": live_text_paths,
        "diag": f"Src={src_kind} | Live={res0['is_live']} | Codec={probe0.get('vcodec') or '?'}/{probe0.get('acodec') or '?'} | SepAud={0 in video_sep_audios}" + (f" | WhyEnc={','.join(enc_reasons)}" if enc_reasons else ""),
    }
    return cmd, meta


# ==============================================================================
# PROCESS CONTROL (Anti-Zombie SIGTERM -> 3s -> SIGKILL) & PROGRESS PARSER
# ==============================================================================
def kill_ffmpeg_cleanly(proc):
    if proc is None or proc.poll() is not None:
        return
    try:
        proc.terminate()
        try:
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            log("FFmpeg tidak merespons SIGTERM — mengirim SIGKILL...")
            proc.kill()
            proc.wait(timeout=3)
    except Exception:
        pass


def read_progress(progress_path):
    info = {"frame": 0, "fps": "0", "bitrate": "0kbits/s", "speed": "0x", "out_time": "00:00:00"}
    if not os.path.exists(progress_path):
        return info
    try:
        with open(progress_path, "r", encoding="utf-8", errors="ignore") as f:
            lines = f.readlines()[-25:]
        for ln in lines:
            if "=" in ln:
                k, v = ln.strip().split("=", 1)
                if k == "frame" and v.isdigit():
                    info["frame"] = int(v)
                elif k in ("fps", "bitrate", "speed", "out_time"):
                    info[k] = v
    except Exception:
        pass
    return info


# ==============================================================================
# MAIN WATCHDOG LOOP
# ==============================================================================
def run_watchdog():
    gist_id = os.environ.get("GIST_ID", "").strip()
    app_secret = os.environ.get("APP_SECRET", "").strip()
    gist_token = os.environ.get("GIST_TOKEN", "").strip()
    run_id = os.environ.get("GITHUB_RUN_ID", "").strip()
    run_number = os.environ.get("GITHUB_RUN_NUMBER", "").strip()

    if not gist_id or not app_secret:
        log("ERROR: GIST_ID atau APP_SECRET kosong.")
        sys.exit(1)

    register_secret(app_secret)
    gist = GistClient(gist_id, gist_token, app_secret)
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    progress_path = WORK_DIR / "progress.txt"

    def push_st(state_name, revision, extra=None):
        payload = {
            "state": state_name,
            "revision": revision,
            "run_id": run_id,
            "run_number": run_number,
            "updated_at": now_iso(),
        }
        if extra:
            payload.update(extra)
        gist.push_status(payload)

    ck_path, ck_names = setup_cookies_file()
    if ck_path:
        log(f"Cookie aktif dari Secrets: {', '.join(ck_names)} -> /tmp/cookies.txt")
    log(f"HasStudio v5.0 Watchdog dimulai [Run #{run_number or '-'} | ID {run_id or '-'}]. Membaca Secret Gist...")
    _, current_cfg, _, _ = gist.poll_all(use_etag=False)
    current_rev = int(current_cfg.get("revision", 1))
    session_name = (current_cfg.get("sessionName") or "").strip()

    # Check if STOP was already sent while runner was booting
    if current_cfg.get("action") == "stop":
        log("Perintah STOP sudah aktif sebelum stream dimulai. Keluar dengan bersih.")
        push_st("stopped", current_rev, {"session_name": session_name})
        return

    # Immediately report run_id so app can target THIS exact Action for Stop
    push_st("starting", current_rev, {"session_name": session_name})

    wd_cfg = current_cfg.get("watchdog") or {}
    max_retries = int(wd_cfg.get("maxRetries", 5))  # 0 = unlimited
    retry_delay = max(2, int(wd_cfg.get("retryDelay", 5)))

    job_start = time.time()
    retries = 0
    sl_fast_fails = 0
    rejected_revs = set()
    stop_requested = False

    def handle_sig(signum, frame):
        nonlocal stop_requested
        stop_requested = True
    signal.signal(signal.SIGTERM, handle_sig)
    signal.signal(signal.SIGINT, handle_sig)

    while not stop_requested:
        if time.time() - job_start >= MAX_JOB_SECONDS:
            log("Batas aman 5 jam 50 menit tercapai. Menghentikan siaran dengan rapi.")
            push_st("completed_limit", current_rev, {"session_name": session_name})
            break

        text_syncer = CloudTextSyncer(github_token=gist_token)
        proc = None
        sl_proc = None
        try:
            if progress_path.exists():
                progress_path.unlink()
            disable_sl = (sl_fast_fails >= 2)
            if disable_sl:
                log("Streamlink gagal cepat 2x — otomatis fallback ke FFmpeg langsung.")
            cmd, meta = prepare_and_build_ffmpeg(current_cfg, text_syncer, progress_path, disable_streamlink=disable_sl, live_texts=gist.live_texts)
            text_syncer.start()

            eng_tag = f"{meta.get('pipe_name') or 'Streamlink'}+FFmpeg" if meta.get("streamlink_cmd") else "FFmpeg"
            log(f"[Diag] {meta.get('diag', '')}")
            log(f"Memulai {eng_tag} [{session_name or 'Live'} | Rev {current_rev}] | Mode: {meta['mode']} | {meta['resolution']}@{meta['fps']}fps | Target: {meta['targets']} RTMP")
            push_st("live", current_rev, {
                "session_name": session_name,
                "mode": meta["mode"],
                "resolution": meta["resolution"],
                "targets": meta["targets"],
                "retries": retries,
            })

            if meta.get("streamlink_cmd"):
                sl_proc = subprocess.Popen(meta["streamlink_cmd"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                def drain_sl_stderr(sp):
                    for raw_ln in sp.stderr:
                        clean = sanitize_log(raw_ln.decode("utf-8", errors="replace").strip())
                        if clean:
                            log(f"[Streamlink] {clean}")
                threading.Thread(target=drain_sl_stderr, args=(sl_proc,), daemon=True).start()
                proc = subprocess.Popen(cmd, stdin=sl_proc.stdout, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
                sl_proc.stdout.close()
            else:
                proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)

            # Drain stderr asynchronously with Log Sanitizer so pipe never blocks
            stderr_tail = []
            def drain_stderr(p):
                for line in p.stderr:
                    clean = sanitize_log(line.strip())
                    if clean:
                        stderr_tail.append(clean)
                        if len(stderr_tail) > 12:
                            stderr_tail.pop(0)
                        log(f"[FFmpeg] {clean}")

            t_err = threading.Thread(target=drain_stderr, args=(proc,), daemon=True)
            t_err.start()

            stream_started_at = time.time()
            last_progress_time = time.time()
            last_frame_marker = ""
            last_gist_poll = time.time()
            last_status_push = time.time()
            hot_swap_requested = False

            while proc.poll() is None and not stop_requested:
                time.sleep(2)
                now = time.time()

                # Check job time limit
                if now - job_start >= MAX_JOB_SECONDS:
                    break

                # Reset retry counter once healthy for >120s
                if retries > 0 and (now - stream_started_at) > 120:
                    retries = 0

                # Freeze detection via -progress file
                prog = read_progress(progress_path)
                marker = f"{prog['frame']}|{prog['out_time']}"
                if marker != last_frame_marker and (prog["frame"] > 0 or prog["out_time"] not in ("00:00:00", "N/A", "00:00:00.000000")):
                    last_frame_marker = marker
                    last_progress_time = now
                elif (now - last_progress_time) >= FREEZE_THRESHOLD_SEC and (now - stream_started_at) >= FREEZE_THRESHOLD_SEC:
                    log(f"Watchdog mendeteksi stream freeze selama {FREEZE_THRESHOLD_SEC} detik! Melakukan restart...")
                    kill_ffmpeg_cleanly(proc)
                    break

                # Push lightweight telemetry snapshot every 120s (anti GitHub Secondary Rate Limit HTTP 403!)
                if (now - last_status_push) >= 120:
                    last_status_push = now
                    push_st("live", current_rev, {
                        "session_name": session_name,
                        "mode": meta["mode"],
                        "resolution": meta["resolution"],
                        "fps": prog["fps"],
                        "bitrate": prog["bitrate"],
                        "speed": prog["speed"],
                        "uptime": prog["out_time"],
                        "retries": retries,
                    })

                # Poll Secret Gist with ETag (1 shared request for BOTH Hot-Swap AND In-App Live Texts!)
                live_tpaths = meta.get("live_text_paths") or {}
                eff_poll_sec = GIST_POLL_SEC
                if live_tpaths:
                    live_ivs = [max(2, min(60, int(t.get("syncInterval") or 5))) for t in (current_cfg.get("texts") or []) if t.get("sourceType") == "live"]
                    if live_ivs:
                        eff_poll_sec = min(GIST_POLL_SEC, min(live_ivs))

                if (now - last_gist_poll) >= eff_poll_sec:
                    last_gist_poll = now
                    try:
                        changed, new_cfg, texts_changed, lt_map = gist.poll_all(use_etag=True)
                        if texts_changed and live_tpaths:
                            for tid, tpath in live_tpaths.items():
                                if tid in lt_map:
                                    clean_lt = str(lt_map[tid] or "").lstrip("\ufeff").strip()
                                    atomic_write_text(tpath, clean_lt)
                            log("[LiveText] Teks live diperbarui instan tanpa restart FFmpeg.")
                        if changed and new_cfg:
                            if new_cfg.get("action") == "stop":
                                log("Perintah STOP diterima dari aplikasi HasStudio.")
                                stop_requested = True
                                kill_ffmpeg_cleanly(proc)
                                break
                            new_rev = int(new_cfg.get("revision", current_rev))
                            if new_rev > current_rev and new_rev not in rejected_revs:
                                log(f"Terdeteksi pembaruan sumber [Rev {new_rev}] — memvalidasi link baru sebelum ganti...")
                                nvids = [v for v in (new_cfg.get("videos") or []) if (v.get("url") or "").strip()]
                                if nvids:
                                    nv0 = dict(nvids[0])
                                    nrec = nv0.get("probeRecipe") if (nv0.get("probeApplied") and isinstance(nv0.get("probeRecipe"), dict)) else None
                                    if nrec:
                                        if nrec.get("headerMode"):
                                            nv0["headerMode"] = nrec["headerMode"]
                                        if isinstance(nrec.get("headers"), dict) and nrec["headers"]:
                                            nv0["headers"] = nrec["headers"]
                                    nhm = nv0.get("headerMode", "auto")
                                    nres = resolve_media_url(nv0["url"], nv0.get("mode", "auto"), nv0.get("headers"), preferred_height=nv0.get("preferredHeight", 0), preferred_fps=nv0.get("preferredFps", 0), source_url=nv0.get("sourceUrl", ""), header_mode=nhm, probe_recipe=nrec)
                                    is_tw_new = "twitch.tv/" in nres["url"].lower() and "/videos/" not in nres["url"].lower()
                                    if is_tw_new:
                                        nprobe = {"has_video": True, "width": 1920, "height": 1080}
                                    else:
                                        nprobe = ffprobe_media(nres["url"], nres["headers"], timeout=15)
                                        if (not nprobe or not nprobe["has_video"]) and nhm != "none":
                                            nfb = guess_fallback_headers(nres["url"], nres["headers"])
                                            if nfb:
                                                nprobe = ffprobe_media(nres["url"], nfb, timeout=15)
                                        if (not nprobe or not nprobe["has_video"]) and (nres.get("yt_meta") or nres.get("ytdlp_pipe_cmd")):
                                            nprobe = nres.get("yt_meta") or {"has_video": True, "width": 1280, "height": 720}
                                    if nprobe and nprobe["has_video"]:
                                        log(f"Link baru valid ({nprobe['width']}x{nprobe['height']}). Menjalankan Restart Cepat...")
                                        current_cfg = new_cfg
                                        current_rev = new_rev
                                        if (new_cfg.get("sessionName") or "").strip():
                                            session_name = new_cfg["sessionName"].strip()
                                        retries = 0
                                        sl_fast_fails = 0
                                        hot_swap_requested = True
                                        kill_ffmpeg_cleanly(proc)
                                        break
                                    else:
                                        rejected_revs.add(new_rev)
                                        log(f"Link pengganti Rev {new_rev} gagal diverifikasi! Mempertahankan siaran lama.")
                                        push_st("live", current_rev, {
                                            "session_name": session_name,
                                            "mode": meta["mode"],
                                            "resolution": meta["resolution"],
                                            "warning": f"Ganti sumber Rev {new_rev} ditolak (link tidak valid), siaran lama dipertahankan.",
                                        })
                    except Exception as e:
                        log(f"Info polling Gist: {e}")

            kill_ffmpeg_cleanly(proc)
            kill_ffmpeg_cleanly(sl_proc)
            text_syncer.stop()

            if stop_requested:
                push_st("stopped", current_rev, {"session_name": session_name})
                break

            if hot_swap_requested:
                time.sleep(1)
                continue

            rc = proc.returncode if proc else -1
            elapsed = time.time() - stream_started_at
            if meta.get("streamlink_cmd") and elapsed < 12:
                sl_fast_fails += 1
            elif elapsed >= 30:
                sl_fast_fails = 0
            log(f"Proses FFmpeg berhenti (exit code {rc}).")

        except Exception as e:
            text_syncer.stop()
            kill_ffmpeg_cleanly(proc)
            kill_ffmpeg_cleanly(sl_proc)
            log(f"Error saat menyiapkan/menjalankan stream: {e}")

        retries += 1
        if max_retries > 0 and retries > max_retries:
            log(f"Batas maksimal retry ({max_retries}x) tercapai. Watchdog berhenti.")
            push_st("failed", current_rev, {"session_name": session_name, "retries": retries - 1})
            sys.exit(1)

        log(f"Watchdog menyambung ulang ({retries}/{'∞' if max_retries == 0 else max_retries}) dalam {retry_delay} detik...")
        push_st("reconnecting", current_rev, {"session_name": session_name, "retries": retries})
        time.sleep(retry_delay)

    log("HasProject Watchdog selesai dengan bersih.")


if __name__ == "__main__":
    run_watchdog()
