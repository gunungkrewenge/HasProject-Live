#!/usr/bin/env python3
"""
HasStudio v5.1.8 Watchdog & FFmpeg 9.1 GPL Orchestrator
Supports GitHub Actions (5h50m safe margin) & VPS / Cloud Shell (unlimited 24/7).
Upgrades in v5.1.8:
- Live without video (Image / GIF / Text / Solid / Drawing / Color Canvas + auto anullsrc)
- Unified Z-Index rendering for video, image/GIF/WebP/APNG, solid shapes, drawing, text, blur
- Universal magic-bytes proxy detection (#EXTM3U / <MPD / media) + -allowed_extensions ALL
- Ratio lock/free/crop-fill + 90 deg rotation + even-dimension anti-crash guards
- Pillow pre-renderer for Solid shapes, Image color adjust, Text underline (U), Animated WebP/APNG
- 0-restart live updates for live_texts.json & live_images.json (including Drawing redraws)
- Real CPU/RAM/FPS/Speed telemetry + ring-buffer live.log with strict Anti-Rate-Limit backoff
- Auto-Stop on ended live (default OFF, strictly gated by started_as_live == True)
- Universal Multistream profile (CBR <=6000k, GOP 2s, AAC 128k 44.1kHz, tee onfail=ignore)
"""

import base64
import hashlib
import io
import json
import math
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
import urllib.parse
from collections import deque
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

try:
    from PIL import Image, ImageDraw, ImageEnhance, ImageFont
except ImportError:
    Image = ImageDraw = ImageEnhance = ImageFont = None

WORK_DIR = Path("/tmp/hasproject")
ASSETS_DIR = WORK_DIR / "assets"
COOKIES_PATH = Path("/tmp/cookies.txt")
UA_CHROME = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

FONT_MAP = {
    (False, False): [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        str(Path.home() / ".hasstudio/fonts/DejaVuSans.ttf"),
        "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
    ],
    (True, False): [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        str(Path.home() / ".hasstudio/fonts/DejaVuSans-Bold.ttf"),
        "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
    ],
    (False, True): [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Oblique.ttf",
        str(Path.home() / ".hasstudio/fonts/DejaVuSans-Oblique.ttf"),
        "/usr/share/fonts/truetype/liberation/LiberationSans-Italic.ttf",
    ],
    (True, True): [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-BoldOblique.ttf",
        str(Path.home() / ".hasstudio/fonts/DejaVuSans-BoldOblique.ttf"),
        "/usr/share/fonts/truetype/liberation/LiberationSans-BoldItalic.ttf",
    ],
}

SERVER_MODE = (os.environ.get("SERVER_MODE") or ("github" if os.environ.get("GITHUB_ACTIONS") == "true" else "vps")).strip().lower()
MAX_JOB_SECONDS = 0 if SERVER_MODE == "vps" else 21000
FREEZE_THRESHOLD_SEC = 35
GIST_POLL_BASE_SEC = 10
ROUTINE_STATUS_PUSH_SEC = 120

SENSITIVE_STRINGS = set()
RTMP_REGEX = re.compile(r"rtmps?://[^\s'\"|\]]+", re.IGNORECASE)
LOG_RING = deque(maxlen=250)
LOG_LOCK = threading.Lock()



# === HASSTUDIO v5.1.8 TIKTOK DIRECT API RESOLVER (CURL_CFFI + WEBCAST FALLBACK) ===
def _hs_is_tiktok_page(url):
    if not url or not isinstance(url, str):
        return False
    low = url.strip().lower()
    if not any(d in low for d in ("tiktok.com/", "vt.tiktok.com/", "vm.tiktok.com/")):
        return False
    if any(x in low for x in ("tiktokcdn.com", ".m3u8", ".flv", "/video/", "/photo/")):
        return False
    return True

def _hs_parse_cookie_header(raw_text, domain_filter="tiktok"):
    if not raw_text:
        return ""
    raw = str(raw_text).strip()
    if not raw:
        return ""
    if raw[:1] in "[{":
        try:
            obj = json.loads(raw)
            items = obj if isinstance(obj, list) else obj.get("cookies", [])
            pairs = []
            for c in items:
                if not isinstance(c, dict) or not c.get("name"):
                    continue
                dom = str(c.get("domain") or "").lower()
                if domain_filter and dom and domain_filter not in dom:
                    continue
                pairs.append(f"{c['name']}={c.get('value', '')}")
            if pairs:
                return "; ".join(pairs)
        except Exception:
            pass
    pairs = []
    for ln in raw.splitlines():
        ln = ln.strip()
        if not ln or ln.startswith("#"):
            continue
        parts = ln.split("\t")
        if len(parts) >= 7:
            dom = parts[0].lower()
            if domain_filter and dom and domain_filter not in dom:
                continue
            pairs.append(f"{parts[5]}={parts[6]}")
    if pairs:
        return "; ".join(pairs)
    first = raw.splitlines()[0].strip()
    if "=" in first and "\t" not in first:
        return first
    return ""

def _hs_extract_tt_candidates(raw_sd, stream_url_obj=None):
    cands_hls, cands_flv = [], []
    if raw_sd:
        try:
            sd = json.loads(raw_sd).get("data", {})
            order = ["origin", "uhd_60", "uhd", "hd_60", "hd", "sd2", "sd1", "sd", "ld"]
            keys = [k for k in order if k in sd] + [k for k in sd.keys() if k not in order and k != "ao"]
            if "ao" in sd:
                keys.append("ao")
            for q in keys:
                mn = (sd.get(q) or {}).get("main") or {}
                hls = (mn.get("hls") or "").strip()
                flv = (mn.get("flv") or "").strip()
                vc = "?"
                h_px = 0
                try:
                    sp = json.loads(mn.get("sdk_params") or "{}")
                    vc = sp.get("VCodec") or sp.get("vcodec") or "?"
                    rm = re.search(r"(\d+)\s*[xX]\s*(\d+)", str(sp.get("resolution") or ""))
                    if rm:
                        h_px = min(int(rm.group(1)), int(rm.group(2)))
                except Exception:
                    pass
                if hls:
                    cands_hls.append((q, hls, vc, h_px))
                if flv:
                    cands_flv.append((q, flv, vc, h_px))
        except Exception:
            pass
    if isinstance(stream_url_obj, dict):
        hmap = stream_url_obj.get("hls_pull_url_map") or {}
        if isinstance(hmap, dict):
            for q, u in hmap.items():
                if isinstance(u, str) and u.startswith("http"):
                    cands_hls.append((str(q).lower(), u.strip(), "h264", 0))
        h1 = (stream_url_obj.get("hls_pull_url") or "").strip()
        if h1.startswith("http"):
            cands_hls.append(("hls_pull", h1, "h264", 0))
        fmap = stream_url_obj.get("flv_pull_url") or {}
        if isinstance(fmap, dict):
            for q, u in fmap.items():
                if isinstance(u, str) and u.startswith("http"):
                    cands_flv.append((str(q).lower(), u.strip(), "h264", 0))
    return cands_hls, cands_flv

def resolve_tiktok_live_api(url, cookie_file=None, preferred_height=0):
    res = {"ok": False, "url": "", "proto": "", "quality": "", "vcodec": "", "user": "", "room_id": "", "source": "", "used_cookie": False, "room_status": None, "error": ""}
    if not _hs_is_tiktok_page(url):
        return res
    import urllib.request as _ur
    try:
        from curl_cffi import requests as _cffi_req
    except Exception:
        _cffi_req = None

    ua = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
    ck_hdr = _hs_parse_cookie_header(os.environ.get("COOKIE_TIKTOK", ""), "tiktok")
    if not ck_hdr and cookie_file and os.path.exists(cookie_file):
        try:
            ck_hdr = _hs_parse_cookie_header(open(cookie_file, "r", encoding="utf-8", errors="ignore").read(), "tiktok")
        except Exception:
            pass
    base_h = {"User-Agent": ua, "Referer": "https://www.tiktok.com/", "Origin": "https://www.tiktok.com", "Accept-Language": "id-ID,id;q=0.9,en-US;q=0.8,en;q=0.7"}
    ck_h = dict(base_h)
    if ck_hdr:
        ck_h["Cookie"] = ck_hdr

    def _get(u, hdrs, n=300000, tout=12):
        if _cffi_req is not None:
            try:
                r = _cffi_req.get(u, headers=hdrs, impersonate="chrome", timeout=tout, allow_redirects=True)
                return r.status_code, str(r.url), (r.content or b"")[:n]
            except Exception:
                pass
        req = _ur.Request(u, headers=hdrs)
        with _ur.urlopen(req, timeout=tout) as r:
            return r.status, r.geturl(), r.read(n)

    def _probe_alive(cand_u, hdrs):
        try:
            st, _, b = _get(cand_u, hdrs, n=4096, tout=5)
            return st == 200 and len(b) >= 64
        except Exception:
            return False

    m = re.search(r"/@([^/?#]+)", url)
    user = m.group(1) if m else ""
    if not user:
        try:
            _, fu, body = _get(url, ck_h if ck_hdr else base_h, 120000)
            txt_b = body.decode("utf-8", "ignore")
            m = re.search(r"/@([^/?#]+)", fu) or re.search(r'"uniqueId"\s*:\s*"([^"]+)"', txt_b) or re.search(r'tiktok\.com/@([^/?#"\\]+)', txt_b)
            if m:
                user = m.group(1)
        except Exception as e:
            res["error"] = f"Redirect TikTok gagal: {e}"
            return res
    if not user:
        res["error"] = "Username TikTok tidak ditemukan"
        return res
    res["user"] = user

    api_url = f"https://www.tiktok.com/api-live/user/room/?aid=1988&sourceType=54&uniqueId={user}"
    attempts = [(True, ck_h)] if ck_hdr else []
    attempts.append((False, base_h))
    last_err = ""
    room_id = ""
    cands_hls, cands_flv = [], []
    used_ck_win = False
    src_win = ""

    for used_ck, hdrs in attempts:
        try:
            st_http, _, body2 = _get(api_url, hdrs, 600000)
            data = json.loads(body2.decode("utf-8", "ignore"))
        except Exception as e:
            last_err = f"api_err={e}"
            continue
        d_obj = data.get("data") or {}
        lr = d_obj.get("liveRoom") or {}
        u_obj = d_obj.get("user") or {}
        st = lr.get("status")
        res["room_status"] = st
        rid = str(lr.get("roomId") or u_obj.get("roomId") or d_obj.get("roomId") or "").strip()
        if rid and rid != "0":
            room_id = rid
            res["room_id"] = room_id
        raw_sd = ((lr.get("streamData") or {}).get("pull_data") or {}).get("stream_data") or ""
        h_list, f_list = _hs_extract_tt_candidates(raw_sd, lr.get("stream_url"))
        if h_list or f_list:
            cands_hls, cands_flv, used_ck_win, src_win = h_list, f_list, used_ck, "api-live"
            break
        last_err = f"api-live http={st_http} sc={data.get('statusCode')} st={st} rid={room_id or '-'}"

    if not (cands_hls or cands_flv) and room_id:
        wc_urls = [
            f"https://webcast.tiktok.com/webcast/room/info/?aid=1988&room_id={room_id}",
            f"https://webcast-va.tiktokv.com/webcast/room/info/?aid=1988&room_id={room_id}",
        ]
        for wc_u in wc_urls:
            if cands_hls or cands_flv:
                break
            for used_ck, hdrs in attempts:
                try:
                    st_wc, _, b_wc = _get(wc_u, hdrs, 600000)
                    j_wc = json.loads(b_wc.decode("utf-8", "ignore"))
                except Exception as e:
                    last_err = f"webcast_err={e}"
                    continue
                d_wc = j_wc.get("data") or {}
                su = d_wc.get("stream_url") or {}
                raw_sd2 = (((su.get("live_core_sdk_data") or {}).get("pull_data") or {}).get("stream_data")) or ""
                h_list, f_list = _hs_extract_tt_candidates(raw_sd2, su)
                if h_list or f_list:
                    cands_hls, cands_flv, used_ck_win, src_win = h_list, f_list, used_ck, "webcast-info"
                    break
                last_err = f"webcast http={st_wc} sc={j_wc.get('status_code')} rid={room_id}"

    def _sort_pool(cands):
        vids = [c for c in cands if c[0] != "ao"]
        pool = vids if vids else cands
        ph = int(preferred_height or 0)
        def _rank(c):
            q, u, vc, h_px = c
            is_h264 = 0 if ("264" in str(vc).lower() or "avc" in str(vc).lower()) else 1
            h_ok = 0 if (ph <= 0 or (h_px > 0 and h_px <= ph)) else 1
            return (h_ok, is_h264)
        return sorted(pool, key=_rank)

    ordered = [("hls", c) for c in _sort_pool(cands_hls)] + [("flv", c) for c in _sort_pool(cands_flv)]
    if ordered:
        chosen_pair = None
        for proto, c in ordered[:6]:
            if _probe_alive(c[1], base_h) or (ck_hdr and _probe_alive(c[1], ck_h)):
                chosen_pair = (proto, c)
                break
        if not chosen_pair:
            chosen_pair = ordered[0]
        proto, chosen = chosen_pair
        res.update({
            "ok": True, "quality": chosen[0], "url": chosen[1], "vcodec": chosen[2],
            "proto": proto, "source": src_win, "used_cookie": used_ck_win, "error": ""
        })
        return res

    res["error"] = last_err or "Stream TikTok tidak ditemukan"
    return res

def _hs_preprocess_tiktok_videos(videos, cookie_file=None):
    if not isinstance(videos, list):
        return
    for v in videos:
        if not isinstance(v, dict):
            continue
        orig = v.get("_orig_tiktok_url") or v.get("url") or ""
        if _hs_is_tiktok_page(orig):
            v["_orig_tiktok_url"] = orig
            tt = resolve_tiktok_live_api(orig, cookie_file=cookie_file, preferred_height=v.get("preferredHeight") or 0)
            if tt.get("ok") and tt.get("url"):
                v["url"] = tt["url"]
                print(f"[TikTok-API] @{tt['user']} via {tt['source']} -> {tt['quality']} ({tt['proto']}/{tt['vcodec']}) cookie={tt['used_cookie']}", flush=True)
            elif tt.get("error"):
                print(f"[TikTok-API] fallback yt-dlp ({tt['error']})", flush=True)
# === END TIKTOK DIRECT API RESOLVER ===

def now_iso():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def register_secret(val):
    if not val:
        return
    s = str(val).strip()
    if len(s) >= 4:
        SENSITIVE_STRINGS.add(s)
        if SERVER_MODE == "github":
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
    line = f"[{datetime.now(timezone.utc).strftime('%H:%M:%S')}] {sanitize_log(msg)}"
    with LOG_LOCK:
        LOG_RING.append(line)
    print(line, flush=True)


def get_recent_log_text(max_lines=220):
    with LOG_LOCK:
        return "\n".join(list(LOG_RING)[-max_lines:])


def even_int(v, minimum=2):
    n = int(round(float(v)))
    n = max(minimum, n)
    return n - (n % 2)


def hex_to_rgba(hex_str, opacity_pct=100):
    s = str(hex_str or "#000000").strip().lstrip("#")
    if len(s) == 3:
        s = "".join(c * 2 for c in s)
    if len(s) < 6:
        s = "000000"
    try:
        r, g, b = int(s[0:2], 16), int(s[2:4], 16), int(s[4:6], 16)
    except Exception:
        r, g, b = 0, 0, 0
    a = max(0, min(255, int(round(255 * max(0.0, min(100.0, float(opacity_pct))) / 100.0))))
    return (r, g, b, a)


def hex_to_ffcolor(hex_str, default="0x000000"):
    s = str(hex_str or "").strip().lstrip("#")
    if len(s) == 3:
        s = "".join(c * 2 for c in s)
    if re.fullmatch(r"[0-9a-fA-F]{6}", s):
        return f"0x{s.upper()}"
    return default


def find_font(bold=False, italic=False):
    for key in [(bool(bold), bool(italic)), (True, False), (False, False)]:
        for fp in FONT_MAP.get(key, []):
            if os.path.exists(fp):
                return fp
    return "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"


# ==============================================================================
# REAL RUNNER CPU & RAM TELEMETRY (/proc/stat + /proc/meminfo)
# ==============================================================================
class SystemStats:
    def __init__(self):
        self.prev_total = 0
        self.prev_idle = 0
        self._sample_cpu()

    def _sample_cpu(self):
        try:
            with open("/proc/stat", "r", encoding="utf-8") as f:
                parts = f.readline().split()
            vals = [int(x) for x in parts[1:9]]
            idle = vals[3] + vals[4]
            total = sum(vals)
            dt = total - self.prev_total
            di = idle - self.prev_idle
            self.prev_total, self.prev_idle = total, idle
            if dt > 0:
                return round(max(0.0, min(100.0, (1.0 - di / dt) * 100.0)), 1)
        except Exception:
            pass
        return 0.0

    def read(self):
        cpu = self._sample_cpu()
        ram_used, ram_total = 0.0, 0.0
        try:
            mem = {}
            with open("/proc/meminfo", "r", encoding="utf-8") as f:
                for ln in f:
                    if ":" in ln:
                        k, v = ln.split(":", 1)
                        mem[k.strip()] = int(v.strip().split()[0])
            tot_kb = mem.get("MemTotal", 0)
            avail_kb = mem.get("MemAvailable", mem.get("MemFree", 0))
            if tot_kb > 0:
                ram_total = round(tot_kb / (1024.0 * 1024.0), 2)
                ram_used = round(max(0, tot_kb - avail_kb) / (1024.0 * 1024.0), 2)
        except Exception:
            pass
        return {"cpu_pct": cpu, "ram_used_gb": ram_used, "ram_total_gb": ram_total}


# ==============================================================================
# AES-256-GCM DECRYPTION (Byte-for-byte compatible with Java HasNativeBridge)
# ==============================================================================
def decrypt_aes_gcm(b64_payload, secret):
    if AESGCM is None:
        raise RuntimeError("cryptography library not installed")
    raw = base64.b64decode(b64_payload.strip())
    if len(raw) < 45 or raw[0] != 1:
        raise ValueError("Payload terenkripsi tidak valid atau versi tidak didukung")
    salt, iv, ct_and_tag = raw[1:17], raw[17:29], raw[29:]
    key = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), salt, 100000, dklen=32)
    plain = AESGCM(key).decrypt(iv, ct_and_tag, None)
    return json.loads(plain.decode("utf-8"))


# ==============================================================================
# GIST CONTROL PLANE (ETag 304 + 403/429 Backoff + Assets + Monitor + Live Img)
# ==============================================================================
class GistClient:
    def __init__(self, gist_id, token, secret):
        self.gist_id = gist_id.strip()
        self.token = (token or "").strip()
        self.secret = secret
        self.etag = None
        self.last_payload_raw = None
        self.last_live_texts_raw = None
        self.last_live_images_raw = None
        self.last_monitor_raw = None
        self.live_texts = {}
        self.live_images = {}
        self.monitor_cfg = {"enabled": False, "interval": 10, "expires_at": 0}
        self.saved_assets = {}
        self.backoff_until = 0.0
        self.rate_remaining = 5000
        if self.token:
            register_secret(self.token)

    def _headers(self, use_etag=False):
        h = {
            "Accept": "application/vnd.github+json",
            "User-Agent": "HasStudio-Watchdog/5.1",
        }
        if self.token:
            h["Authorization"] = f"Bearer {self.token}"
        if use_etag and self.etag:
            h["If-None-Match"] = self.etag
        return h

    def _handle_rate_headers(self, resp):
        rem = resp.headers.get("X-RateLimit-Remaining")
        if rem is not None and str(rem).isdigit():
            self.rate_remaining = int(rem)
        if resp.status_code in (403, 429):
            ra = resp.headers.get("Retry-After")
            wait_s = int(ra) if (ra and str(ra).isdigit()) else 90
            wait_s = max(60, min(180, wait_s))
            self.backoff_until = time.time() + wait_s
            log(f"[RateGuard] GitHub API HTTP {resp.status_code} — tunda akses Gist {wait_s} dtk (FFmpeg tetap jalan).")

    def _read_file_obj(self, fobj):
        if not fobj:
            return ""
        content = fobj.get("content", "")
        if fobj.get("truncated") and fobj.get("raw_url"):
            rr = requests.get(fobj["raw_url"], headers=self._headers(use_etag=False), timeout=25)
            if rr.status_code == 200:
                return rr.text
        return content

    def poll_all(self, use_etag=False):
        """
        Single ETag-cached GET returning:
        (cfg_changed, cfg_or_None, texts_changed, live_texts, images_changed, live_images)
        """
        if time.time() < self.backoff_until:
            return False, None, False, self.live_texts, False, self.live_images

        url = f"https://api.github.com/gists/{self.gist_id}"
        r = requests.get(url, headers=self._headers(use_etag=use_etag), timeout=20)
        self._handle_rate_headers(r)
        if r.status_code == 304:
            return False, None, False, self.live_texts, False, self.live_images
        if r.status_code in (403, 429):
            return False, None, False, self.live_texts, False, self.live_images
        if r.status_code != 200:
            raise RuntimeError(f"Gagal membaca Gist (HTTP {r.status_code})")
        if "ETag" in r.headers:
            self.etag = r.headers["ETag"]
        files = r.json().get("files", {})

        # 1. Decode local binary assets (asset_*.b64) once to disk
        ASSETS_DIR.mkdir(parents=True, exist_ok=True)
        for fname, fobj in files.items():
            if fname.startswith("asset_") and fname.endswith(".b64"):
                aid = fname[len("asset_"):-len(".b64")]
                size_tag = f"{fobj.get('size', 0)}:{fobj.get('raw_url', '')}"
                if self.saved_assets.get(aid) != size_tag:
                    try:
                        b64_txt = self._read_file_obj(fobj).strip()
                        if b64_txt:
                            if "," in b64_txt[:64] and b64_txt.startswith("data:"):
                                b64_txt = b64_txt.split(",", 1)[1]
                            raw_bytes = base64.b64decode(b64_txt)
                            dest = ASSETS_DIR / f"{aid}.bin"
                            tmp = ASSETS_DIR / f"{aid}.bin.tmp"
                            tmp.write_bytes(raw_bytes)
                            os.replace(tmp, dest)
                            self.saved_assets[aid] = size_tag
                    except Exception as e:
                        log(f"[Asset] Gagal decode {fname}: {str(e)[:80]}")

        # 2. Check monitor.json
        mf = files.get("monitor.json")
        if mf:
            m_raw = self._read_file_obj(mf)
            if m_raw != self.last_monitor_raw:
                try:
                    pm = json.loads(m_raw) if m_raw.strip() else {}
                    if isinstance(pm, dict):
                        en = bool(pm.get("enabled", False))
                        iv = max(5, min(60, int(pm.get("interval", 10) or 10)))
                        exp = float(pm.get("expires_at", 0) or 0)
                        if en and exp <= 0:
                            exp = time.time() + 180
                        if en and exp > time.time() + 240:
                            exp = time.time() + 180
                        self.monitor_cfg = {"enabled": en, "interval": iv, "expires_at": exp}
                        self.last_monitor_raw = m_raw
                except Exception:
                    pass

        # 3. Check live_texts.json
        texts_changed = False
        ltf = files.get("live_texts.json")
        if ltf:
            lt_raw = self._read_file_obj(ltf)
            if lt_raw != self.last_live_texts_raw:
                try:
                    parsed = json.loads(lt_raw) if lt_raw.strip() else {}
                    if isinstance(parsed, dict):
                        self.live_texts = parsed
                        self.last_live_texts_raw = lt_raw
                        texts_changed = True
                except Exception:
                    pass

        # 4. Check live_images.json (live image / drawing 0-restart updates)
        images_changed = False
        lif = files.get("live_images.json")
        if lif:
            li_raw = self._read_file_obj(lif)
            if li_raw != self.last_live_images_raw:
                try:
                    parsed = json.loads(li_raw) if li_raw.strip() else {}
                    if isinstance(parsed, dict):
                        self.live_images = parsed
                        self.last_live_images_raw = li_raw
                        images_changed = True
                except Exception:
                    pass

        # 5. Check payload.enc
        pf = files.get("payload.enc")
        if not pf:
            raise RuntimeError("File payload.enc tidak ditemukan di Gist")
        enc_content = self._read_file_obj(pf)
        if use_etag and enc_content == self.last_payload_raw:
            return False, None, texts_changed, self.live_texts, images_changed, self.live_images

        cfg = decrypt_aes_gcm(enc_content, self.secret)
        self.last_payload_raw = enc_content
        for t in cfg.get("targets", []):
            register_secret(t.get("key", ""))
            register_secret(t.get("url", ""))
        for v in cfg.get("videos", []):
            hdr = v.get("headers") or {}
            register_secret(hdr.get("cookie", ""))
        return True, cfg, texts_changed, self.live_texts, images_changed, self.live_images

    def is_monitor_active(self):
        if not self.monitor_cfg.get("enabled"):
            return False
        exp = float(self.monitor_cfg.get("expires_at", 0) or 0)
        if exp > 0 and time.time() > exp:
            self.monitor_cfg["enabled"] = False
            return False
        return True

    def push_status(self, status_obj, include_log=False):
        """Combines valid status.json + optional live.log in ONE PATCH with backoff guard."""
        if not self.token or time.time() < self.backoff_until:
            return
        try:
            url = f"https://api.github.com/gists/{self.gist_id}"
            files_payload = {
                "status.json": {
                    "content": json.dumps(status_obj, ensure_ascii=False, separators=(",", ":"))
                }
            }
            if include_log:
                log_txt = get_recent_log_text(220) or "(Menunggu log...)"
                files_payload["live.log"] = {"content": log_txt[-28000:]}
            r = requests.patch(url, headers=self._headers(use_etag=False), json={"files": files_payload}, timeout=15)
            self._handle_rate_headers(r)
        except Exception:
            pass


# ==============================================================================
# MEDIA RESOLVER, MAGIC-BYTES SNIFFER, COOKIES & FFPROBE
# ==============================================================================
DIRECT_EXTS = (".mp4", ".mkv", ".mov", ".webm", ".avi", ".flv", ".ts", ".m2ts", ".wmv", ".3gp", ".m4v", ".m3u8", ".mpd", ".mp3", ".aac", ".m4a", ".ogg", ".wav", ".opus", ".flac")
COOKIE_ENV_VARS = ("YT_COOKIES", "COOKIE_TIKTOK", "COOKIE_X", "COOKIE_KICK", "COOKIE_IG", "COOKIE_VIDIO", "COOKIE_STREAM", "COOKIE_OTHER")


def normalize_cloud_url(url):
    url = (url or "").strip()
    if not url:
        return ""
    m = re.match(r"^https?://github\.com/([^/]+)/([^/]+)/blob/(.+)$", url)
    if m:
        return f"https://raw.githubusercontent.com/{m.group(1)}/{m.group(2)}/{m.group(3)}"
    m = re.search(r"docs\.google\.com/document/d/([a-zA-Z0-9_-]+)", url)
    if m:
        return f"https://docs.google.com/document/d/{m.group(1)}/export?format=txt"
    m = re.search(r"drive\.google\.com/file/d/([a-zA-Z0-9_-]+)", url)
    if m:
        return f"https://drive.google.com/uc?export=download&id={m.group(1)}"
    m = re.match(r"^(https?://(?:www\.)?dontpad\.com/.+?)/?$", url, re.IGNORECASE)
    if m:
        base = m.group(1)
        return base if base.lower().endswith(".txt") else base + ".txt"
    if "dropbox.com" in url and "dl=0" in url:
        return url.replace("dl=0", "dl=1")
    return url


_FFMPEG_CAPS_CACHE = None
_STREAMLINK_CAPS_CACHE = None


def probe_ffmpeg_caps():
    global _FFMPEG_CAPS_CACHE
    if _FFMPEG_CAPS_CACHE is not None:
        return _FFMPEG_CAPS_CACHE
    caps = {"hls_persistent": False, "hls_multiple": False, "hls_live_start": False, "hls_max_reload": False, "drawtext_text_align": False}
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
        r3 = subprocess.run(["ffmpeg", "-hide_banner", "-h", "filter=drawtext"], capture_output=True, text=True, timeout=10)
        out3 = (r3.stdout or "") + (r3.stderr or "")
        caps["drawtext_text_align"] = "text_align" in out3
    except Exception:
        pass
    _FFMPEG_CAPS_CACHE = caps
    return caps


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


def is_http_url(path):
    return str(path or "").lower().startswith(("http://", "https://"))


def is_hls_url(path):
    low = str(path or "").lower()
    clean = low.split("?")[0]
    return clean.endswith(".m3u8") or ".m3u8" in low or "hls_playlist" in low or "hls_chunklist" in low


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
            if not s or (s.startswith("#") and not s.startswith("#HttpOnly_")):
                continue
            parts = s.split("\t")
            if len(parts) >= 7:
                dom = parts[0].replace("#HttpOnly_", "").lower()
                dedup[(dom, parts[2], parts[5])] = "\t".join(parts[:7])
                added += 1
        if added > 0:
            active_names.append(env_name)
    if not dedup:
        return None, []
    try:
        COOKIES_PATH.write_text("# Netscape HTTP Cookie File\n" + "\n".join(dedup.values()) + "\n", encoding="utf-8")
        return str(COOKIES_PATH), active_names
    except Exception:
        return None, []


def extract_domain_cookie_header(url):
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
            if dom and name and (host == dom or host.endswith("." + dom)):
                pairs[name] = val
    except Exception:
        return ""
    return "; ".join(f"{k}={v}" for k, v in pairs.items())[:3500] if pairs else ""


def auto_fill_headers(url, headers_dict, header_mode="auto"):
    if str(header_mode or "auto").lower() == "none":
        return {}
    hdr = {k: v for k, v in dict(headers_dict or {}).items() if v}
    low = str(url or "").lower()
    if not hdr.get("referer"):
        if "pstatic.net" in low or "chzzk.naver.com" in low:
            hdr["referer"] = "https://chzzk.naver.com/"
            hdr.setdefault("origin", "https://chzzk.naver.com")
        elif "bilivideo.com" in low or "bilivideo.cn" in low:
            hdr["referer"] = "https://www.bilibili.com/"
            hdr.setdefault("origin", "https://www.bilibili.com")
        elif "vidio.com" in low or "vidio-com" in low:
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
    hdr = dict(existing_headers or {})
    low = str(url or "").lower()
    added = False
    if not hdr.get("referer"):
        for pat, ref, orig in [
            ("kick.com", "https://kick.com/", "https://kick.com"),
            ("live-video.net", "https://kick.com/", "https://kick.com"),
            ("tiktok", "https://www.tiktok.com/", "https://www.tiktok.com"),
            ("twimg.com", "https://x.com/", "https://x.com"),
            ("pscp.tv", "https://x.com/", "https://x.com"),
            ("instagram", "https://www.instagram.com/", "https://www.instagram.com"),
            ("facebook", "https://www.facebook.com/", "https://www.facebook.com"),
        ]:
            if pat in low:
                hdr["referer"], hdr["origin"] = ref, orig
                added = True
                break
    if not hdr.get("userAgent"):
        hdr["userAgent"] = UA_CHROME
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


def sniff_url_magic(url, headers_dict=None):
    """Universal magic-bytes sniff so extensionless proxies (#EXTM3U / <MPD / binary) work automatically."""
    info = {"kind": "unknown", "is_hls": False, "is_dash": False, "is_live_hint": False, "http_status": 0}
    if not is_http_url(url) or requests is None:
        return info
    req_h = {"User-Agent": (headers_dict or {}).get("userAgent") or UA_CHROME}
    if (headers_dict or {}).get("referer"):
        req_h["Referer"] = headers_dict["referer"]
    if (headers_dict or {}).get("origin"):
        req_h["Origin"] = headers_dict["origin"]
    if (headers_dict or {}).get("cookie"):
        req_h["Cookie"] = headers_dict["cookie"]
    try:
        with requests.get(url, headers=req_h, timeout=10, stream=True, allow_redirects=True) as r:
            info["http_status"] = r.status_code
            if r.status_code >= 400:
                return info
            ctype = (r.headers.get("Content-Type") or "").lower()
            chunk = b""
            for part in r.iter_content(chunk_size=2048):
                if part:
                    chunk += part
                if len(chunk) >= 2048:
                    break
            head = chunk.lstrip()
            if head.startswith(b"#EXTM3U") or "mpegurl" in ctype:
                txt = chunk.decode("utf-8", errors="ignore")
                info["kind"] = "hls"
                info["is_hls"] = True
                if "#EXT-X-STREAM-INF" in txt:
                    for ln in txt.splitlines():
                        ln = ln.strip()
                        if ln and not ln.startswith("#"):
                            sub = ln if ln.startswith("http") else urllib.parse.urljoin(r.url, ln)
                            try:
                                r2 = requests.get(sub, headers=req_h, timeout=8)
                                info["is_live_hint"] = "#EXT-X-ENDLIST" not in r2.text
                            except Exception:
                                info["is_live_hint"] = True
                            break
                else:
                    info["is_live_hint"] = "#EXT-X-ENDLIST" not in txt
                return info
            if head.startswith(b"<MPD") or b"<MPD" in head[:400] or "dash+xml" in ctype:
                txt = chunk.decode("utf-8", errors="ignore").lower()
                info["kind"] = "dash"
                info["is_dash"] = True
                info["is_live_hint"] = 'type="dynamic"' in txt
                return info
            if b"<!doctype html" in head[:300].lower() or b"<html" in head[:300].lower() or "text/html" in ctype:
                info["kind"] = "html"
                return info
            if "video/" in ctype or "audio/" in ctype or "octet-stream" in ctype or head[:4] in (b"\x1a\x45\xdf\xa3", b"FLV\x01", b"OggS") or b"ftyp" in head[:16]:
                info["kind"] = "direct_media"
                return info
    except Exception:
        pass
    return info


def needs_ytdlp(url, magic_info=None):
    if not is_http_url(url):
        return False
    if magic_info and magic_info.get("kind") in ("hls", "dash", "direct_media"):
        return False
    low = url.lower().split("?")[0]
    if low.endswith(DIRECT_EXTS):
        return False
    if any(k in low for k in ("drive.google.com", "raw.githubusercontent.com", "dropbox.com", "dl.dropboxusercontent.com")):
        return False
    return True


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
        return f"b[height<={ph}][fps<=?35][protocol*=m3u8]/b[height<={ph}][protocol*=m3u8]/bestvideo[height<={ph}][fps<=?35][vcodec^=avc1][ext=mp4]+bestaudio[ext=m4a]/bestvideo[height<={ph}][ext=mp4]+bestaudio[ext=m4a]/best[height<={ph}]/b"
    if ph > 0:
        return f"b[height<={ph}][protocol*=m3u8]/bestvideo[height<={ph}][vcodec^=avc1][ext=mp4]+bestaudio[ext=m4a]/bestvideo[height<={ph}][ext=mp4]+bestaudio[ext=m4a]/best[height<={ph}]/b"
    return "b[height<=1080][protocol*=m3u8]/b[protocol*=m3u8]/bestvideo[height<=1080][vcodec^=avc1][ext=mp4]+bestaudio[ext=m4a]/bestvideo[height<=1080][ext=mp4]+bestaudio[ext=m4a]/best[height<=1080][ext=mp4]/best[ext=mp4]/b"


def _parse_yt_meta_line(line):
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
    vc_raw, ac_raw = parts[4].lower(), parts[5].lower()
    vcodec = "h264" if ("avc" in vc_raw or "h264" in vc_raw) else ("" if vc_raw in ("none", "na", "") else vc_raw.split(".")[0])
    acodec = "aac" if ("mp4a" in ac_raw or "aac" in ac_raw) else ("" if ac_raw in ("none", "na", "") else ac_raw.split(".")[0])
    return det_live, {
        "has_video": True, "has_audio": True,
        "vcodec": vcodec or "h264", "acodec": acodec or "aac",
        "width": _to_int(parts[1], 1280), "height": _to_int(parts[2], 720),
        "fps": _to_fps(parts[3]), "bitrate": 0, "duration": 0.0,
    }


def run_ytdlp_resolve(page_url, fmt_str, hmode, hdr, raw_headers_dict=None, extra_args=None, use_cookies=True, use_impersonate=False):
    # v5.1.8-tiktok-wd-hook
    if _hs_is_tiktok_page(page_url):
        _tt = resolve_tiktok_live_api(page_url)
        if _tt.get('ok') and _tt.get('url'):
            print(f"[TikTok-API] @{_tt['user']} -> {_tt['quality']} ({_tt['proto']}/{_tt['vcodec']})", flush=True)
            page_url = _tt['url']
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
    if hmode != "none" and not is_youtube_page_url(page_url):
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
    det_live, yt_meta, urls = False, None, []
    for ln in lines:
        if ln.startswith("http"):
            urls.append(ln)
        elif yt_meta is None and "|" in ln:
            dl, ym = _parse_yt_meta_line(ln)
            if ym is not None:
                det_live, yt_meta = dl, ym
        elif yt_meta is None and ln.lower() in ("true", "false", "none", "na"):
            det_live = (ln.lower() == "true")
    return bool(urls), det_live, urls, "", yt_meta


# === HASSTUDIO YOUTUBE 403 VERIFIER & HEADER GUARD ===
def _hs_test_stream_http_ok(test_url, hdr_dict=None, timeout=8):
    if not test_url or not str(test_url).lower().startswith(("http://", "https://")):
        return True, 200
    import urllib.request as _ur
    import urllib.error as _ue
    req_h = {"Range": "bytes=0-1023"}
    if isinstance(hdr_dict, dict):
        if hdr_dict.get("userAgent"):
            req_h["User-Agent"] = hdr_dict["userAgent"]
        if hdr_dict.get("referer"):
            req_h["Referer"] = hdr_dict["referer"]
        if hdr_dict.get("origin"):
            req_h["Origin"] = hdr_dict["origin"]
        if hdr_dict.get("cookie"):
            req_h["Cookie"] = hdr_dict["cookie"]
    try:
        req = _ur.Request(test_url, headers=req_h)
        with _ur.urlopen(req, timeout=timeout) as r:
            code = getattr(r, "status", 200)
            r.read(64)
            return (200 <= code < 400), code
    except _ue.HTTPError as he:
        return False, int(getattr(he, "code", 0) or 0)
    except Exception:
        return False, 0

def _hs_pick_working_yt_headers(media_url, cur_hdr):
    low = str(media_url or "").lower()
    if "googlevideo.com" not in low:
        return True, cur_hdr
    cands = [{}]
    if isinstance(cur_hdr, dict) and cur_hdr.get("userAgent"):
        cands.append({"userAgent": cur_hdr["userAgent"]})
    if cur_hdr:
        cands.append(cur_hdr)
    for h_try in cands:
        ok, _ = _hs_test_stream_http_ok(media_url, h_try, timeout=7)
        if ok:
            return True, h_try
    return False, {}
# === END YOUTUBE 403 VERIFIER ===

def resolve_media_url(url, mode="auto", headers_dict=None, is_audio_only=False, preferred_height=0, preferred_fps=0, source_url="", header_mode="auto", probe_recipe=None):
    url = normalize_cloud_url(url)
    if source_url and "googlevideo.com" in url.lower():
        url = normalize_cloud_url(source_url)
    orig_page_url = url
    hmode = str(header_mode or "auto").lower()
    hdr = auto_fill_headers(url, headers_dict, hmode)
    auto_audio = ""
    detected_live = False
    ytdlp_pipe_cmd = None
    yt_meta = None
    force_hls = False
    rec = probe_recipe if isinstance(probe_recipe, dict) else {}
    rec_use_ck = rec.get("useCookies", True) if rec else True
    rec_use_imp = bool(rec.get("useImpersonate", False))
    rec_yt_cli = (rec.get("ytClient") or "").strip()
    if rec.get("forceHls"):
        force_hls = True

    # Local VPS file support
    if url and not is_http_url(url) and os.path.exists(url):
        return {"url": url, "auto_audio_url": "", "is_live": False, "headers": {}, "ytdlp_pipe_cmd": None, "source_page_url": url, "yt_meta": None, "force_hls": False, "live_ended": False}

    is_twitch = "twitch.tv/" in url.lower() and "/videos/" not in url.lower()
    if is_twitch and not is_audio_only and shutil.which("streamlink"):
        return {"url": url, "auto_audio_url": "", "is_live": True, "headers": hdr, "ytdlp_pipe_cmd": None, "source_page_url": orig_page_url, "yt_meta": None, "force_hls": False, "live_ended": False}

    # Universal magic-bytes sniff before deciding yt-dlp vs direct HLS/DASH
    magic = sniff_url_magic(url, hdr)
    if magic["is_hls"]:
        force_hls = True
        detected_live = magic["is_live_hint"]
    elif magic["is_dash"]:
        detected_live = magic["is_live_hint"]

    if needs_ytdlp(url, magic) and shutil.which("yt-dlp"):
        ph = int(preferred_height or 0)
        pfps = int(preferred_fps or 0)
        is_yt = is_youtube_page_url(url)
        fmt_main = build_ytdlp_format_selector(ph, pfps, is_audio_only=is_audio_only, hls_only=False)
        fmt_hls = build_ytdlp_format_selector(ph, pfps, is_audio_only=is_audio_only, hls_only=True)
        resolved_urls, last_err = [], ""
        try:
            if rec and (rec_yt_cli or rec_use_imp):
                ex = ["--extractor-args", f"youtube:player_client={rec_yt_cli}"] if rec_yt_cli else None
                ok_p, dl_p, u_p, err_p, ym_p = run_ytdlp_resolve(url, fmt_hls if (is_yt and (mode == "live" or "/live/" in url.lower())) else fmt_main, hmode, hdr, headers_dict, extra_args=ex, use_cookies=bool(rec_use_ck), use_impersonate=rec_use_imp)
                if ok_p and u_p:
                    detected_live, resolved_urls, yt_meta = dl_p, u_p, ym_p
                elif err_p:
                    last_err = err_p

            if not resolved_urls and is_yt and (mode == "live" or "/live/" in url.lower()):
                ok_h, dl_h, u_h, err_h, ym_h = run_ytdlp_resolve(url, fmt_hls, hmode, hdr, headers_dict, extra_args=["--extractor-args", "youtube:player_client=web_safari,tv,web"], use_cookies=bool(rec_use_ck), use_impersonate=rec_use_imp)
                if ok_h and u_h and is_hls_url(u_h[0]):
                    detected_live, resolved_urls, yt_meta = dl_h, u_h, ym_h
                elif err_h:
                    last_err = err_h

            if not resolved_urls:
                ok_s, dl_s, u_s, err_s, ym_s = run_ytdlp_resolve(url, fmt_main, hmode, hdr, headers_dict, use_cookies=bool(rec_use_ck), use_impersonate=rec_use_imp)
                if ok_s and u_s:
                    detected_live, resolved_urls, yt_meta = dl_s, u_s, ym_s
                elif err_s:
                    last_err = err_s

            if is_yt and resolved_urls and (detected_live or mode == "live") and not is_hls_url(resolved_urls[0]):
                for client_arg in ("youtube:player_client=web_safari,tv", "youtube:player_client=ios,mweb", "youtube:player_client=tv,web"):
                    ok_r, dl_r, u_r, _, ym_r = run_ytdlp_resolve(url, fmt_hls, hmode, hdr, headers_dict, extra_args=["--extractor-args", client_arg], use_cookies=bool(rec_use_ck), use_impersonate=rec_use_imp)
                    if ok_r and u_r and is_hls_url(u_r[0]):
                        detected_live, resolved_urls, yt_meta = dl_r, u_r, ym_r or yt_meta
                        break


            # v5.1.8-yt-403-guard: Verifikasi link YouTube/googlevideo bebas 403 sebelum ke FFmpeg
            if is_yt and resolved_urls:
                _ok_yt, _best_h = _hs_pick_working_yt_headers(resolved_urls[0], hdr)
                if _ok_yt:
                    hdr = _best_h
                else:
                    log("YouTube URL utama kena 403, mencoba rotasi client/format alternatif...")
                    _alt_trials = [
                        ('youtube:player_client=web_safari,mweb', fmt_hls if not is_audio_only else fmt_main, bool(rec_use_ck)),
                        ('youtube:player_client=ios,mweb', fmt_main, False),
                        ('youtube:player_client=android_vr,web', fmt_main, False),
                        ('youtube:player_client=web_safari,tv', fmt_hls, bool(rec_use_ck)),
                        ('youtube:player_client=web', fmt_main, bool(rec_use_ck)),
                    ]
                    for _cli, _f_try, _ck_try in _alt_trials:
                        _ok2, _dl2, _u2, _, _ym2 = run_ytdlp_resolve(url, _f_try, 'none', {}, None, extra_args=['--extractor-args', _cli], use_cookies=_ck_try, use_impersonate=False)
                        if _ok2 and _u2:
                            _ok_h2, _bh2 = _hs_pick_working_yt_headers(_u2[0], {})
                            if _ok_h2:
                                detected_live, resolved_urls, yt_meta, hdr = _dl2, _u2, (_ym2 or yt_meta), _bh2
                                log(f"YouTube fallback 200 OK via {_cli} (hls={is_hls_url(_u2[0])})")
                                break

            if resolved_urls:
                url = resolved_urls[0]
                if len(resolved_urls) >= 2 and not is_audio_only:
                    auto_audio = resolved_urls[1]
            elif last_err:
                log(f"[Resolver] Peringatan yt-dlp: {last_err[:160]}")
        except Exception as e:
            log(f"[Resolver] Fallback URL langsung: {e}")

    if mode == "live":
        is_live = True
    elif mode == "vod":
        is_live = False
    else:
        is_live = detected_live

    low_u = url.lower()
    if is_live and not is_hls_url(url) and not force_hls and ("googlevideo.com/videoplayback" in low_u or "source=yt_live_broadcast" in low_u) and is_youtube_page_url(orig_page_url) and shutil.which("yt-dlp"):
        ph, pfps = int(preferred_height or 0), int(preferred_fps or 0)
        fmt_pipe = build_ytdlp_format_selector(ph, pfps, is_audio_only=is_audio_only, hls_only=False)
        p_cmd = ["yt-dlp", "--no-playlist", "--no-part", "--quiet", "--no-warnings", "-f", fmt_pipe, "-o", "-"]
        if COOKIES_PATH.exists() and COOKIES_PATH.stat().st_size > 20:
            p_cmd += ["--cookies", str(COOKIES_PATH)]
        if shutil.which("node"):
            p_cmd += ["--js-runtimes", "node"]
        p_cmd.append(orig_page_url)
        ytdlp_pipe_cmd = p_cmd
        auto_audio = ""

    hdr = auto_fill_headers(url, hdr, hmode)
    return {
        "url": url,
        "auto_audio_url": auto_audio,
        "is_live": is_live,
        "detected_live": detected_live,
        "headers": hdr,
        "ytdlp_pipe_cmd": ytdlp_pipe_cmd,
        "source_page_url": orig_page_url,
        "yt_meta": yt_meta,
        "force_hls": force_hls or is_hls_url(url),
        "force_dash": bool(magic.get("is_dash")) or (".mpd" in url.lower()),
        "http_status": magic.get("http_status", 0),
    }


def ffprobe_media(url, headers_dict=None, timeout=18):
    cmd = ["ffprobe", "-v", "error"]
    if is_hls_url(url):
        cmd += ["-allowed_extensions", "ALL", "-allowed_segment_extensions", "ALL"]
    cmd += [
        "-analyzeduration", "3000000",
        "-probesize", "3000000",
        "-print_format", "json",
        "-show_streams", "-show_format",
    ]
    if is_http_url(url):
        hstr = build_header_string(headers_dict)
        if hstr:
            cmd += ["-headers", hstr]
        cmd += ["-rw_timeout", "10000000"]
    cmd.append(url)
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        if p.returncode != 0:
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
        dur = 0.0
        try:
            dur = float((data.get("format") or {}).get("duration") or 0.0)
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
            "duration": dur,
        }
    except Exception:
        return None


def download_asset(url, dest_path, headers_dict=None, timeout=20):
    url = normalize_cloud_url(url)
    if not url:
        return False
    if not is_http_url(url) and os.path.exists(url):
        shutil.copyfile(url, dest_path)
        return True
    req_h = {"User-Agent": (headers_dict or {}).get("userAgent") or UA_CHROME}
    if (headers_dict or {}).get("referer"):
        req_h["Referer"] = headers_dict["referer"]
    if (headers_dict or {}).get("cookie"):
        req_h["Cookie"] = headers_dict["cookie"]
    try:
        with requests.get(url, headers=req_h, stream=True, timeout=timeout, allow_redirects=True) as r:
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
# PILLOW ASSET RENDERERS (Solid Shapes, Static/Live Images, Drawings, Blur Masks, Text U)
# ==============================================================================
def open_pil_image_universal(src_path):
    """Opens JPG/PNG/WebP/GIF/BMP/TIFF via Pillow, with FFmpeg fallback for HEIC/AVIF/TGA."""
    if Image is None:
        return None
    try:
        im = Image.open(src_path)
        im.load()
        return im
    except Exception:
        conv = str(src_path) + "_conv.png"
        try:
            r = subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", str(src_path), "-frames:v", "1", conv], timeout=12)
            if r.returncode == 0 and os.path.exists(conv):
                im = Image.open(conv)
                im.load()
                return im
        except Exception:
            pass
    return None


def detect_animated_asset(src_path):
    """Returns (is_animated, kind) where kind in ('gif', 'webp', 'apng', 'static')."""
    try:
        head = Path(src_path).read_bytes()[:32]
    except Exception:
        return False, "static"
    is_gif_hdr = head.startswith((b"GIF87a", b"GIF89a"))
    is_webp_hdr = head.startswith(b"RIFF") and b"WEBP" in head[:16]
    is_png_hdr = head.startswith(b"\x89PNG")
    if Image is not None:
        try:
            with Image.open(src_path) as im:
                n_frames = getattr(im, "n_frames", 1)
                is_anim = bool(getattr(im, "is_animated", False)) or n_frames > 1
                if is_anim:
                    if is_gif_hdr:
                        return True, "gif"
                    if is_webp_hdr:
                        return True, "webp"
                    if is_png_hdr:
                        return True, "apng"
                    return True, "gif"
        except Exception:
            pass
    return (True, "gif") if is_gif_hdr else (False, "static")


def convert_animated_to_alpha_mov(src_path, dest_mov):
    """Converts Animated WebP/APNG once via Pillow to lossless alpha PNG-in-MOV for safe -stream_loop -1."""
    if Image is None:
        return False
    frames_dir = Path(str(dest_mov) + "_frames")
    shutil.rmtree(frames_dir, ignore_errors=True)
    frames_dir.mkdir(parents=True, exist_ok=True)
    try:
        with Image.open(src_path) as im:
            n = min(180, getattr(im, "n_frames", 1))
            durs = []
            for i in range(n):
                im.seek(i)
                fr = im.convert("RGBA")
                w, h = even_int(fr.width), even_int(fr.height)
                if (w, h) != fr.size:
                    fr = fr.resize((w, h), Image.LANCZOS)
                fr.save(frames_dir / f"f_{i:04d}.png", "PNG")
                durs.append(max(20, int(im.info.get("duration", 100) or 100)))
            avg_ms = sum(durs) / max(1, len(durs))
            fps = max(2.0, min(30.0, 1000.0 / avg_ms))
        r = subprocess.run([
            "ffmpeg", "-hide_banner", "-loglevel", "error", "-y",
            "-framerate", f"{fps:.2f}",
            "-i", str(frames_dir / "f_%04d.png"),
            "-c:v", "png", "-pix_fmt", "rgba", str(dest_mov)
        ], timeout=30)
        return r.returncode == 0 and os.path.exists(dest_mov)
    except Exception as e:
        log(f"[AnimConvert] Gagal konversi animasi: {str(e)[:80]}")
        return False
    finally:
        shutil.rmtree(frames_dir, ignore_errors=True)


def render_normalized_rgba_png(src_path, dest_png, target_w, target_h, aspect_mode="lock", rotate_deg=0, color_cfg=None, opacity_pct=100):
    """Renders any static image/drawing to exact target_w x target_h RGBA PNG atomically (~0% live CPU)."""
    tw, th = even_int(target_w), even_int(target_h)
    tmp = str(dest_png) + ".tmp.png"
    if Image is None:
        return False
    if not src_path or not os.path.exists(src_path):
        canvas = Image.new("RGBA", (tw, th), (0, 0, 0, 0))
        canvas.save(tmp, "PNG")
        os.replace(tmp, dest_png)
        return True

    im = open_pil_image_universal(src_path)
    if im is None:
        canvas = Image.new("RGBA", (tw, th), (0, 0, 0, 0))
        canvas.save(tmp, "PNG")
        os.replace(tmp, dest_png)
        return False

    im = im.convert("RGBA")
    rot = int(rotate_deg or 0) % 360
    if rot in (90, 180, 270):
        im = im.rotate(-rot, expand=True)

    # Optional Brightness/Contrast/Saturation (default OFF)
    if isinstance(color_cfg, dict) and color_cfg.get("enabled"):
        rgb = im.convert("RGB")
        alpha = im.getchannel("A")
        br = max(0.1, 1.0 + float(color_cfg.get("brightness", 0)) / 100.0)
        ct = max(0.1, float(color_cfg.get("contrast", 100)) / 100.0)
        sa = max(0.0, float(color_cfg.get("saturation", 100)) / 100.0)
        if abs(br - 1.0) > 0.01:
            rgb = ImageEnhance.Brightness(rgb).enhance(br)
        if abs(ct - 1.0) > 0.01:
            rgb = ImageEnhance.Contrast(rgb).enhance(ct)
        if abs(sa - 1.0) > 0.01:
            rgb = ImageEnhance.Color(rgb).enhance(sa)
        im = rgb.convert("RGBA")
        im.putalpha(alpha)

    amode = str(aspect_mode or "lock").lower()
    if amode == "free":
        out_im = im.resize((tw, th), Image.LANCZOS)
    elif amode == "crop":
        scale = max(tw / max(1, im.width), th / max(1, im.height))
        nw, nh = max(tw, int(round(im.width * scale))), max(th, int(round(im.height * scale)))
        rs = im.resize((nw, nh), Image.LANCZOS)
        left, top = (nw - tw) // 2, (nh - th) // 2
        out_im = rs.crop((left, top, left + tw, top + th))
    else:
        scale = min(tw / max(1, im.width), th / max(1, im.height))
        nw, nh = max(1, int(round(im.width * scale))), max(1, int(round(im.height * scale)))
        rs = im.resize((nw, nh), Image.LANCZOS)
        out_im = Image.new("RGBA", (tw, th), (0, 0, 0, 0))
        out_im.paste(rs, ((tw - nw) // 2, (th - nh) // 2), rs)

    op = max(0.0, min(1.0, float(opacity_pct if opacity_pct is not None else 100) / 100.0))
    if op < 0.995:
        a = out_im.getchannel("A").point(lambda p: int(p * op))
        out_im.putalpha(a)

    out_im.save(tmp, "PNG")
    os.replace(tmp, dest_png)
    return True


def render_solid_shape_png(dest_png, target_w, target_h, solid_cfg):
    """Renders anti-aliased Solid shapes (rect, rounded, circle, pill, triangle, outline) via Pillow."""
    tw, th = even_int(target_w), even_int(target_h)
    if Image is None:
        return False
    ss = 2  # 2x supersampling for crisp edges
    w, h = tw * ss, th * ss
    im = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    draw = ImageDraw.Draw(im)

    shape = str(solid_cfg.get("shape", "rect")).lower()
    fill_rgba = hex_to_rgba(solid_cfg.get("color", "#06b6d4"), solid_cfg.get("opacity", 100))
    bw = max(0, int(round(float(solid_cfg.get("borderWidth", 0)) * ss)))
    border_rgba = hex_to_rgba(solid_cfg.get("borderColor", "#ffffff"), solid_cfg.get("opacity", 100)) if bw > 0 else None
    if shape == "outline":
        fill_rgba = (0, 0, 0, 0)
        if bw <= 0:
            bw = 4 * ss
        border_rgba = hex_to_rgba(solid_cfg.get("color", "#06b6d4"), solid_cfg.get("opacity", 100))

    pad = max(1, bw // 2)
    box = [pad, pad, max(pad + 1, w - 1 - pad), max(pad + 1, h - 1 - pad)]
    if shape == "circle":
        draw.ellipse(box, fill=fill_rgba, outline=border_rgba, width=bw)
    elif shape in ("rounded", "pill"):
        rad = min(w, h) // 2 if shape == "pill" else max(4 * ss, min(w, h) // 6)
        draw.rounded_rectangle(box, radius=rad, fill=fill_rgba, outline=border_rgba, width=bw)
    elif shape == "triangle":
        pts = [(w // 2, pad), (w - 1 - pad, h - 1 - pad), (pad, h - 1 - pad)]
        draw.polygon(pts, fill=fill_rgba, outline=border_rgba)
        if bw > 1 and border_rgba:
            draw.line(pts + [pts[0]], fill=border_rgba, width=bw, joint="curve")
    else:
        draw.rectangle(box, fill=fill_rgba, outline=border_rgba, width=bw)

    out_im = im.resize((tw, th), Image.LANCZOS)
    tmp = str(dest_png) + ".tmp.png"
    out_im.save(tmp, "PNG")
    os.replace(tmp, dest_png)
    return True


def render_blur_mask_png(dest_png, bw, bh, shape="rounded"):
    """Generates exact bw x bh RGBA mask PNG for circular/rounded blur layers."""
    if Image is None:
        return False
    im = Image.new("RGBA", (bw, bh), (0, 0, 0, 0))
    draw = ImageDraw.Draw(im)
    if shape == "circle":
        draw.ellipse([0, 0, bw - 1, bh - 1], fill=(255, 255, 255, 255))
    elif shape == "rounded":
        rad = max(4, min(bw, bh) // 6)
        draw.rounded_rectangle([0, 0, bw - 1, bh - 1], radius=rad, fill=(255, 255, 255, 255))
    else:
        draw.rectangle([0, 0, bw - 1, bh - 1], fill=(255, 255, 255, 255))
    tmp = str(dest_png) + ".tmp.png"
    im.save(tmp, "PNG")
    os.replace(tmp, dest_png)
    return True


def render_underline_text_png(dest_png, text_str, bw, bh, txt_cfg, out_h):
    """Renders text with B/I/U accurately into exact bw x bh RGBA PNG (atomic swap safe)."""
    if Image is None:
        return False
    tw, th = even_int(bw, 16), even_int(bh, 16)
    im = Image.new("RGBA", (tw, th), (0, 0, 0, 0))
    clean = str(text_str or "").lstrip("\ufeff").strip()
    if clean:
        draw = ImageDraw.Draw(im)
        fsize = max(12, int(round(float(txt_cfg.get("fontSize", 32)) * (out_h / 720.0))))
        fpath = find_font(txt_cfg.get("bold", False), txt_cfg.get("italic", False))
        try:
            font = ImageFont.truetype(fpath, fsize)
        except Exception:
            font = ImageFont.load_default()
        lines = clean.splitlines() or [""]
        align = str(txt_cfg.get("align", "center")).lower()
        fill_rgba = hex_to_rgba(txt_cfg.get("color", "#ffffff"), 100)
        line_h = int(fsize * 1.25)
        total_h = line_h * len(lines)
        start_y = max(4, (th - total_h) // 2)

        if txt_cfg.get("box"):
            max_lw = 0
            for ln in lines:
                bb = draw.textbbox((0, 0), ln, font=font)
                max_lw = max(max_lw, bb[2] - bb[0])
            bx0 = 4 if align == "left" else (tw - max_lw - 20 if align == "right" else max(4, (tw - max_lw - 16) // 2))
            bx1 = min(tw - 4, bx0 + max_lw + 16)
            draw.rounded_rectangle([bx0, max(2, start_y - 6), bx1, min(th - 2, start_y + total_h + 6)], radius=6, fill=hex_to_rgba(txt_cfg.get("boxColor", "#000000"), txt_cfg.get("boxOpacity", 55)))

        ul_thick = max(2, fsize // 14)
        for i, ln in enumerate(lines):
            bb = draw.textbbox((0, 0), ln, font=font)
            lw = bb[2] - bb[0]
            lx = 10 if align == "left" else (max(4, tw - lw - 10) if align == "right" else max(4, (tw - lw) // 2))
            ly = start_y + i * line_h
            draw.text((lx + 2, ly + 2), ln, font=font, fill=(0, 0, 0, 180))
            draw.text((lx, ly), ln, font=font, fill=fill_rgba)
            if txt_cfg.get("underline"):
                uy = min(th - 2, ly + fsize + 2)
                draw.rectangle([lx, uy, min(tw - 2, lx + lw), min(th - 1, uy + ul_thick)], fill=fill_rgba)

    tmp = str(dest_png) + ".tmp.png"
    im.save(tmp, "PNG")
    os.replace(tmp, dest_png)
    return True


# ==============================================================================
# CLOUD TEXT SYNCER
# ==============================================================================
class CloudTextSyncer:
    def __init__(self, github_token=""):
        self.github_token = (github_token or "").strip()
        self.items = []
        self.stop_event = threading.Event()
        self.thread = None

    def register(self, raw_url, path, interval=5, on_update=None):
        iv = max(5, min(120, int(interval or 5)))
        self.items.append({
            "raw_url": (raw_url or "").strip(),
            "norm_url": normalize_cloud_url(raw_url),
            "path": path,
            "interval": iv,
            "next_run": 0.0,
            "etag": None,
            "last_text": None,
            "on_update": on_update,
        })

    def _fetch_text_for_item(self, it):
        raw, norm = it["raw_url"], it["norm_url"]
        gh_hdr = {"User-Agent": "HasStudio-Watchdog/5.1"}
        if self.github_token:
            gh_hdr["Authorization"] = f"Bearer {self.github_token}"
        if it["etag"]:
            gh_hdr["If-None-Match"] = it["etag"]

        m_gh = re.match(r"^https?://github\.com/([^/]+)/([^/]+)/blob/([^/]+)/(.+)$", raw) or re.match(r"^https?://raw\.githubusercontent\.com/([^/]+)/([^/]+)/([^/]+)/(.+)$", norm)
        if m_gh:
            owner, repo, branch, fpath = m_gh.group(1), m_gh.group(2), m_gh.group(3), m_gh.group(4).split("?")[0]
            h = dict(gh_hdr)
            h["Accept"] = "application/vnd.github.raw+json"
            r = requests.get(f"https://api.github.com/repos/{owner}/{repo}/contents/{fpath}?ref={branch}", headers=h, timeout=10)
            if r.status_code == 304:
                return None
            if r.status_code == 200:
                if "ETag" in r.headers:
                    it["etag"] = r.headers["ETag"]
                return r.text

        sep = "&" if "?" in norm else "?"
        bust_url = f"{norm}{sep}_cb={int(time.time() * 1000)}"
        r = requests.get(bust_url, timeout=10, headers={"Cache-Control": "no-cache", "User-Agent": UA_CHROME})
        return r.text if r.status_code == 200 else None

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
                        if it["on_update"]:
                            it["on_update"](clean)
                        else:
                            atomic_write_text(it["path"], clean)
                        it["last_text"] = clean
                elif not os.path.exists(it["path"]):
                    if it["on_update"]:
                        it["on_update"]("")
                    else:
                        atomic_write_text(it["path"], "")
            except Exception:
                if not os.path.exists(it["path"]):
                    if it["on_update"]:
                        it["on_update"]("")
                    else:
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
# RTMP, CANVAS & FILTER BUILDERS
# ==============================================================================
def build_rtmp_url(target):
    base = (target.get("url") or "").strip().rstrip("/")
    key = (target.get("key") or "").strip().lstrip("/")
    if not base:
        return ""
    return f"{base}/{key}" if key else base


def escape_tee_url(url):
    out = url.replace("\\", "\\\\")
    for ch in (":", "|", "[", "]", "'"):
        out = out.replace(ch, "\\" + ch)
    return out


def compute_canvas_size(cfg, primary_probe, fallback_dim=(1280, 720)):
    canvas = cfg.get("canvas") or {}
    quality = cfg.get("quality") or {}
    ratio = canvas.get("ratio", "source")
    res_pref = quality.get("resolution", "source")

    src_w = primary_probe["width"] if primary_probe else fallback_dim[0]
    src_h = primary_probe["height"] if primary_probe else fallback_dim[1]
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

    w = min(1920, max(240, w))
    h = min(1920, max(240, h))
    return even_int(w), even_int(h)


def add_input_flags(cmd, path_or_url, is_live, loop_vod, headers_dict, reconnect_enabled, force_hls=False):
    http = is_http_url(path_or_url)
    hls = http and (force_hls or is_hls_url(path_or_url))
    caps = probe_ffmpeg_caps()
    cmd += ["-fflags", "+genpts+discardcorrupt"]
    if hls:
        cmd += ["-allowed_extensions", "ALL", "-allowed_segment_extensions", "ALL"]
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
            cmd += ["-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "5", "-rw_timeout", "15000000"]
    if not is_live:
        cmd += ["-re"]
        if loop_vod:
            cmd += ["-stream_loop", "-1"]
    cmd += ["-i", path_or_url]


def build_audio_filter_chain(in_label, out_label, mixer, is_live=True, duration=0.0):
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
    if not is_live and fade_out > 0 and duration > (fade_out + 1.0):
        st_out = max(0.0, duration - fade_out)
        parts.append(f"afade=t=out:st={st_out:.2f}:d={fade_out:.2f}")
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


def build_transform_filters(lw, lh, aspect_mode="lock", rotate_deg=0, pad_color="0x00000000"):
    flts = []
    rot = int(rotate_deg or 0) % 360
    if rot == 90:
        flts.append("transpose=1")
    elif rot == 180:
        flts.append("transpose=1,transpose=1")
    elif rot == 270:
        flts.append("transpose=2")
    amode = str(aspect_mode or "lock").lower()
    if amode == "free":
        flts.append(f"scale={lw}:{lh}")
    elif amode == "crop":
        flts.append(f"scale={lw}:{lh}:force_original_aspect_ratio=increase,crop={lw}:{lh}")
    else:
        flts.append(f"scale={lw}:{lh}:force_original_aspect_ratio=decrease,pad={lw}:{lh}:(ow-iw)/2:(oh-ih)/2:{pad_color}")
    flts.append("setsar=1")
    return flts


def build_overlay_anim_opts(lx, ly, item):
    anim = str(item.get("anim") or "none").lower()
    x_expr, y_expr, en_part = str(lx), str(ly), ""
    if anim == "blink":
        en_part = ":enable='lt(mod(t,1.2),0.6)'"
    elif anim == "interval":
        show_s = max(1, int(item.get("animShow", 5) or 5))
        hide_s = max(1, int(item.get("animHide", 10) or 10))
        en_part = f":enable='lt(mod(t,{show_s + hide_s}),{show_s})'"
    elif anim == "float":
        amp = max(2, min(40, int(item.get("animAmp", 10) or 10)))
        y_expr = f"'{ly}+{amp}*sin(2*PI*t/3)'"
    return x_expr, y_expr, en_part


def resolve_local_or_url_asset(item, dest_raw):
    """Fetches either local Gist binary asset (asset_<id>.bin) or HTTP URL."""
    aid = (item.get("localAssetId") or "").strip()
    if aid:
        p = ASSETS_DIR / f"{aid}.bin"
        if p.exists() and p.stat().st_size > 0:
            shutil.copyfile(p, dest_raw)
            return True
    url = (item.get("url") or "").strip()
    if url:
        return download_asset(url, dest_raw, item.get("headers"))
    return False


# ==============================================================================
# MASTER FFMPEG COMMAND BUILDER (v5.1.8)
# ==============================================================================
def prepare_and_build_ffmpeg(cfg, text_syncer, progress_path, disable_streamlink=False, live_texts=None, live_images=None):
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    ASSETS_DIR.mkdir(parents=True, exist_ok=True)

    targets = [u for u in [build_rtmp_url(t) for t in (cfg.get("targets") or [])] if u]
    if not targets:
        raise RuntimeError("Belum ada tujuan RTMP / Stream Key yang valid!")

    wd_cfg = cfg.get("watchdog") or {}
    reconnect_enabled = bool(wd_cfg.get("reconnect", True))
    quality = cfg.get("quality") or {}
    universal_multi = bool(quality.get("universalMultistream", False))
    canvas = cfg.get("canvas") or {}
    bg_mode = canvas.get("bgMode", "direct")
    bg_color_ff = hex_to_ffcolor(canvas.get("bgColor", "#000000"), "0x000000")

    videos_cfg = [v for v in (cfg.get("videos") or []) if (v.get("url") or "").strip()]
    # v5.1.8-tiktok-wd-hook
    _hs_preprocess_tiktok_videos(videos_cfg, cookie_file='/tmp/cookies.txt')

    images_cfg = [im for im in (cfg.get("images") or []) if (im.get("url") or "").strip() or (im.get("localAssetId") or "").strip() or im.get("liveUpdate")]
    solids_cfg = list(cfg.get("solids") or [])
    drawings_cfg = list(cfg.get("drawings") or [])
    blurs_cfg = list(cfg.get("blurs") or [])
    texts_cfg = list(cfg.get("texts") or [])
    audios_cfg = [a for a in (cfg.get("audios") or []) if (a.get("url") or "").strip()]

    has_any_element = bool(videos_cfg or images_cfg or solids_cfg or drawings_cfg or texts_cfg or audios_cfg or bg_mode in ("color", "black"))
    if not has_any_element:
        raise RuntimeError("Tambahkan minimal 1 sumber Video, Gambar/GIF, Teks, Solid, Coretan, atau Latar Warna!")

    # 1. Resolve videos (optional now!)
    resolved_videos = []
    primary_probe = None
    primary_res = None
    for idx, v_raw in enumerate(videos_cfg):
        v = dict(v_raw)
        rec = v.get("probeRecipe") if (v.get("probeApplied") and isinstance(v.get("probeRecipe"), dict)) else None
        if rec:
            if rec.get("headerMode"):
                v["headerMode"] = rec["headerMode"]
            if isinstance(rec.get("headers"), dict) and rec["headers"]:
                v["headers"] = rec["headers"]
            if idx == 0 and rec.get("engine") == "ffmpeg":
                disable_streamlink = True
        hm = v.get("headerMode", "auto")
        rv = resolve_media_url(
            v["url"], v.get("mode", "auto"), v.get("headers"),
            preferred_height=v.get("preferredHeight", 0), preferred_fps=v.get("preferredFps", 0),
            source_url=v.get("sourceUrl", ""), header_mode=hm, probe_recipe=rec
        )
        is_tw = "twitch.tv/" in rv["url"].lower() and "/videos/" not in rv["url"].lower()
        if is_tw:
            pv = {"has_video": True, "has_audio": True, "vcodec": "h264", "acodec": "aac", "width": 1920, "height": 1080, "fps": 60.0, "bitrate": 6000000, "duration": 0.0}
        else:
            pv = ffprobe_media(rv["url"], rv["headers"], timeout=16)
            if (not pv or not pv["has_video"]) and hm != "none":
                fb = guess_fallback_headers(rv["url"], rv["headers"])
                if fb:
                    pfb = ffprobe_media(rv["url"], fb, timeout=15)
                    if pfb and pfb["has_video"]:
                        rv["headers"] = fb
                        pv = pfb
            if (not pv or not pv["has_video"]) and (rv.get("yt_meta") or rv.get("ytdlp_pipe_cmd") or rv.get("force_hls") or rv.get("force_dash")):
                pv = rv.get("yt_meta") or {"has_video": True, "has_audio": True, "vcodec": "h264", "acodec": "aac", "width": 1280, "height": 720, "fps": 30.0, "bitrate": 0, "duration": 0.0}
        if pv and pv["has_video"]:
            resolved_videos.append((v, rv, pv))
            if idx == 0:
                primary_probe, primary_res = pv, rv
        else:
            if idx == 0 and not (images_cfg or solids_cfg or drawings_cfg or texts_cfg or bg_mode in ("color", "black")):
                raise RuntimeError("Video Utama gagal dibaca / tidak memiliki aliran video valid.")
            log(f"Peringatan: Video {idx + 1} gagal diakses — layer dilewati.")

    # 2. Download / inspect images & GIFs first (so no-video mode can adopt media aspect ratio!)
    fallback_dim = (1280, 720)
    prepared_images = []
    li_map = live_images if isinstance(live_images, dict) else {}
    for idx, im in enumerate(images_cfg):
        iid = str(im.get("id") or f"i{idx+1}")
        raw_path = WORK_DIR / f"img_raw_{idx}.bin"
        ok_dl = False
        # Check live_images override if any
        if iid in li_map:
            ov = li_map[iid]
            if isinstance(ov, str) and ov.strip():
                if ov.startswith("data:") or (not is_http_url(ov) and len(ov) > 64):
                    try:
                        b64 = ov.split(",", 1)[1] if "," in ov[:64] else ov
                        raw_path.write_bytes(base64.b64decode(b64))
                        ok_dl = True
                    except Exception:
                        ok_dl = False
                else:
                    ok_dl = download_asset(ov.strip(), raw_path, im.get("headers"))
            else:
                ok_dl = False  # Intentionally cleared transparent
        else:
            ok_dl = resolve_local_or_url_asset(im, raw_path)

        is_anim, anim_kind = detect_animated_asset(raw_path) if ok_dl else (False, "static")
        if ok_dl and primary_probe is None and Image is not None and fallback_dim == (1280, 720):
            try:
                pil_probe = open_pil_image_universal(raw_path)
                if pil_probe:
                    fallback_dim = (even_int(min(1920, pil_probe.width)), even_int(min(1920, pil_probe.height)))
            except Exception:
                pass
        if ok_dl or im.get("liveUpdate"):
            prepared_images.append({
                "cfg": im, "id": iid, "idx": idx,
                "raw_path": raw_path if ok_dl else None,
                "is_anim": is_anim, "anim_kind": anim_kind,
                "live_update": bool(im.get("liveUpdate")) and not is_anim,
            })
        else:
            log(f"Peringatan: Gambar/GIF {idx + 1} gagal diakses — dilewati bersih transparan.")

    # Compute final canvas size & FPS
    out_w, out_h = compute_canvas_size(cfg, primary_probe, fallback_dim=fallback_dim)
    fps_pref = quality.get("fps", "source")
    out_fps = (primary_probe["fps"] if primary_probe else 30.0) if fps_pref == "source" else float(fps_pref)
    out_fps = max(15.0, min(60.0, out_fps))

    # 3. Prepare drawings (coretan kanvas — always live-updatable via live_images.json)
    prepared_drawings = []
    for idx, dr in enumerate(drawings_cfg):
        did = str(dr.get("id") or f"d{idx+1}")
        raw_path = WORK_DIR / f"draw_raw_{idx}.bin"
        ok_d = False
        if did in li_map:
            ov = li_map[did]
            if isinstance(ov, str) and ov.strip():
                try:
                    b64 = ov.split(",", 1)[1] if "," in ov[:64] else ov
                    raw_path.write_bytes(base64.b64decode(b64))
                    ok_d = True
                except Exception:
                    ok_d = False
        else:
            ok_d = resolve_local_or_url_asset(dr, raw_path)
        prepared_drawings.append({"cfg": dr, "id": did, "idx": idx, "raw_path": raw_path if ok_d else None})

    # 4. Resolve BG audios & separate video audios
    valid_bg_audios = []
    for idx, au_raw in enumerate(audios_cfg):
        au = dict(au_raw)
        reca = au.get("probeRecipe") if (au.get("probeApplied") and isinstance(au.get("probeRecipe"), dict)) else None
        if reca:
            if reca.get("headerMode"):
                au["headerMode"] = reca["headerMode"]
            if isinstance(reca.get("headers"), dict) and reca["headers"]:
                au["headers"] = reca["headers"]
        ahm = au.get("headerMode", "auto")
        ra = resolve_media_url(
            au["url"], au.get("mode", "auto"), au.get("headers"), is_audio_only=True,
            preferred_height=au.get("preferredHeight", 0), preferred_fps=au.get("preferredFps", 0),
            source_url=au.get("sourceUrl", ""), header_mode=ahm, probe_recipe=reca
        )
        pa = ffprobe_media(ra["url"], ra["headers"], timeout=15)
        if (not pa or not pa["has_audio"]) and ra.get("yt_meta"):
            pa = ra["yt_meta"]
        if pa and pa["has_audio"]:
            valid_bg_audios.append((au, ra, pa))
        else:
            log(f"Peringatan: Audio BG {idx + 1} gagal diakses — dilewati.")

    video_sep_audios = {}
    for idx, (v, rv, pv) in enumerate(resolved_videos):
        man_a = (v.get("audioUrl") or "").strip()
        cand_a = normalize_cloud_url(man_a) if man_a else rv.get("auto_audio_url", "")
        if cand_a:
            pa = ffprobe_media(cand_a, rv["headers"], timeout=15)
            if pa and pa["has_audio"]:
                video_sep_audios[idx] = (cand_a, pa)

    # 5. Determine Video Copy vs Encode & Audio Copy vs Encode
    has_primary_video = len(resolved_videos) > 0
    v0 = resolved_videos[0][0] if has_primary_video else None
    v0_rect = (v0.get("rect") or {"x": 0, "y": 0, "w": 100, "h": 100}) if v0 else {}
    v0_full = bool(
        has_primary_video
        and abs(float(v0_rect.get("x", 0))) < 0.5
        and abs(float(v0_rect.get("y", 0))) < 0.5
        and abs(float(v0_rect.get("w", 100)) - 100) < 0.5
        and abs(float(v0_rect.get("h", 100)) - 100) < 0.5
        and int(v0.get("rotate", 0) or 0) % 360 == 0
        and str(v0.get("aspectMode", "lock")).lower() == "lock"
    )
    v0_color_on = bool((v0.get("visual") or {}).get("enabled", False)) if v0 else False

    can_video_copy = (
        has_primary_video
        and not universal_multi
        and bg_mode == "direct"
        and len(resolved_videos) == 1
        and len(prepared_images) == 0
        and len(solids_cfg) == 0
        and len(prepared_drawings) == 0
        and len(blurs_cfg) == 0
        and len(texts_cfg) == 0
        and v0_full
        and not v0_color_on
        and canvas.get("ratio", "source") == "source"
        and quality.get("resolution", "source") == "source"
        and quality.get("fps", "source") == "source"
        and quality.get("bitrate", "source") == "source"
        and primary_probe["vcodec"] == "h264"
    )

    v0_mix = (v0.get("audio") or {}) if v0 else {}
    v0_mix_clean = (
        has_primary_video
        and not v0_mix.get("mute", False)
        and abs(float(v0_mix.get("volume", 100)) - 100.0) < 0.5
        and int(v0_mix.get("delayMs") or 0) == 0
        and not v0_mix.get("normalize", False)
        and float(v0_mix.get("fadeIn") or 0) == 0
        and float(v0_mix.get("fadeOut") or 0) == 0
    )
    can_audio_copy = (
        has_primary_video
        and not universal_multi
        and len(resolved_videos) == 1
        and len(valid_bg_audios) == 0
        and 0 not in video_sep_audios
        and primary_probe["has_audio"]
        and primary_probe["acodec"] == "aac"
        and v0_mix_clean
        and quality.get("audioBitrate", "source") == "source"
    )

    # 6. Build FFmpeg inputs
    cmd = ["ffmpeg", "-hide_banner", "-loglevel", "warning", "-nostats", "-progress", str(progress_path)]
    input_idx = 0
    vid_in_map, sep_aud_in_map, bg_aud_in_map = {}, {}, {}
    streamlink_cmd, pipe_name = None, None

    use_ytdlp_pipe = bool(has_primary_video and primary_res.get("ytdlp_pipe_cmd"))
    use_sl_primary = (
        has_primary_video
        and not use_ytdlp_pipe
        and not disable_streamlink
        and bool(shutil.which("streamlink"))
        and primary_res["is_live"]
        and (primary_res.get("force_hls") or primary_res.get("force_dash") or ("twitch.tv/" in primary_res["url"].lower() and "/videos/" not in primary_res["url"].lower()))
        and 0 not in video_sep_audios
    )

    for idx, (v, rv, pv) in enumerate(resolved_videos):
        if idx == 0 and use_ytdlp_pipe:
            streamlink_cmd = rv["ytdlp_pipe_cmd"]
            pipe_name = "yt-dlp"
            cmd += ["-fflags", "+genpts+discardcorrupt", "-i", "pipe:0"]
        elif idx == 0 and use_sl_primary:
            sl_caps = probe_streamlink_caps()
            sl = ["streamlink", "--stdout", "--stream-segment-threads", "4", "--hls-live-edge", "2", "--ringbuffer-size", "32M", "--retry-open", "5"]
            if sl_caps.get("seg_attempts"):
                sl += ["--stream-segment-attempts", "3"]
            if sl_caps.get("seg_timeout"):
                sl += ["--stream-segment-timeout", "10"]
            h0 = rv.get("headers") or {}
            for hk, hname in [("referer", "Referer"), ("origin", "Origin"), ("userAgent", "User-Agent"), ("cookie", "Cookie")]:
                if h0.get(hk):
                    sl += ["--http-header", f"{hname}={h0[hk]}"]
            if rv.get("force_dash") and not rv.get("force_hls") and not rv["url"].lower().startswith("dash://"):
                sl_url = f"dash://{rv['url']}"
            elif rv.get("force_hls") and not rv["url"].lower().startswith("hls://"):
                sl_url = f"hls://{rv['url']}"
            else:
                sl_url = rv["url"]
            ph0 = int(v.get("preferredHeight") or 0)
            sl_qual = f"{ph0}p60,{ph0}p,best" if ph0 > 0 else "best"
            sl += [sl_url, sl_qual]
            streamlink_cmd = sl
            pipe_name = "Streamlink"
            cmd += ["-fflags", "+genpts+discardcorrupt", "-i", "pipe:0"]
        else:
            add_input_flags(cmd, rv["url"], rv["is_live"], bool(v.get("loop", True)), rv["headers"], reconnect_enabled, force_hls=rv.get("force_hls", False))
        vid_in_map[idx] = input_idx
        input_idx += 1

        if idx in video_sep_audios:
            aud_u, _ = video_sep_audios[idx]
            add_input_flags(cmd, aud_u, rv["is_live"], bool(v.get("loop", True)), rv["headers"], reconnect_enabled)
            sep_aud_in_map[idx] = input_idx
            input_idx += 1

    # Helper to compute rect pixel geometry
    def rect_px(item, def_rect):
        r = item.get("rect") or def_rect
        lx = int(round(out_w * float(r.get("x", def_rect["x"])) / 100.0))
        ly = int(round(out_h * float(r.get("y", def_rect["y"])) / 100.0))
        lw = even_int(out_w * max(2.0, float(r.get("w", def_rect["w"]))) / 100.0)
        lh = even_int(out_h * max(2.0, float(r.get("h", def_rect["h"]))) / 100.0)
        return lx, ly, lw, lh

    # Pre-render static/live images, GIFs, solids, drawings, blur masks, and underlined texts
    layer_input_map = {}
    live_image_hooks = {}   # id -> callable(new_val_or_empty)
    live_text_paths = {}    # id -> (path, callable_or_None)
    lt_map = live_texts if isinstance(live_texts, dict) else {}

    # Prepare Images / GIFs inputs
    for pi in prepared_images:
        im = pi["cfg"]
        lx, ly, lw, lh = rect_px(im, {"x": 68, "y": 6, "w": 26, "h": 16})
        pi["geom"] = (lx, ly, lw, lh)
        if pi["is_anim"]:
            if pi["anim_kind"] == "gif":
                cmd += ["-ignore_loop", "0", "-i", str(pi["raw_path"])]
                pi["anim_input_type"] = "gif"
            else:
                mov_p = WORK_DIR / f"anim_{pi['idx']}.mov"
                if convert_animated_to_alpha_mov(pi["raw_path"], mov_p):
                    cmd += ["-stream_loop", "-1", "-i", str(mov_p)]
                    pi["anim_input_type"] = "mov"
                else:
                    cmd += ["-ignore_loop", "0", "-i", str(pi["raw_path"])]
                    pi["anim_input_type"] = "gif"
            layer_input_map[("image", pi["idx"])] = input_idx
            input_idx += 1
        else:
            out_png = WORK_DIR / f"img_norm_{pi['idx']}.png"
            render_normalized_rgba_png(
                pi["raw_path"], out_png, lw, lh,
                aspect_mode=im.get("aspectMode", "lock"),
                rotate_deg=im.get("rotate", 0),
                color_cfg=im.get("visual"),
                opacity_pct=im.get("opacity", 100),
            )
            if pi["live_update"]:
                cmd += ["-re", "-f", "image2", "-loop", "1", "-framerate", "1", "-i", str(out_png)]
                def _make_img_updater(cfg_copy, dst_p, w_c, h_c, idx_c):
                    def _upd(val):
                        tmp_raw = WORK_DIR / f"img_live_raw_{idx_c}.bin"
                        ok_u = False
                        if isinstance(val, str) and val.strip():
                            if val.startswith("data:") or (not is_http_url(val) and len(val) > 64):
                                try:
                                    b64 = val.split(",", 1)[1] if "," in val[:64] else val
                                    tmp_raw.write_bytes(base64.b64decode(b64))
                                    ok_u = True
                                except Exception:
                                    ok_u = False
                            else:
                                ok_u = download_asset(val.strip(), tmp_raw, cfg_copy.get("headers"))
                        render_normalized_rgba_png(
                            tmp_raw if ok_u else None, dst_p, w_c, h_c,
                            aspect_mode=cfg_copy.get("aspectMode", "lock"),
                            rotate_deg=cfg_copy.get("rotate", 0),
                            color_cfg=cfg_copy.get("visual"),
                            opacity_pct=cfg_copy.get("opacity", 100),
                        )
                    return _upd
                live_image_hooks[pi["id"]] = _make_img_updater(im, out_png, lw, lh, pi["idx"])
            else:
                cmd += ["-i", str(out_png)]
            layer_input_map[("image", pi["idx"])] = input_idx
            input_idx += 1

    # Prepare Solid shapes inputs
    prepared_solids = []
    for idx, so in enumerate(solids_cfg):
        lx, ly, lw, lh = rect_px(so, {"x": 10, "y": 10, "w": 30, "h": 20})
        out_png = WORK_DIR / f"solid_{idx}.png"
        if render_solid_shape_png(out_png, lw, lh, so):
            cmd += ["-i", str(out_png)]
            layer_input_map[("solid", idx)] = input_idx
            input_idx += 1
            prepared_solids.append({"cfg": so, "idx": idx, "geom": (lx, ly, lw, lh)})

    # Prepare Drawing (Coretan) inputs (always 0-restart updatable)
    for pd in prepared_drawings:
        dr = pd["cfg"]
        lx, ly, lw, lh = rect_px(dr, {"x": 0, "y": 0, "w": 100, "h": 100})
        pd["geom"] = (lx, ly, lw, lh)
        out_png = WORK_DIR / f"draw_norm_{pd['idx']}.png"
        render_normalized_rgba_png(pd["raw_path"], out_png, lw, lh, aspect_mode="free", opacity_pct=dr.get("opacity", 100))
        cmd += ["-re", "-f", "image2", "-loop", "1", "-framerate", "1", "-i", str(out_png)]
        layer_input_map[("drawing", pd["idx"])] = input_idx
        input_idx += 1
        def _make_draw_updater(cfg_copy, dst_p, w_c, h_c, idx_c):
            def _upd(val):
                tmp_raw = WORK_DIR / f"draw_live_raw_{idx_c}.bin"
                ok_u = False
                if isinstance(val, str) and val.strip():
                    try:
                        b64 = val.split(",", 1)[1] if "," in val[:64] else val
                        tmp_raw.write_bytes(base64.b64decode(b64))
                        ok_u = True
                    except Exception:
                        ok_u = False
                render_normalized_rgba_png(tmp_raw if ok_u else None, dst_p, w_c, h_c, aspect_mode="free", opacity_pct=cfg_copy.get("opacity", 100))
            return _upd
        live_image_hooks[pd["id"]] = _make_draw_updater(dr, out_png, lw, lh, pd["idx"])

    # Prepare Blur masks (for circle/rounded blur shapes)
    prepared_blurs = []
    for idx, bl in enumerate(blurs_cfg):
        lx, ly, lw, lh = rect_px(bl, {"x": 30, "y": 30, "w": 30, "h": 20})
        # Strictly clip inside canvas [0..out_w, 0..out_h] so FFmpeg crop NEVER crashes!
        x0 = max(0, min(out_w - 8, lx))
        y0 = max(0, min(out_h - 8, ly))
        x1 = max(x0 + 8, min(out_w, lx + lw))
        y1 = max(y0 + 8, min(out_h, ly + lh))
        bw = even_int(x1 - x0, 8)
        bh = even_int(y1 - y0, 8)
        if x0 + bw > out_w:
            bw = even_int(out_w - x0, 8)
        if y0 + bh > out_h:
            bh = even_int(out_h - y0, 8)
        if bw < 8 or bh < 8 or x0 + bw > out_w or y0 + bh > out_h:
            continue
        shape = str(bl.get("shape", "rect")).lower()
        mask_in_idx = None
        if shape in ("circle", "rounded"):
            mp = WORK_DIR / f"blur_mask_{idx}.png"
            if render_blur_mask_png(mp, bw, bh, shape=shape):
                cmd += ["-i", str(mp)]
                mask_in_idx = input_idx
                input_idx += 1
        prepared_blurs.append({"cfg": bl, "idx": idx, "geom": (x0, y0, bw, bh), "mask_in": mask_in_idx})

    # Prepare Texts (Pillow PNG if underline=True, else native drawtext with textfile)
    prepared_texts = []
    for idx, tx in enumerate(texts_cfg):
        src_type = tx.get("sourceType", "static")
        tid = str(tx.get("id") or f"t{idx+1}")
        bx, by, bw, bh = rect_px(tx, {"x": 5, "y": 82, "w": 90, "h": 12})
        use_pil_ul = bool(tx.get("underline", False)) and (Image is not None)
        tpath = WORK_DIR / (f"text_ul_{idx}.png" if use_pil_ul else f"text_{idx}.txt")

        init_val = ""
        if src_type == "live":
            init_val = str(lt_map[tid] if tid in lt_map else (tx.get("content") or "")).lstrip("\ufeff").strip()
        elif src_type == "static":
            init_val = str(tx.get("content") or "").strip()
            if not init_val:
                continue
        elif src_type == "cloud":
            if not (tx.get("url") or "").strip():
                continue

        if use_pil_ul:
            render_w = 2560 if (tx.get("running") or str(tx.get("anim", "")).startswith("scroll_")) else bw
            render_underline_text_png(tpath, init_val, render_w, bh, tx, out_h)
            def _make_txt_png_upd(dst_p, rw, rh, cfg_c, oh_c):
                return lambda new_s: render_underline_text_png(dst_p, new_s, rw, rh, cfg_c, oh_c)
            upd_fn = _make_txt_png_upd(tpath, render_w, bh, tx, out_h)
            if src_type == "cloud":
                text_syncer.register(tx["url"].strip(), str(tpath), interval=int(tx.get("syncInterval") or 5), on_update=upd_fn)
            elif src_type == "live":
                live_text_paths[tid] = (str(tpath), upd_fn)
            cmd += ["-re", "-f", "image2", "-loop", "1", "-framerate", "1", "-i", str(tpath)]
            layer_input_map[("text_png", idx)] = input_idx
            input_idx += 1
        else:
            atomic_write_text(tpath, init_val)
            if src_type == "cloud":
                text_syncer.register(tx["url"].strip(), str(tpath), interval=int(tx.get("syncInterval") or 5))
            elif src_type == "live":
                live_text_paths[tid] = (str(tpath), None)

        prepared_texts.append({"cfg": tx, "idx": idx, "path": str(tpath), "geom": (bx, by, bw, bh), "pil_ul": use_pil_ul})

    # Add BG Audio inputs
    for idx, (au, ra, pa) in enumerate(valid_bg_audios):
        add_input_flags(cmd, ra["url"], ra["is_live"], bool(au.get("loop", True)), ra["headers"], reconnect_enabled)
        bg_aud_in_map[idx] = input_idx
        input_idx += 1

    # Collect active audio streams
    active_audio_sources = []
    for idx, (v, rv, pv) in enumerate(resolved_videos):
        m = v.get("audio") or {}
        if m.get("mute", False):
            continue
        if idx in sep_aud_in_map:
            _, pa = video_sep_audios[idx]
            active_audio_sources.append((f"{sep_aud_in_map[idx]}:a:0", m, rv["is_live"], pa.get("duration", 0.0)))
        elif pv["has_audio"]:
            active_audio_sources.append((f"{vid_in_map[idx]}:a:0", m, rv["is_live"], pv.get("duration", 0.0)))
    for idx, (au, ra, pa) in enumerate(valid_bg_audios):
        m = au.get("audio") or au
        if m.get("mute", False):
            continue
        active_audio_sources.append((f"{bg_aud_in_map[idx]}:a:0", m, ra["is_live"], pa.get("duration", 0.0)))

    base_color_idx = None
    if not can_video_copy and not has_primary_video:
        cmd += ["-re", "-f", "lavfi", "-i", f"color=c={bg_color_ff}:s={out_w}x{out_h}:r={out_fps:.2f}"]
        base_color_idx = input_idx
        input_idx += 1

    anull_idx = None
    if len(active_audio_sources) == 0:
        cmd += ["-re", "-f", "lavfi", "-i", "anullsrc=channel_layout=stereo:sample_rate=44100"]
        anull_idx = input_idx
        input_idx += 1
        can_audio_copy = False

    # 7. Assemble unified Z-Index filter_complex
    fc = []
    video_map = f"{vid_in_map[0]}:v:0" if has_primary_video else "[vout]"
    audio_map = f"{vid_in_map[0]}:a:0" if (has_primary_video and anull_idx is None) else f"{anull_idx}:a:0"

    if not can_video_copy:
        if base_color_idx is not None:
            fc.append(f"[{base_color_idx}:v]format=rgba[base0]")
        else:
            fc.append(f"color=c={bg_color_ff}:s={out_w}x{out_h}:r={out_fps:.2f}[base0]")
        cur_v = "base0"

        # Unified Z-Index stack across ALL visual layers
        stack = []
        for idx, (v, rv, pv) in enumerate(resolved_videos):
            stack.append((int(v.get("zIndex", 10 + idx)), "video", idx, v))
        for pi in prepared_images:
            stack.append((int(pi["cfg"].get("zIndex", 30 + pi["idx"])), "image", pi["idx"], pi))
        for ps in prepared_solids:
            stack.append((int(ps["cfg"].get("zIndex", 25 + ps["idx"])), "solid", ps["idx"], ps))
        for pd in prepared_drawings:
            stack.append((int(pd["cfg"].get("zIndex", 45 + pd["idx"])), "drawing", pd["idx"], pd))
        for pt in prepared_texts:
            stack.append((int(pt["cfg"].get("zIndex", 50 + pt["idx"])), "text", pt["idx"], pt))
        for pb in prepared_blurs:
            stack.append((int(pb["cfg"].get("zIndex", 40 + pb["idx"])), "blur", pb["idx"], pb))
        stack.sort(key=lambda x: x[0])

        ff_caps = probe_ffmpeg_caps()
        step = 1
        for _, kind, idx, obj in stack:
            if kind == "video":
                lx, ly, lw, lh = rect_px(obj, {"x": 0, "y": 0, "w": 100, "h": 100})
                flts = ["setpts=PTS-STARTPTS", "format=rgba"]
                flts += build_transform_filters(lw, lh, obj.get("aspectMode", "lock"), obj.get("rotate", 0), pad_color="0x00000000")
                flts += build_color_filters(obj.get("visual"))
                fc.append(f"[{vid_in_map[idx]}:v:0]{','.join(flts)}[lv{step}]")
                eof_act = "repeat" if idx > 0 else "pass"
                fc.append(f"[{cur_v}][lv{step}]overlay=x={lx}:y={ly}:eof_action={eof_act}:shortest=0[v{step}]")
                cur_v = f"v{step}"
                step += 1

            elif kind == "image":
                im = obj["cfg"]
                lx, ly, lw, lh = obj["geom"]
                in_i = layer_input_map[("image", idx)]
                x_e, y_e, en_p = build_overlay_anim_opts(lx, ly, im)
                if obj["is_anim"]:
                    spd = max(0.25, min(4.0, float(im.get("gifSpeed", 1.0) or 1.0)))
                    flts = ["format=rgba"]
                    if abs(spd - 1.0) > 0.02:
                        flts.append(f"setpts=PTS/{spd:.2f}")
                    flts += build_transform_filters(lw, lh, im.get("aspectMode", "lock"), im.get("rotate", 0), pad_color="0x00000000")
                    flts += build_color_filters(im.get("visual"))
                    op = max(0.0, min(1.0, float(im.get("opacity", 100)) / 100.0))
                    if op < 0.995:
                        flts.append(f"colorchannelmixer=aa={op:.3f}")
                    fc.append(f"[{in_i}:v]{','.join(flts)}[li{step}]")
                    fc.append(f"[{cur_v}][li{step}]overlay=x={x_e}:y={y_e}{en_p}:shortest=0[v{step}]")
                else:
                    fc.append(f"[{cur_v}][{in_i}:v]overlay=x={x_e}:y={y_e}{en_p}:eof_action=repeat:shortest=0[v{step}]")
                cur_v = f"v{step}"
                step += 1

            elif kind in ("solid", "drawing"):
                cfg_o = obj["cfg"]
                lx, ly, lw, lh = obj["geom"]
                in_i = layer_input_map[(kind, idx)]
                x_e, y_e, en_p = build_overlay_anim_opts(lx, ly, cfg_o)
                fc.append(f"[{cur_v}][{in_i}:v]overlay=x={x_e}:y={y_e}{en_p}:eof_action=repeat:shortest=0[v{step}]")
                cur_v = f"v{step}"
                step += 1

            elif kind == "blur":
                bl = obj["cfg"]
                bx, by, bw, bh = obj["geom"]
                style = str(bl.get("style", "mosaic")).lower()
                strength = max(2, min(40, int(bl.get("strength", 16) or 16)))
                fc.append(f"[{cur_v}]split=2[bgb{step}][srcb{step}]")
                safe_r = max(1, min(strength, min(bw, bh) // 4 - 1))
                if style == "mosaic":
                    fac = max(4, min(40, strength))
                    mw, mh = max(2, even_int(bw / fac, 2)), max(2, even_int(bh / fac, 2))
                    bflt = f"scale={mw}:{mh}:flags=neighbor,scale={bw}:{bh}:flags=neighbor"
                elif style == "gaussian":
                    bflt = f"gblur=sigma={min(20.0, float(strength)):.1f}"
                elif style == "average":
                    sx = max(1, min(strength, bw // 2 - 1))
                    sy = max(1, min(strength, bh // 2 - 1))
                    bflt = f"avgblur=sizeX={sx}:sizeY={sy}"
                elif style == "frosted":
                    bflt = f"boxblur={safe_r}:2:{safe_r}:2,eq=brightness=0.06:saturation=0.82"
                else:
                    bflt = f"boxblur={safe_r}:2:{safe_r}:2"

                if obj["mask_in"] is not None:
                    fc.append(f"[srcb{step}]crop={bw}:{bh}:{bx}:{by},{bflt},format=rgba[blc{step}]")
                    fc.append(f"[blc{step}][{obj['mask_in']}:v]alphamerge[blm{step}]")
                    fc.append(f"[bgb{step}][blm{step}]overlay=x={bx}:y={by}:shortest=0[v{step}]")
                else:
                    fc.append(f"[srcb{step}]crop={bw}:{bh}:{bx}:{by},{bflt}[blc{step}]")
                    fc.append(f"[bgb{step}][blc{step}]overlay=x={bx}:y={by}:shortest=0[v{step}]")
                cur_v = f"v{step}"
                step += 1

            elif kind == "text":
                tx = obj["cfg"]
                bx, by, bw, bh = obj["geom"]
                anim = str(tx.get("anim") or ("scroll_left" if tx.get("running") else "none")).lower()
                spd = max(20, int(tx.get("speed", 90) or 90))
                if obj["pil_ul"]:
                    in_i = layer_input_map[("text_png", idx)]
                    x_e, y_e, en_p = str(bx), str(by), ""
                    if anim == "scroll_left":
                        x_e = f"'W-mod(t*{spd},W+w)'"
                    elif anim == "scroll_right":
                        x_e = f"'-w+mod(t*{spd},W+w)'"
                    elif anim == "scroll_up":
                        y_e = f"'H-mod(t*{spd},H+h)'"
                    else:
                        x_e, y_e, en_p = build_overlay_anim_opts(bx, by, tx)
                    fc.append(f"[{cur_v}][{in_i}:v]overlay=x={x_e}:y={y_e}{en_p}:eof_action=repeat:shortest=0[v{step}]")
                else:
                    fsize = max(12, int(round(float(tx.get("fontSize", 32)) * (out_h / 720.0))))
                    color = (tx.get("color") or "#ffffff").strip()
                    align = (tx.get("align") or "center").strip().lower()
                    font_fp = find_font(tx.get("bold", False), tx.get("italic", False))
                    esc_path = obj["path"].replace("\\", "/").replace(":", "\\:")
                    esc_font = font_fp.replace("\\", "/").replace(":", "\\:")

                    ta_part = ""
                    if anim == "scroll_left":
                        x_expr = f"w-mod(t*{spd}\\,w+tw)"
                        y_expr = f"{by}+({bh}-th)/2"
                    elif anim == "scroll_right":
                        x_expr = f"-tw+mod(t*{spd}\\,w+tw)"
                        y_expr = f"{by}+({bh}-th)/2"
                    elif anim == "scroll_up":
                        x_expr = f"{bx}+({bw}-tw)/2"
                        y_expr = f"h-mod(t*{spd}\\,h+th)"
                    else:
                        if align == "left":
                            x_expr = str(bx)
                            ta_part = ":text_align=L" if ff_caps.get("drawtext_text_align") else ""
                        elif align == "right":
                            x_expr = f"{bx}+{bw}-tw"
                            ta_part = ":text_align=R" if ff_caps.get("drawtext_text_align") else ""
                        else:
                            x_expr = f"{bx}+({bw}-tw)/2"
                            ta_part = ":text_align=C" if ff_caps.get("drawtext_text_align") else ""
                        y_expr = f"{by}+({bh}-th)/2"

                    extra_dt = ""
                    if anim == "blink":
                        extra_dt += ":enable='lt(mod(t,1.2),0.6)'"
                    elif anim == "pulse":
                        extra_dt += ":alpha='0.35+0.65*(0.5+0.5*sin(2*PI*t/2.5))'"
                    elif anim == "float":
                        amp = max(2, min(40, int(tx.get("animAmp", 10) or 10)))
                        y_expr = f"{by}+({bh}-th)/2+{amp}*sin(2*PI*t/3)"
                    elif anim == "interval":
                        show_s = max(1, int(tx.get("animShow", 5) or 5))
                        hide_s = max(1, int(tx.get("animHide", 10) or 10))
                        extra_dt += f":enable='lt(mod(t,{show_s + hide_s}),{show_s})'"

                    box_part = ""
                    if tx.get("box", False):
                        raw_bc = (tx.get("boxColor") or "#000000").strip()
                        if "@" in raw_bc:
                            bcol = raw_bc
                        else:
                            b_op = max(0.0, min(1.0, float(tx.get("boxOpacity", 55) if tx.get("boxOpacity") is not None else 55) / 100.0))
                            bcol = f"{hex_to_ffcolor(raw_bc, '0x000000')}@{b_op:.2f}"
                        box_part = f":box=1:boxcolor={bcol}:boxborderw=8"

                    fc.append(
                        f"[{cur_v}]drawtext=fontfile={esc_font}:textfile={esc_path}:reload=1:expansion=none"
                        f":fontsize={fsize}:fontcolor={color}:x={x_expr}:y={y_expr}{ta_part}{extra_dt}"
                        f":shadowcolor=black@0.7:shadowx=2:shadowy=2{box_part}[v{step}]"
                    )
                cur_v = f"v{step}"
                step += 1

        fc.append(f"[{cur_v}]format=yuv420p[vout]")
        video_map = "[vout]"

    if not can_audio_copy:
        if anull_idx is not None:
            audio_map = f"{anull_idx}:a:0"
        elif len(active_audio_sources) == 1:
            src_ref, mix_cfg, is_l, dur = active_audio_sources[0]
            fc.append(build_audio_filter_chain(src_ref, "aout", mix_cfg, is_live=is_l, duration=dur))
            audio_map = "[aout]"
        else:
            mix_inputs = []
            for i, (src_ref, mix_cfg, is_l, dur) in enumerate(active_audio_sources):
                lbl = f"am{i}"
                fc.append(build_audio_filter_chain(src_ref, lbl, mix_cfg, is_live=is_l, duration=dur))
                mix_inputs.append(f"[{lbl}]")
            fc.append(f"{''.join(mix_inputs)}amix=inputs={len(mix_inputs)}:duration=first:dropout_transition=2:normalize=0,alimiter=limit=0.95[aout]")
            audio_map = "[aout]"

    if fc:
        cmd += ["-filter_complex", ";".join(fc)]
    cmd += ["-map", video_map, "-map", audio_map]

    # 8. Encoding parameters
    if can_video_copy:
        cmd += ["-c:v", "copy"]
    else:
        preset = quality.get("preset", "veryfast")
        if preset not in ("ultrafast", "superfast", "veryfast", "faster", "fast", "medium"):
            preset = "veryfast"
        br_pref = quality.get("bitrate", "source")
        if br_pref == "source":
            k = max(1200, min(8000, int(primary_probe["bitrate"] / 1000))) if (primary_probe and primary_probe.get("bitrate", 0) > 0) else (4500 if out_h >= 1080 else 2800)
        else:
            k = int(re.sub(r"[^0-9]", "", str(br_pref)) or "3000")
        if universal_multi:
            k = max(1500, min(6000, k))
        vbr, buf = f"{k}k", f"{k * 2}k"
        gop = max(24, int(round(out_fps * 2)))
        cmd += [
            "-c:v", "libx264", "-preset", preset, "-tune", "zerolatency",
            "-pix_fmt", "yuv420p", "-r", f"{out_fps:.2f}", "-fps_mode", "cfr",
            "-g", str(gop), "-keyint_min", str(gop), "-sc_threshold", "0",
            "-b:v", vbr, "-maxrate", vbr, "-bufsize", buf,
        ]
        if universal_multi or not has_primary_video:
            cmd += ["-minrate", vbr, "-x264-params", "nal-hrd=cbr:force-cfr=1"]

    if can_audio_copy:
        cmd += ["-c:a", "copy"]
        if len(targets) > 1 and primary_res and primary_res.get("force_hls"):
            cmd += ["-bsf:a", "aac_adtstoasc"]
    else:
        abr = quality.get("audioBitrate", "source")
        abr_val = "128k" if (universal_multi or abr == "source") else (abr if str(abr).endswith("k") else f"{abr}k")
        cmd += ["-c:a", "aac", "-b:a", abr_val, "-ar", "44100", "-ac", "2"]

    cmd += ["-max_muxing_queue_size", "4096", "-avoid_negative_ts", "make_zero"]
    if len(targets) == 1:
        cmd += ["-flvflags", "no_duration_filesize", "-f", "flv", targets[0]]
    else:
        tee_entries = [f"[f=flv:onfail=ignore]{escape_tee_url(u)}" for u in targets]
        cmd += ["-flags", "+global_header", "-tag:v", "0", "-tag:a", "0", "-f", "tee", "|".join(tee_entries)]

    mode_label = "COPY" if (can_video_copy and can_audio_copy) else ("V-COPY/A-ENC" if can_video_copy else ("UNIVERSAL" if universal_multi else "ENCODE"))
    meta = {
        "mode": mode_label,
        "resolution": f"{out_w}x{out_h}",
        "fps": out_fps,
        "targets": len(targets),
        "has_primary_video": has_primary_video,
        "is_live_primary": bool(primary_res["is_live"]) if primary_res else False,
        "primary_source_url": primary_res["source_page_url"] if primary_res else "",
        "primary_v_cfg": v0,
        "streamlink_cmd": streamlink_cmd,
        "pipe_name": pipe_name,
        "live_text_paths": live_text_paths,
        "live_image_hooks": live_image_hooks,
    }
    return cmd, meta


def check_live_source_ended(meta):
    """Safely verifies if a live source that STARTED as live has now ended (VOD / ENDLIST / 404)."""
    if not meta.get("has_primary_video") or not meta.get("is_live_primary"):
        return False
    v0 = meta.get("primary_v_cfg") or {}
    src = meta.get("primary_source_url") or v0.get("url") or ""
    if not src or not is_http_url(src):
        return False
    try:
        res = resolve_media_url(src, "auto", v0.get("headers"), header_mode=v0.get("headerMode", "auto"))
        if res.get("http_status") in (404, 410):
            return True
        if res.get("detected_live") is False and not res.get("is_live"):
            return True
    except Exception:
        pass
    return False


# ==============================================================================
# PROCESS CONTROL & PROGRESS PARSER
# ==============================================================================
def kill_cleanly(proc):
    if proc is None or proc.poll() is not None:
        return
    try:
        proc.terminate()
        try:
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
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
    sys_stats = SystemStats()
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    progress_path = WORK_DIR / "progress.txt"

    def push_st(state_name, revision, extra=None, include_log=False):
        st_hw = sys_stats.read()
        payload = {
            "state": state_name,
            "revision": revision,
            "run_id": run_id,
            "run_number": run_number,
            "server_mode": SERVER_MODE,
            "cpu_pct": st_hw["cpu_pct"],
            "ram_used_gb": st_hw["ram_used_gb"],
            "ram_total_gb": st_hw["ram_total_gb"],
            "monitor_active": gist.is_monitor_active(),
            "rate_remaining": gist.rate_remaining,
            "updated_at": now_iso(),
        }
        if extra:
            payload.update(extra)
        gist.push_status(payload, include_log=include_log)

    ck_path, ck_names = setup_cookies_file()
    if ck_path:
        log(f"Cookie aktif dari Secrets: {', '.join(ck_names)}")
    log(f"HasStudio v5.1.8 Watchdog dimulai [{SERVER_MODE.upper()} | Run #{run_number or '-'}]. Membaca Secret Gist...")

    _, current_cfg, _, _, _, _ = gist.poll_all(use_etag=False)
    current_rev = int(current_cfg.get("revision", 1))
    session_name = (current_cfg.get("sessionName") or "").strip()

    if current_cfg.get("action") == "stop":
        log("Perintah STOP sudah aktif sebelum stream dimulai. Keluar bersih.")
        push_st("stopped", current_rev, {"session_name": session_name})
        return

    push_st("starting", current_rev, {"session_name": session_name})

    wd_cfg = current_cfg.get("watchdog") or {}
    max_retries = int(wd_cfg.get("maxRetries", 5))
    retry_delay = max(2, int(wd_cfg.get("retryDelay", 5)))
    auto_stop_mode = str(wd_cfg.get("autoStopMode", "off")).lower()

    job_start = time.time()
    retries = 0
    sl_fast_fails = 0
    started_as_live = None
    rejected_revs = set()
    stop_requested = False

    def handle_sig(signum, frame):
        nonlocal stop_requested
        stop_requested = True

    signal.signal(signal.SIGTERM, handle_sig)
    signal.signal(signal.SIGINT, handle_sig)

    while not stop_requested:
        if MAX_JOB_SECONDS > 0 and (time.time() - job_start) >= MAX_JOB_SECONDS:
            log("Batas aman 5 jam 50 menit tercapai. Menghentikan siaran rapi.")
            push_st("completed_limit", current_rev, {"session_name": session_name})
            break

        text_syncer = CloudTextSyncer(github_token=gist_token)
        proc = None
        sl_proc = None
        meta = {}
        try:
            if progress_path.exists():
                progress_path.unlink()
            disable_sl = (sl_fast_fails >= 2)
            cmd, meta = prepare_and_build_ffmpeg(
                current_cfg, text_syncer, progress_path,
                disable_streamlink=disable_sl,
                live_texts=gist.live_texts,
                live_images=gist.live_images,
            )
            if started_as_live is None:
                started_as_live = bool(meta.get("has_primary_video") and meta.get("is_live_primary"))
            text_syncer.start()

            eng_tag = f"{meta.get('pipe_name') or 'Streamlink'}+FFmpeg" if meta.get("streamlink_cmd") else "FFmpeg"
            log(f"Memulai {eng_tag} [{session_name or 'Live'} | Rev {current_rev}] | Mode: {meta['mode']} | {meta['resolution']}@{meta['fps']}fps | Target: {meta['targets']} RTMP")
            push_st("live", current_rev, {
                "session_name": session_name, "mode": meta["mode"],
                "resolution": meta["resolution"], "targets": meta["targets"], "retries": retries,
            }, include_log=gist.is_monitor_active())

            if meta.get("streamlink_cmd"):
                sl_proc = subprocess.Popen(meta["streamlink_cmd"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                def drain_sl(sp):
                    for raw_ln in sp.stderr:
                        clean = sanitize_log(raw_ln.decode("utf-8", errors="replace").strip())
                        if clean:
                            log(f"[{meta.get('pipe_name') or 'Pipe'}] {clean}")
                threading.Thread(target=drain_sl, args=(sl_proc,), daemon=True).start()
                proc = subprocess.Popen(cmd, stdin=sl_proc.stdout, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
                sl_proc.stdout.close()
            else:
                proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)

            def drain_ff(p):
                for line in p.stderr:
                    clean = sanitize_log(line.strip())
                    if clean:
                        log(f"[FFmpeg] {clean}")
            threading.Thread(target=drain_ff, args=(proc,), daemon=True).start()

            stream_started_at = time.time()
            last_progress_time = time.time()
            last_frame_marker = ""
            last_gist_poll = time.time()
            last_status_push = time.time()
            last_hb_log = time.time()
            hot_swap_requested = False

            while proc.poll() is None and not stop_requested:
                time.sleep(2)
                now = time.time()

                if MAX_JOB_SECONDS > 0 and (now - job_start) >= MAX_JOB_SECONDS:
                    break
                if retries > 0 and (now - stream_started_at) > 120:
                    retries = 0

                prog = read_progress(progress_path)
                marker = f"{prog['frame']}|{prog['out_time']}"
                if marker != last_frame_marker and (prog["frame"] > 0 or prog["out_time"] not in ("00:00:00", "N/A", "00:00:00.000000")):
                    last_frame_marker = marker
                    last_progress_time = now
                elif (now - last_progress_time) >= FREEZE_THRESHOLD_SEC and (now - stream_started_at) >= FREEZE_THRESHOLD_SEC:
                    log(f"Watchdog mendeteksi stream freeze {FREEZE_THRESHOLD_SEC} dtk! Restart...")
                    kill_cleanly(proc)
                    break

                # Adaptive status push (120s default OFF; 5-15s when Live Monitor ON with 3-min Auto-OFF)
                if (now - last_hb_log) >= 60:
                    last_hb_log = now
                    log(f"[Heartbeat] fps={prog['fps']} | bitrate={prog['bitrate']} | speed={prog['speed']} | uptime={prog['out_time']}")
                mon_on = gist.is_monitor_active()
                push_iv = max(5, int(gist.monitor_cfg.get("interval", 10))) if mon_on else ROUTINE_STATUS_PUSH_SEC
                if (now - last_status_push) >= push_iv:
                    last_status_push = now
                    push_st("live", current_rev, {
                        "session_name": session_name, "mode": meta["mode"], "resolution": meta["resolution"],
                        "fps": prog["fps"], "bitrate": prog["bitrate"], "speed": prog["speed"],
                        "uptime": prog["out_time"], "retries": retries,
                    }, include_log=mon_on)

                # Shared ETag poll (>= 5s floor)
                poll_iv = 5 if (mon_on or meta.get("live_text_paths") or meta.get("live_image_hooks")) else GIST_POLL_BASE_SEC
                if (now - last_gist_poll) >= poll_iv:
                    last_gist_poll = now
                    try:
                        changed, new_cfg, texts_chg, lt_map, imgs_chg, li_map = gist.poll_all(use_etag=True)
                        if texts_chg and meta.get("live_text_paths"):
                            for tid, (tpath, upd_fn) in meta["live_text_paths"].items():
                                if tid in lt_map:
                                    clean_lt = str(lt_map[tid] or "").lstrip("\ufeff").strip()
                                    if upd_fn:
                                        upd_fn(clean_lt)
                                    else:
                                        atomic_write_text(tpath, clean_lt)
                            log("[LiveText] Teks live diperbarui instan (0-restart).")

                        if imgs_chg and meta.get("live_image_hooks"):
                            for iid, upd_fn in meta["live_image_hooks"].items():
                                if iid in li_map:
                                    upd_fn(li_map[iid])
                            log("[LiveImage/Draw] Gambar/Coretan live diperbarui instan (0-restart).")

                        if changed and new_cfg:
                            if new_cfg.get("action") == "stop":
                                log("Perintah STOP diterima dari HasStudio.")
                                stop_requested = True
                                kill_cleanly(proc)
                                break
                            new_rev = int(new_cfg.get("revision", current_rev))
                            if new_rev > current_rev and new_rev not in rejected_revs:
                                log(f"Pembaruan Studio [Rev {new_rev}] terdeteksi — menerapkan konfigurasi baru...")
                                current_cfg = new_cfg
                                current_rev = new_rev
                                wd_cfg = current_cfg.get("watchdog") or {}
                                max_retries = int(wd_cfg.get("maxRetries", 5))
                                retry_delay = max(2, int(wd_cfg.get("retryDelay", 5)))
                                auto_stop_mode = str(wd_cfg.get("autoStopMode", "off")).lower()
                                if (new_cfg.get("sessionName") or "").strip():
                                    session_name = new_cfg["sessionName"].strip()
                                retries = 0
                                sl_fast_fails = 0
                                hot_swap_requested = True
                                kill_cleanly(proc)
                                break
                    except Exception as e:
                        log(f"Info polling Gist: {e}")

            kill_cleanly(proc)
            kill_cleanly(sl_proc)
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

            # Auto-Stop Check (ONLY if enabled AND source originally started as LIVE!)
            if started_as_live and auto_stop_mode in ("instant", "standby"):
                if check_live_source_ended(meta):
                    if auto_stop_mode == "instant":
                        log("[AutoStop] Sumber live asli telah berakhir/offline. Menghentikan runner bersih.")
                        push_st("stopped", current_rev, {"session_name": session_name, "warning": "Sumber live berakhir (Auto-Stop)."})
                        break
                    else:
                        log("[AutoStop] Sumber live berakhir — masuk mode Standby 3 menit...")
                        push_st("reconnecting", current_rev, {"session_name": session_name, "warning": "Standby 3 menit menunggu sumber live kembali..."})
                        returned = False
                        for _ in range(6):
                            if stop_requested:
                                break
                            time.sleep(30)
                            try:
                                chg, ncfg, _, _, _, _ = gist.poll_all(use_etag=True)
                                if chg and ncfg and ncfg.get("action") == "stop":
                                    stop_requested = True
                                    break
                            except Exception:
                                pass
                            if not check_live_source_ended(meta):
                                returned = True
                                log("[AutoStop] Sumber live kembali aktif! Menyambung ulang...")
                                break
                        if stop_requested:
                            push_st("stopped", current_rev, {"session_name": session_name})
                            break
                        if not returned:
                            log("[AutoStop] Sumber live tetap offline setelah 3 menit. Menghentikan runner bersih.")
                            push_st("stopped", current_rev, {"session_name": session_name, "warning": "Berhenti otomatis setelah Standby 3 menit."})
                            break
                        continue

        except Exception as e:
            text_syncer.stop()
            kill_cleanly(proc)
            kill_cleanly(sl_proc)
            log(f"Error saat menyiapkan/menjalankan stream: {e}")

        retries += 1
        if max_retries > 0 and retries > max_retries:
            log(f"Batas maksimal retry ({max_retries}x) tercapai. Watchdog berhenti.")
            push_st("failed", current_rev, {"session_name": session_name, "retries": retries - 1}, include_log=True)
            sys.exit(1)

        log(f"Menyambung ulang ({retries}/{'∞' if max_retries == 0 else max_retries}) dalam {retry_delay} detik...")
        push_st("reconnecting", current_rev, {"session_name": session_name, "retries": retries})
        time.sleep(retry_delay)

    log("HasStudio v5.1.8 Watchdog selesai dengan bersih.")


if __name__ == "__main__":
    run_watchdog()
