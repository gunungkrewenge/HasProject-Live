#!/usr/bin/env python3
"""
HasStudio v5.1.8 — Server Link Diagnostic Probe (scripts/probe_link.py)
- Universal magic-bytes sniffing (#EXTM3U, <MPD, direct media, image/GIF) for extensionless proxies
- -allowed_extensions ALL -allowed_segment_extensions ALL on ffprobe/ffmpeg
- Bonus real 1-frame JPEG thumbnail capture from runner returned in res["frame"]
"""

import base64
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.parse
from pathlib import Path

import requests
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

try:
    from PIL import Image
except Exception:
    Image = None

UA_CHROME = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
COOKIES_PATH = Path("/tmp/probe_cookies.txt")
COOKIE_ENV_VARS = (
    "YT_COOKIES",
    "COOKIE_TIKTOK",
    "COOKIE_X",
    "COOKIE_KICK",
    "COOKIE_IG",
    "COOKIE_VIDIO",
    "COOKIE_STREAM",
    "COOKIE_OTHER",
)

HEADER_CANDIDATES = [
    ("pstatic.net", "https://chzzk.naver.com/", "https://chzzk.naver.com"),
    ("chzzk.naver.com", "https://chzzk.naver.com/", "https://chzzk.naver.com"),
    ("bilivideo", "https://live.bilibili.com/", "https://live.bilibili.com"),
    ("bilibili.com", "https://live.bilibili.com/", "https://live.bilibili.com"),
    ("vidio.com", "https://www.vidio.com/", "https://www.vidio.com"),
    ("vidio-com", "https://www.vidio.com/", "https://www.vidio.com"),
    ("kick.com", "https://kick.com/", "https://kick.com"),
    ("live-video.net", "https://kick.com/", "https://kick.com"),
    ("tiktok.com", "https://www.tiktok.com/", "https://www.tiktok.com"),
    ("tiktokcdn", "https://www.tiktok.com/", "https://www.tiktok.com"),
    ("x.com", "https://x.com/", "https://x.com"),
    ("twitter.com", "https://x.com/", "https://x.com"),
    ("instagram.com", "https://www.instagram.com/", "https://www.instagram.com"),
    ("facebook.com", "https://www.facebook.com/", "https://www.facebook.com"),
]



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

def log(msg: str):
    print(f"[Probe {time.strftime('%H:%M:%S')}] {msg}", flush=True)


def mask_url(url: str) -> str:
    try:
        p = urllib.parse.urlsplit(url)
        path = p.path or ""
        if len(path) > 32:
            path = path[:20] + "..." + path[-8:]
        return f"{p.scheme}://{p.netloc}{path}" + ("?<redacted>" if p.query else "")
    except Exception:
        return "<url>"


def decrypt_aes_gcm(b64_data: str, secret: str) -> dict:
    raw = base64.b64decode(b64_data.strip())
    if len(raw) < 45 or raw[0] != 1:
        raise ValueError("Payload terenkripsi tidak valid")
    salt, iv, ct = raw[1:17], raw[17:29], raw[29:]
    key = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), salt, 100000, dklen=32)
    return json.loads(AESGCM(key).decrypt(iv, ct, None).decode("utf-8"))


def encrypt_aes_gcm(obj: dict, secret: str) -> str:
    pt = json.dumps(obj, ensure_ascii=False).encode("utf-8")
    salt, iv = os.urandom(16), os.urandom(12)
    key = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), salt, 100000, dklen=32)
    ct = AESGCM(key).encrypt(iv, pt, None)
    return base64.b64encode(b"\x01" + salt + iv + ct).decode("ascii")


def gist_headers(token: str) -> dict:
    return {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "User-Agent": "HasStudio-Probe/5.1",
    }


def setup_cookies_file() -> tuple:
    dedup = {}
    active = []
    for env_name in COOKIE_ENV_VARS:
        raw = (os.environ.get(env_name) or "").strip()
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
            active.append(env_name)
    if not dedup:
        return "", []
    content = "# Netscape HTTP Cookie File\n" + "\n".join(dedup.values()) + "\n"
    COOKIES_PATH.write_text(content, encoding="utf-8")
    return str(COOKIES_PATH), active


def normalize_cloud_url(url: str) -> str:
    u = (url or "").strip()
    m = re.match(r"https?://github\.com/([^/]+)/([^/]+)/blob/(.+)", u)
    if m:
        return f"https://raw.githubusercontent.com/{m.group(1)}/{m.group(2)}/{m.group(3)}"
    m = re.search(r"docs\.google\.com/document/d/([a-zA-Z0-9_-]+)", u)
    if m:
        return f"https://docs.google.com/document/d/{m.group(1)}/export?format=txt"
    m = re.search(r"drive\.google\.com/file/d/([a-zA-Z0-9_-]+)", u)
    if m:
        return f"https://drive.google.com/uc?export=download&id={m.group(1)}"
    m = re.match(r"^(https?://(?:www\.)?dontpad\.com/.+?)/?$", u, re.IGNORECASE)
    if m:
        base = m.group(1)
        return base if base.lower().endswith(".txt") else base + ".txt"
    if "dropbox.com" in u:
        if "dl=0" in u:
            return u.replace("dl=0", "dl=1")
        if "dl=1" not in u:
            return u + ("&dl=1" if "?" in u else "?dl=1")
    return u


def guess_headers_for_url(url: str) -> dict:
    low = (url or "").lower()
    for pat, ref, orig in HEADER_CANDIDATES:
        if pat in low:
            return {"referer": ref, "origin": orig, "userAgent": UA_CHROME}
    try:
        p = urllib.parse.urlsplit(url)
        if p.scheme and p.netloc:
            origin = f"{p.scheme}://{p.netloc}"
            return {"referer": origin + "/", "origin": origin, "userAgent": UA_CHROME}
    except Exception:
        pass
    return {"userAgent": UA_CHROME}


def hdr_dict_to_http(h: dict) -> dict:
    out = {}
    if not h:
        return out
    if h.get("referer"):
        out["Referer"] = h["referer"]
    if h.get("origin"):
        out["Origin"] = h["origin"]
    if h.get("userAgent"):
        out["User-Agent"] = h["userAgent"]
    if h.get("cookie"):
        out["Cookie"] = h["cookie"]
    return out


def sniff_url_magic(url: str, hdrs: dict = None) -> dict:
    """Sniffs first 2KB + Content-Type to identify extensionless HLS/DASH/image/media proxies."""
    info = {"kind": "unknown", "is_hls": False, "is_dash": False, "is_live_hint": False, "ctype": ""}
    if not str(url).lower().startswith(("http://", "https://")):
        return info
    req_h = {"User-Agent": UA_CHROME}
    req_h.update(hdr_dict_to_http(hdrs))
    try:
        with requests.get(url, headers=req_h, timeout=10, stream=True, allow_redirects=True) as r:
            if r.status_code >= 400:
                return info
            ctype = (r.headers.get("Content-Type") or "").lower()
            info["ctype"] = ctype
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
                info["is_live_hint"] = "#EXT-X-ENDLIST" not in txt
                return info
            if head.startswith(b"<MPD") or b"<MPD" in head[:400] or "dash+xml" in ctype:
                txt = chunk.decode("utf-8", errors="ignore").lower()
                info["kind"] = "dash"
                info["is_dash"] = True
                info["is_live_hint"] = 'type="dynamic"' in txt
                return info
            if head.startswith((b"\x89PNG", b"\xff\xd8\xff", b"GIF87a", b"GIF89a", b"BM")) or (head.startswith(b"RIFF") and b"WEBP" in head[:16]) or "image/" in ctype:
                info["kind"] = "image"
                return info
            if b"<!doctype html" in head[:300].lower() or b"<html" in head[:300].lower() or "text/html" in ctype:
                info["kind"] = "html"
                return info
            if "video/" in ctype or "audio/" in ctype or "octet-stream" in ctype:
                info["kind"] = "media"
                return info
    except Exception:
        pass
    return info


def ffprobe_inspect(media_url: str, hdrs: dict = None) -> tuple:
    cmd = [
        "ffprobe", "-v", "error",
        "-allowed_extensions", "ALL",
        "-allowed_segment_extensions", "ALL",
        "-analyzeduration", "3000000",
        "-probesize", "3000000",
        "-print_format", "json",
        "-show_format", "-show_streams",
    ]
    if str(media_url).lower().startswith(("http://", "https://")):
        hh = hdr_dict_to_http(hdrs)
        if hh:
            h_str = "".join(f"{k}: {v}\r\n" for k, v in hh.items() if v)
            if h_str:
                cmd += ["-headers", h_str]
        cmd += ["-rw_timeout", "10000000"]
    cmd.append(media_url)
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=16)
        if p.returncode == 0 and p.stdout.strip():
            return True, json.loads(p.stdout), ""
        return False, {}, (p.stderr or f"exit {p.returncode}").strip()[:140]
    except subprocess.TimeoutExpired:
        return False, {}, "ffprobe timeout (16s)"
    except Exception as e:
        return False, {}, str(e)[:120]


def summarize_ffprobe(info: dict) -> dict:
    streams = info.get("streams") or []
    fmt = info.get("format") or {}
    v = next((s for s in streams if s.get("codec_type") == "video"), None)
    a = next((s for s in streams if s.get("codec_type") == "audio"), None)
    vcodec = (v.get("codec_name") if v else "") or "-"
    acodec = (a.get("codec_name") if a else "") or "-"
    width = int(v.get("width") or 0) if v else 0
    height = int(v.get("height") or 0) if v else 0
    fps_raw = (v.get("avg_frame_rate") or v.get("r_frame_rate") or "0/1") if v else "0/1"
    fps = 0.0
    try:
        num, den = fps_raw.split("/")
        if float(den) > 0:
            fps = round(float(num) / float(den), 1)
    except Exception:
        pass
    dur = 0.0
    try:
        dur = float(fmt.get("duration") or 0)
    except Exception:
        pass
    fmt_name = fmt.get("format_name") or ""
    is_live = (dur <= 0 or "hls" in fmt_name or "mpegts" in fmt_name)
    copy_ok = (vcodec.lower() in ("h264", "avc1") and acodec.lower() in ("aac", "-"))
    return {
        "vcodec": vcodec, "acodec": acodec, "width": width, "height": height,
        "fps": fps, "duration": round(dur, 1), "format": fmt_name,
        "isLive": is_live, "copyOk": copy_ok,
    }


def capture_frame_b64(media_url: str, hdrs: dict = None, use_streamlink: bool = False, is_hls: bool = False) -> str:
    """Captures 1 lightweight JPEG thumbnail (max 320px wide) from runner for Studio preview."""
    out_jpg = "/tmp/probe_thumb.jpg"
    try:
        if os.path.exists(out_jpg):
            os.remove(out_jpg)
    except Exception:
        pass
    vf = "scale='min(320,iw)':-2"
    try:
        if use_streamlink and shutil.which("streamlink"):
            sl_cmd = ["streamlink", "--stdout", "--loglevel", "error", "--stream-segment-threads", "2"]
            for k, v in hdr_dict_to_http(hdrs).items():
                if v:
                    sl_cmd += ["--http-header", f"{k}={v}"]
            target = f"hls://{media_url}" if (is_hls and not media_url.lower().startswith("hls://")) else media_url
            sl_cmd += [target, "best"]
            ff_cmd = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", "pipe:0", "-frames:v", "1", "-vf", vf, "-q:v", "7", out_jpg]
            sl = subprocess.Popen(sl_cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            ff = subprocess.Popen(ff_cmd, stdin=sl.stdout, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            sl.stdout.close()
            try:
                ff.wait(timeout=14)
            finally:
                for pr in (ff, sl):
                    try:
                        pr.terminate()
                        pr.wait(timeout=1)
                    except Exception:
                        try:
                            pr.kill()
                        except Exception:
                            pass
        else:
            cmd = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-y"]
            if ".m3u8" in str(media_url).lower():
                cmd += ["-allowed_extensions", "ALL", "-allowed_segment_extensions", "ALL"]
            if str(media_url).lower().startswith(("http://", "https://")):
                hh = hdr_dict_to_http(hdrs)
                if hh:
                    h_str = "".join(f"{k}: {v}\r\n" for k, v in hh.items() if v)
                    if h_str:
                        cmd += ["-headers", h_str]
                cmd += ["-rw_timeout", "10000000"]
            cmd += ["-i", media_url, "-frames:v", "1", "-vf", vf, "-q:v", "7", out_jpg]
            subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=14)
        if os.path.exists(out_jpg) and 0 < os.path.getsize(out_jpg) < 40000:
            raw = Path(out_jpg).read_bytes()
            return "data:image/jpeg;base64," + base64.b64encode(raw).decode("ascii")
    except Exception:
        pass
    return ""


def pull_test_ffmpeg(media_url: str, hdrs: dict, seconds: int = 5) -> dict:
    cmd = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-y"]
    if ".m3u8" in str(media_url).lower():
        cmd += ["-allowed_extensions", "ALL", "-allowed_segment_extensions", "ALL"]
    hh = hdr_dict_to_http(hdrs)
    if hh:
        h_str = "".join(f"{k}: {v}\r\n" for k, v in hh.items() if v)
        if h_str:
            cmd += ["-headers", h_str]
    cmd += ["-i", media_url, "-t", str(seconds), "-c", "copy", "-f", "null", "-"]
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=22)
        dt = max(0.1, time.monotonic() - t0)
        ok = (p.returncode == 0)
        eof_suspect = ok and (dt < 1.8)
        return {
            "ok": ok and not eof_suspect,
            "wallSec": round(dt, 2),
            "speed": round(seconds / dt, 2) if ok else 0.0,
            "eofSuspect": eof_suspect,
            "error": "" if ok else (p.stderr or f"exit {p.returncode}").strip()[:120],
        }
    except subprocess.TimeoutExpired:
        return {"ok": False, "wallSec": 22.0, "speed": 0.0, "eofSuspect": False, "error": "timeout 22s"}


def pull_test_streamlink(media_url: str, hdrs: dict, seconds: int = 5, force_hls: bool = False) -> dict:
    sl_cmd = [
        "streamlink", "--stdout", "--loglevel", "error",
        "--stream-segment-threads", "4", "--ringbuffer-size", "16M",
    ]
    for k, v in hdr_dict_to_http(hdrs).items():
        if v:
            sl_cmd += ["--http-header", f"{k}={v}"]
    is_dash_u = ".mpd" in media_url.lower()
    use_hls_prefix = force_hls or (".m3u8" in media_url.lower())
    if is_dash_u and not media_url.lower().startswith("dash://"):
        target = f"dash://{media_url}"
    elif use_hls_prefix and not media_url.lower().startswith("hls://"):
        target = f"hls://{media_url}"
    else:
        target = media_url
    sl_cmd += [target, "best"]
    ff_cmd = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", "pipe:0", "-t", str(seconds), "-c", "copy", "-f", "null", "-"]

    t0 = time.monotonic()
    sl = None
    ff = None
    try:
        sl = subprocess.Popen(sl_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        ff = subprocess.Popen(ff_cmd, stdin=sl.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        sl.stdout.close()
        _, ff_err = ff.communicate(timeout=24)
        dt = max(0.1, time.monotonic() - t0)
        ok = (ff.returncode == 0)
        eof_suspect = ok and (dt < 1.8)
        return {
            "ok": ok and not eof_suspect,
            "wallSec": round(dt, 2),
            "speed": round(seconds / dt, 2) if ok else 0.0,
            "eofSuspect": eof_suspect,
            "error": "" if ok else (ff_err or f"exit {ff.returncode}").strip()[:120],
        }
    except subprocess.TimeoutExpired:
        return {"ok": False, "wallSec": 24.0, "speed": 0.0, "eofSuspect": False, "error": "timeout 24s"}
    except Exception as e:
        return {"ok": False, "wallSec": 0.0, "speed": 0.0, "eofSuspect": False, "error": str(e)[:120]}
    finally:
        for pr in (ff, sl):
            if pr:
                try:
                    pr.terminate()
                    pr.wait(timeout=2)
                except Exception:
                    try:
                        pr.kill()
                    except Exception:
                        pass


def probe_image(url: str) -> dict:
    u = normalize_cloud_url(url)
    steps = []
    for label, hdrs, hmode in [
        ("1. HTTP Polos", {"userAgent": UA_CHROME}, "none"),
        ("2. HTTP + Referer/Origin", guess_headers_for_url(u), "auto"),
    ]:
        t0 = time.monotonic()
        try:
            r = requests.get(u, headers=hdr_dict_to_http(hdrs), timeout=14, allow_redirects=True)
            ms = int((time.monotonic() - t0) * 1000)
            if r.status_code == 200 and r.content:
                dst = "/tmp/probe_img.bin"
                Path(dst).write_bytes(r.content)
                ok, info, err = ffprobe_inspect(dst)
                meta = summarize_ffprobe(info) if ok else {}
                frame_b64 = ""
                is_anim = False
                if Image is not None:
                    try:
                        im = Image.open(io.BytesIO(r.content))
                        w, h = im.size
                        is_anim = bool(getattr(im, "is_animated", False)) or getattr(im, "n_frames", 1) > 1
                        if not ok or not meta.get("width"):
                            meta = {"width": w, "height": h, "vcodec": (im.format or "IMG").lower(), "acodec": "-", "fps": 0, "isLive": False, "copyOk": False}
                            ok = True
                        im.seek(0)
                        im_rgb = im.convert("RGB")
                        im_rgb.thumbnail((320, 180))
                        buf = io.BytesIO()
                        im_rgb.save(buf, format="JPEG", quality=60)
                        frame_b64 = "data:image/jpeg;base64," + base64.b64encode(buf.getvalue()).decode("ascii")
                    except Exception:
                        pass
                if ok and not frame_b64:
                    frame_b64 = capture_frame_b64(dst)
                if ok:
                    tag = "Animasi (GIF/WebP)" if is_anim else "Gambar"
                    steps.append({"step": label, "ok": True, "note": f"HTTP 200 ({ms}ms) • {meta['width']}x{meta['height']} ({meta['vcodec']})"})
                    return {
                        "ok": True, "status": "SIAP",
                        "summary": f"{tag} valid {meta['width']}x{meta['height']} ({meta['vcodec']}) • {label}",
                        "steps": steps, "meta": meta, "frame": frame_b64, "isAnimated": is_anim,
                        "command": f"curl -fsSL '{u}' -o asset.bin && ffprobe asset.bin",
                        "recipe": {"kind": "image", "extractor": "direct", "engine": "ffmpeg", "headerMode": hmode, "headers": {} if hmode == "none" else hdrs},
                    }
                steps.append({"step": label, "ok": False, "note": f"HTTP 200 tapi bukan gambar valid: {err}"})
            else:
                steps.append({"step": label, "ok": False, "note": f"HTTP {r.status_code} ({ms}ms)"})
        except Exception as e:
            steps.append({"step": label, "ok": False, "note": str(e)[:100]})
    return {"ok": False, "status": "GAGAL", "summary": "Gambar/GIF tidak bisa diakses atau bukan format valid dari IP server.", "steps": steps, "command": "", "recipe": None}


def probe_text(url: str) -> dict:
    u = normalize_cloud_url(url)
    steps = []
    for label, hdrs, hmode in [
        ("1. Fetch Polos", {"userAgent": UA_CHROME}, "none"),
        ("2. Fetch + Referer", guess_headers_for_url(u), "auto"),
    ]:
        t0 = time.monotonic()
        try:
            r = requests.get(u, headers=hdr_dict_to_http(hdrs), timeout=14, allow_redirects=True)
            ms = int((time.monotonic() - t0) * 1000)
            if r.status_code == 200:
                txt = (r.text or "").lstrip("\ufeff").strip()
                snippet = txt[:220] + ("..." if len(txt) > 220 else "")
                steps.append({"step": label, "ok": True, "note": f"HTTP 200 ({ms}ms) • {len(txt)} karakter"})
                return {
                    "ok": True, "status": "SIAP",
                    "summary": f"Teks Cloud terbaca ({len(txt)} karakter) • {label}",
                    "textSnippet": snippet, "steps": steps,
                    "command": f"curl -fsSL '{u}'",
                    "recipe": {"kind": "text", "extractor": "direct", "engine": "ffmpeg", "headerMode": hmode, "headers": {} if hmode == "none" else hdrs},
                }
            steps.append({"step": label, "ok": False, "note": f"HTTP {r.status_code} ({ms}ms)"})
        except Exception as e:
            steps.append({"step": label, "ok": False, "note": str(e)[:100]})
    return {"ok": False, "status": "GAGAL", "summary": "File teks Cloud gagal dibaca dari IP server.", "steps": steps, "command": "", "recipe": None}


def probe_media(url: str, kind: str = "video") -> dict:
    u = normalize_cloud_url(url)
    audio_only = (kind == "audio")
    steps = []
    ck_path, ck_names = setup_cookies_file()
    fmt = "bestaudio[ext=m4a]/bestaudio/best" if audio_only else "b[height<=1080][protocol*=m3u8]/b[protocol*=m3u8]/best[height<=1080][ext=mp4]/b"
    low = u.lower()
    winner = None

    # 0. Universal Magic-Bytes Sniff (catches extensionless HLS/DASH proxies)
    magic = sniff_url_magic(u, {})
    if magic["kind"] == "unknown":
        magic = sniff_url_magic(u, guess_headers_for_url(u))
    if magic["is_hls"]:
        steps.append({"step": "0. Deteksi Magic Bytes", "ok": True, "note": f"Manifest HLS (#EXTM3U) terdeteksi ({'LIVE' if magic['is_live_hint'] else 'VOD'})"})
    elif magic["is_dash"]:
        steps.append({"step": "0. Deteksi Magic Bytes", "ok": True, "note": f"Manifest DASH (<MPD) terdeteksi"})

    # 1. Direct ffprobe Polos
    ok, info, err = ffprobe_inspect(u, {})
    if ok and (info.get("streams") or []):
        meta = summarize_ffprobe(info)
        if magic["is_hls"] and magic["is_live_hint"]:
            meta["isLive"] = True
        steps.append({"step": "1. Direct ffprobe (Polos)", "ok": True, "note": f"{meta['vcodec']}/{meta['acodec']} {meta['width']}x{meta['height']}"})
        winner = {"media_url": u, "hdrs": {}, "headerMode": "none", "extractor": "direct", "useCookies": False, "useImpersonate": False, "ytClient": "", "meta": meta, "is_hls": magic["is_hls"] or (".m3u8" in low)}
    else:
        steps.append({"step": "1. Direct ffprobe (Polos)", "ok": False, "note": err[:90] or "Butuh ekstraktor / header"})

    # 2. Direct ffprobe + Header Fallback
    if not winner:
        cand_h = guess_headers_for_url(u)
        ok, info, err = ffprobe_inspect(u, cand_h)
        if ok and (info.get("streams") or []):
            meta = summarize_ffprobe(info)
            if magic["is_hls"] and magic["is_live_hint"]:
                meta["isLive"] = True
            steps.append({"step": "2. Direct ffprobe + Header", "ok": True, "note": f"{meta['vcodec']}/{meta['acodec']} {meta['width']}x{meta['height']}"})
            winner = {"media_url": u, "hdrs": cand_h, "headerMode": "auto", "extractor": "direct", "useCookies": False, "useImpersonate": False, "ytClient": "", "meta": meta, "is_hls": magic["is_hls"] or (".m3u8" in low)}
        else:
            steps.append({"step": "2. Direct ffprobe + Header", "ok": False, "note": err[:90]})

    # 2B. If magic confirmed HLS proxy even though ffprobe couldn't read segments directly, allow Streamlink trial!
    if not winner and magic["is_hls"]:
        cand_h = guess_headers_for_url(u)
        meta = {"vcodec": "h264", "acodec": "aac", "width": 0, "height": 0, "fps": 0, "duration": 0, "format": "hls", "isLive": magic["is_live_hint"], "copyOk": True}
        winner = {"media_url": u, "hdrs": cand_h, "headerMode": "auto", "extractor": "direct", "useCookies": False, "useImpersonate": False, "ytClient": "", "meta": meta, "is_hls": True}

    # 3-6. yt-dlp bertahap
    yt_trials = [("3. yt-dlp Polos", False, False, "")]
    if ck_path:
        yt_trials.append((f"4. yt-dlp + Cookie Secrets ({','.join(ck_names)})", True, False, ""))
    if "youtube.com" in low or "youtu.be" in low:
        yt_trials.append(("5. yt-dlp YouTube HLS (web_safari,tv)" + (" + Cookies" if ck_path else ""), bool(ck_path), False, "web_safari,tv,web"))
    yt_trials.append(("6. yt-dlp + curl_cffi (Impersonate Chrome)", bool(ck_path), True, ""))

    for label, use_ck, use_imp, yt_cli in yt_trials:
        if winner:
            break
        cmd = ["yt-dlp", "--no-warnings", "--no-playlist"] + (["--js-runtimes", "node"] if shutil.which("node") else [])
        if use_imp:
            cmd += ["--impersonate", "chrome"]
        if yt_cli:
            cmd += ["--extractor-args", f"youtube:player_client={yt_cli}"]
        if use_ck and ck_path:
            cmd += ["--cookies", ck_path]
        cmd += ["-f", fmt, "-g", u]
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=25)
            out = next((ln.strip() for ln in (p.stdout or "").splitlines() if ln.strip().startswith("http")), "")
            if p.returncode == 0 and out:
                ok_p, info_p, _ = ffprobe_inspect(out, {})
                hdrs_used, hmode = {}, "none"
                if not ok_p:
                    cand_h = guess_headers_for_url(out)
                    ok_p, info_p, _ = ffprobe_inspect(out, cand_h)
                    if ok_p:
                        hdrs_used, hmode = cand_h, "auto"
                meta = summarize_ffprobe(info_p) if ok_p else {"vcodec": "?", "acodec": "?", "width": 0, "height": 0, "fps": 0, "isLive": ".m3u8" in out.lower(), "copyOk": False}
                steps.append({"step": label, "ok": True, "note": f"Tembus! {meta['vcodec']}/{meta['acodec']} {meta['width']}x{meta['height']}"})
                winner = {"media_url": out, "hdrs": hdrs_used, "headerMode": hmode, "extractor": "yt-dlp", "useCookies": use_ck, "useImpersonate": use_imp, "ytClient": yt_cli, "meta": meta, "is_hls": ".m3u8" in out.lower()}
                # v5.1.8-yt-meta-log
                log(f"yt-dlp URL -> {mask_url(out)[:110]} | is_hls={'.m3u8' in out.lower()} | ok_ffprobe={ok_p}")

            else:
                e_msg = (p.stderr or p.stdout or f"exit {p.returncode}").strip().splitlines()[0][:100]
                steps.append({"step": label, "ok": False, "note": e_msg})
        except subprocess.TimeoutExpired:
            steps.append({"step": label, "ok": False, "note": "Timeout 25 detik"})

    if not winner:
        hint = "Link gagal diakses dari IP Server."
        if ("youtube.com" in low or "youtu.be" in low) and not ck_path:
            hint += " Secret YT_COOKIES masih kosong — unggah cookie YouTube di tab Akun."
        return {"ok": False, "status": "GAGAL", "summary": hint, "steps": steps, "command": "", "recipe": None}

    m_url, m_hdr = winner["media_url"], winner["hdrs"]
    is_hls = bool(winner.get("is_hls")) or (".m3u8" in m_url.lower()) or winner["meta"].get("isLive", False)

    ff_pull = pull_test_ffmpeg(m_url, m_hdr, 5)
    steps.append({"step": "7A. Uji Tarik 5 dtk (FFmpeg Langsung)", "ok": ff_pull["ok"], "note": f"Speed {ff_pull['speed']}x ({ff_pull['wallSec']}s)" if ff_pull["ok"] else f"Gagal/EOF: {ff_pull['error'] or 'EOF dini'}"})

    sl_pull = {"ok": False, "wallSec": 0, "speed": 0, "error": "dilewati"}
    if (is_hls or magic["is_dash"] or ".mpd" in m_url.lower()) and not audio_only:
        sl_pull = pull_test_streamlink(m_url, m_hdr, 5, force_hls=bool(winner.get("is_hls")))
        steps.append({"step": "7B. Uji Tarik 5 dtk (Streamlink -> FFmpeg)", "ok": sl_pull["ok"], "note": f"Speed {sl_pull['speed']}x ({sl_pull['wallSec']}s)" if sl_pull["ok"] else f"Gagal: {sl_pull['error']}"})

    if sl_pull["ok"]:
        best_engine, best_pull = "streamlink", sl_pull
    elif ff_pull["ok"]:
        best_engine, best_pull = "ffmpeg", ff_pull
    else:
        best_engine, best_pull = ("streamlink" if (is_hls and not audio_only) else "ffmpeg"), ff_pull

    # Bonus: Capture 1 real JPEG frame from server for Studio preview!
    frame_b64 = ""
    if not audio_only:
        frame_b64 = capture_frame_b64(m_url, m_hdr, use_streamlink=(best_engine == "streamlink"), is_hls=bool(winner.get("is_hls")))
        if frame_b64:
            steps.append({"step": "8. Ambil 1 Frame Preview", "ok": True, "note": "Frame asli berhasil diambil dari server!"})

    cmd_parts = []
    if winner["extractor"] == "yt-dlp":
        yt_c = "yt-dlp --js-runtimes node"
        if winner["useImpersonate"]:
            yt_c += " --impersonate chrome"
        if winner["ytClient"]:
            yt_c += f" --extractor-args 'youtube:player_client={winner['ytClient']}'"
        if winner["useCookies"]:
            yt_c += " --cookies /tmp/cookies.txt"
        yt_c += f" -f '{fmt}' -g '{u}'"
        cmd_parts.append(f"MEDIA_URL=$({yt_c})")
        src_ref = '"$MEDIA_URL"'
    else:
        src_ref = f"'{u}'"

    if best_engine == "streamlink":
        sl_hdr_flags = "".join(f" --http-header '{k}={v}'" for k, v in hdr_dict_to_http(m_hdr).items())
        tgt = f"hls://{src_ref}" if (winner["extractor"] == "direct" and (bool(winner.get("is_hls")) or ".m3u8" in u.lower())) else src_ref
        cmd_parts.append(f"streamlink --stdout --stream-segment-threads 4 --ringbuffer-size 32M{sl_hdr_flags} {tgt} best | ffmpeg -re -i pipe:0 -c copy -f flv '<RTMP_URL>/<STREAM_KEY>'")
    else:
        hh = hdr_dict_to_http(m_hdr)
        hs = "".join(f"{k}: {v}\\r\\n" for k, v in hh.items())
        ff_hdr_flags = f" -headers $'{hs}'" if hs else ""
        hls_ext_flag = " -allowed_extensions ALL -allowed_segment_extensions ALL" if is_hls else ""
        cmd_parts.append(f"ffmpeg -re{hls_ext_flag} -reconnect 1 -reconnect_streamed 1{ff_hdr_flags} -i {src_ref} -c copy -f flv '<RTMP_URL>/<STREAM_KEY>'")

    meta = winner["meta"]
    mode_tag = "COPY OK" if meta.get("copyOk") else "DISARANKAN ENCODE"
    eng_label = "Streamlink + FFmpeg" if best_engine == "streamlink" else "FFmpeg Langsung"
    hdr_label = "Polos (Tanpa Header)" if winner["headerMode"] == "none" else "Pakai Header Referer/Origin"
    ck_label = "Pakai Cookie Secrets" if winner["useCookies"] else "Tanpa Cookie"
    res_label = f"{meta.get('width',0)}x{meta.get('height',0)}@{meta.get('fps',0)}fps" if meta.get("width") else "Audio/Stream"

    return {
        "ok": True,
        "status": "SIAP" if best_pull["ok"] else "PERINGATAN",
        "summary": f"{'Siap Live!' if best_pull['ok'] else 'Tembus tapi tarik 5 dtk lambat'} | {eng_label} | {hdr_label} | {ck_label} | {res_label} ({mode_tag})",
        "engineLabel": eng_label,
        "headerLabel": hdr_label,
        "cookieLabel": ck_label,
        "codecLabel": f"{meta.get('vcodec','-')}/{meta.get('acodec','-')} ({mode_tag})",
        "pullSpeed": f"{best_pull['speed']}x ({best_pull['wallSec']}s)",
        "meta": meta,
        "frame": frame_b64,
        "steps": steps,
        "command": "\n".join(cmd_parts),
        "recipe": {
            "kind": kind,
            "extractor": winner["extractor"],
            "engine": best_engine,
            "headerMode": winner["headerMode"],
            "headers": m_hdr,
            "useCookies": winner["useCookies"],
            "useImpersonate": winner["useImpersonate"],
            "ytClient": winner["ytClient"],
            "mode": "live" if meta.get("isLive", True) else "vod",
            "copyOk": bool(meta.get("copyOk")),
            "forceHls": bool(winner.get("is_hls")),
        },
    }


def main():
    gist_id = (os.environ.get("GIST_ID") or "").strip()
    probe_id = (os.environ.get("PROBE_ID") or "").strip()
    token = (os.environ.get("GIST_TOKEN") or "").strip()
    secret = (os.environ.get("APP_SECRET") or "").strip()
    if not gist_id or not token or not secret:
        log("Env GIST_ID / GIST_TOKEN / APP_SECRET belum lengkap.")
        sys.exit(1)

    t0 = time.monotonic()
    r = requests.get(f"https://api.github.com/gists/{gist_id}", headers=gist_headers(token), timeout=15)
    r.raise_for_status()
    files = r.json().get("files", {})
    req = decrypt_aes_gcm(files["probe_req.enc"]["content"], secret)

    url = (req.get("url") or "").strip()
    kind = (req.get("kind") or "video").lower()
    log(f"Mulai tes v5.1.8 kind={kind} target={mask_url(url)}")

    # v5.1.8-tiktok-probe-hook
    if kind == 'video' and _hs_is_tiktok_page(url):
        _tt = resolve_tiktok_live_api(url)
        if _tt.get('ok') and _tt.get('url'):
            log(f"TikTok Direct API OK -> @{_tt['user']} via={_tt.get('source','?')} qual={_tt['quality']} proto={_tt['proto']} codec={_tt['vcodec']} cookie={_tt['used_cookie']}")
            url = _tt['url']
            req['url'] = url
        elif _tt.get('error'):
            log(f"TikTok Direct API skip -> {_tt['error']}")

    if kind == "image":
        res = probe_image(url)
    elif kind == "text":
        res = probe_text(url)
    else:
        res = probe_media(url, kind=kind)

    res["probe_id"] = probe_id or req.get("probe_id", "")
    res["elapsedSec"] = round(time.monotonic() - t0, 1)
    res["ts"] = int(time.time())

    enc = encrypt_aes_gcm(res, secret)
    pr = requests.patch(
        f"https://api.github.com/gists/{gist_id}",
        headers=gist_headers(token),
        json={"files": {"probe_res.enc": {"content": enc}}},
        timeout=15,
    )
    pr.raise_for_status()
    # v5.1.8-probe-diag
    try:
        _res_obj = locals().get('res') or locals().get('result') or {}
        for _st in (_res_obj.get('steps') or []):
            if isinstance(_st, dict) and not _st.get('ok', True):
                log(f"Detail gagal [{_st.get('name') or _st.get('step')}]: {str(_st.get('note') or _st.get('detail') or _st.get('msg') or '')[:180]}")
    except Exception:
        pass
    log(f"Tes selesai dalam {res['elapsedSec']}s -> status={res.get('status')}")


if __name__ == "__main__":
    main()
