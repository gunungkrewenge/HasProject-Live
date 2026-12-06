#!/usr/bin/env bash
set -e

HS_DIR="$HOME/.hasstudio"
BIN_DIR="$HS_DIR/bin"
VENV_DIR="$HS_DIR/venv"
FONT_DIR="$HS_DIR/fonts"
mkdir -p "$BIN_DIR" "$FONT_DIR"

export PATH="$BIN_DIR:$VENV_DIR/bin:$PATH"

# 1. Install BtbN Static FFmpeg GPL to ~/.hasstudio/bin (persists in Google Cloud Shell $HOME!)
if [ ! -x "$BIN_DIR/ffmpeg" ]; then
  echo "[HasStudio VPS] Mengunduh FFmpeg Static GPL ke $BIN_DIR ..."
  URL=$(curl -fsSL --max-time 20 "https://api.github.com/repos/BtbN/FFmpeg-Builds/releases/tags/latest" 2>/dev/null | python3 -c 'import sys, json; data=json.load(sys.stdin); cands=[a["browser_download_url"] for a in data.get("assets", []) if "linux64-gpl" in a["name"] and "shared" not in a["name"] and a["name"].endswith(".tar.xz")]; print(next((c for p in ["n9.1","n9.","n8.","master-latest"] for c in cands if p in c), ""))' 2>/dev/null || true)
  [ -z "$URL" ] && URL="https://github.com/BtbN/FFmpeg-Builds/releases/download/latest/ffmpeg-master-latest-linux64-gpl.tar.xz"
  curl -fsSL "$URL" -o /tmp/hs_ffmpeg.tar.xz
  mkdir -p /tmp/hs_ff_ext
  tar -xf /tmp/hs_ffmpeg.tar.xz -C /tmp/hs_ff_ext --strip-components=1
  mv /tmp/hs_ff_ext/bin/ffmpeg "$BIN_DIR/ffmpeg"
  mv /tmp/hs_ff_ext/bin/ffprobe "$BIN_DIR/ffprobe"
  chmod +x "$BIN_DIR/ffmpeg" "$BIN_DIR/ffprobe"
  rm -rf /tmp/hs_ffmpeg.tar.xz /tmp/hs_ff_ext
fi

# 2. Install DejaVu Fonts (Regular, Bold, Oblique, BoldOblique) locally without sudo
if [ ! -f "$FONT_DIR/DejaVuSans.ttf" ]; then
  echo "[HasStudio VPS] Menyiapkan font DejaVuSans..."
  for fn in DejaVuSans.ttf DejaVuSans-Bold.ttf DejaVuSans-Oblique.ttf DejaVuSans-BoldOblique.ttf; do
    if [ -f "/usr/share/fonts/truetype/dejavu/$fn" ]; then
      cp "/usr/share/fonts/truetype/dejavu/$fn" "$FONT_DIR/$fn"
    else
      curl -fsSL "https://github.com/dejavu-fonts/dejavu-fonts/raw/master/ttf/$fn" -o "$FONT_DIR/$fn" || true
    fi
  done
fi

# 3. Install Python dependencies (venv or --user)
if [ ! -f "$HS_DIR/.deps_v51_ok" ]; then
  echo "[HasStudio VPS] Memasang Python deps (cryptography, requests, pillow, streamlink, yt-dlp)..."
  if python3 -m venv "$VENV_DIR" 2>/dev/null; then
    "$VENV_DIR/bin/pip" install -q --upgrade pip
    "$VENV_DIR/bin/pip" install -q --upgrade cryptography requests pillow streamlink yt-dlp
  else
    python3 -m pip install --user --break-system-packages -q --upgrade cryptography requests pillow streamlink yt-dlp \
      || python3 -m pip install --user -q --upgrade cryptography requests pillow streamlink yt-dlp
  fi
  touch "$HS_DIR/.deps_v51_ok"
fi

# 4. Run watchdog.py in VPS 24/7 mode
PY_BIN="$VENV_DIR/bin/python3"
[ ! -x "$PY_BIN" ] && PY_BIN="python3"
export SERVER_MODE="vps"

if [ -f "$HS_DIR/watchdog.py" ]; then
  exec "$PY_BIN" -u "$HS_DIR/watchdog.py"
elif [ -f "./scripts/watchdog.py" ]; then
  exec "$PY_BIN" -u "./scripts/watchdog.py"
else
  echo "[!] File watchdog.py belum diunduh."
  exit 1
fi
