#!/usr/bin/env python3
"""
aloalo OS — TikTok Bridge Server (Video 9:16 + Audio Dong Bo cho M5StickC Plus)
================================================================================
- Tu dong phat hien qua UDP (port 11439) — M5StickC Plus khong can go IP!
- Stream video TikTok that 9:16 (135x240) hoac ngang (240x135) dang MJPEG + PCM 11025Hz
  qua 1 ket noi HTTP nhi phan xen ke (protocol AVM5).
- Web Remote UI tai http://<IP>:11438 de dan link TikTok bat ky, chon chu de, chuyen bai.
- Ho tro tuy chon --tunnel de mo link Cloudflare HTTPS xem tu xa qua Wi-Fi bat ky.
"""

import argparse
from collections import deque
from contextlib import contextmanager
import json
import os
import queue
import random
import re
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import cv2
import numpy as np
import requests

try:
    import yt_dlp
except Exception:
    yt_dlp = None

DEFAULT_HTTP_PORT = 11438
DISCOVERY_PORT = 11439
DISCOVERY_MAGIC = b"M5_TIKTOK_DISCOVER"
BUILD_TAG = "v5.1-POPS-KIDS-TURBO"
DEFAULT_SYNC_KEY = "m5yt-d2acfa82e501296e"
SYNC_KEY_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "remote_sync.key")
NTFY_BASE = "https://ntfy.sh"
AUDIO_RATE = 11025
PCM_CHUNK_SAMPLES = 1102  # ~100ms @ 11025Hz
PCM_CHUNK_BYTES = PCM_CHUNK_SAMPLES * 2
MAX_JPEG_BYTES = 10000    # Gioi han cung cua buffer cu tren ESP32
TURBO_MAX_JPEG_BYTES = 4800   # LAN/PC video-only: <=4.8KB vua khit triple-buffer 5KB/slot tren M5!
SMOOTH_MAX_JPEG_BYTES = 4800  # Tuong thich nguoc che do co tieng
CLOUD_MAX_JPEG_BYTES = 3800   # Cloud video-only 16fps: ~2.6-3.4KB/khung (~48KB/s), sieu muot!
_STREAM_CNT_LOCK = threading.Lock()
_ACTIVE_STREAMS = 0


@contextmanager
def _active_stream_guard():
    global _ACTIVE_STREAMS
    with _STREAM_CNT_LOCK:
        _ACTIVE_STREAMS += 1
    try:
        yield
    finally:
        with _STREAM_CNT_LOCK:
            _ACTIVE_STREAMS = max(0, _ACTIVE_STREAMS - 1)


def _has_active_streams() -> bool:
    with _STREAM_CNT_LOCK:
        return _ACTIVE_STREAMS > 0
MP4_CACHE_DIR = os.path.join(tempfile.gettempdir(), "aloalo_tiktok_cache")
AVM5_PACK_DIR = os.path.join(MP4_CACHE_DIR, "packs")
os.makedirs(MP4_CACHE_DIR, exist_ok=True)
os.makedirs(AVM5_PACK_DIR, exist_ok=True)
_CACHE_LOCK = threading.Lock()
_PACK_LOCK = threading.Lock()
_PACK_Q: queue.Queue = queue.Queue(maxsize=24)
_PACK_PENDING: set[str] = set()
_PACK_WORKER_STARTED = False
_LOG_LOCK = threading.Lock()
_LOG_RING = deque(maxlen=120)
_BOOT_TS = time.time()
_SERVER_REF = {"httpd": None, "stop_evt": None}


def log_event(msg: str):
    ts = time.strftime("%H:%M:%S")
    line = f"[{ts}] {msg}"
    with _LOG_LOCK:
        _LOG_RING.append(line)
    try:
        print(line, flush=True)
    except Exception:
        try:
            print(line.encode("ascii", "replace").decode("ascii"), flush=True)
        except Exception:
            pass


def get_recent_logs(limit: int = 80) -> list[str]:
    with _LOG_LOCK:
        items = list(_LOG_RING)
    return items[-limit:]


def detect_cloud_public_url(explicit_url: str = "") -> str:
    """Tu dong nhan dien URL HTTPS khi chay tren Hugging Face Spaces / Render / Railway / Koyeb."""
    if explicit_url and explicit_url.strip():
        u = explicit_url.strip().rstrip("/")
        return u if u.startswith("http") else f"https://{u}"
    for env_k in ("PUBLIC_URL", "RENDER_EXTERNAL_URL"):
        v = (os.environ.get(env_k) or "").strip().rstrip("/")
        if v:
            return v if v.startswith("http") else f"https://{v}"
    for host_k in ("SPACE_HOST", "RAILWAY_PUBLIC_DOMAIN", "KOYEB_PUBLIC_DOMAIN"):
        h = (os.environ.get(host_k) or "").strip().rstrip("/")
        if h:
            return h if h.startswith("http") else f"https://{h}"
    return ""

# Chan triet de ky tu nuoc ngoai (Nga, Thai, Myanmar, Han, Trung, Nhat, A Rap...)
FOREIGN_SCRIPT_RE = re.compile(
    r"[\u0400-\u04FF\u0590-\u06FF\u0900-\u097F\u0E00-\u0EFF\u1000-\u109F"
    r"\u1100-\u11FF\u1780-\u17FF\u3040-\u30FF\u4E00-\u9FFF\uAC00-\uD7AF]"
)
VIET_DIACRITIC_RE = re.compile(
    r"[àáảãạăằắẳẵặâầấẩẫậđèéẻẽẹêềếểễệìíỉĩịòóỏõọôồốổỗộơờớởỡợùúủũụưừứửữựỳýỷỹỵ]",
    re.IGNORECASE,
)
VN_HINT_WORDS = (
    "vietnam", "viet nam", "xuhuong", "xu huong", "fypvn", "tiktokvn",
    "nhacviet", "haihuoc", "saigon", "hanoi", "hcm", "lienquan", "vpop",
    "monngon", "amthuc", "reviewdoan", "thucung", "congnghe",
)

# Danh sach challenge_id TikTok Viet Nam hang ty view cho tung chu de (100% Server VN)
VN_TOPIC_CHALLENGES = {
    "trending": [
        ("1604496473403393", "xuhuong"),
        ("1632235642364930", "xuhuongtiktok"),
        ("1577435457136653", "tiktokvn"),
        ("198118", "vietnam"),
        ("1658965541920786", "fypvn"),
    ],
    "hai": [
        ("57577487", "haihuoc"),
        ("1596552433659906", "haivietnam"),
    ],
    "nhac": [
        ("22184741", "nhacviet"),
        ("1599189327859714", "nhachot"),
    ],
    "game": [
        ("1592807407865858", "lienquanmobile"),
        ("1612772083356674", "freefirevn"),
    ],
    "amthuc": [
        ("1616799766431745", "amthucvietnam"),
        ("1641304663775234", "reviewdoan"),
    ],
    "thucung": [
        ("1591489335623682", "thucung"),
        ("68612083", "meocute"),
    ],
    "congnghe": [
        ("1607911407427585", "congnghe"),
        ("1675021350903809", "reviewcongnghe"),
    ],
}

# LUT tang nhe do bao hoa mau (+10%) de man IPS M5StickC Plus tuoi va sac net hon
_CHROMA_LUT = np.clip((np.arange(256, dtype=np.float32) - 128.0) * 1.10 + 128.0, 0, 255).astype(np.uint8)
_FAST_SHARP_KERNEL = np.array(
    [[0.0, -0.45, 0.0], [-0.45, 2.8, -0.45], [0.0, -0.45, 0.0]], dtype=np.float32
)
IS_LOW_CPU = bool((os.environ.get("RENDER") or os.environ.get("LOW_CPU") or "").strip())
if IS_LOW_CPU:
    try:
        cv2.setNumThreads(1)  # Tranh OpenCV tao 4-8 thread tranh nhau 0.1 vCPU tren Render!
    except Exception:
        pass

_SF_444 = getattr(cv2, "IMWRITE_JPEG_SAMPLING_FACTOR_444", None)
_SF_422 = getattr(cv2, "IMWRITE_JPEG_SAMPLING_FACTOR_422", None)
_SF_420 = getattr(cv2, "IMWRITE_JPEG_SAMPLING_FACTOR_420", None)
_HAS_SF = hasattr(cv2, "IMWRITE_JPEG_SAMPLING_FACTOR") and (_SF_444 is not None)
_HAS_OPT = hasattr(cv2, "IMWRITE_JPEG_OPTIMIZE")

# Thang do net HD sieu muot (4:2:0 0x22): giai ma nhanh gap doi tren ESP32, giam giat lag tren mang 4G/Cloud
HD_JPEG_LADDER = [
    (_SF_420, 74, "420-Q74"),
    (_SF_420, 66, "420-Q66"),
    (_SF_420, 58, "420-Q58"),
    (_SF_420, 48, "420-Q48"),
    (_SF_420, 38, "420-Q38"),
    (_SF_420, 28, "420-Q28"),
]
CLOUD_JPEG_LADDER = [
    (_SF_420, 56, "420-Q56"),
    (_SF_420, 46, "420-Q46"),
    (_SF_420, 38, "420-Q38"),
    (_SF_420, 30, "420-Q30"),
    (_SF_420, 22, "420-Q22"),
]
LITE_JPEG_LADDER = [
    (_SF_420, 54, "420-Q54"),
    (_SF_420, 44, "420-Q44"),
    (_SF_420, 34, "420-Q34"),
    (_SF_420, 24, "420-Q24"),
]


def download_cached_mp4(item: dict) -> str:
    """Tai nhanh file MP4 ve o tam de OpenCV + ffmpeg mo trong <50ms, khong bao gio lech tieng."""
    vid_id = re.sub(r"[^a-zA-Z0-9_-]", "", str(item.get("id") or "")) or str(abs(hash(item["play"])))
    path = os.path.join(MP4_CACHE_DIR, f"{vid_id}.mp4")
    if os.path.exists(path) and os.path.getsize(path) > 32 * 1024:
        return path

    tmp_path = path + ".part"
    try:
        r = requests.get(
            item["play"],
            headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"},
            stream=True,
            timeout=(6, 12),
        )
        if r.status_code != 200:
            r.close()
            return ""
        total = 0
        with open(tmp_path, "wb") as f:
            for chunk in r.iter_content(chunk_size=65536):
                if chunk:
                    f.write(chunk)
                    total += len(chunk)
                    if total > 25 * 1024 * 1024:  # gioi han 25MB
                        break
        r.close()
        if total > 16 * 1024:
            os.replace(tmp_path, path)
            with _CACHE_LOCK:
                files = [
                    os.path.join(MP4_CACHE_DIR, fn)
                    for fn in os.listdir(MP4_CACHE_DIR)
                    if fn.endswith(".mp4")
                ]
                if len(files) > 5:
                    files.sort(key=lambda p: os.path.getmtime(p))
                    for old in files[:-5]:
                        try:
                            os.remove(old)
                        except Exception:
                            pass
            return path
    except Exception as e:
        print(f"[Cache] Loi tai MP4: {e}")
    try:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)
    except Exception:
        pass
    return ""


def _safe_vid_id(item: dict) -> str:
    return re.sub(r"[^a-zA-Z0-9_-]", "", str(item.get("id") or "")) or str(abs(hash(item["play"])))


def pack_path_for(item: dict, rot: int = 0, fps: int = 16) -> str:
    return os.path.join(AVM5_PACK_DIR, f"{_safe_vid_id(item)}_r{int(rot)}_f{int(fps)}.avm5p")


def cap_jpeg_bytes(jpg: bytes, max_bytes: int) -> bytes:
    if not jpg or len(jpg) <= max_bytes:
        return jpg
    arr = np.frombuffer(jpg, dtype=np.uint8)
    img = cv2.imdecode(arr, cv2.IMREAD_COLOR)
    if img is None:
        return b""
    for q in (32, 24, 18):
        params = [int(cv2.IMWRITE_JPEG_QUALITY), q]
        if _HAS_SF and _SF_420 is not None:
            params += [int(cv2.IMWRITE_JPEG_SAMPLING_FACTOR), int(_SF_420)]
        ok, buf = cv2.imencode(".jpg", img, params)
        if ok:
            data = buf.tobytes()
            if len(data) <= max_bytes or q == 18:
                return data
    return b""


def save_avm5_pack(path: str, fps: int, frames: list[bytes]) -> bool:
    if not frames:
        return False
    tmp = path + ".tmp"
    try:
        with open(tmp, "wb") as f:
            f.write(b"AVP1" + struct.pack("<HH", int(fps), len(frames)))
            for jpg in frames:
                if jpg and len(jpg) <= 65535:
                    f.write(struct.pack("<H", len(jpg)))
                    f.write(jpg)
        os.replace(tmp, path)
        with _CACHE_LOCK:
            files = [
                os.path.join(AVM5_PACK_DIR, fn)
                for fn in os.listdir(AVM5_PACK_DIR)
                if fn.endswith(".avm5p")
            ]
            if len(files) > 10:
                files.sort(key=lambda p: os.path.getmtime(p))
                for old in files[:-10]:
                    try:
                        os.remove(old)
                    except Exception:
                        pass
        return True
    except Exception as e:
        log_event(f"[Pack] Loi luu .avm5p: {e}")
        try:
            if os.path.exists(tmp):
                os.remove(tmp)
        except Exception:
            pass
        return False


def load_avm5_pack(path: str) -> tuple[int, list[bytes]]:
    if not path or not os.path.exists(path) or os.path.getsize(path) <= 4096:
        return 0, []
    try:
        with open(path, "rb") as f:
            data = f.read()
        if len(data) < 8 or data[:4] != b"AVP1":
            return 0, []
        fps, count = struct.unpack_from("<HH", data, 4)
        pos = 8
        frames = []
        for _ in range(count):
            if pos + 2 > len(data):
                break
            flen = struct.unpack_from("<H", data, pos)[0]
            pos += 2
            if pos + flen > len(data):
                break
            if flen > 0:
                frames.append(data[pos:pos + flen])
            pos += flen
        if len(frames) >= 6:
            try:
                os.utime(path, None)
            except Exception:
                pass
            return int(fps), frames
    except Exception as e:
        log_event(f"[Pack] Loi doc .avm5p: {e}")
    return 0, []


def _extract_jpegs_from_buf(buf: bytearray) -> list[bytes]:
    out = []
    while True:
        s = buf.find(b"\xff\xd8")
        if s < 0:
            if len(buf) > 2:
                del buf[:-1]
            break
        if s > 0:
            del buf[:s]
        e = buf.find(b"\xff\xd9", 2)
        if e < 0:
            break
        out.append(bytes(buf[:e + 2]))
        del buf[:e + 2]
    return out


def build_avm5_pack(item: dict, rot: int = 0, fps: int = 16) -> str:
    path = pack_path_for(item, rot=rot, fps=fps)
    if os.path.exists(path) and os.path.getsize(path) > 4096:
        return path

    target_w, target_h = (240, 132) if int(rot) == 1 else (134, 238)
    max_jpg = CLOUD_MAX_JPEG_BYTES if (FEED.cloud_mode or IS_LOW_CPU) else TURBO_MAX_JPEG_BYTES
    local_mp4 = download_cached_mp4(item)
    src = local_mp4 if local_mp4 else item.get("play", "")
    if not src:
        return ""

    frames: list[bytes] = []
    if FFMPEG_EXE:
        qv = "13" if (FEED.cloud_mode or IS_LOW_CPU) else "11"
        cmd = [
            FFMPEG_EXE, "-hide_banner", "-loglevel", "error", "-threads", "1",
            "-t", "20", "-i", src, "-an",
            "-vf", f"fps={int(fps)},scale={target_w}:{target_h}:force_original_aspect_ratio=increase:flags=fast_bilinear,crop={target_w}:{target_h}",
            "-pix_fmt", "yuvj420p", "-c:v", "mjpeg", "-q:v", qv,
            "-f", "image2pipe", "pipe:1",
        ]
        creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        try:
            proc = subprocess.run(cmd, capture_output=True, timeout=25, creationflags=creationflags)
            if proc.stdout:
                buf = bytearray(proc.stdout)
                for jpg in _extract_jpegs_from_buf(buf):
                    c = cap_jpeg_bytes(jpg, max_jpg)
                    if c:
                        frames.append(c)
        except Exception as e:
            log_event(f"[Pack] ffmpeg loi cho {item.get('author')}: {e}")
    else:
        cap = cv2.VideoCapture(src)
        if cap.isOpened():
            src_fps = cap.get(cv2.CAP_PROP_FPS) or 30.0
            if src_fps < 5 or src_fps > 120:
                src_fps = 30.0
            enc = AdaptiveJpegEncoder(sharp_mode=FEED.sharp_mode, max_bytes=max_jpg)
            pos = 0
            for out_i in range(int(fps) * 20):
                want_pos = int((out_i / float(fps)) * src_fps)
                while pos < want_pos:
                    if not cap.grab():
                        break
                    pos += 1
                ok, fr = cap.read()
                pos += 1
                if not ok or fr is None:
                    break
                resized = crop_and_enhance(fr, target_w, target_h, sharp_mode=False)
                jpg = enc.encode(resized)
                if jpg:
                    frames.append(jpg)
        cap.release()

    if len(frames) >= 6 and save_avm5_pack(path, fps, frames):
        avg_b = sum(len(x) for x in frames) // max(1, len(frames))
        log_event(f"[Pack OK] {item.get('author')} ({len(frames)}f @ {fps}fps, avg={avg_b}B)")
        return path
    return ""


def _pack_worker_loop():
    while True:
        item, rot, fps = _PACK_Q.get()
        key = pack_path_for(item, rot=rot, fps=fps)
        try:
            # Khong bao gio chiem 0.1 vCPU tren Render khi M5 dang xem truc tiep!
            while IS_LOW_CPU and _has_active_streams():
                time.sleep(0.4)
            if not (os.path.exists(key) and os.path.getsize(key) > 4096):
                build_avm5_pack(item, rot=rot, fps=fps)
                time.sleep(0.12)
        except Exception as e:
            log_event(f"[Pack] Worker err: {e}")
        finally:
            with _PACK_LOCK:
                _PACK_PENDING.discard(key)
            _PACK_Q.task_done()


def ensure_pack_worker():
    global _PACK_WORKER_STARTED
    with _PACK_LOCK:
        if not _PACK_WORKER_STARTED:
            _PACK_WORKER_STARTED = True
            threading.Thread(target=_pack_worker_loop, daemon=True).start()


def enqueue_pack_job(item: dict | None, rot: int = 0, fps: int = 16):
    if not item or not item.get("play"):
        return
    ensure_pack_worker()
    key = pack_path_for(item, rot=rot, fps=fps)
    if os.path.exists(key) and os.path.getsize(key) > 4096:
        return
    with _PACK_LOCK:
        if key in _PACK_PENDING:
            return
        try:
            _PACK_Q.put_nowait((dict(item), int(rot), int(fps)))
            _PACK_PENDING.add(key)
        except queue.Full:
            pass

TOPICS = [
    ("trending", "Xu hướng VN", []),
    ("hai",      "Hài hước",    ["hài", "hai", "funny", "cười", "cuoi", "meme", "troll", "bá đạo", "lầy"]),
    ("nhac",     "Nhạc Hot",    ["nhạc", "nhac", "remix", "dance", "cover", "song", "music", "trend", "beat", "hat", "hát"]),
    ("game",     "Game",        ["game", "lien quan", "liên quân", "free fire", "ff", "pubg", "minecraft", "roblox", "valorant", "esport"]),
    ("amthuc",   "Ẩm thực",     ["ăn", "an", "món", "mon", "bếp", "bep", "food", "review", "nấu", "nau", "trà", "cafe", "phở", "bánh"]),
    ("thucung",  "Thú cưng",    ["mèo", "meo", "chó", "cho", "cat", "dog", "pet", "boss", "cún", "cun", "cute", "dễ thương"]),
    ("congnghe", "Công nghệ",   ["tech", "iphone", "ai", "pc", "laptop", "m5", "esp32", "robot", "xe", "oto", "dien thoai"]),
]
TOPIC_MAP = {k: (label, kws) for k, label, kws in TOPICS}


def get_lan_ip() -> str:
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return "127.0.0.1"


def find_ffmpeg() -> str:
    exe = shutil.which("ffmpeg")
    if exe:
        return exe
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return ""


FFMPEG_EXE = find_ffmpeg()


def compact_text(text: str, max_chars: int = 88) -> str:
    if not text:
        return ""
    s = re.sub(r"\s+", " ", str(text)).strip()
    if len(s) > max_chars:
        s = s[: max_chars - 1].rstrip() + "…"
    return s


def fmt_count(n: int) -> str:
    n = int(n or 0)
    if n >= 1_000_000:
        return f"{n / 1_000_000:.1f}M"
    if n >= 1_000:
        return f"{n / 1_000:.1f}K"
    return str(n)


class FeedManager:
    def __init__(self):
        self.lock = threading.Lock()
        self.api_lock = threading.Lock()
        self.last_api_ts = 0.0
        self.topic_pools = {}    # topic -> list[item] (100% VN)
        self.topic_ts = {}       # topic -> last fetch timestamp
        self.topic_state = {}    # topic -> {"ch_idx": int, "cursor": int}
        self.custom_items = []
        self.items = []
        self.topic = "trending"
        self.sharp_mode = True   # Mac dinh BAT Sieu net HD 4:4:4!
        self.remote_seq = 0
        self.remote_cmd = ""
        self.remote_idx = 0
        self.last_m5_ts = 0.0
        self.public_url = ""
        self.edge_ip = ""
        self.cloud_mode = False
        self.sync_key = DEFAULT_SYNC_KEY
        self.http_port = DEFAULT_HTTP_PORT
        self.latest_frame_jpg = b""
        self.latest_frame_ts = 0.0
        self.now_playing = {
            "active": False,
            "author": "",
            "title": "",
            "mode": "444-Q78",
            "kb": 0.0,
            "fps": 14,
            "prog": 0,
            "ts": 0.0,
        }
        self.session = requests.Session()
        self.session.headers.update({
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"
        })

    def _rate_limit(self):
        gap = time.time() - self.last_api_ts
        if gap < 1.2:
            time.sleep(1.2 - gap)
        self.last_api_ts = time.time()

    def _parse_tikwm_item(self, it: dict, strict_vn: bool = True) -> dict | None:
        if not isinstance(it, dict) or it.get("is_ad"):
            return None
        region = str(it.get("region") or "").strip().upper()
        if strict_vn and region != "VN":
            return None

        play = it.get("play") or it.get("wmplay") or ""
        if not play or not str(play).startswith("http"):
            return None

        author_obj = it.get("author") or {}
        uid = str(author_obj.get("unique_id") or author_obj.get("nickname") or "tiktok")
        nickname = str(author_obj.get("nickname") or "")
        raw_title = str(it.get("title") or "")
        check_blob = f"{raw_title} {nickname} {uid}"
        if strict_vn and FOREIGN_SCRIPT_RE.search(check_blob):
            return None

        title = compact_text(raw_title, 88)
        vid_id = str(it.get("video_id") or it.get("id") or "")
        if not vid_id:
            return None

        low_blob = check_blob.lower()
        vn_rank = 0
        if VIET_DIACRITIC_RE.search(raw_title) or VIET_DIACRITIC_RE.search(nickname):
            vn_rank += 3
        if any(h in low_blob for h in VN_HINT_WORDS):
            vn_rank += 2
        if int(it.get("digg_count") or 0) >= 5000:
            vn_rank += 1

        return {
            "id": vid_id,
            "region": region or "VN",
            "author": ("@" + uid.lstrip("@"))[:28],
            "title": title,
            "likes": int(it.get("digg_count") or 0),
            "comments": int(it.get("comment_count") or 0),
            "dur": int(it.get("duration") or 0),
            "play": str(play),
            "music": str(it.get("music") or ""),
            "cover": str(it.get("cover") or ""),
            "_vn_rank": vn_rank,
        }

    def _fetch_challenge_vn_locked(self, challenge_id: str, cursor: int = 0, count: int = 25) -> tuple[list, int, bool]:
        self._rate_limit()
        try:
            r = self.session.get(
                f"https://www.tikwm.com/api/challenge/posts?challenge_id={challenge_id}&count={count}&cursor={cursor}",
                timeout=12,
            )
            if r.status_code == 200:
                j = r.json()
                data = j.get("data") or {}
                vids = data.get("videos") or []
                vn_items = []
                for raw in vids:
                    parsed = self._parse_tikwm_item(raw, strict_vn=True)
                    if parsed:
                        vn_items.append(parsed)
                nxt_cur = int(data.get("cursor") or (cursor + count))
                has_more = bool(data.get("hasMore"))
                return vn_items, nxt_cur, has_more
        except Exception as e:
            print(f"[Feed VN] Loi challenge {challenge_id}: {e}")
        return [], cursor + count, False

    def _fetch_feedlist_vn_locked(self, count: int = 30) -> list:
        self._rate_limit()
        vn_items = []
        try:
            r = self.session.get(
                f"https://www.tikwm.com/api/feed/list?region=VN&count={count}",
                timeout=12,
            )
            if r.status_code == 200:
                data = r.json().get("data") or []
                if isinstance(data, list):
                    for raw in data:
                        parsed = self._parse_tikwm_item(raw, strict_vn=True)
                        if parsed:
                            vn_items.append(parsed)
        except Exception as e:
            print(f"[Feed VN] Loi feed/list VN: {e}")
        return vn_items

    def _fetch_topic_vn(self, topic: str, force: bool = False, more: bool = False):
        if topic not in TOPIC_MAP:
            topic = "trending"
        cur_pool = self.topic_pools.get(topic) or []
        cur_ts = self.topic_ts.get(topic, 0.0)
        if not more and not force and cur_pool and (time.time() - cur_ts < 180.0):
            return

        with self.api_lock:
            cur_pool = self.topic_pools.get(topic) or []
            cur_ts = self.topic_ts.get(topic, 0.0)
            if not more and cur_pool and (time.time() - cur_ts < (5.0 if force else 180.0)):
                return

            ch_list = VN_TOPIC_CHALLENGES.get(topic) or VN_TOPIC_CHALLENGES["trending"]
            st = self.topic_state.setdefault(topic, {"ch_idx": 0, "cursor": 0})

            if force and not more and cur_pool:
                # Bam lam moi -> xoay sang hashtag VN tiep theo de xem video VN moi tinh!
                st["ch_idx"] = (st["ch_idx"] + 1) % len(ch_list)
                st["cursor"] = 0

            existing = list(cur_pool) if more else []
            seen = {it["id"] for it in existing}
            collected = []
            target_new = 8 if more else 12
            max_calls = 2 if more else 3

            for _ in range(max_calls):
                if len(collected) >= target_new:
                    break
                cid, cname = ch_list[st["ch_idx"] % len(ch_list)]
                batch, nxt_cur, has_more = self._fetch_challenge_vn_locked(cid, cursor=st["cursor"], count=25)
                added_here = 0
                for it in batch:
                    if it["id"] not in seen:
                        seen.add(it["id"])
                        collected.append(it)
                        added_here += 1
                if has_more and added_here > 0:
                    st["cursor"] = nxt_cur
                else:
                    st["ch_idx"] = (st["ch_idx"] + 1) % len(ch_list)
                    st["cursor"] = 0

            # Neu challenge van it video VN -> bo sung tu feed/list?region=VN (van loc cung 100% VN!)
            if len(collected) < 4:
                for it in self._fetch_feedlist_vn_locked(count=30):
                    if it["id"] not in seen:
                        seen.add(it["id"])
                        collected.append(it)

            if collected:
                # Uu tien video co dau tieng Viet / hashtag VN ro rang len dau, giu su da dang
                collected.sort(key=lambda x: (x.get("_vn_rank", 0), x.get("likes", 0)), reverse=True)
                # Xao tron nhe top 8 de moi lan mo khong lap y het 1 video
                if not more and len(collected) >= 6:
                    head = collected[:6]
                    random.shuffle(head)
                    collected = head + collected[6:]

                merged = (existing + collected)[-60:]
                self.topic_pools[topic] = merged
                self.topic_ts[topic] = time.time()
                log_event(
                    f"[Feed VN 100%] chu de={topic}: +{len(collected)} video VN thuan "
                    f"(tong={len(merged)}, 0 video nuoc ngoai)"
                )
            elif not existing:
                log_event(f"[Feed VN 100%] Canh bao: chua lay duoc video VN cho chu de={topic}")

    def _build_topic_list(self, topic: str, query: str = "", force: bool = False, more: bool = False):
        if topic not in TOPIC_MAP:
            topic = "trending"
        self._fetch_topic_vn(topic, force=force, more=more)

        pool = list(self.custom_items) + list(self.topic_pools.get(topic) or [])
        q_low = (query or "").strip().lower()
        if q_low:
            tokens = [t for t in q_low.split() if t]
            matched = [
                it for it in pool
                if any(tok in (it["title"] + " " + it["author"]).lower() for tok in tokens)
            ]
            selected = matched if matched else pool
        else:
            selected = pool

        with self.lock:
            self.topic = topic
            self.items = selected[:45]

    def get_feed(self, topic: str = "", query: str = "", force: bool = False, more: bool = False) -> dict:
        target_topic = topic or self.topic or "trending"
        need_build = more or force or (target_topic != self.topic) or bool(query) or (not self.items)
        if need_build:
            self._build_topic_list(target_topic, query, force=force, more=more)

        with self.lock:
            public_items = []
            first_three = [dict(it) for it in self.items[:3]]
            for idx, it in enumerate(self.items):
                public_items.append({
                    "idx": idx,
                    "id": it["id"],
                    "region": it.get("region", "VN"),
                    "author": it["author"],
                    "title": it["title"],
                    "likes": it["likes"],
                    "comments": it["comments"],
                    "dur": it["dur"],
                })
        for it in first_three:
            enqueue_pack_job(it, rot=0, fps=16)
        with self.lock:
            return {
                "ok": True,
                "region": "VN",
                "sharp": self.sharp_mode,
                "topic": self.topic,
                "topicLabel": TOPIC_MAP.get(self.topic, ("Xu hướng VN", []))[0],
                "audio": bool(FFMPEG_EXE),
                "seq": self.remote_seq,
                "items": public_items,
            }

    def get_item(self, idx: int) -> dict | None:
        with self.lock:
            if not self.items:
                return None
            idx = max(0, min(len(self.items) - 1, int(idx)))
            return dict(self.items[idx])

    def resolve_url_and_enqueue(self, url: str) -> tuple[bool, str, dict | None]:
        url = (url or "").strip()
        if not url.startswith("http"):
            return False, "Link khong hop le (phai bat dau bang http/https)", None

        parsed = None
        # 1. Uu tien TikWM API (nhanh nhat cho TikTok)
        if "tiktok.com" in url.lower():
            try:
                with self.api_lock:
                    self._rate_limit()
                    r = self.session.get(
                        "https://www.tikwm.com/api/?url=" + urllib.parse.quote(url, safe=""),
                        timeout=12,
                    )
                if r.status_code == 200:
                    data = r.json().get("data")
                    if isinstance(data, dict):
                        parsed = self._parse_tikwm_item(data, strict_vn=False)
            except Exception as e:
                print(f"[Resolve] TikWM err: {e}")

        # 2. Fallback yt-dlp cho moi link video ngan khac
        if not parsed and yt_dlp is not None:
            try:
                opts = {
                    "quiet": True,
                    "no_warnings": True,
                    "noplaylist": True,
                    "format": "mp4/best[ext=mp4]/best",
                }
                with yt_dlp.YoutubeDL(opts) as ydl:
                    info = ydl.extract_info(url, download=False)
                if info and info.get("url"):
                    parsed = {
                        "id": str(info.get("id") or int(time.time())),
                        "author": ("@" + str(info.get("uploader") or info.get("channel") or "video").replace(" ", ""))[:28],
                        "title": compact_text(info.get("title") or "Video TikTok", 88),
                        "likes": int(info.get("like_count") or 0),
                        "comments": int(info.get("comment_count") or 0),
                        "dur": int(info.get("duration") or 0),
                        "play": str(info["url"]),
                        "music": "",
                        "cover": str(info.get("thumbnail") or ""),
                    }
            except Exception as e:
                print(f"[Resolve] yt-dlp err: {e}")

        if not parsed:
            return False, "Khong lay duoc luong video tu link nay", None

        with self.lock:
            self.custom_items = [parsed] + [c for c in self.custom_items if c["id"] != parsed["id"]][:4]
            self.items = [parsed] + [it for it in self.items if it["id"] != parsed["id"]][:19]
            self.remote_seq += 1
            self.remote_cmd = "jump"
            self.remote_idx = 0
        print(f"[Remote] Da them video: {parsed['author']} - {parsed['title']}")
        return True, "Da gui video len man hinh M5StickC Plus!", parsed

    def set_remote_cmd(self, cmd: str, idx: int = 0):
        with self.lock:
            self.remote_seq += 1
            self.remote_cmd = cmd
            self.remote_idx = int(idx)

    def get_remote_status(self) -> dict:
        now = time.time()
        with self.lock:
            np_info = dict(self.now_playing)
            np_age = now - float(np_info.get("ts") or 0.0)
            np_info["active"] = bool(np_info.get("active") and np_age < 6.0)
            np_info["hasPreview"] = bool(self.latest_frame_jpg and (now - self.latest_frame_ts) < 20.0)
            return {
                "seq": self.remote_seq,
                "cmd": self.remote_cmd,
                "idx": self.remote_idx,
                "topic": self.topic,
                "region": "VN",
                "sharp": self.sharp_mode,
                "audio": bool(FFMPEG_EXE),
                "cloudMode": self.cloud_mode,
                "syncKey": self.sync_key,
                "m5Online": (now - self.last_m5_ts) < 25.0,
                "publicUrl": self.public_url,
                "lanUrl": "" if self.cloud_mode else f"http://{get_lan_ip()}:{self.http_port}",
                "nowPlaying": np_info,
                "uptimeSec": int(now - _BOOT_TS),
                "version": "3.0-WEB-CLOUD-VN-HD",
            }

    def update_preview(self, jpg_bytes: bytes, author: str, title: str,
                       mode_tag: str, fps: int, prog_pm: int):
        now = time.time()
        with self.lock:
            self.latest_frame_jpg = jpg_bytes
            self.latest_frame_ts = now
            self.last_m5_ts = now
            self.now_playing = {
                "active": True,
                "author": author,
                "title": title,
                "mode": mode_tag,
                "kb": round(len(jpg_bytes) / 1024.0, 1),
                "fps": int(fps),
                "prog": int(prog_pm),
                "ts": now,
            }

    def clear_now_playing(self):
        with self.lock:
            self.now_playing["active"] = False

    def set_sharp_mode(self, on: bool):
        with self.lock:
            self.sharp_mode = bool(on)
        log_event(f"[Video] Che do do net: {'HD SIEU MUOT (4:2:0)' if self.sharp_mode else 'TIEU CHUAN NHE (4:2:0)'}")

    def mark_m5_seen(self):
        with self.lock:
            self.last_m5_ts = time.time()


FEED = FeedManager()

# =============================================================================
# YouTube / POPS Kids Doraemon Engine (100% POPS Kids cho Doraemon!)
# =============================================================================
POPS_KIDS_CHANNEL_ID = "UC5ezaYrzZpyItPSRG27MLpg"
POPS_KIDS_SEED_EPISODES = [
    ("bCJnc_6rQ64", "[S14] Doraemon - Tập 692: Hồ câu tìm đồ thất lạc và cần câu", 1364),
    ("LOJ1vs2oy_o", "[S13] Doraemon - Tập 668: Khóa Kéo Thần Kỳ [Bản Lồng Tiếng]", 1005),
    ("cf21W-C33MA", "[S12] Doraemon - Tập 586: Paopao Đi Lạc [Bản Lồng Tiếng]", 1199),
    ("yZSwBQM2WYo", "[S14] Doraemon - Tập 691: Khí Rắn-Lỏng-Khí [Lồng Tiếng]", 1469),
    ("fdvjUzPjEbA", "[S14] Doraemon - Tập 690: Bữa tối âm nhạc của Jaian", 1469),
    ("bxL-ue5gAM8", "[S14] Doraemon - Tập 689: Ruộng lúa trên chiếu Tatami", 1405),
    ("jQO-IhurFR8", "[S13] Doraemon - Tập 644: Dõi Theo Doraemon [Lồng Tiếng]", 1469),
    ("f1gvrk7zW7E", "Doraemon [S3] Tuyển Tập 58 - Bản Lồng Tiếng", 2681),
    ("bvb9SVkmYJk", "Series Ăn Cơm Cùng Doraemon #232 - POPS Kids", 3984),
    ("0HiUbfY3Q1A", "Series Ăn Cơm Cùng Doraemon #229 - POPS Kids", 3799),
]

YT_TOPICS = [
    (
        "doraemon",
        "Doraemon • POPS Kids",
        [],  # Chi lay 100% tu kenh chinh chu POPS Kids tren YouTube!
        ("doraemon", "doremon", "đôrêmon", "đô rê mon", "nobita", "mèo ú"),
        ["POPS Kids Doraemon tập lồng tiếng"],
        False,
    ),
    (
        "doraemon_movie",
        "Doraemon Dài • POPS Kids",
        [],  # Chi lay 100% tu kenh chinh chu POPS Kids tren YouTube!
        ("doraemon", "doremon", "đôrêmon", "đô rê mon", "nobita", "mèo ú"),
        ["POPS Kids Doraemon tuyển tập dài"],
        True,
    ),
    (
        "conan",
        "Thám Tử Conan",
        ["tham tu lung danh conan", "conan tieng viet", "hoat hinh conan"],
        ("conan",),
        ["thám tử lừng danh conan tiếng việt"],
        False,
    ),
    (
        "shin",
        "Shin Cậu Bé Bút Chì",
        ["shin cau be but chi", "cu shin tieng viet"],
        ("shin", "bút chì", "but chi"),
        ["shin cậu bé bút chì tiếng việt"],
        False,
    ),
    (
        "hoathinh",
        "Hoạt Hình Vui",
        ["larva hoat hinh", "tom and jerry", "oggy hoat hinh", "upin ipin tieng viet"],
        ("larva", "tom", "jerry", "oggy", "upin", "ipin", "hoạt hình", "hoat hinh", "doremon"),
        ["hoạt hình vui nhộn tiếng việt"],
        False,
    ),
    (
        "hai_yt",
        "Hài • Giải Trí VN",
        ["hai tran thanh", "hai truong giang", "hai hoai linh"],
        ("hài", "hai", "trấn thành", "trường giang", "hoài linh"),
        ["hài kịch việt nam hay nhất"],
        False,
    ),
    (
        "nhac_yt",
        "MV Nhạc Việt",
        ["vpop mv", "nhac tre remix", "son tung mtp"],
        ("mv", "nhạc", "nhac", "remix", "sơn tùng", "official", "vpop"),
        ["mv nhạc trẻ việt nam hot"],
        False,
    ),
]
YT_TOPIC_MAP = {row[0]: row for row in YT_TOPICS}


class YouTubeFeedManager:
    def __init__(self):
        self.lock = threading.Lock()
        self.api_lock = threading.Lock()
        self.topic = "doraemon"
        self.topic_pools: dict[str, list[dict]] = {}
        self.topic_ts: dict[str, float] = {}
        self.topic_pages: dict[str, int] = {}
        self.custom_items: list[dict] = []
        self.items: list[dict] = []
        self.dead_ids: set[str] = set()
        self.last_resolve_err: str = ""
        self._media_cache: dict[tuple[str, bool], tuple[str, str, str, float]] = {}
        self.remote_seq = 0
        self.remote_cmd = ""
        self.remote_idx = 0
        self.last_m5_ts = 0.0
        self.latest_frame_jpg = b""
        self.latest_frame_ts = 0.0
        self.now_playing = {
            "active": False,
            "author": "",
            "title": "",
            "mode": "16:9",
            "kb": 0.0,
            "fps": 15,
            "prog": 0,
            "ts": 0.0,
        }
        self.session = requests.Session()
        self.session.headers.update({
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"
        })

    def _seed_pops_kids_items(self) -> list[dict]:
        out = []
        for vid, title, dur in POPS_KIDS_SEED_EPISODES:
            if f"yt_{vid}" in self.dead_ids:
                continue
            out.append({
                "id": f"yt_{vid}",
                "video_id": vid,
                "src": "yt",
                "region": "VN",
                "author": "POPS Kids",
                "title": compact_text(title, 88),
                "likes": 25000,
                "comments": 950,
                "dur": int(dur),
                "page_url": f"https://www.youtube.com/watch?v={vid}",
            })
        return out

    def _is_pops_kids_entry(self, entry: dict) -> bool:
        ch_id = str(entry.get("channel_id") or entry.get("uploader_id") or "").strip()
        ch_name = str(entry.get("channel") or entry.get("uploader") or "").strip().lower()
        return (
            ch_id == POPS_KIDS_CHANNEL_ID
            or "pops kids" in ch_name
            or "popskids" in ch_id.lower()
        )

    def _fetch_pops_kids_doraemon(self, prefer_long: bool = False, more: bool = False) -> list[dict]:
        found = []
        seen = set()
        if yt_dlp is not None:
            opts_ch = {
                "quiet": True,
                "no_warnings": True,
                "extract_flat": True,
                "skip_download": True,
                "playlistend": 60,
                "socket_timeout": 10,
            }
            kws = ("doraemon", "doremon", "đôrêmon", "đô rê mon", "nobita", "mèo ú")

            def _accept_entry(e: dict, from_channel_page: bool = False):
                vid = str(e.get("id") or "").strip()
                if not vid or len(vid) != 11 or f"yt_{vid}" in self.dead_ids or vid in seen:
                    return
                if not from_channel_page and not self._is_pops_kids_entry(e):
                    return
                title = compact_text(e.get("title") or "", 88)
                tl = title.lower()
                if not title or not any(k in tl for k in kws):
                    return
                dur = int(e.get("duration") or 0)
                if dur < 180:
                    return  # Loai Shorts & livestream 24/7 (khong co duration)
                seen.add(vid)
                found.append({
                    "id": f"yt_{vid}",
                    "video_id": vid,
                    "src": "yt",
                    "region": "VN",
                    "author": "POPS Kids",
                    "title": title,
                    "likes": max(500, int((e.get("view_count") or 12000) // 25)),
                    "comments": max(30, int((e.get("view_count") or 12000) // 250)),
                    "dur": dur,
                    "page_url": f"https://www.youtube.com/watch?v={vid}",
                })

            try:
                with yt_dlp.YoutubeDL(opts_ch) as ydl:
                    ch_info = ydl.extract_info("https://www.youtube.com/@POPSKids/videos", download=False) or {}
                    for e in (ch_info.get("entries") or []):
                        if isinstance(e, dict):
                            _accept_entry(e, from_channel_page=True)
            except Exception as e:
                log_event(f"[POPS Kids] Loi quet @POPSKids/videos: {str(e)[:80]}")

            try:
                q_str = "ytsearch25:POPS Kids Doraemon tuyển tập" if (prefer_long or more) else "ytsearch25:POPS Kids Doraemon tập lồng tiếng"
                with yt_dlp.YoutubeDL({**opts_ch, "playlistend": 25}) as ydl:
                    s_info = ydl.extract_info(q_str, download=False) or {}
                    for e in (s_info.get("entries") or []):
                        if isinstance(e, dict):
                            _accept_entry(e, from_channel_page=False)
            except Exception as e:
                log_event(f"[POPS Kids] Loi ytsearch: {str(e)[:80]}")

        # Bo sung seed chinh chu POPS Kids de luon san sang ngay lap tuc
        for it in self._seed_pops_kids_items():
            if it["video_id"] not in seen:
                seen.add(it["video_id"])
                found.append(it)

        if prefer_long:
            found.sort(key=lambda x: (1 if x["dur"] >= 2400 else 0, x["dur"]), reverse=True)
        else:
            found.sort(key=lambda x: (1 if (600 <= x["dur"] <= 3600) else 0, 1 if "tập" in x["title"].lower() else 0), reverse=True)
        return found

    def _search_dailymotion(self, queries: list[str], kws: tuple[str, ...],
                            min_dur: int = 90, prefer_long: bool = False,
                            page: int = 1) -> list[dict]:
        found = []
        seen = set()
        for q in queries:
            try:
                u = (
                    "https://api.dailymotion.com/videos?search="
                    + urllib.parse.quote(q)
                    + "&sort=relevance&fields=id,title,duration,owner.screenname,views_total"
                    + f"&limit=20&longer_than=2&page={max(1, int(page))}"
                )
                r = self.session.get(u, timeout=8)
                if r.status_code != 200:
                    continue
                lst = (r.json().get("list") or [])
                for raw in lst:
                    dm_id = str(raw.get("id") or "").strip()
                    if not dm_id or f"dm_{dm_id}" in self.dead_ids or dm_id in seen:
                        continue
                    title = compact_text(raw.get("title") or "", 88)
                    if not title:
                        continue
                    dur = int(raw.get("duration") or 0)
                    if dur < min_dur:
                        continue
                    tl = title.lower()
                    if kws and not any(w in tl for w in kws):
                        continue
                    if FOREIGN_SCRIPT_RE.search(title) and not VIET_DIACRITIC_RE.search(title):
                        continue
                    seen.add(dm_id)
                    owner = str(raw.get("owner.screenname") or "YouTube VN").strip()
                    views = int(raw.get("views_total") or 0)
                    found.append({
                        "id": f"dm_{dm_id}",
                        "video_id": dm_id,
                        "src": "dm",
                        "region": "VN",
                        "author": ("@" + owner.replace(" ", ""))[:26] if owner else "Doraemon VN",
                        "title": title,
                        "likes": max(120, views // 15),
                        "comments": max(12, views // 140),
                        "dur": dur,
                        "page_url": f"https://www.dailymotion.com/video/{dm_id}",
                    })
                if len(found) >= 14:
                    break
            except Exception as e:
                log_event(f"[YT-DM] Loi search '{q}': {e}")
        if prefer_long:
            found.sort(key=lambda x: (1 if x["dur"] >= 600 else 0, x["dur"]), reverse=True)
        else:
            # Uu tien ban co dau tieng Viet hoac do dai tap hoat hinh (3-30 phut)
            found.sort(
                key=lambda x: (
                    1 if VIET_DIACRITIC_RE.search(x["title"]) else 0,
                    1 if (180 <= x["dur"] <= 1900) else 0,
                    x["likes"],
                ),
                reverse=True,
            )
        return found

    def _search_youtube_flat(self, queries: list[str], kws: tuple[str, ...]) -> list[dict]:
        if yt_dlp is None:
            return []
        found = []
        seen = set()
        opts = {
            "quiet": True,
            "no_warnings": True,
            "extract_flat": True,
            "skip_download": True,
            "socket_timeout": 8,
        }
        try:
            with yt_dlp.YoutubeDL(opts) as ydl:
                for q in queries[:1]:
                    info = ydl.extract_info(f"ytsearch8:{q}", download=False) or {}
                    for e in (info.get("entries") or []):
                        vid = str(e.get("id") or "").strip()
                        if not vid or f"yt_{vid}" in self.dead_ids or vid in seen:
                            continue
                        title = compact_text(e.get("title") or "", 88)
                        if not title:
                            continue
                        dur = int(e.get("duration") or 0)
                        if dur <= 0:
                            continue  # bo qua livestream 24/7 (khong co duration)
                        seen.add(vid)
                        ch = str(e.get("channel") or e.get("uploader") or "YouTube").strip()
                        found.append({
                            "id": f"yt_{vid}",
                            "video_id": vid,
                            "src": "yt",
                            "region": "VN",
                            "author": ("@" + ch.replace(" ", ""))[:26],
                            "title": title,
                            "likes": max(250, int((e.get("view_count") or 1000) // 25)),
                            "comments": max(20, int((e.get("view_count") or 1000) // 250)),
                            "dur": dur,
                            "page_url": f"https://www.youtube.com/watch?v={vid}",
                        })
        except Exception as e:
            log_event(f"[YT] ytsearch loi: {str(e)[:90]}")
        return found

    def _fetch_topic(self, topic: str, force: bool = False, more: bool = False):
        if topic not in YT_TOPIC_MAP:
            topic = "doraemon"
        cur_pool = self.topic_pools.get(topic) or []
        cur_ts = self.topic_ts.get(topic, 0.0)
        if not more and not force and cur_pool and (time.time() - cur_ts < 300.0):
            return

        with self.api_lock:
            cur_pool = self.topic_pools.get(topic) or []
            cur_ts = self.topic_ts.get(topic, 0.0)
            if not more and cur_pool and (time.time() - cur_ts < (5.0 if force else 300.0)):
                return

            _, label, dm_qs, kws, yt_qs, prefer_long = YT_TOPIC_MAP[topic]
            if topic in ("doraemon", "doraemon_movie"):
                pk_items = self._fetch_pops_kids_doraemon(prefer_long=prefer_long, more=more)
                existing = list(cur_pool) if more else []
                seen = {it["id"] for it in existing}
                merged = list(existing)
                for it in pk_items:
                    if it["id"] not in seen and it["id"] not in self.dead_ids:
                        seen.add(it["id"])
                        merged.append(it)
                if merged:
                    self.topic_pools[topic] = merged[:40]
                    self.topic_ts[topic] = time.time()
                    log_event(f"[POPS Kids] chu de={topic} ({label}): tong={len(self.topic_pools[topic])} tap 100% POPS Kids")
                return

            page = self.topic_pages.get(topic, 1)
            if more:
                page += 1
            elif force and cur_pool:
                page = 1 if page >= 3 else page + 1
            self.topic_pages[topic] = page

            dm_items = self._search_dailymotion(dm_qs, kws, min_dur=90, prefer_long=prefer_long, page=page)
            yt_items = [] if more else self._search_youtube_flat(yt_qs, kws)

            existing = list(cur_pool) if more else []
            seen = {it["id"] for it in existing}
            merged = list(existing)
            for it in dm_items + yt_items:
                if it["id"] not in seen and it["id"] not in self.dead_ids:
                    seen.add(it["id"])
                    merged.append(it)

            if merged:
                self.topic_pools[topic] = merged[:40]
                self.topic_ts[topic] = time.time()
                dm_cnt = sum(1 for x in self.topic_pools[topic] if x.get("src") == "dm")
                yt_cnt = sum(1 for x in self.topic_pools[topic] if x.get("src") == "yt")
                log_event(f"[YT Feed] chu de={topic} ({label}): tong={len(self.topic_pools[topic])} (DM={dm_cnt}, YT={yt_cnt})")

    def _build_topic_list(self, topic: str, query: str = "", force: bool = False, more: bool = False):
        if topic not in YT_TOPIC_MAP:
            topic = "doraemon"
        self._fetch_topic(topic, force=force, more=more)
        pool = list(self.custom_items) + list(self.topic_pools.get(topic) or [])
        q_low = (query or "").strip().lower()
        if q_low:
            toks = [t for t in q_low.split() if t]
            matched = [it for it in pool if any(tok in (it["title"] + " " + it["author"]).lower() for tok in toks)]
            selected = matched if matched else pool
        else:
            selected = pool
        with self.lock:
            self.topic = topic
            self.items = selected[:40]

    def get_feed(self, topic: str = "", query: str = "", force: bool = False, more: bool = False) -> dict:
        target = topic or self.topic or "doraemon"
        if target not in YT_TOPIC_MAP:
            target = "doraemon"
        if more or force or (target != self.topic) or bool(query) or (not self.items):
            self._build_topic_list(target, query, force=force, more=more)
        with self.lock:
            public_items = [
                {
                    "idx": idx,
                    "id": it["id"],
                    "src": it.get("src", "dm"),
                    "region": it.get("region", "VN"),
                    "author": it["author"],
                    "title": it["title"],
                    "likes": it["likes"],
                    "comments": it["comments"],
                    "dur": it["dur"],
                }
                for idx, it in enumerate(self.items)
            ]
            return {
                "ok": True,
                "app": "youtube",
                "topic": self.topic,
                "topicLabel": YT_TOPIC_MAP.get(self.topic, YT_TOPICS[0])[1],
                "audio": bool(FFMPEG_EXE),
                "seq": self.remote_seq,
                "items": public_items,
            }

    def get_item(self, idx: int) -> dict | None:
        with self.lock:
            if not self.items:
                return None
            idx = max(0, min(len(self.items) - 1, int(idx)))
            return dict(self.items[idx])

    def _extract_ytdlp_urls(self, url: str, want_audio: bool, clients: list[str] | None = None) -> tuple[str, str, dict | None]:
        if yt_dlp is None:
            return "", "", None
        fmt = (
            "18/best[height<=360][acodec!=none][vcodec^=avc1]/bestvideo[height<=360][vcodec^=avc1]+bestaudio/best[height<=360]/best"
            if want_audio
            else "bestvideo[height<=360][vcodec^=avc1]/18/best[height<=360][vcodec^=avc1]/bestvideo[height<=480][vcodec^=avc1]/best[height<=360]/best"
        )
        opts = {
            "quiet": True,
            "no_warnings": True,
            "noplaylist": True,
            "socket_timeout": 10,
            "format": fmt,
        }
        if shutil.which("node"):
            opts["js_runtimes"] = {"node": {}}
        if clients:
            opts["extractor_args"] = {"youtube": {"player_client": clients}}
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(url, download=False)
        if not info:
            return "", "", None
        v_url = str(info.get("url") or "")
        a_url = ""
        rf = info.get("requested_formats") or []
        if not v_url and rf:
            v_url = str(rf[0].get("url") or "")
            if len(rf) > 1:
                a_url = str(rf[1].get("url") or "")
        if v_url and not a_url:
            a_url = v_url
        return v_url, a_url, info

    def resolve_media_urls(self, item: dict, want_audio: bool = False) -> tuple[str, str, str]:
        self.last_resolve_err = ""
        if not item:
            return "", "", ""
        if item.get("direct_url"):
            du = str(item["direct_url"]).split("#")[0]
            return du, str(item.get("direct_audio") or du).split("#")[0], f"User-Agent: {DM_UA}\r\n"

        cache_key = (str(item.get("id") or item.get("page_url") or ""), bool(want_audio))
        now = time.time()
        with self.lock:
            cached = self._media_cache.get(cache_key)
            if cached and (now - cached[3] < 1200.0):
                return cached[0], cached[1], cached[2]

        page_url = str(item.get("page_url") or "")
        vid_id = str(item.get("video_id") or "")
        src = str(item.get("src") or "")
        v_url = ""
        a_url = ""
        hdr_str = ""

        # 1) Dailymotion metadata API + resolve variant .m3u8
        if src == "dm" or "dailymotion.com/video/" in page_url:
            if not vid_id:
                m = re.search(r"/video/([a-zA-Z0-9]+)", page_url)
                vid_id = m.group(1) if m else ""
            if vid_id:
                try:
                    dm_hdrs = {
                        "User-Agent": DM_UA,
                        "Referer": "https://www.dailymotion.com/",
                        "Origin": "https://www.dailymotion.com",
                    }
                    mr = self.session.get(
                        f"https://www.dailymotion.com/player/metadata/video/{vid_id}",
                        headers=dm_hdrs,
                        timeout=6,
                    )
                    if mr.status_code == 200:
                        quals = (mr.json().get("qualities") or {})
                        master_url = ""
                        for qk in ("380", "240", "480", "auto"):
                            arr = quals.get(qk) or []
                            for entry in arr:
                                eu = str(entry.get("url") or "")
                                if eu.startswith("http"):
                                    master_url = eu
                                    break
                            if master_url:
                                break
                        if master_url:
                            v_url = master_url
                            if ".m3u8" in master_url:
                                try:
                                    pr = self.session.get(master_url, headers=dm_hdrs, timeout=6)
                                    if pr.status_code == 200 and "#EXTM3U" in pr.text:
                                        picked = ""
                                        lines = [ln.strip() for ln in pr.text.splitlines() if ln.strip()]
                                        for i_ln, ln in enumerate(lines):
                                            if ln.startswith("#EXT-X-STREAM-INF:") and i_ln + 1 < len(lines):
                                                cand_u = lines[i_ln + 1]
                                                if cand_u.startswith("http"):
                                                    if not picked:
                                                        picked = cand_u
                                                    if ('NAME="380"' in ln) or ('NAME="240"' in ln) or ('NAME="480"' in ln):
                                                        picked = cand_u
                                                        break
                                        if picked:
                                            v_url = picked
                                except Exception:
                                    pass
                            v_url = v_url.split("#")[0]
                            a_url = v_url
                            hdr_str = DM_FFMPEG_HEADERS
                except Exception as e:
                    log_event(f"[YT-DM] Loi metadata {vid_id}: {e}")

        # 2) YouTube / URL bat ky
        if not v_url and page_url:
            info = None
            try:
                v_url, a_url, info = self._extract_ytdlp_urls(page_url, want_audio=want_audio)
            except Exception as e1:
                err_s = str(e1)
                if "not available in your country" in err_s.lower() or (FEED.cloud_mode and "not available" in err_s.lower()):
                    self.last_resolve_err = "geo_vn"
                if "youtube.com" in page_url or "youtu.be" in page_url:
                    try:
                        v_url, a_url, info = self._extract_ytdlp_urls(
                            page_url, want_audio=want_audio, clients=["tv_embedded", "mediaconnect"]
                        )
                    except Exception as e2:
                        err2 = str(e2)
                        if "not available in your country" in err2.lower() or (FEED.cloud_mode and "not available" in err2.lower()):
                            self.last_resolve_err = "geo_vn"
                        log_event(f"[YT] Bo qua {item.get('id')}: {err2[:90]}")
                else:
                    log_event(f"[YT] Bo qua {item.get('id')}: {err_s[:90]}")
            if v_url:
                v_url = v_url.split("#")[0]
                a_url = (a_url or v_url).split("#")[0]
                hh = (info or {}).get("http_headers") or {}
                if hh:
                    hdr_str = "".join(f"{k}: {v}\r\n" for k, v in hh.items())
                else:
                    hdr_str = f"User-Agent: {DM_UA}\r\n"

        if v_url:
            with self.lock:
                self._media_cache[cache_key] = (v_url, a_url or v_url, hdr_str, now)
                if len(self._media_cache) > 64:
                    oldest = min(self._media_cache.items(), key=lambda kv: kv[1][3])[0]
                    self._media_cache.pop(oldest, None)
            return v_url, a_url or v_url, hdr_str

        item_id = str(item.get("id") or "")
        if item_id:
            self.dead_ids.add(item_id)
        return "", "", ""

    def resolve_url_or_search_and_enqueue(self, raw_input: str) -> tuple[bool, str, dict | None]:
        raw = (raw_input or "").strip()
        if not raw:
            return False, "Hãy dán link YouTube hoặc nhập tên phim (vd: doraemon tập 10)", None

        cand = None
        if raw.startswith("http://") or raw.startswith("https://"):
            if "dailymotion.com/video/" in raw:
                m = re.search(r"/video/([a-zA-Z0-9]+)", raw)
                vid = m.group(1) if m else str(int(time.time()))
                cand = {
                    "id": f"dm_{vid}",
                    "video_id": vid,
                    "src": "dm",
                    "region": "VN",
                    "author": "Dailymotion",
                    "title": f"Video {vid}",
                    "likes": 1000,
                    "comments": 50,
                    "dur": 600,
                    "page_url": raw,
                }
            elif raw.lower().split("?")[0].endswith((".mp4", ".m3u8", ".webm")):
                cand = {
                    "id": f"dir_{abs(hash(raw))}",
                    "video_id": "",
                    "src": "direct",
                    "region": "VN",
                    "author": "Video URL",
                    "title": compact_text(raw.split("/")[-1].split("?")[0] or "Video", 88),
                    "likes": 100,
                    "comments": 10,
                    "dur": 600,
                    "page_url": raw,
                    "direct_url": raw,
                }
            else:
                # YouTube / URL khac
                title = "Video YouTube"
                author = "YouTube"
                dur = 600
                v_url = ""
                a_url = ""
                try:
                    v_url, a_url, info = self._extract_ytdlp_urls(raw, want_audio=False)
                    if info:
                        title = compact_text(info.get("title") or title, 88)
                        author = ("@" + str(info.get("channel") or info.get("uploader") or "YouTube").replace(" ", ""))[:26]
                        dur = int(info.get("duration") or dur)
                except Exception:
                    try:
                        v_url, a_url, info = self._extract_ytdlp_urls(
                            raw, want_audio=False, clients=["tv_embedded", "mediaconnect"]
                        )
                        if info:
                            title = compact_text(info.get("title") or title, 88)
                            author = ("@" + str(info.get("channel") or info.get("uploader") or "YouTube").replace(" ", ""))[:26]
                            dur = int(info.get("duration") or dur)
                    except Exception as e:
                        return False, f"Không mở được link YouTube này ({str(e)[:60]})", None
                if not v_url:
                    return False, "Không lấy được luồng video từ link này", None
                cand = {
                    "id": f"yt_{abs(hash(raw))}",
                    "video_id": "",
                    "src": "yt",
                    "region": "VN",
                    "author": author,
                    "title": title,
                    "likes": 1500,
                    "comments": 80,
                    "dur": dur,
                    "page_url": raw,
                    "direct_url": v_url,
                    "direct_audio": a_url or v_url,
                }
        else:
            # Tu khoa tim kiem: neu co 'doraemon'/'doremon' -> chi tim 100% POPS Kids!
            raw_low = raw.lower()
            if any(k in raw_low for k in ("doraemon", "doremon", "đôrêmon", "đô rê mon", "nobita")):
                pk_hits = self._fetch_pops_kids_doraemon(prefer_long=False, more=False)
                toks = [t for t in raw_low.split() if t not in ("doraemon", "doremon", "pops", "kids")]
                if toks:
                    pk_match = [c for c in pk_hits if any(t in c["title"].lower() for t in toks)]
                    candidates = pk_match[:5] if pk_match else pk_hits[:4]
                else:
                    candidates = pk_hits[:4]
            else:
                dm_hits = self._search_dailymotion([raw], (), min_dur=30, prefer_long=False, page=1)
                yt_hits = self._search_youtube_flat([raw], ())
                candidates = dm_hits[:4] + yt_hits[:4]
            for c in candidates:
                v_url, _, _ = self.resolve_media_urls(c, want_audio=False)
                if v_url:
                    cand = c
                    break
            if not cand:
                return False, f"Không tìm thấy phim phát được cho '{raw}'", None

        v_check, _, _ = self.resolve_media_urls(cand, want_audio=False)
        if not v_check:
            return False, "Không lấy được luồng phát cho video này (có thể bị chặn vùng)", None

        with self.lock:
            self.custom_items = [cand] + [c for c in self.custom_items if c["id"] != cand["id"]][:6]
            self.items = [cand] + [it for it in self.items if it["id"] != cand["id"]][:39]
            self.remote_seq += 1
            self.remote_cmd = "jump"
            self.remote_idx = 0
        log_event(f"[YT Remote] Da gui len M5: {cand['author']} - {cand['title']}")
        return True, f"Đã gửi '{cand['title']}' lên M5StickC Plus!", cand

    def set_remote_cmd(self, cmd: str, idx: int = 0):
        with self.lock:
            self.remote_seq += 1
            self.remote_cmd = cmd
            self.remote_idx = int(idx)

    def get_remote_status(self) -> dict:
        now = time.time()
        with self.lock:
            np_info = dict(self.now_playing)
            np_age = now - float(np_info.get("ts") or 0.0)
            np_info["active"] = bool(np_info.get("active") and np_age < 6.0)
            np_info["hasPreview"] = bool(self.latest_frame_jpg and (now - self.latest_frame_ts) < 20.0)
            return {
                "seq": self.remote_seq,
                "cmd": self.remote_cmd,
                "idx": self.remote_idx,
                "topic": self.topic,
                "app": "youtube",
                "sharp": FEED.sharp_mode,
                "audio": bool(FFMPEG_EXE),
                "cloudMode": FEED.cloud_mode,
                "syncKey": FEED.sync_key,
                "m5Online": (now - self.last_m5_ts) < 25.0,
                "publicUrl": FEED.public_url,
                "lanUrl": "" if FEED.cloud_mode else f"http://{get_lan_ip()}:{FEED.http_port}",
                "nowPlaying": np_info,
                "uptimeSec": int(now - _BOOT_TS),
                "build": BUILD_TAG,
            }

    def update_preview(self, jpg_bytes: bytes, author: str, title: str,
                       mode_tag: str, fps: int, prog_pm: int):
        now = time.time()
        with self.lock:
            self.latest_frame_jpg = jpg_bytes
            self.latest_frame_ts = now
            self.last_m5_ts = now
            self.now_playing = {
                "active": True,
                "author": author,
                "title": title,
                "mode": mode_tag,
                "kb": round(len(jpg_bytes) / 1024.0, 1),
                "fps": int(fps),
                "prog": int(prog_pm),
                "ts": now,
            }
        with FEED.lock:
            FEED.latest_frame_jpg = jpg_bytes
            FEED.latest_frame_ts = now

    def clear_now_playing(self):
        with self.lock:
            self.now_playing["active"] = False

    def mark_m5_seen(self):
        with self.lock:
            self.last_m5_ts = time.time()


YT_FEED = YouTubeFeedManager()
DM_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
DM_FFMPEG_HEADERS = f"User-Agent: {DM_UA}\r\nReferer: https://www.dailymotion.com/\r\nOrigin: https://www.dailymotion.com\r\n"


def crop_and_enhance(frame: np.ndarray, target_w: int, target_h: int,
                     clahe=None, sharp_mode: bool = True) -> np.ndarray:
    fh, fw = frame.shape[:2]
    target_ar = target_w / float(target_h)
    src_ar = fw / float(fh)
    if src_ar > target_ar:
        new_w = max(1, int(fh * target_ar))
        x0 = (fw - new_w) // 2
        crop = frame[:, x0: x0 + new_w]
    else:
        new_h = max(1, int(fw / target_ar))
        y0 = (fh - new_h) // 2
        crop = frame[y0: y0 + new_h, :]

    if IS_LOW_CPU:
        # Render Free (0.1 vCPU): INTER_LINEAR thuan, khong khu khich nhieu -> CPU nhe & JPEG <= 4.6KB!
        return cv2.resize(crop, (target_w, target_h), interpolation=cv2.INTER_LINEAR)

    interp = cv2.INTER_AREA if (crop.shape[1] > target_w * 1.5) else cv2.INTER_LANCZOS4
    img = cv2.resize(crop, (target_w, target_h), interpolation=interp)
    if not sharp_mode:
        return img

    # Tang do net tren kenh do sang Y (Unsharp Mask + CLAHE nhe) + mau sac tuoi cho IPS M5
    ycrcb = cv2.cvtColor(img, cv2.COLOR_BGR2YCrCb)
    y, cr, cb = cv2.split(ycrcb)
    blur = cv2.GaussianBlur(y, (3, 3), 0.85)
    y_sharp = cv2.addWeighted(y, 1.55, blur, -0.55, 0)
    if clahe is not None:
        y_clahe = clahe.apply(y_sharp)
        y_out = cv2.addWeighted(y_sharp, 0.74, y_clahe, 0.26, 0)
    else:
        y_out = y_sharp
    cr_out = cv2.LUT(cr, _CHROMA_LUT)
    cb_out = cv2.LUT(cb, _CHROMA_LUT)
    return cv2.cvtColor(cv2.merge((y_out, cr_out, cb_out)), cv2.COLOR_YCrCb2BGR)


class AdaptiveJpegEncoder:
    """Ma hoa JPEG 4:2:0 toi uu sieu muot cho ESP32 TJpgDec, luon <= max_bytes."""

    def __init__(self, sharp_mode: bool = True, max_bytes: int | None = None):
        self.sharp_mode = sharp_mode
        is_cloud = bool(FEED.cloud_mode or IS_LOW_CPU)
        if is_cloud and sharp_mode:
            self.ladder = CLOUD_JPEG_LADDER
            cap_default = CLOUD_MAX_JPEG_BYTES
        elif sharp_mode:
            self.ladder = HD_JPEG_LADDER
            cap_default = SMOOTH_MAX_JPEG_BYTES
        else:
            self.ladder = LITE_JPEG_LADDER
            cap_default = 4400
        self.max_bytes = cap_default if max_bytes is None else min(int(max_bytes), cap_default)
        # Bat dau ngay o nac dau tien cua thang 4:2:0
        self.level = 0
        self.headroom_streak = 0
        self.last_tag = self.ladder[self.level][2]

    def _encode_once(self, img: np.ndarray, sf, quality: int) -> bytes:
        params = [int(cv2.IMWRITE_JPEG_QUALITY), int(quality)]
        if _HAS_OPT and not IS_LOW_CPU:
            params += [int(cv2.IMWRITE_JPEG_OPTIMIZE), 1]
        if _HAS_SF and sf is not None:
            params += [int(cv2.IMWRITE_JPEG_SAMPLING_FACTOR), int(sf)]
        ok, buf = cv2.imencode(".jpg", img, params)
        return buf.tobytes() if ok else b""

    def encode(self, img: np.ndarray) -> bytes:
        idx = self.level
        last_idx = len(self.ladder) - 1
        data = b""
        while True:
            sf, q, tag = self.ladder[idx]
            data = self._encode_once(img, sf, q)
            if not data:
                return b""
            if len(data) <= self.max_bytes or idx >= last_idx:
                self.level = idx
                self.last_tag = tag
                break
            idx += 1
            self.headroom_streak = 0

        # Neu nhieu khung lien tiep con du dung luong -> tu tang len nac net hon (toi da 420-Q74)
        if len(data) < int(self.max_bytes * 0.80) and self.level > 0:
            self.headroom_streak += 1
            if self.headroom_streak >= 3:
                self.level -= 1
                self.headroom_streak = 0
        else:
            self.headroom_streak = 0
        return data


def start_ffmpeg_audio_reader(src_path_or_url: str, stop_evt: threading.Event, audio_q: queue.Queue,
                              http_headers: str = ""):
    if not FFMPEG_EXE:
        return None
    is_local = os.path.exists(src_path_or_url)
    cmd = [FFMPEG_EXE, "-hide_banner", "-loglevel", "error", "-threads", "1"]
    if http_headers and not is_local:
        cmd += ["-headers", http_headers]
    if not is_local and ".m3u8" not in src_path_or_url.lower():
        cmd += ["-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "2"]
    cmd += [
        "-i", src_path_or_url,
        "-vn",
        "-ac", "1",
        "-ar", str(AUDIO_RATE),
        "-f", "s16le",
        "pipe:1",
    ]
    creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
    try:
        proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            bufsize=PCM_CHUNK_BYTES * 2,
            creationflags=creationflags,
        )
    except Exception as e:
        print(f"[Audio] Khong mo duoc ffmpeg: {e}")
        return None

    def reader():
        try:
            while not stop_evt.is_set():
                chunk = proc.stdout.read(PCM_CHUNK_BYTES)
                if not chunk:
                    break
                # Dam bao chan 2 byte (int16)
                if len(chunk) & 1:
                    chunk = chunk[:-1]
                if not chunk:
                    continue
                while not stop_evt.is_set():
                    try:
                        audio_q.put(chunk, timeout=0.1)
                        break
                    except queue.Full:
                        continue
        except Exception:
            pass
        finally:
            try:
                proc.terminate()
            except Exception:
                pass
            try:
                audio_q.put(None, timeout=0.05)
            except Exception:
                pass

    t = threading.Thread(target=reader, daemon=True)
    t.start()
    return proc


WEB_REMOTE_HTML = """<!doctype html>
<html lang="vi">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>aloalo OS — TikTok & YouTube Doraemon Dashboard</title>
<style>
  :root{
    --bg:#06070d;
    --glass:rgba(19,22,36,.72);
    --glass-hi:rgba(255,255,255,.07);
    --line:rgba(255,255,255,.11);
    --cyan:#25f4ee;
    --rose:#fe2c55;
    --yt:#ff1c38;
    --amber:#ffc436;
    --mint:#34d399;
    --txt:#f6f8ff;
    --mut:#9aa7c0;
  }
  *{box-sizing:border-box}
  body{
    margin:0;padding:18px 14px 36px;
    font-family:-apple-system,BlinkMacSystemFont,"SF Pro Display","Segoe UI",Roboto,sans-serif;
    background:
      radial-gradient(circle at 10% 6%,rgba(37,244,238,.16) 0,transparent 38%),
      radial-gradient(circle at 88% 12%,rgba(254,44,85,.18) 0,transparent 42%),
      radial-gradient(circle at 50% 100%,rgba(59,130,246,.12) 0,transparent 50%),
      var(--bg);
    color:var(--txt);min-height:100vh;
  }
  .wrap{max-width:1040px;margin:0 auto}
  .topbar{
    display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap;
    margin-bottom:14px;padding:14px 16px;border-radius:20px;
    background:var(--glass);border:1px solid var(--line);
    backdrop-filter:blur(22px) saturate(150%);
    box-shadow:0 12px 36px rgba(0,0,0,.35),inset 0 1px 0 rgba(255,255,255,.12);
  }
  .brand{display:flex;align-items:center;gap:12px}
  .logo{
    width:44px;height:44px;border-radius:14px;background:#07070c;
    border:1px solid rgba(255,255,255,.18);display:grid;place-items:center;
    font-weight:900;font-size:22px;text-shadow:-2px 0 var(--cyan),2px 0 var(--rose);
    box-shadow:0 0 24px rgba(254,44,85,.22);transition:all .2s;
  }
  .logo.yt{background:var(--yt);text-shadow:none;box-shadow:0 0 24px rgba(255,28,56,.42);border-color:rgba(255,180,190,.45)}
  h1{margin:0;font-size:19px;letter-spacing:-.2px}
  .sub{font-size:12px;color:var(--mut);line-height:1.45}
  .pills{display:flex;gap:6px;flex-wrap:wrap;align-items:center}
  .pill{
    font-size:11px;font-weight:700;padding:5px 10px;border-radius:999px;
    background:var(--glass-hi);border:1px solid var(--line);color:var(--txt);
    display:inline-flex;align-items:center;gap:5px;
  }
  .pill.cloud{background:rgba(37,244,238,.14);border-color:rgba(37,244,238,.38);color:#aefcf9}
  .pill.on{background:rgba(52,211,153,.15);border-color:rgba(52,211,153,.4);color:#86efac}
  .pill.wait{background:rgba(251,191,36,.14);border-color:rgba(251,191,36,.35);color:#fde68a}
  .mode-tabs{display:flex;gap:8px;margin-bottom:14px;flex-wrap:wrap}
  .mode-tab{
    flex:1;min-width:190px;padding:11px 16px;border-radius:14px;font-weight:800;font-size:14px;
    border:1px solid var(--line);background:rgba(19,22,36,.68);color:var(--mut);cursor:pointer;
    transition:all .18s;
  }
  .mode-tab.active-tt{background:linear-gradient(135deg,rgba(37,244,238,.2),rgba(254,44,85,.35));color:#fff;border-color:var(--rose)}
  .mode-tab.active-yt{background:linear-gradient(135deg,rgba(255,28,56,.85),rgba(255,112,67,.75));color:#fff;border-color:#ff9aa8;box-shadow:0 6px 20px rgba(255,28,56,.28)}
  .grid{display:grid;grid-template-columns:360px 1fr;gap:14px;align-items:start}
  @media(max-width:860px){.grid{grid-template-columns:1fr}}
  .card{
    background:var(--glass);border:1px solid var(--line);border-radius:20px;
    padding:15px;margin-bottom:14px;
    backdrop-filter:blur(20px) saturate(145%);
    box-shadow:0 12px 32px rgba(0,0,0,.32),inset 0 1px 0 rgba(255,255,255,.10);
  }
  .card-title{
    font-size:12px;font-weight:800;text-transform:uppercase;letter-spacing:.7px;
    color:var(--mut);margin:0 0 10px;display:flex;justify-content:space-between;align-items:center;
  }
  .m5-stage{display:flex;gap:14px;align-items:center;flex-wrap:wrap}
  .m5-bezel{
    width:116px;height:206px;flex-shrink:0;border-radius:18px;padding:6px;
    background:linear-gradient(160deg,#2c3044,#10121c);
    border:1px solid rgba(255,255,255,.22);
    box-shadow:0 14px 30px rgba(0,0,0,.55),inset 0 1px 0 rgba(255,255,255,.22);
    position:relative;overflow:hidden;transition:width .25s,height .25s;
  }
  .m5-bezel.land{width:206px;height:118px;border-radius:15px;padding:5px}
  .m5-screen{
    width:100%;height:100%;border-radius:12px;background:#07080f;
    overflow:hidden;position:relative;display:grid;place-items:center;
  }
  .m5-screen img{width:100%;height:100%;object-fit:contain;display:none}
  .m5-idle{text-align:center;padding:8px;font-size:11px;color:var(--mut)}
  .m5-idle .note{font-size:24px;margin-bottom:4px;text-shadow:-2px 0 var(--cyan),2px 0 var(--rose)}
  .m5-prog{position:absolute;left:0;right:0;bottom:0;height:3px;background:rgba(255,255,255,.16)}
  .m5-prog>i{display:block;height:100%;width:0%;background:linear-gradient(90deg,var(--cyan),var(--rose));transition:width .4s}
  .m5-info{flex:1;min-width:120px}
  .np-author{font-size:14px;font-weight:800;color:var(--cyan);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
  .np-title{font-size:12px;color:#e4ebfa;margin-top:4px;line-height:1.4;display:-webkit-box;-webkit-line-clamp:3;-webkit-box-orient:vertical;overflow:hidden}
  .np-meta{font-size:11px;color:var(--mut);margin-top:8px}
  input{
    width:100%;padding:11px 13px;border-radius:12px;
    border:1px solid rgba(255,255,255,.14);background:rgba(7,9,16,.75);
    color:#fff;font-size:13px;outline:none;transition:border-color .2s;
  }
  input:focus{border-color:var(--cyan)}
  .row{display:flex;gap:8px;flex-wrap:wrap;margin-top:10px}
  button{
    border:1px solid rgba(255,255,255,.12);border-radius:12px;padding:9px 13px;
    font-weight:700;cursor:pointer;font-size:12.5px;color:#fff;
    background:rgba(255,255,255,.08);transition:transform .12s,filter .15s,background .15s;
  }
  button:hover{filter:brightness(1.12)}
  button:active{transform:scale(.97)}
  button.primary{background:linear-gradient(135deg,var(--rose),#ff5777);border-color:transparent;box-shadow:0 6px 20px rgba(254,44,85,.32)}
  button.cyan{background:linear-gradient(135deg,#0891b2,#25f4ee);color:#041317;border-color:transparent}
  button.danger{background:rgba(239,68,68,.18);border-color:rgba(239,68,68,.42);color:#fecaca}
  button.chip{padding:7px 12px;border-radius:999px;font-weight:600;font-size:12px;background:rgba(255,255,255,.05)}
  button.chip.on{background:var(--rose);border-color:var(--rose);box-shadow:0 4px 14px rgba(254,44,85,.35)}
  .link-box{
    display:flex;gap:8px;align-items:center;padding:8px 10px;border-radius:12px;
    background:rgba(7,9,16,.7);border:1px solid rgba(255,255,255,.1);margin-top:6px;
  }
  .link-box code{flex:1;font-size:11.5px;color:var(--cyan);overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
  .qr-wrap{display:flex;gap:12px;align-items:center;margin-top:10px}
  .qr-img{width:84px;height:84px;border-radius:10px;background:#fff;padding:4px;display:none}
  .feed-head{display:flex;gap:8px;align-items:center;margin-bottom:10px}
  .item{
    display:flex;justify-content:space-between;align-items:center;gap:10px;
    padding:10px 4px;border-bottom:1px solid rgba(255,255,255,.07);
  }
  .item:last-child{border-bottom:0}
  .it-t{font-size:13px;line-height:1.38}
  .it-m{font-size:11px;color:var(--mut);margin-top:3px}
  #msg{font-size:12px;color:var(--cyan);margin-top:9px;min-height:16px}
  .logs{
    font-family:ui-monospace,SFMono-Regular,Consolas,monospace;font-size:11px;
    background:rgba(5,7,12,.82);border:1px solid rgba(255,255,255,.09);border-radius:12px;
    padding:10px;max-height:190px;overflow:auto;white-space:pre-wrap;color:#b8c7e0;line-height:1.45;
  }
</style>
</head>
<body>
<div class="wrap">
  <div class="topbar">
    <div class="brand">
      <div class="logo" id="brand_logo">♪</div>
      <div>
        <h1 id="brand_title">aloalo OS • TikTok & YouTube Dashboard</h1>
        <div class="sub" id="brand_sub">TikTok VN 100% (9:16) & YouTube Doraemon (16:9) • Siêu mượt AVM5</div>
      </div>
    </div>
    <div class="pills">
      <span id="p_mode" class="pill cloud">⏳ Đang kết nối...</span>
      <span id="p_m5" class="pill wait">🟡 Chờ M5 kết nối</span>
      <span class="pill" id="p_tag">🇻🇳 VN</span>
    </div>
  </div>

  <div class="mode-tabs">
    <button id="tab_tt" class="mode-tab active-tt" onclick="switchApp('tt')">♪ TikTok VN (9:16)</button>
    <button id="tab_yt" class="mode-tab" onclick="switchApp('yt')">▶ YouTube • POPS Kids Doraemon (16:9)</button>
  </div>

  <div class="grid">
    <div>
      <div class="card">
        <div class="card-title">
          <span>Màn hình M5StickC Plus</span>
          <span id="np_badge" style="color:var(--cyan)">Sẵn sàng</span>
        </div>
        <div class="m5-stage">
          <div class="m5-bezel" id="m5_bezel">
            <div class="m5-screen">
              <img id="preview_img" alt="M5 Live">
              <div id="preview_idle" class="m5-idle">
                <div class="note" id="idle_icon">♪</div>
                <span id="idle_txt">Tự động phát 100% khi mở <b>TikTok</b> trên M5</span>
              </div>
              <div class="m5-prog"><i id="np_prog"></i></div>
            </div>
          </div>
          <div class="m5-info">
            <div id="np_author" class="np-author">aloalo TikTok</div>
            <div id="np_title" class="np-title">Mở mục TikTok hoặc YouTube trên M5 là tự phát ngay — không cần bấm Phát trên Web.</div>
            <div id="np_meta" class="np-meta">Video-Only Turbo • 16 fps</div>
          </div>
        </div>
      </div>

      <div class="card">
        <div class="card-title"><span>Điều khiển nhanh M5</span></div>
        <input id="url" placeholder="Dán link TikTok bất kỳ (hoặc để trống và bấm Phát)">
        <div class="row">
          <button class="primary" style="flex:1" onclick="sendOrPlay()">▶ PHÁT NGAY LÊN M5</button>
        </div>
        <div class="row">
          <button onclick="cmd('prev')">⏮ Trước</button>
          <button onclick="cmd('next')">⏭ Tiếp</button>
          <button id="btn_sharp" class="cyan" onclick="toggleSharp()">✨ HD Siêu Mượt: BẬT</button>
        </div>
        <div class="row">
          <button onclick="forceSync()">📡 Đồng bộ M5</button>
          <button onclick="loadFeed(curTopic,0,1)">🔄 Tải thêm</button>
          <button id="btn_stop" class="danger" style="display:none" onclick="stopServer()">⏹ Tắt máy chủ</button>
        </div>
        <div class="sub" style="margin-top:9px">Trên M5: <b>Dưới</b> tập/video tiếp • <b>Trên</b> quay lại • <b>Giữa</b> dừng / 2× thả tim • <b>Giữ Trên</b> mở Menu chủ đề.</div>
        <div id="msg"></div>
      </div>

      <div class="card">
        <div class="card-title"><span>Link từ xa & Điện thoại</span><span id="sync_key_lbl"></span></div>
        <div class="link-box">
          <code id="remote_url">Đang khởi tạo link HTTPS từ xa...</code>
          <button style="padding:5px 9px;font-size:11px" onclick="copyRemote()">Copy</button>
        </div>
        <div class="qr-wrap">
          <img id="qr_img" class="qr-img" alt="QR Remote">
          <div class="sub" id="remote_hint">Quét mã QR bằng điện thoại để điều khiển TikTok & YouTube Doraemon từ bất kỳ đâu (Wi-Fi / 4G).</div>
        </div>
      </div>

      <div class="card">
        <div class="card-title">
          <span>Nhật ký máy chủ</span>
          <button style="padding:4px 9px;font-size:11px" onclick="toggleLogs()" id="btn_log_toggle">Ẩn/Hiện</button>
        </div>
        <div id="logs_box" class="logs">Đang tải log...</div>
      </div>
    </div>

    <div class="card">
      <div class="card-title">
        <span id="feed_title">Bảng tin TikTok Việt Nam</span>
        <span id="feed_cnt" style="color:var(--cyan)">0 video</span>
      </div>
      <div class="feed-head">
        <input id="q" placeholder="Tìm nhanh trong danh sách..." oninput="filterLocal()">
        <button style="white-space:nowrap" onclick="loadFeed(curTopic,0,0,1)">↻ Đổi mới</button>
      </div>
      <div class="row" id="chips" style="margin-top:0"></div>
      <div id="list" style="margin-top:10px"></div>
    </div>
  </div>
</div>
<script>
const TT_TOPICS=[['trending','Xu hướng VN'],['hai','Hài hước'],['nhac','Nhạc Hot'],['game','Game'],['amthuc','Ẩm thực'],['thucung','Thú cưng'],['congnghe','Công nghệ']];
const YT_TOPICS=[['doraemon','Doraemon • POPS Kids'],['doraemon_movie','Doraemon Dài • POPS Kids'],['conan','Thám Tử Conan'],['shin','Shin Bút Chì'],['hoathinh','Hoạt Hình Vui'],['hai_yt','Hài • Giải Trí'],['nhac_yt','MV Nhạc Việt']];
let curApp='tt';
let curTopic='trending';
let sharpOn=true;
let curItems=[];
let curRemoteUrl='';
let logsVisible=true;
let previewActive=false;

function apiBase(){return curApp==='yt'?'/api/yt':'/api';}
function topicsNow(){return curApp==='yt'?YT_TOPICS:TT_TOPICS;}
function switchApp(app){
  curApp=app;
  const isYt=(app==='yt');
  curTopic=isYt?'doraemon':'trending';
  document.getElementById('tab_tt').className='mode-tab'+(isYt?'':' active-tt');
  document.getElementById('tab_yt').className='mode-tab'+(isYt?' active-yt':'');
  const lg=document.getElementById('brand_logo');
  lg.textContent=isYt?'▶':'♪';
  lg.className='logo'+(isYt?' yt':'');
  document.getElementById('m5_bezel').className='m5-bezel'+(isYt?' land':'');
  document.getElementById('idle_icon').textContent=isYt?'▶':'♪';
  document.getElementById('idle_txt').innerHTML=isYt?'Tự phát <b>Doraemon 16:9</b> khi mở <b>YouTube</b> trên M5':'Tự động phát 100% khi mở <b>TikTok</b> trên M5';
  document.getElementById('url').placeholder=isYt?'Dán link YouTube bất kỳ hoặc gõ tìm phim Doraemon...':'Dán link TikTok bất kỳ (hoặc để trống và bấm Phát)';
  document.getElementById('feed_title').textContent=isYt?'Phim Hoạt Hình YouTube • Doraemon':'Bảng tin TikTok Việt Nam';
  document.getElementById('p_tag').textContent=isYt?'📺 16:9':'🇻🇳 VN';
  document.getElementById('preview_img').style.display='none';
  document.getElementById('preview_idle').style.display='block';
  renderChips();
  loadFeed(curTopic,0);
  refreshStatus();
}
function renderSharpBtn(){
  const b=document.getElementById('btn_sharp');
  if(!b)return;
  b.textContent=sharpOn?'✨ HD Siêu Mượt: BẬT':'⚡ Tiêu chuẩn nhẹ';
  b.className=sharpOn?'cyan':'';
}
async function toggleSharp(){
  sharpOn=!sharpOn; renderSharpBtn();
  await fetch('/api/cmd',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({cmd:'sharp',on:sharpOn})});
  setMsg(sharpOn?'Đã bật Video HD Siêu Mượt (4:2:0)!':'Đã chuyển sang chế độ nhẹ tiết kiệm mạng');
}
function renderChips(){
  document.getElementById('chips').innerHTML=topicsNow().map(([k,l])=>
    `<button class="chip ${k===curTopic?'on':''}" onclick="loadFeed('${k}',1)">${l}</button>`
  ).join('');
}
function fmtDur(s){
  s=Number(s||0);
  if(s>=60){const m=Math.floor(s/60);const r=s%60;return m+':'+String(r).padStart(2,'0');}
  return s+'s';
}
function renderList(items){
  const list=document.getElementById('list');
  document.getElementById('feed_cnt').textContent=(items.length)+(curApp==='yt'?' tập':' video VN');
  if(!items.length){list.innerHTML='<div class="sub">Không có nội dung phù hợp.</div>';return;}
  list.innerHTML=items.map(it=>{
    const badge=(curApp==='yt')?(it.src==='dm'?'📺 Full':'▶ YT'):('🇻🇳 '+esc(it.region||'VN'));
    return `<div class="item"><div><div class="it-t"><b>${esc(it.author)}</b> ${esc(it.title)}</div><div class="it-m">${badge} • ❤ ${fmt(it.likes)} • ⏱ ${fmtDur(it.dur)}</div></div><button class="cyan" onclick="cmd('jump',${it.idx})">▶ Phát</button></div>`;
  }).join('');
}
function filterLocal(){
  const q=(document.getElementById('q').value||'').trim().toLowerCase();
  if(!q){renderList(curItems);return;}
  renderList(curItems.filter(it=>(it.author+' '+it.title).toLowerCase().includes(q)));
}
async function loadFeed(topic,push,more=0,refresh=0){
  curTopic=topic; renderChips();
  const list=document.getElementById('list');
  if(!more) list.innerHTML='<div class="sub">Đang tải danh sách...</div>';
  const r=await fetch(apiBase()+'/feed?topic='+encodeURIComponent(topic)+(more?'&more=1':'')+(refresh?'&refresh=1':''));
  const d=await r.json();
  curItems=d.items||[];
  filterLocal();
  if(push){
    await cmd('jump',0);
    setMsg('Đã chuyển sang '+d.topicLabel+' — gửi lệnh phát lên M5!');
  }
  if(more) setMsg('Đã nạp thêm nội dung mới ('+curItems.length+')!');
}
async function refreshStatus(){
  try{
    const r=await fetch(apiBase()+'/remote'); const s=await r.json();
    sharpOn=(s.sharp!==false); renderSharpBtn();
    const pm=document.getElementById('p_mode');
    pm.textContent=s.cloudMode?'☁️ CLOUD 24/7':'💻 PC WEB DASHBOARD';
    const p5=document.getElementById('p_m5');
    p5.textContent=s.m5Online?('🟢 M5 đang xem '+(curApp==='yt'?'YouTube':'TikTok')):('🟡 Chờ M5 mở '+(curApp==='yt'?'YouTube':'TikTok'));
    p5.className='pill '+(s.m5Online?'on':'wait');
    document.getElementById('btn_stop').style.display=s.cloudMode?'none':'inline-block';
    document.getElementById('sync_key_lbl').textContent=s.syncKey||'';
    const bestUrl=s.publicUrl||window.location.origin||s.lanUrl||'';
    if(bestUrl && bestUrl!==curRemoteUrl){
      curRemoteUrl=bestUrl;
      document.getElementById('remote_url').textContent=bestUrl;
      if(bestUrl.startsWith('http')){
        const qr=document.getElementById('qr_img');
        qr.src='https://api.qrserver.com/v1/create-qr-code/?size=160x160&data='+encodeURIComponent(bestUrl);
        qr.style.display='block';
      }
    }
    const np=s.nowPlaying||{};
    previewActive=Boolean(np.active||np.hasPreview);
    if(np.author){
      document.getElementById('np_author').textContent=np.author;
      document.getElementById('np_title').textContent=np.title||'';
      document.getElementById('np_meta').textContent=(np.mode||'16fps')+' • '+(np.kb||0)+' KB/khung • '+(np.fps||15)+' fps';
      document.getElementById('np_badge').textContent=np.active?'🔴 ĐANG CHIẾU':'⏸ TẠM DỪNG';
      document.getElementById('np_prog').style.width=Math.min(100,Math.round((np.prog||0)/10))+'%';
    }
  }catch(e){}
}
function refreshPreview(){
  if(!previewActive) return;
  const img=document.getElementById('preview_img');
  const idle=document.getElementById('preview_idle');
  const next=new Image();
  next.onload=()=>{img.src=next.src;img.style.display='block';idle.style.display='none';};
  next.src=apiBase()+'/preview.jpg?t='+Date.now();
}
async function refreshLogs(){
  if(!logsVisible) return;
  try{
    const r=await fetch('/api/logs'); const d=await r.json();
    const el=document.getElementById('logs_box');
    const atBottom=(el.scrollHeight-el.scrollTop-el.clientHeight)<28;
    el.textContent=(d.logs||[]).join('\\n')||'Chưa có nhật ký.';
    if(atBottom) el.scrollTop=el.scrollHeight;
  }catch(e){}
}
function toggleLogs(){
  logsVisible=!logsVisible;
  document.getElementById('logs_box').style.display=logsVisible?'block':'none';
  if(logsVisible) refreshLogs();
}
async function sendOrPlay(){
  const u=document.getElementById('url').value.trim();
  if(!u){
    await cmd('jump',0);
    setMsg('Đã phát ngay mục đầu tiên lên M5!');
    return;
  }
  setMsg('Đang tìm / giải mã & đẩy video lên M5...');
  const r=await fetch(apiBase()+'/play_url',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({url:u})});
  const d=await r.json();
  setMsg(d.msg||(d.ok?'OK':'Lỗi'));
  if(d.ok){document.getElementById('url').value='';loadFeed(curTopic,0);}
}
async function cmd(c,idx=0){
  await fetch(apiBase()+'/cmd',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({cmd:c,idx})});
  setMsg('Đã gửi lệnh lên M5 — chuyển video ngay lập tức!');
}
async function forceSync(){
  setMsg('Đang đồng bộ lại địa chỉ máy chủ về M5...');
  const r=await fetch('/api/sync',{method:'POST'}); const d=await r.json();
  setMsg(d.ok?'Đã đồng bộ thành công về M5 ('+(d.url||'LAN')+')!':'Đồng bộ gặp lỗi, thử lại sau vài giây.');
}
async function stopServer(){
  if(!confirm('Tắt máy chủ trên máy tính này?')) return;
  await fetch('/api/shutdown',{method:'POST'});
  setMsg('Đã gửi lệnh tắt máy chủ. Bạn có thể đóng tab này.');
}
function copyRemote(){
  if(!curRemoteUrl) return;
  navigator.clipboard?.writeText(curRemoteUrl);
  setMsg('Đã sao chép link: '+curRemoteUrl);
}
function fmt(n){n=Number(n||0);if(n>=1e6)return (n/1e6).toFixed(1)+'M';if(n>=1e3)return (n/1e3).toFixed(1)+'K';return String(n);}
function setMsg(m){document.getElementById('msg').textContent=m;}
function esc(s){return String(s||'').replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));}
renderChips(); loadFeed('trending',0); refreshStatus(); refreshLogs();
setInterval(refreshStatus, 2500);
setInterval(refreshPreview, 750);
setInterval(refreshLogs, 3500);
</script>
</body>
</html>
"""


class TikTokHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        # Giu console gon gang
        pass

    def _send_json(self, code: int, obj: dict):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        qs = urllib.parse.parse_qs(parsed.query)

        if path == "/" or path == "/index.html":
            body = WEB_REMOTE_HTML.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return

        if path == "/health":
            self._send_json(200, {"ok": True, "cloud": FEED.cloud_mode, "region": "VN", "build": BUILD_TAG})
            return

        if path == "/api/logs":
            self._send_json(200, {"ok": True, "logs": get_recent_logs(80)})
            return

        if path == "/api/yt/preview.jpg":
            with YT_FEED.lock:
                frame_jpg = YT_FEED.latest_frame_jpg
            if not frame_jpg:
                self.send_response(204)
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self.send_response(200)
            self.send_header("Content-Type", "image/jpeg")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(frame_jpg)))
            self.end_headers()
            self.wfile.write(frame_jpg)
            return

        if path == "/api/preview.jpg":
            with FEED.lock:
                frame_jpg = FEED.latest_frame_jpg
            if not frame_jpg:
                self.send_response(204)
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self.send_response(200)
            self.send_header("Content-Type", "image/jpeg")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(frame_jpg)))
            self.end_headers()
            self.wfile.write(frame_jpg)
            return

        if path == "/api/ping":
            if "M5StickC" in (self.headers.get("User-Agent") or ""):
                FEED.mark_m5_seen()
            with FEED.lock:
                cnt = len(FEED.items)
                topic = FEED.topic
                m5_on = (time.time() - FEED.last_m5_ts) < 25.0
                pub_url = FEED.public_url
                cloud_m = FEED.cloud_mode
            self._send_json(200, {
                "ok": True,
                "region": "VN",
                "sharp": FEED.sharp_mode,
                "cloudMode": cloud_m,
                "audio": bool(FFMPEG_EXE),
                "count": cnt,
                "topic": topic,
                "m5Online": m5_on,
                "publicUrl": pub_url,
                "build": BUILD_TAG,
                "version": BUILD_TAG,
            })
            return

        if path == "/api/yt/remote":
            if "M5StickC" in (self.headers.get("User-Agent") or ""):
                YT_FEED.mark_m5_seen()
            self._send_json(200, YT_FEED.get_remote_status())
            return

        if path == "/api/yt/feed":
            if "M5StickC" in (self.headers.get("User-Agent") or ""):
                YT_FEED.mark_m5_seen()
            topic = (qs.get("topic") or [""])[0]
            q = (qs.get("q") or [""])[0]
            force = (qs.get("refresh") or ["0"])[0] == "1"
            more = (qs.get("more") or ["0"])[0] == "1"
            self._send_json(200, YT_FEED.get_feed(topic, q, force=force, more=more))
            return

        if path == "/api/yt/stream":
            YT_FEED.mark_m5_seen()
            topic = (qs.get("topic") or [""])[0]
            more = (qs.get("more") or ["0"])[0] == "1"
            idx = int((qs.get("idx") or ["0"])[0])
            rot = int((qs.get("rot") or ["1"])[0])     # Mac dinh ngang 16:9 (240x132)
            want_audio = (qs.get("audio") or ["0"])[0] == "1"
            fps = max(8, min(20, int((qs.get("fps") or ["16"])[0])))
            if not YT_FEED.items or more or (topic and topic != YT_FEED.topic):
                YT_FEED.get_feed(topic or YT_FEED.topic, more=more)
            with YT_FEED.lock:
                total_cnt = len(YT_FEED.items)
            if total_cnt <= 0:
                self._send_json(404, {"ok": False, "err": "Khong co phim"})
                return
            self._stream_yt_video(idx=idx % total_cnt, total_cnt=total_cnt, rot=rot,
                                  want_audio=want_audio, fps=fps)
            return

        if path == "/api/remote":
            if "M5StickC" in (self.headers.get("User-Agent") or ""):
                FEED.mark_m5_seen()
            self._send_json(200, FEED.get_remote_status())
            return

        if path == "/api/feed":
            if "M5StickC" in (self.headers.get("User-Agent") or ""):
                FEED.mark_m5_seen()
            topic = (qs.get("topic") or [""])[0]
            q = (qs.get("q") or [""])[0]
            force = (qs.get("refresh") or ["0"])[0] == "1"
            more = (qs.get("more") or ["0"])[0] == "1"
            self._send_json(200, FEED.get_feed(topic, q, force=force, more=more))
            return

        if path == "/api/stream":
            FEED.mark_m5_seen()
            topic = (qs.get("topic") or [""])[0]
            more = (qs.get("more") or ["0"])[0] == "1"
            idx = int((qs.get("idx") or ["0"])[0])
            rot = int((qs.get("rot") or ["0"])[0])   # 0=Portrait 135x238, 1=Landscape 240x133
            want_audio = (qs.get("audio") or ["0"])[0] == "1"
            fps = max(8, min(24, int((qs.get("fps") or ["16"])[0])))
            quality = max(22, min(65, int((qs.get("q") or ["44"])[0])))

            if not FEED.items or more or (topic and topic != FEED.topic):
                FEED.get_feed(topic or FEED.topic, more=more)
            with FEED.lock:
                total_cnt = len(FEED.items)
            if total_cnt <= 0:
                self._send_json(404, {"ok": False, "err": "Khong co video"})
                return
            actual_idx = idx % total_cnt

            # Video-Only FAST PATH: kiem tra .avm5p truoc (0% CPU, khong mo cv2!)
            if not want_audio:
                item = FEED.get_item(actual_idx)
                if not item:
                    self._send_json(404, {"ok": False, "err": "Khong co video"})
                    return
                self._stream_video_turbo(item, actual_idx=actual_idx, total_cnt=total_cnt, rot=rot, fps=fps)
                return

            chosen = None
            max_tries = min(3, total_cnt)
            for step in range(max_tries):
                cand_idx = (actual_idx + step) % total_cnt
                cand = FEED.get_item(cand_idx)
                if not cand:
                    continue
                local_mp4 = download_cached_mp4(cand)
                media_src = local_mp4 if local_mp4 else cand["play"]
                cap = cv2.VideoCapture(media_src, cv2.CAP_FFMPEG)
                if not cap.isOpened():
                    cap.release()
                    cap = cv2.VideoCapture(media_src)
                if cap.isOpened():
                    chosen = (cand, cand_idx, cap, media_src)
                    if step > 0:
                        log_event(f"[Stream] Tu bo qua video #{actual_idx} loi -> phat ngay #{cand_idx} {cand['author']}")
                    break
                cap.release()
                log_event(f"[Stream] Video #{cand_idx} khong mo duoc ({cand['author']}), thu video ke tiep...")
            if not chosen:
                self._send_json(502, {"ok": False, "err": "Khong mo duoc luong video"})
                return

            item, actual_idx, cap, media_src = chosen
            self._stream_video(item, actual_idx=actual_idx, total_cnt=total_cnt,
                               rot=rot, want_audio=want_audio, fps=fps, quality=quality,
                               cap=cap, media_src=media_src)
            return

        self._send_json(404, {"ok": False, "err": "Not found"})

    def do_POST(self):
        parsed = urllib.parse.urlparse(self.path)
        length = int(self.headers.get("Content-Length") or "0")
        raw = self.rfile.read(min(length, 8192)) if length > 0 else b"{}"
        try:
            data = json.loads(raw.decode("utf-8", errors="ignore") or "{}")
        except Exception:
            data = {}

        if parsed.path == "/api/yt/play_url":
            raw_in = data.get("url") or data.get("q") or ""
            ok, msg, item = YT_FEED.resolve_url_or_search_and_enqueue(raw_in)
            self._send_json(200 if ok else 400, {
                "ok": ok,
                "msg": msg,
                "author": item["author"] if item else "",
                "title": item["title"] if item else "",
            })
            return

        if parsed.path == "/api/yt/cmd":
            cmd = str(data.get("cmd") or "").strip().lower()
            idx = int(data.get("idx") or 0)
            if cmd in ("next", "prev", "jump"):
                YT_FEED.set_remote_cmd(cmd, idx)
                self._send_json(200, {"ok": True})
                return
            self._send_json(400, {"ok": False, "msg": "Lenh khong hop le"})
            return

        if parsed.path == "/api/play_url":
            ok, msg, item = FEED.resolve_url_and_enqueue(data.get("url", ""))
            self._send_json(200 if ok else 400, {
                "ok": ok,
                "msg": msg,
                "author": item["author"] if item else "",
                "title": item["title"] if item else "",
            })
            return

        if parsed.path == "/api/cmd":
            cmd = str(data.get("cmd") or "").strip().lower()
            idx = int(data.get("idx") or 0)
            if cmd == "sharp":
                FEED.set_sharp_mode(bool(data.get("on", True)))
                self._send_json(200, {"ok": True, "sharp": FEED.sharp_mode})
                return
            if cmd in ("next", "prev", "jump"):
                FEED.set_remote_cmd(cmd, idx)
                self._send_json(200, {"ok": True})
                return
            self._send_json(400, {"ok": False, "msg": "Lenh khong hop le"})
            return

        if parsed.path == "/api/sync":
            with FEED.lock:
                pub = FEED.public_url
                eip = FEED.edge_ip
                skey = FEED.sync_key
                cmode = FEED.cloud_mode
            if pub and not eip:
                host = urllib.parse.urlparse(pub).hostname or ""
                if host:
                    eip = resolve_doh_ipv4(host)
                    with FEED.lock:
                        FEED.edge_ip = eip
            ok = publish_tunnel_url(skey, pub, FEED.http_port, eip, cloud_mode=cmode)
            self._send_json(200, {"ok": ok, "url": pub, "cloud": cmode})
            return

        if parsed.path == "/api/shutdown":
            if FEED.cloud_mode:
                self._send_json(403, {"ok": False, "msg": "Khong the tat may chu o che do Cloud"})
                return
            self._send_json(200, {"ok": True, "msg": "Dang tat may chu..."})
            log_event("[Web] Nhan lenh tat may chu tu Web Dashboard")
            def _do_stop():
                time.sleep(0.25)
                if _SERVER_REF.get("stop_evt"):
                    _SERVER_REF["stop_evt"].set()
                if _SERVER_REF.get("httpd"):
                    _SERVER_REF["httpd"].shutdown()
            threading.Thread(target=_do_stop, daemon=True).start()
            return

        self._send_json(404, {"ok": False})

    def _enqueue_neighbors(self, item_id: str, rot: int, fps: int, delay_s: float = 0.0):
        def _do():
            if delay_s > 0:
                time.sleep(delay_s)
            with FEED.lock:
                cur_list = list(FEED.items)
            cur_pos = next((k for k, v in enumerate(cur_list) if v["id"] == item_id), -1)
            if cur_pos >= 0 and len(cur_list) > 1:
                for off in (1, 2):
                    if off < len(cur_list):
                        enqueue_pack_job(cur_list[(cur_pos + off) % len(cur_list)], rot=rot, fps=fps)
        if delay_s > 0:
            threading.Thread(target=_do, daemon=True).start()
        else:
            _do()

    def _send_stream_headers_and_meta(self, item: dict, actual_idx: int, total_cnt: int, fps: int, has_audio: int):
        try:
            self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except Exception:
            pass
        self.send_response(200)
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Cache-Control", "no-store, no-transform")
        self.send_header("X-Accel-Buffering", "no")
        self.send_header("Connection", "close")
        self.end_headers()
        hdr = b"AVM5" + struct.pack("<HBB", AUDIO_RATE, int(fps), int(has_audio))
        meta_bytes = json.dumps({
            "idx": actual_idx,
            "total": total_cnt,
            "author": item["author"],
            "title": compact_text(item["title"], 72),
            "likes": item["likes"],
            "comments": item["comments"],
            "dur": item["dur"],
        }, ensure_ascii=False).encode("utf-8")
        self.wfile.write(hdr + struct.pack("<BBHI", 5, 0, actual_idx, len(meta_bytes)) + meta_bytes)
        self.wfile.flush()

    def _check_and_send_remote_switch(self, start_seq: int, item_id: str) -> bool:
        if FEED.remote_seq == start_seq:
            return False
        st = FEED.get_remote_status()
        cmd = st.get("cmd")
        with FEED.lock:
            cur_list = list(FEED.items)
        total_cnt = max(1, len(cur_list))
        if cmd == "jump":
            target_idx = max(0, min(total_cnt - 1, int(st.get("idx") or 0)))
        elif cmd == "prev":
            cur_pos = next((k for k, v in enumerate(cur_list) if v["id"] == item_id), 0)
            target_idx = (cur_pos - 1) % total_cnt
        else:
            cur_pos = next((k for k, v in enumerate(cur_list) if v["id"] == item_id), 0)
            target_idx = (cur_pos + 1) % total_cnt
        self.wfile.write(struct.pack("<BBHI", 4, 0, target_idx, 0))
        self.wfile.flush()
        log_event(f"[Stream] Web chuyen video -> idx={target_idx}")
        return True

    def _stream_yt_video(self, idx: int, total_cnt: int, rot: int, want_audio: bool, fps: int):
        if not FFMPEG_EXE:
            self._send_json(500, {"ok": False, "err": "Thieu ffmpeg"})
            return

        target_w, target_h = (240, 132) if int(rot) == 1 else (134, 238)
        pipe_fps = 14 if IS_LOW_CPU else (12 if want_audio else min(16, int(fps)))
        max_jpg = CLOUD_MAX_JPEG_BYTES if (FEED.cloud_mode or IS_LOW_CPU) else TURBO_MAX_JPEG_BYTES
        qv = "14" if IS_LOW_CPU else "12"
        creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0

        chosen = None
        proc = None
        first_jpg = b""
        buf = bytearray()
        max_tries = min(5, total_cnt)
        saw_geo_vn = False

        for step in range(max_tries):
            cand_idx = (idx + step) % total_cnt
            cand = YT_FEED.get_item(cand_idx)
            if not cand:
                continue
            v_url, a_url, ff_hdrs = YT_FEED.resolve_media_urls(cand, want_audio=want_audio)
            if not v_url:
                if YT_FEED.last_resolve_err == "geo_vn":
                    saw_geo_vn = True
                continue
            if not ff_hdrs:
                is_dm = (cand.get("src") == "dm") or ("dmcdn.net" in v_url) or ("dailymotion" in v_url)
                ff_hdrs = DM_FFMPEG_HEADERS if is_dm else f"User-Agent: {DM_UA}\r\n"

            ff_threads = "1" if IS_LOW_CPU else "2"
            cmd = [
                FFMPEG_EXE, "-hide_banner", "-loglevel", "warning", "-threads", ff_threads,
                "-fflags", "+nobuffer+discardcorrupt",
            ]
            if v_url.startswith("http"):
                cmd += ["-headers", ff_hdrs]
                if ".m3u8" not in v_url.lower():
                    cmd += ["-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "2"]
            cmd += [
                "-i", v_url, "-an",
                "-vf", (
                    f"fps={pipe_fps},scale={target_w}:{target_h}:force_original_aspect_ratio=decrease:"
                    f"flags=fast_bilinear,pad={target_w}:{target_h}:(ow-iw)/2:(oh-ih)/2"
                ),
                "-pix_fmt", "yuvj420p", "-c:v", "mjpeg", "-q:v", qv,
                "-f", "image2pipe", "pipe:1",
            ]
            try:
                cand_proc = subprocess.Popen(
                    cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                    bufsize=32768, creationflags=creationflags
                )
            except Exception as e:
                log_event(f"[YT Stream] Loi mo ffmpeg: {e}")
                continue

            # ZERO-FRAME GUARD: Cho khung JPEG hop le dau tien (toi da 12s) TRUOC KHI gui HTTP 200!
            q_first: queue.Queue = queue.Queue(maxsize=4)
            cand_buf = bytearray()

            def _wait_frame0(p_ref, q_ref):
                local_b = bytearray()
                try:
                    while True:
                        ch = p_ref.stdout.read(4096)
                        if not ch:
                            q_ref.put(("eof", b""))
                            break
                        local_b.extend(ch)
                        jpegs = _extract_jpegs_from_buf(local_b)
                        if jpegs:
                            q_ref.put(("ok", (jpegs, local_b)))
                            break
                except Exception:
                    q_ref.put(("eof", b""))

            threading.Thread(target=_wait_frame0, args=(cand_proc, q_first), daemon=True).start()
            got_ok = False
            try:
                kind, val = q_first.get(timeout=12.0)
                if kind == "ok":
                    jlist, rem_b = val
                    for rj in jlist:
                        cj = cap_jpeg_bytes(rj, max_jpg)
                        if cj and len(cj) > 100:
                            first_jpg = cj
                            got_ok = True
                            break
                    buf = rem_b
            except queue.Empty:
                pass

            if got_ok:
                chosen = (cand, cand_idx, v_url, a_url, ff_hdrs)
                proc = cand_proc
                if step > 0:
                    log_event(f"[YT Stream] Bo qua tap #{idx} loi -> phat #{cand_idx} {cand['title'][:45]}")
                break

            # That bai 0 frame -> doc stderr chan doan & loai khoi pool
            try:
                cand_proc.terminate()
                err_out = (cand_proc.stderr.read(320) or b"").decode("utf-8", "ignore").strip().replace("\r", " ").replace("\n", " | ")
            except Exception:
                err_out = ""
            log_event(f"[YT Stream] Bo qua {cand['title'][:36]} (0f): {err_out[:180]}")
            YT_FEED.dead_ids.add(str(cand.get("id") or ""))

        if not chosen or proc is None or not first_jpg:
            msg = (
                "POPS Kids chi xem tu IP VN - Bat open_tiktok_web.vbs tren PC"
                if (FEED.cloud_mode or saw_geo_vn)
                else "Khong mo duoc luong POPS Kids"
            )
            self._send_json(503, {"ok": False, "err": msg})
            return

        item, actual_idx, v_url, a_url, ff_hdrs = chosen
        dur_sec = max(10.0, float(item.get("dur") or 600.0))

        # Pre-resolve tap ke tiep o nen
        def _pre_resolve_next():
            time.sleep(4.0 if IS_LOW_CPU else 0.4)
            with YT_FEED.lock:
                cur_list = list(YT_FEED.items)
            if len(cur_list) > 1:
                nxt = cur_list[(actual_idx + 1) % len(cur_list)]
                YT_FEED.resolve_media_urls(nxt, want_audio=False)
        threading.Thread(target=_pre_resolve_next, daemon=True).start()

        stop_evt = threading.Event()
        audio_q = queue.Queue(maxsize=4 if (FEED.cloud_mode or IS_LOW_CPU) else 8)
        ff_audio_proc = None
        if want_audio:
            ff_audio_proc = start_ffmpeg_audio_reader(a_url or v_url, stop_evt, audio_q, http_headers=ff_hdrs)
            if ff_audio_proc:
                tw = time.monotonic()
                while audio_q.empty() and (time.monotonic() - tw < 0.9):
                    time.sleep(0.01)

        switched = False
        frames_sent = 0
        total_bytes = 0
        audio_done = (ff_audio_proc is None)
        with _active_stream_guard():
            try:
                self._send_stream_headers_and_meta(item, actual_idx, total_cnt, pipe_fps,
                                                   1 if (want_audio and ff_audio_proc) else 0)
                # Gui ngay Frame 0 da xac thuc!
                self.wfile.write(struct.pack("<BBHI", 1, 0, 1, len(first_jpg)) + first_jpg)
                self.wfile.flush()
                frames_sent = 1
                total_bytes = len(first_jpg)
                YT_FEED.update_preview(first_jpg, item["author"], item["title"],
                                       f"YT-{pipe_fps}fps", pipe_fps, 1)
                log_event(f"[YT LIVE] [{item.get('author','YT')}] {item['title'][:46]} ({target_w}x{target_h}, {pipe_fps}fps, f0={len(first_jpg)}B, audio={int(bool(ff_audio_proc))})")

                frame_period = 1.0 / float(pipe_fps)
                t0 = time.monotonic()
                next_t = t0 + frame_period
                start_seq = YT_FEED.remote_seq
                eof_pipe = False

                def _check_yt_switch() -> bool:
                    if YT_FEED.remote_seq == start_seq:
                        return False
                    st = YT_FEED.get_remote_status()
                    c = st.get("cmd")
                    with YT_FEED.lock:
                        cur_list = list(YT_FEED.items)
                    tot = max(1, len(cur_list))
                    if c == "jump":
                        tgt = max(0, min(tot - 1, int(st.get("idx") or 0)))
                    elif c == "prev":
                        tgt = (actual_idx - 1) % tot
                    else:
                        tgt = (actual_idx + 1) % tot
                    self.wfile.write(struct.pack("<BBHI", 4, 0, tgt, 0))
                    self.wfile.flush()
                    log_event(f"[YT Stream] Web chuyen tap -> idx={tgt}")
                    return True

                while not switched:
                    if _check_yt_switch():
                        switched = True
                        break
                    chunk = proc.stdout.read(8192)
                    if chunk:
                        buf.extend(chunk)
                    else:
                        eof_pipe = True
                    for raw_jpg in _extract_jpegs_from_buf(buf):
                        if _check_yt_switch():
                            switched = True
                            break
                        jpg = cap_jpeg_bytes(raw_jpg, max_jpg)
                        if not jpg:
                            continue
                        now = time.monotonic()
                        if now < next_t:
                            time.sleep(next_t - now)
                        elapsed = time.monotonic() - t0
                        prog_pm = max(0, min(1000, int((elapsed / dur_sec) * 1000.0)))
                        out_buf = bytearray(struct.pack("<BBHI", 1, 0, prog_pm, len(jpg)))
                        out_buf.extend(jpg)
                        sent_a = 0
                        while not audio_done and sent_a < 2:
                            try:
                                achunk = audio_q.get_nowait()
                            except queue.Empty:
                                break
                            if achunk is None:
                                audio_done = True
                                break
                            out_buf.extend(struct.pack("<BBHI", 2, 0, prog_pm, len(achunk)))
                            out_buf.extend(achunk)
                            sent_a += 1
                        self.wfile.write(out_buf)
                        self.wfile.flush()
                        frames_sent += 1
                        total_bytes += len(jpg)
                        if frames_sent % 8 == 0:
                            YT_FEED.update_preview(jpg, item["author"], item["title"],
                                                   f"YT-{pipe_fps}fps", pipe_fps, prog_pm)
                        next_t = max(next_t + frame_period, time.monotonic() + frame_period * 0.65)
                    if eof_pipe:
                        break

                if not switched:
                    self.wfile.write(struct.pack("<BBHI", 3, 0, 1000, 0))
                    self.wfile.flush()
                    avg_b = total_bytes // max(1, frames_sent)
                    log_event(f"[YT XONG] {item['title'][:40]} ({frames_sent}f, avg={avg_b}B)")
            except (BrokenPipeError, ConnectionResetError, OSError):
                pass
            except Exception as e:
                log_event(f"[YT Stream] Loi: {e}")
            finally:
                stop_evt.set()
                try:
                    proc.terminate()
                except Exception:
                    pass
                if ff_audio_proc is not None:
                    try:
                        ff_audio_proc.terminate()
                    except Exception:
                        pass
                YT_FEED.clear_now_playing()

    def _stream_video_turbo(self, item: dict, actual_idx: int, total_cnt: int, rot: int, fps: int):
        target_w, target_h = (240, 132) if int(rot) == 1 else (134, 238)
        target_fps = max(8, min(20, int(fps)))
        max_jpg = CLOUD_MAX_JPEG_BYTES if (FEED.cloud_mode or IS_LOW_CPU) else TURBO_MAX_JPEG_BYTES
        p_path = pack_path_for(item, rot=rot, fps=target_fps)

        # 1) CACHE HIT: 0% CPU streaming tu .avm5p da encode san!
        cached_fps, cached_frames = load_avm5_pack(p_path)
        if cached_frames:
            use_fps = cached_fps if cached_fps > 0 else target_fps
            self._enqueue_neighbors(item["id"], rot=rot, fps=target_fps, delay_s=4.0 if IS_LOW_CPU else 0.3)
            with _active_stream_guard():
                try:
                    self._send_stream_headers_and_meta(item, actual_idx, total_cnt, use_fps, 0)
                    avg_b = sum(len(x) for x in cached_frames) // max(1, len(cached_frames))
                    log_event(f"[Turbo HIT] [{item.get('region','VN')}] {item['author']} ({len(cached_frames)}f @ {use_fps}fps, avg={avg_b}B)")
                    frame_period = 1.0 / float(use_fps)
                    t0 = time.monotonic()
                    next_t = t0
                    start_seq = FEED.remote_seq
                    switched = False
                    n_frames = len(cached_frames)
                    for i, jpg in enumerate(cached_frames):
                        if self._check_and_send_remote_switch(start_seq, item["id"]):
                            switched = True
                            break
                        now = time.monotonic()
                        if now < next_t:
                            time.sleep(next_t - now)
                        prog_pm = max(0, min(1000, int(((i + 1) / float(n_frames)) * 1000.0)))
                        self.wfile.write(struct.pack("<BBHI", 1, 0, prog_pm, len(jpg)) + jpg)
                        self.wfile.flush()
                        if i == 0 or (i % 6 == 0):
                            FEED.update_preview(jpg, item["author"], item["title"], f"PACK-{use_fps}fps", use_fps, prog_pm)
                        next_t = max(next_t + frame_period, time.monotonic() + frame_period * 0.65)
                    if not switched:
                        self.wfile.write(struct.pack("<BBHI", 3, 0, 1000, 0))
                        self.wfile.flush()
                except (BrokenPipeError, ConnectionResetError, OSError):
                    pass
                finally:
                    FEED.clear_now_playing()
            return

        # 2) CACHE MISS: stream truc tiep qua 1 tien trinh ffmpeg MJPEG sieu nhe, dong thoi luu .avm5p cho lan sau!
        if FFMPEG_EXE:
            pipe_fps = 14 if IS_LOW_CPU else target_fps
            self._enqueue_neighbors(item["id"], rot=rot, fps=target_fps, delay_s=2.5 if IS_LOW_CPU else 0.3)
            with FEED.lock:
                cur_list = list(FEED.items)
            chosen = None
            for step in range(min(3, max(1, len(cur_list)))):
                cand_idx = (actual_idx + step) % max(1, len(cur_list))
                cand = FEED.get_item(cand_idx) if cur_list else item
                if not cand:
                    continue
                local_mp4 = download_cached_mp4(cand)
                media_src = local_mp4 if local_mp4 else cand.get("play", "")
                if media_src:
                    chosen = (cand, cand_idx, media_src)
                    if step > 0:
                        log_event(f"[Turbo] Tu bo qua video #{actual_idx} loi -> phat #{cand_idx} {cand['author']}")
                    break
            if not chosen:
                self._send_json(502, {"ok": False, "err": "Khong tai duoc video"})
                return

            item, actual_idx, media_src = chosen
            qv = "14" if IS_LOW_CPU else "12"
            cmd = [
                FFMPEG_EXE, "-hide_banner", "-loglevel", "error", "-threads", "1",
                "-i", media_src, "-an",
                "-vf", f"fps={pipe_fps},scale={target_w}:{target_h}:force_original_aspect_ratio=increase:flags=fast_bilinear,crop={target_w}:{target_h}",
                "-pix_fmt", "yuvj420p", "-c:v", "mjpeg", "-q:v", qv,
                "-f", "image2pipe", "pipe:1",
            ]
            creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
            try:
                proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                        bufsize=32768, creationflags=creationflags)
            except Exception as e:
                log_event(f"[Turbo] Khong mo duoc ffmpeg: {e}")
                self._stream_video(item, actual_idx=actual_idx, total_cnt=total_cnt,
                                   rot=rot, want_audio=False, fps=pipe_fps, quality=36)
                return

            dur_sec = max(1.0, float(item.get("dur") or 15.0))
            saved_frames: list[bytes] = []
            max_save = target_fps * 20
            switched = False
            frames_sent = 0
            total_bytes = 0
            _guard = _active_stream_guard()
            _guard.__enter__()
            try:
                self._send_stream_headers_and_meta(item, actual_idx, total_cnt, pipe_fps, 0)
                log_event(f"[Turbo LIVE] [{item.get('region','VN')}] {item['author']} ({target_w}x{target_h}, {pipe_fps}fps, video-only)")
                buf = bytearray()
                frame_period = 1.0 / float(pipe_fps)
                t0 = time.monotonic()
                next_t = t0
                start_seq = FEED.remote_seq
                eof_pipe = False
                while not switched:
                    if self._check_and_send_remote_switch(start_seq, item["id"]):
                        switched = True
                        break
                    chunk = proc.stdout.read(8192)
                    if chunk:
                        buf.extend(chunk)
                    else:
                        eof_pipe = True
                    jpegs = _extract_jpegs_from_buf(buf)
                    for raw_jpg in jpegs:
                        if self._check_and_send_remote_switch(start_seq, item["id"]):
                            switched = True
                            break
                        jpg = cap_jpeg_bytes(raw_jpg, max_jpg)
                        if not jpg:
                            continue
                        now = time.monotonic()
                        if now < next_t:
                            time.sleep(next_t - now)
                        elapsed = time.monotonic() - t0
                        prog_pm = max(0, min(1000, int((elapsed / dur_sec) * 1000.0)))
                        self.wfile.write(struct.pack("<BBHI", 1, 0, prog_pm, len(jpg)) + jpg)
                        self.wfile.flush()
                        frames_sent += 1
                        total_bytes += len(jpg)
                        if len(saved_frames) < max_save:
                            saved_frames.append(jpg)
                        if frames_sent == 1 or (frames_sent % 6 == 0):
                            FEED.update_preview(jpg, item["author"], item["title"], f"LIVE-{pipe_fps}fps", pipe_fps, prog_pm)
                        next_t = max(next_t + frame_period, time.monotonic() + frame_period * 0.65)
                    if eof_pipe:
                        break
                if not switched:
                    self.wfile.write(struct.pack("<BBHI", 3, 0, 1000, 0))
                    self.wfile.flush()
                    avg_b = total_bytes // max(1, frames_sent)
                    log_event(f"[Turbo XONG] {item['author']} ({frames_sent}f, avg={avg_b}B)")
                    if 10 <= len(saved_frames) <= max_save:
                        save_p = pack_path_for(item, rot=rot, fps=target_fps)
                        save_avm5_pack(save_p, pipe_fps, saved_frames)
            except (BrokenPipeError, ConnectionResetError, OSError):
                pass
            except Exception as e:
                log_event(f"[Turbo] Loi stream: {e}")
            finally:
                try:
                    proc.terminate()
                except Exception:
                    pass
                FEED.clear_now_playing()
                _guard.__exit__(None, None, None)
            return

        # Fallback cuoi neu he thong khong co ffmpeg
        self._stream_video(item, actual_idx=actual_idx, total_cnt=total_cnt,
                           rot=rot, want_audio=False, fps=target_fps, quality=36)

    def _stream_video(self, item: dict, actual_idx: int, total_cnt: int,
                      rot: int, want_audio: bool, fps: int, quality: int,
                      cap=None, media_src: str = ""):
        target_w, target_h = (240, 132) if rot == 1 else (134, 238)
        if IS_LOW_CPU:
            fps = min(fps, 10)
        elif FEED.cloud_mode:
            fps = min(fps, 12)
        else:
            fps = min(fps, 15)
        use_audio = bool(want_audio and FFMPEG_EXE)

        if cap is None:
            local_mp4 = download_cached_mp4(item)
            media_src = local_mp4 if local_mp4 else item["play"]
            cap = cv2.VideoCapture(media_src, cv2.CAP_FFMPEG)
            if not cap.isOpened():
                cap.release()
                cap = cv2.VideoCapture(media_src)
            if not cap.isOpened():
                cap.release()
                log_event(f"[Stream] Khong mo duoc video: {item['author']}")
                self._send_json(502, {"ok": False, "err": "Khong mo duoc luong video"})
                return

        src_fps = cap.get(cv2.CAP_PROP_FPS) or 30.0
        if src_fps < 5 or src_fps > 120:
            src_fps = 30.0
        total_frames = int(cap.get(cv2.CAP_PROP_FRAME_COUNT) or 0)
        dur_sec = max(1.0, float(item.get("dur") or (total_frames / src_fps if total_frames > 0 else 15.0)))

        stop_evt = threading.Event()
        audio_q = queue.Queue(maxsize=4 if (FEED.cloud_mode or IS_LOW_CPU) else 10)
        ff_proc = None
        if use_audio:
            ff_proc = start_ffmpeg_audio_reader(media_src, stop_evt, audio_q)
            if ff_proc:
                # Cho chunk PCM dau tien (toi da 0.9s) de hinh & tieng dong bo ngay frame 0!
                t_wait = time.monotonic()
                while audio_q.empty() and (time.monotonic() - t_wait < 0.9):
                    time.sleep(0.01)

        _sv_guard = _active_stream_guard()
        _sv_guard.__enter__()
        try:
            try:
                self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except Exception:
                pass

            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Cache-Control", "no-store, no-transform")
            self.send_header("X-Accel-Buffering", "no")
            self.send_header("Connection", "close")
            self.end_headers()

            # Header 8 byte: "AVM5" + audio_rate(u16) + fps(u8) + has_audio(u8)
            hdr = b"AVM5" + struct.pack("<HBB", AUDIO_RATE, fps, 1 if (use_audio and ff_proc) else 0)
            self.wfile.write(hdr)

            # Goi pkt_type=5 (META JSON) ngay dau stream de M5 khong can goi /api/feed rieng!
            meta_bytes = json.dumps({
                "idx": actual_idx,
                "total": total_cnt,
                "author": item["author"],
                "title": compact_text(item["title"], 72),
                "likes": item["likes"],
                "comments": item["comments"],
                "dur": item["dur"],
            }, ensure_ascii=False).encode("utf-8")
            self.wfile.write(struct.pack("<BBHI", 5, 0, actual_idx, len(meta_bytes)) + meta_bytes)
            self.wfile.flush()

            sharp_on = FEED.sharp_mode
            clahe = cv2.createCLAHE(clipLimit=1.35, tileGridSize=(4, 4)) if (sharp_on and not IS_LOW_CPU) else None
            encoder = AdaptiveJpegEncoder(sharp_mode=sharp_on)
            log_event(
                f"[Stream] BAT DAU [{item.get('region','VN')}] {item['author']} "
                f"({target_w}x{target_h}, {fps}fps, {'HD-SMOOTH' if sharp_on else 'LITE'}, audio={int(bool(ff_proc))})"
            )

            # Tai truoc video ke tiep o nen (tren Cloud doi 3s de khong tranh CPU voi frame 0-20!)
            try:
                cur_list = FEED.items
                cur_pos = next((k for k, v in enumerate(cur_list) if v["id"] == item["id"]), -1)
                if cur_pos >= 0 and len(cur_list) > 1:
                    nxt = dict(cur_list[(cur_pos + 1) % len(cur_list)])
                    if FEED.cloud_mode or IS_LOW_CPU:
                        def _delayed_prefetch(target_item, evt):
                            if not evt.wait(3.0):
                                download_cached_mp4(target_item)
                        threading.Thread(target=_delayed_prefetch, args=(nxt, stop_evt), daemon=True).start()
                    else:
                        threading.Thread(target=download_cached_mp4, args=(nxt,), daemon=True).start()
            except Exception:
                pass

            frame_period = 1.0 / float(fps)
            t0 = time.monotonic()
            next_vid_t = t0
            src_pos = 0
            frames_sent = 0
            total_jpg_bytes = 0
            audio_done = (ff_proc is None)
            start_seq = FEED.remote_seq
            switched_remote = False

            def append_audio(out_buf: bytearray, prog_pm: int, max_chunks: int = 2):
                nonlocal audio_done
                sent = 0
                while not audio_done and sent < max_chunks:
                    try:
                        chunk = audio_q.get_nowait()
                    except queue.Empty:
                        break
                    if chunk is None:
                        audio_done = True
                        break
                    out_buf.extend(struct.pack("<BBHI", 2, 0, prog_pm, len(chunk)))
                    out_buf.extend(chunk)
                    sent += 1

            while True:
                # Neu Web vua bam "▶ Phat", day goi lenh pkt_type=4 ngay lap tuc (<100ms)!
                if FEED.remote_seq != start_seq:
                    st = FEED.get_remote_status()
                    cmd = st.get("cmd")
                    total_cnt = max(1, len(FEED.items))
                    if cmd == "jump":
                        target_idx = max(0, min(total_cnt - 1, int(st.get("idx") or 0)))
                    elif cmd == "prev":
                        cur_pos = next((k for k, v in enumerate(FEED.items) if v["id"] == item["id"]), 0)
                        target_idx = (cur_pos - 1) % total_cnt
                    else:
                        cur_pos = next((k for k, v in enumerate(FEED.items) if v["id"] == item["id"]), 0)
                        target_idx = (cur_pos + 1) % total_cnt
                    self.wfile.write(struct.pack("<BBHI", 4, 0, target_idx, 0))
                    self.wfile.flush()
                    switched_remote = True
                    log_event(f"[Stream] Web chuyen video -> idx={target_idx}")
                    break

                now = time.monotonic()
                if now < next_vid_t:
                    sleep_s = min(0.015, next_vid_t - now)
                    if sleep_s > 0:
                        time.sleep(sleep_s)
                    continue

                elapsed = now - t0
                prog_pm = max(0, min(1000, int((elapsed / dur_sec) * 1000.0)))

                # Bo qua khung nguon thua de video bam sat thoi gian thuc
                target_src_idx = int(elapsed * src_fps)
                while src_pos < target_src_idx - 1:
                    if not cap.grab():
                        break
                    src_pos += 1

                ok, frame = cap.read()
                src_pos += 1
                if not ok or frame is None:
                    break

                # Gom chung JPEG + toi da 2 chunk PCM vao 1 buffer va flush 1 lan duy nhat moi frame!
                tick_buf = bytearray()
                resized = crop_and_enhance(frame, target_w, target_h, clahe=clahe, sharp_mode=sharp_on)
                jpg = encoder.encode(resized)
                if jpg:
                    tick_buf.extend(struct.pack("<BBHI", 1, 0, prog_pm, len(jpg)))
                    tick_buf.extend(jpg)
                    frames_sent += 1
                    total_jpg_bytes += len(jpg)
                    if frames_sent == 1 or (frames_sent % 4 == 0):
                        FEED.update_preview(jpg, item["author"], item["title"], encoder.last_tag, fps, prog_pm)

                append_audio(tick_buf, prog_pm, max_chunks=2)
                if tick_buf:
                    self.wfile.write(tick_buf)
                    self.wfile.flush()

                # Nhip monotonic deu dan: khong bao gio ban 2 khung sat nhau 4-14ms sau khi CPU khuc khich!
                now_after = time.monotonic()
                next_vid_t = max(next_vid_t + frame_period, now_after + frame_period * 0.72)

            if not switched_remote:
                # Gui EOF packet (type=3)
                self.wfile.write(struct.pack("<BBHI", 3, 0, 1000, 0))
                self.wfile.flush()
                avg_kb = (total_jpg_bytes / max(1, frames_sent)) / 1024.0
                log_event(f"[Stream] XONG {item['author']} ({frames_sent} frames, avg={avg_kb:.1f}KB, mode={encoder.last_tag})")
        except (BrokenPipeError, ConnectionResetError, OSError):
            pass
        except Exception as e:
            log_event(f"[Stream] Loi stream: {e}")
        finally:
            stop_evt.set()
            FEED.clear_now_playing()
            cap.release()
            if ff_proc is not None:
                try:
                    ff_proc.terminate()
                except Exception:
                    pass
            _sv_guard.__exit__(None, None, None)


def udp_discovery_loop(http_port: int, stop_evt: threading.Event):
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    try:
        sock.bind(("0.0.0.0", DISCOVERY_PORT))
    except Exception as e:
        print(f"[UDP] Khong bind duoc port {DISCOVERY_PORT}: {e}")
        return
    sock.settimeout(0.5)
    print(f"[UDP] Auto-discovery san sang tren port {DISCOVERY_PORT}")
    while not stop_evt.is_set():
        try:
            data, addr = sock.recvfrom(256)
        except socket.timeout:
            continue
        except Exception:
            break
        if data and data.startswith(DISCOVERY_MAGIC):
            lan_ip = get_lan_ip()
            reply = json.dumps({
                "ok": True,
                "url": f"http://{lan_ip}:{http_port}",
                "audio": bool(FFMPEG_EXE),
                "version": "1.0",
            }).encode("utf-8")
            try:
                sock.sendto(reply, addr)
            except Exception:
                pass
    sock.close()


def load_or_create_sync_key(override_key: str = "") -> str:
    if override_key and override_key.strip():
        return override_key.strip()
    env_key = (os.environ.get("SYNC_KEY") or "").strip()
    if env_key:
        return env_key
    try:
        if os.path.exists(SYNC_KEY_FILE):
            with open(SYNC_KEY_FILE, "r", encoding="utf-8") as f:
                k = f.read().strip()
                if k:
                    return k
        with open(SYNC_KEY_FILE, "w", encoding="utf-8") as f:
            f.write(DEFAULT_SYNC_KEY)
    except Exception:
        pass
    return DEFAULT_SYNC_KEY


def publish_tunnel_url(sync_key: str, tunnel_url: str, port: int = DEFAULT_HTTP_PORT,
                       cf_ip: str = "", cloud_mode: bool = False,
                       return_status: bool = False):
    data_obj = {
        "audio": bool(FFMPEG_EXE),
        "ts": int(time.time()),
    }
    if cloud_mode:
        data_obj["cloud"] = True
    else:
        data_obj["lan"] = f"http://{get_lan_ip()}:{port}"
    if tunnel_url:
        data_obj["url"] = tunnel_url
    if cf_ip:
        data_obj["ip"] = cf_ip
    payload = json.dumps(data_obj)
    try:
        r = requests.post(
            f"{NTFY_BASE}/{sync_key}",
            data=payload.encode("utf-8"),
            headers={"Title": "M5TikTok", "Content-Type": "text/plain"},
            timeout=8,
        )
        ok = (200 <= r.status_code < 300)
        if ok:
            mode_lbl = "CLOUD 24/7" if cloud_mode else "LAN+TuXa"
            log_event(f"[CloudSync] Da dong bo {mode_lbl}{'+IP' if cf_ip else ''} len M5 (ntfy/{sync_key})")
        elif r.status_code == 429 and cloud_mode:
            log_event(
                f"[CloudSync] URL co dinh san sang: {tunnel_url} "
                f"(tat ntfy do IP Render dung chung)"
            )
        else:
            log_event(f"[CloudSync] Gui ntfy loi HTTP {r.status_code}")
        return (ok, r.status_code) if return_status else ok
    except Exception as e:
        log_event(f"[CloudSync] Loi gui ntfy: {e}")
        return (False, 0) if return_status else False


def cloud_sync_loop(sync_key: str, public_url: str, port: int, stop_evt: threading.Event):
    """Vong lap dong bo tu dong khi chay 24/7 tren Hugging Face Spaces / Render / Docker Cloud."""
    host = urllib.parse.urlparse(public_url).hostname or ""
    next_pub_ts = 0.0
    while not stop_evt.is_set():
        now = time.time()
        if now >= next_pub_ts:
            edge_ip = resolve_doh_ipv4(host) if host else ""
            with FEED.lock:
                FEED.edge_ip = edge_ip
            ok, status_code = publish_tunnel_url(
                sync_key, public_url, port, edge_ip, cloud_mode=True, return_status=True
            )
            if ok:
                next_pub_ts = now + 180.0
            elif status_code == 429:
                # Render IP dung chung bi ntfy gioi han -> dung han vong lap de sach log, M5 da co URL co dinh
                return
            else:
                next_pub_ts = now + 15.0
        time.sleep(2.0)


def resolve_doh_ipv4(host: str) -> str:
    try:
        dr = requests.get(
            f"https://1.1.1.1/dns-query?name={host}&type=A",
            headers={"Accept": "application/dns-json"},
            timeout=4,
        )
        answers = dr.json().get("Answer") or []
        for a in answers:
            if a.get("type") == 1 and a.get("data"):
                return str(a["data"]).strip()
    except Exception:
        pass
    return ""


def verify_url_via_doh(url: str) -> tuple[bool, str]:
    """Xac thuc tunnel HTTPS qua DNS 1.1.1.1 (DoH) va tra ve (ok, cf_ipv4)."""
    parsed = urllib.parse.urlparse(url)
    host = parsed.hostname or ""
    if not host:
        return False, ""
    cf_ip = resolve_doh_ipv4(host)
    # 1. Thu requests binh thuong truoc
    try:
        r = requests.get(f"{url}/api/ping", timeout=4)
        if r.status_code == 200 and r.json().get("ok"):
            if not cf_ip:
                try:
                    cf_ip = socket.gethostbyname(host)
                except Exception:
                    pass
            return True, cf_ip
    except Exception:
        pass
    # 2. Fallback: ket noi truc tiep IP tu DoH co SNI
    if not cf_ip:
        return False, ""
    try:
        import http.client
        import ssl
        ctx = ssl.create_default_context()
        raw_sock = socket.create_connection((cf_ip, 443), timeout=5)
        tls_sock = ctx.wrap_socket(raw_sock, server_hostname=host)
        conn = http.client.HTTPSConnection(host, 443, timeout=5, context=ctx)
        conn.sock = tls_sock
        conn.request("GET", "/api/ping", headers={"Host": host, "Connection": "close"})
        resp = conn.getresponse()
        body = resp.read().decode("utf-8", errors="ignore")
        conn.close()
        ok = resp.status == 200 and '"ok": true' in body.lower().replace('"ok":true', '"ok": true')
        return ok, cf_ip
    except Exception:
        return False, cf_ip


class CloudTunnelManager:
    """Tu dong mo Cloudflare HTTPS Tunnel + xac thuc + dong bo ntfy.sh + tu restart khi dut."""

    def __init__(self, port: int, sync_key: str, stop_evt: threading.Event):
        self.port = port
        self.sync_key = sync_key
        self.stop_evt = stop_evt
        self.public_url = ""
        self.cf_ip = ""
        self.proc = None
        self._thread = None

    def start(self):
        cf = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cloudflared.exe")
        if not os.path.exists(cf):
            print("[Tunnel] Khong thay tools\\cloudflared.exe — chi chay che do LAN!")
            return
        self._thread = threading.Thread(target=self._run_loop, args=(cf,), daemon=True)
        self._thread.start()

    def stop(self):
        if self.proc:
            try:
                self.proc.terminate()
            except Exception:
                pass

    def _run_loop(self, cf_path: str):
        pat = re.compile(r"https://[a-zA-Z0-9-]+\.trycloudflare\.com")
        while not self.stop_evt.is_set():
            try:
                self.public_url = ""
                creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
                self.proc = subprocess.Popen(
                    [
                        cf_path, "tunnel",
                        "--no-autoupdate",
                        "--protocol", "http2",
                        "--url", f"http://127.0.0.1:{self.port}",
                    ],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                    encoding="utf-8",
                    errors="ignore",
                    creationflags=creationflags,
                )
                print("[Tunnel] Dang mo ket noi tu xa Cloudflare HTTPS...")
                url_ready = threading.Event()
                last_pub = [0.0]

                def republisher():
                    while not self.stop_evt.is_set() and self.proc and self.proc.poll() is None:
                        if url_ready.is_set() and self.public_url and (time.time() - last_pub[0] >= 90.0):
                            if publish_tunnel_url(self.sync_key, self.public_url, self.port, self.cf_ip):
                                last_pub[0] = time.time()
                        time.sleep(2.0)

                threading.Thread(target=republisher, daemon=True).start()

                reg_seen = False
                cand_url = ""
                for line in self.proc.stdout:
                    if self.stop_evt.is_set():
                        break
                    if not cand_url:
                        m = pat.search(line)
                        if m:
                            cand_url = m.group(0)
                            print(f"[Tunnel] Da tao URL: {cand_url}")
                    if not reg_seen and ("Registered tunnel connection" in line):
                        reg_seen = True
                        if cand_url and not self.public_url:
                            print("[Tunnel] Da ket noi Cloudflare edge — dang xac thuc & dong bo...")
                            threading.Thread(
                                target=self._verify_and_publish,
                                args=(cand_url, url_ready, last_pub),
                                daemon=True,
                            ).start()

                self.proc.wait()
            except Exception as e:
                print(f"[Tunnel] Loi tien trinh cloudflared: {e}")
            if not self.stop_evt.is_set():
                print("[Tunnel] Mat ket noi, tu dong khoi dong lai sau 3 giay...")
                time.sleep(3.0)

    def _verify_and_publish(self, cand_url: str, url_ready: threading.Event, last_pub: list):
        time.sleep(2.5)  # Cho Cloudflare DNS propagate truoc khi truy van dau tien
        verified = False
        cf_ip = ""
        for attempt in range(1, 14):
            if self.stop_evt.is_set():
                return
            ok, ip_got = verify_url_via_doh(cand_url)
            if ip_got:
                cf_ip = ip_got
            if ok:
                verified = True
                break
            time.sleep(2.0)

        self.public_url = cand_url
        self.cf_ip = cf_ip
        with FEED.lock:
            FEED.public_url = cand_url
            FEED.edge_ip = cf_ip
        log_event("=" * 56)
        if verified:
            log_event(f"[Tunnel OK] XEM TU XA SAN SANG: {cand_url} (IP: {cf_ip or 'auto'})")
        else:
            log_event(f"[Tunnel OK] DA BAT TUNNEL TU XA: {cand_url} (IP: {cf_ip or 'auto'})")
        log_event("M5StickC Plus SE TU DONG TIM THAY (0 can nhap link!)")
        log_event("=" * 56)
        if publish_tunnel_url(self.sync_key, cand_url, self.port, cf_ip):
            last_pub[0] = time.time()
        url_ready.set()


def prefetch_startup():
    FEED.get_feed("trending", force=True)
    with FEED.lock:
        top3 = [dict(it) for it in FEED.items[:3]]
    if top3:
        download_cached_mp4(top3[0])
        for it in top3:
            enqueue_pack_job(it, rot=0, fps=16)

    # Nap truoc bang tin Doraemon POPS Kids & resolve san tap dau (tren PC IP VN)
    try:
        YT_FEED.get_feed("doraemon", force=True)
        if not FEED.cloud_mode:
            with YT_FEED.lock:
                yt_top1 = [dict(it) for it in YT_FEED.items[:1]]
            for it in yt_top1:
                YT_FEED.resolve_media_urls(it, want_audio=False)
    except Exception as e:
        log_event(f"[YT Prefetch] Loi: {e}")


def main():
    env_port = int(os.environ.get("PORT") or DEFAULT_HTTP_PORT)
    parser = argparse.ArgumentParser(description="aloalo OS TikTok Bridge Server (Cloud 24/7 + PC Web)")
    parser.add_argument("--port", type=int, default=env_port)
    parser.add_argument("--tunnel", action="store_true", help="(Mac dinh da bat tren PC) Mo Cloudflare Tunnel HTTPS")
    parser.add_argument("--no-tunnel", action="store_true", help="Chi chay mang LAN noi bo")
    parser.add_argument("--cloud", action="store_true", help="Che do Cloud 24/7 (Hugging Face Spaces / Render / Docker)")
    parser.add_argument("--public-url", type=str, default="", help="URL HTTPS cong khai (tu dong nhan tu SPACE_HOST/PUBLIC_URL)")
    parser.add_argument("--open-web", action="store_true", help="Tu dong mo trang Web Dashboard tren trinh duyet")
    parser.add_argument("--sync-key", type=str, default="", help="Khoa ntfy dong bo tu xa")
    args = parser.parse_args()

    sync_key = load_or_create_sync_key(args.sync_key)
    cloud_url = detect_cloud_public_url(args.public_url)
    cloud_mode = bool(args.cloud or cloud_url)
    use_tunnel = (not cloud_mode) and (not args.no_tunnel)
    lan_ip = get_lan_ip()

    with FEED.lock:
        FEED.http_port = args.port
        FEED.sync_key = sync_key
        FEED.cloud_mode = cloud_mode
        if cloud_url:
            FEED.public_url = cloud_url

    log_event("=" * 56)
    log_event("aloalo OS — TikTok Bridge (VN 100% + HD SIEU MUOT 4:2:0)")
    log_event(f"Che do     : {'CLOUD WEB 24/7' if cloud_mode else 'PC WEB DASHBOARD + TUNNEL'}")
    if cloud_mode:
        log_event(f"Public URL : {cloud_url or '(cho cau hinh PUBLIC_URL / SPACE_HOST)'}")
    else:
        log_event(f"Web Local  : http://127.0.0.1:{args.port} (LAN: http://{lan_ip}:{args.port})")
        log_event(f"Auto Tu Xa : {'BAT (Cloudflare HTTPS + ntfy)' if use_tunnel else 'TAT (--no-tunnel)'}")
    log_event(f"Sync Key   : {sync_key}")
    log_event(f"Am thanh   : {'CO (ffmpeg san sang)' if FFMPEG_EXE else 'KHONG (chi video)'}")
    log_event("=" * 56)

    stop_evt = threading.Event()
    # Nap truoc feed VN + tai san video dau tien o nen
    threading.Thread(target=prefetch_startup, daemon=True).start()

    tunnel_mgr = None
    if cloud_mode:
        if cloud_url:
            threading.Thread(
                target=cloud_sync_loop,
                args=(sync_key, cloud_url, args.port, stop_evt),
                daemon=True,
            ).start()
        else:
            log_event("[Cloud] Luu y: chua thay bien SPACE_HOST / PUBLIC_URL de tu dong bo ntfy!")
    else:
        # Dang ngay LAN URL len ntfy de M5 cung Wi-Fi thay lap tuc
        threading.Thread(target=lambda: publish_tunnel_url(sync_key, "", args.port), daemon=True).start()
        threading.Thread(target=udp_discovery_loop, args=(args.port, stop_evt), daemon=True).start()
        if use_tunnel:
            tunnel_mgr = CloudTunnelManager(args.port, sync_key, stop_evt)
            tunnel_mgr.start()

    server = ThreadingHTTPServer(("0.0.0.0", args.port), TikTokHandler)
    _SERVER_REF["httpd"] = server
    _SERVER_REF["stop_evt"] = stop_evt

    if args.open_web and not cloud_mode:
        def _open_browser():
            time.sleep(0.5)
            url = f"http://127.0.0.1:{args.port}"
            log_event(f"[Web] Tu dong mo Web Dashboard: {url}")
            try:
                webbrowser.open(url)
            except Exception:
                pass
        threading.Thread(target=_open_browser, daemon=True).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        log_event("Dang dung TikTok Bridge...")
    finally:
        stop_evt.set()
        server.server_close()
        if tunnel_mgr:
            tunnel_mgr.stop()


if __name__ == "__main__":
    main()
