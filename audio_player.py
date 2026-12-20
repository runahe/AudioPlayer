"""
Local Audio Player (v19)
------------------------
Run from source:  python3 audio_player.py
Needs:  pip install pygame tkinterdnd2      (tkinterdnd2 = drag-and-drop; optional)
        ffmpeg in the same folder as this file (or on PATH). ffprobe is no longer needed.
Packaged builds are made by GitHub Actions (see .github/workflows/build.yml).
"""

import array
import bisect
import hashlib
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import threading
import time
import tkinter as tk
import tkinter.font as tkfont
import uuid
import webbrowser
from pathlib import Path
from tkinter import ttk, filedialog, messagebox, simpledialog

os.environ.setdefault("PYGAME_HIDE_SUPPORT", "1")
import pygame

FROZEN = getattr(sys, "frozen", False)
IS_MAC = sys.platform == "darwin"
if FROZEN:
    os.environ["PATH"] = sys._MEIPASS + os.pathsep + os.environ.get("PATH", "")

# The app keeps its data in your home folder. Running the .py file uses the same folder
# once it exists, so the app and the script always share one library.
HOME_DATA = Path.home() / "AudioPlayer_data"
if FROZEN or HOME_DATA.exists():
    APP_DIR = HOME_DATA
else:
    APP_DIR = Path(__file__).resolve().parent / "player_data"

SONG_DIR = APP_DIR / "songs"       # the player's own mp3 copies (named after the songs)
COVER_DIR = APP_DIR / "covers"
CACHE_DIR = APP_DIR / "cache"      # temporary renders (speed, Twin Peak)
LIB_FILE = APP_DIR / "library.json"

# ---- limits ----
MAX_UPLOAD_GB = 20
MAX_LIBRARY_GB = 100
MAX_COVER_MB = 10
MIN_FREE_GB = 3
REVERSE_CHUNK_SEC = 300    # Twin Peak works in 5-minute pieces to save memory
CHUNK_SRC_SEC = 180        # with speed != 1.0, audio is rendered in 3-minute pieces

# ---- shuffle ----
UP_WEIGHT = 1.4            # "more often" (shown with a heart)
DOWN_WEIGHT = 0.6          # "less often"
EXTRA_PLAY_CHANCE = 0.35   # a liked song sometimes plays a second time in the same round
SKIP_CHANCE = 0.35         # a "less often" song sometimes sits out a round
MIN_GAP = 3                # at least this many songs between a liked song's two plays

# ---- import quality (kbps). Never set much higher than the original's own bitrate ----
QUALITY_PRESETS = [
    ("high", "High quality", 192, "Best sound. Largest file."),
    ("balanced", "Balanced", 128, "Hard to tell apart from High. About 2/3 the size."),
    ("small", "Small file", 64, "About 1/3 the size of High. Fine for speech, a bit dull for music."),
]
MP3_RATES = [32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320]
DEFAULT_KBPS = 192

# ---- window scaling ----
BASE_W, BASE_H = 1040, 720
MIN_SCALE, MAX_SCALE = 0.55, 1.6
COVER_BASE = 220           # cover box size at scale 1.0
COVER_STORE = 440          # covers are stored at this size

# ---- waveform editor ----
ENV_SR = 4000              # audio is decoded at this rate just to draw the waveform
ENV_RATE = 100             # waveform points per second (10 ms each)

# ---- settings ----
FEEDBACK_URL = "https://github.com/runahe/AudioPlayer/issues"   # put your survey link here
FADE_MS = 700              # smooth transitions: fade-out / fade-in length
MEDIA_EXTS = {".mp3", ".m4a", ".aac", ".wav", ".flac", ".ogg", ".opus", ".wma", ".aiff", ".aif",
              ".alac", ".ape", ".mp4", ".mov", ".mkv", ".webm", ".avi", ".m4v", ".flv", ".3gp"}
SHORTCUT_ACTIONS = [            # (action, label, default key). Work only in the main window.
    ("play_pause", "Play / Pause", "space"),
    ("next", "Next song", "Right"),
    ("prev", "Previous song", "Left"),
    ("restart", "Restart song", "r"),
    ("more", "\u2665 More often", "equal"),
    ("less", "Less often", "minus"),
    ("mini", "Show / hide mini player", "m"),
    ("search", "Search songs", "f"),
]
KEYS_VERSION = 2
MODIFIER_SYMS = {"Shift_L", "Shift_R", "Control_L", "Control_R", "Alt_L", "Alt_R", "Meta_L",
                 "Meta_R", "Super_L", "Super_R", "Caps_Lock", "Option_L", "Option_R", "Num_Lock",
                 "Command", "Mode_switch", "Hyper_L", "Hyper_R", "ISO_Level3_Shift"}
TEXT_INPUTS = ("Entry", "TEntry", "Text", "TCombobox", "Spinbox", "TSpinbox")


def event_spec(e):
    """A key press -> one fixed text like 'space', 'Command-Right' or 'Shift-r'.
    The same function reads both the shortcut you record and the keys you press later,
    so the two always match."""
    sym = e.keysym
    if not sym or sym in MODIFIER_SYMS or sym == "??":
        return None
    st = e.state if isinstance(e.state, int) else 0
    mods = []
    if sys.platform == "darwin":
        if st & 0x8:
            mods.append("Command")
        if st & 0x10:
            mods.append("Option")
    elif os.name == "nt":
        if st & 0x20000:
            mods.append("Alt")
    elif st & 0x8:
        mods.append("Alt")
    if st & 0x4:
        mods.append("Control")
    if st & 0x1:
        mods.append("Shift")
    if len(sym) == 1:
        sym = sym.lower()
    return "-".join(mods + [sym])


def has_modifier(spec):
    return any(m in spec.split("-")[:-1] for m in ("Command", "Control", "Option", "Alt"))

SINGLES = "__singles__"
MODES = ["Sequential", "Repeat one", "Repeat list", "Shuffle"]
SPEED_CHOICES = ["0.5x", "0.75x", "1.0x", "1.25x", "1.5x", "2.0x"]

NO_WINDOW = {"creationflags": subprocess.CREATE_NO_WINDOW} if os.name == "nt" else {}


# ============================================================ ffmpeg helpers
def find_tool(name):
    """Find ffmpeg: next to this script / exe, inside the bundle, or on PATH."""
    exe = name + (".exe" if os.name == "nt" else "")
    candidates = []
    if FROZEN:
        candidates.append(Path(sys.executable).resolve().parent / exe)
        candidates.append(Path(sys._MEIPASS) / exe)
    else:
        candidates.append(Path(__file__).resolve().parent / exe)
    for c in candidates:
        if c.exists():
            return str(c)
    return shutil.which(name)


FFMPEG = find_tool("ffmpeg")


def ffmpeg_ok():
    return bool(FFMPEG)


def ffmpeg_search_report():
    folder = Path(sys.executable).resolve().parent if FROZEN else Path(__file__).resolve().parent
    return f"ffmpeg: {FFMPEG or 'NOT FOUND'}\n\nPut ffmpeg in this folder:\n{folder}"


def free_gb():
    target = APP_DIR if APP_DIR.exists() else APP_DIR.parent
    return shutil.disk_usage(target).free / 1024 ** 3


def run_ffmpeg(args, pump=None, progress=None, on_start=None):
    """
    Run ffmpeg without freezing the window.
    pump: called repeatedly while ffmpeg works (keeps the window alive).
    progress: called (from a helper thread) with the seconds of audio written so far.
    Returns (ok, error_text).
    """
    cmd = [FFMPEG, "-y", "-hide_banner", "-loglevel", "error"]
    if progress:
        cmd += ["-progress", "pipe:1", "-nostats"]
    cmd += [str(a) for a in args]
    proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE if progress else subprocess.DEVNULL,
                            stderr=subprocess.PIPE, text=True, encoding="utf-8",
                            errors="ignore", **NO_WINDOW)
    if on_start:
        on_start(proc)
    err_lines = []

    def read_err():
        for line in proc.stderr:
            err_lines.append(line)

    def read_out():
        for line in proc.stdout:
            if line.startswith(("out_time_us=", "out_time_ms=")):
                try:
                    progress(int(line.split("=", 1)[1]) / 1_000_000)
                except ValueError:
                    pass

    threads = [threading.Thread(target=read_err, daemon=True)]
    if progress:
        threads.append(threading.Thread(target=read_out, daemon=True))
    for t in threads:
        t.start()
    while proc.poll() is None:
        if pump:
            pump()
        time.sleep(0.05)
    for t in threads:
        t.join(timeout=2)
    return proc.returncode == 0, "".join(err_lines).strip()


def last_line(text):
    lines = [l for l in text.splitlines() if l.strip()]
    return lines[-1] if lines else ""


def probe_info(path):
    """(duration_seconds, audio_kbps or None), read from ffmpeg's own report."""
    if not FFMPEG:
        return 0.0, None
    try:
        r = subprocess.run([FFMPEG, "-hide_banner", "-i", str(path)], capture_output=True,
                           text=True, encoding="utf-8", errors="ignore", timeout=60, **NO_WINDOW)
    except (OSError, subprocess.TimeoutExpired):
        return 0.0, None
    text = r.stderr or ""
    dur = 0.0
    m = re.search(r"Duration:\s*(\d+):(\d+):([\d.]+)", text)
    if m:
        dur = int(m[1]) * 3600 + int(m[2]) * 60 + float(m[3])
    kbps = None
    for line in text.splitlines():
        if "Audio:" in line:
            m2 = re.search(r"(\d+)\s*kb/s", line)
            if m2:
                kbps = int(m2[1])
            break
    return dur, kbps


def probe_duration(path):
    return probe_info(path)[0]


def choose_kbps(target, src_kbps):
    """A higher bitrate than the original only makes the file bigger, not better."""
    if not src_kbps:
        return target
    cap = next((r for r in MP3_RATES if r >= src_kbps * 1.25), MP3_RATES[-1])
    return max(32, min(target, cap))


def mp3_args(kbps):
    return ["-c:a", "libmp3lame", "-b:a", f"{int(kbps)}k"]


def fmt_time(sec):
    sec = max(0, int(sec))
    m, s = divmod(sec, 60)
    h, m = divmod(m, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"


def fmt_precise(sec):
    sec = max(0.0, sec)
    tenths = int(round(sec * 10))
    whole, t = divmod(tenths, 10)
    return f"{fmt_time(whole)}.{t}"


def file_mb(path):
    return Path(path).stat().st_size / 1024 / 1024


def file_gb(path):
    return file_mb(path) / 1024


def clear_cache():
    if not CACHE_DIR.exists():
        return
    for f in CACHE_DIR.glob("*.mp3"):
        try:
            f.unlink()
        except OSError:
            pass


def render_chunk(src, out, start, length, speed, kbps, pump):
    """One piece of the song from `start`, at the given speed (pitch kept)."""
    args = ["-ss", start, "-t", length, "-i", src, "-af", f"atempo={speed}",
            "-vn", *mp3_args(kbps), out]
    return run_ffmpeg(args, pump)


def render_reverse(src, out, speed, kbps, pump):
    """Twin Peak: reverse each 5-minute piece, join them backwards, apply speed."""
    length = probe_duration(src)
    tmp = CACHE_DIR / f"{out.stem}_parts"
    tmp.mkdir(parents=True, exist_ok=True)
    try:
        parts, n, t = [], 0, 0.0
        while t < length:
            seg = min(REVERSE_CHUNK_SEC, length - t)
            part = tmp / f"p{n:05d}.flac"
            ok, err = run_ffmpeg(["-ss", t, "-i", src, "-t", seg, "-vn", "-af", "areverse",
                                  "-c:a", "flac", part], pump)
            if not ok:
                return False, err
            parts.append(part)
            n += 1
            t += seg
        listfile = tmp / "list.txt"
        listfile.write_text("".join(f"file '{p.as_posix()}'\n" for p in reversed(parts)),
                            encoding="utf-8")
        args = ["-f", "concat", "-safe", "0", "-i", listfile]
        if speed != 1.0:
            args += ["-af", f"atempo={speed}"]
        args += ["-vn", *mp3_args(kbps), out]
        return run_ffmpeg(args, pump)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# ============================================================ readable file names
BAD_CHARS = re.compile(r'[\\/:*?"<>|\x00-\x1f]')


def safe_stem(text, fallback="Untitled"):
    s = BAD_CHARS.sub("_", str(text)).strip().strip(".")
    return (s or fallback)[:80]


def unique_path(folder, stem, ext):
    """folder/stem.ext, or folder/stem (2).ext etc. if the name is taken."""
    existing = {p.name.lower() for p in folder.iterdir()} if folder.exists() else set()
    name = f"{stem}{ext}"
    n = 2
    while name.lower() in existing:
        name = f"{stem} ({n}){ext}"
        n += 1
    return folder / name


def name_matches(stem, desired):
    return re.fullmatch(re.escape(desired) + r"( \(\d+\))?", stem) is not None


# ============================================================ data layer
class Library:
    """Everything that is saved: songs, lists, covers and shuffle weights."""

    def __init__(self):
        for d in (SONG_DIR, COVER_DIR, CACHE_DIR):
            d.mkdir(parents=True, exist_ok=True)
        if LIB_FILE.exists():
            self.data = json.loads(LIB_FILE.read_text(encoding="utf-8"))
        else:
            self.data = {}
        # song id -> {"title", "file", "cover", "kbps", "duration"}
        self.data.setdefault("songs", {})
        self.data.setdefault("lists", {})         # list name -> [song ids]
        self.data.setdefault("list_covers", {})   # list name -> cover file
        self.data.setdefault("weights", {})       # list name -> {song id: weight}
        self.data.setdefault("settings", {})      # e.g. {"mini_lyrics": True}
        self.data.pop("stats", None)              # listening log from an older version
        for info in self.data["songs"].values():
            info.pop("power", None)
        if self.data.get("weights_format") != 2:
            # Older versions saved a hidden weight every time "more often" was clicked,
            # so many songs would suddenly show a heart. Start the marks fresh, once.
            self.data["weights"] = {}
            self.data["weights_format"] = 2

    @property
    def songs(self):
        return self.data["songs"]

    @property
    def lists(self):
        return self.data["lists"]

    @property
    def settings(self):
        return self.data["settings"]

    def save(self):
        tmp = LIB_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.data, indent=2, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, LIB_FILE)

    def song_path(self, sid):
        return SONG_DIR / self.songs[sid]["file"]

    def duration(self, sid):
        info = self.songs[sid]
        if not info.get("duration"):
            info["duration"] = probe_duration(self.song_path(sid))
        return info["duration"]

    def singles(self):
        """Songs in no list, in the order the user arranged them (new ones go at the end)."""
        in_lists = {sid for ids in self.lists.values() for sid in ids}
        ids = [sid for sid in self.songs if sid not in in_lists]
        if "singles_order" not in self.data:       # first time: start from A-Z, as before
            self.data["singles_order"] = sorted(ids, key=lambda s: self.songs[s]["title"].lower())
        order = self.data["singles_order"]
        free = set(ids)
        known = set(order)
        return [sid for sid in order if sid in free] + [sid for sid in ids if sid not in known]

    def list_songs(self, name):
        if name == SINGLES:
            return self.singles()
        return [sid for sid in self.lists.get(name, []) if sid in self.songs]

    def lists_containing(self, sid):
        return [name for name, ids in self.lists.items() if sid in ids]

    def list_cover(self, name):
        return self.data["list_covers"].get(name)

    def get_weight(self, ctx, sid):
        w = self.data["weights"].get(ctx, {}).get(sid, 1.0)
        return UP_WEIGHT if w > 1 else DOWN_WEIGHT if w < 1 else 1.0

    def set_weight(self, ctx, sid, value):
        table = self.data["weights"].setdefault(ctx, {})
        if value == 1.0:
            table.pop(sid, None)
        else:
            table[sid] = value

    def library_mb(self):
        return sum(f.stat().st_size for f in SONG_DIR.glob("*") if f.is_file()) / 1024 / 1024

    def _rename_into(self, folder, old_name, stem, ext):
        """Give a stored file a readable name. Returns the name actually in use."""
        if not old_name:
            return old_name
        old = folder / old_name
        if not old.exists() or name_matches(Path(old_name).stem, stem):
            return old_name
        new = unique_path(folder, stem, ext)
        try:
            old.rename(new)
            return new.name
        except OSError:
            return old_name        # file busy (e.g. playing on Windows); retried next start

    def sync_names(self):
        """Make the files in the data folder carry the song / list names."""
        changed = False
        for info in self.songs.values():
            title = safe_stem(info["title"])
            new = self._rename_into(SONG_DIR, info.get("file"), title, ".mp3")
            if new != info.get("file"):
                info["file"], changed = new, True
            if info.get("cover"):
                new = self._rename_into(COVER_DIR, info["cover"], f"{title} - cover", ".png")
                if new != info["cover"]:
                    info["cover"], changed = new, True
        covers = self.data["list_covers"]
        for name, cover in list(covers.items()):
            new = self._rename_into(COVER_DIR, cover, f"List - {safe_stem(name)}", ".png")
            if new != cover:
                covers[name], changed = new, True
        if changed:
            self.save()

    def delete_song(self, sid):
        info = self.songs.pop(sid)
        (SONG_DIR / info["file"]).unlink(missing_ok=True)
        if info.get("cover"):
            (COVER_DIR / info["cover"]).unlink(missing_ok=True)
        for name, ids in self.lists.items():
            self.lists[name] = [x for x in ids if x != sid]
        for w in self.data["weights"].values():
            w.pop(sid, None)


# ============================================================ proportional window scaling
class UiScaler:
    """When the window is resized, every font and fixed size grows or shrinks with it."""
    NAMED = ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont", "TkCaptionFont",
             "TkSmallCaptionFont", "TkIconFont", "TkTooltipFont")

    def __init__(self, root, on_change):
        self.root = root
        self.on_change = on_change
        self.scale = 1.0
        self._job = None
        self.fonts = []
        for name in self.NAMED:
            try:
                f = tkfont.nametofont(name)
            except tk.TclError:
                continue
            base = int(f.cget("size"))
            if base:
                self.fonts.append((f, base))
        root.bind("<Configure>", self._on_configure, add="+")

    def font(self, size, weight="normal"):
        family = tkfont.nametofont("TkDefaultFont").cget("family")
        f = tkfont.Font(family=family, size=size, weight=weight)
        self.fonts.append((f, size))
        return f

    def _on_configure(self, event):
        if event.widget is not self.root:
            return
        if self._job:
            self.root.after_cancel(self._job)
        self._job = self.root.after(150, self._apply)

    def _apply(self):
        self._job = None
        w, h = self.root.winfo_width(), self.root.winfo_height()
        if w < 50 or h < 50:
            return
        s = max(MIN_SCALE, min(MAX_SCALE, w / BASE_W, h / BASE_H))
        if abs(s - self.scale) < 0.02:
            return
        self.scale = s
        for f, base in self.fonts:
            size = max(7, round(abs(base) * s))
            f.configure(size=size if base > 0 else -size)
        self.on_change(s)


def scale_value_at(scale, x):
    """Value of a ttk.Scale at mouse position x (so a click jumps straight there)."""
    pad = 10
    width = max(scale.winfo_width() - 2 * pad, 1)
    frac = min(max((x - pad) / width, 0.0), 1.0)
    lo, hi = float(scale.cget("from")), float(scale.cget("to"))
    return lo + frac * (hi - lo)


# ============================================================ waveform loading
class EnvelopeLoader:
    """Reads the song's loudness (one value per 10 ms) in the background, for drawing."""

    def __init__(self, path):
        self.env = array.array("H")
        self.done = False
        self.proc = subprocess.Popen(
            [FFMPEG, "-hide_banner", "-loglevel", "error", "-i", str(path), "-vn",
             "-ac", "1", "-ar", str(ENV_SR), "-f", "s16le", "-"],
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            **NO_WINDOW)
        threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        per = ENV_SR // ENV_RATE
        block = per * 2
        leftover = b""
        try:
            while True:
                chunk = self.proc.stdout.read(block * 1000)
                if not chunk:
                    break
                data = leftover + chunk
                n = len(data) - len(data) % block
                leftover = data[n:]
                a = array.array("h")
                a.frombytes(data[:n])
                if sys.byteorder == "big":
                    a.byteswap()
                append = self.env.append
                for i in range(0, len(a), per):
                    blk = a[i:i + per]
                    append(max(max(blk), -min(blk)))
            self.proc.wait()
        except (OSError, ValueError):
            pass
        self.done = True

    def cancel(self):
        try:
            self.proc.kill()
            self.proc.wait(timeout=3)
        except (OSError, subprocess.TimeoutExpired):
            pass


# ============================================================ Voice-Memos-style editor
class TrimEditor:
    """
    Drag the yellow handles to choose a part, then:
      Trim   = keep only the chosen part
      Delete = cut the chosen part out (e.g. clapping in the middle)
    Edits can be undone freely. Nothing touches the file until Save.
    """
    PAD = 14
    GRAB = 10
    MIN_SEL = 0.1

    def __init__(self, app, sid):
        self.app = app
        self.sid = sid
        info = app.lib.songs[sid]
        self.title = info["title"]
        self.path = SONG_DIR / info["file"]
        self.total = probe_duration(self.path)
        self.segments = [(0.0, self.total)]   # kept parts of the stored file, in play order
        self.undo_stack = []
        self.sel = [0.0, self.total]
        self.playhead = 0.0
        self.view = [0.0, max(self.total, 0.1)]
        self.drag = None
        self.play_state = None
        self.music_loaded = False
        self.closed = False
        self.saved = False
        self.dirty = True
        self.ticks = 0
        self.peak = None
        self.buttons = []

        w = self.win = tk.Toplevel(app.root)
        w.title(f"Edit - {self.title}")
        w.geometry("940x460")
        w.minsize(640, 360)
        w.transient(app.root)
        w.protocol("WM_DELETE_WINDOW", self.cancel)

        top = ttk.Frame(w, padding=(10, 8))
        top.pack(fill="x")
        ttk.Label(top, text=self.title, font=app.title_font).pack(side="left")
        self.len_label = ttk.Label(top, text="")
        self.len_label.pack(side="right")

        self.canvas = tk.Canvas(w, height=200, bg="#1c1c1e", highlightthickness=0)
        self.canvas.pack(fill="both", expand=True, padx=10)
        self.hbar = ttk.Scrollbar(w, orient="horizontal", command=self.on_scroll)
        self.hbar.pack(fill="x", padx=10)

        info_row = ttk.Frame(w, padding=(10, 4))
        info_row.pack(fill="x")
        self.sel_label = ttk.Label(info_row, text="")
        self.sel_label.pack(side="left")
        for text, cmd in (("Fit", self.fit), ("Zoom +", lambda: self.zoom(0.5)),
                          ("Zoom -", lambda: self.zoom(2.0))):
            b = ttk.Button(info_row, text=text, command=cmd)
            b.pack(side="right", padx=2)
            self.buttons.append(b)

        row1 = ttk.Frame(w, padding=(10, 2))
        row1.pack(fill="x")
        self.play_btn = ttk.Button(row1, text="Play", command=self.toggle_preview)
        self.play_btn.pack(side="left", padx=2)
        self.buttons.append(self.play_btn)
        for text, cmd in (("Play selection", self.play_selection),
                          ("Start = playhead", self.set_start_here),
                          ("End = playhead", self.set_end_here),
                          ("Select all", self.select_all)):
            b = ttk.Button(row1, text=text, command=cmd)
            b.pack(side="left", padx=2)
            self.buttons.append(b)

        row2 = ttk.Frame(w, padding=(10, 2))
        row2.pack(fill="x")
        for text, cmd in (("Trim (keep selection)", self.do_trim),
                          ("Delete selection", self.do_delete),
                          ("Undo", self.undo)):
            b = ttk.Button(row2, text=text, command=cmd)
            b.pack(side="left", padx=2)
            self.buttons.append(b)
        for text, cmd in (("Save", self.save), ("Cancel", self.cancel)):
            b = ttk.Button(row2, text=text, command=cmd)
            b.pack(side="right", padx=2)
            self.buttons.append(b)

        self.hint = ttk.Label(
            w, foreground="gray", wraplength=900, padding=(10, 4, 10, 8),
            text="Drag the yellow handles to choose a part. Click the waveform to move the "
                 "blue playhead. When zoomed in, scroll to move left and right. "
                 "Nothing is changed until you press Save.")
        self.hint.pack(fill="x")

        c = self.canvas
        c.bind("<ButtonPress-1>", self.on_press)
        c.bind("<B1-Motion>", self.on_motion)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<Configure>", lambda e: self.mark_dirty())
        c.bind("<MouseWheel>", self.on_wheel)
        c.bind("<Shift-MouseWheel>", self.on_wheel)
        c.bind("<Button-4>", lambda e: self.on_scroll("scroll", -1, "units"))
        c.bind("<Button-5>", lambda e: self.on_scroll("scroll", 1, "units"))
        w.bind("<space>", lambda e: (self.toggle_preview(), "break")[1])

        self.loader = EnvelopeLoader(self.path) if ffmpeg_ok() else None
        w.after(80, self._grab)
        self._update_labels()
        self._tick()

    # ---------------------------------------------------------- timeline maths
    @property
    def length(self):
        return sum(e - s for s, e in self.segments)

    def edited(self):
        return not (len(self.segments) == 1 and self.segments[0][0] < 0.01
                    and self.segments[0][1] > self.total - 0.01)

    def seg_offset(self, i):
        return sum(e - s for s, e in self.segments[:i])

    def v_to_src(self, v):
        """Edited-timeline time -> (segment index, time in the stored file)."""
        pos = 0.0
        last = len(self.segments) - 1
        for i, (s, e) in enumerate(self.segments):
            span = e - s
            if v < pos + span or i == last:
                return i, s + min(max(v - pos, 0.0), span)
            pos += span
        return 0, 0.0

    def slice(self, a, b):
        """Stored-file pieces that make up edited-timeline [a, b]."""
        out, pos = [], 0.0
        for s, e in self.segments:
            span = e - s
            lo, hi = max(a, pos), min(b, pos + span)
            if hi - lo > 0.005:
                out.append((s + lo - pos, s + hi - pos))
            pos += span
        return out

    @staticmethod
    def merge(segs):
        out = []
        for s, e in segs:
            if out and abs(out[-1][1] - s) < 0.001:
                out[-1] = (out[-1][0], e)
            else:
                out.append((s, e))
        return out

    def x_of(self, v):
        width = max(self.canvas.winfo_width() - 2 * self.PAD, 1)
        v0, v1 = self.view
        return self.PAD + (v - v0) / max(v1 - v0, 1e-6) * width

    def v_of(self, x):
        width = max(self.canvas.winfo_width() - 2 * self.PAD, 1)
        v0, v1 = self.view
        v = v0 + (x - self.PAD) / width * (v1 - v0)
        return min(max(v, 0.0), self.length)

    # ---------------------------------------------------------- drawing
    def mark_dirty(self):
        self.dirty = True

    def redraw(self):
        self.dirty = False
        c = self.canvas
        c.delete("all")
        W, H = c.winfo_width(), c.winfo_height()
        if W < 40 or H < 60:
            return
        top, bottom = 22, H - 24
        mid, half = (top + bottom) / 2, (bottom - top) / 2 - 2
        v0, v1 = self.view
        span = max(v1 - v0, 1e-6)
        inner = W - 2 * self.PAD

        xs, xe = self.x_of(self.sel[0]), self.x_of(self.sel[1])
        c.create_rectangle(xs, top, xe, bottom, fill="#2c2c2e", outline="")

        env = self.loader.env if self.loader else array.array("H")
        n = len(env)
        if self.peak is None and self.loader and self.loader.done:
            self.peak = max(env) if n else 1
        peak = self.peak or (max(env) if n else 1) or 1

        step = 2
        for px in range(0, inner, step):
            va = v0 + px / inner * span
            vb = v0 + (px + step) / inner * span
            amp, loaded = 0, True
            for s, e in self.slice(va, vb):
                i0 = int(s * ENV_RATE)
                i1 = max(int(e * ENV_RATE), i0 + 1)
                if i0 >= n:
                    loaded = False
                    continue
                amp = max(amp, max(env[i0:min(i1, n)]))
            x = self.PAD + px
            if not loaded and amp == 0:
                c.create_line(x, mid - 1, x, mid + 1, fill="#3a3a3c")
                continue
            h = max(1.0, amp / peak * half)
            vm = (va + vb) / 2
            color = "#f2f2f7" if self.sel[0] <= vm <= self.sel[1] else "#5a5a5e"
            c.create_line(x, mid - h, x, mid + h, fill=color)

        # where something was cut out
        pos = 0.0
        for s, e in self.segments[:-1]:
            pos += e - s
            if v0 <= pos <= v1:
                x = self.x_of(pos)
                c.create_line(x, top, x, bottom, fill="#ff453a", dash=(3, 3))

        # yellow handles
        for x in (xs, xe):
            c.create_line(x, top - 6, x, bottom + 6, fill="#ffd60a", width=3)
            c.create_rectangle(x - 5, top - 14, x + 5, top - 2, fill="#ffd60a", outline="")
            c.create_rectangle(x - 5, bottom + 2, x + 5, bottom + 14, fill="#ffd60a", outline="")

        # blue playhead
        xp = self.x_of(self.playhead)
        if self.PAD - 2 <= xp <= W - self.PAD + 2:
            c.create_line(xp, top - 10, xp, bottom + 10, fill="#0a84ff", width=2)
            c.create_oval(xp - 4, top - 14, xp + 4, top - 6, fill="#0a84ff", outline="")

        c.create_text(self.PAD, H - 10, text=fmt_precise(v0), fill="#aaaaaa", anchor="w")
        c.create_text(W - self.PAD, H - 10, text=fmt_precise(v1), fill="#aaaaaa", anchor="e")
        if self.loader and not self.loader.done and self.total:
            pct = min(99, int(len(env) / ENV_RATE / self.total * 100))
            c.create_text(W - self.PAD, 10, text=f"Loading waveform... {pct}%",
                          fill="#aaaaaa", anchor="e")

    def _update_labels(self):
        a, b = self.sel
        self.sel_label.config(
            text=f"Selection {fmt_precise(a)} - {fmt_precise(b)}  ({fmt_precise(b - a)})"
                 f"     Playhead {fmt_precise(self.playhead)}")
        note = "   (edited, not saved)" if self.edited() else ""
        self.len_label.config(text=f"Length {fmt_precise(self.length)}{note}")
        L = max(self.length, 1e-6)
        self.hbar.set(self.view[0] / L, self.view[1] / L)

    # ---------------------------------------------------------- mouse
    def on_press(self, e):
        xs, xe = self.x_of(self.sel[0]), self.x_of(self.sel[1])
        ds, de = abs(e.x - xs), abs(e.x - xe)
        if ds <= self.GRAB and ds <= de:
            self.drag = "start"
        elif de <= self.GRAB:
            self.drag = "end"
        else:
            self.drag = "playhead"
            self.playhead = self.v_of(e.x)
        self.mark_dirty()
        self._update_labels()

    def on_motion(self, e):
        v = self.v_of(e.x)
        if self.drag == "start":
            self.sel[0] = max(0.0, min(v, self.sel[1] - self.MIN_SEL))
        elif self.drag == "end":
            self.sel[1] = min(self.length, max(v, self.sel[0] + self.MIN_SEL))
        elif self.drag == "playhead":
            self.playhead = v
        self.mark_dirty()
        self._update_labels()

    def on_release(self, e):
        moved_playhead = self.drag == "playhead"
        self.drag = None
        if moved_playhead and self.play_state:
            self.start_preview(self.playhead, None)

    def on_wheel(self, e):
        if e.delta:
            self.on_scroll("scroll", -1 if e.delta > 0 else 1, "units")

    def on_scroll(self, *args):
        L = self.length
        v0, v1 = self.view
        span = v1 - v0
        if args[0] == "moveto":
            nv0 = float(args[1]) * L
        elif args[0] == "scroll":
            unit = span * (0.1 if args[2] == "units" else 0.9)
            nv0 = v0 + int(args[1]) * unit
        else:
            return
        nv0 = min(max(nv0, 0.0), max(L - span, 0.0))
        self.view = [nv0, nv0 + span]
        self.mark_dirty()
        self._update_labels()

    def zoom(self, factor):
        L = self.length
        if L <= 0:
            return
        v0, v1 = self.view
        span = min(max((v1 - v0) * factor, min(2.0, L)), L)
        center = self.playhead if v0 <= self.playhead <= v1 else (v0 + v1) / 2
        nv0 = min(max(center - span / 2, 0.0), L - span)
        self.view = [nv0, nv0 + span]
        self.mark_dirty()
        self._update_labels()

    def fit(self):
        self.view = [0.0, max(self.length, 0.1)]
        self.mark_dirty()
        self._update_labels()

    # ---------------------------------------------------------- selection
    def set_start_here(self):
        if self.playhead < self.sel[1] - self.MIN_SEL:
            self.sel[0] = self.playhead
        else:
            messagebox.showinfo("Start", "The start must be before the end handle.", parent=self.win)
        self.mark_dirty()
        self._update_labels()

    def set_end_here(self):
        if self.playhead > self.sel[0] + self.MIN_SEL:
            self.sel[1] = self.playhead
        else:
            messagebox.showinfo("End", "The end must be after the start handle.", parent=self.win)
        self.mark_dirty()
        self._update_labels()

    def select_all(self):
        self.sel = [0.0, self.length]
        self.mark_dirty()
        self._update_labels()

    # ---------------------------------------------------------- edits (undoable, not saved yet)
    def _after_edit(self, playhead):
        self.sel = [0.0, self.length]
        self.playhead = min(max(playhead, 0.0), self.length)
        L = self.length
        span = min(self.view[1] - self.view[0], L)
        nv0 = min(max(self.view[0], 0.0), max(L - span, 0.0))
        self.view = [nv0, nv0 + max(span, 0.1)]
        self.mark_dirty()
        self._update_labels()

    def do_trim(self):
        a, b = self.sel
        if a <= 0.01 and b >= self.length - 0.01:
            messagebox.showinfo("Trim", "Move the yellow handles to choose the part to keep first.",
                                parent=self.win)
            return
        self.stop_preview()
        self.undo_stack.append((list(self.segments), list(self.sel)))
        self.segments = self.merge(self.slice(a, b))
        self._after_edit(0.0)

    def do_delete(self):
        a, b = self.sel
        if a <= 0.01 and b >= self.length - 0.01:
            messagebox.showinfo("Delete", "That would delete the whole song. Choose a smaller part.",
                                parent=self.win)
            return
        self.stop_preview()
        self.undo_stack.append((list(self.segments), list(self.sel)))
        self.segments = self.merge(self.slice(0.0, a) + self.slice(b, self.length))
        self._after_edit(a)

    def undo(self):
        if not self.undo_stack:
            return
        self.stop_preview()
        self.segments, self.sel = self.undo_stack.pop()
        self.view = [0.0, max(self.length, 0.1)]
        self.playhead = min(self.playhead, self.length)
        self.mark_dirty()
        self._update_labels()

    # ---------------------------------------------------------- preview playback
    def toggle_preview(self):
        if self.play_state:
            self.stop_preview()
        else:
            self.start_preview(self.playhead, None)

    def play_selection(self):
        self.start_preview(self.sel[0], self.sel[1])

    def start_preview(self, v, until):
        if v >= self.length - 0.05:
            v = 0.0
        i, src = self.v_to_src(v)
        try:
            if not self.music_loaded:
                pygame.mixer.music.load(str(self.path))
                self.music_loaded = True
            pygame.mixer.music.play(start=src)
        except pygame.error as e:
            messagebox.showerror("Preview", f"Could not play this file.\n\n{e}", parent=self.win)
            return
        self.playhead = v
        self.play_state = {"i": i, "src0": src, "t0": time.time(), "until": until}
        self.play_btn.config(text="Pause")

    def stop_preview(self):
        if self.play_state:
            pygame.mixer.music.stop()
        self.play_state = None
        if not self.closed:
            self.play_btn.config(text="Play")

    def _preview_step(self):
        ps = self.play_state
        if not ps:
            return
        src_now = ps["src0"] + (time.time() - ps["t0"])
        i = ps["i"]
        if src_now >= self.segments[i][1] - 0.01:          # jump over a cut-out part
            if i + 1 >= len(self.segments):
                self.playhead = self.length
                self.stop_preview()
                return
            i += 1
            src_now = self.segments[i][0]
            pygame.mixer.music.play(start=src_now)
            ps.update(i=i, src0=src_now, t0=time.time())
        v = self.seg_offset(i) + (src_now - self.segments[i][0])
        if ps["until"] is not None and v >= ps["until"]:
            self.playhead = ps["until"]
            self.stop_preview()
            return
        if self.drag != "playhead":
            self.playhead = v
            v0, v1 = self.view
            if not v0 <= v <= v1:                           # follow the playhead
                span = v1 - v0
                nv0 = min(max(v - span * 0.1, 0.0), max(self.length - span, 0.0))
                self.view = [nv0, nv0 + span]
        self.mark_dirty()

    def _tick(self):
        if self.closed:
            return
        self._preview_step()
        self.ticks += 1
        loading = self.loader is not None and not self.loader.done
        if self.dirty or (loading and self.ticks % 6 == 0) or (self.loader and self.loader.done
                                                              and self.peak is None):
            self.redraw()
            self._update_labels()
        self.win.after(50, self._tick)

    # ---------------------------------------------------------- save / close
    def _grab(self):
        try:
            self.win.grab_set()
        except tk.TclError:
            pass

    def _set_buttons(self, enabled):
        for b in self.buttons:
            b.state(["!disabled"] if enabled else ["disabled"])

    def save(self):
        if not self.edited():
            self._close()
            return
        lists = self.app.lib.lists_containing(self.sid)
        where = ("This song is in these lists: " + ", ".join(lists) + ".\n"
                 if lists else "This song is only in Singles.\n")
        if not messagebox.askyesno(
                "Save edit - cannot be undone",
                f"Save the edited version? It will be {fmt_precise(self.length)} long "
                f"(it was {fmt_precise(self.total)}).\n\n{where}"
                "The edit applies to this song in EVERY list, because all lists share one "
                "stored copy.\n\n"
                "The removed parts are deleted for good. Later you can only shorten the song "
                "further, not get them back.\n\nSave?", parent=self.win):
            return
        if free_gb() < MIN_FREE_GB:
            messagebox.showerror("Save", f"Not enough free disk space (need at least {MIN_FREE_GB} GB).",
                                 parent=self.win)
            return

        self.stop_preview()
        try:
            pygame.mixer.music.unload()
        except (AttributeError, pygame.error):
            pass
        self.music_loaded = False
        if self.loader:
            self.loader.cancel()

        info = self.app.lib.songs[self.sid]
        kbps = info.get("kbps", DEFAULT_KBPS)
        tmp = SONG_DIR / f"__editing_{uuid.uuid4().hex}.mp3"
        segs = self.segments
        if len(segs) == 1:
            s, e = segs[0]
            args = ["-ss", f"{s:.3f}", "-i", self.path, "-t", f"{e - s:.3f}", "-vn",
                    *mp3_args(kbps), tmp]
        else:
            parts = [f"[0:a]atrim=start={s:.3f}:end={e:.3f},asetpts=PTS-STARTPTS[a{k}]"
                     for k, (s, e) in enumerate(segs)]
            joined = "".join(f"[a{k}]" for k in range(len(segs)))
            fc = ";".join(parts) + f";{joined}concat=n={len(segs)}:v=0:a=1[out]"
            args = ["-i", self.path, "-filter_complex", fc, "-map", "[out]", *mp3_args(kbps), tmp]

        self._set_buttons(False)
        cur = {"t": 0.0}
        out_len = max(self.length, 0.1)

        def pump():
            pct = min(99, int(cur["t"] / out_len * 100))
            self.sel_label.config(text=f"Saving... {pct}%")
            self.win.update()

        ok, err = run_ffmpeg(args, pump, progress=lambda t: cur.__setitem__("t", t))
        if not ok or not tmp.exists() or tmp.stat().st_size == 0:
            tmp.unlink(missing_ok=True)
            self._set_buttons(True)
            self._update_labels()
            messagebox.showerror("Save failed", f"Could not save the edit.\n\n{last_line(err)}",
                                 parent=self.win)
            return
        try:
            self.path.unlink()
        except OSError as e:
            tmp.unlink(missing_ok=True)
            self._set_buttons(True)
            messagebox.showerror("Save failed", f"The old file could not be replaced.\n\n{e}",
                                 parent=self.win)
            return
        final = unique_path(SONG_DIR, safe_stem(info["title"]), ".mp3")
        tmp.rename(final)
        info["file"] = final.name
        info["duration"] = probe_duration(final)
        self.app.lib.save()
        clear_cache()
        self.saved = True
        self._close()
        messagebox.showinfo("Saved", "The edit was saved. Every list that contains this song "
                                     "now plays the edited version.", parent=self.app.root)

    def cancel(self):
        if self.edited() and not messagebox.askyesno(
                "Discard edits?", "Close without saving? Your edits will be lost.", parent=self.win):
            return
        self._close()

    def _close(self):
        if self.closed:
            return
        self.stop_preview()
        self.closed = True
        try:
            pygame.mixer.music.unload()
        except (AttributeError, pygame.error):
            pass
        if self.loader:
            self.loader.cancel()
        try:
            self.win.grab_release()
        except tk.TclError:
            pass
        self.win.destroy()
        self.app.on_editor_closed(self.sid, self.saved)



# ============================================================ lyrics
LYRIC_BLUE = "#0a84ff"
STAMP_RE = re.compile(r"\[(\d{1,3}):(\d{1,2}(?:[.:]\d{1,3})?)\]")
META_RE = re.compile(r"^\[[A-Za-z]+:.*\]$")       # [ar:artist], [ti:title] ... ignored
WORD_TIME_RE = re.compile(r"<\d+:\d+(?:[.:]\d+)?>|<\d+(?:,\d+)*>|\(\d+,\d+\)")
OFFSET_RE = re.compile(r"^\s*\[offset:\s*([+-]?\d+)\s*\]", re.I | re.M)


ENCODINGS = ("gb18030", "big5", "shift_jis", "euc-jp", "euc-kr", "cp1252",
             "cp1251", "cp1250", "cp1253", "cp1254", "cp1256", "cp1255", "cp874")


def _plausibility(text, enc):
    """Higher = looks more like real text in some language."""
    score = 0
    n = len(text)
    for k, ch in enumerate(text):
        o = ord(ch)
        if ch.isascii():
            score += 1 if (ch.isprintable() or ch in "\r\n\t") else -5
        elif 0x3040 <= o <= 0x30FF:                 # Japanese kana
            score += 5
        elif 0xAC00 <= o <= 0xD7A3:                 # Korean
            score += 5
        elif 0x4E00 <= o <= 0x9FFF:                 # Chinese characters / kanji / hanja
            score += -3 if enc == "euc-kr" else 4   # Korean text is almost all hangul
        elif 0x3000 <= o <= 0x303F or 0xFF01 <= o <= 0xFF5E:
            score += 3                              # CJK punctuation
        elif 0xC0 <= o <= 0x24F and ch.isalpha():   # e ñ ü ç ... only next to normal letters
            near = (k > 0 and text[k - 1].isascii() and text[k - 1].isalpha()) or \
                   (k + 1 < n and text[k + 1].isascii() and text[k + 1].isalpha())
            score += 2 if near else 0
        elif 0x370 <= o <= 0x6FF or 0xE00 <= o <= 0xE7F:   # Greek, Cyrillic, Hebrew, Arabic, Thai
            score += 1
        elif o in (0x2018, 0x2019, 0x201C, 0x201D, 0x2026, 0x2013, 0x2014, 0xA0, 0xA1, 0xBF):
            score += 1                              # quotes, dashes, inverted ! and ?
        elif 0xFF61 <= o <= 0xFF9F or 0xE000 <= o <= 0xF8FF or ch == "\ufffd":
            score -= 4                              # half-width katakana, private use: wrong guess
        elif not ch.isprintable():
            score -= 4
        else:
            score -= 1
    return score


def read_text_file(path):
    """
    Read a lyrics / subtitle file in whatever encoding it uses: UTF-8 (any language),
    Chinese GBK / Big5, Japanese Shift-JIS, Korean, and Western / Cyrillic / Greek /
    Arabic / Hebrew / Thai Windows encodings.
    """
    raw = Path(path).read_bytes()
    if raw[:3] == b"\xef\xbb\xbf":
        return raw[3:].decode("utf-8", errors="replace")
    if raw[:2] in (b"\xff\xfe", b"\xfe\xff"):
        return raw.decode("utf-16", errors="replace")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        pass
    best, best_score = None, None
    for enc in ENCODINGS:
        try:
            text = raw.decode(enc)
        except (UnicodeDecodeError, LookupError):
            continue
        sc = _plausibility(text, enc) / max(len(raw), 1)     # per byte, so multi-byte guesses are fair
        if best_score is None or sc > best_score:
            best, best_score = text, sc
    return best if best is not None else raw.decode("utf-8", errors="replace")


def strip_word_times(line):
    """Remove word-by-word timing marks. Latin words keep a space between them,
    Chinese / Japanese characters stay joined."""
    def gap(m):
        a = line[m.start() - 1] if m.start() > 0 else " "
        b = line[m.end()] if m.end() < len(line) else " "
        return " " if (a.isascii() and a.isalnum() and b.isascii() and b.isalnum()) else ""
    return re.sub(r" {2,}", " ", WORD_TIME_RE.sub(gap, line)).strip()


def stamp_to_sec(m):
    mins, sec = int(m.group(1)), m.group(2).replace(":", ".")
    return mins * 60 + float(sec)


def fmt_stamp(t):
    t = max(0.0, t)
    m, s = divmod(t, 60)
    return f"[{int(m):02d}:{s:05.2f}]"


def parse_lyrics(text, duration):
    """
    Text -> (list of [time, line] sorted by time, whether any time stamp was found).
    Lines may start with [mm:ss.xx]. Lines without one are placed evenly between their
    stamped neighbours, or across the whole song if nothing is stamped.
    """
    entries = []                                  # (time or None, text)
    for raw in text.splitlines():
        line = raw.strip()
        if not line or (META_RE.match(line) and not STAMP_RE.match(line)):
            continue
        stamps, rest = [], line
        while True:
            m = STAMP_RE.match(rest)
            if not m:
                break
            stamps.append(stamp_to_sec(m))
            rest = rest[m.end():].lstrip()
        rest = strip_word_times(rest)               # word-by-word times -> whole line
        if stamps:
            for t in stamps:
                entries.append((t, rest))
        else:
            entries.append((None, line))
    if not entries:
        return [], False
    timed = any(t is not None for t, _ in entries)
    end = max(duration, max((t for t, _ in entries if t is not None), default=0.0) + 1.0, 1.0)
    if not timed:
        n = len(entries)
        return [[round(end * i / n, 2), txt] for i, (_, txt) in enumerate(entries)], False

    out = []
    i = 0
    while i < len(entries):
        if entries[i][0] is not None:
            out.append([entries[i][0], entries[i][1]])
            i += 1
            continue
        j = i
        while j < len(entries) and entries[j][0] is None:
            j += 1
        before = out[-1][0] if out else 0.0
        after = entries[j][0] if j < len(entries) else end
        after = max(after, before)
        gap = j - i
        for k in range(gap):
            out.append([round(before + (after - before) * (k + 1) / (gap + 1), 2),
                        entries[i + k][1]])
        i = j
    out.sort(key=lambda e: e[0])
    return out, True


SRT_TIME_RE = re.compile(
    r"(\d+):(\d{1,2}):(\d{1,2})[,.](\d{1,3})\s*-->\s*(\d+):(\d{1,2}):(\d{1,2})[,.](\d{1,3})")
VTT_SHORT_RE = re.compile(r"(\d{1,2}):(\d{2})\.(\d{1,3})\s*-->\s*(\d{1,2}):(\d{2})\.(\d{1,3})")
HTML_TAG_RE = re.compile(r"<[^>]*>")
ASS_TAG_RE = re.compile(r"\{[^}]*\}")


def _hms(h, m, s_, frac):
    return int(h) * 3600 + int(m) * 60 + int(s_) + int(frac) / (10 ** len(frac))


def _add_cue(out, start, end, text_lines):
    """One subtitle cue -> lyric entries. Several lines of one cue (e.g. two languages)
    share one time, so they show together. A blank entry hides the lyric after a long gap."""
    rows = [r.strip() for r in text_lines if r.strip()]
    for r in rows:
        out.append([round(start, 2), r])
    if rows:
        out.append([round(end, 2), ""])


def _tidy(cues):
    cues.sort(key=lambda e: e[0])
    out = []
    for t, txt in cues:
        if txt == "":
            # drop a blank that is followed by a new line within 1 second
            out.append([t, txt])
            continue
        while out and out[-1][1] == "" and t - out[-1][0] < 1.0:
            out.pop()
        out.append([t, txt])
    while out and out[-1][1] == "":
        out.pop()
    return out


def parse_srt(text):
    """SubRip .srt and WebVTT .vtt"""
    cues, block = [], []

    def flush():
        if not block:
            return
        for k, line in enumerate(block):
            m = SRT_TIME_RE.search(line)
            if m:
                g = m.groups()
                a, b = _hms(*g[:4]), _hms(*g[4:])
                break
            m = VTT_SHORT_RE.search(line)
            if m:
                g = m.groups()
                a, b = _hms(0, *g[:3]), _hms(0, *g[3:])
                break
        else:
            return
        body = [HTML_TAG_RE.sub("", ASS_TAG_RE.sub("", x)) for x in block[k + 1:]]
        _add_cue(cues, a, b, body)

    for line in text.splitlines():
        if line.strip() == "":
            flush()
            block = []
        else:
            block.append(line.rstrip())
    flush()
    return _tidy(cues)


def parse_ass(text):
    """Advanced SubStation .ass / .ssa: the 'Dialogue:' lines of the [Events] section."""
    fields = ["layer", "start", "end", "style", "name", "marginl", "marginr", "marginv",
              "effect", "text"]
    cues = []
    for line in text.splitlines():
        low = line.strip().lower()
        if low.startswith("format:") and "text" in low:
            fields = [f.strip().lower() for f in line.split(":", 1)[1].split(",")]
        elif low.startswith("dialogue:"):
            parts = line.split(":", 1)[1].split(",", len(fields) - 1)
            if len(parts) < len(fields):
                continue
            row = dict(zip(fields, parts))
            try:
                h1, m1, s1 = row["start"].strip().split(":")
                h2, m2, s2 = row["end"].strip().split(":")
                a = int(h1) * 3600 + int(m1) * 60 + float(s1)
                b = int(h2) * 3600 + int(m2) * 60 + float(s2)
            except (KeyError, ValueError):
                continue
            body = ASS_TAG_RE.sub("", row.get("text", ""))
            body = body.replace("\\N", "\n").replace("\\n", "\n").replace("\\h", " ")
            _add_cue(cues, a, b, body.split("\n"))
    return _tidy(cues)


LYRIC_TYPES = [("Lyrics and subtitles", "*.txt *.lrc *.trc *.srt *.vtt *.ass *.ssa"),
               ("All files", "*.*")]


def load_lyrics_file(path):
    """
    Returns (text for the editor, shift in seconds, format name).
    Subtitles are converted to the editor's [mm:ss.xx] form; .txt / .lrc / .trc are kept
    as written so lines without times can still be tap-synced.
    """
    text = read_text_file(path)
    ext = Path(path).suffix.lower()
    head = text.lstrip()[:400].lower()
    if ext in (".ass", ".ssa") or "[script info]" in head or "[events]" in text.lower():
        return lyrics_to_text(parse_ass(text)), 0.0, "ASS / SSA subtitles"
    if ext in (".srt", ".vtt") or head.startswith("webvtt") or SRT_TIME_RE.search(text[:2000]):
        return lyrics_to_text(parse_srt(text)), 0.0, "SRT / VTT subtitles"
    shift = 0.0
    m = OFFSET_RE.search(text)
    if m:                       # LRC [offset:+500] = lyrics 0.5 s earlier
        shift = max(-30.0, min(30.0, -int(m.group(1)) / 1000))
    kind = {".lrc": "LRC", ".trc": "TRC"}.get(ext, "text")
    return text, shift, kind


def lyrics_to_text(lines):
    return "\n".join(f"{fmt_stamp(t)} {txt}" for t, txt in lines)


def current_lyric(lyr, pos):
    """The line that should be showing at song position `pos` (seconds)."""
    if not lyr or not lyr.get("lines"):
        return ""
    rate = lyr.get("rate", 1.0) or 1.0
    off = lyr.get("offset", 0.0)
    lines = lyr["lines"]
    times = [t / rate + off for t, _ in lines]
    i = bisect.bisect_right(times, pos) - 1
    if i < 0:
        return ""
    j = i
    while j > 0 and abs(lines[j - 1][0] - lines[i][0]) < 0.005:
        j -= 1
    return "\n".join(txt for _, txt in lines[j:i + 1] if txt)


class LyricsEditor:
    """
    Import lyrics, line them up with the song on a timeline, then Save.
      - Timeline: click to jump there, drag a yellow marker to move one line,
        arrow keys nudge the selected marker by 0.1 s.
      - Tap to sync: press Space as each line begins. Backspace undoes the last tap and
        jumps back so you can tap it again. Click a lyric row to re-tap from that row.
      - Shift moves every line; Lyric speed makes the whole lyric faster / slower.
    Lyrics never change when the song is trimmed; adjust them here instead.
    """
    PAD = 12
    GRAB = 6

    def __init__(self, app, sid):
        self.app = app
        self.sid = sid
        info = app.lib.songs[sid]
        self.duration = max(app.lib.duration(sid), 0.1)
        old = info.get("lyrics") or {"lines": [], "offset": 0.0, "rate": 1.0}
        self.work = {"lines": [list(x) for x in old.get("lines", [])],
                     "offset": float(old.get("offset", 0.0)), "rate": float(old.get("rate", 1.0))}
        self.tapping = False
        self.tap_lines = []
        self.tap_i = 0
        self.closed = False
        self.cursor = 0.0             # timeline position while this song isn't loaded
        self.view = [0.0, self.duration]
        self.drag = None              # ("marker", index) or ("seek", time)
        self.selected = None          # index of the highlighted marker
        self.wave_key = None
        self.peak = None
        self.loader = EnvelopeLoader(SONG_DIR / info["file"]) if ffmpeg_ok() else None

        w = self.win = tk.Toplevel(app.root)
        w.title(f"Lyrics - {info['title']}")
        w.geometry("780x760")
        w.minsize(580, 620)
        w.protocol("WM_DELETE_WINDOW", self.cancel)

        top = ttk.Frame(w, padding=(10, 8, 10, 2))
        top.pack(fill="x")
        ttk.Button(top, text="Import file...", command=self.import_txt).pack(side="left", padx=2)
        ttk.Button(top, text="Apply text", command=self.apply_text).pack(side="left", padx=2)
        ttk.Button(top, text="Remove lyrics", command=self.remove).pack(side="left", padx=2)

        ttk.Label(w, foreground="gray", wraplength=750, padding=(10, 2), text=
                  "Import .txt .lrc .trc .srt .vtt .ass or .ssa, in any language. One lyric line "
                  "per row; a row may start with a time like [01:23.45]. Press 'Apply text' "
                  "after typing changes.").pack(fill="x")

        box = ttk.Frame(w, padding=(10, 2))
        box.pack(fill="both", expand=True)
        self.text = tk.Text(box, wrap="word", height=8, undo=True)
        sb = ttk.Scrollbar(box, command=self.text.yview)
        self.text.configure(yscrollcommand=sb.set)
        self.text.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.text.tag_configure("done", foreground="#8e8e93")
        self.text.tag_configure("next", background="#d6e8ff", foreground="#000000")
        self.text.insert("1.0", lyrics_to_text(self.work["lines"]))
        self.text.bind("<Button-1>", self.on_text_click)

        # ---- timeline ----
        tl = ttk.Frame(w, padding=(10, 6, 10, 0))
        tl.pack(fill="x")
        self.canvas = tk.Canvas(tl, height=130, bg="#1c1c1e", highlightthickness=0)
        self.canvas.pack(fill="x")
        self.hbar = ttk.Scrollbar(tl, orient="horizontal", command=self.on_scroll)
        self.hbar.pack(fill="x")
        c = self.canvas
        c.bind("<ButtonPress-1>", self.on_press)
        c.bind("<B1-Motion>", self.on_motion)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<Configure>", lambda e: setattr(self, "wave_key", None))
        c.bind("<MouseWheel>", self.on_wheel)
        c.bind("<Shift-MouseWheel>", self.on_wheel)
        c.bind("<Button-4>", lambda e: self.on_scroll("scroll", -1, "units"))
        c.bind("<Button-5>", lambda e: self.on_scroll("scroll", 1, "units"))
        c.bind("<Left>", lambda e: self.nudge_marker(-0.1))
        c.bind("<Right>", lambda e: self.nudge_marker(0.1))

        transport = ttk.Frame(w, padding=(10, 4))
        transport.pack(fill="x")
        self.play_btn = ttk.Button(transport, text="Play", width=7, command=self.play_pause)
        self.play_btn.pack(side="left", padx=2)
        ttk.Button(transport, text="-5s", width=4, command=lambda: self.jump(-5)).pack(side="left", padx=2)
        ttk.Button(transport, text="+5s", width=4, command=lambda: self.jump(5)).pack(side="left", padx=2)
        self.pos_label = ttk.Label(transport, text="", width=20)
        self.pos_label.pack(side="left", padx=8)
        for text, cmd in (("Zoom -", lambda: self.zoom(2.0)), ("Zoom +", lambda: self.zoom(0.5)),
                          ("Fit", self.fit)):
            ttk.Button(transport, text=text, command=cmd).pack(side="right", padx=2)

        tap = ttk.Frame(w, padding=(10, 4, 10, 2))
        tap.pack(fill="x")
        self.tap_btn = ttk.Button(tap, text="Tap to sync", command=self.tap_start)
        self.tap_btn.pack(side="left", padx=2)
        self.undo_btn = ttk.Button(tap, text="Undo tap (Backspace)", command=self.undo_tap)
        self.stop_tap_btn = ttk.Button(tap, text="Stop syncing", command=self.tap_stop)
        self.tap_hint = ttk.Label(tap, text="Click the timeline to jump. Drag a yellow marker "
                                            "to move one line.", foreground="gray", wraplength=420)
        self.tap_hint.pack(side="left", padx=6)

        adj = ttk.Frame(w, padding=(10, 4))
        adj.pack(fill="x")
        adj.columnconfigure(1, weight=1)
        ttk.Label(adj, text="Shift").grid(row=0, column=0, sticky="w")
        self.off_var = tk.DoubleVar(value=self.work["offset"])
        ttk.Scale(adj, from_=-30, to=30, variable=self.off_var,
                  command=lambda v: self.on_adjust()).grid(row=0, column=1, sticky="ew", padx=6)
        fine = ttk.Frame(adj)
        fine.grid(row=0, column=2)
        ttk.Button(fine, text="-0.5s", width=5, command=lambda: self.nudge(-0.5)).pack(side="left")
        ttk.Button(fine, text="+0.5s", width=5, command=lambda: self.nudge(0.5)).pack(side="left")
        ttk.Button(fine, text="Reset", width=6, command=self.reset_shift).pack(side="left", padx=(4, 0))
        self.off_label = ttk.Label(adj, width=24)
        self.off_label.grid(row=1, column=1, sticky="w", padx=6)
        ttk.Label(adj, text="Lyric speed").grid(row=2, column=0, sticky="w", pady=(4, 0))
        self.rate_var = tk.DoubleVar(value=self.work["rate"])
        ttk.Scale(adj, from_=0.5, to=2.0, variable=self.rate_var,
                  command=lambda v: self.on_adjust()).grid(row=2, column=1, sticky="ew", padx=6,
                                                           pady=(4, 0))
        ttk.Button(adj, text="Reset speed", width=11, command=self.reset_speed).grid(row=2, column=2,
                                                                                       pady=(4, 0))
        self.rate_label = ttk.Label(adj, width=30)
        self.rate_label.grid(row=3, column=1, sticky="w", padx=6)

        self.preview = ttk.Label(w, text="", foreground=LYRIC_BLUE, anchor="center",
                                 justify="center", wraplength=750, padding=(10, 4))
        self.preview.pack(fill="x")

        bottom = ttk.Frame(w, padding=(10, 2, 10, 10))
        bottom.pack(fill="x")
        ttk.Button(bottom, text="Save", command=self.save).pack(side="right", padx=2)
        ttk.Button(bottom, text="Cancel", command=self.cancel).pack(side="right", padx=2)

        w.bind("<space>", self.on_space)
        w.bind("<BackSpace>", self.on_backspace)
        self._labels()
        self._loop()

    # ---------------------------------------------------------- lines on the timeline
    def active(self):
        return self.tap_lines if self.tapping else self.work["lines"]

    def eff(self, t):
        """Raw lyric time -> where it shows on the song timeline (after shift and speed)."""
        return t / (self.work["rate"] or 1.0) + self.work["offset"]

    def raw(self, e):
        return (e - self.work["offset"]) * (self.work["rate"] or 1.0)

    def x_of(self, v):
        width = max(self.canvas.winfo_width() - 2 * self.PAD, 1)
        v0, v1 = self.view
        return self.PAD + (v - v0) / max(v1 - v0, 1e-6) * width

    def v_of(self, x):
        width = max(self.canvas.winfo_width() - 2 * self.PAD, 1)
        v0, v1 = self.view
        return min(max(v0 + (x - self.PAD) / width * (v1 - v0), 0.0), self.duration)

    # ---------------------------------------------------------- playback (drives the main player)
    def this_song_loaded(self):
        return self.app.current_id == self.sid

    def playhead(self):
        if self.drag and self.drag[0] == "seek":
            return self.drag[1]
        if self.this_song_loaded():
            return self.app.src_pos()
        return self.cursor

    def seek(self, t):
        app = self.app
        t = min(max(t, 0.0), max(self.duration - 0.1, 0.0))
        self.cursor = t
        if not self.this_song_loaded() or app.busy:
            return
        if app.reverse:
            self.tap_hint.config(text="Turn Twin Peak OFF to work on lyrics.")
            return
        if app.state == "stopped":
            app.resume_src = t
            app.update_progress()
        else:
            app._play_at(self.sid, t, paused=(app.state == "paused"))

    def play_pause(self):
        app = self.app
        if app.reverse:
            messagebox.showinfo("Lyrics", "Turn Twin Peak OFF first.", parent=self.win)
            return
        if self.this_song_loaded() and app.state in ("playing", "paused"):
            app.play_pause()
        else:
            start = app.resume_src if self.this_song_loaded() else self.cursor
            app._begin(self.sid, start)

    def jump(self, d):
        self.seek(self.playhead() + d)

    # ---------------------------------------------------------- mouse / keys on the timeline
    def _marker_at(self, x):
        best, best_d = None, self.GRAB + 1
        for i, (t, _) in enumerate(self.active()):
            if t is None:
                continue
            d = abs(self.x_of(self.eff(t)) - x)
            if d < best_d:
                best, best_d = i, d
        return best

    def on_press(self, e):
        self.canvas.focus_set()
        i = self._marker_at(e.x)
        if i is not None:
            self.drag = ("marker", i)
            self.selected = i
        else:
            self.drag = ("seek", self.v_of(e.x))

    def on_motion(self, e):
        if not self.drag:
            return
        if self.drag[0] == "seek":
            self.drag = ("seek", self.v_of(e.x))
            return
        self._move_marker(self.drag[1], self.v_of(e.x))

    def on_release(self, e):
        if not self.drag:
            return
        kind, val = self.drag
        self.drag = None
        if kind == "seek":
            self.seek(val)
        else:
            self._refresh_text()

    def _move_marker(self, i, e):
        """Put line i at timeline time e, without passing its neighbours."""
        lines = self.active()
        prev = [self.eff(t) for t, _ in lines[:i] if t is not None]
        nxt = [self.eff(t) for t, _ in lines[i + 1:] if t is not None]
        lo = prev[-1] + 0.05 if prev else 0.0
        hi = nxt[0] - 0.05 if nxt else self.duration
        e = min(max(e, lo), max(hi, lo))
        lines[i][0] = round(max(self.raw(e), 0.0), 2)

    def nudge_marker(self, d):
        lines = self.active()
        if self.selected is None or self.selected >= len(lines) or lines[self.selected][0] is None:
            return "break"
        self._move_marker(self.selected, self.eff(lines[self.selected][0]) + d)
        self._refresh_text()
        return "break"

    def on_wheel(self, e):
        if e.delta:
            self.on_scroll("scroll", -1 if e.delta > 0 else 1, "units")

    def on_scroll(self, *args):
        v0, v1 = self.view
        span = v1 - v0
        if args[0] == "moveto":
            nv0 = float(args[1]) * self.duration
        elif args[0] == "scroll":
            nv0 = v0 + int(args[1]) * span * (0.1 if args[2] == "units" else 0.9)
        else:
            return
        nv0 = min(max(nv0, 0.0), max(self.duration - span, 0.0))
        self.view = [nv0, nv0 + span]

    def zoom(self, factor):
        v0, v1 = self.view
        span = min(max((v1 - v0) * factor, min(5.0, self.duration)), self.duration)
        p = self.playhead()
        center = p if v0 <= p <= v1 else (v0 + v1) / 2
        nv0 = min(max(center - span / 2, 0.0), self.duration - span)
        self.view = [nv0, nv0 + span]

    def fit(self):
        self.view = [0.0, self.duration]

    # ---------------------------------------------------------- drawing
    def _draw_wave(self):
        c = self.canvas
        W, H = c.winfo_width(), c.winfo_height()
        env = self.loader.env if self.loader else array.array("H")
        n = len(env)
        done = bool(self.loader and self.loader.done)
        key = (W, H, round(self.view[0], 3), round(self.view[1], 3), done or n // 4000)
        if key == self.wave_key:
            return
        self.wave_key = key
        c.delete("wave")
        if W < 40:
            return
        if done and self.peak is None:
            self.peak = max(env) if n else 1
        peak = self.peak or (max(env) if n else 1) or 1
        top, bottom = 26, H - 18
        mid, half = (top + bottom) / 2, (bottom - top) / 2 - 2
        v0, v1 = self.view
        inner = W - 2 * self.PAD
        step = 2
        for px in range(0, inner, step):
            a = v0 + px / inner * (v1 - v0)
            b = v0 + (px + step) / inner * (v1 - v0)
            i0, i1 = int(a * ENV_RATE), max(int(b * ENV_RATE), int(a * ENV_RATE) + 1)
            x = self.PAD + px
            if i0 >= n:
                c.create_line(x, mid - 1, x, mid + 1, fill="#3a3a3c", tags="wave")
                continue
            h = max(1.0, max(env[i0:min(i1, n)]) / peak * half)
            c.create_line(x, mid - h, x, mid + h, fill="#5a5a5e", tags="wave")

    def _draw_overlay(self):
        c = self.canvas
        c.delete("over")
        W, H = c.winfo_width(), c.winfo_height()
        if W < 40:
            return
        top, bottom = 26, H - 18
        lines = self.active()
        xs = [(i, self.x_of(self.eff(t)), txt) for i, (t, txt) in enumerate(lines) if t is not None]
        for k, (i, x, txt) in enumerate(xs):
            if x < self.PAD - 2 or x > W - self.PAD + 2:
                continue
            color = "#ff9f0a" if i == self.selected else "#ffd60a"
            c.create_line(x, top - 4, x, bottom, fill=color, width=2, tags="over")
            c.create_rectangle(x - 1, top - 14, x + 16, top - 3, fill=color, outline="", tags="over")
            c.create_text(x + 2, top - 9, text=str(i + 1), anchor="w", fill="#000000",
                          font=("TkDefaultFont", 8), tags="over")
            room = (xs[k + 1][1] if k + 1 < len(xs) else W - self.PAD) - x - 6
            if room > 30 and txt:
                chars = max(1, int(room / 7))
                c.create_text(x + 4, bottom - 6, text=txt[:chars], anchor="sw", fill="#e5e5ea",
                              font=("TkDefaultFont", 9), tags="over")
        p = self.playhead()
        xp = self.x_of(p)
        if self.PAD - 2 <= xp <= W - self.PAD + 2:
            c.create_line(xp, 4, xp, H - 4, fill=LYRIC_BLUE, width=2, tags="over")
        c.create_text(self.PAD, H - 8, text=fmt_precise(self.view[0]), fill="#aaaaaa",
                      anchor="w", tags="over")
        c.create_text(W - self.PAD, H - 8, text=fmt_precise(self.view[1]), fill="#aaaaaa",
                      anchor="e", tags="over")

    def _loop(self):
        if self.closed:
            return
        app = self.app
        playing = self.this_song_loaded() and app.state == "playing"
        if playing and not self.drag:                 # keep the playhead in view
            p = app.src_pos()
            v0, v1 = self.view
            if not v0 <= p <= v1:
                span = v1 - v0
                nv0 = min(max(p - span * 0.1, 0.0), max(self.duration - span, 0.0))
                self.view = [nv0, nv0 + span]
        self._draw_wave()
        self._draw_overlay()
        L = self.duration
        self.hbar.set(self.view[0] / L, self.view[1] / L)
        self.pos_label.config(text=f"{fmt_precise(self.playhead())} / {fmt_precise(L)}")
        want = "Pause" if playing else "Play"
        if self.play_btn.cget("text") != want:
            self.play_btn.config(text=want)
        self.win.after(70, self._loop)

    def tick(self):
        """Called by the main window: the lyric preview under the timeline."""
        if self.closed:
            return
        if self.this_song_loaded() and not self.app.reverse:
            src = {"lines": [l for l in self.tap_lines if l[0] is not None]} if self.tapping else self.work
            text = current_lyric(src, self.app.src_pos())
        else:
            text = "(press Play to preview)"
        if self.preview.cget("text") != text:
            self.preview.config(text=text)

    # ---------------------------------------------------------- text <-> lines
    def _refresh_text(self):
        if self.tapping:
            self._show_tap()
        else:
            self.text.delete("1.0", "end")
            self.text.insert("1.0", lyrics_to_text(self.work["lines"]))

    def import_txt(self):
        if self.tapping:
            self.tap_stop()
        path = filedialog.askopenfilename(parent=self.win, title="Choose a lyrics file",
                                          filetypes=LYRIC_TYPES)
        if not path:
            return
        if file_mb(path) > 2:
            messagebox.showerror("Too large", "That file is too big to be a lyrics file.",
                                 parent=self.win)
            return
        text, shift, kind = load_lyrics_file(path)
        self.text.delete("1.0", "end")
        self.text.insert("1.0", text)
        lines = self.apply_text()
        if shift:
            self.off_var.set(shift)
            self.on_adjust()
        if not lines:
            self.tap_hint.config(text="No lyrics were found in that file.")
        elif kind != "text":
            self.tap_hint.config(text=f"Imported {kind}: {len(lines)} lines with times.")

    def apply_text(self):
        if self.tapping:
            return self.work["lines"]
        lines, timed = parse_lyrics(self.text.get("1.0", "end"), self.duration)
        self.work["lines"] = lines
        self.selected = None
        if lines and not timed:
            self.tap_hint.config(text="No times found, so lines are spread evenly. "
                                      "Tap to sync lines them up properly.")
        return lines

    def remove(self):
        if self.tapping:
            self.tap_stop()
        self.text.delete("1.0", "end")
        self.work["lines"] = []
        self.selected = None

    # ---------------------------------------------------------- shift + speed
    def on_adjust(self):
        self.work["offset"] = round(self.off_var.get(), 1)
        self.work["rate"] = round(self.rate_var.get(), 2)
        self._labels()

    def nudge(self, d):
        self.off_var.set(max(-30.0, min(30.0, self.off_var.get() + d)))
        self.on_adjust()

    def reset_shift(self):
        self.off_var.set(0.0)
        self.on_adjust()

    def reset_speed(self):
        self.rate_var.set(1.0)
        self.on_adjust()

    def reset_adjust(self):          # used when Tap to sync starts
        self.off_var.set(0.0)
        self.rate_var.set(1.0)
        self.on_adjust()

    def _labels(self):
        o, r = self.work["offset"], self.work["rate"]
        when = "(lyrics later)" if o > 0 else "(lyrics earlier)" if o < 0 else ""
        self.off_label.config(text=f"{o:+.1f} s {when}".strip())
        self.rate_label.config(text=f"{r:.2f}x " + ("(lyrics run faster)" if r > 1.001 else
                                                    "(lyrics run slower)" if r < 0.999 else "(normal)"))

    # ---------------------------------------------------------- tap to sync
    def tap_start(self):
        app = self.app
        if app.reverse:
            messagebox.showinfo("Tap to sync", "Turn Twin Peak OFF first.", parent=self.win)
            return
        lines = [txt for _, txt in parse_lyrics(self.text.get("1.0", "end"), self.duration)[0]]
        if not lines:
            messagebox.showinfo("Tap to sync", "Import or type the lyrics first.", parent=self.win)
            return
        if not messagebox.askyesno(
                "Tap to sync",
                "The song plays from the start. Press SPACE when each line begins; the "
                "highlighted row is the next one.\n\n"
                "Tapped too early or too late? Press BACKSPACE: the last tap is undone and the "
                "song jumps back so you can tap it again. You can also click any row to "
                "re-tap from there, or click the timeline to jump.\n\n"
                "Shift and lyric speed are reset to normal. Start?", parent=self.win):
            return
        self.reset_adjust()
        self.tap_lines = [[None, txt] for txt in lines]
        self.tap_i = 0
        self.tapping = True
        self.selected = None
        self.tap_btn.config(text="Tap (Space)", command=self.tap)
        self.undo_btn.pack(side="left", padx=2, after=self.tap_btn)
        self.stop_tap_btn.pack(side="left", padx=2, after=self.undo_btn)
        self._show_tap()
        app._begin(self.sid, 0.0)
        self.win.lift()
        self.win.focus_force()
        self.canvas.focus_set()

    def on_space(self, event):
        if self.tapping:
            self.tap()
            return "break"
        return None

    def on_backspace(self, event):
        if self.tapping:
            self.undo_tap()
            return "break"
        return None

    def tap(self):
        app = self.app
        if not self.tapping:
            return
        if not self.this_song_loaded() or app.state != "playing":
            self.tap_hint.config(text="The song isn't playing. Press Play.")
            return
        t = round(app.src_pos(), 2)
        i = self.tap_i
        prev = [x for x, _ in self.tap_lines[:i] if x is not None]
        if prev and t < prev[-1]:
            t = prev[-1]
        self.tap_lines[i][0] = t
        for row in self.tap_lines[i + 1:]:       # later taps that now come too early are cleared
            if row[0] is not None and row[0] < t:
                row[0] = None
        self.tap_i += 1
        if self.tap_i >= len(self.tap_lines):
            self.tap_stop()
        else:
            self._show_tap()

    def _rewind_to(self, i):
        """Jump to just before the line before row i, so row i can be tapped again."""
        prev = [x for x, _ in self.tap_lines[:i] if x is not None]
        self.seek(max(0.0, (prev[-1] if prev else 0.0) - 0.5))

    def undo_tap(self):
        if not self.tapping or self.tap_i == 0:
            return
        self.tap_i -= 1
        self.tap_lines[self.tap_i][0] = None
        self._rewind_to(self.tap_i)
        self._show_tap()

    def on_text_click(self, event):
        if not self.tapping:
            return None
        row = int(self.text.index(f"@{event.x},{event.y}").split(".")[0]) - 1
        if 0 <= row < len(self.tap_lines):
            self.tap_i = row
            self.tap_lines[row][0] = None
            self._rewind_to(row)
            self._show_tap()
        self.canvas.focus_set()
        return "break"

    def _show_tap(self):
        t = self.text
        t.config(state="normal")
        t.delete("1.0", "end")
        for k, (time_, txt) in enumerate(self.tap_lines):
            prefix = fmt_stamp(time_) + " " if time_ is not None else ""
            tag = "next" if k == self.tap_i else "done" if time_ is not None else ""
            t.insert("end", prefix + txt + "\n", tag)
        t.config(state="disabled")
        t.see(f"{self.tap_i + 1}.0")
        self.tap_hint.config(text=f"Next: line {self.tap_i + 1} of {len(self.tap_lines)}")

    def tap_stop(self):
        if not self.tapping:
            return
        self.tapping = False
        self.undo_btn.pack_forget()
        self.stop_tap_btn.pack_forget()
        self.tap_btn.config(text="Tap to sync", command=self.tap_start)
        self.text.config(state="normal")
        rows = [(fmt_stamp(t) + " " if t is not None else "") + txt for t, txt in self.tap_lines]
        self.text.delete("1.0", "end")
        self.text.insert("1.0", "\n".join(rows))
        self.apply_text()
        self._refresh_text()
        done = sum(1 for t, _ in self.tap_lines if t is not None)
        self.tap_hint.config(text=f"Synced {done} of {len(self.tap_lines)} lines. Untapped lines "
                                  "were spread out. Drag markers to fine-tune, then Save.")

    # ---------------------------------------------------------- save / close
    def save(self):
        if self.tapping:
            self.tap_stop()
        if self.sid not in self.app.lib.songs:
            self._close()
            return
        lines, _ = parse_lyrics(self.text.get("1.0", "end"), self.duration)
        self.work["lines"] = lines
        info = self.app.lib.songs[self.sid]
        if lines:
            info["lyrics"] = {"lines": lines, "offset": self.work["offset"],
                              "rate": self.work["rate"]}
        else:
            info.pop("lyrics", None)
        self.app.lib.save()
        self._close()
        self.app.flash("Lyrics saved.")

    def cancel(self):
        self._close()

    def _close(self):
        if self.closed:
            return
        self.closed = True
        self.tapping = False
        if self.loader:
            self.loader.cancel()
        self.win.destroy()
        self.app.lyr_editor = None
        self.app._last_lyric = None



# ============================================================ audio output devices
def output_devices():
    """Sound outputs SDL can see (speakers, headphones, AirPods...). Empty if unsupported."""
    try:
        from pygame._sdl2 import audio as sdl2_audio
        return [str(n) for n in sdl2_audio.get_audio_device_names(False)]
    except Exception:
        return []


def init_mixer(device=None):
    """Start the audio output. Falls back to the system default if the device is gone."""
    if device:
        try:
            pygame.mixer.init(devicename=device)
            return True
        except (pygame.error, TypeError):
            pass
    pygame.mixer.init()
    return not device


# ============================================================ settings window
def key_label(spec):
    if not spec:
        return "(none)"
    parts = spec.split("-")
    if parts[-1] == "":                       # the minus key itself, e.g. 'Command--'
        parts = parts[:-2] + ["minus"]
    names = {"Command": "Cmd", "Control": "Ctrl", "Option": "Option", "Alt": "Alt",
             "Shift": "Shift", "Right": "\u2192", "Left": "\u2190", "Up": "\u2191",
             "Down": "\u2193", "space": "Space", "equal": "=", "minus": "-", "plus": "+",
             "slash": "/", "comma": ",", "period": ".", "semicolon": ";", "apostrophe": "'",
             "bracketleft": "[", "bracketright": "]", "backslash": "\\", "grave": "`",
             "Return": "Return", "BackSpace": "Backspace", "Prior": "Page Up",
             "Next": "Page Down"}
    key = parts[-1]
    mods = [names.get(m, m) for m in parts[:-1]]
    key = names.get(key, key.upper() if len(key) == 1 else key)
    return "+".join(mods + [key])


class SettingsWindow:
    def __init__(self, app):
        self.app = app
        self.capturing = None
        w = self.win = tk.Toplevel(app.root)
        w.title("Settings")
        w.geometry("520x500")
        w.minsize(460, 440)
        w.protocol("WM_DELETE_WINDOW", self.close)
        nb = ttk.Notebook(w)
        nb.pack(fill="both", expand=True, padx=8, pady=8)

        # ---- Sound ----
        snd = ttk.Frame(nb, padding=12)
        nb.add(snd, text="Sound")
        ttk.Label(snd, text="Sound output").pack(anchor="w")
        devices = output_devices()
        self.device_var = tk.StringVar(value=app.lib.settings.get("device") or "System default")
        box = ttk.Combobox(snd, values=["System default"] + devices, textvariable=self.device_var,
                           state="readonly", width=40)
        box.pack(anchor="w", pady=4)
        box.bind("<<ComboboxSelected>>", lambda e: self.apply_device())
        ttk.Label(snd, foreground="gray", wraplength=460, justify="left", text=
                  "'System default' follows your computer's own sound setting, so headphones, "
                  "AirPods and speakers work automatically when you switch them in the system. "
                  "Pick a device here only to keep this player on one output." +
                  ("" if devices else "\n\nThis computer didn't report a device list, so only "
                                      "'System default' is available.")).pack(anchor="w", pady=6)
        self.smooth_var = tk.BooleanVar(value=app.smooth)
        ttk.Checkbutton(snd, text="Smooth transitions (fade out, then fade in the next song)",
                        variable=self.smooth_var, command=self.apply_smooth).pack(anchor="w", pady=(14, 0))

        # ---- Shortcuts ----
        sc = ttk.Frame(nb, padding=12)
        nb.add(sc, text="Shortcuts")
        self.keys_on = tk.BooleanVar(value=app.lib.settings.get("keys_on", True))
        ttk.Checkbutton(sc, text="Enable keyboard shortcuts", variable=self.keys_on,
                        command=self.apply_keys).pack(anchor="w")
        grid = ttk.Frame(sc)
        grid.pack(fill="x", pady=8)
        self.key_buttons = {}
        for r, (act, label, _default) in enumerate(SHORTCUT_ACTIONS):
            ttk.Label(grid, text=label).grid(row=r, column=0, sticky="w", pady=2)
            b = ttk.Button(grid, width=18, command=lambda a=act: self.start_capture(a))
            b.grid(row=r, column=1, padx=6, pady=2)
            ttk.Button(grid, text="Clear", width=6,
                       command=lambda a=act: self.set_key(a, "")).grid(row=r, column=2)
            self.key_buttons[act] = b
        ttk.Button(sc, text="Restore defaults", command=self.restore_keys).pack(anchor="w")
        self.key_hint = ttk.Label(sc, foreground="gray", wraplength=460, justify="left", text=
                                  "Click a key box, then press any key or combination: Space, a "
                                  "letter, an arrow, with or without Cmd / Ctrl / Option. Esc "
                                  "cancels. Shortcuts work only while the main window is in front, "
                                  "and plain keys never fire while you type in the search box.")
        self.key_hint.pack(anchor="w", pady=6)
        self.refresh_keys()

        # ---- Feedback ----
        fb = ttk.Frame(nb, padding=12)
        nb.add(fb, text="Feedback")
        ttk.Label(fb, wraplength=460, justify="left",
                  text="Found a bug or have an idea? The form opens in your browser.").pack(anchor="w")
        ttk.Button(fb, text="Open feedback form", command=lambda: webbrowser.open(FEEDBACK_URL)
                   ).pack(anchor="w", pady=8)

        # an invisible frame takes the keyboard while a key is being recorded, so no button
        # can grab the key press first
        self.sink = tk.Frame(w, width=1, height=1, takefocus=1, highlightthickness=0)
        self.sink.place(x=0, y=0)
        self.sink.bind("<KeyPress>", self.on_key)
        self.sink.bind("<FocusOut>", lambda e: self.cancel_capture())

    # ---- sound
    def apply_device(self):
        name = self.device_var.get()
        ok = self.app.switch_device(None if name == "System default" else name)
        if not ok:
            messagebox.showwarning("Sound output", "That device couldn't be opened, so the "
                                   "system default is used.", parent=self.win)
            self.device_var.set("System default")

    def apply_smooth(self):
        self.app.smooth = bool(self.smooth_var.get())
        self.app.lib.settings["smooth"] = self.app.smooth
        self.app.lib.save()

    # ---- shortcuts
    def keys(self):
        return self.app.shortcut_map()

    def refresh_keys(self):
        keys = self.keys()
        for act, b in self.key_buttons.items():
            b.config(text="Press keys..." if act == self.capturing else key_label(keys.get(act)))

    def start_capture(self, act):
        self.capturing = act
        self.refresh_keys()
        self.win.focus_force()
        self.sink.focus_force()

    def cancel_capture(self):
        if self.capturing:
            self.capturing = None
            self.refresh_keys()

    def on_key(self, e):
        if not self.capturing:
            return None
        spec = event_spec(e)
        if spec is None:                 # only Shift / Cmd / ... so far: keep waiting
            return "break"
        act, self.capturing = self.capturing, None
        if spec == "Escape":
            self.refresh_keys()
            return "break"
        owner = next((lbl for a, lbl, _ in SHORTCUT_ACTIONS
                      if a != act and self.keys().get(a) == spec), None)
        self.set_key(act, spec)
        self.key_hint.config(text=f"Saved: {key_label(spec)}." +
                                  (f" It was taken from '{owner}', which now has no key." if owner else ""))
        return "break"

    def set_key(self, act, spec):
        keys = self.keys()
        for other, val in keys.items():          # a combination belongs to one action only
            if spec and other != act and val == spec:
                keys[other] = ""
        keys[act] = spec
        self.app.lib.settings["keys"] = keys
        self.app.lib.save()
        self.app.apply_shortcuts()
        self.refresh_keys()

    def restore_keys(self):
        self.app.lib.settings["keys"] = {a: d for a, _, d in SHORTCUT_ACTIONS}
        self.app.lib.settings["keys_v"] = KEYS_VERSION
        self.app.lib.save()
        self.app.apply_shortcuts()
        self.refresh_keys()

    def apply_keys(self):
        self.app.lib.settings["keys_on"] = bool(self.keys_on.get())
        self.app.lib.save()
        self.app.apply_shortcuts()

    def close(self):
        self.capturing = None
        self.win.destroy()
        self.app.settings_win = None



# ============================================================ background import
BOX_OFF, BOX_ON = '☐ ', '☑ '


class ImportJob:
    """
    Converts files one after another in a background thread, so the window stays usable.
    ffmpeg does the heavy work in its own process either way; this only stops the window
    from waiting for it. Finished songs are handed to the main window through `done`.
    """

    def __init__(self, paths, kbps, into):
        self.lock = threading.Lock()
        self.items = [(p, kbps, into) for p in paths]
        self.index = 0
        self.name = ""
        self.cur_t = 0.0
        self.cur_dur = 0.0
        self.done = []          # (src Path, dst Path, kbps, into, duration)
        self.failures = []
        self.finished = False
        self.cancelled = False
        self.proc = None
        threading.Thread(target=self._run, daemon=True).start()

    def add(self, paths, kbps, into):
        """Queue more files. False if the job already ended (start a new one then)."""
        with self.lock:
            if self.finished:
                return False
            self.items.extend((p, kbps, into) for p in paths)
            return True

    def counts(self):
        with self.lock:
            return self.index, len(self.items)

    def _run(self):
        while True:
            with self.lock:
                if self.cancelled or self.index >= len(self.items):
                    self.finished = True
                    return
                p, target, into = self.items[self.index]
            src = Path(p)
            self.name, self.cur_t, self.cur_dur = src.name, 0.0, 0.0
            problem = None
            try:
                size = file_gb(src)
            except OSError:
                size, problem = 0, "file not found"
            if not problem and size > MAX_UPLOAD_GB:
                problem = f"too large ({size:.1f} GB, limit {MAX_UPLOAD_GB} GB)"
            if not problem and free_gb() < MIN_FREE_GB:
                problem = f"not enough free disk space (need at least {MIN_FREE_GB} GB)"
            if problem:
                with self.lock:
                    self.failures.append(f"{src.name}: {problem}")
                    self.index += 1
                continue
            dur, src_kbps = probe_info(src)
            self.cur_dur = dur
            kbps = choose_kbps(target, src_kbps)
            dst = unique_path(SONG_DIR, safe_stem(src.stem), ".mp3")
            dst.touch()                                  # reserve the name
            ok, err = run_ffmpeg(["-i", src, "-vn", "-map", "0:a:0", *mp3_args(kbps), dst],
                                 progress=lambda t: setattr(self, "cur_t", t),
                                 on_start=lambda pr: setattr(self, "proc", pr))
            self.proc = None
            if self.cancelled:
                dst.unlink(missing_ok=True)
                with self.lock:
                    self.finished = True
                return
            with self.lock:
                if ok and dst.exists() and dst.stat().st_size > 0:
                    self.done.append((src, dst, kbps, into, probe_duration(dst)))
                else:
                    dst.unlink(missing_ok=True)
                    self.failures.append(
                        f"{src.name}: {last_line(err) or 'conversion failed (no audio track found?)'}")
                self.index += 1

    def take_done(self):
        with self.lock:
            out, self.done = self.done, []
            return out

    def cancel(self):
        self.cancelled = True
        pr = self.proc
        if pr is not None:
            try:
                pr.kill()
            except OSError:
                pass


# ============================================================ the app
class PlayerApp:
    def __init__(self, root):
        self.root = root
        root.title("Local Audio Player")
        root.geometry(f"{BASE_W}x{BASE_H}")
        root.minsize(560, 400)

        self.lib = Library()
        self.lib.sync_names()          # turns old random file names into song names
        if not init_mixer(self.lib.settings.get("device")):
            self.lib.settings.pop("device", None)
        self.volume = float(self.lib.settings.get("volume", 0.7))
        self.smooth = bool(self.lib.settings.get("smooth", False))
        self._fading = False
        self._pending = None
        self._key_actions = {}
        self.import_job = None
        self._drag = None
        self._drop_mark = None
        self.row_text = {}
        self._boxes_shown = set()
        self.settings_win = None
        self._search_hits = []
        self._search_i = 0
        self._search_job = None

        self.ctx = SINGLES
        self.queue = []
        self.current_id = None
        self.state = "stopped"         # "playing" | "paused" | "stopped"
        self.base = 0.0
        self.acc = 0.0
        self.t_resume = 0.0
        self.resume_src = 0.0
        self.seg_start = 0.0
        self.seg_speed = 1.0
        self.seg_len = 0.0
        self.total_src = 0.0
        self.dur = 0.0
        self.chunk_path = None
        self.busy = False              # rendering a playback piece
        self.dragging = False
        self.cover_img = None
        self.shown_cover = None
        self.history = []              # songs played before (for Prev in Shuffle)
        self.shuffle_bag = []          # songs still to come in this shuffle round
        self.shuffle_ctx = None
        self.editor = None
        self.lyr_editor = None
        self._last_lyric = None
        self.node_map = {}
        self.mode = tk.StringVar(value=MODES[0])
        self.speed_var = tk.StringVar(value="1.0x")
        self.reverse = False
        self._flash_job = None

        self.scaler = UiScaler(root, self.on_scale)
        self.title_font = self.scaler.font(15, "bold")

        self._build_ui()
        self._build_menu()
        self._build_mini()
        self.root.bind("<KeyPress>", self.on_key_global)
        self._no_focus_buttons(self.root)
        self._set_window_icon()
        self._style_tree()
        self.refresh_tree()
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.root.after(200, self._tick)

        if not ffmpeg_ok():
            messagebox.showwarning("ffmpeg missing", "ffmpeg was not found.\n\n" + ffmpeg_search_report())

    @property
    def speed_value(self):
        return float(self.speed_var.get().rstrip("x"))

    def ctx_name(self, ctx):
        return "Singles" if ctx == SINGLES else ctx

    # ------------------------------------------------------------ status bar
    def show_progress(self, text, pct):
        self.status.config(text=text)
        if pct is None:
            self.status_bar.pack_forget()
        else:
            if not self.status_bar.winfo_ismapped():
                self.status_bar.pack(side="right", padx=8)
            self.status_bar["value"] = pct

    def flash(self, text, ms=3000):
        self.status.config(text=text)
        if self._flash_job:
            self.root.after_cancel(self._flash_job)

        def clear():
            self._flash_job = None
            if self.status.cget("text") == text:
                self.status.config(text="")
        self._flash_job = self.root.after(ms, clear)

    def pump(self):
        self.root.update()

    def guarded(self, fn):
        """Kept for the button wiring; importing no longer blocks anything."""
        return fn

    # ------------------------------------------------------------ UI
    def _build_ui(self):
        bar = ttk.Frame(self.root, padding=6)
        bar.pack(side="top", fill="x")
        buttons = [
            ("Upload", self.upload),
            ("New list", self.new_list),
            ("Add to list", self.add_to_list),
            ("Move to list", self.move_to_list),
            ("Remove", self.remove_from_list),
            ("Rename", self.rename),
            ("Cover", self.set_cover),
            ("Delete song", self.delete_song),
            ("Delete list", self.delete_list),
        ]
        for text, cmd in buttons:
            ttk.Button(bar, text=text, command=self.guarded(cmd)).pack(side="left", padx=2)
        ttk.Button(bar, text="Settings", command=self.open_settings).pack(side="right", padx=2)
        ttk.Button(bar, text="Mini", command=self.toggle_mini).pack(side="right", padx=2)
        self.top_bar = bar

        status_row = ttk.Frame(self.root)
        status_row.pack(side="bottom", fill="x")
        self.status = ttk.Label(status_row, text="", anchor="w", padding=(8, 2))
        self.status.pack(side="left", fill="x", expand=True)
        self.status_bar = ttk.Progressbar(status_row, length=180, maximum=100, mode="determinate")

        body = ttk.Frame(self.root, padding=6)
        body.pack(fill="both", expand=True)
        self.body = body

        # left: search box + Finder-like tree
        left_col = ttk.Frame(body)
        left_col.pack(side="left", fill="both", expand=True)
        search_row = ttk.Frame(left_col)
        search_row.pack(fill="x", pady=(0, 4))
        ttk.Label(search_row, text="Search").pack(side="left", padx=(0, 4))
        self.search_var = tk.StringVar()
        self.search_entry = ttk.Entry(search_row, textvariable=self.search_var)
        self.search_entry.pack(side="left", fill="x", expand=True)
        self.search_count = ttk.Label(search_row, text="", width=9, anchor="e")
        self.search_count.pack(side="left")
        self.select_mode = tk.BooleanVar(value=False)
        ttk.Checkbutton(search_row, text="Select", variable=self.select_mode,
                        command=self.on_select_mode).pack(side="left", padx=(8, 0))
        self.sel_tools = ttk.Frame(search_row)
        ttk.Button(self.sel_tools, text="All", width=4, command=self.select_all_songs).pack(side="left")
        ttk.Button(self.sel_tools, text="None", width=5,
                   command=lambda: self.tree.selection_set(())).pack(side="left")
        self.sel_count = ttk.Label(self.sel_tools, text="", width=11, anchor="w")
        self.sel_count.pack(side="left", padx=(4, 0))
        self.search_entry.bind("<KeyRelease>", self.on_search_key)
        self.search_entry.bind("<Return>", lambda e: (self.search_next(), "break")[1])
        self.search_entry.bind("<Escape>", lambda e: (self.search_clear(), "break")[1])
        left = ttk.Frame(left_col)
        left.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(left, show="tree", selectmode="extended")
        scroll = ttk.Scrollbar(left, command=self.tree.yview)
        self.tree.configure(yscrollcommand=scroll.set)
        self.tree.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")
        self.tree.tag_configure("less", foreground="#8e8e93")
        self.tree.bind("<Double-1>", self.on_double_click)
        self.tree.bind("<Return>", lambda e: (self.toggle_play(), "break")[1])
        self.tree.bind("<<TreeviewSelect>>", lambda e: self.on_selection())
        # Finder-style mouse: drag songs to move / reorder them, drag from empty space to
        # box-select, Shift / Cmd-click to pick several
        self.tree.tag_configure("drop", background="#cfe3ff")
        self.tree.bind("<ButtonPress-1>", self.tree_press)
        self.tree.bind("<B1-Motion>", self.tree_drag)
        self.tree.bind("<ButtonRelease-1>", self.tree_release)
        self.tree.bind("<KeyPress>", self.on_key_global)
        self.drop_line = tk.Frame(self.tree, height=2, bg="#0a84ff")
        for key in ("<Delete>", "<BackSpace>"):
            self.tree.bind(key, lambda e: (self.guarded(self.delete_selected)(), "break")[1])

        # right: now playing
        right = ttk.Frame(body, padding=(12, 0))
        right.pack(side="right", fill="y")

        self.cover_box = tk.Frame(right, width=COVER_BASE, height=COVER_BASE, bg="#222")
        self.cover_box.pack_propagate(False)
        self.cover_box.pack()
        self.cover_label = tk.Label(self.cover_box, bg="#222", fg="#ccc", text="No cover")
        self.cover_label.pack(expand=True)

        self.now_label = ttk.Label(right, text="Nothing playing", font=self.title_font,
                                   wraplength=300, justify="center")
        self.now_label.pack(pady=(6, 0))

        self.progress = ttk.Scale(right, from_=0, to=1, orient="horizontal", length=300)
        self.progress.pack(pady=(4, 0))
        self.progress.bind("<ButtonPress-1>", self.progress_press)
        self.progress.bind("<B1-Motion>", self.progress_drag)
        self.progress.bind("<ButtonRelease-1>", self.progress_release)
        self.time_label = ttk.Label(right, text="0:00 / 0:00")
        self.time_label.pack()

        ctrl = ttk.Frame(right)
        ctrl.pack(pady=4)
        ttk.Button(ctrl, text="Prev", width=7, command=self.guarded(self.prev_song)).grid(row=0, column=0, padx=2)
        self.play_btn = ttk.Button(ctrl, text="Play", width=7, command=self.guarded(self.toggle_play))
        self.play_btn.grid(row=0, column=1, padx=2)
        ttk.Button(ctrl, text="Next", width=7, command=self.guarded(self.next_song)).grid(row=0, column=2, padx=2)
        ttk.Button(ctrl, text="Stop", width=7, command=self.stop).grid(row=1, column=0, padx=2, pady=4)
        ttk.Button(ctrl, text="Restart", width=7, command=self.guarded(self.restart)).grid(row=1, column=1, padx=2)
        self.lyric_font = self.scaler.font(13)
        self.lyric_label = ttk.Label(right, text="", foreground=LYRIC_BLUE, font=self.lyric_font,
                                     wraplength=300, justify="center", anchor="center")
        self.lyric_label.pack(fill="x", pady=(0, 4))

        opts = ttk.Frame(right)
        opts.pack(pady=2)
        ttk.Label(opts, text="Mode").grid(row=0, column=0, sticky="w")
        mode_box = ttk.Combobox(opts, values=MODES, state="readonly", textvariable=self.mode, width=12)
        mode_box.grid(row=1, column=0, padx=(0, 8))
        mode_box.bind("<<ComboboxSelected>>", lambda e: (self.on_mode_change(), self.tree.focus_set()))
        ttk.Label(opts, text="Speed").grid(row=0, column=1, sticky="w")
        speed_box = ttk.Combobox(opts, values=SPEED_CHOICES, state="readonly",
                                 textvariable=self.speed_var, width=7)
        speed_box.grid(row=1, column=1)
        speed_box.bind("<<ComboboxSelected>>", lambda e: (self.on_effect_change(), self.tree.focus_set()))

        fx = ttk.Frame(right)
        fx.pack(pady=6)
        self.twin_btn = ttk.Button(fx, text="Twin Peak: OFF", command=self.guarded(self.toggle_twin_peak))
        self.twin_btn.pack(side="left", padx=2)
        ttk.Button(fx, text="Edit / Trim...", command=self.guarded(self.open_editor)).pack(side="left", padx=2)
        ttk.Button(fx, text="Lyrics...", command=self.guarded(self.open_lyrics)).pack(side="left", padx=2)

        like_row = ttk.Frame(right)
        like_row.pack(pady=(4, 0))
        ttk.Button(like_row, text="\u2665 More often", command=lambda: self.mark("more")).pack(side="left", padx=2)
        ttk.Button(like_row, text="Less often", command=lambda: self.mark("less")).pack(side="left", padx=2)
        self.like_label = ttk.Label(right, text="", wraplength=300, justify="center")
        self.like_label.pack()

        vol_row = ttk.Frame(right)
        vol_row.pack(pady=(8, 0))
        ttk.Label(vol_row, text="Volume").pack(side="left")
        self.vol_label = ttk.Label(vol_row, text=f"{int(self.volume * 100)}%", width=5, anchor="e")
        self.vol_label.pack(side="left")
        self.vol_scale = ttk.Scale(right, from_=0, to=100, orient="horizontal", length=240,
                                   value=self.volume * 100)
        self.vol_scale.pack()
        self.vol_scale.bind("<ButtonPress-1>", self.volume_drag)
        self.vol_scale.bind("<B1-Motion>", self.volume_drag)
        pygame.mixer.music.set_volume(self.volume)

    def _no_focus_buttons(self, widget):
        """Buttons and sliders don't keep the keyboard, so Space reaches the shortcuts
        instead of pressing the last button clicked (Windows)."""
        for child in widget.winfo_children():
            if child.winfo_class() in ("TButton", "TCheckbutton", "TRadiobutton", "TScale",
                                       "Button", "Scale"):
                try:
                    child.configure(takefocus=0)
                except tk.TclError:
                    pass
            if not isinstance(child, tk.Toplevel):
                self._no_focus_buttons(child)

    def _set_window_icon(self):
        base = Path(sys._MEIPASS) if FROZEN else Path(__file__).resolve().parent
        icon = base / "icon.png"
        if icon.exists():
            try:
                img = tk.PhotoImage(file=str(icon))
                k = max(1, img.width() // 256)
                self._icon_img = img.subsample(k) if k > 1 else img
                self.root.iconphoto(True, self._icon_img)
            except tk.TclError:
                pass

    def _build_menu(self):
        """A 'Playback' menu: on a Mac it sits in the menu bar at the top of the screen."""
        mb = tk.Menu(self.root)
        pm = tk.Menu(mb, tearoff=0)
        pm.add_command(label="Nothing playing", state="disabled")     # index 0: song name
        pm.add_separator()
        pm.add_command(label="Play / Pause", command=self.play_pause)
        pm.add_command(label="Next", command=self.next_song)
        pm.add_command(label="Previous", command=self.prev_song)
        pm.add_command(label="Restart", command=self.restart)
        pm.add_command(label="Stop", command=self.stop)
        pm.add_separator()
        pm.add_command(label="Show / Hide Mini Player", command=self.toggle_mini)
        pm.add_command(label="Settings...", command=self.open_settings)
        mb.add_cascade(label="Playback", menu=pm)
        self.root.config(menu=mb)
        self.play_menu = pm

        self.apply_shortcuts()

    # ------------------------------------------------------------ shortcuts
    def shortcut_map(self):
        st = self.lib.settings
        if st.get("keys_v") != KEYS_VERSION:          # old Cmd-only keys -> new defaults
            st["keys"] = {}
            st["keys_v"] = KEYS_VERSION
        saved = st.get("keys") or {}
        return {a: saved.get(a, d) for a, _, d in SHORTCUT_ACTIONS}

    def shortcut_fn(self, act):
        return {"play_pause": self.play_pause, "next": self.next_song, "prev": self.prev_song,
                "restart": self.restart, "more": lambda: self.mark("more", current=True),
                "less": lambda: self.mark("less", current=True), "mini": self.toggle_mini,
                "search": self.focus_search}[act]

    def unbind_shortcuts(self):
        self._key_actions = {}

    def apply_shortcuts(self):
        """Rebuild the key -> action table. Keys are read by on_key_global."""
        self._key_actions = {spec: act for act, spec in self.shortcut_map().items() if spec}

    def on_key_global(self, e):
        """Every key pressed in the main window comes here (the mini player and other
        windows have their own). Returns 'break' when the key was a shortcut."""
        if not self.lib.settings.get("keys_on", True):
            return None
        spec = event_spec(e)
        act = self._key_actions.get(spec) if spec else None
        if not act:
            return None
        cls = e.widget.winfo_class() if hasattr(e.widget, "winfo_class") else ""
        if cls in TEXT_INPUTS and not has_modifier(spec):
            return None                  # typing in the search box
        self.shortcut_fn(act)()
        return "break"

    def open_settings(self):
        if self.settings_win is not None:
            self.settings_win.win.lift()
            return
        self.settings_win = SettingsWindow(self)

    # ------------------------------------------------------------ sound output
    def switch_device(self, name):
        sid, was = self.current_id, self.state
        pos = self.src_pos() if sid else 0.0
        self._release_playback()
        pygame.mixer.quit()
        ok = init_mixer(name)
        if ok and name:
            self.lib.settings["device"] = name
        else:
            self.lib.settings.pop("device", None)
        self.lib.save()
        pygame.mixer.music.set_volume(self.volume)
        if sid and was != "stopped":
            self._play_at(sid, pos, paused=(was == "paused"))
        else:
            self.update_now_playing()
        return ok or not name

    # ------------------------------------------------------------ search
    def focus_search(self):
        self.search_entry.focus_set()
        self.search_entry.select_range(0, "end")

    def on_search_key(self, event):
        if event.keysym in ("Return", "Escape", "Up", "Down", "Left", "Right"):
            return
        if self._search_job:
            self.root.after_cancel(self._search_job)
        self._search_job = self.root.after(200, self.run_search)

    def run_search(self):
        self._search_job = None
        q = self.search_var.get().strip().lower()
        self._search_hits, self._search_i = [], 0
        if not q:
            self.search_count.config(text="")
            return
        for top in self.tree.get_children(""):
            for iid in self.tree.get_children(top):
                kind, _ctx, sid = self.node_map.get(iid, (None, None, None))
                if kind == "song" and q in self.lib.songs[sid]["title"].lower():
                    self._search_hits.append(iid)
        self._show_hit()

    def search_next(self):
        if self._search_job:
            self.root.after_cancel(self._search_job)
            self.run_search()
            return
        if self._search_hits:
            self._search_i = (self._search_i + 1) % len(self._search_hits)
            self._show_hit()

    def _show_hit(self):
        hits = self._search_hits
        if not hits:
            self.search_count.config(text="No match")
            return
        iid = hits[self._search_i]
        if not self.tree.exists(iid):
            self.run_search()
            return
        self.tree.item(self.tree.parent(iid), open=True)
        self.tree.selection_set(iid)
        self.tree.focus(iid)
        self.tree.see(iid)                  # scroll to it, but don't play
        self.search_count.config(text=f"{self._search_i + 1} of {len(hits)}")

    def search_clear(self):
        self.search_var.set("")
        self._search_hits = []
        self.search_count.config(text="")
        self.tree.focus_set()

    # ------------------------------------------------------------ drag and drop
    def setup_drop(self):
        """Drop files or folders on the window to import them (needs tkinterdnd2)."""
        try:
            from tkinterdnd2 import TkinterDnD, DND_FILES
            TkinterDnD.require(self.root)
        except Exception:
            return False
        for widget in (self.tree, self.body, self.top_bar, self.cover_label):
            try:
                widget.drop_target_register(DND_FILES)
                widget.dnd_bind("<<Drop>>", self.on_drop)
            except Exception:
                pass
        return True

    def on_drop(self, event):
        try:
            items = self.root.tk.splitlist(event.data)
        except tk.TclError:
            return None
        paths = []
        for it in items:
            pth = Path(it)
            if pth.is_dir():
                paths.extend(sorted(str(f) for f in pth.rglob("*")
                                    if f.is_file() and f.suffix.lower() in MEDIA_EXTS))
            elif pth.is_file():
                paths.append(str(pth))
        into = None
        try:                                 # dropped onto a list (or a song inside one)?
            row = self.tree.identify_row(event.y_root - self.tree.winfo_rooty())
            if row and self.tree.winfo_containing(event.x_root, event.y_root) == self.tree:
                kind, ctx, _sid = self.node_map.get(row, (None, None, None))
                if ctx and ctx != SINGLES:
                    into = ctx
        except (AttributeError, tk.TclError, TypeError, ValueError):
            pass
        if paths:
            self.root.after(50, lambda: self.import_paths(paths, into))
        return getattr(event, "action", "copy")

    def _build_mini(self):
        m = tk.Toplevel(self.root)
        m.withdraw()
        m.title("Now Playing")
        m.resizable(False, False)
        m.protocol("WM_DELETE_WINDOW", m.withdraw)
        f = ttk.Frame(m, padding=8)
        f.pack(fill="both", expand=True)
        head = ttk.Frame(f)
        head.pack(fill="x")
        self.pin = tk.Canvas(head, width=22, height=22, highlightthickness=0, cursor="hand2")
        self.pin.pack(side="right")
        self.pin.bind("<Button-1>", lambda e: self.toggle_pin())
        self.pinned = False
        self.mini_title = ttk.Label(head, text="Nothing playing", anchor="center", width=30)
        self.mini_title.pack(side="left", fill="x", expand=True)
        self.mini_time = ttk.Label(f, text="", anchor="center")
        self.mini_time.pack(fill="x")
        row = ttk.Frame(f)
        row.pack(pady=(4, 0))
        ttk.Button(row, text="Prev", width=6, command=self.guarded(self.prev_song)).pack(side="left", padx=2)
        self.mini_play = ttk.Button(row, text="Play", width=6, command=self.guarded(self.play_pause))
        self.mini_play.pack(side="left", padx=2)
        ttk.Button(row, text="Next", width=6, command=self.guarded(self.next_song)).pack(side="left", padx=2)
        self.mini_lyric = ttk.Label(f, text="", foreground=LYRIC_BLUE, anchor="center",
                                    justify="center", wraplength=300)
        self.mini_lyric.pack(fill="x", pady=(4, 0))
        row2 = ttk.Frame(f)
        row2.pack(pady=(4, 0))
        self.mini_lyrics_var = tk.BooleanVar(value=self.lib.data["settings"].get("mini_lyrics", True))
        ttk.Checkbutton(row2, text="Lyrics", variable=self.mini_lyrics_var,
                        command=self.on_mini_lyrics).pack(side="left", padx=2)
        ttk.Button(row2, text="\u2665 More", width=7,
                   command=lambda: self.mark("more", current=True)).pack(side="left", padx=2)
        ttk.Button(row2, text="Less", width=5,
                   command=lambda: self.mark("less", current=True)).pack(side="left", padx=2)
        self.mini = m
        self._draw_pin()

    def _draw_pin(self):
        """A small push-pin: grey when off, red when the mini player stays on top."""
        c = self.pin
        c.delete("all")
        try:
            c.config(bg=self.mini.cget("background"))
        except tk.TclError:
            pass
        color = "#e0245e" if self.pinned else "#9a9a9e"
        c.create_oval(6, 2, 16, 12, fill=color, outline="")          # head
        c.create_rectangle(9, 11, 13, 14, fill=color, outline="")     # neck
        c.create_line(11, 14, 11, 21, fill=color, width=2)            # needle

    def toggle_pin(self):
        """Pinned = float above every window on the screen, not just this app's."""
        self.pinned = not self.pinned
        try:
            self.mini.attributes("-topmost", self.pinned)
        except tk.TclError:
            pass
        if self.pinned:
            self.mini.lift()
        self._draw_pin()
        self.flash("Mini player pinned on top of all windows." if self.pinned
                   else "Mini player unpinned.")

    def toggle_mini(self):
        if self.mini.state() == "withdrawn":
            self._last_time_text = None
            self.mini.update_idletasks()
            x = self.root.winfo_screenwidth() - 380
            self.mini.geometry(f"+{max(x, 0)}+40")
            self.mini.deiconify()
            self.mini.lift()
        else:
            self.mini.withdraw()

    def _style_tree(self):
        line = tkfont.nametofont("TkDefaultFont").metrics("linespace")
        ttk.Style().configure("Treeview", rowheight=max(16, int(line * 1.45)))

    def on_scale(self, s):
        box = int(COVER_BASE * s)
        self.cover_box.config(width=box, height=box)
        self.progress.config(length=int(300 * s))
        self.vol_scale.config(length=int(240 * s))
        self.now_label.config(wraplength=int(300 * s))
        self.like_label.config(wraplength=int(300 * s))
        self.lyric_label.config(wraplength=int(300 * s))
        self._style_tree()
        self.shown_cover = None
        self.update_cover_display()

    # ------------------------------------------------------------ progress + volume (click or drag)
    def progress_press(self, event):
        if self.current_id is None:
            return "break"
        self.dragging = True
        self.progress.set(scale_value_at(self.progress, event.x))
        return "break"

    def progress_drag(self, event):
        if self.dragging:
            self.progress.set(scale_value_at(self.progress, event.x))
        return "break"

    def progress_release(self, event):
        if not self.dragging:
            return "break"
        self.dragging = False
        if self.current_id is None or self.busy:
            return "break"
        target = self.progress.get()
        if self.state == "stopped":
            self.resume_src = target
            self.update_progress()
        else:
            self._play_at(self.current_id, target, paused=(self.state == "paused"))
        return "break"

    def volume_drag(self, event):
        v = scale_value_at(self.vol_scale, event.x)
        self.vol_scale.set(v)
        self.volume = v / 100
        self.lib.settings["volume"] = round(self.volume, 2)
        if not self._fading:
            pygame.mixer.music.set_volume(self.volume)
        self.vol_label.config(text=f"{int(v)}%")
        return "break"

    # ------------------------------------------------------------ tree
    def refresh_tree(self):
        keep = set(self.selected())
        closed = {key[1] for iid, key in self.node_map.items()
                  if key[0] == "list" and self.tree.exists(iid) and not self.tree.item(iid, "open")}
        self.tree.delete(*self.tree.get_children())
        self.node_map = {}
        self.row_text = {}
        for name in list(self.lib.lists):
            self._insert_folder(name, name, name not in closed)
        self._insert_folder(SINGLES, "Singles (not in any list)", SINGLES not in closed)
        again = [iid for iid, key in self.node_map.items() if key in keep]
        if again:
            self.tree.selection_set(again)
        self.on_selection()

    def _insert_folder(self, name, label, is_open):
        songs = self.lib.list_songs(name)
        folder = self.tree.insert("", "end", text=f"{label}  ({len(songs)})", open=is_open)
        self.node_map[folder] = ("list", name, None)
        box = BOX_OFF if self.select_mode.get() else ""
        for sid in songs:
            w = self.lib.get_weight(name, sid)
            text = ("\u2665 " if w > 1 else "") + self.lib.songs[sid]["title"]
            item = self.tree.insert(folder, "end", text=box + text, tags=("less",) if w < 1 else ())
            self.node_map[item] = ("song", name, sid)
            self.row_text[item] = text

    def _visible_rows(self):
        rows = []
        for top in self.tree.get_children(""):
            rows.append(top)
            if self.tree.item(top, "open"):
                rows.extend(self.tree.get_children(top))
        return rows

    MODS = 0x1 | 0x4 | 0x8 | 0x10 | 0x20000      # Shift / Ctrl / Cmd(Alt) / Option / Alt

    def tree_press(self, e):
        self.tree.focus_set()
        self._drag = None
        if self.tree.identify_element(e.x, e.y) == "Treeitem.indicator":
            return None                            # the little open / close arrow
        row = self.tree.identify_row(e.y)
        mods = e.state & self.MODS
        if not row:
            return None
        kind = self.node_map.get(row, (None,))[0]
        if self.select_mode.get():                 # Select mode: ticking, never un-selects others
            self._drag = {"kind": "pending", "row": row, "x0": e.x, "y0": e.y,
                          "collapse": False, "tick": kind}
            return "break"
        if kind != "song" or mods:
            return None                            # lists, Shift / Cmd-click: normal clicking
        already = row in self.tree.selection()
        self._drag = {"kind": "pending", "row": row, "x0": e.x, "y0": e.y,
                      "collapse": already and len(self.tree.selection()) > 1}
        return "break" if already else None        # keep a multi-selection so it can be dragged

    def tree_drag(self, e):
        d = self._drag
        if not d:
            return None
        h = self.tree.winfo_height()
        if e.y < 6:
            self.tree.yview_scroll(-1, "units")
        elif e.y > h - 6:
            self.tree.yview_scroll(1, "units")
        if d["kind"] == "pending":
            if abs(e.x - d["x0"]) + abs(e.y - d["y0"]) < 6:
                return "break"
            if d.get("tick") == "list":
                self._drag = None
                return "break"
            if d.get("tick") == "song" and d["row"] not in self.tree.selection():
                self.tree.selection_add(d["row"])   # dragging an unticked song ticks it
            items = [(ctx, sid) for kind, ctx, sid in self.selected() if kind == "song"]
            if not items:
                self._drag = None
                return "break"
            d.update(kind="move", items=items)
        self._show_drop(self._drop_target(e))
        copying = bool(e.state & (0x10 if IS_MAC else 0x4))
        n = len(d["items"])
        self.status.config(text=f"{'Copying' if copying else 'Moving'} {n} song{'s' * (n > 1)} - "
                                f"drop on a list or between songs. "
                                f"Hold {'Option' if IS_MAC else 'Ctrl'} to keep it where it is too.")
        return "break"

    def tree_release(self, e):
        d, self._drag = self._drag, None
        if not d:
            return None
        if d["kind"] == "pending":
            tick = d.get("tick")
            if tick == "song":
                self._toggle_rows([d["row"]])
                return "break"
            if tick == "list":                     # tick / untick every song in the list
                kids = list(self.tree.get_children(d["row"]))
                if kids:
                    self.tree.item(d["row"], open=True)
                    self._toggle_rows(kids)
                return "break"
            if d["collapse"]:                      # a plain click inside a multi-selection
                self.tree.selection_set(d["row"])
                self.tree.focus(d["row"])
            return None
        if d["kind"] == "move":
            target = self._drop_target(e)
            self._show_drop(None)
            self.status.config(text="")
            if target:
                copy = bool(e.state & (0x10 if IS_MAC else 0x4))
                self.move_songs(d["items"], *target, copy=copy)
        return "break"

    def _drop_target(self, e):
        """(list, song to drop next to or None, after it?) under the mouse, or None."""
        row = self.tree.identify_row(e.y)
        if not row or row not in self.node_map:
            return None
        kind, ctx, sid = self.node_map[row]
        if kind == "list":                         # onto a folder: into it, at the end
            return ctx, None, False
        x, y, w, h = self.tree.bbox(row) or (0, e.y, 0, 1)
        return ctx, sid, e.y > y + h / 2

    def _row_of(self, ctx, sid):
        for iid, key in self.node_map.items():
            if key == (("list", ctx, None) if sid is None else ("song", ctx, sid)):
                return iid
        return None

    def _show_drop(self, target):
        if self._drop_mark and self.tree.exists(self._drop_mark):
            tags = [t for t in self.tree.item(self._drop_mark, "tags") if t != "drop"]
            self.tree.item(self._drop_mark, tags=tags)
        self._drop_mark = None
        self.drop_line.place_forget()
        if not target:
            return
        ctx, sid, after = target
        row = self._row_of(ctx, sid)
        if not row:
            return
        if sid is None:                            # into a list: highlight the folder row
            self.tree.item(row, tags=list(self.tree.item(row, "tags")) + ["drop"])
            self._drop_mark = row
        else:                                      # between songs: a blue line
            box = self.tree.bbox(row)
            if box:
                x, y, w, h = box
                self.drop_line.place(x=0, y=y + h - 1 if after else y - 1, relwidth=1.0)
                self.drop_line.lift()

    def move_songs(self, items, target, anchor=None, after=False, copy=False):
        """Finder-style move: drop songs into a list, or between songs to reorder them.
        copy=True (Option / Ctrl held) adds them without taking them out of where they were."""
        lib = self.lib
        sids = list(dict.fromkeys(sid for _ctx, sid in items))
        if target == SINGLES:
            same_place = all(ctx == SINGLES for ctx, _ in items)
            if anchor is None and same_place:
                return                              # dropped back on Singles: nothing to do
            if copy and not same_place:
                self.flash("Singles are songs that are in no list, so songs can only be moved there.")
            for ctx, sid in items:
                if ctx != SINGLES and sid in lib.lists.get(ctx, []):
                    lib.lists[ctx] = [x for x in lib.lists[ctx] if x != sid]
            current = lib.singles()
            placing = [x for x in sids if x in current]   # songs still in another list aren't singles
            if placing:
                moving = set(placing)
                idx = (current.index(anchor) + (1 if after else 0)) if anchor in current else len(current)
                pos = len([x for x in current[:idx] if x not in moving])
                rest = [x for x in current if x not in moving]
                new_order = rest[:pos] + placing + rest[pos:]
                if same_place and new_order == current:
                    return                          # dropped where it already was
                lib.data["singles_order"] = new_order
            still = [x for x in sids if x not in placing]
            if same_place:
                self.flash(f"Reordered {len(placing)} song{'s' * (len(placing) > 1)}.")
            elif still:
                self.flash(f"Taken out of the list. {len(still)} song(s) are still in other lists, "
                           "so they don't show in Singles.")
            else:
                self.flash(f"Moved {len(placing)} song{'s' * (len(placing) > 1)} to Singles.")
            self.save_and_refresh()
            rows = [r for r in (self._row_of(SINGLES, x) for x in placing) if r]
            if rows:
                self.tree.selection_set(rows)
                self.tree.see(rows[0])
            return
        if target not in lib.lists:
            return
        current = lib.lists[target]
        same_place = all(ctx == target for ctx, _ in items)
        if anchor is None and same_place:
            return                                  # dropped back on its own list: nothing to do
        moving = set(sids)
        idx = len(current) if anchor is None else current.index(anchor) + (1 if after else 0)
        pos = len([x for x in current[:idx] if x not in moving])
        rest = [x for x in current if x not in moving]
        new_order = rest[:pos] + sids + rest[pos:]
        if same_place and new_order == current:
            return                                  # dropped where it already was
        lib.lists[target] = new_order
        if not copy:
            weights = lib.data["weights"]
            for ctx, sid in items:
                if ctx in (SINGLES, target) or ctx not in lib.lists:
                    continue
                lib.lists[ctx] = [x for x in lib.lists[ctx] if x != sid]
                w = weights.get(ctx, {}).pop(sid, None)       # a heart moves with the song
                if w is not None and sid not in weights.get(target, {}):
                    weights.setdefault(target, {})[sid] = w
        n = len(sids)
        word = "Reordered" if same_place else ("Copied" if copy else "Moved")
        self.flash(f"{word} {n} song{'s' * (n > 1)}" + ("" if same_place else f" to '{target}'") + ".")
        self.save_and_refresh()
        rows = [r for r in (self._row_of(target, s) for s in sids) if r]
        if rows:
            self.tree.selection_set(rows)
            self.tree.see(rows[0])

    def delete_selected(self):
        """Delete key: deletes the selected songs, or the selected lists if no song is selected."""
        if self.selected_song_ids():
            self.delete_song()
        elif any(k == "list" and c != SINGLES for k, c, _ in self.selected()):
            self.delete_list()

    def selected(self):
        return [self.node_map[i] for i in self.tree.selection() if i in self.node_map]

    def selected_song_ids(self):
        return list({sid for kind, _, sid in self.selected() if kind == "song"})

    def save_and_refresh(self):
        self.lib.save()
        self.queue = self.lib.list_songs(self.ctx)
        self.refresh_tree()

    def on_selection(self):
        self.update_cover_display()
        self.update_like_label()
        self._update_boxes()

    def on_select_mode(self):
        if self.select_mode.get():
            self.sel_tools.pack(side="left", padx=(4, 0))
            self.flash("Select mode: click songs to tick them, click a list to tick all of it. "
                       "Drag any ticked song to move them all.", 5000)
        else:
            self.sel_tools.pack_forget()
        self._boxes_shown = set()
        for iid, text in self.row_text.items():          # put on / take off the boxes
            if self.tree.exists(iid):
                self.tree.item(iid, text=(BOX_OFF + text) if self.select_mode.get() else text)
        self._update_boxes()

    def _update_boxes(self):
        """Tick the boxes of selected songs (only the rows that changed)."""
        if not self.select_mode.get():
            return
        sel = {i for i in self.tree.selection() if i in self.row_text}
        for iid in sel ^ self._boxes_shown:
            if self.tree.exists(iid):
                self.tree.item(iid, text=(BOX_ON if iid in sel else BOX_OFF) + self.row_text[iid])
        self._boxes_shown = sel
        n = len({self.node_map[i][2] for i in sel})
        self.sel_count.config(text=f"{n} selected" if n else "")

    def select_all_songs(self):
        self.tree.selection_set([i for i in self.row_text if self.tree.exists(i)])

    def _toggle_rows(self, rows):
        sel = set(self.tree.selection())
        if all(r in sel for r in rows):
            self.tree.selection_remove(rows)
        else:
            self.tree.selection_add(rows)

    def on_double_click(self, event):
        iid = self.tree.identify_row(event.y)
        if iid not in self.node_map:
            return None
        kind, ctx, sid = self.node_map[iid]
        if kind == "list":
            self.play_list(ctx)            # double-click a list = play the whole list
        else:
            self.start_playing(ctx, sid)
        return "break"

    # ------------------------------------------------------------ upload
    def ask_quality(self, count):
        dlg = tk.Toplevel(self.root)
        dlg.title("Import quality")
        dlg.transient(self.root)
        dlg.resizable(False, False)
        frame = ttk.Frame(dlg, padding=14)
        frame.pack(fill="both", expand=True)
        ttk.Label(frame, text=f"Convert {count} file(s) to mp3. How should they be stored?",
                  wraplength=420).pack(anchor="w", pady=(0, 8))
        var = tk.StringVar(value="high")
        for key, label, kbps, desc in QUALITY_PRESETS:
            ttk.Radiobutton(frame, text=f"{label} ({kbps} kbps)", variable=var, value=key).pack(anchor="w")
            ttk.Label(frame, text=desc, foreground="gray").pack(anchor="w", padx=24, pady=(0, 4))
        ttk.Label(frame, wraplength=420, foreground="gray",
                  text="Converting can't add quality the original never had. If the original is "
                       "lower quality, a lower setting is used automatically so the file doesn't "
                       "grow for nothing.").pack(anchor="w", pady=(6, 10))
        result = {}
        buttons = ttk.Frame(frame)
        buttons.pack(fill="x")

        def ok():
            result["v"] = var.get()
            dlg.destroy()

        ttk.Button(buttons, text="Convert", command=ok).pack(side="right", padx=2)
        ttk.Button(buttons, text="Cancel", command=dlg.destroy).pack(side="right", padx=2)
        dlg.after(50, lambda: dlg.grab_set() if dlg.winfo_exists() else None)
        dlg.wait_window()
        return result.get("v")

    def upload(self):
        if not ffmpeg_ok():
            messagebox.showerror("ffmpeg missing", "ffmpeg is missing, so files cannot be converted.\n\n"
                                 + ffmpeg_search_report())
            return
        paths = filedialog.askopenfilenames(title="Choose audio or video files")
        if paths:
            self.import_paths(list(paths))

    def import_paths(self, paths, into=None):
        """Convert and store files (from Upload, or dropped on the window), in the background."""
        if not paths:
            return
        if not ffmpeg_ok():
            messagebox.showerror("ffmpeg missing", "ffmpeg is missing, so files cannot be converted.\n\n"
                                 + ffmpeg_search_report())
            return
        job = self.import_job
        if job is not None and job.add(paths, self._import_kbps, into):
            self.flash(f"Added {len(paths)} more file(s) to the import queue.")
            return
        choice = self.ask_quality(len(paths))
        if not choice:
            return
        self._import_kbps = next(kb for key, _, kb, _ in QUALITY_PRESETS if key == choice)
        self._import_added = 0
        self._import_into = set()
        self.import_job = ImportJob(paths, self._import_kbps, into)
        self.root.after(200, self._poll_import)

    def _poll_import(self):
        job = self.import_job
        if job is None:
            return
        new = job.take_done()
        for src, dst, kbps, into, dur in new:
            if self.lib.library_mb() > MAX_LIBRARY_GB * 1024:
                dst.unlink(missing_ok=True)
                job.failures.append(f"{src.name}: library is full (limit {MAX_LIBRARY_GB} GB)")
                continue
            sid = uuid.uuid4().hex
            self.lib.songs[sid] = {"title": src.stem, "file": dst.name, "cover": None,
                                   "kbps": kbps, "duration": dur, "added": time.time()}
            if into in self.lib.lists:
                self.lib.lists[into].append(sid)
                self._import_into.add(into)
            self._import_added += 1
        if new:
            self.save_and_refresh()            # new songs appear as soon as each one is ready
        i, n = job.counts()
        if not job.finished:
            pct = min(99.0, job.cur_t / job.cur_dur * 100) if job.cur_dur else 0.0
            label = f"Converting {min(i + 1, n)} of {n}: {job.name}"
            self.show_progress(f"{label} - {pct:.0f}%" if job.cur_dur else
                               f"{label} - {fmt_time(job.cur_t)} done", pct)
            self.root.after(300, self._poll_import)
            return
        self.import_job = None
        self.show_progress("", None)
        if self._import_added:
            where = (f" and added them to {', '.join(repr(x) for x in sorted(self._import_into))}"
                     if self._import_into else "")
            messagebox.showinfo(
                "Import finished",
                f"Converted {self._import_added} file(s) to mp3 and stored them in the player{where}.\n\n"
                "The player keeps its own copy, so you can delete the original "
                "files to free up disk space.")
        if job.failures:
            messagebox.showerror("Some files were not imported", "\n".join(job.failures))

    # ------------------------------------------------------------ list actions
    def new_list(self):
        name = simpledialog.askstring("New list", "List name:", parent=self.root)
        if not name or not name.strip():
            return
        name = name.strip()
        if name == SINGLES or name in self.lib.lists:
            messagebox.showwarning("Name taken", "Pick a different name.")
            return
        self.lib.lists[name] = []
        self.save_and_refresh()

    def choose_from(self, title, options):
        if not options:
            messagebox.showinfo("No lists", "Create a list first with 'New list'.")
            return None
        dlg = tk.Toplevel(self.root)
        dlg.title(title)
        dlg.transient(self.root)
        lb = tk.Listbox(dlg, width=32, height=min(10, len(options)))
        for o in options:
            lb.insert("end", o)
        lb.selection_set(0)
        lb.pack(padx=8, pady=8)
        chosen = {}

        def ok(_=None):
            picked = lb.curselection()
            if picked:
                chosen["v"] = options[picked[0]]
            dlg.destroy()

        lb.bind("<Double-Button-1>", ok)
        ttk.Button(dlg, text="OK", command=ok).pack(pady=(0, 8))
        dlg.after(50, lambda: dlg.grab_set() if dlg.winfo_exists() else None)
        dlg.wait_window()
        return chosen.get("v")

    def add_to_list(self):
        sids = self.selected_song_ids()
        if not sids:
            messagebox.showinfo("Select songs", "Select one or more songs first.")
            return
        target = self.choose_from("Add to which list?", list(self.lib.lists))
        if not target:
            return
        for sid in sids:  # reference only, the stored file is not copied
            if sid not in self.lib.lists[target]:
                self.lib.lists[target].append(sid)
        self.save_and_refresh()

    def move_to_list(self):
        items = [(ctx, sid) for kind, ctx, sid in self.selected() if kind == "song"]
        if not items:
            messagebox.showinfo("Select songs", "Select one or more songs first.")
            return
        target = self.choose_from("Move to which list?", list(self.lib.lists))
        if not target:
            return
        for ctx, sid in items:
            if ctx != SINGLES and ctx != target:
                self.lib.lists[ctx] = [x for x in self.lib.lists[ctx] if x != sid]
            if sid not in self.lib.lists[target]:
                self.lib.lists[target].append(sid)
        self.save_and_refresh()

    def remove_from_list(self):
        items = [(ctx, sid) for kind, ctx, sid in self.selected()
                 if kind == "song" and ctx != SINGLES]
        if not items:
            messagebox.showinfo("Nothing to remove",
                                "Select songs inside a list first. They go back to Singles "
                                "if they are in no other list.")
            return
        for ctx, sid in items:
            self.lib.lists[ctx] = [x for x in self.lib.lists[ctx] if x != sid]
        self.save_and_refresh()

    def delete_song(self):
        sids = self.selected_song_ids()
        if not sids:
            messagebox.showinfo("Select songs", "Select one or more songs first.")
            return
        if not messagebox.askyesno(
                "Delete songs",
                f"Delete {len(sids)} song(s) from the player?\n"
                "Your original files on the computer are not touched."):
            return
        for sid in sids:
            if sid == self.current_id:
                self._release_playback()
                self.current_id = None
            self.lib.delete_song(sid)
            self.history = [s for s in self.history if s != sid]
            self.shuffle_bag = [s for s in self.shuffle_bag if s != sid]
        clear_cache()
        self.save_and_refresh()
        self.update_now_playing()

    def delete_list(self):
        names = [ctx for kind, ctx, _ in self.selected() if kind == "list" and ctx != SINGLES]
        if not names:
            messagebox.showinfo("Select a list", "Select a list folder first.")
            return
        if not messagebox.askyesno("Delete lists",
                                   "Delete the selected list(s)? Songs stay in the player."):
            return
        for name in names:
            cover = self.lib.data["list_covers"].pop(name, None)
            if cover:
                (COVER_DIR / cover).unlink(missing_ok=True)
            self.lib.lists.pop(name, None)
            self.lib.data["weights"].pop(name, None)
        if self.ctx in names:
            self.ctx = SINGLES
            self.shuffle_bag = []
        self.save_and_refresh()

    def rename(self):
        nodes = self.selected()
        if len(nodes) != 1:
            messagebox.showinfo("Rename", "Select exactly one song or list.")
            return
        kind, ctx, sid = nodes[0]
        if kind == "song":
            new = simpledialog.askstring("Rename song", "New title:", parent=self.root,
                                         initialvalue=self.lib.songs[sid]["title"])
            if not new or not new.strip():
                return
            self.lib.songs[sid]["title"] = new.strip()
        else:
            if ctx == SINGLES:
                return
            new = simpledialog.askstring("Rename list", "New name:", parent=self.root, initialvalue=ctx)
            new = (new or "").strip()
            if not new or new == ctx:
                return
            if new == SINGLES or new in self.lib.lists:
                messagebox.showwarning("Name taken", "Pick a different name.")
                return
            self.lib.data["lists"] = {(new if k == ctx else k): v for k, v in self.lib.lists.items()}
            for key in ("weights", "list_covers"):
                table = self.lib.data[key]
                if ctx in table:
                    table[new] = table.pop(ctx)
            if self.ctx == ctx:
                self.ctx = new
                self.shuffle_ctx = new
        self.lib.sync_names()          # file names follow the new title
        self.save_and_refresh()
        self.update_now_playing()

    # ------------------------------------------------------------ covers
    def set_cover(self):
        """Upload a picture for one song or one list (replaces the old one)."""
        nodes = self.selected()
        if len(nodes) != 1 or (nodes[0][0] == "list" and nodes[0][1] == SINGLES):
            messagebox.showinfo("Cover", "Select exactly one song or one list folder.")
            return
        if not ffmpeg_ok():
            messagebox.showerror("ffmpeg missing", "ffmpeg is missing.\n\n" + ffmpeg_search_report())
            return
        path = filedialog.askopenfilename(
            title="Choose a picture",
            filetypes=[("Images", "*.png *.jpg *.jpeg *.bmp *.gif *.webp"), ("All files", "*.*")])
        if not path:
            return
        if file_mb(path) > MAX_COVER_MB:
            messagebox.showerror("Picture too large", f"Covers must be under {MAX_COVER_MB} MB.")
            return

        kind, ctx, sid = nodes[0]
        if kind == "song":
            stem = f"{safe_stem(self.lib.songs[sid]['title'])} - cover"
            old = self.lib.songs[sid].get("cover")
        else:
            stem = f"List - {safe_stem(ctx)}"
            old = self.lib.list_cover(ctx)
        tmp = COVER_DIR / f"__new_{uuid.uuid4().hex}.png"
        ok, err = run_ffmpeg(["-i", path, "-vf",
                              f"scale={COVER_STORE}:{COVER_STORE}:force_original_aspect_ratio=decrease",
                              "-frames:v", "1", tmp])
        if not ok:
            tmp.unlink(missing_ok=True)
            messagebox.showerror("Cover failed", f"Could not read that picture.\n\n{last_line(err)}")
            return
        if old:
            (COVER_DIR / old).unlink(missing_ok=True)
        final = unique_path(COVER_DIR, stem, ".png")
        tmp.rename(final)
        if kind == "song":
            self.lib.songs[sid]["cover"] = final.name
        else:
            self.lib.data["list_covers"][ctx] = final.name
        self.shown_cover = None
        self.save_and_refresh()

    def update_cover_display(self):
        """Selected song/list cover if one is selected, otherwise the playing song/list cover."""
        cover = None
        sel = self.selected()
        if len(sel) == 1:
            kind, ctx, sid = sel[0]
            if kind == "song":
                cover = self.lib.songs[sid].get("cover")
            elif ctx != SINGLES:
                cover = self.lib.list_cover(ctx)
        else:
            if self.current_id in self.lib.songs:
                cover = self.lib.songs[self.current_id].get("cover")
            if not cover and self.ctx != SINGLES:
                cover = self.lib.list_cover(self.ctx)
        if cover == self.shown_cover and self.shown_cover is not None:
            return
        self.shown_cover = cover
        if cover and (COVER_DIR / cover).exists():
            try:
                img = tk.PhotoImage(file=str(COVER_DIR / cover))
            except tk.TclError:
                img = None
            if img is not None:
                box = int(COVER_BASE * self.scaler.scale)
                k = max(1, math.ceil(max(img.width(), img.height()) / max(box, 1)))
                self.cover_img = img.subsample(k) if k > 1 else img
                self.cover_label.config(image=self.cover_img, text="")
                return
        self.cover_img = None
        self.cover_label.config(image="", text="No cover")

    # ------------------------------------------------------------ "more often" / "less often"
    def _weight_target(self):
        sel = self.selected()
        if len(sel) == 1 and sel[0][0] == "song":
            return sel[0][1], sel[0][2]
        if self.current_id is not None:
            return self.ctx, self.current_id
        return None

    def mark(self, kind, current=False):
        if current:                      # mini player: always the song that is playing
            target = (self.ctx, self.current_id) if self.current_id in self.lib.songs else None
        else:
            target = self._weight_target()
        if not target:
            messagebox.showinfo("Shuffle", "Play a song first." if current
                                else "Select a song or play one first.")
            return
        ctx, sid = target
        cur = self.lib.get_weight(ctx, sid)
        if kind == "more":
            new = 1.0 if cur > 1 else UP_WEIGHT     # clicking again removes the heart
        else:
            new = 1.0 if cur < 1 else DOWN_WEIGHT
        self.lib.set_weight(ctx, sid, new)
        title = self.lib.songs[sid]["title"]
        where = self.ctx_name(ctx)
        if new > 1:
            self.flash(f"\u2665 '{title}' is marked as liked in {where}.")
        elif new < 1:
            self.flash(f"'{title}' will play less often in {where}.")
        else:
            self.flash(f"'{title}' is back to normal in {where}.")
        self.save_and_refresh()
        self.update_now_playing()

    def update_like_label(self):
        target = self._weight_target()
        if not target or target[1] not in self.lib.songs:
            self.like_label.config(text="")
            return
        ctx, sid = target
        w = self.lib.get_weight(ctx, sid)
        where = self.ctx_name(ctx)
        if w > 1:
            self.like_label.config(text=f"\u2665 Liked in {where}", foreground="#e0245e")
        elif w < 1:
            self.like_label.config(text=f"Plays less often in {where}", foreground="#8e8e93")
        else:
            self.like_label.config(text="")

    # ------------------------------------------------------------ shuffle
    def on_mode_change(self):
        self.shuffle_bag = []
        self.shuffle_ctx = None

    def _build_round(self):
        """
        One shuffle round = every song once, in random order (so songs change every time).
        Liked songs tend to come earlier and sometimes come back once more later in the round.
        'Less often' songs tend to come later and sometimes sit the round out.
        """
        songs = list(self.queue) or self.lib.list_songs(self.ctx)
        if not songs:
            return []

        def weight(s):
            return self.lib.get_weight(self.ctx, s)

        picked = []
        for sid in songs:
            w = weight(sid)
            if w < 1 and len(songs) > 2 and random.random() < SKIP_CHANCE:
                continue
            picked.append((random.random() ** (1.0 / w), sid))
        if not picked:
            picked = [(random.random(), s) for s in songs]
        picked.sort(reverse=True)
        order = [s for _, s in picked]

        if len(order) > MIN_GAP:
            for sid in [s for s in order if weight(s) > 1]:
                if random.random() < EXTRA_PLAY_CHANCE:
                    first = order.index(sid)
                    if first + MIN_GAP <= len(order):
                        order.insert(random.randint(first + MIN_GAP, len(order)), sid)

        if len(order) > 1 and order[0] == self.current_id:      # never the same song twice in a row
            j = next((k for k in range(1, len(order)) if order[k] != self.current_id), None)
            if j:
                order[0], order[j] = order[j], order[0]
        return order

    def _next_shuffled(self):
        if self.shuffle_ctx != self.ctx:
            self.shuffle_bag = []
            self.shuffle_ctx = self.ctx
        valid = set(self.queue)
        for _ in range(3):
            while self.shuffle_bag:
                sid = self.shuffle_bag.pop(0)
                if sid in valid and (sid != self.current_id or len(valid) == 1):
                    return sid
            self.shuffle_bag = self._build_round()
        return self.queue[0] if self.queue else None

    # ------------------------------------------------------------ playback core
    def file_pos(self):
        if self.state == "playing":
            return self.base + self.acc + (time.time() - self.t_resume)
        return self.base + self.acc

    def src_pos(self):
        """Position in the song's own timeline (what the progress bar shows)."""
        if self.current_id is None:
            return 0.0
        if self.state == "stopped":
            return self.resume_src
        return self.seg_start + self.file_pos() * self.seg_speed

    def _need_space(self):
        if free_gb() < MIN_FREE_GB:
            raise RuntimeError(f"Not enough free disk space (need at least {MIN_FREE_GB} GB).")

    def _play_at(self, sid, src_t=0.0, paused=False, fade=False):
        """Load and play `sid` from second `src_t` of the song, with the current speed / Twin Peak."""
        info = self.lib.songs[sid]
        stored = SONG_DIR / info["file"]
        if not stored.exists():
            messagebox.showerror("Missing file", f"The stored file for '{info['title']}' is missing.")
            return False
        total = self.lib.duration(sid)
        if total <= 0:
            messagebox.showerror("Could not read", info["title"])
            return False
        kbps = info.get("kbps", DEFAULT_KBPS)
        src_t = min(max(src_t, 0.0), max(total - 0.1, 0.0))
        speed, rev = self.speed_value, self.reverse
        new_chunk = None
        self.busy = True
        try:
            if rev:
                key = hashlib.md5(f"{stored.name}|{speed}|rev".encode()).hexdigest()
                path = CACHE_DIR / f"{key}.mp3"
                if not path.exists():
                    self._need_space()
                    self.show_progress(f"Preparing '{info['title']}'... (long songs take a few minutes)", None)
                    ok, err = render_reverse(stored, path, speed, kbps, self.pump)
                    if not ok:
                        path.unlink(missing_ok=True)
                        raise RuntimeError(last_line(err) or "ffmpeg failed")
                seg_start, seg_speed, base = 0.0, 1.0, src_t
                seg_len = probe_duration(path)
                dur = seg_len
            elif speed == 1.0:
                path = stored
                seg_start, seg_speed, base = 0.0, 1.0, src_t
                seg_len = total
                dur = total
            else:
                length = min(CHUNK_SRC_SEC, total - src_t)
                new_chunk = CACHE_DIR / f"chunk_{uuid.uuid4().hex}.mp3"
                self._need_space()
                ok, err = render_chunk(stored, new_chunk, src_t, length, speed, kbps, self.pump)
                if not ok:
                    new_chunk.unlink(missing_ok=True)
                    raise RuntimeError(last_line(err) or "ffmpeg failed")
                path = new_chunk
                seg_start, seg_speed, base = src_t, speed, 0.0
                seg_len = probe_duration(path) or length / speed
                dur = total
        except RuntimeError as e:
            messagebox.showerror("Could not prepare audio", f"{info['title']}\n\n{e}")
            return False
        finally:
            if self.import_job is None:
                self.show_progress("", None)
            self.busy = False

        pygame.mixer.music.load(str(path))
        pygame.mixer.music.set_volume(self.volume)
        if fade and not paused:
            pygame.mixer.music.play(start=base, fade_ms=FADE_MS)
        else:
            pygame.mixer.music.play(start=base)
        if paused:
            pygame.mixer.music.pause()

        old = self.chunk_path
        self.chunk_path = new_chunk
        if old and old != new_chunk:
            try:
                Path(old).unlink(missing_ok=True)
            except OSError:
                pass

        self.current_id = sid
        self.state = "paused" if paused else "playing"
        self.base, self.acc, self.t_resume = base, 0.0, time.time()
        self.seg_start, self.seg_speed, self.seg_len = seg_start, seg_speed, seg_len
        self.total_src, self.dur = total, dur
        self.resume_src = src_t
        self.update_now_playing()
        return True

    def _release_playback(self):
        """Stop pygame and let go of the file (before it is edited, replaced or deleted)."""
        if self.current_id is not None:
            self.resume_src = self.src_pos()
        pygame.mixer.music.stop()
        try:
            pygame.mixer.music.unload()
        except (AttributeError, pygame.error):
            pass
        self.state = "stopped"
        self.base, self.acc = self.resume_src, 0.0
        if self.chunk_path:
            try:
                Path(self.chunk_path).unlink(missing_ok=True)
            except OSError:
                pass
            self.chunk_path = None

    def _begin(self, sid, src_t=0.0, from_history=False):
        if not from_history and self.current_id and self.current_id != sid:
            self.history.append(self.current_id)
            del self.history[:-200]
        if self.smooth and self.state == "playing" and self.current_id is not None:
            self._fade_out_then(lambda: self._play_at(sid, src_t, fade=True))
        else:
            self._play_at(sid, src_t, fade=self.smooth)

    def _fade_out_then(self, fn):
        """Lower the volume to silence over FADE_MS, then run fn (the next song)."""
        self._pending = fn
        if self._fading:
            return
        start = pygame.mixer.music.get_volume()
        if start < 0.02:
            self._pending = None
            fn()
            return
        self._fading = True
        steps = 14

        def step(k):
            if k < steps:
                pygame.mixer.music.set_volume(start * (1 - k / steps))
                self.root.after(FADE_MS // steps, step, k + 1)
                return
            self._fading = False
            todo, self._pending = self._pending, None
            if todo:
                todo()
        step(1)

    def play_list(self, name):
        """Play a whole list: from the top, or shuffled when the mode is Shuffle."""
        songs = self.lib.list_songs(name)
        if not songs:
            messagebox.showinfo("Empty list", f"'{self.ctx_name(name)}' has no songs yet.")
            return
        self.ctx = name
        self.queue = songs
        self.shuffle_ctx = name
        self.shuffle_bag = []
        if self.mode.get() == "Shuffle":
            self.shuffle_bag = self._build_round()
            first = self.shuffle_bag.pop(0)
        else:
            first = songs[0]
        self._begin(first, 0.0)

    def start_playing(self, ctx, sid):
        self.ctx = ctx
        self.queue = self.lib.list_songs(ctx)
        self.shuffle_ctx = ctx
        self.shuffle_bag = []
        if self.mode.get() == "Shuffle":
            self.shuffle_bag = [s for s in self._build_round() if s != sid]
        self._begin(sid, 0.0)

    def play_pause(self):
        """Pause / continue, ignoring what is selected in the list."""
        if self.state == "playing":
            self.acc += time.time() - self.t_resume
            pygame.mixer.music.pause()
            self.state = "paused"
        elif self.state == "paused":
            self.t_resume = time.time()
            pygame.mixer.music.unpause()
            self.state = "playing"
        elif self.current_id:
            self._begin(self.current_id, self.resume_src)
        else:
            self.play_list(self.ctx)
        self.update_now_playing()

    def toggle_play(self):
        """Play button: a newly selected list or song starts playing; otherwise pause / continue."""
        sel = self.selected()
        if len(sel) == 1:
            kind, ctx, sid = sel[0]
            if kind == "list" and (ctx != self.ctx or self.current_id is None):
                self.play_list(ctx)
                return
            if kind == "song" and (sid != self.current_id or ctx != self.ctx):
                self.start_playing(ctx, sid)
                return
        self.play_pause()

    def stop(self):
        if self.current_id is None:
            return
        self.resume_src = self.src_pos()
        pygame.mixer.music.stop()
        self.base, self.acc = self.resume_src, 0.0
        self.state = "stopped"
        self.update_now_playing()

    def restart(self):
        if self.current_id is not None:
            self._begin(self.current_id, 0.0)

    def pick_next(self, auto):
        if not self.queue:
            self.queue = self.lib.list_songs(self.ctx)
        if not self.queue:
            return None
        mode = self.mode.get()
        if auto and mode == "Repeat one" and self.current_id:
            return self.current_id
        if mode == "Shuffle":
            return self._next_shuffled()
        index = self.queue.index(self.current_id) if self.current_id in self.queue else -1
        nxt = index + 1
        if nxt >= len(self.queue):
            if auto and mode != "Repeat list":
                return None
            nxt = 0
        return self.queue[nxt]

    def next_song(self, auto=False):
        sid = self.pick_next(auto)
        if sid:
            self._begin(sid, 0.0)
        else:
            self.stop()

    def prev_song(self):
        if self.current_id and self.state != "stopped" and self.src_pos() > 3:
            self._begin(self.current_id, 0.0)              # first press: back to the start
            return
        if self.mode.get() == "Shuffle" and self.history:
            sid = self.history.pop()
            if self.current_id:
                self.shuffle_bag.insert(0, self.current_id)   # Next brings it back
            self._begin(sid, 0.0, from_history=True)
            return
        if not self.queue:
            return
        index = self.queue.index(self.current_id) if self.current_id in self.queue else 0
        self._begin(self.queue[index - 1], 0.0)

    def on_effect_change(self):
        """Speed changed: keep the position and play the rest at the new speed."""
        if self.current_id is None or self.state == "stopped" or self.busy:
            return
        self._play_at(self.current_id, self.src_pos(), paused=(self.state == "paused"))

    def toggle_twin_peak(self):
        """Twin Peak reverses time, so the song restarts from the beginning."""
        self.reverse = not self.reverse
        self.twin_btn.config(text=f"Twin Peak: {'ON' if self.reverse else 'OFF'}")
        if self.current_id is None:
            return
        if self.state == "stopped":
            self.resume_src = 0.0
            self.update_now_playing()
        else:
            self._play_at(self.current_id, 0.0, paused=(self.state == "paused"))

    # ------------------------------------------------------------ editor
    def open_editor(self):
        if self.editor is not None:
            self.editor.win.lift()
            return
        if not ffmpeg_ok():
            messagebox.showerror("ffmpeg missing", "ffmpeg is missing.\n\n" + ffmpeg_search_report())
            return
        sids = self.selected_song_ids()
        sid = sids[0] if len(sids) == 1 else self.current_id
        if sid is None:
            messagebox.showinfo("Edit / Trim", "Select a song (or play one) first.")
            return
        self._release_playback()
        self.update_now_playing()
        self.editor = TrimEditor(self, sid)

    def on_editor_closed(self, sid, saved):
        self.editor = None
        if saved:
            if sid == self.current_id:
                self.resume_src = 0.0
                self.base = self.acc = 0.0
                self.total_src = self.dur = self.lib.duration(sid)
            self.refresh_tree()
        self.update_now_playing()

    # ------------------------------------------------------------ timer
    def _tick(self):
        if self.state == "playing" and self.current_id is not None and not self.busy \
                and not self._fading:
            if self.smooth:                          # fade out the last moments of a song
                speed = self.seg_speed if self.chunk_path else 1.0
                rem = (self.dur - self.src_pos()) / (speed or 1.0)
                if 0 <= rem < FADE_MS / 1000 and self.mode.get() != "Repeat one":
                    pygame.mixer.music.set_volume(self.volume * rem / (FADE_MS / 1000))
            if self.chunk_path is not None:
                if self.file_pos() >= self.seg_len - 0.05:
                    nxt = self.seg_start + self.seg_len * self.seg_speed
                    if nxt >= self.total_src - 0.05:
                        self.next_song(auto=True)
                    else:
                        self._play_at(self.current_id, nxt)
            else:
                ended = (not pygame.mixer.music.get_busy() and time.time() - self.t_resume > 1.0)
                if ended or self.file_pos() >= self.seg_len - 0.05:
                    self.next_song(auto=True)
        self.update_progress()
        self.update_lyric()
        if self.lyr_editor is not None:
            self.lyr_editor.tick()
        self.root.after(200, self._tick)

    # ------------------------------------------------------------ lyrics
    def lyrics_for(self, sid):
        """Lyrics to show for a song (the editor's unsaved version while it is open)."""
        ed = self.lyr_editor
        if ed is not None and ed.sid == sid:
            if ed.tapping:
                return {"lines": [l for l in ed.tap_lines if l[0] is not None]}
            return ed.work
        return self.lib.songs.get(sid, {}).get("lyrics")

    def update_lyric(self):
        text = ""
        if self.current_id is not None:
            lyr = self.lyrics_for(self.current_id)
            if not self.reverse:
                text = current_lyric(lyr, self.src_pos())
            elif lyr and lyr.get("lines"):
                # Twin Peak: the song runs backwards, so the lyrics do too, letters and all
                orig = self.total_src - self.src_pos() * self.speed_value
                text = current_lyric(lyr, orig)
                text = "\n".join(line[::-1] for line in reversed(text.split("\n"))) if text else ""
        if text == self._last_lyric:
            return
        self._last_lyric = text
        self.lyric_label.config(text=text)
        self.mini_lyric.config(text=text if self.mini_lyrics_var.get() else "")

    def on_mini_lyrics(self):
        self.lib.data["settings"]["mini_lyrics"] = bool(self.mini_lyrics_var.get())
        self.lib.save()                    # remembered for every song until unticked
        self._last_lyric = None
        self.update_lyric()

    def open_lyrics(self):
        if self.lyr_editor is not None:
            self.lyr_editor.win.lift()
            return
        sids = self.selected_song_ids()
        sid = sids[0] if len(sids) == 1 else self.current_id
        if sid is None:
            messagebox.showinfo("Lyrics", "Select a song (or play one) first.")
            return
        self.lyr_editor = LyricsEditor(self, sid)

    # ------------------------------------------------------------ display
    def update_progress(self):
        if self.current_id is None:
            return
        p = min(max(self.src_pos(), 0.0), self.dur or 0.0)
        if not self.dragging and abs(p - getattr(self, "_last_p", -1)) > 0.05:
            self._last_p = p
            self.progress.set(p)
        text = f"{fmt_time(p)} / {fmt_time(self.dur)}"
        if text != getattr(self, "_last_time_text", None):
            self._last_time_text = text
            self.time_label.config(text=text)
            if self.mini.state() != "withdrawn":
                self.mini_time.config(text=text)

    def update_now_playing(self):
        self._last_lyric = None
        self._last_p = -1
        self._last_time_text = None
        playing = self.state == "playing"
        self.play_btn.config(text="Pause" if playing else "Play")
        self.mini_play.config(text="Pause" if playing else "Play")
        if self.current_id is None or self.current_id not in self.lib.songs:
            self.now_label.config(text="Nothing playing")
            self.mini_title.config(text="Nothing playing")
            self.play_menu.entryconfig(0, label="Nothing playing")
            self.root.title("Local Audio Player")
            self.progress.set(0)
            self.time_label.config(text="0:00 / 0:00")
            self.mini_time.config(text="")
        else:
            title = self.lib.songs[self.current_id]["title"]
            liked = self.lib.get_weight(self.ctx, self.current_id) > 1
            shown = ("\u2665 " if liked else "") + title
            self.now_label.config(text=shown)
            self.mini_title.config(text=shown[:40])
            self.play_menu.entryconfig(0, label=("Playing: " if playing else "Paused: ") + shown[:50])
            self.root.title(f"{title} - Local Audio Player")
            self.progress.configure(to=max(self.dur, 1))
            self.update_progress()
        self.update_cover_display()
        self.update_like_label()

    def on_close(self):
        if self.editor is not None:
            self.editor._close()
        if self.lyr_editor is not None:
            self.lyr_editor._close()
        if self.import_job is not None:
            self.import_job.cancel()
        self.lib.settings["volume"] = round(self.volume, 2)
        self.lib.save()
        self._release_playback()
        pygame.mixer.quit()
        clear_cache()
        self.root.destroy()


if __name__ == "__main__":
    root = tk.Tk()
    app = PlayerApp(root)
    app.setup_drop()          # drag-and-drop import, if tkinterdnd2 is installed
    root.mainloop()
