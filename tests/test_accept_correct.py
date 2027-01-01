#!/usr/bin/env python3
"""Correct programs that were refused, beside the wrong ones that stay refused."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name

LEVELS = """fn levels(half: i64) -> i64 {
    j := %s
    n := 0
    while j < half {
        %s
        n += 1
    }
    n
}
fn main() -> i32 { if levels(1024) == %s { return 0 } 1 }
"""

BITS = """fn bits(x: u64) -> i64 {
    e := x
    n := 0
    while e != 0u64 {
        n += 1
        e >>= %su64
    }
    n
}
fn main() -> i32 { if bits(5u64) == 3 { return 0 } 1 }
"""

PAR = """fn fill(t: i64[]) {
    half := t.len / 2
    par for i in 0..%s { %s }
}
fn main() -> i32 {
    a := [0i64; 512]
    fill(a[0..512])
    0
}
"""

ACCEPTED = {
    "doubling counter": LEVELS % (1, "j *= 2", 10),
    "counter added to itself": LEVELS % (1, "j += j", 10),
    "shift until zero": BITS % 1,
    "write at an offset": PAR % ("half", "t[half + i] = i"),
    "write below an offset": PAR % ("half", "t[i + half] = t[i + half] + 1"),
    "even stride that fits": PAR % ("100", "t[i64(u32(i) * 2u32)] = i"),
    "narrow cast that fits": PAR % ("16", "t[i64(i as u8)] = i"),
}

REFUSED = {
    "doubling from zero": LEVELS % (0, "j *= 2", 0),
    "doubling from below zero": LEVELS % (-1, "j *= 2", 0),
    "doubling on some turns only": LEVELS % (1, "if n > 3 { j *= 2 }", 0),
    "multiplication by one": LEVELS % (1, "j *= 1", 0),
    "shift by zero": BITS % 0,
    "offset write over the read half": PAR % ("half", "t[half + i] = t[i]"),
    "offset write over the next slot": PAR % ("half - 1", "t[half + i] = t[half + i + 1]"),
    "offset that moves": PAR % ("half", "k := half\n k = k - i\n t[k + i] = i"),
    "narrow cast that wraps": PAR % ("100000", "t[i as u8] = i"),
    "even stride that wraps": """fn fill(t: i64[]) {
    par for i in 0u8..200u8 { t[i64(i * 2u8)] = i64(i) }
}
fn main() -> i64 { a := [0i64; 512]; fill(a[0..512]); 0 }
""",
    "write in a deferred block": """fn main() -> i64 {
    total := 0
    par for i in 0..100000 {
        defer { total += 1 }
        _x := i
    }
    total
}
""",
}


def build(source: str, d: Path) -> subprocess.CompletedProcess:
    (d / "p.zc").write_text(source, encoding="utf-8")
    return subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), "-o", str(d / EXE)],
        capture_output=True, text=True, timeout=300,
    )


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_accept_") as td:
        d = Path(td)
        for name, source in ACCEPTED.items():
            got = build(source, d)
            assert got.returncode == 0, f"{name}: {got.stderr}"
            run = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=30)
            assert run.returncode == 0, f"{name}: {run}"
            print(f"ok: accepted, {name}")
        for name, source in REFUSED.items():
            got = build(source, d)
            assert got.returncode != 0 and ("E5001" in got.stderr or "E5101" in got.stderr), f"{name}: {got.stderr}"
            print(f"ok: refused, {name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
