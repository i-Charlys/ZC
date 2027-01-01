#!/usr/bin/env python3
"""A `while` with a proved `decreases` is accepted; a false one is not."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def loop(cond: str, clause: str, body: str, ret: str = "x", decl: str = "let mut x: u32 = 5") -> str:
    return (
        "fn main() -> i32 {\n"
        f"    {decl}\n    let mut n: u32 = 0\n"
        f"    while {cond} decreases({clause}) {{\n        {body}\n    }}\n"
        f"    return {ret} as i32\n}}\n"
    )


ACCEPTED = {
    "remainder": (
        "fn main() -> i32 {\n    let mut a: u64 = 48\n    let mut b: u64 = 18\n"
        "    while b != 0 decreases(b) {\n        let t = a % b\n        a = b\n        b = t\n    }\n"
        "    return a as i32\n}\n",
        6,
    ),
    "clear_low_bit": (loop("x != 0", "x", "x &= x - 1\n        n += 1", "n", "let mut x: u64 = 255"), 8),
    "halving_search": (
        "fn main() -> i32 {\n    let mut lo: u32 = 0\n    let mut hi: u32 = 1024\n"
        "    while lo < hi invariant(lo <= hi and hi <= 1024) decreases(hi - lo) {\n"
        "        let half: u32 = (hi - lo) / 2\n        let mid: u32 = lo + half\n"
        "        if mid < 100 { lo = mid + 1 } else { hi = mid }\n    }\n"
        "    return lo as i32\n}\n",
        100,
    ),
}

REFUSED = {
    "not_decreasing": loop("x != 0", "x", "x = (x + 1) & 7"),
    "truncating_cast": loop("x != 0", "x as u8", "x += 255"),
    "wrapping_add": loop("x != 0", "x", "x = x +% 2u32"),
    "low_bit_of_zero": loop("n < 1", "x", "x &= x - 1", "x", "let mut x: u64 = 0"),
}


def compile_and_run(source: str) -> tuple[subprocess.CompletedProcess, int | None]:
    with tempfile.TemporaryDirectory(prefix="zc_dec_") as td:
        src, out = Path(td) / "p.zc", Path(td) / ("p.exe" if sys.platform == "win32" else "p")
        src.write_text(source, encoding="utf-8")
        # Through the interpreter: Windows cannot execute `bin/zc` itself.
        cc = subprocess.run(
            [sys.executable, "-B", str(ROOT / "bin" / "zc"), str(src), "-o", str(out)], capture_output=True, text=True
        )
        if cc.returncode != 0:
            return cc, None
        return cc, subprocess.run([str(out)], timeout=10).returncode


def main() -> None:
    for name, (source, want) in ACCEPTED.items():
        cc, got = compile_and_run(source)
        assert got == want, (name, got, cc.stderr)
    for name, source in REFUSED.items():
        cc, _ = compile_and_run(source)
        assert cc.returncode != 0 and "E5001" in cc.stderr, (name, cc.returncode, cc.stderr)
    print("ALL PROVED-DECREASES TESTS PASSED!")


if __name__ == "__main__":
    main()
