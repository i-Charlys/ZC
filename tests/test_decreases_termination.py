#!/usr/bin/env python3
"""A `while` with `decreases` is accepted: proved clauses cost nothing, the others
are checked on every iteration, so a false one traps instead of looping."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name


def loop(cond: str, clause: str, body: str, ret: str = "x", decl: str = "let mut x: u32 = 5") -> str:
    return (
        "fn main() -> i32 {\n"
        f"    {decl}\n    let mut n: u32 = 0\n"
        f"    while {cond} decreases({clause}) {{\n        {body}\n    }}\n"
        f"    return {ret} as i32\n}}\n"
    )


# name -> (source, exit code, statically proved)
CORRECT = {
    "remainder": (
        "fn main() -> i32 {\n    let mut a: u64 = 48\n    let mut b: u64 = 18\n"
        "    while b != 0 decreases(b) {\n        let t = a % b\n        a = b\n        b = t\n    }\n"
        "    return a as i32\n}\n",
        6,
        True,
    ),
    "clear_low_bit": (loop("x != 0", "x", "x &= x - 1\n        n += 1", "n", "let mut x: u64 = 255"), 8, True),
    "halving_search": (
        "fn main() -> i32 {\n    let mut lo: u32 = 0\n    let mut hi: u32 = 1024\n"
        "    while lo < hi invariant(lo <= hi and hi <= 1024) decreases(hi - lo) {\n"
        "        let half: u32 = (hi - lo) / 2\n        let mid: u32 = lo + half\n"
        "        if mid < 100 { lo = mid + 1 } else { hi = mid }\n    }\n"
        "    return lo as i32\n}\n",
        100,
        True,
    ),
    "newton_square_root": (
        "fn isqrt(n: u64) -> u64 {\n    let mut x: u64 = n\n    let mut y: u64 = (n + 1) / 2\n"
        "    while y < x decreases(x) {\n        x = y\n        y = (x + n / x) / 2\n    }\n"
        "    return x\n}\nfn main() -> i32 { return isqrt(1000000) as i32 & 255 }\n",
        1000 & 255,
        True,
    ),
    # Nonlinear variant: the verifier cannot prove it, the program checks it.
    "linear_square_root": (
        "fn isqrt(n: u64) -> u64 {\n    let mut i: u64 = 0\n"
        "    while (i + 1) * (i + 1) <= n decreases(n - i * i) {\n        i += 1\n    }\n"
        "    return i\n}\nfn main() -> i32 { return isqrt(1000000) as i32 & 255 }\n",
        1000 & 255,
        False,
    ),
}

# Accepted, because the check stops them; they must not run forever.
FALSE_VARIANT = {
    "not_decreasing": loop("x != 0", "x", "x = (x + 1) & 7"),
    "truncating_cast": loop("x != 0", "x as u8", "x += 255"),
    "wrapping_add": loop("x != 0", "x", "x = x +% 2u32"),
    "low_bit_of_zero": loop("n < 1", "x", "x &= x - 1", "x", "let mut x: u64 = 0"),
}


def compile_and_run(source: str) -> tuple[subprocess.CompletedProcess, subprocess.CompletedProcess | None]:
    with tempfile.TemporaryDirectory(prefix="zc_dec_") as td:
        src, out = Path(td) / "p.zc", Path(td) / EXE
        src.write_text(source, encoding="utf-8")
        cc = subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), str(src), "-o", str(out)], capture_output=True, text=True)
        if cc.returncode != 0:
            return cc, None
        return cc, subprocess.run([str(out)], capture_output=True, text=True, timeout=10)


def main() -> None:
    for name, (source, want, proved) in CORRECT.items():
        cc, run = compile_and_run(source)
        assert run is not None and run.returncode == want, (name, cc.stderr, run)
        assert ("W5205" not in cc.stderr) == proved, (name, cc.stderr)
    for name, source in FALSE_VARIANT.items():
        cc, run = compile_and_run(source)
        if run is None:
            assert "E5204" in cc.stderr or "E5001" in cc.stderr, (name, cc.stderr)
        else:
            assert "loop decreases failed" in run.stderr, (name, run)
    # No `decreases`: the measure `x` is read off the condition and proved.
    cc, run = compile_and_run("fn main() -> i32 {\n    let mut x: u32 = 5\n    while x != 0 { x &= x - 1 }\n    return 0\n}\n")
    assert run is not None and run.returncode == 0 and "W5205" not in cc.stderr, cc.stderr
    # Nothing provable: still refused.
    cc, _ = compile_and_run("fn main() -> i32 {\n    let mut x: u32 = 5\n    while x != 0 { x = (x + 1) & 7 }\n    return 0\n}\n")
    assert "E5001" in cc.stderr, cc.stderr
    print("ALL DECREASES TERMINATION TESTS PASSED!")


if __name__ == "__main__":
    main()
