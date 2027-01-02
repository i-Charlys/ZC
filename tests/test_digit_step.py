#!/usr/bin/env python3
"""`v * 10 + i64(byte)`, the step of reading a number: one range test stands for the two
overflow checks. The values and the traps are those of the two checks."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name
MAX = (1 << 63) - 1

PROGRAM = """import "std/io"

fn step(v: i64, const t: u8[]) -> i64 {{
    v * 10 + i64(t[0])
}}

fn main() -> i64 {{
    t := [{byte}u8]
    v := {start}
    print_i64(c"got", step(v, t[0..1]))
    0
}}
"""


def run(d: Path, start: int, byte: int) -> tuple[subprocess.CompletedProcess[str], str]:
    value = str(start) if start >= 0 else f"0 - {-start}"
    (d / "p.zc").write_text(PROGRAM.format(start=value, byte=byte), encoding="utf-8")
    built = subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), "-o", str(d / EXE)],
        capture_output=True, text=True, timeout=300,
    )
    assert built.returncode == 0, built.stderr
    subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), "--emit-c", str(d / "p.c")],
        capture_output=True, text=True, timeout=300, check=True,
    )
    got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=60)
    return got, (d / "p.c").read_text(encoding="utf-8")


def test_values_at_the_limits() -> None:
    edge = (MAX - 255) // 10  # the last start the one test lets through
    with tempfile.TemporaryDirectory(prefix="zc_digit_") as td:
        d = Path(td)
        for start, byte in ((0, 7), (edge, 255), (edge + 1, 7), (MAX // 10, 7), (-edge, 0),
                            (-edge - 1, 255), (-(MAX // 10), 255)):
            got, c = run(d, start, byte)
            assert "zc_rt_i64_mul_add_u8_chk(" in c
            assert got.returncode == 0 and str(start * 10 + byte) in got.stdout, (start, byte, got.stdout, got.stderr)


def test_overflow_still_stops() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_digit_") as td:
        d = Path(td)
        for start, byte, which in ((MAX // 10, 8, "+"), (MAX // 10 + 1, 0, "*"), (-(MAX // 10) - 1, 0, "*")):
            got, _ = run(d, start, byte)
            assert got.returncode != 0 and f"overflow in {which}" in got.stderr, (start, byte, got.stderr)
            assert "got" not in got.stdout, (start, byte, got.stdout)


if __name__ == "__main__":
    test_values_at_the_limits()
    test_overflow_still_stops()
    print("test_digit_step: OK")
