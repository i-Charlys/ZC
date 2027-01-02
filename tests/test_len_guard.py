#!/usr/bin/env python3
"""`i >= s.len || s[i] ..` and `i < s.len && s[i] ..` take one unsigned comparison for the
guard and the index test. Same values; a negative index still traps."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name

PROGRAM = """import "std/io"

fn number(const t: u8[], p: &i64) -> i64 {{
    v := 0
    for _k in 0..24 {{
        if p >= t.len || t[p] < '0' || t[p] > '9' {{ stop }}
        v = v * 10 + i64(t[p] - '0')
        p += 1
    }}
    v
}}

fn dot(const t: u8[], p: i64) -> i64 {{
    if p < t.len && t[p] == '.' {{ return 1 }}
    0
}}

fn main() -> i64 {{
    t := [u8('4'), u8('2'), u8('.'), u8('7'), u8('1'), u8('9'), u8('0'), u8('1'), u8('2'), u8('3'), u8('4')]
    p := {start}
    print_i64(c"{which}", {call})
    print_i64(c"at", p)
    0
}}
"""


def run(d: Path, which: str, start: int) -> tuple[subprocess.CompletedProcess[str], str]:
    at = str(start) if start >= 0 else f"0 - {-start}"
    call = "number(t[0..11], &p)" if which == "number" else "dot(t[0..11], p)"
    (d / "p.zc").write_text(PROGRAM.format(start=at, which=which, call=call), encoding="utf-8")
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


def test_values_in_and_past_the_slice() -> None:
    cases = (("number", 0, 42, 2), ("number", 2, 0, 2), ("number", 3, 71901234, 11),
             ("number", 11, 0, 11), ("number", 40, 0, 40),
             ("dot", 2, 1, 2), ("dot", 3, 0, 3), ("dot", 11, 0, 11), ("dot", 40, 0, 40))
    with tempfile.TemporaryDirectory(prefix="zc_guard_") as td:
        d = Path(td)
        for which, start, value, end in cases:
            got, c = run(d, which, start)
            assert got.returncode == 0, (which, start, got.stderr)
            assert got.stdout.split() == [f"{which}:", str(value), "at:", str(end)], (which, start, got.stdout)
        assert "ZC_UNROLL_SCAN\n" in c
        assert "(uint64_t)(*zv_p) >= (uint64_t)" in c


def test_negative_index_still_traps() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_guard_") as td:
        d = Path(td)
        for which in ("number", "dot"):
            got, _ = run(d, which, -1)
            assert got.returncode != 0 and "OOB" in got.stderr, (which, got.stdout, got.stderr)
            assert "at:" not in got.stdout, (which, got.stdout)


if __name__ == "__main__":
    test_values_in_and_past_the_slice()
    test_negative_index_still_traps()
    print("test_len_guard: OK")
