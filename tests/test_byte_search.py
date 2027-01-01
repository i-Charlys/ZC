#!/usr/bin/env python3
"""A counted loop that looks for bytes runs as one search when a test before it
shows it stays inside the slice, and stops where it always did otherwise. An
inner loop proves its own indexes on a slice an outer loop already holds."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name
# Unoptimised too: the C compiler then warns about more. MinGW ships no libasan.
BUILDS = [[], ["--opt", "O0"]] + ([] if sys.platform == "win32" else [["--sanitize", "ubasan"]])

PROGRAM = """fn find(s: const u8[], at: i64, rounds: i64) -> i64 {{
    p := at
    for _k in 0..rounds {{
        if {cond} {{ break }}
        p += 1
    }}
    p
}}

fn main() -> i32 {{
    a := [0u8; 16]
    text := b"ab\\"v\\":1\\"v\\":23abz"
    for i in 0..16 {{ a[i] = text[i] }}
    if find(a[0..16], {at}, {rounds}) != {expected} {{ return 1 }}
    0
}}
"""
NEWLINE = "s[p] == ':'"
FIVE = "s[p] == '\"' && s[p + 1] == 'v' && s[p + 2] == '\"' && s[p + 3] == ':' && s[p + 4] == '2'"
TWO = "s[p] == '2' && s[p + 1] == '3'"
KEY = "s[p] == '\"' && s[p + 1] == 'v' && s[p + 2] == '\"' && s[p + 3] == ':'"
# (condition, start, rounds, answer; None when the loop reads past the end)
CASES = [
    (NEWLINE, 0, 100, 5),  # the bound is wider than the slice: the plain loop runs
    (NEWLINE, 6, 100, 10),
    (NEWLINE, 0, 16, 5),
    (NEWLINE, 12, 3, 15),  # not found: `rounds` steps
    (NEWLINE, 12, 0, 12),
    (NEWLINE, 12, -4, 12),
    (NEWLINE, 12, 16, None),
    (NEWLINE, -1, 16, None),
    (KEY, 0, 8, 2),
    (FIVE, 0, 9, 7),  # longer than one four-byte load
    (TWO, 0, 14, 11),
    (KEY, 3, 10, 7),
    (KEY, 8, 5, 13),
    (KEY, 12, 8, None),  # `ab` at the end: the search leaves the slice
    (KEY, 14, 1, 15),  # the first byte differs, the others are not read
]

NESTED = """fn sum(js: const u8[], n: i64) -> i64 {
    total := 0
    at := 0
    for _line in 0..n {
        p := at
        for _k in 0..100 {
            if js[p] == ';' { break }
            p += 1
        }
        x := 0
        for k in at..p {
            if js[k] < '0' || js[k] > '9' { break }
            x = x * 10 + i64(js[k] - '0')
        }
        total += x
        at = p + 1
    }
    total
}

fn main() -> i32 {
    a := [0u8; 9]
    text := b"12;305;7;"
    for i in 0..9 { a[i] = text[i] }
    if sum(a[0..9], 3) != 324 { return 1 }
    0
}
"""


def build(d: Path, src: str, *args: str) -> None:
    (d / "p.zc").write_text(src, encoding="utf-8")
    cc = subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), *args], capture_output=True, text=True, timeout=300
    )
    assert cc.returncode == 0, cc.stderr


def run(d: Path, src: str, *args: str) -> subprocess.CompletedProcess[str]:
    build(d, src, "-o", str(d / EXE), *args)
    got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=30)
    assert "runtime error:" not in got.stderr and "Sanitizer" not in got.stderr, got.stderr
    return got


def test_byte_search(d: Path) -> None:
    for cond, at, rounds, answer in CASES:
        src = PROGRAM.format(cond=cond, at=at, rounds=rounds, expected=0 if answer is None else answer)
        for sanitize in BUILDS:
            got = run(d, src, *sanitize)
            if answer is None:
                assert "OOB" in got.stderr, (cond, at, rounds, got.returncode, got.stderr)
            else:
                assert got.returncode == 0, (cond, at, rounds, got.returncode, got.stderr)
    build(d, PROGRAM.format(cond=KEY, at=0, rounds=8, expected=2), "--emit-c", str(d / "p.c"))
    assert "zc_rt_find_bytes(" in (d / "p.c").read_text(encoding="utf-8")


def test_inner_loop_proves_its_indexes(d: Path) -> None:
    for sanitize in BUILDS:
        assert run(d, NESTED, *sanitize).returncode == 0
    build(d, NESTED, "--emit-c", str(d / "p.c"))
    c = (d / "p.c").read_text(encoding="utf-8")
    start = c.index("zc_rt_irange_in_bounds(", c.index("zc_fn_sum(Zc_"))
    fast = c[start : c.index("} else {", start)]
    assert "check_idx" not in fast and "for (" in fast, fast


def main() -> None:
    for test in (test_byte_search, test_inner_loop_proves_its_indexes):
        with tempfile.TemporaryDirectory(prefix="zc_search_") as td:
            test(Path(td))
        print(f"ok {test.__name__}")


if __name__ == "__main__":
    main()
