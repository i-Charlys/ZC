#!/usr/bin/env python3
"""A loop inside a loop that already holds an array's pointer tests the range of its own
accesses once, instead of each access: same values, and it still stops out of range."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name

PROGRAM = """import "std/io"

fn runs(const src: u8[], out: u8[], count: i64, off: i64) -> i64 {{
    o := 0
    for _step in 0..2 {{
        for k in 0..count {{ out[o + k] = src[k] }}
        o += count
        for k in 0..count {{ out[o + k] = out[o + k - off] }}
        o += count
    }}
    o
}}

fn main() -> i64 {{
    src := [u8('a'), u8('b'), u8('c'), u8('d'), u8('e'), u8('f'), u8('g'), u8('h')]
    out := [0u8; 32]
    end := runs(src[0..{src}], out[0..{out}], {count}, {off})
    h := 0
    for i in 0..end {{ h = (h * 131 + i64(out[i])) % 1000000007 }}
    print_i64(c"got", h)
    0
}}
"""


def expected(count: int, off: int) -> int:
    src, out, o = b"abcdefgh", bytearray(32), 0
    for _ in range(2):
        out[o:o + count] = src[:count]
        o += count
        for k in range(count):
            out[o + k] = out[o + k - off]
        o += count
    h = 0
    for byte in out[:o]:
        h = (h * 131 + byte) % 1000000007
    return h


def run(d: Path, **args: int) -> tuple[subprocess.CompletedProcess[str], str]:
    (d / "p.zc").write_text(PROGRAM.format(**args), encoding="utf-8")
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


def test_values_in_range() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_nested_") as td:
        d = Path(td)
        # an offset smaller than the run repeats what was just written
        for count, off in ((8, 8), (8, 3), (5, 1), (0, 1)):
            got, c = run(d, src=8, out=32, count=count, off=off)
            assert got.returncode == 0 and str(expected(count, off)) in got.stdout, (count, off, got.stdout, got.stderr)
        # the copy loop tests its range under the outer loop that has the pointers too
        assert c.count("hoisted loop bounds OOB") >= 3


def test_out_of_range_still_stops() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_nested_") as td:
        d = Path(td)
        for args in (dict(src=7, out=32, count=8, off=8),   # reads past the source
                     dict(src=8, out=31, count=8, off=8),   # writes past the output
                     dict(src=8, out=32, count=8, off=9)):  # copies from before the start
            got, _ = run(d, **args)
            assert got.returncode != 0 and "OOB" in got.stderr, (args, got.stdout, got.stderr)
            assert "got" not in got.stdout, (args, got.stdout)


if __name__ == "__main__":
    test_values_in_range()
    test_out_of_range_still_stops()
    print("test_nested_loop_ranges: OK")
