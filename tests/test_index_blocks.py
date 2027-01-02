#!/usr/bin/env python3
"""`a[idx[i]]`: the indices are tested once per block of rows, so that clang can read
several elements at once. A bad index still stops the program, wherever it sits."""

from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name
ROWS = 3000

PROGRAM = """import "std/io"

fn total(a: const i64[], idx: const {ty}[]) -> i64 {{
    s := 0
    for i in 0..idx.len {{
        s = s +% a[i64(idx[i])]
    }}
    s
}}

fn main() -> i64 {{
    a: i64[{length}] := [0; {length}]
    for i in 0..{length} {{
        a[i] = i
    }}
    idx: {ty}[{rows}] := [0{ty}; {rows}]
    for i in 0..{rows} {{
        idx[i] = {ty}(i % 100)
    }}
    idx[{at}] = {ty}({value})
    print_i64(c"total", total(a[0..{length}], idx[0..{rows}]))
    0
}}
"""


def run(d: Path, ty: str, length: int, at: int, value: str, cc: list[str]) -> subprocess.CompletedProcess[str]:
    src = PROGRAM.format(ty=ty, length=length, rows=ROWS, at=at, value=value)
    (d / "p.zc").write_text(src, encoding="utf-8")
    built = subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), "-o", str(d / EXE), *cc],
        capture_output=True, text=True, timeout=300,
    )
    assert built.returncode == 0, built.stderr
    return subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=60)


def compilers() -> list[list[str]]:
    return [[]] + ([["--cc", "clang"]] if shutil.which("clang") else [])


def test_indices_are_tested_by_block() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_blk_") as td:
        d = Path(td)
        (d / "p.zc").write_text(PROGRAM.format(ty="u32", length=100, rows=ROWS, at=0, value="0"), encoding="utf-8")
        built = subprocess.run(
            [sys.executable, "-B", str(ZC), str(d / "p.zc"), "--emit-c", str(d / "p.c")],
            capture_output=True, text=True, timeout=300,
        )
        assert built.returncode == 0, built.stderr
        assert "zc_btop" in (d / "p.c").read_text(encoding="utf-8")


def test_in_bounds_gives_the_sum() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_blk_") as td:
        for cc in compilers():
            for ty in ("u32", "i32", "u16", "i64"):
                got = run(Path(td), ty, 100, 0, "0", cc)
                assert got.returncode == 0, got.stderr
                assert "148500" in got.stdout, (cc, ty, got.stdout)


def test_one_bad_index_stops_the_program() -> None:
    # (index type, table length, row, value): block edges, the last row, and negative
    # values, including one that reads as a small positive number in its own width
    cases = [
        ("u32", 100, 0, "100"),
        ("u32", 100, 1023, "100"),
        ("u32", 100, 1024, "4000000000"),
        ("u32", 100, ROWS - 1, "100"),
        ("i32", 100, 1500, "0 - 1"),
        ("i8", 200, 2000, "0 - 100"),
        ("i64", 100, 2047, "0 - 1"),
    ]
    with tempfile.TemporaryDirectory(prefix="zc_blk_") as td:
        for cc in compilers():
            for ty, length, at, value in cases:
                got = run(Path(td), ty, length, at, value, cc)
                assert got.returncode != 0 and "index OOB" in got.stderr, (cc, ty, at, value, got.stdout, got.stderr)
                assert "total" not in got.stdout, (cc, ty, at, value, got.stdout)


if __name__ == "__main__":
    test_indices_are_tested_by_block()
    test_in_bounds_gives_the_sum()
    test_one_bad_index_stops_the_program()
    print("test_index_blocks: OK")
