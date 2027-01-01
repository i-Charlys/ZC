#!/usr/bin/env python3
"""A large static array asks for 2 MB pages before it is first touched: reads at random
places in it then run about twice as fast on Linux. Small arrays are left alone."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name

PROGRAM = """import "std/io"

fn main() -> i64 {{
    a: i64[{n}] := [0; {n}]
    for i in 0..{n} {{
        a[i] = i
    }}
    s := 0
    for i in 0..{n} {{
        s = s +% a[i]
    }}
    print_i64(c"sum", s)
    0
}}
"""


def zc(d: Path, *args: str) -> None:
    got = subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), *args], capture_output=True, text=True, timeout=300
    )
    assert got.returncode == 0, got.stderr


def test_only_large_arrays_ask() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_huge_") as td:
        d = Path(td)
        for n, asks in ((1 << 12, False), (1 << 22, True)):  # 32 KiB, 32 MiB
            (d / "p.zc").write_text(PROGRAM.format(n=n), encoding="utf-8")
            zc(d, "--emit-c", str(d / "p.c"))
            c = (d / "p.c").read_text(encoding="utf-8")
            assert ("zc_rt_huge_pages(zv_a" in c) is asks, n
            if asks:
                assert c.index("zc_rt_huge_pages(zv_a") < c.index("memset(zv_a"), "before the first touch"


def test_large_array_runs() -> None:
    n = 1 << 22
    with tempfile.TemporaryDirectory(prefix="zc_huge_") as td:
        d = Path(td)
        (d / "p.zc").write_text(PROGRAM.format(n=n), encoding="utf-8")
        for extra in ([], ["--cflag=-DZC_NO_HUGE_PAGES"]):
            zc(d, "-o", str(d / EXE), *extra)
            got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=120)
            assert got.returncode == 0 and str(n * (n - 1) // 2) in got.stdout, (extra, got.stdout, got.stderr)


if __name__ == "__main__":
    test_only_large_arrays_ask()
    test_large_array_runs()
    print("test_huge_pages: OK")
