#!/usr/bin/env python3
"""`row * width + column`: one test before the loop proves the index fits, so the
loop body carries neither bounds nor overflow checks. Without that test, both stay."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name
MAX = 9223372036854775807

PRODUCT = """
pub extern "C" fn matmul(c: f64[], a: const f64[], b: const f64[], n: i64) {
    for i in 0..n {
        for k in 0..n {
            x := a[i * n + k]
            for j in 0..n {
                c[i * n + j] = c[i * n + j] + x * b[k * n + j]
            }
        }
    }
}
"""

RUN = """fn run(w: i64, lo: i64, hi: i64) -> i64 {{
    a := [1u8; 64]
    total := 0
    s := w
    for i in 0..4 {{
        for j in lo..hi {{
            {body}
        }}
    }}
    total
}}

fn main() -> i32 {{
    if run({w}, {lo}, {hi}) == 12345 {{ return 1 }}
    0
}}
"""

READ = "total = total +% i64(a[i * s + j])"
# (body, stride, first column, end column, stops on a ZC check)
CASES = {
    "in bounds": (READ, 8, "0", "8", False),
    "past the end": (READ, 64, "0", "8", True),
    "stride overflows": (READ, MAX, "0", "8", True),
    "negative stride": (READ, -8, "0", "8", True),
    "stride changes in the loop": (READ + "\n            s *= 1000000000000", 8, "0", "8", True),
    "no column, lowest end": (READ, MAX, "0", f"-{MAX} - 1", False),
    "no column, lowest range": (READ, MAX, f"-{MAX} - 1", f"-{MAX} - 1", False),
    "arithmetic outside the index": ("total = total +% i64(a[j]) +% (i * s)", MAX, "0", "8", True),
}


def build(d: Path, src: str, *args: str) -> None:
    (d / "p.zc").write_text(src, encoding="utf-8")
    cc = subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), *args], capture_output=True, text=True, timeout=300
    )
    assert cc.returncode == 0, cc.stderr


def test_tested_loop_has_no_checks() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_grid_") as td:
        d = Path(td)
        build(d, PRODUCT, "--emit-c", str(d / "p.c"))
        c = (d / "p.c").read_text(encoding="utf-8")
        start = c.index("zc_rt_irange_in_bounds(", c.index("zc_fn_matmul(Zc_"))
        fast = c[c.index("{", c.index("\n", start) - 1) : c.index("} else {", start)]
        assert "for (" in fast
        assert "_chk(" not in fast and "check_idx" not in fast, fast
        assert "zc_rt_i64_mul_chk" in c, "the loop without the test keeps its checks"


def test_needed_checks_stay() -> None:
    # Without sanitizers too: they silence the warnings of the C compiler. MinGW ships no libasan.
    builds = [[]] if sys.platform == "win32" else [[], ["--sanitize", "ubasan"]]
    for name, (body, w, lo, hi, stops) in CASES.items():
        for sanitize in builds:
            with tempfile.TemporaryDirectory(prefix="zc_grid_") as td:
                d = Path(td)
                build(d, RUN.format(body=body, w=w, lo=lo, hi=hi), "-o", str(d / EXE), *sanitize)
                got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=30)
                assert "runtime error:" not in got.stderr and "Sanitizer" not in got.stderr, (name, got.stderr)
                assert (got.returncode != 0) == stops, (name, got.returncode, got.stderr)


if __name__ == "__main__":
    test_tested_loop_has_no_checks()
    test_needed_checks_stay()
    print("test_grid_index: OK")
