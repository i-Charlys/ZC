#!/usr/bin/env python3
"""Tests for trapping signed integer overflow (+, -, *, /, %, unary -) vs wrapping (+%, -%, *%)."""
from __future__ import annotations

import pathlib
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


def _run_zc(code: str, cc: str, opt: str) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as td:
        src = pathlib.Path(td) / "t.zc"
        src.write_text(code, encoding="utf-8")
        return subprocess.run(
            [str(ZC_BIN), str(src), "--run", "--cc", cc, "--opt", opt],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )


def test_signed_overflow_traps_across_cc_and_opt() -> None:
    cases = {
        "i32_add_ovf": """
fn main() -> i64 {
    a: i32 := 2147483647i32
    b: i32 := 1i32
    c: i32 := a + b
    i64(c)
}
""",
        "i32_sub_ovf": """
fn main() -> i64 {
    a: i32 := -2147483647i32 - 1i32
    b: i32 := 1i32
    c: i32 := a - b
    i64(c)
}
""",
        "i32_div_min_neg1": """
fn main() -> i64 {
    a: i32 := -2147483647i32 - 1i32
    b: i32 := -1i32
    c: i32 := a / b
    i64(c)
}
""",
        "i32_rem_min_neg1": """
fn main() -> i64 {
    a: i32 := -2147483647i32 - 1i32
    b: i32 := -1i32
    c: i32 := a % b
    i64(c)
}
""",
        "i32_neg_min": """
fn main() -> i64 {
    a: i32 := -2147483647i32 - 1i32
    c: i32 := -a
    i64(c)
}
""",
        "i64_add_ovf": """
fn main() -> i64 {
    a: i64 := 9223372036854775807
    b: i64 := 1
    a + b
}
""",
        "i8_add_ovf": """
fn main() -> i64 {
    a: i8 := 127i8
    b: i8 := 1i8
    i64(a + b)
}
""",
        "i32_add_gt_self_traps": """
fn main() -> i64 {
    a: i32 := 2147483647i32
    if (a + 1i32) > a { 1 } else { 0 }
}
""",
    }
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O3"):
            for name, code in cases.items():
                res = _run_zc(code, cc, opt)
                assert res.returncode != 0 and "overflow" in res.stderr, (
                    f"{name} ({cc} -{opt}) should trap with runtime overflow message!\n"
                    f"rc={res.returncode}\nSTDERR:\n{res.stderr}\nSTDOUT:\n{res.stdout}"
                )


def test_wrapping_ops_wrap_cleanly() -> None:
    code = """
fn main() -> i64 {
    a: i32 := 2147483647i32
    w_add: i32 := a +% 1i32
    if w_add != (-2147483647i32 - 1i32) { return 1 }
    w_sub: i32 := w_add -% 1i32
    if w_sub != 2147483647i32 { return 2 }
    w_mul: i32 := 65536i32 *% 65536i32
    if w_mul != 0i32 { return 3 }
    0
}
"""
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O3"):
            res = _run_zc(code, cc, opt)
            assert res.returncode == 0, (
                f"wrapping ops ({cc} -{opt}) failed (rc={res.returncode}): {res.stderr}"
            )


if __name__ == "__main__":
    for fn in [test_signed_overflow_traps_across_cc_and_opt, test_wrapping_ops_wrap_cleanly]:
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 2/2 PASSED")
