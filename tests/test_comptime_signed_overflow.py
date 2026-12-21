#!/usr/bin/env python3
"""Test that typed signed comptime overflow raises E2010."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


def test_comptime_signed_overflow_rejected() -> None:
    cases = [
        ("i32_add", "comptime fn f() -> i32 { 2147483647i32 + 1i32 }\nconst X := f()\nfn main() -> i64 { i64(X) }\n"),
        ("i8_sub", "comptime fn f() -> i8 { -128i8 - 1i8 }\nconst X := f()\nfn main() -> i64 { i64(X) }\n"),
        ("i64_mul", "comptime fn f() -> i64 { 9223372036854775807i64 * 2i64 }\nconst X := f()\nfn main() -> i64 { X }\n"),
        ("i32_neg", "comptime fn f() -> i32 { x := -2147483647i32 - 1i32; -x }\nconst X := f()\nfn main() -> i64 { i64(X) }\n"),
    ]
    with tempfile.TemporaryDirectory() as td:
        for name, code in cases:
            p = pathlib.Path(td) / f"{name}.zc"
            p.write_text(code, encoding="utf-8")
            r = subprocess.run(
                [sys.executable, "-B", str(ZC_BIN), str(p), "--check-only"],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=30,
            )
            assert r.returncode != 0 and "E2010" in r.stderr, (
                f"{name} should fail with E2010, got rc={r.returncode}\nSTDERR:\n{r.stderr}"
            )


def test_comptime_wrapping_allowed() -> None:
    code = "comptime fn f() -> i32 { 2147483647i32 +% 1i32 }\nconst W := f()\nfn main() -> i64 { if W == (-2147483647i32 - 1i32) { 0 } else { 1 } }\n"
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "wrap.zc"
        p.write_text(code, encoding="utf-8")
        r = subprocess.run(
            [sys.executable, "-B", str(ZC_BIN), str(p), "--run"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert r.returncode == 0, f"wrapping comptime failed: {r.stderr}"


if __name__ == "__main__":
    for fn in (test_comptime_signed_overflow_rejected, test_comptime_wrapping_allowed):
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 2/2 PASSED")
