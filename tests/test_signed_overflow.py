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


def test_which_c_compiler_skips_elan_clang() -> None:
    import os
    import stat
    import sys

    sys.path.insert(0, str(ROOT))
    from zclang.driver import _which_c_compiler

    with tempfile.TemporaryDirectory() as td:
        elan_bin = pathlib.Path(td) / ".elan" / "toolchains" / "leanprover--lean4" / "bin"
        sys_bin = pathlib.Path(td) / "sysbin"
        elan_bin.mkdir(parents=True)
        sys_bin.mkdir(parents=True)
        fake_elan = elan_bin / "clang"
        fake_sys = sys_bin / "clang"
        for p in (fake_elan, fake_sys):
            p.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            p.chmod(p.stat().st_mode | stat.S_IXUSR)
        old_path = os.environ.get("PATH", "")
        try:
            os.environ["PATH"] = os.pathsep.join([str(elan_bin), str(sys_bin)])
            got = _which_c_compiler("clang")
            assert got is not None and pathlib.Path(got).resolve() == fake_sys.resolve(), (
                f"expected system clang {fake_sys}, got {got}"
            )
            os.environ["PATH"] = str(elan_bin)
            got_fb = _which_c_compiler("clang")
            assert got_fb is not None and pathlib.Path(got_fb).resolve() == fake_elan.resolve(), (
                f"expected fallback elan clang {fake_elan}, got {got_fb}"
            )
        finally:
            os.environ["PATH"] = old_path


def test_codegen_guard_and_mask_soundness_exploits() -> None:
    """Regression tests for 4 codegen range-refinement & masked-loop soundness bugs:
    - exploit1_u64_sub: unsigned subtraction wraps mod 2^64, so `C < (a - b)` must NOT refine `b`.
    - exploit2b_shadow_mask_ovf: inner `m := ...` shadowing a bounded outer mask must NOT preserve mask range.
    - exploit2c_iv_shadow: `for i in ...` induction var shadowing a bounded outer var must NOT preserve mask range.
    - exploit2d_mut_mask_ovf: loop-mutated mask variable `m = ...` must NOT inherit pre-loop mask bound.
    """
    exploits = {
        "exploit1_u64_sub": """
fn trigger(a: u64, b: u64) -> i64 {
    if a <= 10u64 && (a - b) > 5u64 {
        x := i64(b)
        return x + 9223372036854775750
    }
    return 0
}
fn main() -> i64 {
    trigger(0u64, 100u64)
}
""",
        "exploit2b_shadow_mask_ovf": """
fn main() -> i64 {
    m := 7
    slot := 0
    for i in 0..1 {
        m := 9223372036854775807
        slot = (slot + 9223372036854775800) & m
    }
    return slot + 100
}
""",
        "exploit2c_iv_shadow": """
fn main() -> i64 {
    i := 7
    slot := 0
    for i in 9223372036854775800..9223372036854775801 {
        slot = i & i
    }
    return slot + 100
}
""",
        "exploit2d_mut_mask_ovf": """
fn main() -> i64 {
    m := 7
    slot := 0
    for i in 0..2 {
        if i == 1 {
            m = 9223372036854775807
        }
        slot = 9223372036854775800 & m
    }
    return slot + 100
}
""",
    }
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O3"):
            for name, code in exploits.items():
                res = _run_zc(code, cc, opt)
                assert res.returncode != 0 and "overflow" in res.stderr, (
                    f"{name} ({cc} -{opt}) MUST trap on signed overflow!\n"
                    f"rc={res.returncode}\nSTDERR:\n{res.stderr}\nSTDOUT:\n{res.stdout}"
                )


if __name__ == "__main__":
    for fn in [
        test_signed_overflow_traps_across_cc_and_opt,
        test_wrapping_ops_wrap_cleanly,
        test_which_c_compiler_skips_elan_clang,
        test_codegen_guard_and_mask_soundness_exploits,
    ]:
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 4/4 PASSED")
