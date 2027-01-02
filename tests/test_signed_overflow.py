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


def test_i64_add_sub_boundaries() -> None:
    """Both signs of the second operand, on both sides of the i64 limit, at run time."""
    head = """
fn add(a: i64, b: i64) -> i64 { a + b }
fn sub(a: i64, b: i64) -> i64 { a - b }
fn main() -> i64 {
    big := 9223372036854775807
    low := -9223372036854775807 - 1
"""
    fine = head + """
    if add(big, 0) != big { return 1 }
    if add(big - 1, 1) != big { return 2 }
    if add(low + 1, -1) != low { return 3 }
    if add(big, low) != -1 { return 4 }
    if sub(low, 0) != low { return 5 }
    if sub(low + 1, 1) != low { return 6 }
    if sub(big - 1, -1) != big { return 7 }
    if sub(-1, big) != low { return 8 }
    0
}
"""
    traps = ("add(big, 1)", "add(1, big)", "add(low, -1)", "sub(low, 1)", "sub(big, -1)", "sub(0, low)")
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O3"):
            res = _run_zc(fine, cc, opt)
            assert res.returncode == 0, f"in-range i64 ops ({cc} -{opt}) rc={res.returncode}: {res.stderr}"
            for call in traps:
                res = _run_zc(head + f"    {call}\n}}\n", cc, opt)
                assert res.returncode != 0 and "overflow" in res.stderr, (
                    f"{call} ({cc} -{opt}) should trap (rc={res.returncode}): {res.stderr}"
                )


def test_recursion_turned_into_a_loop_still_traps() -> None:
    """`return x + f(..)` becomes a loop with an accumulator: the accumulator is checked too."""
    code = """
fn sum(n: i32) -> i32 {
    if n <= 0i32 { return 0i32 }
    return 2000000000i32 + sum(n - 1i32)
}
fn product(n: i32) -> i32 {
    if n <= 0i32 { return 1i32 }
    return 100000i32 * product(n - 1i32)
}
fn main() -> i64 { i64(CALL) }
"""
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O3"):
            for call in ("sum(2i32)", "product(2i32)"):
                res = _run_zc(code.replace("CALL", call), cc, opt)
                assert res.returncode != 0 and "overflow" in res.stderr, (
                    f"{call} ({cc} -{opt}) should trap (rc={res.returncode}): {res.stderr}"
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


def test_rewritten_arithmetic_keeps_the_checks() -> None:
    """Unrolled loop sums, fused closures and accumulator loops trap where the source does."""
    big_sum = """
fn opq(v: i64) -> i64 { v }
fn main() -> i32 {
    a := [opq(3000000000); 8]
    s := 0
    for i in 0..8 {
        s += a[i] * a[i]
    }
    if s == 0 { return 2i32 }
    0i32
}
"""
    closure = """
fn apply(f: fn(i64) -> i64, v: i64) -> i64 { f(v) }
fn opq(v: i64) -> i64 { v }
fn main() -> i32 {
    g := |x: i64| -> i64 { x + 10 }
    if apply(g, opq(9223372036854775800)) == 0 { return 2i32 }
    0i32
}
"""
    # f(2) overflows although f(3) would be back in range.
    sum_peak = """
fn f(n: i64) -> i64 {
    if n <= 0 { return 0 }
    return (if n == 3 { -9000000000000000000 } else { 5000000000000000000 }) + f(n - 1)
}
fn main() -> i32 { if f(3) == 0 { return 2i32 }\n 0i32 }
"""
    # +2^63 on the way, -2^63 at the end.
    product_peak = """
fn f(n: i64) -> i64 {
    if n <= 0 { return -4611686018427387904 }
    return (if n == 1 { -2 } else { -1 }) * f(n - 1)
}
fn main() -> i32 { if f(2) == 0 { return 2i32 }\n 0i32 }
"""
    for name, code in (("sum", big_sum), ("closure", closure), ("peak", sum_peak), ("product", product_peak)):
        for cc in ("gcc", "clang"):
            res = _run_zc(code, cc, "O3")
            assert res.returncode != 0 and "overflow" in res.stderr, (name, cc, res.returncode, res.stderr)
    # Partial sums from the top leave i64, those of the source never do.
    in_range = """
fn f(n: i64) -> i64 {
    if n <= 0 { return -9000000000000000000 }
    return (if n == 1 { 8000000000000000000 } else { 5000000000000000000 }) + f(n - 1)
}
fn g(n: i64) -> i64 {
    if n <= 0 { return 7 }
    return (n - 2) * g(n - 1)
}
fn main() -> i32 {
    if f(3) != 9000000000000000000 { return 1i32 }
    if g(1000000) != 0 { return 2i32 }
    if g(1) != -7 { return 3i32 }
    0i32
}
"""
    for cc in ("gcc", "clang"):
        res = _run_zc(in_range, cc, "O3")
        assert res.returncode == 0, (cc, res.returncode, res.stderr)


def test_skipped_branch_never_traps() -> None:
    """Checked arithmetic in a `?:` arm or a `||` right side runs only when reached."""
    code = """
fn opq(v: i32) -> i32 { v }
fn mul(a: i32) -> i32 { return (a < -429496729i32) ? a : (a * 5i32) }
fn neg(a: i32) -> i32 { return (a == -2147483647i32 - 1i32) ? a : (-a) }
fn big(a: i32) -> bool { return a < -429496729i32 || a * 5i32 > 0i32 }
fn main() -> i32 {
    if mul(opq(-826591510i32)) >= 0i32 { return 1i32 }
    if neg(opq(-2147483647i32 - 1i32)) >= 0i32 { return 2i32 }
    if !big(opq(-826591510i32)) { return 3i32 }
    0i32
}
"""
    for cc in ("gcc", "clang"):
        res = _run_zc(code, cc, "O3")
        assert res.returncode == 0, (cc, res.returncode, res.stderr)


if __name__ == "__main__":
    for fn in [test_signed_overflow_traps_across_cc_and_opt, test_i64_add_sub_boundaries,
               test_recursion_turned_into_a_loop_still_traps, test_wrapping_ops_wrap_cleanly,
               test_rewritten_arithmetic_keeps_the_checks, test_skipped_branch_never_traps]:
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 6/6 PASSED")
