#!/usr/bin/env python3
"""End-to-end C11 codegen, execution, UBSan, and negative test suite for
anti-OOP / mechanical features adopted into ZC:
  1. Pipe operator `|>` (F# / Gleam / ReasonML)
  2. `guard cond else { ... }` (Swift)
  3. Structural record update `with { ... }` + field punning (Bosque / Gleam / ReasonML)
  4. `defer` & `errdefer` deterministic LIFO cleanups (Zig / Go / Swift)
  5. `ghost` proof-only statements erased at C11 codegen (Dafny)
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import (  # noqa: E402
    compile_source,
    detect_c_compiler,
    link_libs_for_compiler,
    probe_ubasan_supported,
)
from zclang.errors import ZcError  # noqa: E402

CSRC_DIR = REPO_ROOT / "csrc"
CC = detect_c_compiler("auto")
LINK_LIBS = link_libs_for_compiler(CC)
HAS_UBSAN = probe_ubasan_supported(CC)

_ASSERT_PRELUDE = """
extern "C" {
    fn abort() -> void
}

fn assert(cond: bool) {
    if !cond {
        abort()
    }
}
"""


def _compile_and_run(zc_source: str, name: str) -> Tuple[int, str, str]:
    full_src = _ASSERT_PRELUDE + "\n" + zc_source
    with tempfile.TemporaryDirectory(prefix=f"zc_24langs_{name}_") as td:
        td_path = Path(td)
        c_path = td_path / f"{name}.c"
        rc, c_code, _, diags = compile_source(
            full_src,
            filename=f"{name}.zc",
            emit_c_path=str(c_path),
            strict_syntax=True,
        )
        if rc != 0 or c_code is None:
            diag_str = "\n".join(f"{d.code}: {d.message}" for d in diags)
            raise AssertionError(f"[{name}] compile failed:\n{diag_str}")

        bin_o3 = td_path / f"{name}_o3"
        cmd_o3 = [
            CC,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
            "-I",
            str(CSRC_DIR),
            str(c_path),
            "-o",
            str(bin_o3),
            *LINK_LIBS,
        ]
        r_o3 = subprocess.run(cmd_o3, capture_output=True, text=True)
        if r_o3.returncode != 0:
            raise AssertionError(f"[{name}] GCC -O3 failed:\n{r_o3.stderr}\n{c_code}")

        run_o3 = subprocess.run([str(bin_o3)], capture_output=True, text=True)
        if run_o3.returncode != 0:
            raise AssertionError(
                f"[{name}] runtime failed (rc={run_o3.returncode}):\n{run_o3.stderr}"
            )

        if HAS_UBSAN:
            bin_ub = td_path / f"{name}_ubsan"
            cmd_ub = [
                CC,
                "-std=c11",
                "-O1",
                "-g",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                "-I",
                str(CSRC_DIR),
                str(c_path),
                "-o",
                str(bin_ub),
                *LINK_LIBS,
            ]
            r_ub = subprocess.run(cmd_ub, capture_output=True, text=True)
            if r_ub.returncode != 0:
                raise AssertionError(f"[{name}] UBSan build failed:\n{r_ub.stderr}")
            run_ub = subprocess.run([str(bin_ub)], capture_output=True, text=True)
            if run_ub.returncode != 0:
                raise AssertionError(
                    f"[{name}] UBSan runtime failed:\n{run_ub.stderr}"
                )

        return run_o3.returncode, run_o3.stdout, c_code


def _expect_compile_error(zc_source: str, expected_substr: str, name: str) -> None:
    try:
        rc, _, _, diags = compile_source(
            _ASSERT_PRELUDE + "\n" + zc_source,
            filename=f"{name}.zc",
            strict_syntax=True,
        )
    except ZcError as exc:
        msg = str(exc)
        assert expected_substr in msg, f"[{name}] expected {expected_substr!r}, got {msg!r}"
        return
    assert rc != 0, f"[{name}] expected compile failure, succeeded!"
    msg = "\n".join(d.message for d in diags)
    assert expected_substr in msg, f"[{name}] expected {expected_substr!r}, got {msg!r}"


def test_pipe_operator_e2e() -> None:
    src = """
fn add1(x: i64) -> i64 { x + 1 }
fn mul_add(x: i64, k: i64, b: i64) -> i64 { x * k + b }

fn main() -> i32 {
    res := 5
        |> add1
        |> mul_add(3, 2)
        |> add1
    assert(res == 21)

    // With ?? and expressions on LHS
    opt: ?i64 := none
    v := (opt ?? 10) |> mul_add(2, 5)
    assert(v == 25)
    return 0
}
"""
    _compile_and_run(src, "pipe_op")


def test_guard_stmt_e2e() -> None:
    src = """
fn clamp_pos(x: i64) -> i64 {
    guard x > 0 else {
        return 0
    }
    guard x < 100 else {
        return 100
    }
    return x
}

fn sum_until_neg(arr: const i64[]) -> i64 {
    total := 0
    for i in 0..arr.len {
        guard arr[i] >= 0 else {
            stop
        }
        total += arr[i]
    }
    return total
}

fn main() -> i32 {
    assert(clamp_pos(-5) == 0)
    assert(clamp_pos(42) == 42)
    assert(clamp_pos(500) == 100)
    xs: i64[4] := [10, 20, -1, 99]
    assert(sum_until_neg(xs[0..4]) == 30)
    return 0
}
"""
    _compile_and_run(src, "guard_stmt")


def test_guard_non_diverging_rejected() -> None:
    src = """
fn bad(x: i64) -> i64 {
    guard x > 0 else {
        y := 1
        _ := y
    }
    return x
}
fn main() -> i32 { return 0 }
"""
    _expect_compile_error(src, "must diverge", "guard_non_div")


def test_struct_with_update_e2e() -> None:
    src = """
struct Particle {
    x: i64
    y: i64
    hp: i32
}

fn make_pt() -> Particle {
    return Particle { x: 1, y: 2, hp: 100i32 }
}

fn main() -> i32 {
    p1 := Particle { x: 10, y: 20, hp: 50i32 }
    y := 99
    p2 := p1 with { x: p1.x + 5, y }
    assert(p1.x == 10 and p1.y == 20 and p1.hp == 50i32)
    assert(p2.x == 15 and p2.y == 99 and p2.hp == 50i32)

    p3 := make_pt() with { hp: 80i32 }
    assert(p3.x == 1 and p3.y == 2 and p3.hp == 80i32)
    return 0
}
"""
    _compile_and_run(src, "struct_with")


def test_defer_and_errdefer_e2e() -> None:
    src = """
struct Counter {
    v: i64
}

fn push_digit(acc: &Counter, d: i64) {
    acc.v = acc.v * 10 + d
}

fn scoped_order(acc: &Counter) {
    defer push_digit(acc, 1)
    {
        defer push_digit(acc, 2)
        defer push_digit(acc, 3)
        push_digit(acc, 4)
    }
    push_digit(acc, 5)
}

fn may_fail(fail: bool, log: &Counter) -> i64 ! i32 {
    defer { log.v += 1 }
    errdefer { log.v += 100 }
    if fail {
        return Err(-1i32)
    }
    return Ok(42)
}

fn propagate(fail: bool, log: &Counter) -> i64 ! i32 {
    errdefer { log.v += 1000 }
    v := may_fail(fail, log)?
    return Ok(v + 1)
}

fn main() -> i32 {
    acc := Counter { v: 0 }
    scoped_order(&acc)
    // Inner block: 4, then LIFO defers: 3, 2; then 5; then outer defer: 1 => 43251
    assert(acc.v == 43251)

    log_ok := Counter { v: 0 }
    r_ok := propagate(false, &log_ok)
    ok_flag := switch r_ok {
        Ok(val) => val == 43
        Err(_)  => false
    }
    assert(ok_flag and log_ok.v == 1)

    log_err := Counter { v: 0 }
    r_err := propagate(true, &log_err)
    err_flag := switch r_err {
        Ok(_)  => false
        Err(e) => e == -1i32
    }
    assert(err_flag and log_err.v == 1101)
    return 0
}
"""
    _compile_and_run(src, "defer_errdefer")


def test_defer_return_rejected() -> None:
    src = """
fn bad() -> i32 {
    defer { return 1i32 }
    return 0i32
}
fn main() -> i32 { return bad() }
"""
    _expect_compile_error(src, "not allowed inside `defer`", "defer_ret")


def test_ghost_erased_e2e() -> None:
    src = """
fn compute(n: i64) -> i64 {
    ghost ghost_sentinel := n * 12345 + 777
    ghost {
        ghost_sentinel += 1
    }
    return n + 1
}

fn main() -> i32 {
    assert(compute(10) == 11)
    return 0
}
"""
    _, _, c_code = _compile_and_run(src, "ghost_erased")
    assert "12345" not in c_code, "ghost statement was not erased from C11 output!"
    assert "ghost_sentinel" not in c_code, "ghost variable leaked into C11 output!"


def test_simd_operators_and_broadcast_e2e() -> None:
    src = """
fn main() -> i32 {
    a := i32x4_splat(2i32)
    b := i32x4_splat(3i32)
    c := (a + b) * 4i32 - 5i32
    assert(i32x4_hsum(c) == 60i32)

    x := f32x4_splat(1.5f32)
    y := 2.0f32 * x + 1.0f32
    assert(f32x4_hsum(y) == 16.0f32)

    m := u8x16_splat(0x0Fu8)
    n := (m | 0xF0u8) ^ 0xAAu8
    out_b: u8[16] := [..0u8]
    u8x16_store(out_b[0..16], 0, n & 0xFFu8)
    assert(out_b[0] == 0x55u8 and out_b[15] == 0x55u8)
    return 0
}
"""
    _compile_and_run(src, "simd_ops")


def test_stats_flag_cli() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_stats_") as td:
        p = Path(td) / "sample.zc"
        p.write_text(
            """
fn add1(x: i64) -> i64
    requires(x >= 0)
    ensures(result >= 1)
{
    ghost g := x + 42
    ghost { g += 1 }
    return x + 1
}

fn main() -> i32 {
    _ := add1(5)
    return 0
}
""",
            encoding="utf-8",
        )
        r = subprocess.run(
            [sys.executable, "-B", str(REPO_ROOT / "bin" / "zc"), str(p), "--check-only", "--stats"],
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, f"--stats failed:\n{r.stderr}\n{r.stdout}"
        assert "heap allocs" in r.stdout and "0" in r.stdout
        assert "ghost erased" in r.stdout and ": 2" in r.stdout
        assert "contracts" in r.stdout


def test_swizzle_and_swizzle_xor_e2e() -> None:
    src = """
fn main() -> i32 {
    buf: i32[4] := [10i32, 20i32, 30i32, 40i32]
    v := i32x4_load(buf[0..4], 0)
    // UFCS lane permutation + duplicate broadcast (works for any vector width N)
    r := v.swizzle(3, 1, 2, 0)
    out: i32[4] := [..0i32]
    i32x4_store(out[0..4], 0, r)
    assert(out[0] == 40i32 and out[1] == 20i32 and out[2] == 30i32 and out[3] == 10i32)

    // Free-call form on f32x4 with lane duplication
    fb: f32[4] := [1.0f32, 2.0f32, 3.0f32, 4.0f32]
    fv := f32x4_load(fb[0..4], 0)
    fd := swizzle(fv, 3, 3, 0, 0)
    assert(f32x4_hsum(fd) == 10.0f32)

    // Bijective XOR swizzle (self-inverse when [M, M+B) and [S, S+B) are disjoint)
    for i in 0..64 {
        s := swizzle_xor(i, 3, 3, 0)
        assert(s.swizzle_xor(3, 3, 0) == i)
    }
    return 0
}
"""
    _compile_and_run(src, "swizzle_n")


def test_swizzle_oob_rejected() -> None:
    src = """
fn main() -> i32 {
    v := i32x4_splat(1i32)
    _ := v.swizzle(0, 1, 2, 4)
    return 0
}
"""
    _expect_compile_error(src, "0..4", "swizzle_oob")


def test_explicit_casts_e2e() -> None:
    src = """
fn main() -> i32 {
    // Saturating casts (free + UFCS)
    assert(sat_u8(-10) == 0u8)
    assert(sat_u8(300) == 255u8)
    assert(42.sat_u8() == 42u8)
    assert(sat_i8(-200) == -128i8)
    assert(sat_i8(200) == 127i8)
    assert(sat_u16(-1) == 0u16)
    assert(sat_u16(99999) == 65535u16)

    // Wrapping casts
    assert(wrap_u8(256) == 0u8)
    assert(wrap_u8(261) == 5u8)
    assert((-1).wrap_u8() == 255u8)

    // Fallible try_* casts
    ok_v := switch try_u8(200) {
        Some(v) => v == 200u8
        none => false
    }
    bad_hi := switch 300.try_u8() {
        Some(_) => false
        none => true
    }
    bad_lo := switch try_u8(-1) {
        Some(_) => false
        none => true
    }
    assert(ok_v and bad_hi and bad_lo)
    return 0
}
"""
    _compile_and_run(src, "explicit_casts")


def test_boolean_blindness_warning() -> None:
    src = """
fn open_cfg(a: bool, b: bool) -> i32 {
    if a and !b { return 1i32 }
    return 0i32
}
fn main() -> i32 {
    return open_cfg(true, false)
}
"""
    rc, _, _, diags = compile_source(src, filename="bool_blind.zc", strict_syntax=True)
    assert rc == 0, f"unexpected error: {diags}"
    assert any(d.code == "W2003" for d in diags), f"expected W2003 warning, got {diags}"


def test_raw_string_literals_e2e() -> None:
    src = r"""
fn main() -> i32 {
    p := r"C:\foo\n\t"
    // Raw string preserves every single backslash literally!
    assert(p.len == 10)
    assert(p[0] == 'C' and p[2] == '\\' and p[6] == '\\' and p[7] == 'n' and p[8] == '\\' and p[9] == 't')
    ml := r"line1
line2"
    assert(ml.len == 11 and ml[5] == '\n')
    return 0
}
"""
    _compile_and_run(src, "raw_str")


def test_distinct_unit_structs_rejected() -> None:
    src = """
struct Ms { v: u64 }
struct Ns { v: u64 }
fn wait_ms(d: Ms) -> u64 { return d.v }
fn main() -> i32 {
    t := Ns { v: 100u64 }
    _ := wait_ms(t)
    return 0
}
"""
    _expect_compile_error(src, "Ms", "unit_mismatch")


def main() -> int:
    tests = [
        test_pipe_operator_e2e,
        test_guard_stmt_e2e,
        test_guard_non_diverging_rejected,
        test_struct_with_update_e2e,
        test_defer_and_errdefer_e2e,
        test_defer_return_rejected,
        test_ghost_erased_e2e,
        test_simd_operators_and_broadcast_e2e,
        test_stats_flag_cli,
        test_swizzle_and_swizzle_xor_e2e,
        test_swizzle_oob_rejected,
        test_explicit_casts_e2e,
        test_boolean_blindness_warning,
        test_raw_string_literals_e2e,
        test_distinct_unit_structs_rejected,
    ]
    print(f"Running {len(tests)} anti-OOP / 24-langs tests (CC={CC}, UBSan={HAS_UBSAN})...")
    for t in tests:
        t()
        print(f"  PASS  {t.__name__}")
    print("ALL 24-LANGS MECHANICS TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
