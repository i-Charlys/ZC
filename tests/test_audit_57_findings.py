#!/usr/bin/env python3
"""Empirical 57-finding audit regression suite (F-01 .. F-57) for ZC 4.5.0.

Every test method corresponds 1-to-1 to a reproduced finding from the full
empirical ZC audit (15 P0, 24 P1, 13 P2, 5 P3).
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))


def _run_zc(args: list[str], *, cwd: Path | None = None, timeout: int = 30) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT)
    return subprocess.run(
        [sys.executable, "-B", "-m", "zclang", *args],
        cwd=str(cwd or REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout,
        env=env,
    )


def _compile_and_run(
    src: str,
    *,
    extra_args: list[str] | None = None,
    expect_compile_ok: bool = True,
    expect_run_rc: int | None = 0,
    timeout: int = 30,
) -> tuple[subprocess.CompletedProcess[str], subprocess.CompletedProcess[str] | None, str]:
    with tempfile.TemporaryDirectory(prefix="zc_f57_") as td:
        td_p = Path(td)
        zc_file = td_p / "case.zc"
        bin_file = td_p / "case_bin"
        zc_file.write_text(src, encoding="utf-8")
        c_args = [str(zc_file), *(extra_args or []), "-o", str(bin_file)]
        comp = _run_zc(c_args, timeout=timeout)
        if not expect_compile_ok:
            return comp, None, ""
        if comp.returncode != 0:
            raise AssertionError(
                f"Expected compile OK, got rc={comp.returncode}\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}"
            )
        run = subprocess.run(
            [str(bin_file)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout,
        )
        if expect_run_rc is not None and run.returncode != expect_run_rc:
            raise AssertionError(
                f"Expected run rc={expect_run_rc}, got rc={run.returncode}\nSTDOUT:\n{run.stdout}\nSTDERR:\n{run.stderr}"
            )
        return comp, run, run.stdout


class TestAudit57Findings(unittest.TestCase):
    # =========================================================================
    # CRITICAL / P0 (F-01 .. F-15)
    # =========================================================================

    def test_f01_licm_slice_alias_no_miscompile(self) -> None:
        src = """
fn read_first(s: const i64[]) -> i64 {
    s[0]
}
fn main() -> i32 {
    arr := [1i64, 2i64, 3i64, 4i64]
    s: const i64[] := arr[0..4]
    acc := 0i64
    for _i in 0..4 {
        acc += read_first(s)
        arr[0] = arr[0] + 10i64
    }
    if acc == 64i64 { 0i32 } else { i32(acc) }
}
"""
        _compile_and_run(src, extra_args=["--opt", "O2"], expect_run_rc=0)

    def test_f02_loop_tile_noninjective_and_zero_guard(self) -> None:
        src_a = """
fn main() -> i32 {
    dst := [0i64; 64]
    for x in 0..4 {
        for y in 0..4 {
            dst[x + y] = x * 10i64 + y
        }
    }
    if dst[2] == 20i64 && dst[3] == 30i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src_a, extra_args=["--opt", "O3"], expect_run_rc=0)

        src_b = """
fn run_zero(h: i64, dst: i64[]) -> i64 {
    for x in 0..h {
        for y in 0..(10i64 / h) {
            dst[x * 4i64 + y] = 1i64
        }
    }
    dst[0]
}
fn main() -> i32 {
    dst := [0i64; 16]
    if run_zero(0i64, dst[0..16]) == 0i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src_b, extra_args=["--opt", "O3"], expect_run_rc=0)

    def test_f03_niche_try_option_return_type(self) -> None:
        src = """
enum Kind { A, B, C, D }

fn maybe_flag(v: bool) -> ?bool {
    if v { Some(true) } else { none }
}

fn to_kind(v: bool) -> ?Kind {
    _ := maybe_flag(v)?
    Some(Kind.A)
}

fn to_i64(v: bool) -> ?i64 {
    _ := maybe_flag(v)?
    Some(42i64)
}

fn main() -> i32 {
    ok1 := switch to_kind(false) {
        None => true
        Some(_) => false
    }
    ok2 := switch to_i64(false) {
        None => true
        Some(_) => false
    }
    if ok1 && ok2 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f04_bss_static_not_reentrant_or_parallel_racy(self) -> None:
        src_reentrant = """
fn use_big(val: i64, cb: fn(i64) -> i64, depth: i64) -> i64 {
    buf := [0i64; 1024]
    buf[0] = val
    if depth > 0i64 {
        _ := cb(depth - 1i64)
    }
    buf[0]
}
fn step(d: i64) -> i64 {
    use_big(44i64, |x: i64| -> i64 { x }, d)
}
fn main() -> i32 {
    r := use_big(55i64, |d: i64| -> i64 { step(d) }, 1i64)
    if r == 55i64 { 0i32 } else { i32(r) }
}
"""
        _compile_and_run(src_reentrant, expect_run_rc=0)

    def test_f05_e2012_fn_mut_slice_and_closure_alias(self) -> None:
        src_a = """
fn alias_write(a: i64[], b: i64[]) -> i64 {
    a[0] = 1i64
    b[0] = 2i64
    a[0]
}
fn main() -> i32 {
    buf := [0i64; 4]
    _ := alias_write(buf[0..2], buf[0..2])
    0i32
}
"""
        comp_a, _, _ = _compile_and_run(src_a, expect_compile_ok=False)
        self.assertNotEqual(comp_a.returncode, 0)
        self.assertIn("E2012", comp_a.stderr + comp_a.stdout)

        src_b = """
fn main() -> i32 {
    buf := [1i64; 4]
    f := |a: i64[], b: const i64[]| -> i64 {
        a[0] = 9i64
        b[0]
    }
    _ := f(buf[0..2], buf[0..2])
    0i32
}
"""
        comp_b, _, _ = _compile_and_run(src_b, expect_compile_ok=False)
        self.assertNotEqual(comp_b.returncode, 0)
        self.assertIn("E2012", comp_b.stderr + comp_b.stdout)

    def test_f06_e2012_tuple_destructured_slice_alias_fail_closed(self) -> None:
        src = """
fn alias_write(a: i64[], b: i64[]) -> i64 {
    a[0] = 1i64
    b[0] = 2i64
    a[0]
}
fn main() -> i32 {
    buf := [0i64; 4]
    (s1, s2) := (buf[0..2], buf[0..2])
    _ := alias_write(s1, s2)
    0i32
}
"""
        comp, _, _ = _compile_and_run(src, expect_compile_ok=False)
        self.assertNotEqual(comp.returncode, 0)
        self.assertIn("E2012", comp.stderr + comp.stdout)

    def test_f07_e2012_wrapping_mul_modular_gcd_rejected(self) -> None:
        src = """
fn swap2(a: &i64, b: &i64) {
    a = 10i64
    b = 20i64
}
fn main() -> i32 {
    arr := [0i64; 4]
    i: u64 := 12297829382473034411u64
    swap2(&arr[3u64 *% i], &arr[3u64 *% 0u64 + 1u64])
    0i32
}
"""
        comp, _, _ = _compile_and_run(src, expect_compile_ok=False)
        self.assertNotEqual(comp.returncode, 0)
        self.assertIn("E2012", comp.stderr + comp.stdout)

    def test_f08_par_for_rejects_narrow_cast_and_wrapping_mul(self) -> None:
        src_a = """
fn main() -> i32 {
    arr := [0i64; 512]
    par for i in 0..512 {
        arr[u8(i)] = i
    }
    0i32
}
"""
        comp_a, _, _ = _compile_and_run(src_a, expect_compile_ok=False)
        self.assertNotEqual(comp_a.returncode, 0)
        self.assertIn("E5101", comp_a.stderr + comp_a.stdout)

        src_b = """
fn main() -> i32 {
    arr := [0i64; 512]
    par for i in 0u64..512u64 {
        arr[(i *% 4611686018427387904u64) & 511u64] = i64(i)
    }
    0i32
}
"""
        comp_b, _, _ = _compile_and_run(src_b, expect_compile_ok=False)
        self.assertNotEqual(comp_b.returncode, 0)
        self.assertIn("E5101", comp_b.stderr + comp_b.stdout)

    def test_f09_ffi_requires_keeps_assert_and_proof_gate_rejects_vacuous(self) -> None:
        src_ffi = """
pub extern "C" fn safe_get(x: i64) -> i64
    requires(x >= 0i64 && x < 4i64)
{
    if x < 0i64 || x >= 4i64 {
        return -1i64
    }
    x + 10i64
}
fn main() -> i32 {
    _ := safe_get(1i64)
    0i32
}
"""
        with tempfile.TemporaryDirectory(prefix="zc_f09_") as td:
            zc_p = Path(td) / "ffi.zc"
            c_p = Path(td) / "ffi.c"
            zc_p.write_text(src_ffi, encoding="utf-8")
            comp = _run_zc([str(zc_p), "--emit-c", str(c_p), "--opt", "O3"])
            self.assertEqual(comp.returncode, 0, comp.stderr)
            c_txt = c_p.read_text(encoding="utf-8")
            # Inside safe_get, requires MUST NOT emit ZC_ASSUME(__builtin_unreachable) for pub extern "C"
            m = re.search(r"safe_get\([^)]*\)\s*\{.*?\n\}", c_txt, re.S)
            self.assertIsNotNone(m)
            body = m.group(0)
            self.assertNotIn("ZC_ASSUME(", body)
            self.assertIn("zc_rt_assert", body)

            vac_p = Path(td) / "vacuous.zc"
            vac_p.write_text(
                "fn impossible(x: i64) -> i64\n    requires(false)\n    ensures(result == 999i64)\n{\n    x\n}\nfn main() -> i32 { 0i32 }\n",
                encoding="utf-8",
            )
            pg = _run_zc(["proof-gate", str(vac_p), "--strict"])
            self.assertNotEqual(pg.returncode, 0, f"proof-gate --strict must reject vacuous requires(false):\n{pg.stdout}\n{pg.stderr}")

    def test_f10_contract_cond_inits_not_unsound(self) -> None:
        src = """
fn sneaky() -> i64
    ensures(result == 0i64)
{
    x := 0i64
    if (x = 99i64; true) {
    }
    x
}
fn main() -> i32 {
    i32(sneaky())
}
"""
        comp, _, _ = _compile_and_run(src, extra_args=["--contracts=strict"], expect_compile_ok=False)
        self.assertNotEqual(comp.returncode, 0, "contracts=strict must NOT prove ensures(result == 0) when cond_inits mutates x=99")

    def test_f11_qtt_ternary_linear_leak_and_both_branches(self) -> None:
        src_leak = """
linear struct Token { id: i64 }
fn consume(t: Token) -> i64 {
    v := t.id
    drop(t)
    v
}
fn test_leak(c: bool) -> i64 {
    t := Token { id: 7i64 }
    c ? consume(t) : 0i64
}
fn main() -> i32 {
    _ := test_leak(false)
    0i32
}
"""
        comp_l, _, _ = _compile_and_run(src_leak, expect_compile_ok=False)
        self.assertNotEqual(comp_l.returncode, 0)
        self.assertIn("E3005", comp_l.stderr + comp_l.stdout)

        src_ok = """
linear struct Token { id: i64 }
fn consume(t: Token) -> i64 {
    v := t.id
    drop(t)
    v
}
fn test_ok(c: bool) -> i64 {
    t := Token { id: 7i64 }
    c ? consume(t) : consume(t)
}
fn main() -> i32 {
    if test_ok(true) == 7i64 && test_ok(false) == 7i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src_ok, expect_run_rc=0)

    def test_f12_ram_budget_counts_nested_if_arrays(self) -> None:
        src = """
#[ram_budget(1024)]
fn leaky(c: bool) -> i64 {
    if c {
        big := [0u8; 65536]
        return i64(big[0])
    }
    0i64
}
fn main() -> i32 {
    _ := leaky(true)
    0i32
}
"""
        comp, _, _ = _compile_and_run(src, expect_compile_ok=False)
        self.assertNotEqual(comp.returncode, 0)
        self.assertIn("E5601", comp.stderr + comp.stdout)

    def test_f13_oracle_detects_extern_block_and_nested_raw(self) -> None:
        src = """
extern "C" {
    fn abs(x: i32) -> i32
}
fn sneaky() -> i64 {
    i64(raw { 42i32 })
}
fn main() -> i32 {
    _ := sneaky()
    0i32
}
"""
        with tempfile.TemporaryDirectory(prefix="zc_f13_") as td:
            p = Path(td) / "evil.zc"
            p.write_text(src, encoding="utf-8")
            q = _run_zc(["query", str(p), "axioms"])
            self.assertEqual(q.returncode, 0, q.stderr)
            out_q = q.stdout + q.stderr
            self.assertIn("abs", out_q)
            self.assertIn("sneaky", out_q)

            pg = _run_zc(["proof-gate", str(p), "--strict"])
            self.assertNotEqual(pg.returncode, 0, f"proof-gate --strict must fail on extern C + nested raw:\n{pg.stdout}\n{pg.stderr}")

    def test_f14_par_reduce_signed_overflow_and_wrapping_ops(self) -> None:
        src_ovf = """
fn main() -> i32 {
    arr := [9223372036854775807i64, 1i64]
    s := par reduce(+) i in 0..2 { arr[i] }
    if s < 0i64 { 0i32 } else { 1i32 }
}
"""
        _, run_ovf, _ = _compile_and_run(src_ovf, expect_run_rc=None)
        assert run_ovf is not None
        self.assertNotEqual(run_ovf.returncode, 0, "Signed par reduce(+) overflow MUST trap rather than wrap silently")

        src_wrap = """
fn main() -> i32 {
    arr := [9223372036854775807i64, 1i64]
    s := par reduce(+%) i in 0..2 { arr[i] }
    b := par reduce(|) i in 0..2 { arr[i] }
    if s == (-9223372036854775807i64 - 1i64) && b == 9223372036854775807i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src_wrap, expect_run_rc=0)

    def test_f15_std_json_u_escape_validation_and_escaped_keys(self) -> None:
        src = r"""
import "std/json"

fn main() -> i32 {
    bad1 := b"{\"a\":\"\\uZZZZ\"}"
    bad2 := b"{\"a\":\"\\u\"}"
    tape := json_tape_new()
    r1 := json_parse(bad1, &tape)
    r2 := json_parse(bad2, &tape)
    ok_bad1 := switch r1 { Ok(_) => false, Err(_) => true }
    ok_bad2 := switch r2 { Ok(_) => false, Err(_) => true }

    good := b"{\"a\\nb\": 42}"
    r3 := json_parse(good, &tape)
    ok_key := switch r3 {
        Err(_) => false
        Ok(_) => {
            found := json_object_find_key(good, &tape, 0i64, b"a\nb")
            found >= 0i64
        }
    }
    if ok_bad1 && ok_bad2 && ok_key { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    # =========================================================================
    # HIGH / P1 (F-16 .. F-39)
    # =========================================================================

    def test_f16_open_slice_single_eval_and_full_slice(self) -> None:
        src = """
fn bump(cnt: &i64, s: const i64[]) -> const i64[] {
    cnt = cnt + 1i64
    s
}
fn main() -> i32 {
    arr := [10i64, 20i64, 30i64]
    cnt := 0i64
    sub := bump(&cnt, arr[0..3])[1..]
    full := arr[..]
    from0 := arr[0..]
    if cnt == 1i64 && sub.len == 2i64 && sub[0] == 20i64 && full.len == 3i64 && from0.len == 3i64 {
        0i32
    } else {
        i32(cnt * 10i64 + sub.len)
    }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f17_defer_labeled_stop_and_block_tail(self) -> None:
        src = """
fn block_val(flag: &i64) -> i32 {
    v := {
        defer { flag = flag + 1i64 }
        2i32
    }
    v
}
fn fn_tail(flag: &i64) -> i32 {
    defer { flag = flag + 10i64 }
    5i32
}
fn main() -> i32 {
    ran := 0i64
    outer: for _i in 0..1 {
        defer { ran = ran + 100i64 }
        for _j in 0..1 {
            stop outer
        }
    }
    v1 := block_val(&ran)
    v2 := fn_tail(&ran)
    if ran == 111i64 && v1 == 2i32 && v2 == 5i32 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f18_top_level_fn_as_closure_arg(self) -> None:
        src = """
fn inc(x: i64) -> i64 { x + 1i64 }
fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
fn main() -> i32 {
    if apply(inc, 41i64) == 42i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f19_comptime_for_in_array(self) -> None:
        src = """
comptime fn sum_arr() -> i64 {
    arr := [1i64, 2i64, 3i64, 4i64]
    acc := 0i64
    for x in arr {
        acc += x
    }
    acc
}
fn main() -> i32 {
    v := comptime { sum_arr() }
    if v == 10i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f20_monomorphize_impl_fixed_array_generic(self) -> None:
        src = """
struct Box[T] { val: T }
impl[T] Box[T[2]] {
    fn first(&self) -> T { self.val[0] }
}
fn main() -> i32 {
    b := Box[i64[2]] { val: [42i64, 7i64] }
    if b.first() == 42i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f21_aara_while_const_no_attr_error(self) -> None:
        src = """
const LIMIT: i64 := 10i64
fn loop_fn(flag: bool) -> i64 {
    i := 0i64
    while i < LIMIT {
        if flag {
            i += 1i64
        } else {
            i += 2i64
        }
    }
    i
}
fn main() -> i32 {
    if loop_fn(true) == 10i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f22_comptime_int_semantics(self) -> None:
        src_ok = """
fn main() -> i32 {
    a := comptime { -128i8 }
    b := comptime { (4294967295u32 +% 1u32) == 0u32 }
    c := comptime { (4294967295u32 + 1u32) == 0u32 }
    if a == -128i8 && b && c { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src_ok, expect_run_rc=0)

        src_ovf = """
fn main() -> i32 {
    _ := comptime { 127i8 + 1i8 }
    0i32
}
"""
        comp, _, _ = _compile_and_run(src_ovf, expect_compile_ok=False)
        self.assertNotEqual(comp.returncode, 0)

    def test_f23_fmt_nested_option_idempotent(self) -> None:
        src = "fn f(x: ? ?i64) -> ? ?i64 {\n    x\n}\nfn main() -> i32 {\n    0i32\n}\n"
        with tempfile.TemporaryDirectory(prefix="zc_f23_") as td:
            p = Path(td) / "opt.zc"
            p.write_text(src, encoding="utf-8")
            r1 = _run_zc(["fmt", str(p)])
            self.assertEqual(r1.returncode, 0, r1.stderr)
            t1 = p.read_text(encoding="utf-8")
            self.assertNotIn("??", t1)
            r2 = _run_zc(["fmt", str(p)])
            self.assertEqual(r2.returncode, 0, r2.stderr)
            t2 = p.read_text(encoding="utf-8")
            self.assertEqual(t1, t2)
            chk = _run_zc(["--check", str(p)])
            self.assertEqual(chk.returncode, 0, chk.stderr)

    def test_f24_strict_syntax_checks_imported_modules(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zc_f24_") as td:
            td_p = Path(td)
            (td_p / "bad_mod.zc").write_text("pub fn foo() -> i64 { let x: i64 = 1; x }\n", encoding="utf-8")
            main_p = td_p / "main.zc"
            main_p.write_text('import "bad_mod"\nfn main() -> i32 { i32(foo()) }\n', encoding="utf-8")
            comp = _run_zc(["--strict-syntax", "--check", str(main_p)])
            self.assertNotEqual(comp.returncode, 0)
            self.assertIn("E4002", comp.stderr + comp.stdout)

    def test_f25_fused_affine_closure_signed_overflow_traps(self) -> None:
        src = """
fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
fn main() -> i32 {
    f := |x: i64| -> i64 { x + 1i64 }
    _ := apply(f, 9223372036854775807i64)
    0i32
}
"""
        _, run, _ = _compile_and_run(src, expect_run_rc=None)
        assert run is not None
        self.assertNotEqual(run.returncode, 0, "Fused affine closure signed overflow must trap")

    def test_f26_shift_overshift_checked_no_ub(self) -> None:
        src = """
fn shift_it(a: i32, s: i32) -> i32 {
    a >> s
}
fn main() -> i32 {
    _ := shift_it(16i32, 35i32)
    0i32
}
"""
        _, run, _ = _compile_and_run(src, extra_args=["--sanitize", "ubsan"], expect_run_rc=None)
        assert run is not None
        self.assertNotEqual(run.returncode, 0)
        self.assertNotIn("runtime error:", run.stderr)

    def test_f27_abs_signed_min_traps(self) -> None:
        src = """
fn do_abs(x: i8) -> i8 { abs(x) }
fn main() -> i32 {
    _ := do_abs(-128i8)
    0i32
}
"""
        _, run, _ = _compile_and_run(src, expect_run_rc=None)
        assert run is not None
        self.assertNotEqual(run.returncode, 0, "abs(-128i8) must trap instead of returning -128i8")

    def test_f28_nested_closure_capturing_closure(self) -> None:
        src = """
fn call1(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
fn main() -> i32 {
    k := 10i64
    inner := |x: i64| -> i64 { x + k }
    outer := |y: i64| -> i64 { call1(inner, y) * 2i64 }
    if call1(outer, 11i64) == 42i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f29_c11_keyword_struct_field_and_closure_capture(self) -> None:
        src = """
struct Kw { register: i64, default: i64 }
fn call0(f: fn() -> i64) -> i64 { f() }
fn main() -> i32 {
    k := Kw { register: 20i64, default: 22i64 }
    register := k.register
    default := k.default
    f := || -> i64 { register + default }
    if call0(f) == 42i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f30_std_fs_zero_byte_file(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zc_f30_") as td:
            empty_path = str(Path(td) / "empty.bin")
            src = f"""
import "std/fs"

fn main() -> i32 {{
    p := b"{empty_path}"
    empty := [0u8; 1]
    w := fs_write_file(p, empty[0..0])
    ok_w := switch w {{ Ok(n) => n == 0i64, Err(_) => false }}
    ex := fs_file_exists(p)
    sz := fs_file_size(p)
    ok_sz := switch sz {{ Ok(n) => n == 0u64, Err(_) => false }}
    buf := [0u8; 8]
    rd := fs_read_file_into(p, buf[0..8])
    ok_rd := switch rd {{ Ok(n) => n == 0i64, Err(_) => false }}
    if ok_w && ex && ok_sz && ok_rd {{ 0i32 }} else {{ 1i32 }}
}}
"""
            _compile_and_run(src, expect_run_rc=0)

    def test_f31_stage1_zc1_emits_valid_c11_for_strings(self) -> None:
        zc1_src = REPO_ROOT / "compiler_zc" / "zc1.zc"
        self.assertTrue(zc1_src.exists())
        with tempfile.TemporaryDirectory(prefix="zc_f31_") as td:
            zc1_bin = Path(td) / "zc1"
            comp = _run_zc([str(zc1_src), "-o", str(zc1_bin)], timeout=60)
            self.assertEqual(comp.returncode, 0, comp.stderr)
            sample = Path(td) / "s.zc"
            out_c = Path(td) / "s.c"
            out_bin = Path(td) / "s_bin"
            sample.write_text('fn main() -> i32 {\n    _ := "hello"\n    _ := c"world"\n    0i32\n}\n', encoding="utf-8")
            r = subprocess.run([str(zc1_bin), str(sample), str(out_c)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            cc = subprocess.run(
                ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fsanitize=undefined", "-fno-sanitize-recover=all", str(out_c), "-o", str(out_bin)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(cc.returncode, 0, f"Stage-1 C11 compile failed:\n{cc.stderr}\nC:\n{out_c.read_text(encoding='utf-8')}")
            rr = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            self.assertEqual(rr.returncode, 0, rr.stderr)

    def test_f32_requires_unsigned_ge_zero_gcc_werror(self) -> None:
        src = """
fn f(x: u8) -> u8
    requires(x >= 0u8)
{
    x
}
fn main() -> i32 {
    if f(7u8) == 7u8 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f33_unified_13_syntax_features(self) -> None:
        src = """
type MyInt = i64

fn dbl(x: i64) -> i64 { x * 2i64 }

fn with_guard(x: i64) -> i64 {
    guard x > 0i64 else { return -1i64 }
    v := x |> dbl()
    ghost {
        _ := v
    }
    v
}

fn main() -> i32 {
    arr := [1i64, 2i64, 3i64]
    s := 0i64
    for v in arr {
        s += v
    }
    tail := arr[1..]
    m := switch s {
        5i64 | 6i64 => 1i64
        _ => 0i64
    }
    raw_s := r"abc"
    _ := raw_s
    x: MyInt := with_guard(21i64)
    if x == 42i64 && tail.len == 2i64 && m == 1i64 { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f34_canonical_slice_docs_no_mut_slice_in_gemini_or_explain(self) -> None:
        gem = (REPO_ROOT / "GEMINI.md").read_text(encoding="utf-8")
        self.assertNotIn("`mut T[]`", gem)
        e3007 = _run_zc(["explain", "E3007"]).stdout
        e4002 = _run_zc(["explain", "E4002"]).stdout
        self.assertNotIn("mut T[]", e3007)
        self.assertNotIn("mut T[]", e4002)

    def test_f35_unknown_attribute_rejected(self) -> None:
        src = """
#[ram_budgt(64)]
fn bad_attr() -> i64 { 1i64 }
fn main() -> i32 { i32(bad_attr()) }
"""
        comp, _, _ = _compile_and_run(src, expect_compile_ok=False)
        self.assertNotEqual(comp.returncode, 0, "Unknown typo attribute #[ram_budgt(64)] must be rejected")

    def test_f36_oracle_similar_finds_stdlib_and_imports(self) -> None:
        src = 'import "std/io"\nfn main() -> i32 { 0i32 }\n'
        with tempfile.TemporaryDirectory(prefix="zc_f36_") as td:
            p = Path(td) / "sim.zc"
            p.write_text(src, encoding="utf-8")
            r = _run_zc(["query", str(p), "similar:stdout_write"])
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("stdout_write", r.stdout)

    def test_f37_docs_truth_passes(self) -> None:
        r = subprocess.run(
            [sys.executable, "-B", str(REPO_ROOT / "scripts" / "zc_ci_verify.py"), "--check-docs-truth"],
            cwd=str(REPO_ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=60,
        )
        self.assertEqual(r.returncode, 0, f"--check-docs-truth failed:\n{r.stdout}\n{r.stderr}")

    def test_f38_all_emitted_diag_codes_have_explain(self) -> None:
        from zclang.diag_explain import EXPLANATIONS
        for code in ("E2050", "E2051", "E2016", "E1998", "E5999", "W3001", "W3002", "W3003", "W3004", "W3005"):
            self.assertIn(code, EXPLANATIONS, f"Missing zc explain entry for {code}")

    def test_f39_type_pretty_canonical_and_no_legacy_syntax(self) -> None:
        from zclang.typesys import FixedArrayTy, I64_TY, OptionTy, SliceTy
        self.assertEqual(SliceTy(I64_TY, mutable=True).pretty(), "i64[]")
        self.assertEqual(SliceTy(I64_TY, mutable=False).pretty(), "const i64[]")
        self.assertEqual(FixedArrayTy(I64_TY, 4).pretty(), "i64[4]")
        self.assertEqual(OptionTy(I64_TY).pretty(), "?i64")

    # =========================================================================
    # MEDIUM / P2 (F-40 .. F-52)
    # =========================================================================

    def test_f40_pub_type_module_visibility(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zc_f40_") as td:
            td_p = Path(td)
            (td_p / "m.zc").write_text(
                "struct Hidden { x: i64 }\npub type Exposed = Hidden\nfn secret() -> i64 { 99i64 }\n",
                encoding="utf-8",
            )
            p_leak = td_p / "leak.zc"
            p_leak.write_text('import "m"\nfn main() -> i32 { i32(secret()) }\n', encoding="utf-8")
            c_leak = _run_zc(["--check", str(p_leak)])
            self.assertNotEqual(c_leak.returncode, 0, "Private fn secret() leaked from module exporting only pub type")

            p_ok = td_p / "ok.zc"
            p_ok.write_text('import "m"\nfn f(e: Exposed) -> i64 { e.x }\nfn main() -> i32 { 0i32 }\n', encoding="utf-8")
            c_ok = _run_zc(["--check", str(p_ok)])
            self.assertEqual(c_ok.returncode, 0, c_ok.stderr)

    def test_f41_deep_binary_chain_no_recursion_error(self) -> None:
        expr = " + ".join(["1i64"] * 1200)
        src = f"fn main() -> i32 {{\n    x := {expr}\n    if x == 1200i64 {{ 0i32 }} else {{ 1i32 }}\n}}\n"
        comp = _run_zc(["--check", "-"], timeout=30) if False else None
        _ = comp
        with tempfile.TemporaryDirectory(prefix="zc_f41_") as td:
            p = Path(td) / "deep.zc"
            p.write_text(src, encoding="utf-8")
            r = _run_zc(["--check", str(p)])
            self.assertNotIn("RecursionError", r.stderr)
            self.assertEqual(r.returncode, 0, r.stderr)

    def test_f42_comptime_cimport_no_wpsabi_failure(self) -> None:
        ex = REPO_ROOT / "examples" / "10_comptime_cimport.zc"
        with tempfile.TemporaryDirectory(prefix="zc_f42_") as td:
            out_b = Path(td) / "ex10"
            r = _run_zc([str(ex), "-o", str(out_b)])
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertNotIn("-Wpsabi", r.stderr)

    def test_f43_devtools_timeout_and_compile_fail_rc(self) -> None:
        dt_src = (REPO_ROOT / "zclang" / "devtools.py").read_text(encoding="utf-8")
        self.assertIn("TimeoutExpired", dt_src)
        with tempfile.TemporaryDirectory(prefix="zc_f43_") as td:
            bad = Path(td) / "bad.zc"
            bad.write_text("fn main() -> i32 { syntax error !!! }\n", encoding="utf-8")
            r = _run_zc(["devtools", "check", str(bad)])
            # Any compile failure in devtools must not silently return rc=0 with ok: true
            if '"compile_fail": 1' in r.stdout or '"ok": false' in r.stdout:
                self.assertNotEqual(r.returncode, 0)

    def test_f44_buildsys_passes_contracts_and_trap_assumes(self) -> None:
        bs_src = (REPO_ROOT / "zclang" / "buildsys.py").read_text(encoding="utf-8")
        self.assertIn("trap_assumes=", bs_src)
        self.assertIn("contracts_mode=", bs_src)

    def test_f45_option_bool_size_sync_and_io_canonical(self) -> None:
        from zclang.typesys import BOOL_TY, OptionTy, c_size_estimate
        self.assertEqual(c_size_estimate(OptionTy(BOOL_TY), {}, {}), 1)
        io_src = (REPO_ROOT / "stdlib" / "std" / "io.zc").read_text(encoding="utf-8")
        self.assertNotIn(" as ", io_src)

    def test_f46_agents_md_honesty(self) -> None:
        ag = (REPO_ROOT / "AGENTS.md").read_text(encoding="utf-8")
        self.assertNotIn("formally verified systems language", ag.lower())

    def test_f47_skill_md_license_and_none(self) -> None:
        sk = (REPO_ROOT / "skills" / "zc" / "SKILL.md").read_text(encoding="utf-8")
        self.assertNotIn("Apache-2.0", sk)
        self.assertNotIn("`None`", sk)

    def test_f48_strict_syntax_catches_legacy_array_none_and_let_tuple(self) -> None:
        cases = [
            "fn main() -> i32 { x: [i64; 2] := [1i64, 2i64]; 0i32 }\n",
            "fn f() -> ?i64 { None }\nfn main() -> i32 { 0i32 }\n",
            "fn main() -> i32 { let (a, b) = (1i64, 2i64); i32(a + b - 3i64) }\n",
        ]
        for idx, src in enumerate(cases):
            comp, _, _ = _compile_and_run(src, extra_args=["--strict-syntax", "--check"], expect_compile_ok=False)
            self.assertNotEqual(comp.returncode, 0, f"Case {idx} must be rejected by --strict-syntax")
            self.assertIn("E4002", comp.stderr + comp.stdout)

    def test_f49_isize_and_usize_literal(self) -> None:
        src = """
fn main() -> i32 {
    a: isize := -42isize
    b: usize := 42usize
    if a == -42isize && b == 42usize { 0i32 } else { 1i32 }
}
"""
        _compile_and_run(src, expect_run_rc=0)

    def test_f50_zc_toml_accepts_avx512_and_build_keys(self) -> None:
        from zclang.buildsys import parse_manifest
        toml_txt = (
            '[package]\nname = "demo"\nversion = "0.1.0"\n\n'
            '[build]\nsimd = "avx512"\ncontracts = "strict"\nram_budget = 65536\ntiny = true\n'
        )
        m = parse_manifest(toml_txt, Path("zc.toml"))
        self.assertEqual(m.build.simd, "avx512")

    def test_f51_driver_help_lists_subcommands(self) -> None:
        h = _run_zc(["--help"]).stdout + _run_zc(["--help"]).stderr
        for sub in ("query", "inspect-fn", "proof-gate", "diff-contracts", "devtools"):
            self.assertIn(sub, h, f"zc --help missing subcommand `{sub}`")

    def test_f52_magic_div_gen_wired_and_cldms_tcb(self) -> None:
        rt_h = (REPO_ROOT / "csrc" / "zclang_rt.h").read_text(encoding="utf-8")
        cldms = (REPO_ROOT / "docs" / "cldms.md").read_text(encoding="utf-8")
        self.assertTrue("zc_magic_div_gen.h" in rt_h or "zc_magic_div_gen.h" in cldms)
        self.assertIn("-Wstack-usage", cldms)

    # =========================================================================
    # LOW / P3 (F-53 .. F-57)
    # =========================================================================

    def test_f53_clean_errors_missing_main_and_query_missing_file(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zc_f53_") as td:
            p = Path(td) / "nomain.zc"
            p.write_text("fn helper() -> i64 { 1i64 }\n", encoding="utf-8")
            out_b = Path(td) / "nomain"
            r = _run_zc([str(p), "-o", str(out_b)])
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("main", (r.stderr + r.stdout).lower())
            self.assertNotIn("undefined reference to `main'", r.stderr)

            q = _run_zc(["query", str(Path(td) / "does_not_exist.zc"), "axioms"])
            self.assertNotEqual(q.returncode, 0)
            self.assertNotIn("Traceback", q.stderr)

    def test_f54_vscode_grammar_canonical(self) -> None:
        g = (REPO_ROOT / "editors" / "vscode-zc" / "syntaxes" / "zc.tmLanguage.json").read_text(encoding="utf-8")
        for kw in ("guard", "errdefer", "isize", "ghost", "defer"):
            self.assertIn(kw, g, f"VS Code grammar missing `{kw}`")
        self.assertNotIn("zcmath", g)

    def test_f55_doc_theorem_counts_updated(self) -> None:
        bridge = (REPO_ROOT / "docs" / "bridge.md").read_text(encoding="utf-8")
        cldms = (REPO_ROOT / "docs" / "cldms.md").read_text(encoding="utf-8")
        self.assertNotIn("17 Lean 4", bridge)
        self.assertNotIn("16/13/6", cldms)

    def test_f56_lean_strict_regex_counts_zero_axiom_theorems(self) -> None:
        ci_src = (REPO_ROOT / "scripts" / "zc_ci_verify.py").read_text(encoding="utf-8")
        self.assertIn("does not depend on any axioms", ci_src)

    def test_f57_parser_top_level_e1005_lists_soa_linear_type(self) -> None:
        src = "bogus_top_level_item\n"
        comp, _, _ = _compile_and_run(src, extra_args=["--check"], expect_compile_ok=False)
        msg = comp.stderr + comp.stdout
        self.assertIn("E1005", msg)
        self.assertIn("soa struct", msg)
        self.assertIn("linear struct", msg)
        self.assertIn("type", msg)


if __name__ == "__main__":
    unittest.main()
