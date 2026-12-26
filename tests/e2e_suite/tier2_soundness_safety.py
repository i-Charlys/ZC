"""Tier 2 (Boundary, Corner & Negative Soundness Cases):
- Area A1: Core Types, Generics & Syntax Ergonomics boundaries
- Area A3: Memory Safety, Concurrency, Arithmetic & Resource Soundness
- Area A6: Peak-RAM, Selective Shim `.bss`, Zero-Malloc Trap & Runtime Boundaries
"""

from __future__ import annotations

from pathlib import Path
import re
import shutil

from . import REPO_ROOT
from .harness import (
    E2EFailure,
    E2ESession,
    TestCase,
    assert_any_diag_code,
    assert_diag_code,
    assert_no_python_traceback,
    assert_run_ok,
    measure_elf_bss_bytes,
    run_cmd,
    zc_check,
    zc_compile_and_run,
    zc_emit_c,
)


# ---------------------------------------------------------------------------
# Area A1 — Core Types, Generics & Syntax Ergonomics Boundaries (7 tests)
# ---------------------------------------------------------------------------


def _t2_a1_01_const_fixed_array_mutation_rejected(session: E2ESession) -> None:
    src = """\
fn main() -> i32 {
    a: const u8[4] := [1u8, 2u8, 3u8, 4u8]
    a[0] = 9u8
    0i32
}
"""
    res, parsed = zc_check(session, src, strict=True, diag="json")
    assert_diag_code(res, parsed, "E2001", expected_exit=3, context="F04 mutate const u8[4]")


def _t2_a1_02_generic_struct_literal_wrong_arity_rejected(session: E2ESession) -> None:
    src_arity = """\
struct Box[T] {
    val: T
}

fn main() -> i32 {
    b := Box[i32, i32] { val: 1 }
    cold if b.val != 1 => return 1i32
    0i32
}
"""
    r1, p1 = zc_check(session, src_arity, strict=True, diag="json")
    assert_diag_code(r1, p1, "E2001", expected_exit=3, context="F05 Box[i32, i32] wrong arity")

    src_mismatch = """\
struct Box[T] {
    val: T
}

fn main() -> i32 {
    b := Box[bool] { val: 42 }
    cold if b.val => return 1i32
    0i32
}
"""
    r2, p2 = zc_check(session, src_mismatch, strict=True, diag="json")
    assert_diag_code(r2, p2, "E2001", expected_exit=3, context="F05 Box[bool] { val: 42 } mismatch")


def _t2_a1_03_extern_struct_preserves_c_abi_field_names(session: E2ESession) -> None:
    src = """\
extern struct CAbiRec {
    alpha: i32
    beta: u64
}

struct KwRec {
    default: i32
    register: i32
}

fn main() -> i32 {
    c := CAbiRec { alpha: 7i32, beta: 9u64 }
    k := KwRec { default: 1i32, register: 2i32 }
    cold if c.alpha != 7i32 or c.beta != 9u64 => return 1i32
    cold if k.default + k.register != 3i32 => return 2i32
    0i32
}
"""
    res, c_code = zc_emit_c(session, src, strict=True)
    assert_no_python_traceback(res, context="F07 --emit-c extern struct ABI")
    if res.rc != 0:
        raise E2EFailure(f"F07 --emit-c failed (rc={res.rc}):\n{res.stderr[:800]}")
    # `extern struct CAbiRec` fields MUST remain unmangled (`int32_t alpha;`, `uint64_t beta;`)
    if not re.search(r"\bint32_t\s+alpha\s*;", c_code) or not re.search(r"\buint64_t\s+beta\s*;", c_code):
        raise E2EFailure("F07 `extern struct CAbiRec` did not preserve unmangled C ABI field names in emitted C")
    # Normal `struct KwRec` must NOT emit bare C11 keywords `int32_t default;` or `int32_t register;`
    if re.search(r"\bint32_t\s+(?:default|register)\s*;", c_code):
        raise E2EFailure("F07 normal `struct KwRec` emitted unescaped C11 keyword field names in C11 output")


def _t2_a1_04_isize_usize_invalid_negative_and_suffix_rejected(session: E2ESession) -> None:
    src_neg = """\
fn main() -> i32 {
    u: usize := -1usize
    cold if u == 0usize => return 1i32
    0i32
}
"""
    r1, p1 = zc_check(session, src_neg, strict=True, diag="json")
    assert_any_diag_code(
        r1,
        p1,
        ("E1003", "E1005", "E2001", "E2010"),
        expected_exits=(2, 3),
        context="F11 negative -1usize rejected",
    )

    src_bad_suf = """\
fn main() -> i32 {
    x := 1isize2
    cold if x == 0 => return 1i32
    0i32
}
"""
    r2, p2 = zc_check(session, src_bad_suf, strict=True, diag="json")
    assert_any_diag_code(
        r2,
        p2,
        ("E1001", "E1003", "E1005"),
        expected_exits=(2,),
        context="F11 malformed 1isize2 suffix rejected",
    )


def _t2_a1_05_generic_impl_arity_and_type_mismatch_rejected(session: E2ESession) -> None:
    src_arity = """\
struct Box[T] {
    val: T
}

impl[T, U] Box[T] {
    fn get(self) -> T {
        self.val
    }
}

fn main() -> i32 {
    0i32
}
"""
    r1, p1 = zc_check(session, src_arity, strict=True, diag="json")
    assert_any_diag_code(
        r1,
        p1,
        ("E2001", "E2004"),
        expected_exits=(3,),
        context="F13 unused/wrong type param arity in impl[T, U] Box[T]",
    )

    src_call_mismatch = """\
struct Box[T] {
    val: T
}

impl[T] Box[T] {
    fn set(&self, v: T) {
        self.val = v
    }
}

fn main() -> i32 {
    b := Box[i64] { val: 1 }
    b.set(true)
    0i32
}
"""
    r2, p2 = zc_check(session, src_call_mismatch, strict=True, diag="json")
    assert_diag_code(r2, p2, "E2001", expected_exit=3, context="F13 Box[i64].set(true) type mismatch")


def _t2_a1_06_cyclic_type_alias_and_generic_enum_arity_rejected(session: E2ESession) -> None:
    src_cyc = """\
type A = B
type B = A

fn f(x: A) -> i32 {
    0i32
}

fn main() -> i32 {
    0i32
}
"""
    r1, p1 = zc_check(session, src_cyc, strict=True, diag="json")
    assert_any_diag_code(
        r1,
        p1,
        ("E2001", "E2008", "E2010"),
        expected_exits=(3,),
        context="F19 cyclic type alias A = B; B = A rejected cleanly",
    )

    src_enum_arity = """\
enum Either[L, R] {
    Left(L)
    Right(R)
}

fn bad(e: Either[i64]) -> i32 {
    0i32
}

fn main() -> i32 {
    0i32
}
"""
    r2, p2 = zc_check(session, src_enum_arity, strict=True, diag="json")
    assert_diag_code(r2, p2, "E2001", expected_exit=3, context="F19 generic enum Either[i64] wrong arity")


def _t2_a1_07_cstr_nul_warning_nested_tuple_arity_and_update_mismatch(session: E2ESession) -> None:
    # 1. Embedded NUL in c"..." emits warning (or error)
    src_nul = r"""fn main() -> i32 {
    s := c"ab\x00cd"
    _ := s
    0i32
}
"""
    r_nul, p_nul = zc_check(session, src_nul, strict=True, diag="json")
    assert_no_python_traceback(r_nul, context="F25 embedded NUL in c-string")
    diags_nul = (p_nul or {}).get("diagnostics", [])
    has_nul_diag = any(
        "nul" in str(d.get("message", "")).lower() or "0x00" in str(d.get("message", "")).lower() or "\\0" in str(d.get("message", ""))
        for d in diags_nul
    )
    if not has_nul_diag:
        raise E2EFailure(
            f"F25 embedded NUL in `c\"ab\\x00cd\"` produced no NUL diagnostic (rc={r_nul.rc}):\n{r_nul.stderr[:800]}"
        )

    # 2. Nested tuple arity mismatch
    src_tup = """\
fn main() -> i32 {
    (a, (b, c)) := (1, 2)
    cold if a + b + c != 0 => return 1i32
    0i32
}
"""
    r_tup, p_tup = zc_check(session, src_tup, strict=True, diag="json")
    assert_diag_code(r_tup, p_tup, "E2001", expected_exit=3, context="F25 nested tuple arity mismatch")

    # 3. Struct update with wrong struct type
    src_upd = """\
struct P1 { x: i64, y: i64 }
struct P2 { x: i64, y: i64 }

fn main() -> i32 {
    other := P2 { x: 1, y: 2 }
    p := P1 { x: 10, ..other }
    cold if p.x != 10 => return 1i32
    0i32
}
"""
    r_upd, p_upd = zc_check(session, src_upd, strict=True, diag="json")
    assert_diag_code(r_upd, p_upd, "E2001", expected_exit=3, context="F25 struct update wrong struct type")


# ---------------------------------------------------------------------------
# Area A3 — Memory Safety, Concurrency & Arithmetic Soundness (11 tests)
# ---------------------------------------------------------------------------


def _t2_a3_01_par_for_emit_c_no_static_and_e5101_e5102(session: E2ESession) -> None:
    # (a) --emit-c on par for with u8[8192] local array MUST NOT emit `static` qualifier
    src_par = """\
fn main() -> i32 {
    out := [0u64; 16]
    par for i in 0..16 {
        tmp := [0u8; 8192]
        tmp[0] = u8(i)
        out[i] = u64(tmp[0])
    }
    cold if out[15] != 15u64 => return 1i32
    0i32
}
"""
    res_c, c_code = zc_emit_c(session, src_par, strict=True)
    assert_no_python_traceback(res_c, context="F01 --emit-c par for u8[8192]")
    if res_c.rc != 0:
        raise E2EFailure(f"F01 --emit-c failed (rc={res_c.rc}):\n{res_c.stderr[:800]}")
    # Note: ZC names the array typedef `Zc_ARR_P_u8_8192` so `\b8192\b` would miss `_8192`.
    if re.search(r"\bstatic\b[^;]*(?:8192|zv_tmp\b)", c_code):
        raise E2EFailure(
            "F01 emitted `static` storage for 8192-byte local array inside `par for` worker!"
        )

    # (b) Colliding par for write rejected with E5101 (exit 6)
    src_e5101 = """\
fn main() -> i32 {
    out := [0; 32]
    par for i in 0..16 {
        out[i] = i
        out[i + 1] = i + 1
    }
    0i32
}
"""
    r1, p1 = zc_check(session, src_e5101, strict=True, diag="json")
    assert_diag_code(r1, p1, "E5101", expected_exit=6, context="F01 colliding par for write E5101")

    # (c) Non-associative FP par reduce(*) rejected with E5102 (exit 6)
    src_e5102 = """\
fn main() -> i32 {
    prod := par reduce(*) i in 1..16 {
        f64(i)
    }
    cold if prod < 0.0 => return 1i32
    0i32
}
"""
    r2, p2 = zc_check(session, src_e5102, strict=True, diag="json")
    assert_diag_code(r2, p2, "E5102", expected_exit=6, context="F01 non-associative FP par reduce(*) E5102")


def _t2_a3_02_escaping_closure_borrowed_slice_e3007(session: E2ESession) -> None:
    src = """\
fn make_dangling_closure() -> fn(i64) -> i64 {
    local_arr := [10, 20, 30, 40]
    s: const i64[] := local_arr[0..4]
    clo: fn(i64) -> i64 := |i: i64| -> i64 { s[i] }
    clo
}

fn main() -> i32 {
    f := make_dangling_closure()
    cold if f(0) != 10 => return 1i32
    0i32
}
"""
    res, parsed = zc_check(session, src, strict=True, diag="json")
    assert_diag_code(res, parsed, "E3007", expected_exit=4, context="F02 escaping closure capturing borrowed slice")


def _t2_a3_03_as_bytes_ptr_const_write_rejected_e2001(session: E2ESession) -> None:
    src = """\
fn main() -> i32 {
    raw {
        p := as_bytes_ptr("hello")
        raw_write(p, 65u8)
    }
    0i32
}
"""
    res, parsed = zc_check(session, src, strict=True, diag="json")
    assert_diag_code(res, parsed, "E2001", expected_exit=3, context="F03 raw_write to as_bytes_ptr(const u8[])")


def _t2_a3_04_oversized_closure_env_rejected_at_compile_time(session: E2ESession) -> None:
    src = """\
fn apply(f: fn(i64) -> i64, x: i64) -> i64 {
    f(x)
}

fn main() -> i32 {
    big := [7u8; 4096]
    clo: fn(i64) -> i64 := |k: i64| -> i64 {
        i64(big[k & 4095])
    }
    cold if apply(clo, 3) != 7 => return 1i32
    0i32
}
"""
    res, parsed = zc_check(session, src, strict=True, diag="json")
    assert_no_python_traceback(res, context="F06 oversized closure env compile-time check")
    if res.rc == 0:
        raise E2EFailure(
            "F06 closure capturing 4096-byte array by value (> ZC_CLOSURE_ENV_MAX) was NOT rejected at compile time!"
        )
    if parsed is None or not parsed.get("diagnostics"):
        raise E2EFailure(f"F06 expected structured diagnostic for oversized closure env, got:\n{res.stderr[:800]}")


def _t2_a3_05_static_div_zero_and_shift_oob_rejected(session: E2ESession) -> None:
    src_div0 = """\
const BAD_DIV := 1 / 0

fn main() -> i32 {
    cold if BAD_DIV != 0 => return 1i32
    0i32
}
"""
    r1, p1 = zc_check(session, src_div0, strict=True, diag="json")
    assert_any_diag_code(
        r1,
        p1,
        ("E2010", "E2001"),
        expected_exits=(3,),
        context="F09 static const 1 / 0 rejected",
    )

    src_shl = """\
const BAD_SHL := 1i64 << 64

fn main() -> i32 {
    cold if BAD_SHL != 0 => return 1i32
    0i32
}
"""
    r2, p2 = zc_check(session, src_shl, strict=True, diag="json")
    assert_any_diag_code(
        r2,
        p2,
        ("E2010", "E2001"),
        expected_exits=(3,),
        context="F09 static 1i64 << 64 rejected",
    )


def _t2_a3_06_runtime_arith_ub_defined_under_ubasan(session: E2ESession) -> None:
    # Drive dynamic values from argc (`args_count()`) so GCC cannot constant-fold away the ops.
    src = """\
import "std/env"

fn run_case(mode: i32) -> i64 {
    if mode == 1i32 {
        z := i64(args_count() - 2i32)
        return 100 / z
    }
    if mode == 2i32 {
        mn := -9223372036854775807 - 1
        d := i64(args_count() - 3i32)
        return mn / d
    }
    sh := i64(args_count() + 62i32)
    1 << sh
}

fn main() -> i32 {
    abuf := [0u8; 8]
    _ := arg_copy(1i32, abuf[0..8])
    mode := i32(abuf[0] - '0')
    v := run_case(mode)
    if v == 123456789 { return 9i32 }
    0i32
}
"""
    for mode_arg, label in (("1", "x / 0"), ("2", "INT64_MIN / -1"), ("3", "1i64 << 64")):
        cr = zc_compile_and_run(
            session,
            src,
            strict=True,
            sanitize="ubasan",
            opt="O2",
            run_args=(mode_arg,),
        )
        assert_no_python_traceback(cr.compile_res, context=f"F09 runtime {label} compile")
        if cr.compile_res.rc != 0 or cr.run_res is None:
            raise E2EFailure(
                f"F09 runtime `{label}` failed to compile under --sanitize=ubasan (rc={cr.compile_res.rc}):\n"
                f"{cr.compile_res.stderr[:800]}"
            )
        err = cr.run_res.stderr
        if "runtime error:" in err or "UndefinedBehaviorSanitizer" in err or "AddressSanitizer" in err:
            raise E2EFailure(
                f"F09 runtime `{label}` triggered UBSan/ASan C undefined behavior!\nSTDERR:\n{err[:1000]}"
            )
        if cr.run_res.rc in (-8, 136):
            raise E2EFailure(
                f"F09 runtime `{label}` crashed with hardware SIGFPE (rc={cr.run_res.rc}) instead of safe defined runtime helper!"
            )


def _t2_a3_07_deep_parser_nesting_e1005_no_recursion_error(session: E2ESession) -> None:
    depth = 450
    expr = "(" * depth + "1" + ")" * depth
    src = f"fn main() -> i32 {{\n    v := {expr}\n    i32(v)\n}}\n"
    res, parsed = zc_check(session, src, strict=True, diag="json")
    assert_diag_code(res, parsed, "E1005", expected_exit=2, context="F10 450 nested parens -> E1005")


def _t2_a3_08_huge_10tb_static_array_rejected_at_compile_time(session: E2ESession) -> None:
    src = """\
fn main() -> i32 {
    buf := [0u8; 9999999999999]
    cold if buf[0] != 0u8 => return 1i32
    0i32
}
"""
    res, parsed = zc_check(session, src, strict=True, diag="json")
    assert_no_python_traceback(res, context="F14 10 TB static array")
    if res.rc == 0:
        raise E2EFailure("F14 10 TB static array `[0u8; 9999999999999]` was NOT rejected at compile time!")
    if parsed is None or not parsed.get("diagnostics"):
        raise E2EFailure(
            f"F14 expected structured frontend diagnostic for 10 TB static array (rc={res.rc}):\n{res.stderr[:800]}"
        )


def _t2_a3_09_exclusivity_e2012_and_definite_assign_e2015(session: E2ESession) -> None:
    src_e2012 = """\
fn alias_ref(a: &i64, b: &i64) {
    a = b + 1
}

fn main() -> i32 {
    x := 10
    alias_ref(&x, &x)
    0i32
}
"""
    r1, p1 = zc_check(session, src_e2012, strict=True, diag="json")
    assert_diag_code(r1, p1, "E2012", expected_exit=3, context="A3 Law of Exclusivity E2012")

    src_e2015 = """\
fn main() -> i32 {
    x: i64
    y := x + 1
    i32(y)
}
"""
    r2, p2 = zc_check(session, src_e2015, strict=True, diag="json")
    assert_diag_code(r2, p2, "E2015", expected_exit=3, context="A3 Definite assignment E2015")


def _t2_a3_10_linear_struct_e3001_e3002_and_deterministic_e5301(session: E2ESession) -> None:
    src_e3001 = """\
linear struct Token {
    id: i64
}

fn consume(own t: Token) -> i64 {
    id := t.id
    drop(t)
    id
}

fn main() -> i32 {
    own tok := Token { id: 1 }
    a := consume(tok)
    b := consume(tok)
    i32(a + b)
}
"""
    r1, p1 = zc_check(session, src_e3001, strict=True, diag="json")
    assert_diag_code(r1, p1, "E3001", expected_exit=4, context="A3 linear double-consume E3001")

    src_e3002 = """\
linear struct Token {
    id: i64
}

fn main() -> i32 {
    own tok := Token { id: 1 }
    0i32
}
"""
    r2, p2 = zc_check(session, src_e3002, strict=True, diag="json")
    assert_diag_code(r2, p2, "E3002", expected_exit=4, context="A3 linear unconsumed drop E3002")

    src_e5301 = """\
import "std/time"

#[deterministic]
fn bad_det() -> u64 {
    now_ns()
}

fn main() -> i32 {
    _ := bad_det()
    0i32
}
"""
    r3, p3 = zc_check(session, src_e5301, strict=True, diag="json")
    assert_diag_code(r3, p3, "E5301", expected_exit=6, context="A3 #[deterministic] calling now_ns() E5301")


def _t2_a3_11_static_oob_e2050_ram_budget_e5601_and_strict_contract_e5205(session: E2ESession) -> None:
    src_oob = """\
fn main() -> i32 {
    arr := [10, 20, 30, 40]
    i32(arr[4])
}
"""
    r1, p1 = zc_check(session, src_oob, strict=True, diag="json")
    assert_diag_code(r1, p1, "E2050", expected_exit=3, context="A3 static OOB E2050")

    src_ram = """\
fn main() -> i32 {
    buf := [0u8; 4096]
    i32(buf[0])
}
"""
    r2, p2 = zc_check(session, src_ram, strict=True, diag="json", extra_args=("--ram-budget", "16"))
    assert_diag_code(r2, p2, "E5601", expected_exit=6, context="A3 --ram-budget exceeded E5601")

    # Cubic non-linear postcondition unprovable by linear Farkas & quadratic SOS
    src_e5205 = """\
fn cubic_pos(x: i64, y: i64) -> i64 requires(x * x * x + y * y * y > 0) ensures(result > 0) {
    x * x * x + y * y * y
}

fn main() -> i32 {
    _ := cubic_pos(2, 3)
    0i32
}
"""
    r3, p3 = zc_check(session, src_e5205, strict=True, diag="json", extra_args=("--contracts=strict",))
    assert_diag_code(r3, p3, "E5205", expected_exit=6, context="A3 --contracts=strict unproved cubic E5205")


# ---------------------------------------------------------------------------
# Area A6 — Peak-RAM, Selective Shim & Zero-Malloc Boundaries (6 tests)
# ---------------------------------------------------------------------------


def _t2_a6_01_ai_infer_boundary_groups_ubasan(session: E2ESession) -> None:
    gcc = shutil.which("gcc")
    if not gcc:
        raise E2EFailure("Host `gcc` not found")
    csrc_dir = REPO_ROOT / "csrc"
    harness_c = r"""#include <assert.h>
#include <stdint.h>
#include "zc_ai_infer.h"

int main(void) {
    float src[32];
    for (uint32_t i = 0; i < 32u; ++i) {
        src[i] = (float)i * 0.25f - 3.0f;
    }
    const uint32_t counts[] = {0u, 1u, 15u, 16u, 31u, 32u};
    for (uint32_t c = 0; c < 6u; ++c) {
        uint8_t q[ZC_AI_U4_BYTES_PER_GROUP];
        float sc = -1.0f;
        float zp = -1.0f;
        zc_ai_u4_quantize_group_n(src, counts[c], q, &sc, &zp);
        if (counts[c] == 0u) {
            assert(sc == 0.0f && zp == 0.0f);
        }
    }
    return 0;
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        src_p = td_path / "ai_edge.c"
        exe_p = td_path / "ai_edge"
        src_p.write_text(harness_c, encoding="utf-8")
        r_cc = run_cmd(
            [
                gcc,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                "-fsanitize=undefined,address",
                "-fno-sanitize-recover=all",
                f"-I{csrc_dir}",
                str(src_p),
                "-lm",
                "-o",
                str(exe_p),
            ],
            cwd=td_path,
            env=session.make_env(),
            timeout=60,
        )
        if r_cc.rc != 0:
            raise E2EFailure(
                f"F15 `zc_ai_infer.h` boundary compile under GCC13 -Werror + UBSan/ASan failed (rc={r_cc.rc}):\n"
                f"{r_cc.stderr[:1000]}"
            )
        r_run = run_cmd([str(exe_p)], cwd=td_path, env=session.make_env(), timeout=30)
        if r_run.rc != 0:
            raise E2EFailure(
                f"F15 `zc_ai_infer.h` boundary UBSan/ASan run failed (rc={r_run.rc}):\n{r_run.stderr[:800]}"
            )


def _t2_a6_02_wrap_malloc_negative_selfcheck(session: E2ESession) -> None:
    gcc = shutil.which("gcc")
    if not gcc:
        raise E2EFailure("Host `gcc` not found")
    bad_c = """\
#include <stdlib.h>
int main(void) {
    volatile void *p = malloc(16);
    return p == NULL ? 0 : 0;
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        src_p = td_path / "bad_malloc.c"
        exe_p = td_path / "bad_malloc"
        src_p.write_text(bad_c, encoding="utf-8")
        trap_c = session.ensure_wrap_trap_c()
        rc = run_cmd(
            [
                gcc,
                "-std=c11",
                "-O0",
                str(src_p),
                str(trap_c),
                "-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free",
                "-o",
                str(exe_p),
            ],
            cwd=td_path,
            env=session.make_env(),
            timeout=30,
        )
        if rc.rc != 0:
            raise E2EFailure(f"wrap_malloc negative self-check failed to compile:\n{rc.stderr}")
        rr = run_cmd([str(exe_p)], cwd=td_path, env=session.make_env(), timeout=15)
        if rr.rc == 0:
            raise E2EFailure(
                "CRITICAL: `--wrap=malloc` trap did NOT abort when C code called malloc(16)!"
            )


def _t2_a6_03_shim_backward_compat_without_selective(session: E2ESession) -> None:
    gcc = shutil.which("gcc")
    if not gcc:
        raise E2EFailure("Host `gcc` not found")
    csrc_dir = REPO_ROOT / "csrc"
    with session.tempdir() as td:
        td_path = Path(td)
        out_o = td_path / "shim_full.o"
        rc = run_cmd(
            [
                gcc,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-c",
                f"-I{csrc_dir}",
                str(csrc_dir / "zclang_std_shim.c"),
                "-o",
                str(out_o),
            ],
            cwd=td_path,
            env=session.make_env(),
            timeout=60,
        )
        if rc.rc != 0 or not out_o.exists():
            raise E2EFailure(
                f"F28 backward-compat build of `zclang_std_shim.c` without -DZC_STD_SELECTIVE failed (rc={rc.rc}):\n"
                f"{rc.stderr[:1000]}"
            )


def _t2_a6_04_shim_selective_io_only_bss_le_256(session: E2ESession) -> None:
    gcc = shutil.which("gcc")
    if not gcc:
        raise E2EFailure("Host `gcc` not found")
    csrc_dir = REPO_ROOT / "csrc"
    with session.tempdir() as td:
        td_path = Path(td)
        out_o = td_path / "shim_io.o"
        rc = run_cmd(
            [
                gcc,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-DZC_STD_SELECTIVE",
                "-DZC_STD_NEED_IO",
                "-c",
                f"-I{csrc_dir}",
                str(csrc_dir / "zclang_std_shim.c"),
                "-o",
                str(out_o),
            ],
            cwd=td_path,
            env=session.make_env(),
            timeout=60,
        )
        if rc.rc != 0 or not out_o.exists():
            raise E2EFailure(
                f"F28 selective IO build of `zclang_std_shim.c` failed (rc={rc.rc}):\n{rc.stderr[:1000]}"
            )
        bss = measure_elf_bss_bytes(out_o)
        if bss > 256:
            raise E2EFailure(
                f"F28 `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` shim `.bss` = {bss:,} B > 256 B "
                f"(selective gating failed to exclude heavy static pools!)"
            )


def _t2_a6_05_print_i64_edge_values_and_no_printf(session: E2ESession) -> None:
    gcc = shutil.which("gcc")
    nm = shutil.which("nm")
    if not gcc or not nm:
        raise E2EFailure("Host `gcc` or `nm` not found")
    csrc_dir = REPO_ROOT / "csrc"
    driver_c = r"""#include <stdint.h>
#include <stddef.h>

void zc_std_print_i64(const char *label, int64_t val);

int main(void) {
    zc_std_print_i64(NULL, 123);
    zc_std_print_i64("z", 0);
    zc_std_print_i64("min", INT64_MIN);
    zc_std_print_i64("max", INT64_MAX);
    return 0;
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        shim_o = td_path / "shim_io.o"
        rc_s = run_cmd(
            [
                gcc,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-DZC_STD_SELECTIVE",
                "-DZC_STD_NEED_IO",
                "-c",
                f"-I{csrc_dir}",
                str(csrc_dir / "zclang_std_shim.c"),
                "-o",
                str(shim_o),
            ],
            cwd=td_path,
            env=session.make_env(),
            timeout=60,
        )
        if rc_s.rc != 0:
            raise E2EFailure(f"F27/F28 shim_io.o build failed:\n{rc_s.stderr[:800]}")

        # Verify `printf` is NOT an undefined reference in IO-only shim object!
        r_nm = run_cmd([nm, "-u", str(shim_o)], cwd=td_path, timeout=20)
        if r_nm.rc != 0:
            raise E2EFailure(f"`nm -u` failed: {r_nm.stderr}")
        undef_syms = {ln.split()[-1] for ln in r_nm.stdout.splitlines() if ln.strip()}
        bad_printf = [s for s in undef_syms if s in ("printf", "__printf_chk", "vprintf", "fprintf", "__fprintf_chk")]
        if bad_printf:
            raise E2EFailure(
                f"F27 `ZC_STD_NEED_IO` shim object still references printf family {bad_printf}!"
            )

        drv_p = td_path / "drv.c"
        exe_p = td_path / "drv"
        drv_p.write_text(driver_c, encoding="utf-8")
        trap_c = session.ensure_wrap_trap_c()
        rc_l = run_cmd(
            [
                gcc,
                "-std=c11",
                "-O2",
                str(drv_p),
                str(shim_o),
                str(trap_c),
                "-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free",
                "-o",
                str(exe_p),
            ],
            cwd=td_path,
            env=session.make_env(),
            timeout=30,
        )
        if rc_l.rc != 0:
            raise E2EFailure(f"F27 driver link failed:\n{rc_l.stderr[:800]}")
        rr = run_cmd([str(exe_p)], cwd=td_path, env=session.make_env(), timeout=15)
        if rr.rc != 0:
            raise E2EFailure(f"F27 driver run failed (rc={rr.rc}):\n{rr.stderr}")
        expected = (
            "(null): 123\n"
            "z: 0\n"
            "min: -9223372036854775808\n"
            "max: 9223372036854775807\n"
        )
        if rr.stdout != expected:
            raise E2EFailure(f"F27 edge output mismatch:\nEXPECTED:\n{expected!r}\nGOT:\n{rr.stdout!r}")


def _t2_a6_06_swissmap_tombstone_churn_no_rss_leak(session: E2ESession) -> None:
    src = """\
import "std/vmem"

fn main() -> i32 {
    for round in 0..5 {
        sm := switch smap_open(64u64) {
            Ok(m) => m
            Err(_) => return 1i32
        }
        base := u64(round * 100000)
        for i in 1..=8192 {
            _ := switch smap_put(sm, base + u64(i), u64(i * 5)) {
                Ok(x) => x
                Err(_) => return 2i32
            }
        }
        cold if smap_len(sm) != 8192u64 => return 3i32
        for i in 1..=7500 {
            cold if !smap_del(sm, base + u64(i)) => return 4i32
        }
        cold if smap_len(sm) != 692u64 => return 5i32
        for i in 1..=7500 {
            _ := switch smap_put(sm, base + 50000u64 + u64(i), u64(i * 9)) {
                Ok(x) => x
                Err(_) => return 6i32
            }
        }
        cold if smap_len(sm) != 8192u64 => return 7i32
        v := smap_get(sm, base + 50000u64 + 42u64) ?? 0u64
        cold if v != 378u64 => return 8i32
        smap_close(sm)
    }
    0i32
}
"""
    base_rss = session.get_baseline_noio_rss_kib()
    cr = zc_compile_and_run(
        session,
        src,
        strict=True,
        opt="O3",
        wrap_malloc=True,
        measure_rss=True,
        rss_runs=2,
    )
    assert_run_ok(cr, expected_rc=0, context="F29 SwissMap 5-round tombstone churn")
    assert cr.rss_kib is not None
    # 5 sequential maps of 8,192 entries must NOT accumulate across rounds (< baseline + 1536 KiB)
    if cr.rss_kib > base_rss + 1536:
        raise E2EFailure(
            f"F29 SwissMap 5-round churn leaked memory: median={cr.rss_kib} KiB > baseline({base_rss}) + 1536 KiB"
        )


def get_tests() -> list[TestCase]:
    return [
        # Area A1 (7 tests)
        TestCase(
            id="T2_A1_01_const_fixed_array_mutation_rejected",
            tier=2,
            area="A1",
            features=("F04",),
            title="Mutating element of `const u8[4]` fixed array rejected with E2001",
            fn=_t2_a1_01_const_fixed_array_mutation_rejected,
        ),
        TestCase(
            id="T2_A1_02_generic_struct_literal_wrong_arity_rejected",
            tier=2,
            area="A1",
            features=("F05",),
            title="Generic struct literal wrong arity `Box[i32, i32]` and type mismatch rejected E2001",
            fn=_t2_a1_02_generic_struct_literal_wrong_arity_rejected,
        ),
        TestCase(
            id="T2_A1_03_extern_struct_preserves_c_abi_field_names",
            tier=2,
            area="A1",
            features=("F07",),
            title="`extern struct` preserves C ABI field names in --emit-c while normal struct escapes C11 keywords",
            fn=_t2_a1_03_extern_struct_preserves_c_abi_field_names,
        ),
        TestCase(
            id="T2_A1_04_isize_usize_invalid_negative_and_suffix_rejected",
            tier=2,
            area="A1",
            features=("F11",),
            title="Negative `-1usize` and malformed `1isize2` suffix rejected cleanly",
            fn=_t2_a1_04_isize_usize_invalid_negative_and_suffix_rejected,
        ),
        TestCase(
            id="T2_A1_05_generic_impl_arity_and_type_mismatch_rejected",
            tier=2,
            area="A1",
            features=("F13",),
            title="Generic `impl[T, U] Box[T]` arity error and method argument mismatch rejected E2001",
            fn=_t2_a1_05_generic_impl_arity_and_type_mismatch_rejected,
        ),
        TestCase(
            id="T2_A1_06_cyclic_type_alias_and_generic_enum_arity_rejected",
            tier=2,
            area="A1",
            features=("F19",),
            title="Cyclic `type A = B; type B = A` and `Either[i64]` wrong arity rejected cleanly",
            fn=_t2_a1_06_cyclic_type_alias_and_generic_enum_arity_rejected,
        ),
        TestCase(
            id="T2_A1_07_cstr_nul_warning_nested_tuple_arity_and_update_mismatch",
            tier=2,
            area="A1",
            features=("F25",),
            title="Embedded NUL in c-string warns; nested tuple arity & struct update type mismatch rejected E2001",
            fn=_t2_a1_07_cstr_nul_warning_nested_tuple_arity_and_update_mismatch,
        ),
        # Area A3 (11 tests)
        TestCase(
            id="T2_A3_01_par_for_emit_c_no_static_and_e5101_e5102",
            tier=2,
            area="A3",
            features=("F01",),
            title="par for --emit-c omits static for local array; colliding write E5101; FP reduce(*) E5102",
            fn=_t2_a3_01_par_for_emit_c_no_static_and_e5101_e5102,
        ),
        TestCase(
            id="T2_A3_02_escaping_closure_borrowed_slice_e3007",
            tier=2,
            area="A3",
            features=("F02",),
            title="Returning closure capturing borrowed local slice rejected at compile time with E3007",
            fn=_t2_a3_02_escaping_closure_borrowed_slice_e3007,
        ),
        TestCase(
            id="T2_A3_03_as_bytes_ptr_const_write_rejected_e2001",
            tier=2,
            area="A3",
            features=("F03",),
            title="Writing via as_bytes_ptr on const u8[] rejected at compile time with E2001",
            fn=_t2_a3_03_as_bytes_ptr_const_write_rejected_e2001,
        ),
        TestCase(
            id="T2_A3_04_oversized_closure_env_rejected_at_compile_time",
            tier=2,
            area="A3",
            features=("F06",),
            title="Closure capturing > ZC_CLOSURE_ENV_MAX bytes (u8[4096]) rejected at compile time",
            fn=_t2_a3_04_oversized_closure_env_rejected_at_compile_time,
        ),
        TestCase(
            id="T2_A3_05_static_div_zero_and_shift_oob_rejected",
            tier=2,
            area="A3",
            features=("F09",),
            title="Static `const X := 1 / 0` and `1i64 << 64` rejected at compile time (never swallowed)",
            fn=_t2_a3_05_static_div_zero_and_shift_oob_rejected,
        ),
        TestCase(
            id="T2_A3_06_runtime_arith_ub_defined_under_ubasan",
            tier=2,
            area="A3",
            features=("F09",),
            title="Runtime x/0, INT64_MIN/-1, and 1i64<<64 produce zero UBSan/SIGFPE errors under --sanitize=ubasan",
            fn=_t2_a3_06_runtime_arith_ub_defined_under_ubasan,
        ),
        TestCase(
            id="T2_A3_07_deep_parser_nesting_e1005_no_recursion_error",
            tier=2,
            area="A3",
            features=("F10",),
            title="450 nested parens returns structured E1005 (exit 2) without Python RecursionError",
            fn=_t2_a3_07_deep_parser_nesting_e1005_no_recursion_error,
        ),
        TestCase(
            id="T2_A3_08_huge_10tb_static_array_rejected_at_compile_time",
            tier=2,
            area="A3",
            features=("F14",),
            title="10 TB static array `[0u8; 9999999999999]` rejected cleanly at compile time",
            fn=_t2_a3_08_huge_10tb_static_array_rejected_at_compile_time,
        ),
        TestCase(
            id="T2_A3_09_exclusivity_e2012_and_definite_assign_e2015",
            tier=2,
            area="A3",
            features=("F02", "F03"),
            title="Law of Exclusivity aliasing emits E2012; uninitialized read emits E2015",
            fn=_t2_a3_09_exclusivity_e2012_and_definite_assign_e2015,
        ),
        TestCase(
            id="T2_A3_10_linear_struct_e3001_e3002_and_deterministic_e5301",
            tier=2,
            area="A3",
            features=("F02",),
            title="Linear double-use E3001, unconsumed drop E3002, and #[deterministic] violation E5301",
            fn=_t2_a3_10_linear_struct_e3001_e3002_and_deterministic_e5301,
        ),
        TestCase(
            id="T2_A3_11_static_oob_e2050_ram_budget_e5601_and_strict_contract_e5205",
            tier=2,
            area="A3",
            features=("F22",),
            title="Static OOB E2050, --ram-budget E5601, and --contracts=strict unproved cubic E5205",
            fn=_t2_a3_11_static_oob_e2050_ram_budget_e5601_and_strict_contract_e5205,
        ),
        # Area A6 (6 tests)
        TestCase(
            id="T2_A6_01_ai_infer_boundary_groups_ubasan",
            tier=2,
            area="A6",
            features=("F15",),
            title="zc_ai_infer.h boundary group sizes (0,1,15,16,31,32) pass GCC13 -Werror + UBSan/ASan",
            fn=_t2_a6_01_ai_infer_boundary_groups_ubasan,
        ),
        TestCase(
            id="T2_A6_02_wrap_malloc_negative_selfcheck",
            tier=2,
            area="A6",
            features=("F27", "F28"),
            title="Negative self-check proves --wrap=malloc trap aborts on genuine malloc(16) call",
            fn=_t2_a6_02_wrap_malloc_negative_selfcheck,
        ),
        TestCase(
            id="T2_A6_03_shim_backward_compat_without_selective",
            tier=2,
            area="A6",
            features=("F28",),
            title="csrc/zclang_std_shim.c builds cleanly without -DZC_STD_SELECTIVE (backward compat)",
            fn=_t2_a6_03_shim_backward_compat_without_selective,
        ),
        TestCase(
            id="T2_A6_04_shim_selective_io_only_bss_le_256",
            tier=2,
            area="A6",
            features=("F28",),
            title="csrc/zclang_std_shim.c with -DZC_STD_SELECTIVE -DZC_STD_NEED_IO has .bss <= 256 B",
            fn=_t2_a6_04_shim_selective_io_only_bss_le_256,
        ),
        TestCase(
            id="T2_A6_05_print_i64_edge_values_and_no_printf",
            tier=2,
            area="A6",
            features=("F27",),
            title="zc_std_print_i64 handles NULL/0/INT64_MIN/INT64_MAX with 0 printf refs & 0 malloc",
            fn=_t2_a6_05_print_i64_edge_values_and_no_printf,
        ),
        TestCase(
            id="T2_A6_06_swissmap_tombstone_churn_no_rss_leak",
            tier=2,
            area="A6",
            features=("F29",),
            title="SwissMap 5-round 8192-key tombstone churn preserves exact lengths without RSS leak",
            fn=_t2_a6_06_swissmap_tombstone_churn_no_rss_leak,
        ),
    ]
