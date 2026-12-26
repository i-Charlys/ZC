"""Tier 1 (Feature Coverage — Happy Paths): Area A1 (Core Types, Generics &
Syntax Ergonomics) and Area A3 (Safe Concurrency, Memory & Arithmetic).

Every test compiles and executes canonical ZC code under `--strict-syntax`
inside an isolated temporary directory.
"""

from __future__ import annotations

from pathlib import Path

from .harness import (
    E2EFailure,
    E2ESession,
    TestCase,
    assert_no_python_traceback,
    assert_run_ok,
    zc_cli,
    zc_compile_and_run,
)


# ---------------------------------------------------------------------------
# Area A1 — Core Types, Generics & Syntax Ergonomics (8 tests)
# ---------------------------------------------------------------------------


def _t1_a1_01_const_generic_slice_and_fixed_array(session: E2ESession) -> None:
    src = """\
struct Box[T] {
    val: T
}

fn sum_boxes(xs: const Box[i64][]) -> i64 {
    acc := 0
    for i in 0..xs.len {
        acc += xs[i].val
    }
    acc
}

fn main() -> i32 {
    fixed: const u8[8] := [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8]
    fsum := 0
    for i in 0..8 {
        fsum += i64(fixed[i])
    }
    cold if fsum != 36 => return 1i32

    boxes := [
        Box[i64] { val: 10 },
        Box[i64] { val: 20 },
        Box[i64] { val: 30 },
    ]
    bsum := sum_boxes(boxes[0..3])
    cold if bsum != 60 => return 2i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F04 const Box[i64][] and const u8[8]")


def _t1_a1_02_explicit_generic_struct_lit_and_const_generic(session: E2ESession) -> None:
    src = """\
struct Box[T] {
    val: T
}

struct FixedBuf[T, const N: usize] {
    data: T[N]
    len: usize
}

fn read_u32_box(b: Box[u32]) -> u32 {
    b.val
}

fn main() -> i32 {
    // Unsuffixed literal `7` MUST adopt `u32` from explicit `Box[u32]`, not default `i64`.
    b := Box[u32] { val: 7 }
    cold if sizeof(Box[u32]) != 4u64 => return 1i32
    cold if read_u32_box(b) != 7u32 => return 2i32

    fb := FixedBuf[u8, 64] {
        data: [5u8; 64],
        len: 64,
    }
    cold if sizeof(FixedBuf[u8, 64]) < 64u64 => return 3i32
    cold if fb.data[0] != 5u8 or fb.data[63] != 5u8 => return 4i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F05 Box[u32] and FixedBuf[u8, 64]")


def _t1_a1_03_c11_keyword_struct_fields(session: E2ESession) -> None:
    src = """\
struct Kw {
    default: i32
    register: i32
    volatile: u8
    restrict: u64
}

fn sum_kw(k: Kw) -> u64 {
    u64(k.default) + u64(k.register) + u64(k.volatile) + k.restrict
}

fn main() -> i32 {
    k := Kw {
        default: 10i32,
        register: 20i32,
        volatile: 5u8,
        restrict: 100u64,
    }
    cold if sum_kw(k) != 135u64 => return 1i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F07 C11 keyword struct fields execute")


def _t1_a1_04_isize_usize_types_and_suffixes(session: E2ESession) -> None:
    src = """\
fn step_offset(base: isize, delta: isize) -> isize {
    base + delta
}

fn main() -> i32 {
    cold if sizeof(isize) != sizeof(usize) => return 1i32
    a: isize := -42isize
    b := 100isize
    c := step_offset(a, b)
    cold if c != 58isize => return 2i32

    u: usize := 1usize + 7usize
    cold if u != 8usize => return 3i32
    cold if isize(u) != 8isize => return 4i32
    cold if usize(c) != 58usize => return 5i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F11 isize/usize types and suffixes")


def _t1_a1_05_generic_impl_blocks(session: E2ESession) -> None:
    src = """\
struct Box[T] {
    val: T
}

impl[T] Box[T] {
    fn new(v: T) -> Box[T] {
        Box[T] { val: v }
    }

    fn get(self) -> T {
        self.val
    }

    fn set(&self, v: T) {
        self.val = v
    }
}

struct Pair[A, B] {
    first_val: A
    second_val: B
}

impl[A, B] Pair[A, B] {
    fn first(self) -> A {
        self.first_val
    }

    fn second(self) -> B {
        self.second_val
    }
}

fn main() -> i32 {
    b1 := Box[i64].new(10)
    b1.set(42)
    cold if b1.get() != 42 => return 1i32

    b2 := Box[u32].new(9u32)
    cold if b2.get() != 9u32 => return 2i32

    p1 := Pair[i64, bool] { first_val: 77, second_val: true }
    p2 := Pair[u32, i64] { first_val: 3u32, second_val: -5 }
    cold if p1.first() != 77 or !p1.second() => return 3i32
    cold if p2.first() != 3u32 or p2.second() != -5 => return 4i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F13 generic impl[T] Box[T] & Pair[A, B]")


def _t1_a1_06_type_grouping_nested_opt_generic_enum(session: E2ESession) -> None:
    src = """\
enum Either[L, R] {
    Left(L)
    Right(R)
}

fn unwrap_nested(x: ??i64) -> i64 {
    switch x {
        Some(inner) => switch inner {
            Some(v) => v
            none => -1
        }
        none => -2
    }
}

fn eval_either(e: Either[i64, u32]) -> i64 {
    switch e {
        Either.Left(l) => l * 2
        Either.Right(r) => i64(r) + 100
    }
}

fn main() -> i32 {
    g: (i64) := 19
    cold if g != 19 => return 1i32

    a: ??i64 := Some(Some(7))
    b: ??i64 := Some(none)
    c: ??i64 := none
    cold if unwrap_nested(a) != 7 => return 2i32
    cold if unwrap_nested(b) != -1 => return 3i32
    cold if unwrap_nested(c) != -2 => return 4i32

    e1: Either[i64, u32] := Either.Left(15)
    e2: Either[i64, u32] := Either.Right(25u32)
    cold if eval_either(e1) != 30 => return 5i32
    cold if eval_either(e2) != 125 => return 6i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F19 (Type), ??i64, generic enum Either[L, R]")


def _t1_a1_07_type_alias_and_generic_vararray_cap(session: E2ESession) -> None:
    src = """\
type Word = u64
type PairOf[T] = (T, T)

fn make_filled[T](val: T) -> T[..8] {
    buf := T[..8]
    buf.push(val)
    buf.push(val)
    buf
}

fn main() -> i32 {
    w: Word := 12345u64
    cold if w != 12345u64 => return 1i32

    pr: PairOf[i64] := (11, 22)
    (x, y) := pr
    cold if x + y != 33 => return 2i32

    va := make_filled[i64](9)
    cold if va.len != 2 => return 3i32
    cold if va[0] + va[1] != 18 => return 4i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F19 type alias & generic T[..cap]")


def _t1_a1_08_struct_shorthand_update_nested_tuple_variadic_ffi(session: E2ESession) -> None:
    helper_c = """\
#include <stdint.h>
void zc_e2e_write_out(int64_t *out, int64_t v) {
    if (out) {
        *out = v * 3;
    }
}
"""
    src = r"""extern "C" {
    fn snprintf(dst: *u8, n: usize, fmt: cstr, ...) -> i32
    fn zc_e2e_write_out(out: *i64, v: i64)
}

struct Point {
    x: i64
    y: i64
    z: i64
}

fn nested_triple() -> (i64, (i64, i64)) {
    (10, (20, 30))
}

fn main() -> i32 {
    x := 4
    y := 5
    z := 6
    p1 := Point { x, y, z }
    p2 := Point { x: 40, ..p1 }
    cold if p2.x != 40 or p2.y != 5 or p2.z != 6 => return 1i32

    (a, (b, c)) := nested_triple()
    cold if a + b + c != 60 => return 2i32

    msg := "it\'s"
    cold if msg.len != 4 or msg[2] != 39u8 => return 3i32

    buf := [0u8; 32]
    n := raw {
        snprintf(as_mut_bytes_ptr(buf), usize(32), c"v=%d", 42i32)
    }
    cold if n != 4i32 or buf[0] != 'v' or buf[1] != '=' or buf[2] != '4' or buf[3] != '2' => return 4i32

    out_val := 0
    zc_e2e_write_out(&out_val, 14)
    cold if out_val != 42 => return 5i32
    0i32
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        helper_path = td_path / "helper.c"
        helper_path.write_text(helper_c, encoding="utf-8")
        cr = zc_compile_and_run(
            session,
            src,
            strict=True,
            opt="O2",
            extra_inputs=(helper_path,),
        )
    assert_run_ok(cr, expected_rc=0, context="F25 shorthand, update, nested tuple, \\', variadic FFI")


# ---------------------------------------------------------------------------
# Area A3 — Safe Concurrency, Memory & Arithmetic Happy Paths (7 tests)
# ---------------------------------------------------------------------------


def _t1_a3_01_par_for_large_local_scratch_tsan_clean(session: E2ESession) -> None:
    # Pure-ZC (ZERO std/io import!) with 512 iterations (> 128 min_par threshold)
    # so GCC --sanitize=tsan exercises genuine multi-thread worker execution.
    src = """\
fn main() -> i32 {
    out := [0u64; 512]
    par for i in 0..512 {
        scratch := [0u8; 4096]
        seed := u8((i * 13 + 7) & 0xFF)
        for k in 0..4096 {
            scratch[k] = seed ^ u8(k & 0xFF)
        }
        acc := 0u64
        for k in 0..4096 {
            acc = acc +% (u64(scratch[k]) * u64((k & 7) + 1))
        }
        out[i] = acc
    }

    // Verify every lane matches serial oracle
    expected_sum := 0u64
    for i in 0..512 {
        seed := u8((i * 13 + 7) & 0xFF)
        acc := 0u64
        for k in 0..4096 {
            acc = acc +% (u64(seed ^ u8(k & 0xFF)) * u64((k & 7) + 1))
        }
        cold if out[i] != acc => return 1i32
        expected_sum = expected_sum +% acc
    }

    par_total := par reduce(+) i in 0..512 {
        i64(out[i])
    }
    cold if u64(par_total) != expected_sum => return 2i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="tsan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F01 par for u8[4096] scratch under TSan")
    if cr.run_res and "WARNING: ThreadSanitizer" in cr.run_res.stderr:
        raise E2EFailure(f"F01 ThreadSanitizer reported a race:\n{cr.run_res.stderr[:1200]}")


def _t1_a3_02_non_escaping_closure_borrowed_slice_ubasan(session: E2ESession) -> None:
    src = """\
fn apply_to(f: fn(i64) -> i64, x: i64) -> i64 {
    f(x)
}

fn main() -> i32 {
    nums := [10, 20, 30, 40]
    s: const i64[] := nums[0..4]
    bias := 5
    read_elem: fn(i64) -> i64 := |idx: i64| -> i64 {
        if idx >= 0 and idx < s.len {
            s[idx] + bias
        } else {
            -1
        }
    }
    v1 := apply_to(read_elem, 2)
    v2 := read_elem(3)
    cold if v1 != 35 or v2 != 45 => return 1i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F02 non-escaping closure over borrowed slice under UBSan+ASan")


def _t1_a3_03_as_bytes_ptr_const_u8_ffi_readonly(session: E2ESession) -> None:
    helper_c = """\
#include <stdint.h>
int64_t zc_e2e_ro_byte_sum(const uint8_t *p, int64_t n) {
    int64_t s = 0;
    for (int64_t i = 0; i < n; ++i) {
        s += (int64_t)p[i];
    }
    return s;
}
"""
    src = """\
import "std/io"

extern "C" {
    fn zc_e2e_ro_byte_sum(p: const *u8, n: i64) -> i64
}

fn sum_ro(s: const u8[]) -> i64 {
    zc_e2e_ro_byte_sum(as_bytes_ptr(s), s.len)
}

fn main() -> i32 {
    s: const u8[] := "ABC"
    total := sum_ro(s)
    cold if total != 198 => return 1i32
    _ := stdout_write("ok")
    0i32
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        helper_path = td_path / "ro_helper.c"
        helper_path.write_text(helper_c, encoding="utf-8")
        cr = zc_compile_and_run(
            session,
            src,
            strict=True,
            opt="O2",
            extra_inputs=(helper_path,),
        )
    assert_run_ok(cr, expected_rc=0, context="F03 as_bytes_ptr(const u8[]) -> const *u8 FFI")
    assert cr.run_res is not None
    if cr.run_res.stdout != "ok":
        raise E2EFailure(f"Expected stdout 'ok', got {cr.run_res.stdout!r}")


def _t1_a3_04_closure_ref_capture_and_keyword_locals(session: E2ESession) -> None:
    src = """\
struct Counter {
    value: i64
}

fn main() -> i32 {
    ctr := Counter { value: 10 }
    default := 3
    register := 7
    bump: fn(i64) -> i64 := |step: i64| -> i64 {
        ctr.value += step + default + register
        ctr.value
    }
    r1 := bump(5)
    r2 := bump(15)
    cold if r1 != 25 or r2 != 50 or ctr.value != 50 => return 1i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F06 closure &Counter capture + C11 keyword locals")


def _t1_a3_05_farkas_proved_safe_div_and_dynamic_arith(session: E2ESession) -> None:
    src = """\
fn safe_div(a: i64, b: i64) -> i64 requires(b > 0) {
    a / b
}

fn dyn_calc(a: i64, b: i64, sh: i64) -> i64 {
    (a / b) + (1 << sh)
}

fn main() -> i32 {
    q := safe_div(100, 4)
    cold if q != 25 => return 1i32
    d := dyn_calc(90, 9, 4)
    cold if d != 26 => return 2i32
    0i32
}
"""
    # 1. Verify Farkas proof passes `zc verify --strict`
    with session.tempdir() as td:
        p = Path(td) / "main.zc"
        p.write_text(src, encoding="utf-8")
        vres = zc_cli(session, ["verify", "--strict", "--strict-syntax", str(p)], cwd=td)
        assert_no_python_traceback(vres, context="F09 zc verify --strict")
        if vres.rc != 0:
            raise E2EFailure(
                f"F09 `zc verify --strict` failed (rc={vres.rc}):\n{vres.stderr[:800]}"
            )
    # 2. Compile & run under UBSan+ASan
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F09 safe division & shift happy path")


def _t1_a3_06_moderate_nesting_parses_and_runs(session: E2ESession) -> None:
    depth = 32
    nested_expr = "(" * depth + "19 + 23" + ")" * depth
    src = f"""\
fn main() -> i32 {{
    v := {nested_expr}
    cold if v != 42 => return 1i32
    0i32
}}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F10 moderate nesting depth=32")


def _t1_a3_07_large_non_main_bss_buffer_repeated_calls(session: E2ESession) -> None:
    src = """\
fn touch_256k(seed: u8) -> u64 {
    buf := [0u8; 262144]
    // Verify clean zero-initialization on entry even across repeated calls
    cold if buf[0] != 0u8 or buf[262143] != 0u8 => return 0u64
    i := 0
    while i < 262144 {
        buf[i] = seed ^ u8((i >> 8) & 0xFF)
        i += 256
    }
    acc := 0u64
    j := 0
    while j < 262144 {
        acc = acc +% (u64(buf[j]) * u64((j >> 8) + 1))
        j += 256
    }
    acc
}

fn main() -> i32 {
    a := touch_256k(0x11u8)
    b := touch_256k(0x22u8)
    c := touch_256k(0x11u8)
    cold if a == 0u64 or b == 0u64 => return 1i32
    cold if a != c or a == b => return 2i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F31 repeated 256 KiB non-main local array calls")


def get_tests() -> list[TestCase]:
    return [
        # Area A1 (8 tests)
        TestCase(
            id="T1_A1_01_const_generic_slice_and_fixed_array",
            tier=1,
            area="A1",
            features=("F04",),
            title="const Box[i64][] generic const slice and const u8[8] fixed array",
            fn=_t1_a1_01_const_generic_slice_and_fixed_array,
        ),
        TestCase(
            id="T1_A1_02_explicit_generic_struct_lit_and_const_generic",
            tier=1,
            area="A1",
            features=("F05",),
            title="Explicit generic struct literal Box[u32] and const-generic FixedBuf[u8, 64]",
            fn=_t1_a1_02_explicit_generic_struct_lit_and_const_generic,
        ),
        TestCase(
            id="T1_A1_03_c11_keyword_struct_fields",
            tier=1,
            area="A1",
            features=("F07",),
            title="Struct with C11 keyword fields (default/register/volatile/restrict) executes",
            fn=_t1_a1_03_c11_keyword_struct_fields,
        ),
        TestCase(
            id="T1_A1_04_isize_usize_types_and_suffixes",
            tier=1,
            area="A1",
            features=("F11",),
            title="isize/usize primitive types, negative isize, and 1isize/1usize suffixes",
            fn=_t1_a1_04_isize_usize_types_and_suffixes,
        ),
        TestCase(
            id="T1_A1_05_generic_impl_blocks",
            tier=1,
            area="A1",
            features=("F13",),
            title="Generic impl[T] Box[T] and impl[A, B] Pair[A, B] monomorphization",
            fn=_t1_a1_05_generic_impl_blocks,
        ),
        TestCase(
            id="T1_A1_06_type_grouping_nested_opt_generic_enum",
            tier=1,
            area="A1",
            features=("F19",),
            title="(Type) grouping, ??i64 nested optional, and generic enum Either[L, R]",
            fn=_t1_a1_06_type_grouping_nested_opt_generic_enum,
        ),
        TestCase(
            id="T1_A1_07_type_alias_and_generic_vararray_cap",
            tier=1,
            area="A1",
            features=("F19",),
            title="type Alias / generic type Alias[T] and generic T[..cap] capacity preservation",
            fn=_t1_a1_07_type_alias_and_generic_vararray_cap,
        ),
        TestCase(
            id="T1_A1_08_struct_shorthand_update_nested_tuple_variadic_ffi",
            tier=1,
            area="A1",
            features=("F25",),
            title="Struct shorthand/update, nested tuple destructuring, \\' escape, variadic FFI & &out",
            fn=_t1_a1_08_struct_shorthand_update_nested_tuple_variadic_ffi,
        ),
        # Area A3 (7 tests)
        TestCase(
            id="T1_A3_01_par_for_large_local_scratch_tsan_clean",
            tier=1,
            area="A3",
            features=("F01",),
            title="Pure-ZC par for with u8[4096] local scratch passes race-free under --sanitize=tsan",
            fn=_t1_a3_01_par_for_large_local_scratch_tsan_clean,
        ),
        TestCase(
            id="T1_A3_02_non_escaping_closure_borrowed_slice_ubasan",
            tier=1,
            area="A3",
            features=("F02",),
            title="Non-escaping closure capturing borrowed slice executes cleanly under UBSan+ASan",
            fn=_t1_a3_02_non_escaping_closure_borrowed_slice_ubasan,
        ),
        TestCase(
            id="T1_A3_03_as_bytes_ptr_const_u8_ffi_readonly",
            tier=1,
            area="A3",
            features=("F03",),
            title="as_bytes_ptr on const u8[] passes to read-only const *u8 extern cleanly",
            fn=_t1_a3_03_as_bytes_ptr_const_u8_ffi_readonly,
        ),
        TestCase(
            id="T1_A3_04_closure_ref_capture_and_keyword_locals",
            tier=1,
            area="A3",
            features=("F06",),
            title="Closure capturing &Counter and C11-keyword locals executes under UBSan+ASan",
            fn=_t1_a3_04_closure_ref_capture_and_keyword_locals,
        ),
        TestCase(
            id="T1_A3_05_farkas_proved_safe_div_and_dynamic_arith",
            tier=1,
            area="A3",
            features=("F09",),
            title="Farkas-proved safe division verifies --strict and dynamic arithmetic runs clean",
            fn=_t1_a3_05_farkas_proved_safe_div_and_dynamic_arith,
        ),
        TestCase(
            id="T1_A3_06_moderate_nesting_parses_and_runs",
            tier=1,
            area="A3",
            features=("F10",),
            title="Moderately nested parenthesized expression (depth 32) compiles and runs",
            fn=_t1_a3_06_moderate_nesting_parses_and_runs,
        ),
        TestCase(
            id="T1_A3_07_large_non_main_bss_buffer_repeated_calls",
            tier=1,
            area="A3",
            features=("F31",),
            title="Repeated calls to non-main function with 256 KiB local array remain isolated & zeroed",
            fn=_t1_a3_07_large_non_main_bss_buffer_repeated_calls,
        ),
    ]
