"""Tier 1 (Feature Coverage — Happy Paths): Area A2 (Control Flow, Pattern
Matching, `defer`, `for x in`, Open Slice Ranges, Modern `switch` & Modules).
"""

from __future__ import annotations

from .harness import (
    E2EFailure,
    E2ESession,
    TestCase,
    assert_run_ok,
    zc_compile_and_run,
)


def _t1_a2_01_switch_const_ident_matching_and_no_w2001(session: E2ESession) -> None:
    src = """\
const CODE_ALPHA: i64 := 7
const CODE_BETA: i64 := 13

fn classify(x: i64) -> i64 {
    switch x {
        CODE_ALPHA => 1
        CODE_BETA => 2
        _ => 0
    }
}

fn main() -> i32 {
    cold if classify(7) != 1 => return 1i32
    cold if classify(13) != 2 => return 2i32
    cold if classify(999) != 0 => return 3i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F08 switch const matching runtime oracle")
    # Also verify zero W2001 unreachable-arm warnings were emitted during compilation
    if cr.diag and isinstance(cr.diag.get("diagnostics"), list):
        w2001 = [d for d in cr.diag["diagnostics"] if d.get("code") == "W2001"]
        if w2001:
            raise E2EFailure(f"F08 unexpected W2001 unreachable-pattern warning: {w2001}")
    if "W2001" in cr.compile_res.stderr:
        raise E2EFailure(f"F08 unexpected W2001 in compiler stderr:\n{cr.compile_res.stderr}")


def _t1_a2_02_module_private_symbol_isolation(session: E2ESession) -> None:
    mod_a = """\
struct State {
    v: i64
}

fn helper() -> i64 {
    s := State { v: 100 }
    s.v + 1
}

pub fn from_a() -> i64 {
    helper()
}
"""
    mod_b = """\
struct State {
    v: i64
}

fn helper() -> i64 {
    s := State { v: 200 }
    s.v + 2
}

pub fn from_b() -> i64 {
    helper()
}
"""
    main_src = """\
import "mod_a.zc"
import "mod_b.zc"

fn main() -> i32 {
    a := from_a()
    b := from_b()
    cold if a != 101 or b != 202 => return 1i32
    0i32
}
"""
    cr = zc_compile_and_run(
        session,
        main_src,
        strict=True,
        extra_files={"mod_a.zc": mod_a, "mod_b.zc": mod_b},
    )
    assert_run_ok(cr, expected_rc=0, context="F12 two imported modules with private helper/State")


def _t1_a2_03_defer_lifo_normal_and_early_return(session: E2ESession) -> None:
    src = """\
struct Trace {
    items: i64[16]
    len: i64
}

fn push_t(t: &Trace, v: i64) {
    t.items[t.len] = v
    t.len += 1
}

fn run_normal(t: &Trace) {
    defer push_t(&t, 1)
    defer {
        push_t(&t, 2)
    }
    push_t(&t, 10)
}

fn run_early_return(t: &Trace, early: bool) -> i64 {
    defer push_t(&t, 100)
    if early {
        defer push_t(&t, 200)
        push_t(&t, 300)
        return 7
    }
    0
}

fn main() -> i32 {
    t := Trace { items: [0; 16], len: 0 }
    run_normal(&t)
    // Expected trace: [10, 2, 1]
    cold if t.len != 3 => return 1i32
    cold if t.items[0] != 10 or t.items[1] != 2 or t.items[2] != 1 => return 2i32

    rc := run_early_return(&t, true)
    cold if rc != 7 => return 3i32
    // Appended: [300, 200, 100] -> total len 6
    cold if t.len != 6 => return 4i32
    cold if t.items[3] != 300 or t.items[4] != 200 or t.items[5] != 100 => return 5i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F16 defer LIFO on normal exit & early return")


def _t1_a2_04_defer_error_prop_and_loop_stop_next(session: E2ESession) -> None:
    src = """\
struct Counter {
    n: i64
    order: i64[16]
    len: i64
}

fn log_event(c: &Counter, tag: i64) {
    c.order[c.len] = tag
    c.len += 1
    c.n += 1
}

fn fail_op() -> i64 ! i32 {
    Err(-1i32)
}

fn prop_with_defer(c: &Counter) -> i64 ! i32 {
    defer log_event(&c, 91)
    defer log_event(&c, 92)
    v := fail_op()?
    Ok(v)
}

fn main() -> i32 {
    c := Counter { n: 0, order: [0; 16], len: 0 }
    res := prop_with_defer(&c)
    is_err := switch res {
        Ok(_) => false
        Err(_) => true
    }
    cold if !is_err => return 1i32
    // Expected LIFO on `?`: [92, 91]
    cold if c.len != 2 or c.order[0] != 92 or c.order[1] != 91 => return 2i32

    for i in 0..5 {
        defer log_event(&c, 10 + i)
        if i == 1 => next
        if i == 2 => stop
    }
    // Loop iterations 0, 1 (next), 2 (stop) each run iteration defer: [10, 11, 12]
    cold if c.len != 5 => return 3i32
    cold if c.order[2] != 10 or c.order[3] != 11 or c.order[4] != 12 => return 4i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F16 defer LIFO on ? and loop stop/next")


def _t1_a2_05_qualified_import_as_alias(session: E2ESession) -> None:
    math_u = """\
pub struct Vec2 {
    pub x: i64
    pub y: i64
}

pub fn dot(a: Vec2, b: Vec2) -> i64 {
    a.x * b.x + a.y * b.y
}
"""
    main_src = """\
import "std/time" as tm
import "std/string"
import "math_u.zc" as mu

fn main() -> i32 {
    t0 := tm.now_ns()
    cold if t0 == 0u64 => return 1i32
    cold if !str_eq(b"zc", b"zc") => return 2i32

    a := mu.Vec2 { x: 3, y: 4 }
    b := mu.Vec2 { x: 5, y: 6 }
    cold if mu.dot(a, b) != 39 => return 3i32
    0i32
}
"""
    cr = zc_compile_and_run(
        session,
        main_src,
        strict=True,
        extra_files={"math_u.zc": math_u},
    )
    assert_run_ok(cr, expected_rc=0, context="F17 import ... as alias alongside bare import")


def _t1_a2_06_for_in_slices_arrays_vararrays(session: E2ESession) -> None:
    src = """\
fn sum_ro(s: const i64[]) -> i64 {
    acc := 0
    for x in s {
        acc += x
    }
    acc
}

fn weighted_rw(s: i64[]) -> i64 {
    acc := 0
    for i, x in s {
        acc += i * 10 + x
    }
    acc
}

fn main() -> i32 {
    arr := [2, 4, 6, 8]
    cold if sum_ro(arr[0..4]) != 20 => return 1i32
    // i*10 + x: (0+2) + (10+4) + (20+6) + (30+8) = 2+14+26+38 = 80
    cold if weighted_rw(arr[0..4]) != 80 => return 2i32

    arr_sum := 0
    for x in arr {
        arr_sum += x
    }
    cold if arr_sum != 20 => return 3i32

    va := i64[..][1, 3, 5]
    va_sum := 0
    for i, v in va {
        va_sum += (i + 1) * v
    }
    // 1*1 + 2*3 + 3*5 = 22
    cold if va_sum != 22 => return 4i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F18 for x in / for i, x in over slices, arrays, VarArray")


def _t1_a2_07_open_slice_ranges(session: E2ESession) -> None:
    src = """\
fn sum_slice(s: const i64[]) -> i64 {
    acc := 0
    for i in 0..s.len {
        acc += s[i]
    }
    acc
}

fn main() -> i32 {
    a := [10, 20, 30, 40, 50]
    tail := a[2..]
    head := a[..3]
    full := a[..]
    cold if tail.len != 3 or sum_slice(tail) != 120 => return 1i32
    cold if head.len != 3 or sum_slice(head) != 60 => return 2i32
    cold if full.len != 5 or sum_slice(full) != 150 => return 3i32

    sub := full[1..]
    cold if sub.len != 4 or sum_slice(sub) != 140 => return 4i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F18 open slice ranges a[lo..], a[..hi], a[..]")


def _t1_a2_08_switch_or_patterns_and_guards(session: E2ESession) -> None:
    src = """\
fn bucket(x: i64) -> i64 {
    switch x {
        1 | 2 | 3 => 10
        n if n > 100 => 20
        n if n > 0 => 30
        _ => 0
    }
}

fn main() -> i32 {
    cold if bucket(1) != 10 or bucket(2) != 10 or bucket(3) != 10 => return 1i32
    cold if bucket(150) != 20 => return 2i32
    cold if bucket(50) != 30 => return 3i32
    cold if bucket(0) != 0 or bucket(-5) != 0 => return 4i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F20 switch OR-patterns and guards")


def _t1_a2_09_switch_flags_and_dot_variant_shorthand(session: E2ESession) -> None:
    src = """\
enum Color: u8 {
    Red = 1u8
    Green = 2u8
    Blue = 3u8
}

flags Perms: u8 {
    Read = 1u8
    Write = 2u8
    Exec = 4u8
}

fn color_code(c: Color) -> i64 {
    switch c {
        .Red => 11
        .Green => 22
        .Blue => 33
    }
}

fn perm_score(p: Perms) -> i64 {
    switch p {
        Perms.Read => 1
        Perms.Write => 2
        Perms.Exec => 4
        _ => 9
    }
}

fn main() -> i32 {
    cold if color_code(Color.Red) != 11 => return 1i32
    cold if color_code(Color.Green) != 22 => return 2i32
    cold if color_code(Color.Blue) != 33 => return 3i32

    cold if perm_score(Perms.Read) != 1 => return 4i32
    cold if perm_score(Perms.Exec) != 4 => return 5i32
    cold if perm_score(Perms.Read | Perms.Write) != 9 => return 6i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F20 switch flags matching and .Variant shorthand")


def _t1_a2_10_while_true_divergence_and_if_result_unwrap(session: E2ESession) -> None:
    src = """\
fn find_multiple(target: i64) -> i64 {
    k := 1
    while true {
        if k * 7 >= target {
            return k * 7
        }
        k += 1
    }
}

fn maybe_div(a: i64, b: i64) -> i64 ! i32 {
    if b == 0 {
        return Err(-1i32)
    }
    Ok(a / b)
}

fn main() -> i32 {
    cold if find_multiple(30) != 35 => return 1i32

    got := 0
    if (v := maybe_div(84, 2)) {
        got = v
    } else {
        return 2i32
    }
    cold if got != 42 => return 3i32

    took_else := false
    if (v2 := maybe_div(10, 0)) {
        return 4i32
    } else {
        took_else = true
    }
    cold if !took_else => return 5i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F20 while true divergence and if (v := res)")


def _t1_a2_11_labeled_loops_stop_next_and_region(session: E2ESession) -> None:
    src = """\
fn main() -> i32 {
    found := 0
    outer: for i in 0..8 {
        for j in 0..8 {
            if j == 2 => next
            region {
                tmp := u32[..8]
                tmp.push(u32(i * 10 + j))
                if i == 3 and j == 5 {
                    found = i64(tmp[0])
                    stop outer
                }
            }
        }
    }
    cold if found != 35 => return 1i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="A2 labeled loops stop/next + region cleanup")


def _t1_a2_12_inclusive_u8_range_overflow_safe(session: E2ESession) -> None:
    src = """\
fn main() -> i32 {
    total := 0
    for i in 0..=255 {
        total += i
    }
    // Sum of 0..=255 = 255 * 256 / 2 = 32640
    cold if total != 32640 => return 1i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="A2 inclusive 0..=255 range loop")


def get_tests() -> list[TestCase]:
    return [
        TestCase(
            id="T1_A2_01_switch_const_ident_matching_and_no_w2001",
            tier=1,
            area="A2",
            features=("F08",),
            title="switch matches top-level const identifiers without catch-all binding or W2001",
            fn=_t1_a2_01_switch_const_ident_matching_and_no_w2001,
        ),
        TestCase(
            id="T1_A2_02_module_private_symbol_isolation",
            tier=1,
            area="A2",
            features=("F12",),
            title="Two imported modules defining private helper() and State coexist without E2004",
            fn=_t1_a2_02_module_private_symbol_isolation,
        ),
        TestCase(
            id="T1_A2_03_defer_lifo_normal_and_early_return",
            tier=1,
            area="A2",
            features=("F16",),
            title="defer stmt and defer { ... } execute LIFO on normal exit and early return",
            fn=_t1_a2_03_defer_lifo_normal_and_early_return,
        ),
        TestCase(
            id="T1_A2_04_defer_error_prop_and_loop_stop_next",
            tier=1,
            area="A2",
            features=("F16",),
            title="defer executes LIFO on ? error propagation and loop stop/next",
            fn=_t1_a2_04_defer_error_prop_and_loop_stop_next,
        ),
        TestCase(
            id="T1_A2_05_qualified_import_as_alias",
            tier=1,
            area="A2",
            features=("F17",),
            title="Qualified `import ... as alias` coexists cleanly with bare imports",
            fn=_t1_a2_05_qualified_import_as_alias,
        ),
        TestCase(
            id="T1_A2_06_for_in_slices_arrays_vararrays",
            tier=1,
            area="A2",
            features=("F18",),
            title="`for x in s` and `for i, x in s` over slices, fixed arrays, and VarArray",
            fn=_t1_a2_06_for_in_slices_arrays_vararrays,
        ),
        TestCase(
            id="T1_A2_07_open_slice_ranges",
            tier=1,
            area="A2",
            features=("F18",),
            title="Open slice shorthands a[lo..], a[..hi], and a[..]",
            fn=_t1_a2_07_open_slice_ranges,
        ),
        TestCase(
            id="T1_A2_08_switch_or_patterns_and_guards",
            tier=1,
            area="A2",
            features=("F20",),
            title="switch OR-patterns (1 | 2 | 3) and guarded arms (n if n > 0)",
            fn=_t1_a2_08_switch_or_patterns_and_guards,
        ),
        TestCase(
            id="T1_A2_09_switch_flags_and_dot_variant_shorthand",
            tier=1,
            area="A2",
            features=("F20",),
            title="switch over flags and enum .Variant shorthand",
            fn=_t1_a2_09_switch_flags_and_dot_variant_shorthand,
        ),
        TestCase(
            id="T1_A2_10_while_true_divergence_and_if_result_unwrap",
            tier=1,
            area="A2",
            features=("F20",),
            title="while true divergence and `if (v := res)` Result unwrap",
            fn=_t1_a2_10_while_true_divergence_and_if_result_unwrap,
        ),
        TestCase(
            id="T1_A2_11_labeled_loops_stop_next_and_region",
            tier=1,
            area="A2",
            features=("F18", "F20"),
            title="Labeled loops with stop/next and scoped region {} cleanup",
            fn=_t1_a2_11_labeled_loops_stop_next_and_region,
        ),
        TestCase(
            id="T1_A2_12_inclusive_u8_range_overflow_safe",
            tier=1,
            area="A2",
            features=("F18",),
            title="Inclusive range loop 0..=255 computes exact sum without overflow",
            fn=_t1_a2_12_inclusive_u8_range_overflow_safe,
        ),
    ]
