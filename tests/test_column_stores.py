#!/usr/bin/env python3
"""Table loops that write columns directly: same rows and same diffs as with the setters.

Each program holds two equal tables. The loop over `A` reads and writes the
columns in place. The loop over `B` has the same body plus a branch that is never
taken and snapshots `B`, which keeps it on the per-row setters.
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source  # noqa: E402

# 1000 rows: the last word of dirty marks is partial.
HEAD = """
import "std/io"

table A [cap 1500] {
    state S { id: u32, age: u32, hp: i32, on: bool, tag: u8, speed: f32, path: [u8; 4] }
}
table B [cap 1500] {
    state S { id: u32, age: u32, hp: i32, on: bool, tag: u8, speed: f32, path: [u8; 4] }
}

fn cap_at(h: i32, top: i32) -> i32 { if h > top { top } else { h } }
"""

# `{T}` is the table, `{never}` what keeps B on the setters.
BODIES = """
fn every_{T}() {
    for e in {T}.S {
        {never}
        e.age += 1u32
        e.hp = cap_at(e.hp +% 7, 900)
        e.tag = u8((u32(e.tag) + e.id) % 251u32)
        e.speed = e.speed + 0.5f32
        e.on = !e.on
    }
}

// Few rows written: when diffs are taken, each is marked as it is written.
fn few_{T}() {
    for e in {T}.S {
        {never}
        if e.id % 97u32 == 3u32 {
            e.hp += 1000
            e.path[1] = u8(e.id % 200u32)
        }
    }
}
"""

MAIN = """
fn sum_A() -> u64 {
    s: u64 := 0
    for e in A.S {
        s = s *% 1000003u64 +% u64(e.age) *% 31u64 +% u64(u32(e.hp)) *% 7u64 +% u64(e.tag)
        s = s *% 31u64 +% u64(u32(e.speed)) +% u64(e.path[1]) +% (if e.on { 5u64 } else { 9u64 })
    }
    s
}
fn sum_B() -> u64 {
    s: u64 := 0
    for e in B.S {
        s = s *% 1000003u64 +% u64(e.age) *% 31u64 +% u64(u32(e.hp)) *% 7u64 +% u64(e.tag)
        s = s *% 31u64 +% u64(u32(e.speed)) +% u64(e.path[1]) +% (if e.on { 5u64 } else { 9u64 })
    }
    s
}

fn main() -> i64 {
    for i in 0..1000 {
        _ := A.spawn_S(u32(i), u32(i % 5), (i % 300) as i32, i % 3 == 0, (i % 250) as u8, 1.0f32, [1u8, 2u8, 3u8, 4u8])
        _ := B.spawn_S(u32(i), u32(i % 5), (i % 300) as i32, i % 3 == 0, (i % 250) as u8, 1.0f32, [1u8, 2u8, 3u8, 4u8])
    }
    for round in 0..6 {
        {ROUND}
        print_i64("A", sum_A() as i64)
        print_i64("B", sum_B() as i64)
    }
    0
}
"""

PLAIN_ROUND = """
        every_A()
        every_B()
        few_A()
        few_B()
"""

# A diff taken across the loops, applied to the old rows, must give the new ones.
DIFF_ROUND = """
        before_a := A.snapshot()
        before_b := B.snapshot()
        if round % 2 == 1 {
            every_A()
            every_B()
        }
        few_A()
        few_B()
        after_a := sum_A()
        after_b := sum_B()
        patch_a := A.diff(before_a)
        patch_b := B.diff(before_b)
        A.restore(before_a)
        B.restore(before_b)
        A.apply_patch(patch_a)
        B.apply_patch(patch_b)
        assert(sum_A() == after_a)
        assert(sum_B() == after_b)
"""


def program(round_body: str) -> str:
    never = 'if e.id == 4000000000u32 { _snap := B.snapshot() }'
    return (
        HEAD
        + BODIES.replace("{T}", "A").replace("{never}", "")
        + BODIES.replace("{T}", "B").replace("{never}", never)
        + MAIN.replace("{ROUND}", round_body)
    )


# A loop that calls functions with effects keeps writing its columns in place when
# they cannot move the rows, hold them by situation or clear their dirty marks.
# Here they write the same table, spawn into another and print, while a phase has
# left rows of `U` held by situation.
CALLS = """
import "std/io"

table U [cap 1000] { state S { id: u32, hp: i32, cd: u32, armor: i32 } }
table V [cap 1000] { state S { id: u32, hp: i32, cd: u32, armor: i32 } }
table Log [cap 8000] { state L { who: u32 } }

phase Wear reads(U.S.armor) writes(U.S.armor) { for e in U.S { e.armor = e.armor % 100 } }
phase WearV reads(V.S.armor) writes(V.S.armor) { for e in V.S { e.armor = e.armor % 100 } }

fn hurt_{U}(who: u32) {
    for x in {U}.S {
        if x.id == who { x.hp -= 1 }
    }
}
fn hurt_{V}(who: u32) {
    for x in {V}.S {
        if x.id == who { x.hp -= 1 }
    }
}
fn note(who: u32) {
    _ := Log.spawn_L(who)
    if who == 100u32 { print_i64("note", i64(who)) }
}

fn tick_U() {
    for e in U.S {
        if e.cd == 0u32 {
            hurt_U((e.id +% 1u32) % 200u32)
            note(e.id)
            e.cd = 3u32
        } else {
            e.cd = e.cd - 1u32
        }
        e.armor += e.hp / 10
    }
}
fn tick_V() {
    for e in V.S {
        if e.id == 4000000000u32 { _snap := V.snapshot() }
        if e.cd == 0u32 {
            hurt_V((e.id +% 1u32) % 200u32)
            note(e.id)
            e.cd = 3u32
        } else {
            e.cd = e.cd - 1u32
        }
        e.armor += e.hp / 10
    }
}

fn sum_U() -> u64 {
    s: u64 := 0
    for e in U.S { s = s *% 1000003u64 +% u64(u32(e.hp)) *% 31u64 +% u64(e.cd) *% 7u64 +% u64(u32(e.armor)) }
    s
}
fn sum_V() -> u64 {
    s: u64 := 0
    for e in V.S { s = s *% 1000003u64 +% u64(u32(e.hp)) *% 31u64 +% u64(e.cd) *% 7u64 +% u64(u32(e.armor)) }
    s
}

fn main() -> i64 {
    for i in 0..200 {
        _ := U.spawn_S(u32(i), 500 + (i % 7) as i32, u32(i % 4), 0)
        _ := V.spawn_S(u32(i), 500 + (i % 7) as i32, u32(i % 4), 0)
    }
    for _t in 0..6 {
        run_phases(Wear)
        run_phases(WearV)
        before_u := U.snapshot()
        before_v := V.snapshot()
        tick_U()
        tick_V()
        after := sum_U()
        patch_u := U.diff(before_u)
        patch_v := V.diff(before_v)
        U.restore(before_u)
        V.restore(before_v)
        U.apply_patch(patch_u)
        V.apply_patch(patch_v)
        assert(sum_U() == after)
        print_i64("A", sum_U() as i64)
        print_i64("B", sum_V() as i64)
    }
    0
}
"""

# A function called in the loop writes the column that indexes `costs`: the bound
# read before the loop says nothing about it.
CALL_WIDENS = """
table T [cap 16] { state A { kind: u32 } }

fn widen() {
    for x in T.A { x.kind = 20u32 }
}

fn total(costs: &[u32; 8]) -> u64 {
    acc: u64 := 0
    for e in T.A {
        widen()
        acc += u64(costs[e.kind])
    }
    acc
}

fn main() -> i64 {
    _ := T.spawn_A(1u32)
    costs: [u32; 8] := [7u32; 8]
    total(&costs) as i64
}
"""

# Callees that take the dirty marks away, move rows or run a phase: setters stay.
KEPT = """
table T [cap 300] { state A { hp: i32 } state B { hp: i32 } }

phase Heal reads(T.A.hp) writes(T.A.hp) { for e in T.A { e.hp += 1 } }

fn snap() { _s := T.snapshot() }
fn phase_inside() { run_phases(Heal) }
fn twice() { phase_inside() }

fn a() {
    for e in T.A {
        e.hp += 1
        if e.hp > 1000 { snap() }
    }
}
fn b() {
    for e in T.A {
        e.hp += 1
        if e.hp > 1000 { twice() }
    }
}
fn c() {
    for e in T.A {
        e.hp += 1
        if e.hp > 1000 { T.move_state(e.handle(), A -> B, e.hp) }
    }
}

fn main() -> i64 {
    _ := T.spawn_A(1)
    a()
    b()
    c()
    0
}
"""


# Writes inside a column (an element, a field) reach the memory in place: a diff
# must still see them.
INSIDE = """
import "std/io"
struct P { x: i32, y: i32 }
table A [cap 400] { state S { id: u32, p: P, grid: [[u8; 2]; 2] } }

fn main() -> i64 {
    for i in 0..300 { _ := A.spawn_S(u32(i), P { x: 1, y: 2 }, [[1u8, 2u8], [3u8, 4u8]]) }
    before := A.snapshot()
    for e in A.S {
        if e.id % 97u32 == 3u32 {
            e.p.x = 9
            e.p.y += 1
            e.grid[1][0] = 9u8
        }
    }
    d := A.diff(before)
    A.restore(before)
    A.apply_patch(d)
    s: i64 := 0
    for e in A.S { s += i64(e.p.x) + i64(e.p.y) * 100 + i64(e.grid[1][0]) * 10000 }
    print_i64("s", s)
    0
}
"""


UBSAN = "none" if sys.platform == "win32" else "ubsan"  # MinGW ships no libubsan


def run(src: str, td: Path, tag: str, **kw) -> tuple[str, str]:
    out = td / tag
    rc, c_code, _, _ = compile_source(src, filename=str(td / f"{tag}.zc"), out_bin=str(out), **kw)
    assert rc == 0, f"{tag}: compile failed"
    p = subprocess.run([str(out)], capture_output=True, text=True, timeout=60)
    assert p.returncode == 0, f"{tag}: rc={p.returncode}\n{p.stdout}\n{p.stderr}"
    return p.stdout, c_code


def same_tables(out: str) -> None:
    lines = out.split()
    values = {"A": [], "B": []}
    for who, value in zip(lines[::2], lines[1::2]):
        values[who.rstrip(":=")].append(value)
    assert len(values["A"]) == 6 and values["A"] == values["B"], out


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_stores_") as d:
        td = Path(d)
        for round_body, takes_diffs in ((PLAIN_ROUND, False), (DIFF_ROUND, True)):
            src = program(round_body)
            for tag, kw in (("o3", {"opt": "O3"}), ("ubsan", {"opt": "O1", "sanitize": UBSAN})):
                out, c_code = run(src, td, f"{tag}{int(takes_diffs)}", **kw)
                same_tables(out)
            # A is written in place, B through the setters.
            assert "zc_tbl_A_store_col_2(zc_out_" in c_code
            assert "zc_tbl_B_store_col_2(zc_out_" not in c_code
            # Rows are marked one by one only if a diff will care how many there are.
            assert ("zc_table_mark_dirty(zc_rv_" in c_code) == takes_diffs
            assert "zc_table_mark_dirty_range(zc_coltbl_" in c_code

        # 300 rows of 30201, and 4 of them 60108 more.
        for tag, kw in (("i3", {"opt": "O3"}), ("iubsan", {"opt": "O1", "sanitize": UBSAN})):
            out, _ = run(INSIDE, td, tag, **kw)
            assert out.split()[-1] == "9300732", out

        src = CALLS.replace("{U}", "U").replace("{V}", "V")
        for tag, kw in (("c3", {"opt": "O3"}), ("cubsan", {"opt": "O1", "sanitize": UBSAN})):
            out, c_code = run(src, td, tag, **kw)
            same_tables(" ".join(w for line in out.splitlines() if not line.startswith("note") for w in line.split()))
        assert "zc_tbl_U_store_col_2(zc_out_" in c_code
        assert "zc_tbl_V_store_col_2(zc_out_" not in c_code

        rc, c_code, _, _ = compile_source(CALL_WIDENS, filename=str(td / "w.zc"), out_bin=str(td / "w"), opt="O2")
        assert rc == 0, "widening program: compile failed"
        p = subprocess.run([str(td / "w")], capture_output=True, text=True, timeout=60)
        assert p.returncode != 0 and "index OOB" in p.stderr, f"rc={p.returncode} {p.stderr!r}"

        rc, c_code, _, _ = compile_source(KEPT, filename=str(td / "k.zc"), out_bin=str(td / "k"), opt="O2")
        assert rc == 0, "kept program: compile failed"
        for fn in ("a", "b", "c"):
            body = c_code.split(f"static inline void zc_fn_{fn}(void) {{\n", 2)[-1].split("\n}\n")[0]
            assert "zc_tbl_T_set_col_0(" in body and "_store_col_" not in body, f"{fn}: {body}"

        # The bound that lets `costs[e.kind]` skip its check follows direct writes.
        trap = """
table T [cap 16] { state A { kind: u32 } }

fn widen() {
    for e in T.A { e.kind = e.kind + 20u32 }
}

fn total(costs: &[u32; 8]) -> u64 {
    acc: u64 := 0
    for e in T.A { acc += u64(costs[e.kind]) }
    acc
}

fn main() -> i64 {
    _ := T.spawn_A(1u32)
    costs: [u32; 8] := [7u32; 8]
    widen()
    total(&costs) as i64
}
"""
        rc, c_code, _, _ = compile_source(trap, filename=str(td / "t.zc"), out_bin=str(td / "t"), opt="O2")
        assert rc == 0, "trap program: compile failed"
        assert "zc_tbl_T_store_col_0(zc_out_" in c_code and "zc_tbl_T_ub_0 = v" in c_code
        p = subprocess.run([str(td / "t")], capture_output=True, text=True, timeout=60)
        assert p.returncode != 0 and "index OOB" in p.stderr, f"rc={p.returncode} {p.stderr!r}"
    print("OK column stores: same rows and diffs as the setters, bounds still checked")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
