#!/usr/bin/env python3
"""Table loops that read columns directly and check `arr[row.col]` once.

Also the stale facts those loops, and column invariants, used to rely on: each
"stale_*" program below once read out of bounds or broke an invariant silently.
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-m", "zclang"]

TABLE = """
table T [cap 16] {
    state A {
        t: u32
        k: u32
    }
    state B {
        t: u32
    }
}
"""

SUM = """
fn total(costs: &[u32; 8]) -> u64 {
    acc: u64 := 0
    for u in T.A { acc += costs[u.t] as u64 }
    return acc
}
"""

COSTS = "    costs: [u32; 8] := [7u32; 8]\n"


def main_fn(body: str) -> str:
    return "fn main() -> i64 {\n" + body + "}\n"


def build_and_run(src: str, td: str) -> tuple[str, subprocess.CompletedProcess]:
    path, c_path, exe = Path(td) / "p.zc", Path(td) / "p.c", Path(td) / "p.exe"
    path.write_text(src, encoding="utf-8")
    for extra in (["--emit-c", str(c_path)], ["-o", str(exe)]):
        proc = subprocess.run(ZC + [str(path), *extra], cwd=str(REPO_ROOT), capture_output=True, text=True)
        assert proc.returncode == 0, proc.stderr
    return c_path.read_text(encoding="utf-8"), subprocess.run([str(exe)], capture_output=True, text=True)


def test_direct_stores_keep_values_marks_and_bounds() -> None:
    # Loops that write columns straight to memory: every row and some rows,
    # then a diff taken from those writes has to rebuild the same table.
    src = """
table T [cap 1024] {
    state A {
        t: u32
        k: i64
        seen: i64
    }
}

fn sum() -> i64 {
    acc := 0
    for u in T.A { acc = (acc * 31 + u.k * 3 + u.seen + (u.t as i64)) % 1000003 }
    return acc
}

fn step() {
    for u in T.A {
        u.k += 7
        if u.k % 5 == 0 {
            u.seen += 1
        }
        if u.k > 900 { next }
        u.t = (u.t + 1u32) % 8u32
    }
}

fn main() -> i64 {
    for i in 0..700 {
        _h := T.spawn_A((i % 8) as u32, i, 0)
    }
    before := T.snapshot()
    work := T.fork()
    for _r in 0..3 {
        for u in work.A {
            u.k += 7
            if u.k % 5 == 0 { u.seen += 1 }
        }
    }
    p := work.diff(before)
    step()
    step()
    step()
    after := sum()
    changes := T.diff(before)
    T.restore(before)
    T.apply_patch(changes)
    if sum() != after { return 1 }
    T.restore(before)
    T.apply_patch(p)
    want := 0
    for u in work.A { want = (want * 31 + u.k * 3 + u.seen + (u.t as i64)) % 1000003 }
    if sum() != want { return 2 }
    return 0
}
"""
    with tempfile.TemporaryDirectory() as td:
        c, run = build_and_run(src, td)
    assert run.returncode == 0, (run.returncode, run.stderr)
    assert "zc_tbl_T_store_col_" in c and "zc_table_mark_dirty_range(" in c
    print("[PASS] test_direct_stores_keep_values_marks_and_bounds")


def test_check_is_made_once() -> None:
    src = TABLE + SUM + main_fn(
        COSTS
        + "    _ := T.spawn_A(1u32, 0u32)\n    _ := T.spawn_A(2u32, 0u32)\n"
        + "    return (total(costs)) as i64\n"
    )
    with tempfile.TemporaryDirectory() as td:
        c, run = build_and_run(src, td)
    assert run.returncode == 14, run.stderr
    assert "(uint64_t)zc_tbl_T_ub_0 < UINT64_C(8)" in c
    assert "zc_tbl_T_load_col_0(" in c
    print("[PASS] test_check_is_made_once")


def test_bad_index_still_traps_on_its_row() -> None:
    # Every way a value can reach the column: spawn, row write, fork then patch,
    # move between states and back, restore.
    writers = {
        "spawn": "    _ := T.spawn_A(100u32, 0u32)\n",
        "row": "    _ := T.spawn_A(0u32, 0u32)\n    for u in T.A { u.t = 100u32 }\n",
        "patch": (
            "    _ := T.spawn_A(0u32, 0u32)\n    s := T.snapshot()\n    f := T.fork()\n"
            "    for u in f.A { u.t = 100u32 }\n    T.apply_patch(f.diff(s))\n"
        ),
        "move": "    h := T.spawn_B(100u32)\n    T.move_state(h, B -> A, 0u32)\n",
        "restore": (
            "    _ := T.spawn_A(100u32, 0u32)\n    s := T.snapshot()\n"
            "    for u in T.A { u.t = 0u32 }\n    T.restore(s)\n"
        ),
        "same_loop": (
            "    _ := T.spawn_A(0u32, 0u32)\n"
            "    for u in T.A {\n        u.t = 100u32\n        _ := costs[u.t] + u.k\n    }\n"
        ),
    }
    for name, write in writers.items():
        src = TABLE + SUM + main_fn(COSTS + write + "    return (total(costs) % 100u64) as i64\n")
        with tempfile.TemporaryDirectory() as td:
            _, run = build_and_run(src, td)
        assert "fixed array index OOB (100, 8)" in run.stderr, (name, run.returncode, run.stderr)
    # A loop that leaves before the bad row is a correct program.
    src = TABLE + main_fn(
        COSTS
        + "    _ := T.spawn_A(1u32, 0u32)\n    _ := T.spawn_A(100u32, 1u32)\n"
        + "    for u in T.A {\n        if u.k == 1u32 { return 5 }\n        _ := costs[u.t]\n    }\n"
        + "    return 6\n"
    )
    with tempfile.TemporaryDirectory() as td:
        _, run = build_and_run(src, td)
    assert run.returncode == 5, run.stderr
    print("[PASS] test_bad_index_still_traps_on_its_row")


def test_foreign_code_keeps_the_per_row_check() -> None:
    src = "extern \"C\" {\n    fn zc_some_foreign(x: i64) -> i64\n}\n" + TABLE + SUM + main_fn(
        COSTS + "    _ := T.spawn_A(1u32, 0u32)\n    return (total(costs)) as i64\n"
    )
    with tempfile.TemporaryDirectory() as td:
        c, run = build_and_run(src, td)
    assert run.returncode == 7, run.stderr
    assert "zc_tbl_T_ub_" not in c
    print("[PASS] test_foreign_code_keeps_the_per_row_check")


def test_stale_facts_around_table_loops() -> None:
    programs = {
        "stale_in_loop": "    x: u32 := 1u32\n    if x < 8u32 {\n        for u in T.A {\n            _ := costs[x]\n            x = 100u32\n        }\n    }\n",
        "stale_after_loop": "    x: u32 := 100u32\n    for u in T.B { x = 1u32 }\n    _ := costs[x]\n",
        "stale_in_while": "    i: u32 := 0u32\n    while i < 8u32 {\n        for u in T.A { i += 50u32 }\n        _ := costs[i]\n        i += 1u32\n    }\n",
    }
    for name, body in programs.items():
        src = TABLE + main_fn(
            COSTS + "    _ := T.spawn_A(0u32, 0u32)\n    _ := T.spawn_A(0u32, 0u32)\n" + body + "    return 0\n"
        )
        with tempfile.TemporaryDirectory() as td:
            _, run = build_and_run(src, td)
        assert "fixed array index OOB" in run.stderr, (name, run.returncode, run.stderr)
    print("[PASS] test_stale_facts_around_table_loops")


def test_invariant_guards_do_not_outlive_writes() -> None:
    table = "table V [cap 8] {\n    state A {\n        t: u32 invariant(t < 16u32)\n        k: u32\n        hp: i32 invariant(hp > 0)\n    }\n}\n"
    spawn = "    h := V.spawn_A(0u32, 3u32, 50i32)\n    r := V.A.get(h)\n"
    refused = {
        "stale_local": "    for u in V.A {\n        x: u32 := 1u32\n        if x < 16u32 {\n            x = 90u32\n            u.t = x\n        }\n    }\n",
        "stale_row": "    if r.k < 16u32 {\n        r.k = 90u32\n        r.t = r.k\n    }\n",
        "stale_loop": "    x: u32 := 1u32\n    if x < 16u32 {\n        for u in V.A {\n            u.t = x\n            x = 90u32\n        }\n    }\n",
    }
    accepted = "    for u in V.A {\n        if u.k < 16u32 && u.hp > 10i32 {\n            u.hp = u.hp - 10i32\n            u.t = u.k\n        }\n    }\n"
    nonlinear = "table N [cap 8] {\n    state A {\n        s: u32 invariant(s * s < 100u32)\n    }\n}\nfn put(v: u32) {\n    _ := N.spawn_A(v)\n}\n"
    cases = [(n, table + main_fn(spawn + b + "    return 0\n"), False) for n, b in refused.items()]
    cases.append(("guard_kept", table + main_fn(spawn + accepted + "    return 0\n"), True))
    cases.append(("nonlinear", nonlinear + main_fn("    put(50u32)\n    return 0\n"), False))
    with tempfile.TemporaryDirectory() as td:
        for name, src, ok in cases:
            path = Path(td) / f"{name}.zc"
            path.write_text(src, encoding="utf-8")
            proc = subprocess.run(ZC + ["--check-only", str(path)], cwd=str(REPO_ROOT), capture_output=True, text=True)
            assert (proc.returncode == 0) == ok, (name, proc.stderr)
            assert ok or "E5403" in proc.stderr, (name, proc.stderr)
    print("[PASS] test_invariant_guards_do_not_outlive_writes")


def test_write_inside_an_array_column_is_in_the_diff() -> None:
    src = """
table A [cap 64] { state S { id: u32, path: [u8; 4] } }

fn main() -> i64 {
    _ := A.spawn_S(1u32, [1u8, 2u8, 3u8, 4u8])
    before := A.snapshot()
    for e in A.S { e.path[1] = 9u8 }
    patch := A.diff(before)
    A.restore(before)
    A.apply_patch(patch)
    for e in A.S { return i64(e.path[1]) }
    0
}
"""
    with tempfile.TemporaryDirectory() as td:
        _, run = build_and_run(src, td)
    assert run.returncode == 9, (run.returncode, run.stderr)
    print("[PASS] test_write_inside_an_array_column_is_in_the_diff")


if __name__ == "__main__":
    test_check_is_made_once()
    test_direct_stores_keep_values_marks_and_bounds()
    test_bad_index_still_traps_on_its_row()
    test_foreign_code_keeps_the_per_row_check()
    test_stale_facts_around_table_loops()
    test_invariant_guards_do_not_outlive_writes()
    test_write_inside_an_array_column_is_in_the_diff()
