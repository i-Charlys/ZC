#!/usr/bin/env python3
"""Comprehensive E2E test suite for ZC 2.0 Relational State-Space, DBSP Views, Effect Phases & First-Class Time."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source, detect_c_compiler, main as zc_main  # noqa: E402
from zclang.errors import ZcError  # noqa: E402
from zclang.formatter import format_source  # noqa: E402


def _compile_and_run_both(zc_src: str, name: str) -> str:
    """Compile and execute `zc_src` under strict GCC/Clang `-O3 -Wpedantic` AND UBSan `-Wpedantic`.

    Returns the emitted C11 source string for structural inspection.
    """
    if "assert(" in zc_src and "fn assert(" not in zc_src:
        zc_src = (
            "extern \"C\" { fn abort() }\n"
            "fn assert(ok: bool) { if !ok { abort() } }\n\n"
            + zc_src.lstrip()
        )
    cc = detect_c_compiler("auto")
    cc_stem = Path(cc).stem.lower()
    assert cc_stem in ("gcc", "clang", "cc", "zig"), f"unexpected host compiler: {cc}"

    with tempfile.TemporaryDirectory(prefix=f"zc20_{name}_") as td:
        td_p = Path(td)
        c_path = td_p / f"{name}.c"
        bin_o3 = td_p / f"{name}_o3"
        bin_ub = td_p / f"{name}_ubsan"

        # 1. Strict -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
        rc, c_code, _, _ = compile_source(
            zc_src,
            filename=f"{name}.zc",
            out_bin=str(bin_o3),
            emit_c_path=str(c_path),
            opt="O3",
            extra_cflags=["-Wpedantic"],
            strict_syntax=True,
        )
        assert rc == 0 and c_code is not None, f"{name}: -O3 compile failed"
        p1 = subprocess.run([str(bin_o3)], capture_output=True, text=True)
        assert p1.returncode == 0, f"{name} (-O3) failed (rc={p1.returncode}):\nstdout={p1.stdout}\nstderr={p1.stderr}"

        # 2. Strict UBSan (-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic)
        rc2, _, _, _ = compile_source(
            zc_src,
            filename=f"{name}.zc",
            out_bin=str(bin_ub),
            opt="O1",
            sanitize="ubsan",
            strict_syntax=True,
        )
        assert rc2 == 0, f"{name}: UBSan compile failed"
        p2 = subprocess.run([str(bin_ub)], capture_output=True, text=True)
        assert p2.returncode == 0, f"{name} (UBSan) failed (rc={p2.returncode}):\nstdout={p2.stdout}\nstderr={p2.stderr}"

        # 3. Formatter idempotence check on every ZC 2.0 E2E program!
        fmt1 = format_source(zc_src, filename=f"{name}.zc")
        fmt2 = format_source(fmt1, filename=f"{name}.zc")
        assert fmt1 == fmt2, f"{name}: formatter is not idempotent!\n--- fmt1 ---\n{fmt1}\n--- fmt2 ---\n{fmt2}"
        # Formatted output must also typecheck cleanly with --strict-syntax!
        rc_fmt, _, _, _ = compile_source(
            fmt1,
            filename=f"{name}_fmt.zc",
            check_only=True,
            strict_syntax=True,
        )
        assert rc_fmt == 0, f"{name}: formatted source failed check_only"

        return c_code


def test_table_states_farkas_and_autolift() -> None:
    src = """
table Entities [cap 64] {
    state Alive {
        pos_x: f32 @spatial(morton)
        pos_y: f32
        vel_x: f32
        vel_y: f32
        team: i64
        hp: i32 invariant(hp > 0)
    }
    state Dead {
        pos_x: f32
        pos_y: f32
        timer: f32
    }
}

fn integrate_x(pos_x: &f32, vel_x: f32, dt: f32) {
    pos_x = pos_x + vel_x * dt
}

fn main() -> i64 {
    h0 := Entities.spawn_Alive(1.0f32, 2.0f32, 4.0f32, 0.0f32, 1, 100i32)
    h1 := Entities.spawn_Alive(10.0f32, 20.0f32, 2.0f32, 0.0f32, 2, 30i32)
    h2 := Entities.spawn_Alive(5.0f32, 6.0f32, -2.0f32, 0.0f32, 1, 50i32)

    assert(Entities.Alive.count() == 3)
    assert(Entities.Dead.count() == 0)
    assert(Entities.count() == 3)

    // Auto-lifted scalar function over dense SoA partition
    Entities.Alive.apply(integrate_x, 0.5f32)

    // Branchless dense scan over Alive partition + Farkas-guarded hp write
    sum_hp: i64 := 0
    for e in Entities.Alive {
        if e.hp > 10i32 {
            e.hp = e.hp - 10i32
        }
        sum_hp += i64(e.hp)
    }
    // 90 + 20 + 40 = 150
    assert(sum_hp == 150)

    r0 := Entities.Alive.get(h0)
    assert(r0.pos_x > 2.9f32 && r0.pos_x < 3.1f32)
    assert(r0.hp == 90i32)

    // O(1) swap-remove transition Alive -> Dead preserving shared pos_x/pos_y
    Entities.move_state(h1, Alive -> Dead, 5.0f32)
    assert(Entities.Alive.count() == 2)
    assert(Entities.Dead.count() == 1)
    assert(Entities.count() == 3)
    assert(Entities.Dead.is_valid(h1))
    assert(!Entities.Alive.is_valid(h1))

    d1 := Entities.Dead.get(h1)
    assert(d1.pos_x > 10.9f32 && d1.pos_x < 11.1f32)
    assert(d1.pos_y > 19.9f32 && d1.pos_y < 20.1f32)
    assert(d1.timer > 4.9f32 && d1.timer < 5.1f32)

    // Remaining Alive rows are still densely valid after swap-remove
    r2 := Entities.Alive.get(h2)
    assert(r2.pos_x > 3.9f32 && r2.pos_x < 4.1f32)
    assert(r2.hp == 40i32)
    return 0
}
"""
    c_code = _compile_and_run_both(src, "table_states_autolift")
    assert "zc_table_move_state" in c_code
    assert "states[0u].count" in c_code
    assert "is_alive" not in c_code

    # Negative Farkas test 1: spawn with hp == 0 violates `invariant(hp > 0)` -> E5403 with counterexample!
    bad_spawn = """
table Entities [cap 32] {
    state Alive {
        hp: i32 invariant(hp > 0)
    }
}
fn main() -> i64 {
    _ := Entities.spawn_Alive(0i32)
    return 0
}
"""
    with tempfile.TemporaryDirectory(prefix="zc20_farkas_") as td:
        p_zc = Path(td) / "bad_spawn.zc"
        p_zc.write_text(bad_spawn, encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, "-m", "zclang", "--check-only", "--diag=ai", str(p_zc)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0
        payload = json.loads(proc.stderr)
        d0 = payload["diagnostics"][0]
        assert d0["code"] == "E5403", f"expected E5403, got {d0}"
        assert d0["kind"] == "table_invariant_violated"
        assert d0["facts"]["counterexample"].get("hp") == 0, f"bad counterexample: {d0}"

        # Negative Farkas test 2: unguarded `e.hp = e.hp - 10` violates `hp > 0` with counterexample `hp_old = 1`!
        bad_write = """
table Entities [cap 32] {
    state Alive {
        hp: i32 invariant(hp > 0)
    }
}
fn main() -> i64 {
    _ := Entities.spawn_Alive(50i32)
    for e in Entities.Alive {
        e.hp = e.hp - 10i32
    }
    return 0
}
"""
        p_zc2 = Path(td) / "bad_write.zc"
        p_zc2.write_text(bad_write, encoding="utf-8")
        proc2 = subprocess.run(
            [sys.executable, "-m", "zclang", "--check-only", "--diag=ai", str(p_zc2)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert proc2.returncode != 0
        payload2 = json.loads(proc2.stderr)
        d1 = payload2["diagnostics"][0]
        assert d1["code"] == "E5403", f"expected E5403, got {d1}"
        assert d1["kind"] == "table_invariant_violated"
        cex = d1["facts"]["counterexample"]
        assert cex and any(v <= 10 for v in cex.values()), f"expected hp_old <= 10 counterexample, got {cex}"
    print("[PASS] test_table_states_farkas_and_autolift")


def test_dbsp_linear_group_sum_and_count() -> None:
    src = """
table Units [cap 128] {
    state Alive {
        team: i64
        hp: i64 invariant(hp > 0)
    }
    state Dead {
        team: i64
    }
}

incremental view TeamHp :=
    from Units.Alive
    where hp > 20
    group_by team
    sum(hp)

incremental view TeamCount :=
    from Units.Alive
    group_by team
    count()

fn recompute_team_hp(target_team: i64) -> i64 {
    acc: i64 := 0
    for u in Units.Alive {
        if u.team == target_team && u.hp > 20 {
            acc += u.hp
        }
    }
    return acc
}

fn recompute_team_cnt(target_team: i64) -> i64 {
    acc: i64 := 0
    for u in Units.Alive {
        if u.team == target_team {
            acc += 1
        }
    }
    return acc
}

fn main() -> i64 {
    h0 := Units.spawn_Alive(1, 50)
    h1 := Units.spawn_Alive(1, 15)
    h2 := Units.spawn_Alive(2, 80)
    h3 := Units.spawn_Alive(2, 40)
    TeamHp.sync()
    TeamCount.sync()
    assert(TeamHp.get(1) == recompute_team_hp(1))
    assert(TeamHp.get(2) == recompute_team_hp(2))
    assert(TeamHp.get(1) == 50)
    assert(TeamHp.get(2) == 120)
    assert(TeamCount.get(1) == recompute_team_cnt(1))
    assert(TeamCount.get(2) == recompute_team_cnt(2))
    assert(TeamCount.get(1) == 2)
    assert(TeamCount.get(2) == 2)

    // Update 1: flip `where hp > 20` from false -> true on h1!
    r1 := Units.Alive.get(h1)
    r1.hp = 35
    // Update 2: move h3 to team 1 (group_by key change!)
    r3 := Units.Alive.get(h3)
    r3.team = 1
    TeamHp.sync()
    TeamCount.sync()
    assert(TeamHp.get(1) == recompute_team_hp(1))
    assert(TeamHp.get(2) == recompute_team_hp(2))
    assert(TeamHp.get(1) == 125)
    assert(TeamHp.get(2) == 80)
    assert(TeamCount.get(1) == 3)
    assert(TeamCount.get(2) == 1)

    // Update 3: transition h0 Alive -> Dead (-1 retraction!)
    Units.move_state(h0, Alive -> Dead)
    TeamHp.sync()
    TeamCount.sync()
    assert(TeamHp.get(1) == recompute_team_hp(1))
    assert(TeamHp.get(1) == 75)
    assert(TeamCount.get(1) == 2)
    assert(TeamHp.delta_count() == 1)

    // Update 4: delete h2 completely (-1 retraction empties team 2!)
    Units.delete(h2)
    TeamHp.sync()
    TeamCount.sync()
    assert(TeamHp.get(2) == recompute_team_hp(2))
    assert(TeamHp.get(2) == 0)
    assert(TeamCount.get(2) == 0)
    assert(TeamHp.count() == 1)
    return 0
}
"""
    _compile_and_run_both(src, "dbsp_linear_group_sum")
    print("[PASS] test_dbsp_linear_group_sum_and_count")


def test_dbsp_leibniz_equi_join() -> None:
    src = """
table Units [cap 64] {
    state Alive {
        cell: i64
        dmg: i64
    }
    state Dead {
        cell: i64
    }
}

table Towers [cap 64] {
    state Alive {
        cell: i64
        power: i64
    }
}

incremental view Hits :=
    join a in Units.Alive, b in Towers.Alive
    on a.cell == b.cell

fn recompute_join_count() -> i64 {
    cnt: i64 := 0
    for u in Units.Alive {
        for t in Towers.Alive {
            if u.cell == t.cell {
                cnt += 1
            }
        }
    }
    return cnt
}

fn recompute_join_at_cell(c: i64) -> i64 {
    cnt: i64 := 0
    for u in Units.Alive {
        if u.cell == c {
            for t in Towers.Alive {
                if t.cell == c {
                    cnt += 1
                }
            }
        }
    }
    return cnt
}

fn main() -> i64 {
    // Tick 1: simultaneous insert into BOTH Units and Towers (tests ΔA ⋈ ΔB!)
    u0 := Units.spawn_Alive(10, 5)
    u1 := Units.spawn_Alive(10, 7)
    u2 := Units.spawn_Alive(20, 3)
    t0 := Towers.spawn_Alive(10, 100)
    t1 := Towers.spawn_Alive(20, 200)
    Hits.sync()
    assert(Hits.count() == recompute_join_count())
    assert(Hits.count() == 3)
    assert(Hits.get(10) == recompute_join_at_cell(10))
    assert(Hits.get(20) == recompute_join_at_cell(20))

    // Tick 2: insert into B matching existing A (tests A_{t-1} ⋈ ΔB!)
    t2 := Towers.spawn_Alive(10, 150)
    Hits.sync()
    assert(Hits.count() == recompute_join_count())
    assert(Hits.count() == 5)
    assert(Hits.get(10) == 4)

    // Tick 3: update u1 moving cell 10 -> 20 (-1 retract old pairs, +1 emit new pairs!)
    r_u1 := Units.Alive.get(u1)
    r_u1.cell = 20
    Hits.sync()
    assert(Hits.count() == recompute_join_count())
    assert(Hits.get(10) == 2)
    assert(Hits.get(20) == 2)
    assert(Hits.count() == 4)

    // Tick 4: transition u0 Alive -> Dead AND delete t1 (exact -1 retractions on both sides!)
    Units.move_state(u0, Alive -> Dead)
    Towers.delete(t1)
    Hits.sync()
    assert(Hits.count() == recompute_join_count())
    assert(Hits.count() == 0)
    assert(Hits.get(10) == 0)
    assert(Hits.get(20) == 0)

    // Tick 5: spawn new unit at cell 10 -> matches t0 & t2 (ΔA ⋈ B_{t-1}!)
    _ := Units.spawn_Alive(10, 9)
    _ := u2
    _ := t0
    _ := t2
    Hits.sync()
    assert(Hits.count() == recompute_join_count())
    assert(Hits.count() == 2)
    assert(Hits.get(10) == 2)
    return 0
}
"""
    _compile_and_run_both(src, "dbsp_leibniz_join")
    print("[PASS] test_dbsp_leibniz_equi_join")


def test_dbsp_non_invertible_min_max() -> None:
    src = """
table Bids [cap 64] {
    price: i64
}

incremental view MinBid :=
    from Bids
    min(price)

incremental view MaxBid :=
    from Bids
    max(price)

fn recompute_min() -> i64 {
    best: i64 := 999999999
    for b in Bids {
        if b.price < best {
            best = b.price
        }
    }
    return best
}

fn recompute_max() -> i64 {
    best: i64 := -999999999
    for b in Bids {
        if b.price > best {
            best = b.price
        }
    }
    return best
}

fn main() -> i64 {
    b0 := Bids.spawn(50)
    b1 := Bids.spawn(10)
    b2 := Bids.spawn(90)
    b3 := Bids.spawn(20)
    b4 := Bids.spawn(90)
    MinBid.sync()
    MaxBid.sync()
    assert(MinBid.min() == recompute_min())
    assert(MaxBid.max() == recompute_max())
    assert(MinBid.min() == 10)
    assert(MaxBid.max() == 90)
    assert(MinBid.count() == 5)

    // Delete current minimum (b1 = 10) -> heap promotes 20!
    Bids.delete(b1)
    MinBid.sync()
    MaxBid.sync()
    assert(MinBid.min() == recompute_min())
    assert(MinBid.min() == 20)
    assert(MaxBid.max() == 90)

    // Update b2 from 90 -> 5 (new minimum, while b4 keeps max == 90!)
    r2 := Bids.get(b2)
    r2.price = 5
    MinBid.sync()
    MaxBid.sync()
    assert(MinBid.min() == recompute_min())
    assert(MaxBid.max() == recompute_max())
    assert(MinBid.min() == 5)
    assert(MaxBid.max() == 90)

    // Delete b4 (last 90) -> max drops to 50!
    Bids.delete(b4)
    _ := b0
    _ := b3
    MinBid.sync()
    MaxBid.sync()
    assert(MinBid.min() == recompute_min())
    assert(MaxBid.max() == recompute_max())
    assert(MinBid.min() == 5)
    assert(MaxBid.max() == 50)
    assert(MaxBid.count() == 3)
    return 0
}
"""
    _compile_and_run_both(src, "dbsp_minmax_heap")
    print("[PASS] test_dbsp_non_invertible_min_max")


def test_dbsp_recursive_fixpoint_reachability() -> None:
    src = """
table Sources [cap 64] {
    node: i64
}

table Cables [cap 128] {
    src: i64
    dst: i64
}

incremental view Powered :=
    fixpoint reach from Sources via Cables

fn main() -> i64 {
    // Root node 0
    _ := Sources.spawn(0)
    // Cyclic graph with bridge: 0 -> 1 -> 2 -> 3 -> 1, 1 -> 4 -> 2, and bridge 2 -> 5 -> 6
    e01 := Cables.spawn(0, 1)
    _ := Cables.spawn(1, 2)
    _ := Cables.spawn(2, 3)
    _ := Cables.spawn(3, 1)
    _ := Cables.spawn(1, 4)
    _ := Cables.spawn(4, 2)
    e25 := Cables.spawn(2, 5)
    _ := Cables.spawn(5, 6)
    Powered.sync()

    assert(Powered.count() == 7)
    assert(Powered.contains(0))
    assert(Powered.contains(4))
    assert(Powered.contains(5))
    assert(Powered.contains(6))
    assert(!Powered.contains(7))

    // Cut bridge 2 -> 5: ONLY nodes 5 and 6 retract!
    Cables.delete(e25)
    Powered.sync()
    assert(Powered.count() == 5)
    assert(Powered.contains(0))
    assert(Powered.contains(1))
    assert(Powered.contains(2))
    assert(Powered.contains(3))
    assert(Powered.contains(4))
    assert(!Powered.contains(5))
    assert(!Powered.contains(6))

    // Cut 0 -> 1: cyclic component {1, 2, 3, 4} MUST ALL retract (no false self-support!)
    Cables.delete(e01)
    Powered.sync()
    assert(Powered.count() == 1)
    assert(Powered.contains(0))
    assert(!Powered.contains(1))
    assert(!Powered.contains(2))
    assert(!Powered.contains(3))
    assert(!Powered.contains(4))

    // Re-connect via 0 -> 4: {0, 4, 2, 3, 1} become reachable again!
    _ := Cables.spawn(0, 4)
    Powered.sync()
    assert(Powered.count() == 5)
    assert(Powered.contains(0))
    assert(Powered.contains(4))
    assert(Powered.contains(2))
    assert(Powered.contains(3))
    assert(Powered.contains(1))
    return 0
}
"""
    _compile_and_run_both(src, "dbsp_fixpoint_reach")
    print("[PASS] test_dbsp_recursive_fixpoint_reachability")


def test_phase_footprints_and_parallel_wave_dag() -> None:
    src = """
table Entities [cap 64] {
    state Alive {
        pos_x: i64
        vel_x: i64
        audio_vol: i64
        target_x: i64
        rendered_x: i64
    }
}

phase Physics
    reads(Entities.Alive.vel_x)
    writes(Entities.Alive.pos_x)
    on cpu
{
    for e in Entities.Alive {
        e.pos_x = e.pos_x + e.vel_x
    }
}

phase Audio
    writes(Entities.Alive.audio_vol)
    on cpu
{
    for e in Entities.Alive {
        e.audio_vol = e.audio_vol + 1
    }
}

phase Ai
    reads(Entities.Alive.pos_x)
    writes(Entities.Alive.target_x)
    on cpu
{
    for e in Entities.Alive {
        e.target_x = e.pos_x * 2
    }
}

phase Render
    reads(Entities.Alive.pos_x, Entities.Alive.target_x, Entities.Alive.audio_vol)
    writes(Entities.Alive.rendered_x)
    on cpu
{
    for e in Entities.Alive {
        e.rendered_x = e.pos_x + e.target_x + e.audio_vol
    }
}

fn main() -> i64 {
    h0 := Entities.spawn_Alive(10, 5, 2, 0, 0)
    h1 := Entities.spawn_Alive(20, 3, 7, 0, 0)
    run_phases(Physics, Audio, Ai, Render)

    r0 := Entities.Alive.get(h0)
    // pos_x=15, audio_vol=3, target_x=30 -> rendered_x=48
    assert(r0.pos_x == 15)
    assert(r0.audio_vol == 3)
    assert(r0.target_x == 30)
    assert(r0.rendered_x == 48)

    r1 := Entities.Alive.get(h1)
    // pos_x=23, audio_vol=8, target_x=46 -> rendered_x=77
    assert(r1.pos_x == 23)
    assert(r1.audio_vol == 8)
    assert(r1.target_x == 46)
    assert(r1.rendered_x == 77)
    return 0
}
"""
    c_code = _compile_and_run_both(src, "phase_parallel_waves")
    assert "zc_par_dispatch_min" in c_code, "expected lock-free parallel wave dispatch for Wave 0 [Physics, Audio]"

    # Verify `--dump-phases` output shows Wave 0 = PARALLEL(Physics, Audio), Wave 1 = Ai, Wave 2 = Render
    with tempfile.TemporaryDirectory(prefix="zc20_phases_") as td:
        p_ok = Path(td) / "phases_ok.zc"
        p_ok.write_text(
            'extern "C" { fn abort() }\nfn assert(ok: bool) { if !ok { abort() } }\n\n' + src.lstrip(),
            encoding="utf-8",
        )
        proc = subprocess.run(
            [sys.executable, "-m", "zclang", "--check-only", "--dump-phases", str(p_ok)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0, proc.stderr
        out = proc.stdout
        assert "wave 0 [PARALLEL (0-mutex)]: Physics, Audio" in out, out
        assert "wave 1 [serial]: Ai" in out, out
        assert "wave 2 [serial]: Render" in out, out
        assert "edge: Physics -> Ai [RAW]" in out, out

        # Negative test E5401 (undeclared read) + verified DiagnosticFix!
        bad_read = """
table Entities [cap 32] {
    state Alive {
        pos_x: i64
        vel_x: i64
    }
}
phase Physics writes(Entities.Alive.pos_x) {
    for e in Entities.Alive {
        e.pos_x = e.pos_x + e.vel_x
    }
}
fn main() -> i64 {
    run_phases(Physics)
    return 0
}
"""
        p_r = Path(td) / "bad_read.zc"
        p_r.write_text(bad_read, encoding="utf-8")
        pr = subprocess.run(
            [sys.executable, "-m", "zclang", "--check-only", "--diag=ai", str(p_r)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert pr.returncode != 0
        j_r = json.loads(pr.stderr)
        d_r = j_r["diagnostics"][0]
        assert d_r["code"] == "E5401", d_r
        assert d_r["kind"] == "phase_undeclared_read"
        assert d_r["facts"]["qualified"] == "Entities.Alive.vel_x"
        assert d_r["fixes"] and d_r["fixes"][0]["verified"] is True, f"expected verified fix: {d_r}"

        # Negative test E5402 (undeclared write) + verified DiagnosticFix!
        bad_write = """
table Entities [cap 32] {
    state Alive {
        pos_x: i64
        vel_x: i64
    }
}
phase Physics reads(Entities.Alive.vel_x, Entities.Alive.pos_x) {
    for e in Entities.Alive {
        e.pos_x = e.pos_x + e.vel_x
    }
}
fn main() -> i64 {
    run_phases(Physics)
    return 0
}
"""
        p_w = Path(td) / "bad_write.zc"
        p_w.write_text(bad_write, encoding="utf-8")
        pw = subprocess.run(
            [sys.executable, "-m", "zclang", "--check-only", "--diag=ai", str(p_w)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert pw.returncode != 0
        j_w = json.loads(pw.stderr)
        d_w = j_w["diagnostics"][0]
        assert d_w["code"] == "E5402", d_w
        assert d_w["kind"] == "phase_undeclared_write"
        assert d_w["facts"]["qualified"] == "Entities.Alive.pos_x"
        assert d_w["fixes"] and d_w["fixes"][0]["verified"] is True, f"expected verified fix: {d_w}"

    print("[PASS] test_phase_footprints_and_parallel_wave_dag")


def test_first_class_time_snapshot_diff_patch_restore_fork() -> None:
    src = """
table World [cap 64] {
    state Alive {
        x: i64
        hp: i64 invariant(hp > 0)
    }
    state Dead {
        x: i64
        timer: i64
    }
}

fn main() -> i64 {
    h0 := World.spawn_Alive(10, 100)
    h1 := World.spawn_Alive(20, 80)

    // Snapshot t=0
    s0 := World.snapshot()

    // Mutate to t=1: modify h0, transition h1 Alive -> Dead, spawn h2
    r0 := World.Alive.get(h0)
    r0.x = 99
    r0.hp = 55
    World.move_state(h1, Alive -> Dead, 7)
    h2 := World.spawn_Alive(30, 42)
    assert(World.Alive.count() == 2)
    assert(World.Dead.count() == 1)

    // Compact diff patch (t=0 -> t=1)
    patch := World.diff(s0)

    // Restore back to t=0 and verify exact state
    World.restore(s0)
    assert(World.Alive.count() == 2)
    assert(World.Dead.count() == 0)
    assert(World.Alive.get(h0).x == 10)
    assert(World.Alive.get(h0).hp == 100)
    assert(World.Alive.get(h1).hp == 80)

    // Apply patch (t=0 + diff(t=0, t=1) == t=1)
    World.apply_patch(patch)
    assert(World.Alive.count() == 2)
    assert(World.Dead.count() == 1)
    assert(World.Alive.get(h0).x == 99)
    assert(World.Alive.get(h0).hp == 55)
    assert(World.Dead.get(h1).timer == 7)
    assert(World.Alive.get(h2).x == 30)
    assert(World.Alive.get(h2).hp == 42)

    // Fork isolated parallel world w2 and mutate w2 without affecting World!
    w2 := World.fork()
    _ := w2.spawn_Alive(777, 123)
    for e in w2.Alive {
        e.hp = e.hp + 10
    }
    assert(w2.Alive.count() == 3)
    assert(w2.Alive.get(h0).hp == 65)

    // Original World MUST remain completely untouched!
    assert(World.Alive.count() == 2)
    assert(World.Alive.get(h0).hp == 55)
    assert(World.Alive.get(h2).hp == 42)
    return 0
}
"""
    _compile_and_run_both(src, "first_class_time")
    print("[PASS] test_first_class_time_snapshot_diff_patch_restore_fork")


def test_loops_that_remove_rows_and_phase_caps() -> None:
    src = """
table T [cap 16] {
    state Wait { v: i64 }
    state Done { v: i64 }
}

fn finish(h: i64) -> i64 {
    return h
}

phase Go
    writes(T.Wait.v)
    transitions(T: Wait -> Done)
    on cpu
{
    for t in T.Wait {
        T.move_state(t.handle(), Wait -> Done)
    }
}

fn main() -> i64 {
    // Every row present at loop entry is visited exactly once while the body removes it.
    for i in 1..8 {
        _ := T.spawn_Wait(i64(i))
    }
    run_phases(Go)
    assert(T.Wait.count() == 0)
    assert(T.Done.count() == 7)

    seen: i64 := 0
    for d in T.Done {
        seen += d.v
        T.delete(d.handle())
        // A row added inside the loop is not visited by it.
        _ := T.spawn_Done(finish(100))
    }
    assert(seen == 28)
    assert(T.Done.count() == 7)
    return 0
}
"""
    _compile_and_run_both(src, "loops_remove_rows")

    for marker, code in (("#[caps()]", "E5302"), ("#[deterministic]", "E5301")):
        bad = f"""
extern "C" {{ fn puts(s: cstr) -> i32 }}
table T [cap 8] {{ state S {{ v: i64 }} }}
{marker}
phase Leak
    writes(T.S.v)
    on cpu
{{
    for t in T.S {{
        _ := puts("leak")
    }}
}}
fn main() -> i32 {{
    _ := T.spawn_S(1)
    run_phases(Leak)
    0
}}
"""
        try:
            compile_source(bad, filename="phase_caps.zc", check_only=True)
        except ZcError as exc:
            assert any(d.code == code for d in exc.diagnostics), f"{marker}: {exc}"
        else:
            raise AssertionError(f"{marker} on a phase was ignored")
    print("[PASS] test_loops_that_remove_rows_and_phase_caps")


def test_min_view_upto_visits_only_due_rows() -> None:
    src = """
table T [cap 512] {
    state Sleep { id: i64, due: i64, hits: i64 }
    state Done { id: i64 }
}

incremental view Next := from T.Sleep min(due)

fn main() -> i64 {
    for i in 0..500 {
        _ := T.spawn_Sleep(i64(i), i64(i) * 37 % 500, 0)
    }
    limit: i64 := 0
    woken: i64 := 0
    for _ in 0..30 {
        Next.sync()
        want: i64 := 0
        for r in T.Sleep {
            if r.due <= limit { want += 1 }
        }
        got: i64 := 0
        for t in Next.upto(limit) {
            assert(t.due <= limit)
            got += 1
            // `hits` is not read by the view; `due` is, and must stay indexed.
            t.hits += 1
            if t.hits < 2 {
                t.due += 100
            } else {
                T.move_state(t.handle(), Sleep -> Done)
            }
        }
        assert(got == want)
        woken += got
        limit += 25
    }
    assert(woken == 1000)
    assert(T.Done.count() == 500)
    return 0
}
"""
    _compile_and_run_both(src, "min_view_upto")

    bad = """
table T [cap 8] { state S { due: i64 } }
incremental view Last := from T.S max(due)
fn main() -> i32 {
    for t in Last.upto(3) { t.due += 1 }
    0
}
"""
    try:
        compile_source(bad, filename="upto_max.zc", check_only=True)
    except ZcError as exc:
        assert any(d.code == "E2001" for d in exc.diagnostics), str(exc)
    else:
        raise AssertionError("upto on a max view was accepted")
    print("[PASS] test_min_view_upto_visits_only_due_rows")


def test_cli_dumps_and_explain_codes() -> None:
    src = """
table Units [cap 64] {
    state Alive {
        team: i64
        cell: i64
        hp: i64
    }
}

table Towers [cap 64] {
    state Alive {
        cell: i64
    }
}

table Seeds [cap 32] {
    node: i64
}

table Edges [cap 64] {
    src: i64
    dst: i64
}

incremental view TeamHp :=
    from Units.Alive
    group_by team
    sum(hp)

incremental view MinHp :=
    from Units.Alive
    min(hp)

incremental view Hits :=
    join a in Units.Alive, b in Towers.Alive
    on a.cell == b.cell

incremental view Reach :=
    fixpoint reach from Seeds via Edges

fn main() -> i64 {
    return 0
}
"""
    with tempfile.TemporaryDirectory(prefix="zc20_dump_") as td:
        p = Path(td) / "all_views.zc"
        p.write_text(src, encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, "-m", "zclang", "--check-only", "--dump-dbsp", str(p)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0, proc.stderr
        out = proc.stdout
        assert "view TeamHp [linear] -> ZcDbspGroupSum" in out, out
        assert "O(|Δ|)" in out, out
        assert "view MinHp [non_invertible_heap] -> ZcDbspMinMax" in out, out
        assert "O(|Δ| log N)" in out, out
        assert "non-invertible" in out, out
        assert "view Hits [bilinear_leibniz] -> ZcDbspJoinState" in out, out
        assert "(ΔA ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB)" in out, out
        assert "view Reach [recursive_fixpoint] -> ZcDbspReachState" in out, out
        assert "O(|affected_cone|)" in out, out

    # Test `zc explain E5401..E5404` (human & AI JSON)
    for code in ("E5401", "E5402", "E5403", "E5404"):
        p_h = subprocess.run(
            [sys.executable, "-m", "zclang", "explain", code],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert p_h.returncode == 0 and code in p_h.stdout, p_h.stderr
        p_ai = subprocess.run(
            [sys.executable, "-m", "zclang", "explain", code, "--diag=ai"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert p_ai.returncode == 0, p_ai.stderr
        obj = json.loads(p_ai.stdout)
        assert obj["code"] == code
    print("[PASS] test_cli_dumps_and_explain_codes")


def main() -> int:
    test_table_states_farkas_and_autolift()
    test_dbsp_linear_group_sum_and_count()
    test_dbsp_leibniz_equi_join()
    test_dbsp_non_invertible_min_max()
    test_dbsp_recursive_fixpoint_reachability()
    test_phase_footprints_and_parallel_wave_dag()
    test_first_class_time_snapshot_diff_patch_restore_fork()
    test_loops_that_remove_rows_and_phase_caps()
    test_min_view_upto_visits_only_due_rows()
    test_cli_dumps_and_explain_codes()
    print("\nALL ZC 2.0 RELATIONAL / DBSP / PHASES / TIME E2E TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
