#!/usr/bin/env python3
"""A view survives any number of writes between two `sync`s, and still agrees with a full recompute.

The pending buffer holds a few deltas per row. Before it was folded to the net
change when full, the program stopped on "dbsp pending overflow".
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

PROGRAM = """
table Units [cap 64] {
    team: i64
    hp: i64
    cell: i64
}
table Towers [cap 64] { cell: i64 }
table Sources [cap 64] { node: i64 }
table Cables [cap 128] {
    src: i64
    dst: i64
}

incremental view TeamHp :=
    from Units
    where hp > 20
    group_by team
    sum(hp)

incremental view Lowest :=
    from Units
    min(hp)

incremental view Hits :=
    join a in Units, b in Towers
    on a.cell == b.cell

incremental view Powered :=
    fixpoint reach from Sources via Cables

fn team_hp(t: i64) -> i64 {
    acc: i64 := 0
    for u in Units {
        if u.team == t && u.hp > 20 { acc += u.hp }
    }
    acc
}

fn lowest() -> i64 {
    best: i64 := 999999
    for u in Units {
        if u.hp < best { best = u.hp }
    }
    best
}

fn pairs() -> i64 {
    n: i64 := 0
    for u in Units {
        for t in Towers {
            if u.cell == t.cell { n += 1 }
        }
    }
    n
}

fn check() -> i64 {
    TeamHp.sync()
    Lowest.sync()
    Hits.sync()
    Powered.sync()
    bad: i64 := 0
    for t in 0..3 {
        if TeamHp.get(t) != team_hp(t) { bad = 1 }
    }
    if Lowest.min() != lowest() { bad += 2 }
    if Hits.count() != pairs() { bad += 4 }
    bad
}

fn churn(rounds: i64) {
    for round in 0..rounds {
        for u in Units {
            u.hp = u.hp + 1
            u.cell = (u.cell + 1) % 7
        }
        for t in Towers { t.cell = t.cell }
        for s in Sources { s.node = s.node }
        // Take one cable away and put it back, many times over.
        for c in Cables { c.dst = c.dst }
    }
}

fn main() -> i64 {
    for i in 0..40 { _u := Units.spawn(i % 3, i, i % 5) }
    for i in 0..8 { _t := Towers.spawn(i % 4) }
    for i in 0..8 { _s := Sources.spawn(0) }
    for i in 0..20 { _c := Cables.spawn(i, i + 1) }
    // The same edge twice: taking one away must leave the other.
    twin := Cables.spawn(3, 4)
    first := check()
    if first != 0 { return first }
    if Powered.count() != 21 { return 8 }

    churn(200)
    victim := Units.spawn(1, 1, 1)
    churn(100)
    Units.delete(victim)
    churn(100)
    second := check()
    if second != 0 { return 16 + second }
    if Powered.count() != 21 { return 9 }

    // Cut the chain after node 10, between two long runs of rewrites.
    churn(100)
    for c in Cables {
        if c.src == 10 { c.dst = 40 }
    }
    Cables.delete(twin)
    churn(100)
    third := check()
    if third != 0 { return 32 + third }
    if Powered.count() != 12 { return 10 }
    0
}
"""


# Totals without `group_by` are read again from the table once many rows have
# changed since the last `sync`; both ways have to give the same answer.
RESCAN = """
table Units [cap 2048] {
    id: i64
    hp: i64
}

incremental view Total :=
    from Units
    where hp > 20
    sum(hp)

incremental view Fit :=
    from Units
    where hp > 20
    count()

fn check() -> i64 {
    Total.sync()
    Fit.sync()
    acc: i64 := 0
    n: i64 := 0
    for u in Units {
        if u.hp > 20 {
            acc += u.hp
            n += 1
        }
    }
    if Total.get(0i64) != acc { return 1 }
    if Fit.count() != n { return 2 }
    0
}

fn touch(every: i64, by: i64) {
    for u in Units {
        if u.id % every == 0 { u.hp = u.hp + by }
    }
}

fn main() -> i64 {
    for i in 0..1000 { _u := Units.spawn(i, i % 50) }
    if check() != 0 { return 1 }
    touch(500, 3)            // few rows: delta by delta
    if check() != 0 { return 2 }
    touch(1, 1)              // every row: read again
    if check() != 0 { return 3 }
    touch(1, 5)
    for u in Units {
        if u.id % 3 == 0 { Units.delete(u.handle()) }
    }
    _v := Units.spawn(5000, 99)
    if check() != 0 { return 4 }
    touch(1, -1000)          // nothing passes `where`: both views are empty
    if check() != 0 { return 5 }
    if Total.get(0i64) != 0 || Fit.count() != 0 { return 6 }
    touch(1, 2000)
    touch(700, 1)
    if check() != 0 { return 7 }
    0
}
"""


def _build_and_run(program: str, name: str) -> None:
    with tempfile.TemporaryDirectory(prefix="zc_dbsp_of_") as td:
        src = Path(td) / f"{name}.zc"
        out = Path(td) / (f"{name}.exe" if sys.platform == "win32" else name)
        src.write_text(program, encoding="utf-8")
        flags = [] if sys.platform == "win32" else ["--sanitize", "ubsan"]
        cc = subprocess.run(
            [sys.executable, "-B", str(ROOT / "bin" / "zc"), str(src), "-o", str(out), *flags],
            capture_output=True, text=True, timeout=300,
        )
        assert cc.returncode == 0, cc.stderr
        got = subprocess.run([str(out)], capture_output=True, text=True, timeout=120)
        assert got.returncode == 0, (got.returncode, got.stderr)


def main() -> int:
    _build_and_run(PROGRAM, "p")
    print("[PASS] sum, min, join and reach views survive long runs of writes")
    _build_and_run(RESCAN, "rescan")
    print("[PASS] totals read again after many changes agree with a full recompute")
    return 0


def test_views_survive_and_rescan() -> None:
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
