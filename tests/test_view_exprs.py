#!/usr/bin/env python3
"""What a view accepts, it computes like a loop over the rows; the rest is refused.

Struct fields and array elements used to read as 0, a `join` dropped its `where`,
and writes inside a column, `restore` and `apply_patch` went unseen, all without
any message.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests"))

import view_program_gen  # noqa: E402

PROGRAM = """
struct P { x: i64, y: i32 }
const LIMIT: i64 := 5

table T [cap 16] { id: i64, p: P, path: [i64; 4] }
table U [cap 16] { id: i64, cell: i64, hp: i64 }
table W [cap 16] { id: i64, cell: i64 }

incremental view Far := from T where p.x > LIMIT sum(id)
incremental view Step := from T where path[1] > LIMIT sum(id)
incremental view Low := from t in T min(t.p.x + t.path[id % 4])
incremental view Pairs := join a in U, b in W on a.cell == b.cell where a.hp > LIMIT and b.id > 0

fn sync_all() {
    Far.sync()
    Step.sync()
    Low.sync()
    Pairs.sync()
}

fn main() -> i32 {
    for i in 0..10 {
        _h := T.spawn(i as i64, P { x: 9, y: 0i32 }, [9, 9, 9, 9])
    }
    U.spawn(1, 7, 1)
    U.spawn(2, 7, 9)
    W.spawn(1, 7)
    sync_all()
    if Far.get(0) != 45 => return 1
    if Step.get(0) != 45 => return 2
    if Pairs.count() != 1 => return 3

    // Reading inside a column changes nothing, so the views have nothing to redo.
    seen: i64 := 0
    for r in T {
        seen += r.path[1] + r.p.x
    }
    sync_all()
    if seen != 180 || Step.delta_count() != 0 => return 4

    snap := T.snapshot()
    for r in T {
        if r.id == 3 { r.p.x = 1 }
        if r.id == 4 { r.path[1] = 0 }
    }
    sync_all()
    if Far.get(0) != 42 => return 5
    if Step.get(0) != 41 => return 6
    if Low.min() != 10 => return 7

    patch := T.diff(snap)
    T.restore(snap)
    sync_all()
    if Far.get(0) != 45 || Step.get(0) != 45 => return 8
    if Low.min() != 18 => return 9

    T.apply_patch(patch)
    sync_all()
    if Far.get(0) != 42 || Step.get(0) != 41 => return 10
    return 0
}
"""

HEAD = """
table T [cap 8] { g: i64, x: i64, f: f64, ok: bool }
table U [cap 8] { g: i64, y: i64 }
fn half(v: i64) -> i64 { v / 2 }
"""

REFUSED = (
    "from T where half(x) > 1 sum(x)",
    "from T sum(if x > 0 { x } else { 0 })",
    "from T sum(f)",
    "from T min(f)",
    "from T group_by f count()",
    "from T sum(ok)",
    "from T count(x)",
    "from T select x count()",
    "from T group_by g min(x)",
    "join a in T, b in U on a.g == b.g sum(a.x)",
    "join a in T, b in U on a.g == b.g group_by a.g count()",
    "join a in T, b in U on a.g == b.g where a.x > b.y",
    "join a in T, b in U on a.g == b.g where a.x > 0 || b.y > 0",
)


def _compile(td: str, source: str, *flags: str) -> tuple[subprocess.CompletedProcess, Path]:
    src = Path(td) / "v.zc"
    out = Path(td) / ("v.exe" if sys.platform == "win32" else "v")
    src.write_text(source, encoding="utf-8")
    cc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "bin" / "zc"), str(src), "-o", str(out), *flags],
        capture_output=True, text=True, timeout=300,
    )
    return cc, out


def _runs_clean(source: str, what: str) -> None:
    with tempfile.TemporaryDirectory(prefix="zc_view_") as td:
        cc, out = _compile(td, source, *([] if sys.platform == "win32" else ["--sanitize", "ubsan"]))
        assert cc.returncode == 0, (what, cc.stderr)
        got = subprocess.run([str(out)], capture_output=True, text=True, timeout=120)
        assert got.returncode == 0, (what, got.returncode, got.stderr)


def main() -> int:
    _runs_clean(PROGRAM, "program")
    print("[PASS] struct fields, array elements, join filters, restore and patches")
    with tempfile.TemporaryDirectory(prefix="zc_view_") as td:
        for query in REFUSED:
            source = f"{HEAD}\nincremental view V := {query}\n\nfn main() -> i32 {{\n    V.sync()\n    0\n}}\n"
            cc, _ = _compile(td, source)
            assert cc.returncode != 0 and "E5404" in cc.stderr, (query, cc.returncode, cc.stderr)
    print("[PASS] what a view cannot compute is refused")
    for seed in range(12):
        _runs_clean(view_program_gen.program(seed), f"seed {seed}")
    print("[PASS] random views agree with loops over the rows")
    return 0


def test_view_exprs() -> None:
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
