#!/usr/bin/env python3
"""`#[task]`: a function that waits runs as table rows and behaves like the function."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from zclang.driver import compile_source  # noqa: E402
from zclang.errors import ZcError  # noqa: E402
from zclang.parser import parse_source  # noqa: E402
from zclang.tasks import walls  # noqa: E402

PRELUDE = """
extern "C" {
    fn abort()
    fn getchar() -> i32
}
fn check(ok: bool) { if !ok { abort() } }
table Log [cap 64] { state One { sum: i64, steps: i64 } }
fn note(value: i64) {
    for r in Log.One {
        r.sum += value
        r.steps += 1
    }
}
"""

CONTROL_FLOW = PRELUDE + """
#[task(cap = 4)]
fn worker(id: i64, n: i64) {
    acc: i64 := 0
    for i in 0..n {
        if i == 1 { next }
        if i == 4 { stop }
        task_sleep(id + 1)
        acc += i
    }
    k: i64 := 0
    while k < 3 {
        k += 1
        if k == 2 { task_sleep(1) } else { acc += 100 }
    }
    if acc > 0 {
        note(acc * id)
        return
    }
    note(-1)
}

#[task]
fn echo(fd: i64) {
    task_readable(fd)
    note(i64(getchar()))
}

fn main() -> i32 {
    _ := Log.spawn_One(0, 0)
    for id in 1..=3 { worker_spawn(id, 10) }
    check(worker_pending() == 3)
    worker_run_virtual()
    for r in Log.One { check(r.sum == 205 * 6 && r.steps == 3) }
    // The same tasks again on the real clock, and one woken by a descriptor.
    for id in 1..=3 { worker_spawn(id, 10) }
    worker_run()
    echo_spawn(0)
    echo_run()
    for r in Log.One { check(r.sum == 205 * 12 + 65 && r.steps == 7) }
    check(worker_pending() == 0 && echo_pending() == 0)
    0
}
"""

# Values for 5 sources, 4 each, fed in a scrambled order: no row per source is
# built, and the totals are those of the per-source program.
RECEIVE = PRELUDE + """
table Out [cap 1] { state One { totals: [i64; 2] } }

#[task]
fn source(id: i64, each: i64) {
    sum: i64 := 0
    for _ in 0..each {
        v: i64 := task_recv()
        sum += v * 10 + id
    }
    for r in Out.One {
        r.totals[usize(id & 1)] += sum
    }
}

fn main() -> i32 {
    _ := Out.spawn_One([0; 2])
    for id in 0..5 { source_spawn(id, 4) }
    check(source_pending() == 20)
    for m in 0..20 {
        slot := (m * 7) % 20
        source_send(slot / 4, slot % 4)
    }
    check(source_pending() == 0)
    for r in Out.One {
        check(r.totals[0] == 3 * 60 + 4 * (0 + 2 + 4))
        check(r.totals[1] == 2 * 60 + 4 * (1 + 3))
    }
    0
}
"""


def receiving(loop: str, after: str = "for r in Out.One { r.total += sum }") -> str:
    return (
        "table Out [cap 1] { state One { total: i64 } }\n"
        "#[task]\nfn s(id: i64, each: i64) {\n    sum: i64 := 0\n    for _ in 0..each {\n"
        f"        v: i64 := task_recv()\n        {loop}\n    }}\n    {after}\n}}\n"
    )


REJECTED = {
    "a decision on one value": receiving("if v > 0 { sum += v }"),
    "a total that depends on the order": receiving("sum += v - sum"),
    "a delta that needs another parameter": receiving("sum += v * each"),
    "a total overwritten, not added": receiving("sum += v", "for r in Out.One { r.total = sum }"),
    "a returned value": "#[task]\nfn t() -> i64 {\n    task_sleep(1)\n    return 1\n}\n",
    "a wait used as a value": "#[task]\nfn t() { x: i64 := task_sleep(1) }\n",
    "an array kept across a wait": "#[task]\nfn t() {\n    a: [i64; 4] := [0; 4]\n    task_sleep(1)\n}\n",
    "a name declared twice": "#[task]\nfn t() {\n    a: i64 := 0\n    task_sleep(1)\n    for a in 0..2 { task_sleep(1) }\n}\n",
}


def build(src: str, out: Path) -> None:
    rc, _, _, _ = compile_source(src, filename="t.zc", out_bin=str(out), opt="O2", strict_syntax=True)
    assert rc == 0, "compile failed"


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "t"
        build(CONTROL_FLOW, exe)
        run = subprocess.run([str(exe)], input="A", capture_output=True, text=True, timeout=30)
        assert run.returncode == 0, f"task program failed: rc={run.returncode} {run.stderr}"
        build(RECEIVE, exe)
        run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
        assert run.returncode == 0, f"receiving program failed: rc={run.returncode} {run.stderr}"
        listed = "\n".join(walls(parse_source(RECEIVE, filename="t.zc")))
        assert "not a wall" in listed and "1 wait(s) written, 1 wall(s)" in listed, listed
        blocked = "\n".join(walls(parse_source(REJECTED["a decision on one value"], filename="t.zc")))
        assert "wall: something other than" in blocked, blocked
        for what, src in REJECTED.items():
            try:
                rc, _, _, _ = compile_source(src + "fn main() -> i32 { 0 }\n", filename="t.zc", check_only=True)
            except ZcError:
                continue
            assert rc != 0, f"accepted {what}"
    print(f"OK tasks: two clocks, a descriptor wait, received values as deltas, {len(REJECTED)} rejections")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
