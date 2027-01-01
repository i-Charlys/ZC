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

REJECTED = {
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
        for what, src in REJECTED.items():
            try:
                rc, _, _, _ = compile_source(src + "fn main() -> i32 { 0 }\n", filename="t.zc", check_only=True)
            except ZcError:
                continue
            assert rc != 0, f"accepted {what}"
    print("OK tasks: control flow on two clocks, a descriptor wait, 4 rejections")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
