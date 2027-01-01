#!/usr/bin/env python3
"""`run_until_idle(...)`: a program as cycles of table states, with no loop of
its own. Also the three things a phase body got wrong before phases were
compiled like functions: an endless `while` was accepted, `defer` was dropped
and a dynamic array did not compile."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source  # noqa: E402
from zclang.errors import ZcError  # noqa: E402

if os.name != "nt":
    import resource


def _run(src: str, name: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory(prefix=f"zc_idle_{name}_") as td:
        exe = Path(td) / f"{name}.exe"
        for sanitize, opt in (("ubsan", "O1"), ("none", "O3")):
            rc, _, _, _ = compile_source(
                src, filename=f"{name}.zc", out_bin=str(exe), opt=opt, sanitize=sanitize, strict_syntax=True
            )
            assert rc == 0, f"{name}: compile failed"
        return subprocess.run([str(exe)], capture_output=True, text=True, timeout=30, check=False)


def _refused(src: str, code: str, *words: str) -> None:
    try:
        compile_source(src, filename="refused.zc", check_only=True)
    except ZcError as exc:
        diag = exc.diagnostics[0]
        assert diag.code == code, f"expected {code}, got {diag.code}: {diag.message}"
        for word in words:
            assert word in diag.message, f"`{word}` missing from: {diag.message}"
        return
    raise AssertionError(f"expected {code}, but the program was accepted")


RING = """
extern "C" {
    fn putchar(c: i32) -> i32
}

table Frames [cap 3] {
    state Free { n: i64 }
    state Computed { n: i64 }
    state Done { n: i64 }
}

table Clock [cap 1] {
    state On { shown: i64 }
}

phase Compute
    reads(Frames.Free.n)
    transitions(Frames: Free -> Computed)
{
    for f in Frames.Free {
        buf := u8[..4096]
        buf.push(1u8)
        Frames.move_state(f.handle(), Free -> Computed, f.n + i64(buf.len))
    }
}

fn present() {
    _ := putchar(46i32)
}

phase Show
    reads(Frames.Computed.n, Clock.On.shown)
    writes(Clock.On.shown)
    transitions(Frames: Computed -> Free, Frames: Computed -> Done)
{
    for f in Frames.Computed {
        present()
        done := false
        for c in Clock.On {
            c.shown += 1
            done = c.shown >= 20000
        }
        if done {
            Frames.move_state(f.handle(), Computed -> Done, f.n)
        } else {
            Frames.move_state(f.handle(), Computed -> Free, f.n)
        }
    }
}

fn main() -> i64 {
    _c := Clock.spawn_On(0i64)
    for _i in 0..3 {
        _f := Frames.spawn_Free(0i64)
    }
    run_until_idle(Compute, Show)
    if Frames.Done.count() != 3 {
        return 1
    }
    0
}
"""


def test_ring_runs_until_every_state_is_left() -> None:
    # `Show` is the wall, reached through a helper. Far more turns than the
    # wall-less bound, and the program ends because nothing is left to do.
    proc = _run(RING, "ring")
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == "." * 20001 + "." * (len(proc.stdout) - 20001), proc.stdout[:40]
    assert 20000 <= len(proc.stdout) <= 20002, len(proc.stdout)
    print("[PASS] test_ring_runs_until_every_state_is_left")


PAIR = """
table T [cap 4] {
    state A { v: i32 }
    state B { v: i32 }
}
"""


def test_cycle_without_a_wall_is_refused() -> None:
    _refused(
        PAIR
        + """
phase Go reads(T.A.v) transitions(T: A -> B) {
    for t in T.A { T.move_state(t.handle(), A -> B, t.v) }
}
phase Back reads(T.B.v) transitions(T: B -> A) {
    for t in T.B { T.move_state(t.handle(), B -> A, t.v) }
}
fn main() -> i64 {
    _a := T.spawn_A(1i32)
    run_until_idle(Go, Back)
    0
}
""",
        "E5405",
        "phase `Go`",
        "phase `Back`",
    )
    # A host call that may not happen is not a wall.
    _refused(
        """
extern "C" { fn putchar(c: i32) -> i32 }
"""
        + PAIR
        + """
phase Maybe reads(T.A.v) transitions(T: A -> A) {
    for t in T.A {
        if t.v > 0i32 {
            _ := putchar(46i32)
        }
    }
}
fn main() -> i64 {
    _a := T.spawn_A(1i32)
    run_until_idle(Maybe)
    0
}
""",
        "E5405",
        "phase `Maybe`",
    )
    print("[PASS] test_cycle_without_a_wall_is_refused")


def test_wall_that_may_see_no_row_is_refused() -> None:
    # The `for` over the trigger state comes after its rows may have left, so
    # the call inside it may never happen.
    _refused(
        """
extern "C" { fn putchar(c: i32) -> i32 }
"""
        + PAIR
        + """
fn drain() {
    for t in T.A { T.move_state(t.handle(), A -> B, t.v) }
}
phase Go reads(T.A.v, T.B.v) writes(T.A.v, T.B.v) transitions(T: A -> B, T: B -> A) {
    drain()
    for t in T.A {
        _ := putchar(46i32)
        t.v = 0i32
    }
    for t in T.B { T.move_state(t.handle(), B -> A, t.v) }
}
fn main() -> i64 {
    _a := T.spawn_A(1i32)
    run_until_idle(Go)
    0
}
""",
        "E5405",
        "phase `Go`",
    )
    # A C function that only computes is not a wall either.
    _refused(
        """
extern "C" { fn toupper(c: i32) -> i32 }
"""
        + PAIR
        + """
phase Go reads(T.A.v) writes(T.A.v) transitions(T: A -> A) {
    for t in T.A { t.v = toupper(t.v) }
}
fn main() -> i64 {
    _a := T.spawn_A(1i32)
    run_until_idle(Go)
    0
}
""",
        "E5405",
        "phase `Go`",
    )
    print("[PASS] test_wall_that_may_see_no_row_is_refused")


def test_cycle_hidden_in_a_callee_traps() -> None:
    proc = _run(
        PAIR
        + """
fn again() {
    for t in T.B { T.delete(t.handle()) }
    _h := T.spawn_A(1i32)
}
phase Go reads(T.A.v) writes(T.A.v) transitions(T: A -> B) {
    for t in T.A { T.move_state(t.handle(), A -> B, t.v) }
    again()
}
fn main() -> i64 {
    _a := T.spawn_A(1i32)
    run_until_idle(Go)
    0
}
""",
        "hidden",
    )
    assert proc.returncode != 0 and "without reaching a wall" in proc.stderr, (proc.returncode, proc.stderr)
    print("[PASS] test_cycle_hidden_in_a_callee_traps")


def test_phase_body_must_end() -> None:
    _refused(
        PAIR
        + """
phase Spin transitions(T: A -> B) {
    x: i32 := 0
    while true {
        x = 1
    }
}
fn main() -> i64 {
    run_phases(Spin)
    0
}
""",
        "E5001",
        "phase `Spin`",
    )
    print("[PASS] test_phase_body_must_end")


def test_phase_defer_runs_and_arrays_compile() -> None:
    proc = _run(
        """
table T [cap 1] {
    state Log { n: i64 }
}
phase P reads(T.Log.n) writes(T.Log.n) {
    defer {
        for l in T.Log { l.n += 100 }
    }
    buf := u8[..4096]
    buf.push(7u8)
    for l in T.Log { l.n += i64(buf.len) }
}
fn main() -> i64 {
    _l := T.spawn_Log(0i64)
    for _k in 0..1000 {
        run_phases(P)
    }
    for l in T.Log {
        if l.n != 101000 {
            return 1
        }
    }
    0
}
""",
        "defer",
    )
    assert proc.returncode == 0, (proc.returncode, proc.stderr)
    print("[PASS] test_phase_defer_runs_and_arrays_compile")


# Syracuse may never end for all we know: a bounded number of steps per turn.
SEARCH = """
table S [cap 1] {
    state Running { n: u64, steps: u64 }
    state Done { n: u64, steps: u64 }
}
#[may_not_end]
phase Search
    reads(S.Running.n, S.Running.steps)
    writes(S.Running.n, S.Running.steps)
    transitions(S: Running -> Done, S: Running -> Running)
{
    for r in S.Running {
        n := r.n
        c := r.steps
        for _i in 0..4 {
            if n == 1u64 => stop
            n = if n % 2u64 == 0u64 { n / 2u64 } else { 3u64 * n + 1u64 }
            c += 1u64
        }
        r.n = n
        r.steps = c
        if n == 1u64 {
            S.move_state(r.handle(), Running -> Done, r.n, r.steps)
        }
    }
}
fn main() -> i64 {
    _r := S.spawn_Running(27u64, 0u64)
    run_until_idle(Search)
    for d in S.Done {
        if d.n != 1u64 or d.steps != 111u64 => return 1
    }
    if S.Done.count() != 1 {
        return 2
    }
    0
}
"""


def test_may_not_end_phase_and_moved_values() -> None:
    # 28 wall-less turns, far past the bound, allowed because the phase says so.
    # `move_state` also has to read `r.n` before the row leaves its place.
    proc = _run(SEARCH, "search")
    assert proc.returncode == 0, (proc.returncode, proc.stderr)
    _refused(SEARCH.replace("#[may_not_end]\n", ""), "E5405", "phase `Search`")
    print("[PASS] test_may_not_end_phase_and_moved_values")


def test_phase_arguments_and_snapshots() -> None:
    proc = _run(
        """
table E [cap 4] { state A { v: i32 } }
table F [cap 1] {
    state On { n: i64 }
    state Off { n: i64 }
}
#[may_not_end]
phase Keep(seen: &i64, snap: &Snapshot<E>)
    reads(F.On.n, E.A.v)
    writes(F.On.n, E.A.v)
    transitions(F: On -> On, F: On -> Off)
{
    for f in F.On {
        if f.n == 0 {
            snap = E.snapshot()
            _h := E.spawn_A(2i32)
        }
        if f.n == 1 {
            E.restore(snap)
        }
        seen += E.A.count()
        f.n += 1
        if f.n == 3 => F.move_state(f.handle(), On -> Off, f.n)
    }
}
fn main() -> i64 {
    seen: i64 := 0
    _h := E.spawn_A(1i32)
    snap := E.snapshot()
    _f := F.spawn_On(0i64)
    run_until_idle(Keep(&seen, &snap))
    if seen != 4 => return 1
    0
}
""",
        "args",
    )
    assert proc.returncode == 0, (proc.returncode, proc.stderr)
    print("[PASS] test_phase_arguments_and_snapshots")


SLEEPS = """
cimport "idle.h"

table Job [cap 8] {
    state New { id: i64 }
    state Done { id: i64 }
}

// Files `id` after `ms`, `times` times over.
#[task(cap = 8)]
fn every(id: i64, ms: i64, times: i64) {
    for _ in 0..times {
        task_sleep(ms)
        _ := Job.spawn_New(id)
    }
}

// Woken by a descriptor: three bytes, then its end.
#[task(cap = 2)]
fn listen(fd: i64) {
    for _ in 0..4 {
        task_readable(fd)
        b: i64 := idle_read(fd)
        if b >= 0 {
            _ := Job.spawn_New(b)
        }
    }
}

// A phase takes what the tasks file, and starts one more of them.
phase Handle
    reads(Job.New.id)
    transitions(Job: New -> Done)
{
    for j in Job.New {
        if j.id == 1 => every_spawn(5, 20, 1)
        Job.move_state(j.handle(), New -> Done, j.id)
    }
}

fn main() -> i64 {
    every_spawn(1, 30, 1)
    every_spawn(2, 150, 1)
    listen_spawn(idle_child())
    run_until_idle(Handle, every, listen)
    total: i64 := 0
    for j in Job.Done {
        total += j.id
    }
    // 1, 2, 5 from the clocks, 7 three times from the pipe.
    if Job.Done.count() != 6 or total != 29 => return 1
    if every_pending() != 0 or listen_pending() != 0 => return 2
    0
}
"""

SLEEPS_H = """
#include <sys/wait.h>
#include <unistd.h>
/* A child writes the byte 7 three times, 40 ms apart, then closes. */
static inline int64_t idle_child(void) {
    int p[2];
    if (pipe(p) != 0) return -1;
    if (fork() == 0) {
        close(p[0]);
        for (int i = 0; i < 3; i++) {
            usleep(40000);
            unsigned char b = 7;
            if (write(p[1], &b, 1) != 1) _exit(9);
        }
        _exit(0);
    }
    close(p[1]);
    return p[0];
}
static inline int64_t idle_read(int64_t fd) {
    unsigned char b;
    return read((int)fd, &b, 1) == 1 ? b : -1;
}
"""


def test_tasks_wake_phases_and_the_program_sleeps() -> None:
    if os.name == "nt":
        print("[SKIP] test_tasks_wake_phases_and_the_program_sleeps (POSIX pipes)")
        return
    with tempfile.TemporaryDirectory(prefix="zc_idle_sleep_") as td:
        (Path(td) / "idle.h").write_text(SLEEPS_H)
        src = Path(td) / "sleeps.zc"
        src.write_text(SLEEPS)
        exe = Path(td) / "sleeps.exe"
        rc, _, _, _ = compile_source(SLEEPS, filename=str(src), out_bin=str(exe), opt="O2", strict_syntax=True)
        assert rc == 0, "compile failed"
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.monotonic()
        proc = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30, check=False)
        wall = time.monotonic() - start
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
    assert proc.returncode == 0, (proc.returncode, proc.stderr)
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    # 150 ms of waiting; a program that polled would burn about as much CPU.
    assert wall >= 0.14, wall
    assert cpu < wall / 2, (cpu, wall)
    print(f"[PASS] test_tasks_wake_phases_and_the_program_sleeps (waited {wall:.3f} s, cpu {cpu * 1000:.1f} ms)")


def main() -> int:
    test_ring_runs_until_every_state_is_left()
    test_cycle_without_a_wall_is_refused()
    test_wall_that_may_see_no_row_is_refused()
    test_cycle_hidden_in_a_callee_traps()
    test_phase_body_must_end()
    test_phase_defer_runs_and_arrays_compile()
    test_may_not_end_phase_and_moved_values()
    test_phase_arguments_and_snapshots()
    test_tasks_wake_phases_and_the_program_sleeps()
    print("\nALL run_until_idle TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
