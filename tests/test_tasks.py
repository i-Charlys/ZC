#!/usr/bin/env python3
"""`#[task]`: a function that waits runs as table rows and behaves like the function."""

from __future__ import annotations

import os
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

@ECHO_TASK@
fn main() -> i32 {
    _ := Log.spawn_One(0, 0)
    for id in 1..=3 { worker_spawn(id, 10) }
    check(worker_pending() == 3)
    worker_run_virtual()
    for r in Log.One { check(r.sum == 205 * 6 && r.steps == 3) }
    // The same tasks again on the real clock, and one woken by a descriptor.
    for id in 1..=3 { worker_spawn(id, 10) }
    worker_run()
@ECHO_RUN@    0
}
"""

# Descriptor waits are POSIX only.
CONTROL_FLOW = CONTROL_FLOW.replace("@ECHO_TASK@", "" if os.name == "nt" else """#[task]
fn echo(fd: i64) {
    task_readable(fd)
    note(i64(getchar()))
}
""").replace("@ECHO_RUN@", """    for r in Log.One { check(r.sum == 205 * 12 && r.steps == 6) }
    check(worker_pending() == 0)
""" if os.name == "nt" else """    echo_spawn(0)
    echo_run()
    for r in Log.One { check(r.sum == 205 * 12 + 65 && r.steps == 7) }
    check(worker_pending() == 0 && echo_pending() == 0)
""")

# What wakes a waiting row, as poll(POLLIN) would: data, end of file, a regular
# file or a bad number at once, and a descriptor closed under the waiter.
DESCRIPTORS_H = r"""
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>
#include "zc_task.h"
static int d_write_end[1024];
static inline int64_t d_pipe(void) {
    int p[2];
    if (pipe(p) != 0) return -1;
    d_write_end[p[0]] = p[1];
    return p[0];
}
static inline void d_send(int64_t fd, int64_t byte) {
    unsigned char b = (unsigned char)byte;
    if (write(d_write_end[fd], &b, 1) != 1) _exit(9);
}
static inline void d_end(int64_t fd) { close(d_write_end[fd]); }
static inline void d_close(int64_t fd) { close((int)fd); }
static inline int64_t d_file(void) { return fileno(tmpfile()); }
static int d_old_end = -1;
/* Same number, new pipe; the old one stays open through a copy. */
static inline void d_reuse(int64_t fd) {
    int p[2];
    d_old_end = d_write_end[fd];
    if (dup((int)fd) < 0 || close((int)fd) != 0 || pipe(p) != 0) _exit(9);
    if (p[0] != (int)fd && (dup2(p[0], (int)fd) < 0 || close(p[0]) != 0)) _exit(9);
    d_write_end[fd] = p[1];
}
static inline void d_old(void) {
    if (write(d_old_end, "c", 1) != 1) _exit(9);
}
/* A child that waits on its own must not take its parent's report. */
static inline int64_t d_fork(void) {
    int p[2], status = 0;
    if (pipe(p) != 0) return 0;
    zc_task_clear(15);
    zc_task_await(15, p[0], 7);
    if (write(p[1], "x", 1) != 1) return 0;
    pid_t child = fork();
    if (child == 0) {
        zc_task_idle(15, zc_task_now_ms() + 1000);
        _exit(zc_task_next(15) == 7 ? 0 : 1);
    }
    if (waitpid(child, &status, 0) != child || status != 0) return 0;
    int64_t from = zc_task_now_ms();
    zc_task_idle(15, from + 1000);
    return zc_task_next(15) == 7 && zc_task_now_ms() - from < 50;
}
static inline int64_t d_read(int64_t fd) { /* the byte, -1 at the end, -2 on error */
    unsigned char b;
    long n = read((int)fd, &b, 1);
    return n == 1 ? b : n == 0 ? -1 : -2;
}
"""

DESCRIPTORS = """
cimport "descriptors.h"
extern "C" {
    fn abort()
}
fn check(ok: bool) { if !ok { abort() } }
table Got [cap 64] { state One { who: i64, value: i64 } }

// `who` 0 feeds and closes; the others read. All are rows of one run.
#[task(cap = 16)]
fn reader(who: i64, fd: i64, times: i64, stream: i64, closed: i64, reused: i64) {
    if who == 0 {
        task_sleep(5)
        d_send(fd, 1)
        d_send(fd, 2)
        d_send(stream, 10)
        d_reuse(reused)
        task_sleep(150)
        d_old()
        task_sleep(150)
        d_send(reused, 33)
        task_sleep(5)
        d_send(stream, 20)
        d_close(closed)
        task_sleep(5)
        d_end(stream)
        return
    }
    for _ in 0..times {
        task_readable(fd)
        _ := Got.spawn_One(who, d_read(fd))
    }
}

#[task(cap = 4)]
fn other(fd: i64) {
    task_readable(fd)
    _ := Got.spawn_One(6, d_read(fd))
}

fn main() -> i32 {
    both := d_pipe()
    stream := d_pipe()
    closed := d_pipe()
    late := d_pipe()
    reused := d_pipe()
    reader_spawn(1, both, 1, 0, 0, 0)
    reader_spawn(2, both, 1, 0, 0, 0)
    reader_spawn(3, stream, 3, 0, 0, 0)
    reader_spawn(4, d_file(), 1, 0, 0, 0)
    reader_spawn(5, 999, 1, 0, 0, 0)
    reader_spawn(7, closed, 1, 0, 0, 0)
    reader_spawn(8, reused, 1, 0, 0, 0)
    reader_spawn(0, both, 0, stream, closed, reused)
    reader_run()
    d_send(late, 42)
    other_spawn(late)
    other_run()
    totals: [i64; 16] := [0; 16]
    rows: [i64; 16] := [0; 16]
    for g in Got.One {
        totals[usize(g.who)] += g.value
        rows[usize(g.who)] += 1
    }
    check(totals[1] + totals[2] == 3 && rows[1] == 1 && rows[2] == 1)
    check(totals[3] == 10 + 20 - 1 && rows[3] == 3)
    check(totals[4] == -1 && totals[5] == -2 && totals[7] == -2 && totals[6] == 42)
    check(totals[8] == 33 && rows[8] == 1)
    check(d_fork() == 1)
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


# Every other accepted shape. The expected numbers are worked out here, value by
# value, as the per-source program would reach them.
EACH = [4, 4, 4, 4, 4, 0]  # the last source receives nothing


def _fed() -> list:
    return [(slot // 4, (slot * 13 + 5) % 17 - 6) for slot in ((m * 7) % 20 for m in range(20))]


def _shapes_program() -> str:
    fed = _fed()
    own = [[v for src, v in fed if src == s] for s in range(6)]
    values = [v for _, v in fed]
    sums = [sum(sum(own[s]) for s in range(6) if s % 2 == g) for g in (0, 1)]
    want = {
        "r.hi": max([-50, *values]),
        "r.lo": min([1000, *values]),
        "r.positive": sum(1 for v in values if v > 0),
        "r.by[0]": sum(v for v in values if v % 2 == 0),
        "r.by[1]": sum(v for v in values if v % 2 == 1),
        "r.groups[0]": sums[0],
        "r.groups[1]": sums[1],
        "r.best": max([50, *values]),  # the starting number wins, through two stages
        "r.bare": 77,  # a task that receives nothing still ends with its starting number
    }
    checks = "\n".join(f"        check({place} == {value})" for place, value in want.items())
    spawns = "\n".join(
        f"    {name}_spawn({s}, {n})" for s, n in enumerate(EACH)
        for name in ("highest", "lowest", "positives", "keyed", "part", "peak")
    )
    sends = "\n".join(
        f"    {name}_send({s}, {v})" for s, v in fed
        for name in ("highest", "lowest", "positives", "keyed", "part", "peak")
    )
    loop = "for _ in 0..each {\n        v: i64 := task_recv()\n        "
    return PRELUDE + f"""
table Out [cap 1] {{ state One {{ hi: i64, lo: i64, positive: i64, by: [i64; 2], groups: [i64; 2], best: i64, bare: i64 }} }}

#[task]
fn highest(id: i64, each: i64) {{
    best: i64 := -50
    {loop}best = max(best, v)
    }}
    for r in Out.One {{ r.hi = max(r.hi, best) }}
}}

#[task]
fn lowest(id: i64, each: i64) {{
    low: i64 := 1000
    {loop}if v < low {{ low = v }}
    }}
    for r in Out.One {{ if low < r.lo {{ r.lo = low }} }}
}}

#[task]
fn positives(id: i64, each: i64) {{
    n: i64 := 0
    {loop}if v > 0 {{ n += 1 }}
    }}
    for r in Out.One {{ r.positive += n }}
}}

#[task]
fn keyed(id: i64, each: i64) {{
    {loop}for r in Out.One {{ r.by[usize(v & 1)] += v }}
    }}
}}

#[task]
fn part(id: i64, each: i64) {{
    sum: i64 := 0
    {loop}sum += v
    }}
    group_send(id & 1, sum)
}}

#[task]
fn group(g: i64, members: i64) {{
    total: i64 := 0
    for _ in 0..members {{
        s: i64 := task_recv()
        total += s
    }}
    for r in Out.One {{ r.groups[usize(g)] += total }}
}}

#[task]
fn peak(id: i64, each: i64) {{
    best: i64 := 50
    {loop}best = max(v, best)
    }}
    top_send(0, best)
}}

#[task]
fn top(key: i64, members: i64) {{
    best: i64 := -99
    for _ in 0..members {{
        s: i64 := task_recv()
        best = max(best, s)
    }}
    for r in Out.One {{ r.best = max(r.best, best) }}
}}

#[task]
fn empty(id: i64, each: i64) {{
    best: i64 := 77
    {loop}best = max(best, v)
    }}
    for r in Out.One {{ r.bare = max(r.bare, best) }}
}}

fn main() -> i32 {{
    _ := Out.spawn_One(-1000, 1000, 0, [0; 2], [0; 2], -1000, -1000)
    empty_spawn(0, 0)
    group_spawn(0, 3)
    group_spawn(1, 3)
    top_spawn(0, 6)
{spawns}
{sends}
    check(part_pending() == 0 && group_pending() == 0 && top_pending() == 0 && keyed_pending() == 0)
    for r in Out.One {{
{checks}
    }}
    0
}}
"""


def receiving(loop: str, after: str = "for r in Out.One { r.total += sum }", start: str = "0") -> str:
    return (
        "table Out [cap 1] { state One { total: i64 } }\n"
        f"#[task]\nfn s(id: i64, each: i64) {{\n    sum: i64 := {start}\n    for _ in 0..each {{\n"
        f"        v: i64 := task_recv()\n        {loop}\n    }}\n    {after}\n}}\n"
    )


def two_stages(inside: str) -> str:
    return receiving("sum += v", "t_send(id & 1, sum)") + (
        "#[task]\nfn t(g: i64, members: i64) {\n    all: i64 := 0\n    for _ in 0..members {\n"
        f"        x: i64 := task_recv()\n        {inside}\n    }}\n    for r in Out.One {{ r.total += all }}\n}}\n"
    )


REJECTED = {
    "a decision on the running total": receiving("if sum < 10 { sum += v }"),
    "a total that depends on the order": receiving("sum += v - sum"),
    "a delta that needs another parameter": receiving("sum += v * each"),
    "a total overwritten, not added": receiving("sum += v", "for r in Out.One { r.total = sum }"),
    "a maximum then added": receiving("sum = max(sum, v)"),
    "a sum that does not start at 0": receiving("sum += v", start="1"),
    "a second stage with another operation": two_stages("all = max(all, x)"),
    "a second stage that filters subtotals": two_stages("if x > 0 { all += x }"),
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
        if os.name != "nt":
            (Path(td) / "descriptors.h").write_text(DESCRIPTORS_H)
            (Path(td) / "d.zc").write_text(DESCRIPTORS)
            rc, _, _, _ = compile_source(DESCRIPTORS, filename=str(Path(td) / "d.zc"), out_bin=str(exe), opt="O2")
            assert rc == 0, "compile failed"
            run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
            assert run.returncode == 0, f"descriptor waits: rc={run.returncode} {run.stderr}"
        build(RECEIVE, exe)
        run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
        assert run.returncode == 0, f"receiving program failed: rc={run.returncode} {run.stderr}"
        build(_shapes_program(), exe)
        run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)
        assert run.returncode == 0, f"a delta differs from the per-source program: rc={run.returncode} {run.stderr}"
        listed = "\n".join(walls(parse_source(RECEIVE, filename="t.zc")))
        assert "not a wall" in listed and "1 wait(s) written, 1 wall(s)" in listed, listed
        blocked = "\n".join(walls(parse_source(REJECTED["a total that depends on the order"], filename="t.zc")))
        assert "wall: what is counted" in blocked, blocked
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
