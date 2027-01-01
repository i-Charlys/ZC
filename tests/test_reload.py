#!/usr/bin/env python3
"""`zc_reload`: new code takes over with every table, or nothing changes."""

from __future__ import annotations

import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from zclang.driver import compile_source  # noqa: E402

# One 8-byte record from stdin, unbuffered: what is not read stays in the pipe,
# where the next program finds it.
FEED_H = """
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>
static inline int64_t feed_next(void) {
    unsigned char b[8];
    for (int have = 0; have < 8;) {
        long n = read(0, b + have, (size_t)(8 - have));
        if (n <= 0) return -2;
        have += (int)n;
    }
    int64_t v;
    __builtin_memcpy(&v, b, 8);
    return v;
}
static inline void feed_report(int64_t a, int64_t b, int64_t c, int64_t d) {
    printf("%lld %lld %lld %lld\\n", (long long)a, (long long)b, (long long)c, (long long)d);
}
"""


def program(*, scale: int, next_path: str, extra_column: str = "", second_wait: str = "") -> str:
    zero = ", 0" if extra_column else ""
    return f"""
cimport "zc_reload.h"
cimport "feed.h"

table Log [cap 8] {{ state Open {{ sum: i64, reloads: i64, refused: i64{extra_column} }} }}
table Out [cap 1] {{ state One {{ total: i64 }} }}
incremental view Total := from Out.One sum(total)

// Partial totals and the count of values still expected both live in tables.
#[task]
fn source(id: i64, each: i64) {{
    sum: i64 := 0
    for _ in 0..each {{
        v: i64 := task_recv()
        sum += v * {scale}
    }}
    for r in Out.One {{ r.total += sum }}
}}

// Started by the first program, run by the last one: waiting rows are rows too.
#[task(cap = 4)]
fn later(x: i64) {{
    task_sleep(1){second_wait}
    for r in Out.One {{ r.total += x }}
}}

fn main() -> i32 {{
    if zc_reloaded() {{
        for r in Log.Open {{ r.reloads += 1 }}
    }} else {{
        _ := Log.spawn_Open(0, 0, 0{zero})
        _ := Out.spawn_One(0)
        source_spawn(0, 100)
        later_spawn(1000000)
    }}
    for _ in 0..1000000 {{
        v := feed_next()
        if v == -2 {{ stop }}
        if v == -1 {{
            why := zc_reload("{next_path}")
            for r in Log.Open {{ r.refused = i64(why) }}
            next
        }}
        source_send(0, v)
        for r in Log.Open {{ r.sum += v }}
    }}
    later_run()
    Total.sync()
    for r in Log.Open {{ feed_report(Total.get(0), r.sum, r.reloads * 10 + r.refused, source_pending()) }}
    0
}}
"""


def build(src: str, out: Path) -> None:
    (out.parent / f"{out.name}.zc").write_text(src)
    rc, _, _, _ = compile_source(src, filename=str(out.parent / f"{out.name}.zc"), out_bin=str(out), opt="O2")
    assert rc == 0, f"{out.name}: compile failed"


def main() -> int:
    if os.name == "nt":
        print("OK reload: skipped (POSIX only)")
        return 0
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        (d / "feed.h").write_text(FEED_H)
        build(program(scale=1, next_path="./v2"), d / "v1")
        # v2 counts ten times as much from now on; what v1 counted stays.
        build(program(scale=10, next_path="./other"), d / "v2")
        build(program(scale=1, next_path="./v2", extra_column=", more: i64"), d / "other")

        values = list(range(100))
        feed = [*values[:40], -1, *values[40:70], -1, *values[70:]]
        run = subprocess.run(["./v1"], cwd=d, input=struct.pack(f"{len(feed)}q", *feed), capture_output=True, timeout=30)
        assert run.returncode == 0, f"rc={run.returncode} {run.stderr!r}"
        got = [int(x) for x in run.stdout.split()]
        # 40 values by v1, then v2 (scale 10). v2 refuses `other` (2) and goes on.
        want = [sum(values[:40]) + 10 * sum(values[40:]) + 1000000, sum(values), 12, 0]
        assert got == want, f"got {got}, want {want}"

        # A file that is not there: refused (1), and the same program goes on.
        (d / "v2").unlink()
        run = subprocess.run(["./v1"], cwd=d, input=struct.pack(f"{len(feed)}q", *feed), capture_output=True, timeout=30)
        got = [int(x) for x in run.stdout.split()]
        assert got == [sum(values) + 1000000, sum(values), 1, 0], f"got {got}"
        # Waits cut differently: the waiting rows cannot be handed over.
        build(program(scale=1, next_path="./v2", second_wait="\n    task_sleep(1)"), d / "v2")
        run = subprocess.run(["./v1"], cwd=d, input=struct.pack(f"{len(feed)}q", *feed), capture_output=True, timeout=30)
        got = [int(x) for x in run.stdout.split()]
        assert got == [sum(values) + 1000000, sum(values), 2, 0], f"got {got}"
    print("OK reload: state kept across new code, and refused when the tables differ or the file is missing")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
