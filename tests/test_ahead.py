#!/usr/bin/env python3
"""`ahead(p, decide, then)`: same results as `then(decide().yes)`, and `then` is silent."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", str(ROOT / "bin" / "zc")]

HEAD = """
import "std/io"
import "std/guess"
"""

# The guess holds, the guess fails, the speculation traps and is thrown away,
# a struct as the result.
RUNS = HEAD + """
struct Sum { total: i64, seen: i64 }

fn total(d: const i64[], add: i64) -> Sum {
    t := 0
    for i in 0..len(d) { t += d[i] + add }
    Sum { total: t, seen: len(d) }
}

fn pick(yes: bool) -> i64 { yes ? 7 : 8 }

fn run(d: const i64[], guess: bool, yes: bool) -> i64 {
    r := ahead(Probable { guess: guess }, || Exact { yes: yes }, |y: bool| -> Sum {
        total(d, y ? 1 : 2)
    })
    r.total * 1000 + r.seen
}

fn main() -> i64 {
    a := [3i64; 100]
    d: const i64[] := a[0..100]
    for g in 0..2 {
        for e in 0..2 {
            if run(d, g == 1, e == 1) != (e == 1 ? 400100 : 500100) { return 1 }
        }
    }
    // the guess would divide by zero; the exact answer never runs that
    zero := 0
    r := ahead(Probable { guess: true }, || Exact { yes: false }, |y: bool| -> i64 {
        y ? 100 / zero : 5
    })
    if r != 5 { return 2 }
    p := ahead(Probable { guess: false }, || Exact { yes: true }, |y| pick(y))
    if p != 7 { return 3 }
    for k in 0..200 {
        q := ahead(Probable { guess: k % 3 == 0 }, || Exact { yes: k % 2 == 0 }, |y: bool| -> i64 {
            y ? k : -k
        })
        if q != (k % 2 == 0 ? k : -k) { return 4 }
    }
    print_i64(c"ok", 1)
    0
}
"""

# The exact answer leads into the trap: the program traps, as without `ahead`.
TRAPS = HEAD + """
fn main() -> i64 {
    zero := 0
    for g in 0..2 {
        print_i64(c"guess", g)
        _r := ahead(Probable { guess: g == 0 }, || Exact { yes: true }, |y: bool| -> i64 {
            y ? 100 / zero : 5
        })
    }
    0
}
"""

# name: (program, words the refusal must carry)
REFUSED = {
    "prints": ("""
fn main() -> i64 {
    ahead(Probable { guess: true }, || Exact { yes: true }, |y: bool| -> i64 {
        print_i64(c"early", 1)
        1
    })
}
""", "E5303"),
    "prints through a function": ("""
fn log(x: i64) -> i64 { print_i64(c"early", x); x }
fn work(y: bool) -> i64 { y ? log(1) : 0 }
fn main() -> i64 { ahead(Probable { guess: true }, || Exact { yes: true }, |y| work(y)) }
""", "E5303"),
    "a named function cannot be checked here": ("""
fn work(y: bool) -> i64 { 1 }
fn main() -> i64 { ahead(Probable { guess: true }, || Exact { yes: true }, work) }
""", "as closures"),
    "writes a captured slice": ("""
fn main() -> i64 {
    a := [0i64; 4]
    s: i64[] := a[0..4]
    ahead(Probable { guess: true }, || Exact { yes: true }, |y: bool| -> i64 {
        s[0] = 1
        1
    })
}
""", "cannot take `s`"),
    "the decision writes what follows reads": ("""
fn main() -> i64 {
    a := [0i64; 4]
    s: i64[] := a[0..4]
    view: const i64[] := a[0..4]
    ahead(Probable { guess: true }, || {
        s[0] = 1
        Exact { yes: true }
    }, |y: bool| -> i64 { view[0] })
}
""", "cannot take `s`"),
    "raw": ("""
fn main() -> i64 {
    ahead(Probable { guess: true }, || Exact { yes: true }, |y: bool| -> i64 {
        raw { }
        1
    })
}
""", "E5303"),
    "a column is shared memory": ("""
import "std/col"
fn main() -> i64 {
    switch col_open(8u64) {
        Ok(c) => {
            ahead(Probable { guess: true }, || Exact { yes: true }, |y: bool| -> i64 {
                _p := col_push(c, 1)
                1
            })
        }
        Err(_) => 1
    }
}
""", "E5303"),
    "a table": ("""
table Seen [cap 4] { state One { n: i64 } }
fn main() -> i64 {
    ahead(Probable { guess: true }, || Exact { yes: true }, |y: bool| -> i64 {
        for r in Seen.One { r.n += 1 }
        1
    })
}
""", "E5303"),
    "returns a view": ("""
fn main() -> i64 {
    a := [0u8; 4]
    d: const u8[] := a[0..4]
    r := ahead(Probable { guess: true }, || Exact { yes: true }, |y: bool| -> const u8[] { d })
    len(r)
}
""", "a value of its own"),
    "a Probable does not decide": ("""
fn main() -> i64 {
    p := Probable { guess: true }
    ahead(p, || p, |y: bool| -> i64 { 1 })
}
""", "E2001"),
    "an Exact is not a guess": ("""
fn main() -> i64 {
    ahead(Exact { yes: true }, || Exact { yes: true }, |y: bool| -> i64 { 1 })
}
""", "starts from a `Probable`"),
    "a Probable is not an Exact": ("""
fn act(e: Exact) -> i64 { e.yes ? 1 : 0 }
fn main() -> i64 { act(Probable { guess: true }) }
""", "E2001"),
}


def build(d: Path, name: str, source: str) -> subprocess.CompletedProcess:
    path = d / f"{name}.zc"
    path.write_text(source, encoding="utf-8")
    return subprocess.run(
        ZC + [str(path), "-o", str(d / name)], capture_output=True, text=True, timeout=300
    )


def main() -> int:
    failed = []
    with tempfile.TemporaryDirectory(prefix="zc_ahead_") as td:
        d = Path(td)
        cc = build(d, "runs", RUNS)
        if cc.returncode != 0:
            print("[FAIL] ahead does not build:", cc.stderr[-2000:])
            return 1
        got = subprocess.run([str(d / "runs")], capture_output=True, text=True, timeout=120)
        if got.returncode != 0 or "ok: 1" not in got.stdout:
            failed.append(f"runs: exit {got.returncode} {got.stdout[-200:]} {got.stderr[-400:]}")
        cc = build(d, "traps", TRAPS)
        if cc.returncode != 0:
            failed.append(f"traps does not build: {cc.stderr[-800:]}")
        else:
            got = subprocess.run([str(d / "traps")], capture_output=True, text=True, timeout=60)
            # the thread ahead gives up without a word; the trap is reported once
            if got.returncode == 0 or got.stderr.count("zclang runtime trap") != 1:
                failed.append(f"traps: exit {got.returncode} {got.stdout!r} {got.stderr!r}")
        for i, (name, (source, words)) in enumerate(REFUSED.items()):
            cc = build(d, f"refused{i}", HEAD + source)
            if cc.returncode == 0 or words not in cc.stderr + cc.stdout:
                failed.append(f"{name}: exit {cc.returncode}, no {words!r}: {cc.stderr[-400:]}")
    for f in failed:
        print("[FAIL]", f)
    if failed:
        return 1
    print(f"[PASS] ahead: right and wrong guesses, trap kept silent, {len(REFUSED)} programs refused")
    return 0


if __name__ == "__main__":
    sys.exit(main())
