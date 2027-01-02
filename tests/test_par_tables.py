#!/usr/bin/env python3
"""A table is shared by every thread, and no proof separates its rows: `par for`,
`par reduce` and `parallel` refuse a change to one, also through a called function.
Reading stays allowed, and so do two branches that use different tables."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from zclang.driver import compile_source  # noqa: E402
from zclang.errors import ZcError  # noqa: E402

HEAD = '''
import "std/io"

table T [cap 1000] { x: i64 }
table U [cap 1000] { x: i64 }

fn bump() -> i64 {
    for e in T { e.x += 1 }
    0
}

fn deeper() -> i64 { bump() }
'''

# (name, the body of `main` or what follows HEAD, words of the refusal)
REFUSED = [
    ("column write", "par for i in 0..100 { for e in T { e.x += 1 } }", "`e.x = ...`"),
    ("row from a handle", "h := T.spawn(0)\n par for i in 0..100 { v := T.get(h)\n v.x += 1 }", "`v.x = ...`"),
    ("neighbouring column only", "par for i in 0..100 { for e in T { e.x = i } }", "change `T`"),
    ("spawn", "par for i in 0..100 { _ := T.spawn(i) }", "`T.spawn(...)`"),
    ("delete", "h := T.spawn(0)\n par for i in 0..100 { T.delete(h) }", "`T.delete(...)`"),
    ("through a function", "par for i in 0..100 { _ := bump() }", "(through `bump`)"),
    ("through two", "par for i in 0..100 { _ := deeper() }", "(through `deeper` -> `bump`)"),
    ("through a function written later", "par for i in 0..100 { _ := later() }\n 0\n}\nfn later() -> i64 {\n for e in T { e.x = 1 }", "(through `later`)"),
    ("reduction", "t := par reduce(+) i in 0..100 { _ := bump()\n i }\n print_i64(\"t\", t)", "par reduce(+)"),
    ("both branches", "const s := i64[..][1]\n let (a, b): (i64, i64) = parallel(bump(), deeper(), s)", "one branch changes `T`"),
    ("one writes, one reads", "const s := i64[..][1]\n let (a, b): (i64, i64) = parallel(bump(), T.count(), s)", "one branch changes `T`"),
]

ALLOWED = '''
fn total() -> i64 {
    s := 0
    for e in T { s += e.x }
    s
}

fn fill_u() -> i64 {
    for e in U { e.x += 1 }
    1
}

fn main() -> i64 {
    h := T.spawn(3)
    _ := T.spawn(4)
    _ := U.spawn(0)
    a := [0i64; 100]
    par for i in 0..100 {
        v := T.get(h)
        v = T.get(h)
        a[i] = v.x + T.count() + total()
    }
    r := par reduce(+) i in 0..100 { a[i] + total() }
    const s := i64[..][1]
    let (x, y): (i64, i64) = parallel(bump(), fill_u(), s)
    let (p, q): (i64, i64) = parallel(total(), T.count(), s)
    print_i64("r", r)
    print_i64("n", x + y + p + q)
    0
}
'''


def main() -> int:
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for i, (name, body, words) in enumerate(REFUSED):
            source = HEAD + "\nfn main() -> i64 {\n " + body + "\n 0\n}\n"
            try:
                compile_source(source, filename=f"{tmp}/r{i}.zc", out_bin=f"{tmp}/r{i}", cc="auto")
                why = "it compiled"
            except ZcError as exc:
                why = str(exc)
            if "E5101" not in why or words not in why:
                print(f"[FAIL] {name}: {why[:600]}")
                failed += 1
        out = f"{tmp}/ok"
        compile_source(HEAD + ALLOWED, filename=out + ".zc", out_bin=out, cc="auto")
        run = subprocess.run([out], capture_output=True, text=True, timeout=60)
        got = [int(line.split()[-1]) for line in run.stdout.split("\n") if line]
        # T holds 3 and 4: total 7, count 2; each a[i] is 3 + 2 + 7
        if run.returncode != 0 or got != [1900, 12]:
            print(f"[FAIL] reading and separate tables: {got} {run.stderr[-300:]}")
            failed += 1
    if not failed:
        print(f"[PASS] {len(REFUSED)} table races refused, reads and separate tables accepted")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
