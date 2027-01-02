#!/usr/bin/env python3
"""Block columns are a storage choice: a program must print the same with and without.

Also checks the choice itself: what gets blocks, and why the rest stays plain `i64`.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", str(ROOT / "bin" / "zc")]

LOOPS = """
import "std/io"

table U [cap 70000] {
    state A { x: i64, y: i64, k: u32 }
    state B { x: i64 }
}

fn twice(v: i64) -> i64 { v *% 2 }

fn first_over(t: i64) -> i64 {
    for e in U.A { if e.x > t { return e.x } }
    -1
}

fn total() -> i64 {
    s := 0
    for e in U.A { s = s +% e.x +% e.y *% 3 +% e.k as i64 }
    for e in U.B { s = s +% e.x *% 7 }
    s
}

fn main() -> i64 {
    for i in 0..69000 { _ := U.spawn_A(i % 200, 1000000 + i % 50, u32(i % 9)) }
    for i in 0..500 { _ := U.spawn_B(-i) }
    print_i64("start", total())
    // block by block: read, write, condition, continue, two columns at once
    for e in U.A { e.x += 1 }
    for e in U.A {
        if e.k == 3u32 { continue }
        e.y = e.y +% e.x
    }
    print_i64("added", total())
    // values that leave their window: wider, negative, then the extremes
    for e in U.A { if e.k == 1u32 { e.x = e.x * 100000 } }
    for e in U.A { if e.k == 2u32 { e.x = e.x - 5000 } }
    for e in U.A {
        if e.y == 1000007 { e.x = 9223372036854775807 }
        if e.y == 1000009 { e.x = -9223372036854775807 }
    }
    print_i64("wide", total())
    // row by row: a call, a break, a return, a nested loop, a spawn inside
    for e in U.A { e.x = twice(e.x) }
    n := 0
    for e in U.A {
        n += 1
        if n > 1000 { break }
        e.y = n
    }
    print_i64("over", first_over(150))
    m := 0
    for e in U.B {
        for f in U.B { if f.x == e.x { m += 1 } }
    }
    for e in U.B { if e.x > -3 { _ := U.spawn_A(e.x, e.x, 0u32) } }
    print_i64("nested", m)
    print_i64("count", U.count_A() + U.count_B())
    print_i64("end", total())
    0
}
"""

PHASES = """
import "std/io"

table U [cap 100000] { state A { hp: i64, dmg: i64 } }
table Out [cap 4] { sum: i64 }

phase Hit reads(U.A.hp, U.A.dmg) writes(U.A.hp) {
    for e in U.A {
        e.hp = e.hp -% e.dmg
        if e.hp < 0 { e.hp = 100 }
    }
}

phase Total reads(U.A.hp) writes(Out.sum) {
    for o in Out { o.sum = 0 }
    for e in U.A { for o in Out { o.sum = o.sum +% e.hp } }
}

fn main() -> i64 {
    for i in 0..100000 { _ := U.spawn_A(100, i % 7) }
    _ := Out.spawn(0)
    for _t in 0..40 { run_phases(Hit, Total) }
    for o in Out { print_i64("hp", o.sum) }
    0
}
"""

TRAP = """
table U [cap 70000] { state A { x: i64 } }
fn main() -> i64 {
    for i in 0..70000 { _ := U.spawn_A(i) }
    for e in U.A { if e.x == 5000 { e.x = 9223372036854775807 } }
    for e in U.A { e.x += 1 }
    0
}
"""

HEAD = "table T [cap 70000] { x: i64 }\nfn main() -> i64 {\n    h := T.spawn(1)\n"

# name -> (program, part of the reason)
REFUSED = {
    "handle": (HEAD + "    _ := T.delete(h)\n    0\n}\n", "more than spawn, count and `for`"),
    "call in loop": (
        "table T [cap 70000] { x: i64 }\nfn see(v: i64) -> i64 { v }\n"
        "fn main() -> i64 {\n    _ := T.spawn(1)\n    for e in T { e.x = see(e.x) }\n    0\n}\n",
        None,
    ),
    "diff": (HEAD + "    s := T.snapshot()\n    _d := T.diff(s)\n    0\n}\n", "more than spawn"),
    "small": ("table T [cap 100] { x: i64 }\nfn main() -> i64 {\n    _ := T.spawn(1)\n    0\n}\n", "fewer than"),
    "par": (
        "table T [cap 70000] { x: i64 }\nfn scan() -> i64 {\n    s := 0\n    for e in T { s = s +% e.x }\n    s\n}\n"
        "fn main() -> i64 {\n    _ := T.spawn(1)\n    a := [0i64; 64]\n    par for i in 0..64 { a[i] = scan() }\n    0\n}\n",
        "`par` block",
    ),
}


def zc(program: str, d: Path, *flags: str) -> "subprocess.CompletedProcess[str]":
    (d / "p.zc").write_text(program, encoding="utf-8")
    return subprocess.run([*ZC, str(d / "p.zc"), *flags], capture_output=True, text=True, timeout=300)


def run(program: str, d: Path, *flags: str) -> "tuple[int, str]":
    exe = d / ("p.exe" if sys.platform == "win32" else "p")
    cc = zc(program, d, "-o", str(exe), *flags)
    assert cc.returncode == 0, cc.stderr[-3000:]
    got = subprocess.run([str(exe)], capture_output=True, text=True, timeout=120)
    return got.returncode, got.stdout


def main() -> int:
    if sys.platform == "win32":
        print("[SKIP] block columns are not chosen on Windows")
        return 0
    failed = []
    with tempfile.TemporaryDirectory(prefix="zc_blocks_") as td:
        d = Path(td)
        # A phase loop that can run once per situation keeps that, unless situations are off.
        if "once per distinct situation" not in zc(PHASES, d, "--dump-columns").stdout:
            failed.append("phases: situations should keep these columns plain")
        for name, program, extra in (
            ("loops", LOOPS, ()), ("phases", PHASES, ("--no-situations",)), ("trap", TRAP, ()),
        ):
            chosen = zc(program, d, "--dump-columns", *extra).stdout
            if ": blocks" not in chosen:
                failed.append(f"{name}: no column went to blocks: {chosen.strip()}")
            blocks, plain = run(program, d, *extra), run(program, d, "--no-block-columns", *extra)
            if blocks != plain:
                failed.append(f"{name}: blocks {blocks} != plain {plain}")
            if name == "trap" and blocks[0] == 0:
                failed.append("trap: the overflow did not stop the program")
        for name, (program, why) in REFUSED.items():
            got = zc(program, d, "--dump-columns")
            if why is None:
                # A call inside the loop is fine: that loop goes row by row.
                if run(program, d) != run(program, d, "--no-block-columns"):
                    failed.append(f"{name}: differs")
                continue
            if why not in got.stdout or ": blocks" in got.stdout:
                failed.append(f"{name}: expected plain because {why!r}, got {got.stdout.strip()} {got.stderr[-600:]}")
    for line in failed:
        print("[FAIL]", line)
    if not failed:
        print("[PASS] block columns: same output as plain columns; refused where bytes are copied or threads meet")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
