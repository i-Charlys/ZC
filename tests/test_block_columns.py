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

# Only loops that blocks run faster: sums of one column, and `+=` of a constant.
LOOPS = """
import "std/io"

table U [cap 70000] {
    state A { x: i64, y: i64, k: i64 }
    state B { x: i64 }
}

fn main() -> i64 {
    for i in 0..69000 { _ := U.spawn_A(i % 200, 1000000 + i % 50, i % 9) }
    for i in 0..500 { _ := U.spawn_B(-i) }
    s := 0
    for e in U.A { s += e.x }
    for e in U.B { s += e.x * 7 }
    print_i64("start", s)
    for e in U.A { e.x += 1 }
    for e in U.A { e.x -= 100; e.y += 100000 }
    for e in U.A { if e.k == 3 { s += e.y } }
    for e in U.A { if e.y > 1100010 { s += 1 } }
    print_i64("added", s)
    // bases move far: new windows, then the values read back
    for e in U.B { e.x += 9223372036854775000 }
    for e in U.B { s = s +% e.x *% 7 }
    for e in U.A { e.y += -5000000000000 }
    for e in U.A { s = s +% e.y }
    print_i64("end", s)
    0
}
"""

PHASES = """
import "std/io"

table U [cap 100000] { state A { hp: i64, dmg: i64 } }
table Out [cap 4] { sum: i64 }

phase Hit reads(U.A.hp) writes(U.A.hp) {
    for e in U.A { e.hp -= 3 }
}

phase Total reads(U.A.hp) writes(Out.sum) {
    s := 0
    for e in U.A { s += e.hp }
    for o in Out { o.sum = s }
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
    for e in U.A { e.x += 9223372036854770000 }
    0
}
"""

HEAD = "table T [cap 70000] { x: i64 }\nfn main() -> i64 {\n    h := T.spawn(1)\n"

# 32-bit columns: `+=` (unsigned wraps), and sums that widen to i64.
NARROW = """
import "std/io"

table U [cap 70000] { state A { age: u32, hp: i32 } }

fn main() -> i64 {
    for i in 0..69000 { _ := U.spawn_A(4294967000u32, (i % 300) as i32 - 100i32) }
    for _t in 0..9 {
        for e in U.A { e.age += 100u32; e.hp -= 2i32 }
        for e in U.A { e.hp = e.hp +% 2000000000i32 }
        for e in U.A { e.hp = e.hp -% 2000000000i32 }
    }
    a := 0
    h := 0
    for e in U.A { a += e.age as i64; h += e.hp as i64 }
    n := 0
    for e in U.A { if e.hp > 100i32 { n += 1 } }
    print_i64("age", a)
    print_i64("hp", h)
    print_i64("over", n)
    for e in U.A { e.hp += 2147483600i32 }
    0
}
"""

# A `const` in a loop is as fixed as a local: the block is still settled whole.
CONSTS = """
import "std/io"

const K: i64 = 3
const L: i64 = 100

table U [cap 70000] { state A { x: i64 } }

fn main() -> i64 {
    for i in 0..69000 { _ := U.spawn_A(i % 200) }
    for e in U.A { e.x += K }
    s := 0
    for e in U.A { if e.x > L { s += e.x } }
    print_i64("s", s)
    0
}
"""

# name -> (program, part of the reason)
REFUSED = {
    # the second loop goes by situations, which block writes would not tell
    "situations elsewhere": (
        "table T [cap 70000] { x: i64, k: u32 }\n"
        "phase Add reads(T.x) writes(T.x) { for e in T { e.x += 1 } }\n"
        "phase Wrap reads(T.k, T.x) writes(T.k) { for e in T { e.k = e.k *% 5u32 } }\n"
        "fn main() -> i64 {\n    _ := T.spawn(1, 2u32)\n    run_phases(Add, Wrap)\n    0\n}\n",
        "distinct situation",
    ),
    # blocks would walk these rows, more slowly than a plain array
    "written row by row": (HEAD + "    for e in T { if e.x > 5 { e.x = 5 } }\n    0\n}\n", "goes through its rows"),
    "read row by row": (
        HEAD + "    s := 0\n    for e in T { s = s *% 31 +% e.x }\n    for e in T { s += e.x }\n    0\n}\n",
        "goes through its rows",
    ),
    "handle": (HEAD + "    _ := T.delete(h)\n    0\n}\n", "more than spawn, count and `for`"),
    "call in loop": (
        "table T [cap 70000] { x: i64 }\nfn see(v: i64) -> i64 { v }\n"
        "fn main() -> i64 {\n    _ := T.spawn(1)\n    for e in T { e.x = see(e.x) }\n    0\n}\n",
        "goes through its rows",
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
        for name, program, extra in (
            ("loops", LOOPS, ()), ("phases", PHASES, ()), ("phases, no situations", PHASES, ("--no-situations",)),
            ("trap", TRAP, ()), ("narrow", NARROW, ()), ("consts", CONSTS, ()),
        ):
            chosen = zc(program, d, "--dump-columns", *extra).stdout
            if ": blocks" not in chosen:
                failed.append(f"{name}: no column went to blocks: {chosen.strip()}")
            blocks, plain = run(program, d, *extra), run(program, d, "--no-block-columns", *extra)
            if blocks != plain:
                failed.append(f"{name}: blocks {blocks} != plain {plain}")
            if name == "trap" and blocks[0] == 0:
                failed.append("trap: the overflow did not stop the program")
            if name == "consts":
                zc(program, d, "--emit-c", str(d / "consts.c"))
                code = (d / "consts.c").read_text(encoding="utf-8")
                if "zc_col_try_add" not in code or "zc_col_match_range" not in code:
                    failed.append("consts: a loop over blocks walks its rows")
        for name, (program, why) in REFUSED.items():
            got = zc(program, d, "--dump-columns")
            if why not in got.stdout or ": blocks" in got.stdout:
                failed.append(f"{name}: expected plain because {why!r}, got {got.stdout.strip()} {got.stderr[-600:]}")
    for line in failed:
        print("[FAIL]", line)
    if not failed:
        print("[PASS] block columns: same output as plain columns; refused where bytes are copied or threads meet")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
