"""Four correct ordinary programs that ZC used to refuse, each next to a wrong
one that must stay refused, or stop with a message rather than crash."""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

INTERP = """fn run(const code: u64[]) -> i64 {
    acc := 0
    pc := 0
    while pc < code.len {
        op := code[pc]
        switch op & 3u64 {
            0u64 => { acc += 1 }
            1u64 => { if (op & 4u64) != 0u64 { SKIP } }
            _ => { acc += 2 }
        }
        STEP
    }
    acc
}
fn main() -> i64 {
    code := [0u64, 5u64, 2u64, 0u64, 2u64]
    if run(code[0..5]) != 4 { return 1 }
    0
}
"""

ARRAYS = """const W: i64 := 16
struct S { a: [u8; W * 4] }
fn main() -> i64 {
    n := 4
    a := [0u8; SIZE]
    s := S { a: [0u8; 64] }
    if a.len + s.a.len != 6208 { return n }
    0
}
"""

ENUMS = """enum K { Round(f64), Box(f64, f64) }
enum List { Nil, Cons(i64, List) }
fn fill(all: K[]) -> i64 {
    for i in 0..all.len {
        all[i] = if (i & 1) == 0 { K.Round(1.0) } else { K.Box(2.0, 3.0) }
    }
    all.len
}
fn cells(const xs: i64[]) -> i64 {
    n := 0
    for i in 0..CELLS {
        switch List.Cons(1, List.Nil) {
            List.Cons(v, _) => { n += v }
            List.Nil => {}
        }
    }
    n
}
fn main() -> i64 {
    all := [K.Round(0.0); 5]
    if fill(all[0..5]) != 5 { return 1 }
    xs := [1, 2]
    if cells(xs[0..2]) < 2 { return 2 }
    0
}
"""

# A binary search tree kept in a slice, with no depth budget.
TREE = """struct Node { key: i64, l: i32, r: i32 }
fn insert(pool: Node[], t: i32, n: i32) -> i32 {
    if t < 0i32 { return n }
    at := i64(t)
    if pool[i64(n)].key < pool[at].key {
        pool[at].l = insert(pool, NEXT, n)
    } else {
        pool[at].r = insert(pool, pool[at].r, n)
    }
    t
}
fn walk(const pool: Node[], t: i32, h: &i64) {
    if t < 0i32 { return }
    walk(pool, pool[i64(t)].l, &h)
    h = h * 10 + pool[i64(t)].key
    walk(pool, pool[i64(t)].r, &h)
}
fn contains(const pool: Node[], root: i32, key: i64) -> bool {
    t := root
    while t >= 0i32 {
        if pool[i64(t)].key == key { stop }
        t = LINK
    }
    t >= 0i32
}
fn main() -> i64 {
    keys := [4, 2, 6, 1, 3]
    pool := [Node { key: 0, l: -1i32, r: -1i32 }; 5]
    root := -1i32
    for i in 0..5 {
        pool[i] = Node { key: keys[i], l: -1i32, r: -1i32 }
        root = insert(pool[0..5], root, i32(i))
    }
    BREAK_TREE
    h := 0
    walk(pool[0..5], root, &h)
    if h != 12346 { return 1 }
    BREAK_LATE
    if !contains(pool[0..5], root, 1) || contains(pool[0..5], root, 9) { return 2 }
    0
}
"""
LINK = "if key < pool[i64(t)].key { pool[i64(t)].l } else { pool[i64(t)].r }"

# A terminating recursion far deeper than any stack, on the main thread.
DEEP = """fn down(n: i64) -> i64 {
    if n <= 0 { return 0 }
    r := down(n - 1)
    (r *% 31) ^ down(n - 1)
}
fn main() -> i64 { if down(100000000) == 5 { return 2 } 0 }
"""


def build(source: str, work: Path):
    (work / "p.zc").write_text(source)
    return subprocess.run(
        [sys.executable, "-B", "-m", "zclang", str(work / "p.zc"), "-o", str(work / "p")],
        cwd=ROOT, capture_output=True, text=True,
    )


def fill(template: str, **parts: str) -> str:
    for mark, text in parts.items():
        template = template.replace(mark, text)
    return template


def test_ordinary_programs_accepted():
    interp = dict(SKIP="pc += i64(op & 3u64)", STEP="pc += 1")
    tree = dict(NEXT="pool[at].l", LINK=LINK, BREAK_TREE="", BREAK_LATE="")
    runs = [fill(INTERP, **interp), fill(ARRAYS, SIZE="512 * (W - 4)"), fill(ENUMS, CELLS="4"),
            fill(TREE, **tree)]
    refused = [
        ("E5001", fill(INTERP, **dict(interp, SKIP="pc -= 1"))),
        ("E5001", fill(INTERP, **dict(interp, SKIP="pc += i64(op)"))),
        ("E5001", fill(INTERP, **dict(interp, STEP="pc += 0"))),
        ("E1005", fill(ARRAYS, SIZE="n * 2")),
        ("E1005", fill(ARRAYS, SIZE="W - 16")),
        ("E1005", fill(ARRAYS, SIZE="2u64 * 3")),
        ("E5001", fill(ENUMS, CELLS="xs[0]")),  # cells without a bound
        ("E5001", fill(TREE, **dict(tree, NEXT="t"))),
        ("E5001", fill(TREE, **dict(tree, NEXT="t + 1i32"))),
        ("E5001", fill(TREE, **dict(tree, LINK="t"))),
        ("E5001", fill(TREE, **dict(tree, LINK="root"))),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for source in runs:
            built = build(source, work)
            assert built.returncode == 0, built.stderr
            assert subprocess.run([str(work / "p")], timeout=20).returncode == 0, source
        for code, source in refused:
            built = build(source, work)
            assert built.returncode != 0 and code in built.stderr, (code, source, built.stderr)
        # A tree that became a cycle stops with a message, in both kinds of walk.
        cycle = fill(TREE, **dict(tree, BREAK_TREE="pool[1].l = 1i32"))
        spin = fill(TREE, **dict(tree, BREAK_LATE="pool[1].l = 1i32"))
        for source, said in ((cycle, "comes back to an index"), (spin, "more stored indices")):
            built = build(source, work)
            assert built.returncode == 0, built.stderr
            run = subprocess.run([str(work / "p")], capture_output=True, text=True, timeout=20)
            assert run.returncode != 0 and said in run.stderr, (said, run.returncode, run.stderr)
        if sys.platform.startswith("linux"):
            assert build(DEEP, work).returncode == 0
            run = subprocess.run([str(work / "p")], capture_output=True, text=True, timeout=60)
            assert "recursion too deep for the stack" in run.stderr, (run.returncode, run.stderr)




def test_element_is_not_copied_only_when_nothing_can_change_it():
    program = """struct Row { a: i64, b: i64 }
fn first(const rows: Row[], other: Row[]) -> i64 {
    r := rows[0]
    WRITE
    r.a
}
fn main() -> i64 {
    rows := [Row { a: 1, b: 2 }; 2]
    if first(rows[0..2], rows[0..2]) != 1 { return 1 }
    0
}
"""
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for write, borrowed in (("", True), ("other[0].a = 7", False), ("mine := rows[1]\n    mine.a = r.b", False)):
            source = program.replace("WRITE", write)
            (work / "p.zc").write_text(source)
            built = subprocess.run(
                [sys.executable, "-B", "-m", "zclang", str(work / "p.zc"), "--emit-c", str(work / "p.c")],
                cwd=ROOT, capture_output=True, text=True,
            )
            assert built.returncode == 0, built.stderr
            assert ("*zc_ref_" in (work / "p.c").read_text()) == borrowed, write


if __name__ == "__main__":
    test_ordinary_programs_accepted()
    print("ok test_ordinary_programs_accepted")
    test_element_is_not_copied_only_when_nothing_can_change_it()
    print("ok test_element_is_not_copied_only_when_nothing_can_change_it")
