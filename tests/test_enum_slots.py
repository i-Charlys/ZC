#!/usr/bin/env python3
"""A data enum whose variants agree on the type at each payload position is laid out
as one struct in C, the others keep a union. Whole structs holding either kind must
come back from a slice exactly as they were stored, with both compilers."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]

PROGRAM = """import "std/io"

struct Pair {
    a: i64
    b: i64
}

// same type at each position
enum Same { One(f64), Two(f64, f64), Three(f64, f64, i64), None }
// two types at the first position
enum Mixed { Int(i64), Real(f64, i64), Small(i32), Both(Pair) }
enum Nested { Leaf(Pair), Fork(Pair, Same) }

struct Item {
    s: Same
    m: Mixed
    n: Nested
    tag: i64
}

fn same(k: i64) -> Same {
    x := f64(k) + 0.5
    if k % 4 == 0 { Same.One(x) }
    else if k % 4 == 1 { Same.Two(x, x * 2.0) }
    else if k % 4 == 2 { Same.Three(x, x * 3.0, k * 7) }
    else { Same.None }
}

fn mixed(k: i64) -> Mixed {
    if k % 4 == 0 { Mixed.Int(k * 11) }
    else if k % 4 == 1 { Mixed.Real(f64(k) * 1.5, k * 13) }
    else if k % 4 == 2 { Mixed.Small(i32(k) * 17i32) }
    else { Mixed.Both(Pair { a: k, b: -k }) }
}

fn nested(k: i64) -> Nested {
    if k % 2 == 0 { Nested.Leaf(Pair { a: k, b: k + 1 }) }
    else { Nested.Fork(Pair { a: k + 2, b: k + 3 }, same(k + 1)) }
}

fn value_same(s: Same) -> i64 {
    switch s {
        Same.One(x) => i64(x * 4.0),
        Same.Two(x, y) => i64(x * 4.0) + i64(y * 5.0),
        Same.Three(x, y, k) => i64(x * 4.0) + i64(y * 5.0) + k,
        Same.None => 9,
    }
}

fn value_mixed(m: Mixed) -> i64 {
    switch m {
        Mixed.Int(a) => a,
        Mixed.Real(x, k) => i64(x * 2.0) + k,
        Mixed.Small(v) => i64(v),
        Mixed.Both(p) => p.a * 100 + p.b,
    }
}

fn value_nested(n: Nested) -> i64 {
    switch n {
        Nested.Leaf(p) => p.a + p.b * 3,
        Nested.Fork(p, s) => p.a + p.b * 3 + value_same(s),
    }
}

fn value(it: Item) -> i64 {
    value_same(it.s) +% value_mixed(it.m) *% 31 +% value_nested(it.n) *% 1009 +% it.tag
}

fn item(k: i64) -> Item { Item { s: same(k), m: mixed(k / 3), n: nested(k / 5), tag: k } }

fn fill(v: Item[], shift: i64) {
    for i in 0..v.len { v[i] = item(i + shift) }
}

fn total(const v: Item[]) -> i64 {
    acc := 0
    for i in 0..v.len {
        it := v[i]
        acc = acc *% 1000003 +% value(it)
    }
    acc
}

fn reverse(v: Item[]) {
    n := v.len
    for i in 0..n / 2 {
        a := v[i]
        b := v[n - 1 - i]
        v[i] = b
        v[n - 1 - i] = a
    }
}

fn main() -> i64 {
    items := [item(0); 64]
    fill(items, 3)
    print_i64(c"filled", total(items))
    reverse(items)
    print_i64(c"reversed", total(items))
    fill(items[5..40], 1000)
    print_i64(c"part", total(items))
    0
}
"""


def trunc(x: float) -> int:
    return int(x)


def same(k):
    x = k + 0.5
    r = k % 4
    if r == 0:
        return trunc(x * 4)
    if r == 1:
        return trunc(x * 4) + trunc(x * 2 * 5)
    if r == 2:
        return trunc(x * 4) + trunc(x * 3 * 5) + k * 7
    return 9


def mixed(k):
    return [k * 11, trunc(k * 1.5 * 2) + k * 13, k * 17, k * 100 - k][k % 4]


def nested(k):
    if k % 2 == 0:
        return k + (k + 1) * 3
    return (k + 2) + (k + 3) * 3 + same(k + 1)


def value(k):
    return same(k) + mixed(k // 3) * 31 + nested(k // 5) * 1009 + k


def total(ks):
    acc = 0
    for k in ks:
        acc = (acc * 1000003 + value(k)) % 2**64
    return acc - 2**64 if acc >= 2**63 else acc


def main() -> int:
    ks = [i + 3 for i in range(64)]
    want = [("filled", total(ks))]
    ks.reverse()
    want.append(("reversed", total(ks)))
    ks[5:40] = [i + 1000 for i in range(35)]
    want.append(("part", total(ks)))
    expected = "".join(f"{name}: {v}\n" for name, v in want)
    failed = []
    with tempfile.TemporaryDirectory() as d:
        source = Path(d) / "e.zc"
        source.write_text(PROGRAM)
        c_file = Path(d) / "e.c"
        subprocess.run(ZC + [str(source), "--emit-c", str(c_file), "-o", str(Path(d) / "x")],
                       cwd=ROOT, capture_output=True, check=True)
        emitted = c_file.read_text()
        for name, struct in (("Same", True), ("Mixed", False), ("Nested", True)):
            end = emitted.index(f"}} ZcEnum_{name};")
            body = emitted[emitted.rindex("typedef struct", 0, end):end]
            if ("union" not in body) != struct:
                failed.append(f"{name}: expected {'a struct' if struct else 'a union'}")
        for cc in [c for c in ("gcc", "clang") if shutil.which(c)]:
            exe = Path(d) / cc
            built = subprocess.run(ZC + [str(source), "--cc", cc, "-o", str(exe)],
                                   cwd=ROOT, capture_output=True, text=True)
            if built.returncode:
                failed.append(f"{cc}: {built.stderr[-2000:]}")
                continue
            out = subprocess.run([str(exe)], capture_output=True, text=True).stdout
            if out != expected:
                failed.append(f"{cc}: got {out!r}, want {expected!r}")
    for line in failed:
        print("FAIL", line)
    print("FAILED" if failed else "OK")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
