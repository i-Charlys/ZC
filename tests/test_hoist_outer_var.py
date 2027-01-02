#!/usr/bin/env python3
"""The test in front of an inner loop reads an outer loop variable as its current
value. Taken over the whole outer range it stopped correct programs with
`hoisted loop bounds OOB`. An index that really leaves the slice still traps."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from zclang.driver import compile_source  # noqa: E402

PROGRAM = '''
import "std/io"
import "std/env"

// the inner range shrinks as `i` grows
fn triangle(a: i64[]) -> i64 {
    s := 0
    for i in 0..a.len - 2 {
        for j in i..8 {
            s += a[j + i]
        }
    }
    s
}

// the outer loop stops before the index its range would allow
fn early_exit(a: i64[]) -> i64 {
    s := 0
    for i in 0..8 {
        for j in 0..4 {
            s += a[i + j]
        }
        if i == 1 { break }
    }
    s
}

// the inner loop never runs
fn empty_inner(b: i64[], q: i64) -> i64 {
    s := 0
    for i in 0..b.len + 3 {
        for j in s..q {
            for k in 0..16 {
                s += b[i] + 1
            }
        }
    }
    s
}

fn main() -> i64 {
    a := [1i64; 32]
    n := i64(args_count()) > 1 ? 6 : 15
    print_i64("triangle", triangle(a[0..15]))
    print_i64("early", early_exit(a[0..6]))
    print_i64("empty", empty_inner(a[0..4], 0))
    // `i + j` reaches 6 when six elements are there
    if n == 6 {
        s := 0
        for i in 0..8 {
            for j in 0..4 {
                s += a[0..n][i + j]
            }
        }
        print_i64("never", s)
    }
    0
}
'''


def test_outer_variable_is_its_current_value() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        for cc in ("gcc", "clang"):
            out = os.path.join(tmp, cc)
            compile_source(PROGRAM, filename=out + ".zc", out_bin=out, cc=cc)
            r = subprocess.run([out], capture_output=True, text=True, timeout=60)
            assert r.returncode == 0, (cc, r)
            got = [int(line.split()[-1]) for line in r.stdout.strip().splitlines()]
            assert got == [36, 8, 0], (cc, got)
            r = subprocess.run([out, "past"], capture_output=True, text=True, timeout=60)
            assert r.returncode != 0 and "OOB" in r.stderr, (cc, r)
    print("[PASS] outer loop variables in hoisted bounds tests")


if __name__ == "__main__":
    test_outer_variable_is_its_current_value()
