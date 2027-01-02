#!/usr/bin/env python3
"""A bounds check is only moved before a loop if the access runs on every pass."""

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

fn ternary(k: const u8[], d: i64) -> i64 {
    s := 0
    for j in d..d + 7 { s += j < k.len ? i64(k[j]) : 100 }
    s
}

fn and_then(k: const u8[], d: i64) -> i64 {
    s := 0
    for j in d..d + 7 {
        hit := j < k.len && k[j] == 1u8
        s += i64(hit)
    }
    s
}

fn or_else(k: const u8[], d: i64) -> i64 {
    s := 0
    for j in d..d + 7 {
        past := j >= k.len || k[j] == 1u8
        s += i64(past)
    }
    s
}

fn main() -> i64 {
    text := [1u8; 3]
    t: const u8[] := text
    print_i64("ternary", ternary(t, 0))
    print_i64("and", and_then(t, 0))
    print_i64("or", or_else(t, 0))
    0
}
'''


def test_guarded_accesses_do_not_trap() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        for cc in ("gcc", "clang"):
            out = os.path.join(tmp, cc)
            compile_source(PROGRAM, filename=out + ".zc", out_bin=out, cc=cc)
            r = subprocess.run([out], capture_output=True, text=True, timeout=60)
            assert r.returncode == 0, r
            got = [int(line.replace("=", " ").replace(":", " ").split()[-1]) for line in r.stdout.strip().splitlines()]
            assert got == [403, 3, 7], (cc, got)
    print("[PASS] guarded accesses do not trap")


if __name__ == "__main__":
    test_guarded_accesses_do_not_trap()
