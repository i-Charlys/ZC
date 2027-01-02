#!/usr/bin/env python3
"""std/heap: the same items come out as from a sorted list, and misuse traps."""

from __future__ import annotations

import heapq
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from zclang.driver import compile_source  # noqa: E402

PROGRAM = '''
import "std/io"
import "std/heap"

fn next(rng: &u64) -> u64 {
    rng = rng *% 6364136223846793005u64 +% 1442695040888963407u64
    rng >> 33u64
}

fn main() -> i64 {
    h := [0i64; 70]
    rng := 7u64
    n := 0
    sum := 0
    // Grows and shrinks through every size from 0 to 70, with many equal values.
    for step in 0..20000 {
        grow := i64(next(&rng) % 100u64) < (step / 500 % 2 == 0 ? 60 : 40)
        if (grow && n < 70) || n == 0 {
            minheap_push(h, &n, i64(next(&rng) % 50u64) - 25)
        } else {
            x := minheap_pop(h, &n)
            sum = sum *% 31 +% x
        }
    }
    for _i in 0..70 {
        if n == 0 { stop }
        sum = sum *% 31 +% minheap_pop(h, &n)
    }
    // The ends of the range order as numbers.
    minheap_push(h, &n, 9223372036854775807)
    minheap_push(h, &n, -9223372036854775807 - 1)
    minheap_push(h, &n, 0)
    for _i in 0..3 { print_i64("x", minheap_pop(h, &n)) }
    print_i64("sum", sum)
    0
}
'''

MISUSE = '''
import "std/heap"

fn main() -> i64 {
    h := [0i64; 4]
    n := 0
    %s
    0
}
'''


def _expected() -> int:
    rng = 7

    def nxt() -> int:
        nonlocal rng
        rng = (rng * 6364136223846793005 + 1442695040888963407) % 2**64
        return rng >> 33

    items: list = []
    total = 0

    def take() -> None:
        nonlocal total
        total = (total * 31 + heapq.heappop(items)) % 2**64

    for step in range(20000):
        grow = nxt() % 100 < (60 if step // 500 % 2 == 0 else 40)
        if (grow and len(items) < 70) or not items:
            heapq.heappush(items, nxt() % 50 - 25)
        else:
            take()
    while items:
        take()
    return (total + 2**63) % 2**64 - 2**63


def _run(source: str, tmp: str, name: str, cc: str):
    out = os.path.join(tmp, name)
    compile_source(source, filename=out + ".zc", out_bin=out, cc=cc)
    return subprocess.run([out], capture_output=True, text=True, timeout=60)


def test_order() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        for cc in ("gcc", "clang"):
            r = _run(PROGRAM, tmp, f"order_{cc}", cc)
            assert r.returncode == 0, r
            lines = r.stdout.replace("=", ":").split()
            got = [line for line in r.stdout.strip().splitlines()]
            assert [int(g.split()[-1].split("=")[-1]) for g in got] == [
                -(2**63), 0, 2**63 - 1, _expected()
            ], (got, lines)
    print("[PASS] minheap order")


def test_misuse_traps() -> None:
    cases = {
        "pop_empty": "_ := minheap_pop(h, &n)",
        "push_full": "for i in 0..5 { minheap_push(h, &n, i) }",
    }
    with tempfile.TemporaryDirectory() as tmp:
        for name, body in cases.items():
            r = _run(MISUSE % body, tmp, name, "gcc")
            assert r.returncode != 0 and "OOB" in r.stderr, (name, r)
            print(f"[PASS] {name} traps")


if __name__ == "__main__":
    test_order()
    test_misuse_traps()
