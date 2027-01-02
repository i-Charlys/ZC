#!/usr/bin/env python3
"""std/strsort: the order of Python's `sorted` on easy and hard inputs."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from zclang.driver import compile_source  # noqa: E402

N = 6000

PROGRAM = '''
import "std/io"
%(module)s
struct Str {
    at: i64
    len: i64
}

fn next(rng: &u64) -> u64 {
    rng = rng *%% 6364136223846793005u64 +%% 1442695040888963407u64
    rng >> 33u64
}

// One string of the shape `mode`, appended to `text`.
fn build(mode: i64, i: i64, rng: &u64, text: u8[], size: &i64) -> Str {
    at := size
    prefix := mode == 1 ? 40 : (mode == 2 ? 30 : 0)
    for j in 0..prefix {
        text[size] = u8(65 + j %% 7)
        size += 1
    }
    extra := 0
    if mode == 0 { extra = i64(next(&rng) %% 20u64) }
    if mode == 1 { extra = i64(next(&rng) %% 4u64) }
    if mode == 3 { extra = i64(next(&rng) %% 2u64) }
    if mode == 4 || mode == 5 { extra = 9 }
    if mode == 6 { extra = 5 + i64(next(&rng) %% 11u64) }
    if mode == 7 { extra = 5 + i64(next(&rng) %% 16u64) }
    for j in 0..extra {
        c := 0u8
        if mode == 0 || mode == 1 {
            r := next(&rng) %% 3u64
            c = r == 0u64 ? 0u8 : (r == 1u64 ? 1u8 : 255u8)
        }
        if mode == 3 { c = 97u8 }
        if mode == 4 || mode == 5 {
            k := mode == 4 ? i : %(n)d - i
            base := 1
            for _p in 0..8 - j { base *= 7 }
            c = u8(48 + (k / base) %% 7)
        }
        if mode == 6 { c = u8(97u64 + next(&rng) %% 2u64) }
        if mode == 7 { c = u8(97u64 + next(&rng) %% 26u64) }
        text[size] = c
        size += 1
    }
    Str { at: at, len: size - at }
}

fn digest(text: u8[], v: Str[]) -> u64 {
    h := 0u64
    for k in 0..v.len {
        s := v[k]
        h = h *%% 1000003u64 +%% u64(s.len)
        for j in s.at..s.at + s.len { h = h *%% 31u64 +%% u64(text[j]) }
    }
    h
}

fn main() -> i64 {
    text := [0u8; %(bytes)d]
    v := [Str { at: 0, len: 0 }; %(n)d]
    w := [0u64; %(n)d]
    t: u8[] := text
    items: Str[] := v
    words: u64[] := w
    for mode in 0..8 {
        rng := 11u64 + u64(mode)
        size := 0
        for i in 0..%(n)d { items[i] = build(mode, i, &rng, t, &size) }
        sort_by_bytes(items, words, |a: Str| -> const u8[] { t[a.at..a.at + a.len] })
        print_i64("h", i64(digest(t, items)))
    }
    // The two ways a group is finished, each on its own.
    rng := 99u64
    size := 0
    for i in 0..%(n)d { items[i] = build(6, i, &rng, t, &size) }
    for i in 0..%(n)d { words[i] = strsort_word(t[items[i].at..items[i].at + items[i].len], 0) }
    strsort_heap(items, words, 0, %(n)d, 0, |a: Str| -> const u8[] { t[a.at..a.at + a.len] })
    print_i64("h", i64(digest(t, items)))
    0
}
'''

MISUSE = '''
import "std/strsort"

fn main() -> i64 {
    text := [1u8, 2u8]
    v := [1i64, 0i64]
    w := [0u64; 1]
    t: u8[] := text
    sort_by_bytes(v, w, |a: i64| -> const u8[] { t[a..a + 1] })
    0
}
'''


def _strings(mode: int, seed: int) -> list:
    rng = seed

    def nxt() -> int:
        nonlocal rng
        rng = (rng * 6364136223846793005 + 1442695040888963407) % 2**64
        return rng >> 33

    out = []
    for i in range(N):
        s = bytearray()
        prefix = 40 if mode == 1 else (30 if mode == 2 else 0)
        s.extend(65 + j % 7 for j in range(prefix))
        extra = 0
        if mode == 0:
            extra = nxt() % 20
        if mode == 1:
            extra = nxt() % 4
        if mode == 3:
            extra = nxt() % 2
        if mode in (4, 5):
            extra = 9
        if mode == 6:
            extra = 5 + nxt() % 11
        if mode == 7:
            extra = 5 + nxt() % 16
        for j in range(extra):
            c = 0
            if mode in (0, 1):
                c = (0, 1, 255)[nxt() % 3]
            if mode == 3:
                c = 97
            if mode in (4, 5):
                k = i if mode == 4 else N - i
                c = 48 + (k // 7 ** max(0, 8 - j)) % 7
            if mode == 6:
                c = 97 + nxt() % 2
            if mode == 7:
                c = 97 + nxt() % 26
            s.append(c)
        out.append(bytes(s))
    return out


def _digest(items: list) -> int:
    h = 0
    for s in items:
        h = (h * 1000003 + len(s)) % 2**64
        for b in s:
            h = (h * 31 + b) % 2**64
    return h - 2**64 if h >= 2**63 else h


def _run(source: str, tmp: str, name: str, cc: str):
    out = os.path.join(tmp, name)
    compile_source(source, filename=out + ".zc", out_bin=out, cc=cc)
    return subprocess.run([out], capture_output=True, text=True, timeout=120)


def test_order() -> None:
    want = [_digest(sorted(_strings(mode, 11 + mode))) for mode in range(8)]
    want.append(_digest(sorted(_strings(6, 99))))
    # The module's own text is put in the program, to reach its private helpers.
    with open(os.path.join(ROOT, "stdlib", "std", "strsort.zc"), encoding="utf-8") as fh:
        module = fh.read()
    source = PROGRAM % {"n": N, "bytes": N * 48, "module": module}
    with tempfile.TemporaryDirectory() as tmp:
        for cc in ("gcc", "clang"):
            r = _run(source, tmp, f"order_{cc}", cc)
            assert r.returncode == 0, r
            got = [int(line.replace("=", " ").replace(":", " ").split()[-1]) for line in r.stdout.strip().splitlines()]
            assert got == want, (cc, [i for i, (a, b) in enumerate(zip(got, want)) if a != b])
            print(f"[PASS] order with {cc}")


def test_short_scratch_traps() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        r = _run(MISUSE, tmp, "short", "gcc")
        assert r.returncode != 0 and "OOB" in r.stderr, r
    print("[PASS] scratch too small traps")


if __name__ == "__main__":
    test_order()
    test_short_scratch_traps()
