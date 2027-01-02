#!/usr/bin/env python3
"""A loop that acts only on one byte value jumps between them (`zclang.skip_loops`),
and does what the loop as written does, panics included."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", str(ROOT / "bin" / "zc")]

PROGRAM = r'''
fn seen(acc: u64, k: i64) -> u64 { acc *% 1099511628211u64 +% u64(k) }

// `jumps` takes the shortcut; `walks` reads the byte first, so it does not
fn jumps(s: u8[], from: i64, to: i64, x: u8) -> u64 {
    acc := 0u64
    for k in from..to {
        if s[k] == x {
            acc = seen(acc, k)
            if k + 3 < s.len => s[k + 3] = x
            if acc % 7u64 == 0u64 => stop
        }
    }
    acc
}

fn walks(s: u8[], from: i64, to: i64, x: u8) -> u64 {
    acc := 0u64
    for k in from..to {
        b := s[k]
        if b == x {
            acc = seen(acc, k)
            if k + 3 < s.len => s[k + 3] = x
            if acc % 7u64 == 0u64 => stop
        }
    }
    acc
}

fn fill(s: u8[], gap: i64) {
    for i in 0..s.len {
        s[i] = u8(if gap > 0 and i % gap == gap - 1 { 120 } else { 46 })
    }
}

fn main() -> i32 {
    a := [0u8; 300]
    b := [0u8; 300]
    for gap in 0..90 {
        for from in 0..40 {
            to := from + (gap * 37 + from) % 250
            fill(a, gap)
            fill(b, gap)
            assert(jumps(a[0..300], from, to, 'x') == walks(b[0..300], from, to, 'x'), "skip")
            for i in 0..300 {
                assert(a[i] == b[i], "same writes")
            }
        }
    }
    0
}
'''

# the end is past the slice: the loop as written panics on s[len], found or not
PANIC = r'''
fn note(k: i64) -> i64 { k }

#[caps(stdout)]
fn main() -> i32 {
    a := [46u8; 100]
    s := a[0..TO_LEN]
    word := a[0..WORD]
    n := 0
    for k in FROM..TO {
        if s[k] == word[0] { n += note(k) }
    }
    i32(n % 100)
}
'''


def build(d: Path, source: str, flags: list) -> None:
    (d / "t.zc").write_text(source)
    built = subprocess.run(ZC + ["t.zc", "-o", "t", *flags], cwd=d, capture_output=True, text=True, timeout=300)
    assert built.returncode == 0, built.stdout + built.stderr


def run(d: Path) -> subprocess.CompletedProcess:
    return subprocess.run([str(d / "t")], cwd=d, capture_output=True, text=True, timeout=60)


def main() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        for flags in ([], ["--march", "native"]):
            build(d, PROGRAM, flags)
            ran = run(d)
            assert ran.returncode == 0, (flags, ran.returncode, ran.stderr)
        subprocess.run(ZC + ["t.zc", "--emit-c", "t.c"], cwd=d, check=True, capture_output=True, timeout=300)
        # in `jumps` (once per version of its loop), not in `walks`
        code = (d / "t.c").read_text()
        walks = code[code.rindex("zc_fn_walks(") :]
        assert "memchr(" in code[: code.rindex("zc_fn_walks(")] and "memchr(" not in walks[: walks.index("\n}")]

        for to_len, start, to, word, ok in (
            (50, 0, 50, 1, True), (50, 0, 60, 1, False), (50, 50, 60, 1, False), (50, -3, 10, 1, False),
            (50, -9, -2, 1, False), (50, 0, 50, 0, False), (50, 9, 9, 0, True), (0, 0, 0, 1, True),
        ):
            source = PANIC.replace("TO_LEN", str(to_len)).replace("FROM", str(start)).replace("TO", str(to))
            build(d, source.replace("WORD", str(word)), [])
            ran = run(d)
            # a trap ends with abort(): a negative status on POSIX, a positive one on Windows
            assert (ran.returncode >= 0 and "zclang runtime trap" not in ran.stderr) == ok, (to_len, start, to, word, ran.returncode, ran.stderr)
    print("PASS test_skip_loops")
    return 0


if __name__ == "__main__":
    sys.exit(main())
