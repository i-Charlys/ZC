#!/usr/bin/env python3
"""std/bytes, the byte-vector builtins, `raw_slice`, and `s[i].field[k]` on struct slices."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = ROOT / "bin" / "zc"

PROGRAM = r'''
import "std/arena"
import "std/bytes"

struct Rec { n: u64, c: u64[600] }

fn naive_find(s: const u8[], b: u8) -> i64 {
    for i in 0..s.len {
        if s[i] == b => return i
    }
    -1
}

fn main() -> i32 {
    a := [0u8; 400]
    b := [0u8; 400]
    for i in 0..400 {
        a[i] = u8(i % 251)
        b[i] = a[i]
    }
    // every length and start around the 32 and 128 byte steps
    for lo in 0..40 {
        for hi in lo..300 {
            s := a[lo..hi]
            assert(bytes_find(s, 37u8) == naive_find(s, 37u8), "bytes_find")
            assert(bytes_mismatch(s, b[lo..hi]) == s.len, "equal slices")
        }
    }
    for at in 0..300 {
        b[at] ^= 1u8
        assert(bytes_mismatch(a[0..300], b[0..300]) == at, "bytes_mismatch")
        b[at] ^= 1u8
    }

    assert(u64_mul_hi(1u64 << 40u64, 1u64 << 40u64) == 65536u64, "mul_hi")
    assert(u64_trailing_zeros(0u64) == 64u32 and u64_trailing_zeros(8u64) == 3u32, "trailing_zeros")

    arena := switch arena_reserve(1048576u64) {
        Ok(x) => x
        Err(_) => return 1
    }
    p := switch arena_carve_ptr(arena, 8u64 * u64(sizeof(Rec)), 64u64) {
        Ok(x) => x
        Err(_) => return 2
    }
    recs: Rec[] := raw { raw_slice(p, 8) }
    for i in 0..recs.len {
        recs[i].c[i] = u64(i)
        recs[i].c[i] += 2u64
        recs[i].c[599] += 1u64
    }
    for i in 0..recs.len {
        assert(recs[i].c[i] == u64(i) + 2u64, "element write")
        assert(recs[i].c[599] == 1u64 and recs[i].c[100] == 0u64 and recs[i].n == 0u64, "neighbours untouched")
    }

    map := switch bytes_map("data.txt") {
        Ok(x) => x
        Err(_) => return 3
    }
    assert(map.len == 11 and bytes_find(map, 'w') == 6, "bytes_map")
    switch bytes_map("missing.txt") {
        Ok(_) => return 4
        Err(_) => {}
    }
    0
}
'''


def run(cmd: list[str], cwd: Path) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=300)


def main() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "data.txt").write_text("hello world")
        (d / "t.zc").write_text(PROGRAM)
        for flags in ([], ["--march", "native"], ["--simd", "scalar"]):
            built = run([sys.executable, "-B", str(ZC), "t.zc", "-o", "t", *flags], d)
            assert built.returncode == 0, f"build {flags}: {built.stdout}{built.stderr}"
            ran = run([str(d / "t")], d)
            assert ran.returncode == 0, f"run {flags}: rc={ran.returncode} {ran.stderr}"

        # `raw_slice` stays inside `raw { ... }`
        (d / "bad.zc").write_text('fn f(p: *u8) -> i64 { s: u8[] := raw_slice(p, 4)\n s.len }\n')
        bad = run([sys.executable, "-B", str(ZC), "--check-only", "bad.zc"], d)
        assert bad.returncode != 0 and "E2008" in bad.stdout + bad.stderr, bad.stdout + bad.stderr
    print("OK std/bytes, raw_slice and struct-slice elements")
    return 0


if __name__ == "__main__":
    sys.exit(main())
