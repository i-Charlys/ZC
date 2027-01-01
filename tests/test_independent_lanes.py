#!/usr/bin/env python3
"""`ZC_IVDEP` is emitted only for loops whose iterations cannot see each other."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]

SRC = """
import "std/io"

fn run(s: u32[], seed: u32) -> u32 {
    v: u32[128] := [..0]
    w: u32[128] := [..0]
    for a in 0..128 { v[a] = seed }
    for _r in 0..3 {
        for lane in 0..128 { v[lane] = (v[lane] *% 2654435761u32) ^ (v[lane] >> 15u32) }
        for both in 0..127 { w[both] = w[both] +% v[both] }
    }
    for prev in 1..128 { v[prev] = v[prev - 1] +% 1u32 }
    for fixed in 0..128 { v[fixed] = v[0] +% w[fixed] }
    for outer in 0..128 { s[outer] = s[0] +% v[outer] }
    v[127] +% w[5] +% s[3]
}

fn main() -> i64 {
    s: u32[128] := [..1]
    print_i64(c"r", i64(run(s[0..128], 7u32)))
    0
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        src, out, cfile = Path(d, "l.zc"), Path(d, "l"), Path(d, "l.c")
        src.write_text(SRC)
        subprocess.run(ZC + [str(src), "--emit-c", str(cfile)], cwd=ROOT, check=True, capture_output=True)
        lines = cfile.read_text().splitlines()
        marked = {
            re.search(r"zv_(\w+?)(?:_\d+)? = ", lines[i + 1]).group(1)
            for i, line in enumerate(lines) if line.strip() == "ZC_IVDEP"
        }
        assert marked >= {"lane", "both"}, marked
        assert not marked & {"prev", "fixed", "outer"}, marked
        subprocess.run(ZC + [str(src), "-o", str(out)], cwd=ROOT, check=True, capture_output=True)
        got = subprocess.run([str(out)], capture_output=True, text=True, check=True).stdout.split()[-1]

    m = 0xFFFFFFFF
    v, w, s = [7] * 128, [0] * 128, [1] * 128
    for _ in range(3):
        v = [((x * 2654435761) & m) ^ (x >> 15) for x in v]
        w = [(a + b) & m for a, b in zip(w[:127], v)] + w[127:]
    for i in range(1, 128):
        v[i] = (v[i - 1] + 1) & m
    for i in range(128):
        v[i] = (v[0] + w[i]) & m
    for i in range(128):
        s[i] = (s[0] + v[i]) & m
    want = (v[127] + w[5] + s[3]) & m
    assert int(got) == want, (got, want)
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
