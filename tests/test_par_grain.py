#!/usr/bin/env python3
"""`par for` over few heavy iterations is split across cores, and a `par for`
fused into a `par reduce` stays parallel."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]

SRC = """
import "std/io"

fn spin(x: u64) -> u64 {
    h := x
    for _k in 0..1000 {
        h = h *% 6364136223846793005u64 +% 1442695040888963407u64
    }
    h
}

fn heavy(a: u64[]) {
    par for i in 0..a.len {
        a[i] = spin(u64(i))
    }
}

fn light(a: u64[]) {
    par for i in 0..a.len {
        a[i] = a[i] +% 1u64
    }
}

fn fused(a: u64[], b: const u64[]) -> u64 {
    par for i in 0..a.len {
        a[i] = b[i] *% 2654435761u64 +% (b[i] >> 7)
    }
    s := par reduce(+) i in 0..a.len {
        a[i] >> 32
    }
    s
}

fn main() -> i64 {
    a: u64[5000] := [0u64; 5000]
    b: u64[5000] := [0u64; 5000]
    for i in 0..5000 {
        b[i] = u64(i) * 1234567u64
    }
    h: u64[8] := [0u64; 8]
    heavy(h[0..8])
    light(h[0..8])
    ok := 1
    for i in 0..8 {
        if h[i] != spin(u64(i)) +% 1u64 {
            ok = 0
        }
    }
    got := fused(a[0..5000], b[0..5000])
    want := 0u64
    for i in 0..5000 {
        want = want +% ((b[i] *% 2654435761u64 +% (b[i] >> 7)) >> 32)
    }
    if got != want {
        ok = 0
    }
    print_i64(c"ok", ok)
    0
}
"""


def body_of(c: str, fn: str) -> str:
    m = re.search(r"^[^\n;]*\bzc_(?:fn_)?%s\([^;{]*\)\s*\{(.*?)^\}" % fn, c, re.S | re.M)
    assert m, fn
    return m.group(1)


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        src, out, cfile = Path(d, "g.zc"), Path(d, "g"), Path(d, "g.c")
        src.write_text(SRC)
        subprocess.run(ZC + [str(src), "--emit-c", str(cfile)], cwd=ROOT, check=True, capture_output=True)
        c = cfile.read_text()
        assert re.search(r"zc_par_dispatch_min\([^;]*, 2u, ", body_of(c, "heavy")), "heavy loop not split"
        assert "zc_par_dispatch_4(" in body_of(c, "light"), "light loop must keep the 128 threshold"
        f = body_of(c, "fused")
        assert "zc_par_dispatch" in f and "zc_fi" not in f, "fused reduction runs on one core"
        subprocess.run(ZC + [str(src), "-o", str(out)], cwd=ROOT, check=True, capture_output=True)
        res = subprocess.run([str(out)], capture_output=True, text=True, check=True).stdout
        assert "ok" in res and res.strip().endswith("1"), res
    print("OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
