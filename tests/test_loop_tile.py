#!/usr/bin/env python3
"""Automatic 32x32 L1-cache 2D loop tiling (zclang/loop_tile.py):
fires on 2D transposed accesses, handles non-multiple dimensions & empty loops,
and preserves OOB traps."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

PROG = """import "std/io"

fn transpose(dst: i64[], src: const i64[], w: i64, h: i64) {
    for y in 0..h {
        for x in 0..w {
            dst[x * h + y] = src[y * w + x]
        }
    }
}

fn main() -> i32 {
    a: i64[2000] := [0; 2000]
    b: i64[2000] := [0; 2000]
    for i in 0..1961 {
        a[i] = (i * 7 + 3) % 97
    }
    transpose(b, a, 37, 53)
    transpose(b, a, 0, 100)
    s: i64 := 0
    for x in 0..37 {
        for y in 0..53 {
            s += (x * 53 + y + 1) * b[x * 53 + y]
        }
    }
    print_i64("res", s)
    0
}
"""

PROG_OOB = """fn transpose(dst: i64[], src: const i64[], w: i64, h: i64) {
    for y in 0..h {
        for x in 0..w {
            dst[x * h + y] = src[y * w + x]
        }
    }
}

fn main() -> i32 {
    a: i64[100] := [0; 100]
    b: i64[10] := [0; 10]
    transpose(b, a, 10, 10)
    0
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        p = td / "tile.zc"
        p.write_text(PROG, encoding="utf-8")
        c_out = td / "tile.c"
        r_emit = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "--emit-c", str(c_out)], capture_output=True, text=True)
        assert r_emit.returncode == 0, r_emit.stderr
        assert "__zc_tybi" in c_out.read_text(encoding="utf-8"), "expected 2D tiling in generated C"

        exe = td / ("tile.exe" if sys.platform == "win32" else "tile")
        r_cmp = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "-o", str(exe)], capture_output=True, text=True)
        assert r_cmp.returncode == 0, r_cmp.stderr
        r_run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert r_run.returncode == 0, r_run.stderr

        a = [(i * 7 + 3) % 97 for i in range(37 * 53)]
        b = [0] * (37 * 53)
        for y in range(53):
            for x in range(37):
                b[x * 53 + y] = a[y * 37 + x]
        want = sum((x * 53 + y + 1) * b[x * 53 + y] for x in range(37) for y in range(53))
        assert r_run.stdout.strip() == f"res: {want}", r_run.stdout
        print("PASS 2d_tile_transpose")

        p_oob = td / "oob.zc"
        p_oob.write_text(PROG_OOB, encoding="utf-8")
        exe_oob = td / ("oob.exe" if sys.platform == "win32" else "oob")
        r_c2 = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_oob), "-o", str(exe_oob)], capture_output=True, text=True)
        assert r_c2.returncode == 0, r_c2.stderr
        r_r2 = subprocess.run([str(exe_oob)], capture_output=True, text=True)
        assert r_r2.returncode != 0 and "trap" in r_r2.stderr, f"expected OOB trap, rc={r_r2.returncode}"
        print("PASS 2d_tile_oob_trap")
    print("ALL LOOP TILE TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
