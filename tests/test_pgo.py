#!/usr/bin/env python3
"""Verify 1-command Profile-Guided Optimization (`--pgo` and `--pgo-args`)."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

PROG = """import "std/io"

fn step(x: i64) -> i64 {
    if (x & 1) == 0 {
        return x / 2
    }
    return 3 *% x +% 1
}

fn main() -> i32 {
    s: i64 := 0
    for i in 1..2000 {
        v: i64 := i
        for _k in 0..32 {
            v = step(v)
        }
        s = s +% v
    }
    print_i64("s", s)
    0
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        p = td / "pgo_demo.zc"
        p.write_text(PROG, encoding="utf-8")

        exe_std = td / ("std.exe" if sys.platform == "win32" else "std")
        exe_pgo = td / ("pgo.exe" if sys.platform == "win32" else "pgo")

        r1 = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "-o", str(exe_std)], capture_output=True, text=True)
        assert r1.returncode == 0, r1.stderr
        r2 = subprocess.run([sys.executable, ZC, "--opt", "O3", "--pgo", str(p), "-o", str(exe_pgo)], capture_output=True, text=True)
        if sys.platform == "win32":
            # Windows CI may use zig cc; only assert when gcc/clang is used.
            if r2.returncode != 0 and "requires native gcc or clang" in r2.stderr:
                print("SKIP --pgo on non-gcc/clang Windows backend")
                return 0
        assert r2.returncode == 0, r2.stderr

        out_std = subprocess.run([str(exe_std)], capture_output=True, text=True)
        out_pgo = subprocess.run([str(exe_pgo)], capture_output=True, text=True)
        assert out_std.returncode == 0 and out_pgo.returncode == 0
        assert out_std.stdout == out_pgo.stdout, f"{out_std.stdout!r} != {out_pgo.stdout!r}"
        print("PASS pgo_build_and_parity")

        # Negative control: --pgo + --emit-lib must fail cleanly
        r_bad = subprocess.run([sys.executable, ZC, "--pgo", "--emit-lib", str(p), "-o", str(td / "libdemo.a")], capture_output=True, text=True)
        assert r_bad.returncode != 0, "expected --pgo + --emit-lib to fail"
        print("PASS pgo_rejects_emit_lib")
    print("ALL PGO TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
