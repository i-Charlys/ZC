#!/usr/bin/env python3
"""Inclusive `while iv <= limit { arr[iv] = v; iv += step }` stride-fill optimization:
fires on `<=` and module `const` limits, preserves exact results and OOB traps."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

PROG_OK = """const N: i64 := 200

fn fill_stride(buf: u8[], start: i64, lim: i64, step: i64, val: u8) {
    if step <= 0 {
        return
    }
    i: i64 := start
    while i <= lim {
        buf[i] = val
        i += step
    }
}

fn sum_while_le(a: const u8[], b: const u8[], lim: i64) -> i64 {
    s: i64 := 0
    i: i64 := 0
    while i <= lim {
        s = s +% ((a[i] as i64) +% (b[i] as i64))
        i += 1
    }
    return s
}

fn main() -> i64 {
    arr: u8[201] := [0u8; 201]
    i: i64 := 0
    while i <= N {
        arr[i] = 1u8
        i += 3
    }
    fill_stride(arr, 1, 199, 5, 2u8)
    s: i64 := 0
    for k in 0..201 {
        s += arr[k] as i64
    }
    return s + sum_while_le(arr, arr, 10)
}
"""

PROG_OOB = """fn main() -> i64 {
    arr: u8[10] := [0u8; 10]
    i: i64 := 0
    while i <= 10 {
        arr[i] = 1u8
        i += 2
    }
    return arr[0] as i64
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        p_ok = td / "ok.zc"
        p_ok.write_text(PROG_OK, encoding="utf-8")
        c_emit = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_ok), "--emit-c", str(td / "ok.c")], capture_output=True, text=True)
        assert c_emit.returncode == 0, c_emit.stderr
        c_src = (td / "ok.c").read_text(encoding="utf-8")
        assert c_src.count("/* [ZC STRIDE-FILL 4x]") == 2, "expected 4x stride fill in both <= loops"
        assert "zc_rt_irange_in_bounds" in c_src, "expected hoisted irange guard in sum_while_le"

        exe_ok = td / ("ok.exe" if sys.platform == "win32" else "ok")
        c_ok = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_ok), "-o", str(exe_ok)], capture_output=True, text=True)
        assert c_ok.returncode == 0, c_ok.stderr
        r_ok = subprocess.run([str(exe_ok)], capture_output=True, text=True)

        arr = [0] * 201
        for k in range(0, 201, 3):
            arr[k] = 1
        for k in range(1, 200, 5):
            arr[k] = 2
        want = sum(arr) + 2 * sum(arr[:11])
        exp = want if sys.platform == "win32" else (want % 256)
        assert r_ok.returncode == exp, f"rc={r_ok.returncode} want {exp}\n{r_ok.stderr}"
        print("PASS inclusive_stride_fill")

        p_oob = td / "oob.zc"
        p_oob.write_text(PROG_OOB, encoding="utf-8")
        exe_oob = td / ("oob.exe" if sys.platform == "win32" else "oob")
        c_oob = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_oob), "-o", str(exe_oob)], capture_output=True, text=True)
        assert c_oob.returncode == 0, c_oob.stderr
        r_oob = subprocess.run([str(exe_oob)], capture_output=True, text=True)
        assert r_oob.returncode != 0 and "trap" in r_oob.stderr, f"expected OOB trap, rc={r_oob.returncode}"
        print("PASS oob_trap_preserved")
    print("ALL WHILE STRIDE FILL TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
