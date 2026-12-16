#!/usr/bin/env python3
"""Verify ZC_CONST / ZC_PURE function attributes and ZC_ASSUME_ALIGNED(128) on SoA columns."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

PROG = """import "std/io"

fn mix(a: i64, b: i64) -> i64 {
    return (a *% 31) +% (b ^ (a >> 3))
}

fn sum_safe(a: const i64[], n: i64) -> i64 {
    if n < 0 || n > a.len {
        return 0
    }
    s: i64 := 0
    for i in 0..n {
        s = s +% a[i]
    }
    return s
}

fn may_trap(a: const i64[], i: i64) -> i64 {
    return a[i]
}

soa struct Vec2 {
    x: f64
    y: f64
}

fn main() -> i32 {
    v: Vec2[16] := uninit
    arr: i64[16] := [1; 16]
    for i in 0..16 {
        v[i].x = (i as f64) * 1.5
        v[i].y = (i as f64) * 0.5
    }
    acc: f64 := 0.0
    for i in 0..16 {
        acc += v[i].x + v[i].y
    }
    r := mix(3, 5) +% sum_safe(arr, 16) +% may_trap(arr, 0)
    print_i64("r", r +% (acc as i64))
    0
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        p = td / "attrs.zc"
        p.write_text(PROG, encoding="utf-8")
        c_out = td / "attrs.c"
        r_emit = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "--emit-c", str(c_out)], capture_output=True, text=True)
        assert r_emit.returncode == 0, r_emit.stderr
        c_src = c_out.read_text(encoding="utf-8")

        assert "ZC_CONST ZC_MAYBE_UNUSED static inline int64_t zc_fn_mix(" in c_src, "expected ZC_CONST on mix"
        assert "ZC_PURE ZC_MAYBE_UNUSED static inline int64_t zc_fn_sum_safe(" in c_src, "expected ZC_PURE on sum_safe"
        assert "ZC_PURE ZC_MAYBE_UNUSED static inline int64_t zc_fn_may_trap(" not in c_src, "may_trap can trap, must NOT be ZC_PURE"
        assert "ZC_CONST ZC_MAYBE_UNUSED static inline int64_t zc_fn_may_trap(" not in c_src, "may_trap can trap, must NOT be ZC_CONST"
        assert "ZC_ASSUME_ALIGNED(" in c_src, "expected ZC_ASSUME_ALIGNED on SoA column hoist"

        exe = td / ("attrs.exe" if sys.platform == "win32" else "attrs")
        r_cmp = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "-o", str(exe)], capture_output=True, text=True)
        assert r_cmp.returncode == 0, r_cmp.stderr
        r_run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert r_run.returncode == 0, r_run.stderr
        # mix(3, 5) = 93 + (5 ^ 0) = 98; sum_safe = 16; may_trap = 1; acc = 240 -> 355
        assert r_run.stdout.strip() == "r: 355", r_run.stdout
        print("PASS zc_const_pure_and_align")
    print("ALL C ATTRS AND ALIGN TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
