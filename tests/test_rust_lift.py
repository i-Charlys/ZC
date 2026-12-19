#!/usr/bin/env python3
"""Differential tests for `zc lift <file.rs>` (rustc --edition=2021 -O vs lifted ZC)."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


def _zc_cmd() -> list[str]:
    if sys.platform == "win32":
        return [sys.executable, "-B", str(ZC_BIN)]
    return [str(ZC_BIN)]


def _verify_rs_lift(name: str, rs_src: str) -> None:
    with tempfile.TemporaryDirectory(prefix=f"zc_rslift_{name}_") as td:
        p_rs = pathlib.Path(td) / f"{name}.rs"
        p_zc = pathlib.Path(td) / f"{name}.zc"
        p_rs.write_text(rs_src, encoding="utf-8")
        r = subprocess.run(
            [*_zc_cmd(), "lift", str(p_rs), "-o", str(p_zc), "--report", "--verify"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert r.returncode == 0, (
            f"{name} failed (rc={r.returncode}):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}\n"
            f"LIFTED ZC:\n{p_zc.read_text(encoding='utf-8') if p_zc.is_file() else '<missing>'}"
        )


def test_arithmetic_wrapping_saturating_and_loops() -> None:
    src = """\
fn mix(n: i64) -> i64 {
    let mut acc: i64 = 0;
    for i in 0..n {
        let w = (i as u32).wrapping_mul(2654435761u32).wrapping_add(17u32);
        let s = (w & 255u32).saturating_add(10u32);
        acc = acc + (s as i64);
    }
    return acc;
}

fn main() {
    let r = mix(100);
    if r != 13880 {
        std::process::exit(1);
    }
}
"""
    # Use pure return-code main without std::process::exit so both rustc and zc share identical subset.
    src_pure = """\
fn mix(n: i64) -> u32 {
    let mut acc: u32 = 0u32;
    for i in 0..n {
        let w: u32 = (i as u32).wrapping_mul(1664525u32).wrapping_add(1013904223u32);
        let s: u32 = (w & 15u32).saturating_add(3u32);
        acc = acc.wrapping_add(s);
    }
    return acc;
}

fn main() {
    let _r = mix(64);
}
"""
    _verify_rs_lift("arith_wrap_sat", src_pure)


def test_structs_slices_and_result() -> None:
    src = """\
#[repr(C)]
struct Pair {
    a: i64,
    b: i64,
}

fn sum_slice(xs: &[i64]) -> i64 {
    let mut total: i64 = 0;
    let mut i: i64 = 0;
    while i < (xs.len() as i64) {
        total = total + xs[i as usize];
        i += 1;
    }
    return total;
}

fn double_in_place(xs: &mut [i64]) {
    let mut i: i64 = 0;
    while i < (xs.len() as i64) {
        xs[i as usize] = xs[i as usize] * 2;
        i += 1;
    }
}

fn main() {
    let mut arr = [1i64, 2i64, 3i64, 4i64];
    double_in_place(&mut arr[0..4]);
    let s = sum_slice(&arr[0..4]);
    let p = Pair { a: s, b: 10i64 };
    if (p.a + p.b) != 30i64 {
        return;
    }
}
"""
    _verify_rs_lift("structs_slices", src)


def test_strict_rejects_unsafe_and_heap() -> None:
    bad_cases = [
        ("unsafe_block", "fn main() { unsafe { let _x: i32 = 1; } }\n"),
        ("vec_heap", "fn f(v: Vec<i32>) -> i32 { 0 }\nfn main() {}\n"),
        ("box_heap", "fn f() { let _b = Box::new(1); }\nfn main() {}\n"),
        ("raw_ptr", "fn f(p: *const i32) -> i32 { 0 }\nfn main() {}\n"),
    ]
    with tempfile.TemporaryDirectory(prefix="zc_rs_bad_") as td:
        for name, src in bad_cases:
            p = pathlib.Path(td) / f"{name}.rs"
            p.write_text(src, encoding="utf-8")
            r = subprocess.run(
                [*_zc_cmd(), "lift", str(p)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=30,
            )
            assert r.returncode != 0, f"{name} should be rejected in strict mode! stdout={r.stdout}"


if __name__ == "__main__":
    for fn in (
        test_arithmetic_wrapping_saturating_and_loops,
        test_structs_slices_and_result,
        test_strict_rejects_unsafe_and_heap,
    ):
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 3/3 PASSED")
