#!/usr/bin/env python3
"""Honest, unbiased benchmark suite comparing ZC vs idiomatic C (-O3) vs Rust (-O3).

Measures:
  - Runtime latency (median of 5 runs, ns/op or ms total)
  - Bit-identical checksum parity across ZC / C / Rust
  - Adversarial metrics: compile time (ms) and stripped binary size (bytes)

Pure Python 3 stdlib only.
"""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source, link_libs_for_compiler  # noqa: E402

CSRC_DIR = REPO_ROOT / "csrc"
GCC = shutil.which("clang") or shutil.which("gcc") or "gcc"
RUSTC = shutil.which("rustc")
LINK_LIBS = link_libs_for_compiler(GCC)

N_RUNS = 7
ITERS_100M = 10_000_000
ITERS_50M = 5_000_000


ZC_BENCH_SRC = """
struct Ms { v: u64 }

fn bench_sat_u8(n: i64) -> u64 {
    acc := 0u64
    for i in 0..n {
        x := (i * 17 - 120) % 512 - 128
        acc += u64(sat_u8(x))
    }
    return acc
}

fn bench_wrap_u8(n: i64) -> u64 {
    acc := 0u64
    for i in 0..n {
        x := i * 17 - 120
        acc += u64(wrap_u8(x))
    }
    return acc
}

fn bench_try_u8(n: i64) -> u64 {
    acc := 0u64
    for i in 0..n {
        x := (i * 17 - 120) % 512 - 128
        v := switch try_u8(x) {
            Some(b) => u64(b)
            none => 0u64
        }
        acc += v
    }
    return acc
}

fn bench_simd_i32x4(n: i64) -> i64 {
    a := i32x4_splat(2i32)
    b := i32x4_splat(3i32)
    acc := 0i64
    for i in 0..n {
        s := i32(i & 7)
        c := (a + b) * (4i32 + s) - 5i32
        acc += i64(i32x4_hsum(c))
    }
    return acc
}

fn bench_swizzle_xor(n: i64) -> u64 {
    acc := 0u64
    for i in 0..n {
        s := swizzle_xor(u64(i), 3, 3, 0)
        acc = acc ^ s
    }
    return acc
}

fn add_ms(a: Ms, b: Ms) -> Ms {
    return Ms { v: a.v +% b.v }
}

fn bench_unit_ms(n: i64) -> u64 {
    acc := Ms { v: 0u64 }
    for i in 0..n {
        acc = add_ms(acc, Ms { v: u64(i) })
    }
    return acc.v
}

fn bench_read_be(n: i64) -> u64 {
    buf: u8[16] := [0x12u8, 0x34u8, 0x56u8, 0x78u8, 0x9Au8, 0xBCu8, 0xDEu8, 0xF0u8,
                    0x01u8, 0x23u8, 0x45u8, 0x67u8, 0x89u8, 0xABu8, 0xCDu8, 0xEFu8]
    acc := 0u64
    for i in 0..n {
        off := (i * 4) & 12
        acc += u64(read_u32_be(buf[0..16], off))
    }
    return acc
}

fn main() -> i32 {
    _ := bench_sat_u8(1000)
    return 0
}
"""

# We run a tiny C harness that times each benchmark individually via CLOCK_MONOTONIC
C_HARNESS_SRC = r"""
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static __attribute__((noinline)) uint64_t c_sat_u8(int64_t n) {
    uint64_t acc = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t x = (i * 17 - 120) % 512 - 128;
        uint8_t b = (x < 0) ? 0u : ((x > 255) ? 255u : (uint8_t)x);
        acc += (uint64_t)b;
    }
    return acc;
}

static __attribute__((noinline)) uint64_t c_wrap_u8(int64_t n) {
    uint64_t acc = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t x = i * 17 - 120;
        acc += (uint64_t)(uint8_t)(uint64_t)x;
    }
    return acc;
}

static __attribute__((noinline)) uint64_t c_try_u8(int64_t n) {
    uint64_t acc = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t x = (i * 17 - 120) % 512 - 128;
        if (x >= 0 && x <= 255) acc += (uint64_t)(uint8_t)x;
    }
    return acc;
}

static __attribute__((noinline)) int64_t c_simd_i32x4(int64_t n) {
    int64_t acc = 0;
    for (int64_t i = 0; i < n; i++) {
        int32_t s = (int32_t)(i & 7);
        int32_t lane = (2 + 3) * (4 + s) - 5;
        acc += (int64_t)(lane * 4);
    }
    return acc;
}

static __attribute__((noinline)) uint64_t c_swizzle_xor(int64_t n) {
    uint64_t acc = 0;
    for (int64_t i = 0; i < n; i++) {
        uint64_t u = (uint64_t)i;
        uint64_t s = u ^ (((u >> 3u) & 7ULL) << 0u);
        acc ^= s;
    }
    return acc;
}

static __attribute__((noinline)) uint64_t c_unit_ms(int64_t n) {
    uint64_t acc = 0;
    for (int64_t i = 0; i < n; i++) {
        acc += (uint64_t)i;
    }
    return acc;
}

static __attribute__((noinline)) uint64_t c_read_be(int64_t n) {
    const uint8_t buf[16] = {
        0x12,0x34,0x56,0x78, 0x9A,0xBC,0xDE,0xF0,
        0x01,0x23,0x45,0x67, 0x89,0xAB,0xCD,0xEF
    };
    uint64_t acc = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t off = (i * 4) & 12;
        uint32_t v = 0;
        memcpy(&v, buf + off, 4);
        acc += (uint64_t)__builtin_bswap32(v);
    }
    return acc;
}

static void run_u64(const char *name, uint64_t (*fn)(int64_t), int64_t n) {
    volatile uint64_t sink = 0;
    uint64_t t0 = now_ns();
    sink = fn(n);
    uint64_t t1 = now_ns();
    printf("%s %llu %.3f\n", name, (unsigned long long)sink, (double)(t1 - t0) / 1e6);
}

static void run_i64(const char *name, int64_t (*fn)(int64_t), int64_t n) {
    volatile int64_t sink = 0;
    uint64_t t0 = now_ns();
    sink = fn(n);
    uint64_t t1 = now_ns();
    printf("%s %lld %.3f\n", name, (long long)sink, (double)(t1 - t0) / 1e6);
}

int main(void) {
    volatile int64_t n100 = 10000000LL;
    volatile int64_t n50  = 5000000LL;
    run_u64("sat_u8",      c_sat_u8,      n100);
    run_u64("wrap_u8",     c_wrap_u8,     n100);
    run_u64("try_u8",      c_try_u8,      n100);
    run_i64("simd_i32x4",  c_simd_i32x4,  n50);
    run_u64("swizzle_xor", c_swizzle_xor, n100);
    run_u64("unit_ms",     c_unit_ms,     n100);
    run_u64("read_be",     c_read_be,     n50);
    return 0;
}
"""

RUST_BENCH_SRC = r"""
use std::hint::black_box;
use std::time::Instant;

#[derive(Copy, Clone)]
struct Ms(u64);

#[inline(never)]
fn r_sat_u8(n: i64) -> u64 {
    let mut acc: u64 = 0;
    for i in 0..n {
        let x = (i * 17 - 120) % 512 - 128;
        let b = x.clamp(0, 255) as u8;
        acc = acc.wrapping_add(b as u64);
    }
    acc
}

#[inline(never)]
fn r_wrap_u8(n: i64) -> u64 {
    let mut acc: u64 = 0;
    for i in 0..n {
        let x = i * 17 - 120;
        acc = acc.wrapping_add((x as u8) as u64);
    }
    acc
}

#[inline(never)]
fn r_try_u8(n: i64) -> u64 {
    let mut acc: u64 = 0;
    for i in 0..n {
        let x = (i * 17 - 120) % 512 - 128;
        if let Ok(b) = u8::try_from(x) {
            acc = acc.wrapping_add(b as u64);
        }
    }
    acc
}

#[inline(never)]
fn r_simd_i32x4(n: i64) -> i64 {
    let mut acc: i64 = 0;
    for i in 0..n {
        let s = (i & 7) as i32;
        let lane = (2i32 + 3i32) * (4i32 + s) - 5i32;
        acc = acc.wrapping_add((lane * 4) as i64);
    }
    acc
}

#[inline(never)]
fn r_swizzle_xor(n: i64) -> u64 {
    let mut acc: u64 = 0;
    for i in 0..n {
        let u = i as u64;
        let s = u ^ (((u >> 3) & 7) << 0);
        acc ^= s;
    }
    acc
}

#[inline(never)]
fn r_unit_ms(n: i64) -> u64 {
    let mut acc = Ms(0);
    for i in 0..n {
        acc = Ms(acc.0.wrapping_add(i as u64));
    }
    acc.0
}

#[inline(never)]
fn r_read_be(n: i64) -> u64 {
    let buf: [u8; 16] = [
        0x12,0x34,0x56,0x78, 0x9A,0xBC,0xDE,0xF0,
        0x01,0x23,0x45,0x67, 0x89,0xAB,0xCD,0xEF,
    ];
    let mut acc: u64 = 0;
    for i in 0..n {
        let off = ((i * 4) & 12) as usize;
        let v = u32::from_be_bytes(buf[off..off + 4].try_into().unwrap());
        acc = acc.wrapping_add(v as u64);
    }
    acc
}

fn run_u64(name: &str, f: fn(i64) -> u64, n: i64) {
    let t0 = Instant::now();
    let res = black_box(f(black_box(n)));
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!("{} {} {:.3}", name, res, ms);
}

fn run_i64(name: &str, f: fn(i64) -> i64, n: i64) {
    let t0 = Instant::now();
    let res = black_box(f(black_box(n)));
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!("{} {} {:.3}", name, res, ms);
}

fn main() {
    let n100 = black_box(10_000_000i64);
    let n50  = black_box(5_000_000i64);
    run_u64("sat_u8",      r_sat_u8,      n100);
    run_u64("wrap_u8",     r_wrap_u8,     n100);
    run_u64("try_u8",      r_try_u8,      n100);
    run_i64("simd_i32x4",  r_simd_i32x4,  n50);
    run_u64("swizzle_xor", r_swizzle_xor, n100);
    run_u64("unit_ms",     r_unit_ms,     n100);
    run_u64("read_be",     r_read_be,     n50);
}
"""

ZC_WRAPPER_SRC = r"""
#define _POSIX_C_SOURCE 199309L
#include <stdio.h>
#include <time.h>

static uint64_t zc_bench_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
"""


def _parse_out(txt: str) -> Dict[str, Tuple[str, float]]:
    res: Dict[str, Tuple[str, float]] = {}
    for line in txt.strip().splitlines():
        parts = line.split()
        if len(parts) == 3:
            res[parts[0]] = (parts[1], float(parts[2]))
    return res


def _run_median(bin_path: Path) -> Tuple[Dict[str, Tuple[str, float]], Dict[str, float]]:
    all_ms: Dict[str, List[float]] = {}
    last: Dict[str, Tuple[str, float]] = {}
    for _ in range(N_RUNS):
        r = subprocess.run([str(bin_path)], capture_output=True, text=True, check=True)
        parsed = _parse_out(r.stdout)
        last = parsed
        for k, (_, ms) in parsed.items():
            all_ms.setdefault(k, []).append(ms)
    return last, {k: statistics.median(v) for k, v in all_ms.items()}


def _build_zc_bench(td: Path) -> Tuple[Path, float, int]:
    t0 = time.perf_counter()
    c_path = td / "zc_bench.c"
    rc, c_code, _, diags = compile_source(
        ZC_BENCH_SRC,
        filename="zc_bench.zc",
        emit_c_path=str(c_path),
        strict_syntax=True,
    )
    if rc != 0 or c_code is None:
        raise RuntimeError(f"ZC compile failed: {diags}")

    # Inject a tiny timing main() calling the real ZC-emitted functions (noinline)
    bench_main = r"""
#include <stdio.h>
#include <time.h>

static uint64_t _b_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void _b_run_u64(const char *name, uint64_t (*fn)(int64_t), int64_t n) {
    volatile uint64_t sink = 0;
    uint64_t t0 = _b_now_ns();
    sink = fn(n);
    uint64_t t1 = _b_now_ns();
    printf("%s %llu %.3f\n", name, (unsigned long long)sink, (double)(t1 - t0) / 1e6);
}

static void _b_run_i64(const char *name, int64_t (*fn)(int64_t), int64_t n) {
    volatile int64_t sink = 0;
    uint64_t t0 = _b_now_ns();
    sink = fn(n);
    uint64_t t1 = _b_now_ns();
    printf("%s %lld %.3f\n", name, (long long)sink, (double)(t1 - t0) / 1e6);
}

int zc_real_bench_main(void) {
    volatile int64_t n100 = 10000000LL;
    volatile int64_t n50  = 5000000LL;
    _b_run_u64("sat_u8",      zc_fn_bench_sat_u8,      n100);
    _b_run_u64("wrap_u8",     zc_fn_bench_wrap_u8,     n100);
    _b_run_u64("try_u8",      zc_fn_bench_try_u8,      n100);
    _b_run_i64("simd_i32x4",  zc_fn_bench_simd_i32x4,  n50);
    _b_run_u64("swizzle_xor", zc_fn_bench_swizzle_xor, n100);
    _b_run_u64("unit_ms",     zc_fn_bench_unit_ms,     n100);
    _b_run_u64("read_be",     zc_fn_bench_read_be,     n50);
    return 0;
}
"""
    # Rename ZC's generated main to _zc_unused_main and add real C main calling zc_real_bench_main
    patched = c_code.replace("int main(void)", "int _zc_unused_main(void)")
    # Prevent GCC from inlining across the timing call boundary
    for fn_name in (
        "zc_fn_bench_sat_u8",
        "zc_fn_bench_wrap_u8",
        "zc_fn_bench_try_u8",
        "zc_fn_bench_simd_i32x4",
        "zc_fn_bench_swizzle_xor",
        "zc_fn_bench_unit_ms",
        "zc_fn_bench_read_be",
    ):
        patched = patched.replace(
            f"static inline uint64_t {fn_name}(", f"__attribute__((noinline)) static uint64_t {fn_name}("
        ).replace(
            f"static inline int64_t {fn_name}(", f"__attribute__((noinline)) static int64_t {fn_name}("
        )
    patched += bench_main + "\nint main(void) { return zc_real_bench_main(); }\n"
    c_path.write_text(patched, encoding="utf-8")

    bin_path = td / "zc_bench"
    # Print GCC stderr clearly if compilation fails
    r_cc = subprocess.run(
        [GCC, "-std=c11", "-O3", "-march=native", "-I", str(CSRC_DIR), str(c_path), "-o", str(bin_path), *LINK_LIBS],
        capture_output=True,
        text=True,
    )
    if r_cc.returncode != 0:
        raise RuntimeError(f"GCC failed:\n{r_cc.stderr}\n--- tail of generated C ---\n{patched[-2000:]}")
    compile_ms = (time.perf_counter() - t0) * 1000.0
    stripped = td / "zc_bench_stripped"
    shutil.copy2(bin_path, stripped)
    if shutil.which("strip"):
        subprocess.run(["strip", str(stripped)], check=True)
    return bin_path, compile_ms, stripped.stat().st_size


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_bench_lang_") as td_s:
        td = Path(td_s)

        # 1. ZC
        zc_bin, zc_compile_ms, zc_size = _build_zc_bench(td)
        zc_last, zc_med = _run_median(zc_bin)

        # 2. C (-O3 -march=native)
        c_src = td / "c_bench.c"
        c_src.write_text(C_HARNESS_SRC, encoding="utf-8")
        c_bin = td / "c_bench"
        t0 = time.perf_counter()
        subprocess.run(
            [GCC, "-std=c11", "-O3", "-march=native", str(c_src), "-o", str(c_bin)],
            check=True,
            capture_output=True,
            text=True,
        )
        c_compile_ms = (time.perf_counter() - t0) * 1000.0
        c_stripped = td / "c_bench_stripped"
        shutil.copy2(c_bin, c_stripped)
        if shutil.which("strip"):
            subprocess.run(["strip", str(c_stripped)], check=True)
        c_size = c_stripped.stat().st_size
        c_last, c_med = _run_median(c_bin)

        # 3. Rust (-C opt-level=3 -C target-cpu=native)
        rs_med: Optional[Dict[str, float]] = None
        rs_last: Optional[Dict[str, Tuple[str, float]]] = None
        rs_compile_ms = 0.0
        rs_size = 0
        if RUSTC:
            rs_src = td / "r_bench.rs"
            rs_src.write_text(RUST_BENCH_SRC, encoding="utf-8")
            rs_bin = td / "r_bench"
            t0 = time.perf_counter()
            subprocess.run(
                [RUSTC, "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=native", str(rs_src), "-o", str(rs_bin)],
                check=True,
                capture_output=True,
                text=True,
            )
            rs_compile_ms = (time.perf_counter() - t0) * 1000.0
            rs_stripped = td / "r_bench_stripped"
            shutil.copy2(rs_bin, rs_stripped)
            if shutil.which("strip"):
                subprocess.run(["strip", str(rs_stripped)], check=True)
            rs_size = rs_stripped.stat().st_size
            rs_last, rs_med = _run_median(rs_bin)

        # Print comparison table + verify BIT-IDENTICAL checksums!
        keys = ["sat_u8", "wrap_u8", "try_u8", "simd_i32x4", "swizzle_xor", "unit_ms", "read_be"]
        print(f"=== ZC vs C (-O3 -march=native) vs Rust (-O3 -C target-cpu=native) — median of {N_RUNS} runs ===")
        print(f"{'Workload':<14} {'ZC (ms)':>10} {'C (ms)':>10} {'Rust (ms)':>10} {'ZC/C':>8} {'Checksum':>10}")
        print("-" * 68)
        for k in keys:
            z_sum, _ = zc_last[k]
            c_sum, _ = c_last[k]
            ok = z_sum == c_sum
            r_str = "N/A"
            if rs_last is not None and rs_med is not None:
                r_sum, _ = rs_last[k]
                ok = ok and (z_sum == r_sum)
                r_str = f"{rs_med[k]:10.2f}"
            ratio = zc_med[k] / c_med[k] if c_med[k] > 0 else 1.0
            print(f"{k:<14} {zc_med[k]:10.2f} {c_med[k]:10.2f} {r_str:>10} {ratio:7.2f}x {'OK' if ok else 'MISMATCH':>10}")
            if not ok:
                raise AssertionError(f"Checksum mismatch on {k}: zc={z_sum} c={c_sum} rs={rs_last[k][0] if rs_last else None}")
        print("-" * 68)
        print(f"Compile time : ZC={zc_compile_ms:.0f} ms | C={c_compile_ms:.0f} ms | Rust={rs_compile_ms:.0f} ms")
        print(f"Stripped bin : ZC={zc_size} B | C={c_size} B | Rust={rs_size} B")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
