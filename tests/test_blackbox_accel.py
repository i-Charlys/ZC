#!/usr/bin/env python3
"""Verification & head-to-head benchmark for csrc/zc_blackbox_accel.h.

Tests:
  1. Opaque Fibonacci mod 10^9+7 (r=2) at N=100_000 and N=10^18.
  2. Opaque Tribonacci mod 10^9+7 (r=3) at N=100_000.
  3. Opaque 5-term recurrence mod 998244353 (r=5) at N=100_000.
  4. Opaque degree-4 polynomial via 3-Prime Garner CRT u64 (r=5) at N=10_000.
  5. Nonlinear opaque fib(n)^2 mod 10^9+7 (Koopman r=3) at N=10^18.
  6. Nonlinear opaque fib(n)^3 mod 10^9+7 (Koopman r=4) at N=10^18.
  7. Adversarial non-low-rank black-boxes: splitmix64(n) % p and n! % p
     MUST be cleanly rejected with ZC_BB_ERR_NOT_LOW_RANK.
  8. Head-to-head benchmark at N = 50,000,000 comparing direct opaque
     black-box evaluation vs ZC Black-Box Hankel–Kitamasa acceleration.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile

MOD_1E9_7 = 1_000_000_007
MOD_NTT = 998_244_353
ZC_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CSRC_DIR = os.path.join(ZC_ROOT, "csrc")


def mat_mul(a: list[list[int]], b: list[list[int]], mod: int) -> list[list[int]]:
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(n):
                out[i][j] = (out[i][j] + aik * b[k][j]) % mod
    return out


def mat_pow(m: list[list[int]], exp: int, mod: int) -> list[list[int]]:
    n = len(m)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in m]
    while exp > 0:
        if exp & 1:
            res = mat_mul(res, base, mod)
        base = mat_mul(base, base, mod)
        exp >>= 1
    return res


def exact_fib_mod(n: int, mod: int) -> int:
    if n == 0:
        return 0
    m = mat_pow([[1, 1], [1, 0]], n - 1, mod)
    return m[0][0] % mod


def exact_tribonacci_mod(n: int, mod: int) -> int:
    init = [0, 1, 1]
    if n < 3:
        return init[n] % mod
    # a[n] = a[n-1] + a[n-2] + a[n-3]
    trans = [
        [1, 1, 1],
        [1, 0, 0],
        [0, 1, 0],
    ]
    m = mat_pow(trans, n - 2, mod)
    return (m[0][0] * 1 + m[0][1] * 1 + m[0][2] * 0) % mod


def exact_rec5_mod(n: int, mod: int) -> int:
    init = [1, 2, 0, 3, 5]
    rec = [2, 3, mod - 1, 5, 7]
    if n < 5:
        return init[n] % mod
    trans = [rec] + [[1 if j == i else 0 for j in range(5)] for i in range(4)]
    m = mat_pow(trans, n - 4, mod)
    return sum(m[0][j] * init[4 - j] for j in range(5)) % mod


def exact_poly4(n: int) -> int:
    return 3 * n**4 - 7 * n**3 + 11 * n**2 - 5 * n + 42


def build_c_harness(expected: dict[str, int]) -> str:
    return f"""
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#include "zc_blackbox_accel.h"

#define MOD_1E9_7 1000000007ULL
#define MOD_NTT   998244353ULL

/* ---- Opaque black-box functions ---- */

static uint64_t bb_fib_mod(uint64_t n) {{
    uint64_t a = 0ULL, b = 1ULL;
    uint64_t i;
    if (n == 0ULL) return 0ULL;
    for (i = 1ULL; i < n; ++i) {{
        uint64_t c = a + b;
        if (c >= MOD_1E9_7) c -= MOD_1E9_7;
        a = b;
        b = c;
    }}
    return b;
}}

#ifndef RUN_BENCH
static uint64_t bb_tribonacci_mod(uint64_t n) {{
    uint64_t a = 0ULL, b = 1ULL, c = 1ULL;
    uint64_t i;
    if (n == 0ULL) return 0ULL;
    if (n <= 2ULL) return 1ULL;
    for (i = 3ULL; i <= n; ++i) {{
        uint64_t d = a + b;
        if (d >= MOD_1E9_7) d -= MOD_1E9_7;
        d += c;
        if (d >= MOD_1E9_7) d -= MOD_1E9_7;
        a = b;
        b = c;
        c = d;
    }}
    return c;
}}

static uint64_t bb_rec5_mod(uint64_t n) {{
    uint64_t w[5] = {{1ULL, 2ULL, 0ULL, 3ULL, 5ULL}};
    uint64_t rec[5] = {{2ULL, 3ULL, MOD_NTT - 1ULL, 5ULL, 7ULL}};
    uint64_t i;
    if (n < 5ULL) return w[n];
    for (i = 5ULL; i <= n; ++i) {{
        uint64_t next = 0ULL;
        size_t k;
        for (k = 0u; k < 5u; ++k) {{
            uint64_t t = (rec[k] * w[4u - k]) % MOD_NTT;
            next += t;
            if (next >= MOD_NTT) next -= MOD_NTT;
        }}
        w[0] = w[1];
        w[1] = w[2];
        w[2] = w[3];
        w[3] = w[4];
        w[4] = next;
    }}
    return w[4];
}}

static uint64_t bb_poly4_u64(uint64_t n) {{
    int64_t x = (int64_t)n;
    int64_t v = 3 * x * x * x * x - 7 * x * x * x + 11 * x * x - 5 * x + 42;
    return (uint64_t)v;
}}

static uint64_t bb_fib_cube_mod(uint64_t n) {{
    uint64_t f = bb_fib_mod(n);
    uint64_t f2 = (f * f) % MOD_1E9_7;
    return (f2 * f) % MOD_1E9_7;
}}

static uint64_t bb_splitmix64_mod(uint64_t n) {{
    uint64_t z = n + 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30u)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27u)) * 0x94d049bb133111ebULL;
    z = z ^ (z >> 31u);
    return z % MOD_1E9_7;
}}

static uint64_t bb_factorial_mod(uint64_t n) {{
    uint64_t r = 1ULL;
    uint64_t i;
    for (i = 2ULL; i <= n; ++i) {{
        r = (r * (i % MOD_1E9_7)) % MOD_1E9_7;
    }}
    return r;
}}
#endif

static uint64_t bb_fib_sq_mod(uint64_t n) {{
    uint64_t f = bb_fib_mod(n);
    return (f * f) % MOD_1E9_7;
}}

#ifdef RUN_BENCH
static double now_ns(void) {{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}}

static uint64_t call_opaque(zc_bb_fn_t fn, uint64_t n) {{
    return fn(n);
}}

int main(void) {{
    const uint64_t N = 50000000ULL;
    volatile uint64_t sink = 0ULL;
    uint64_t direct_val, accel_val;
    size_t rank = 0u;
    double t0, t1, direct_ns, accel_ns;
    int rep;

    /* Benchmark 1: Opaque Fibonacci */
    t0 = now_ns();
    direct_val = call_opaque(bb_fib_mod, N);
    t1 = now_ns();
    sink ^= direct_val;
    direct_ns = t1 - t0;

    t0 = now_ns();
    for (rep = 0; rep < 1000; ++rep) {{
        zc_bb_status_t st = zc_bb_discover_and_eval_mod(
            bb_fib_mod, MOD_1E9_7, 16u, 8u, N, &accel_val, &rank);
        if (st != ZC_BB_OK) return 1;
        sink ^= accel_val;
    }}
    t1 = now_ns();
    accel_ns = (t1 - t0) / 1000.0;
    if (accel_val != direct_val || rank != 2u) {{
        fprintf(stderr, "BENCH MISMATCH fib: direct=%" PRIu64 " accel=%" PRIu64 " rank=%zu\\n",
                direct_val, accel_val, rank);
        return 2;
    }}
    printf("BENCH fib(50M)    | rank=%zu | direct=%9.2f ms | accel=%6.2f us | speedup=%8.1fx\\n",
           rank, direct_ns / 1e6, accel_ns / 1e3, direct_ns / accel_ns);

    /* Benchmark 2: Opaque Nonlinear fib(n)^2 (Koopman rank 3) */
    t0 = now_ns();
    direct_val = call_opaque(bb_fib_sq_mod, N);
    t1 = now_ns();
    sink ^= direct_val;
    direct_ns = t1 - t0;

    t0 = now_ns();
    for (rep = 0; rep < 1000; ++rep) {{
        zc_bb_status_t st = zc_bb_discover_and_eval_mod(
            bb_fib_sq_mod, MOD_1E9_7, 16u, 8u, N, &accel_val, &rank);
        if (st != ZC_BB_OK) return 3;
        sink ^= accel_val;
    }}
    t1 = now_ns();
    accel_ns = (t1 - t0) / 1000.0;
    if (accel_val != direct_val || rank != 3u) {{
        fprintf(stderr, "BENCH MISMATCH fib^2: direct=%" PRIu64 " accel=%" PRIu64 " rank=%zu\\n",
                direct_val, accel_val, rank);
        return 4;
    }}
    printf("BENCH fib^2(50M)  | rank=%zu | direct=%9.2f ms | accel=%6.2f us | speedup=%8.1fx\\n",
           rank, direct_ns / 1e6, accel_ns / 1e3, direct_ns / accel_ns);
    (void)sink;
    return 0;
}}
#else
static void expect_ok(const char *name, zc_bb_status_t st, uint64_t got, uint64_t want, size_t r, size_t wr) {{
    if (st != ZC_BB_OK || got != want || r != wr) {{
        fprintf(stderr, "FAIL %s: st=%d got=%" PRIu64 " want=%" PRIu64 " rank=%zu want_rank=%zu\\n",
                name, (int)st, got, want, r, wr);
        exit(1);
    }}
    printf("PASS %-24s | rank=%zu | val=%" PRIu64 "\\n", name, r, got);
}}

static void expect_reject(const char *name, zc_bb_status_t st) {{
    if (st != ZC_BB_ERR_NOT_LOW_RANK) {{
        fprintf(stderr, "FAIL %s: expected NOT_LOW_RANK, got st=%d\\n", name, (int)st);
        exit(1);
    }}
    printf("PASS %-24s | cleanly rejected (ZC_BB_ERR_NOT_LOW_RANK)\\n", name);
}}

int main(void) {{
    uint64_t val = 0ULL;
    size_t rank = 0u;
    zc_bb_status_t st;

    st = zc_bb_discover_and_eval_mod(bb_fib_mod, MOD_1E9_7, 16u, 8u, 100000ULL, &val, &rank);
    expect_ok("fib_mod(1e5)", st, val, {expected['fib_1e5']}ULL, rank, 2u);

    st = zc_bb_discover_and_eval_mod(bb_fib_mod, MOD_1E9_7, 16u, 8u, 1000000000000000000ULL, &val, &rank);
    expect_ok("fib_mod(1e18)", st, val, {expected['fib_1e18']}ULL, rank, 2u);

    st = zc_bb_discover_and_eval_mod(bb_tribonacci_mod, MOD_1E9_7, 16u, 8u, 100000ULL, &val, &rank);
    expect_ok("tribonacci_mod(1e5)", st, val, {expected['trib_1e5']}ULL, rank, 3u);

    st = zc_bb_discover_and_eval_mod(bb_rec5_mod, MOD_NTT, 16u, 8u, 100000ULL, &val, &rank);
    expect_ok("rec5_mod(1e5)", st, val, {expected['rec5_1e5']}ULL, rank, 5u);

    st = zc_bb_discover_and_eval_u64(bb_poly4_u64, 16u, 8u, 10000ULL, &val, &rank);
    expect_ok("poly4_u64_crt(1e4)", st, val, {expected['poly4_1e4']}ULL, rank, 5u);

    st = zc_bb_discover_and_eval_mod(bb_fib_sq_mod, MOD_1E9_7, 16u, 8u, 1000000000000000000ULL, &val, &rank);
    expect_ok("koopman_fib_sq(1e18)", st, val, {expected['fib_sq_1e18']}ULL, rank, 3u);

    st = zc_bb_discover_and_eval_mod(bb_fib_cube_mod, MOD_1E9_7, 16u, 8u, 1000000000000000000ULL, &val, &rank);
    expect_ok("koopman_fib_cube(1e18)", st, val, {expected['fib_cube_1e18']}ULL, rank, 4u);

    st = zc_bb_discover_and_eval_mod(bb_splitmix64_mod, MOD_1E9_7, 16u, 8u, 100000ULL, &val, &rank);
    expect_reject("adversary_splitmix64", st);

    st = zc_bb_discover_and_eval_mod(bb_factorial_mod, MOD_1E9_7, 16u, 8u, 100000ULL, &val, &rank);
    expect_reject("adversary_factorial", st);

    printf("ALL 9 BLACK-BOX CHECKS PASSED\\n");
    return 0;
}}
#endif
"""


def main() -> int:
    fib_1e18 = exact_fib_mod(10**18, MOD_1E9_7)
    expected = {
        "fib_1e5": exact_fib_mod(100_000, MOD_1E9_7),
        "fib_1e18": fib_1e18,
        "trib_1e5": exact_tribonacci_mod(100_000, MOD_1E9_7),
        "rec5_1e5": exact_rec5_mod(100_000, MOD_NTT),
        "poly4_1e4": exact_poly4(10_000),
        "fib_sq_1e18": (fib_1e18 * fib_1e18) % MOD_1E9_7,
        "fib_cube_1e18": pow(fib_1e18, 3, MOD_1E9_7),
    }

    tmpdir = tempfile.mkdtemp(prefix="zc_bb_test_")
    try:
        src = os.path.join(tmpdir, "harness.c")
        bin_ubsan = os.path.join(tmpdir, "test_ubsan")
        bin_bench = os.path.join(tmpdir, "test_bench")
        with open(src, "w", encoding="utf-8") as f:
            f.write(build_c_harness(expected))

        base_flags = [
            "gcc",
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            f"-I{CSRC_DIR}",
        ]

        print("=== [1] Compiling & Running Strict ISO C11 + UBSan Tests ===")
        subprocess.run(
            base_flags + ["-fsanitize=undefined", "-fno-sanitize-recover=all", src, "-o", bin_ubsan],
            check=True,
        )
        subprocess.run([bin_ubsan], check=True)

        print("\n=== [2] Compiling & Running Head-to-Head Benchmark (N = 50M) ===")
        subprocess.run(base_flags + ["-DRUN_BENCH", src, "-o", bin_bench], check=True)
        subprocess.run([bin_bench], check=True)
        return 0
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
