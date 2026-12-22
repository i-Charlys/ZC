#!/usr/bin/env python3
"""Verification & head-to-head benchmark for 3-Tier csrc/zc_blackbox_accel.h.

Tests:
  Tier 1 (C-finite / Koopman — O(r^2 log N)):
    1. Opaque Fibonacci mod 10^9+7 (r=2) at N=100_000 and N=10^18.
    2. Opaque Tribonacci mod 10^9+7 (r=3) at N=100_000.
    3. Opaque 5-term recurrence mod 998244353 (r=5) at N=100_000.
    4. Opaque degree-4 polynomial via 3-Prime Garner CRT u64 (r=5) at N=10_000.
    5. Nonlinear opaque fib(n)^2 mod 10^9+7 (Koopman r=3) at N=10^18.
    6. Nonlinear opaque fib(n)^3 mod 10^9+7 (Koopman r=4) at N=10^18.
  Tier 2 (Nonlinear Projective Möbius–Riccati — O(log N)):
    7. Opaque x_{n+1} = (3*x_n + 5) / (2*x_n + 7) mod 998244353 at N=100_000 and N=10^18.
  Tier 3 (Holonomic / P-Recursive Order-1 — O(sqrt(N) log N) via NTT BGS):
    8. Opaque n! mod 998244353 at N=100_000.
    9. Opaque Catalan C_n mod 998244353 at N=100_000.
   10. Opaque Central Binomial C(2n, n) mod 998244353 at N=100_000.
  Tier 0 (Adversarial Rejection):
   11. Opaque splitmix64(n) % 998244353 cleanly rejected across all 3 tiers.

Head-to-head benchmark (GCC -O3, no sanitizer):
  - Tier 1: fib(50M) and fib^2(50M)
  - Tier 2: mobius_riccati(50M)
  - Tier 3: factorial(50M) and catalan(20M)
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
    return mat_pow([[1, 1], [1, 0]], n - 1, mod)[0][0] % mod


def exact_tribonacci_mod(n: int, mod: int) -> int:
    init = [0, 1, 1]
    if n < 3:
        return init[n] % mod
    m = mat_pow([[1, 1, 1], [1, 0, 0], [0, 1, 0]], n - 2, mod)
    return (m[0][0] + m[0][1]) % mod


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


def exact_mobius_mod(n: int, mod: int) -> int:
    # x_{n+1} = (3*x_n + 5) / (2*x_n + 7), x_0 = 1
    m = mat_pow([[3, 5], [2, 7]], n, mod)
    u = (m[0][0] * 1 + m[0][1] * 1) % mod
    v = (m[1][0] * 1 + m[1][1] * 1) % mod
    return (u * pow(v, mod - 2, mod)) % mod


def exact_fact_mod(n: int, mod: int) -> int:
    r = 1
    for i in range(2, n + 1):
        r = (r * i) % mod
    return r


def exact_catalan_mod(n: int, mod: int) -> int:
    # C_n = (2n)! / (n! * (n+1)!)
    f_n = exact_fact_mod(n, mod)
    f_2n = f_n
    for i in range(n + 1, 2 * n + 1):
        f_2n = (f_2n * i) % mod
    denom = (f_n * ((f_n * (n + 1)) % mod)) % mod
    return (f_2n * pow(denom, mod - 2, mod)) % mod


def exact_central_binom_mod(n: int, mod: int) -> int:
    return (exact_catalan_mod(n, mod) * (n + 1)) % mod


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

static uint64_t bb_fib_sq_mod(uint64_t n) {{
    uint64_t f = bb_fib_mod(n);
    return (f * f) % MOD_1E9_7;
}}

static uint64_t bb_mobius_mod(uint64_t n) {{
    /* FAIR projective (u, v) baseline: ZERO inv_mod inside the loop, only 1 at the end! */
    uint64_t u = 1ULL, v = 1ULL;
    uint64_t i;
    for (i = 0ULL; i < n; ++i) {{
        uint64_t nu = (3ULL * u + 5ULL * v) % MOD_NTT;
        uint64_t nv = (2ULL * u + 7ULL * v) % MOD_NTT;
        u = nu;
        v = nv;
    }}
    return (u * zc_bb_inv_mod(v, MOD_NTT)) % MOD_NTT;
}}

#ifndef RUN_BENCH
static uint64_t bb_fib_then_zero(uint64_t n) {{
    if (n >= 1000ULL) return 0ULL;
    return bb_fib_mod(n);
}}
#endif

static uint64_t bb_factorial_ntt(uint64_t n) {{
    uint64_t r = 1ULL;
    uint64_t i;
    for (i = 2ULL; i <= n; ++i) {{
        r = (r * (i % MOD_NTT)) % MOD_NTT;
    }}
    return r;
}}

static uint64_t bb_factorial_1e9_7(uint64_t n) {{
    uint64_t r = 1ULL;
    uint64_t i;
    for (i = 2ULL; i <= n; ++i) {{
        r = (r * (i % MOD_1E9_7)) % MOD_1E9_7;
    }}
    return r;
}}

static uint64_t bb_catalan_1e9_7(uint64_t n) {{
    uint64_t c = 1ULL;
    uint64_t i;
    for (i = 0ULL; i < n; ++i) {{
        uint64_t num = (4ULL * i + 2ULL) % MOD_1E9_7;
        uint64_t den = (i + 2ULL) % MOD_1E9_7;
        c = (c * num) % MOD_1E9_7;
        c = (c * zc_bb_inv_mod(den, MOD_1E9_7)) % MOD_1E9_7;
    }}
    return c;
}}

static uint64_t bb_catalan_ntt(uint64_t n) {{
    uint64_t c = 1ULL;
    uint64_t i;
    for (i = 0ULL; i < n; ++i) {{
        uint64_t num = (4ULL * i + 2ULL) % MOD_NTT;
        uint64_t den = (i + 2ULL) % MOD_NTT;
        c = (c * num) % MOD_NTT;
        c = (c * zc_bb_inv_mod(den, MOD_NTT)) % MOD_NTT;
    }}
    return c;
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
        a = b; b = c; c = d;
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
        w[0] = w[1]; w[1] = w[2]; w[2] = w[3]; w[3] = w[4]; w[4] = next;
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

static uint64_t bb_central_binom_ntt(uint64_t n) {{
    uint64_t c = 1ULL;
    uint64_t i;
    for (i = 0ULL; i < n; ++i) {{
        uint64_t num = (4ULL * i + 2ULL) % MOD_NTT;
        uint64_t den = (i + 1ULL) % MOD_NTT;
        c = (c * num) % MOD_NTT;
        c = (c * zc_bb_inv_mod(den, MOD_NTT)) % MOD_NTT;
    }}
    return c;
}}

static uint64_t bb_splitmix64_ntt(uint64_t n) {{
    uint64_t z = n + 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30u)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27u)) * 0x94d049bb133111ebULL;
    z = z ^ (z >> 31u);
    return z % MOD_NTT;
}}
#endif

#ifdef RUN_BENCH
static double now_ns(void) {{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}}

static uint64_t call_opaque(zc_bb_fn_t fn, uint64_t n) {{
    return fn(n);
}}

static void run_bench_one(
    const char *label,
    zc_bb_fn_t fn,
    uint64_t mod_p,
    uint64_t N,
    int reps,
    zc_bb_tier_t want_tier
) {{
    uint64_t dval, aval = 0ULL;
    size_t rank = 0u;
    zc_bb_tier_t tier = ZC_BB_TIER_NONE;
    double t0, t1, dns, ans;
    int r;

    t0 = now_ns();
    dval = call_opaque(fn, N);
    t1 = now_ns();
    dns = t1 - t0;

    t0 = now_ns();
    for (r = 0; r < reps; ++r) {{
        zc_bb_status_t st = zc_bb_auto_accelerate_mod(fn, mod_p, 16u, 8u, N, &aval, &rank, &tier);
        if (st != ZC_BB_OK || tier != want_tier) {{
            fprintf(stderr, "BENCH FAIL %s: st=%d tier=%d want_tier=%d\\n",
                    label, (int)st, (int)tier, (int)want_tier);
            exit(1);
        }}
    }}
    t1 = now_ns();
    ans = (t1 - t0) / (double)reps;

    if (aval != dval) {{
        fprintf(stderr, "BENCH MISMATCH %s: direct=%" PRIu64 " accel=%" PRIu64 "\\n",
                label, dval, aval);
        exit(2);
    }}
    if (ans < 1000000.0) {{
        printf("BENCH %-22s | T%d r=%zu | direct=%8.2f ms | accel=%7.2f us | speedup=%8.1fx\\n",
               label, (int)tier, rank, dns / 1e6, ans / 1e3, dns / ans);
    }} else {{
        printf("BENCH %-22s | T%d r=%zu | direct=%8.2f ms | accel=%7.2f ms | speedup=%8.2fx\\n",
               label, (int)tier, rank, dns / 1e6, ans / 1e6, dns / ans);
    }}
}}

int main(void) {{
    run_bench_one("fib(50M)",            bb_fib_mod,       MOD_1E9_7, 50000000ULL, 500, ZC_BB_TIER_CFINITE);
    run_bench_one("fib^2(50M) [Koopman]",bb_fib_sq_mod,    MOD_1E9_7, 50000000ULL, 500, ZC_BB_TIER_CFINITE);
    run_bench_one("mobius(50M) [Riccati]",bb_mobius_mod,   MOD_NTT,   50000000ULL, 500, ZC_BB_TIER_MOBIUS);
    run_bench_one("factorial(50M) [NTT]",bb_factorial_ntt, MOD_NTT,   50000000ULL,  10, ZC_BB_TIER_HOLONOMIC);
    run_bench_one("fact(50M) [1e9+7 3P]",bb_factorial_1e9_7,MOD_1E9_7,50000000ULL,   5, ZC_BB_TIER_HOLONOMIC);
    run_bench_one("catalan(20M) [NTT]",  bb_catalan_ntt,   MOD_NTT,   20000000ULL,  10, ZC_BB_TIER_HOLONOMIC);
    run_bench_one("cat(20M) [1e9+7 3P]", bb_catalan_1e9_7, MOD_1E9_7, 20000000ULL,   5, ZC_BB_TIER_HOLONOMIC);
    return 0;
}}
#else
static void expect_ok(
    const char *name,
    zc_bb_status_t st,
    uint64_t got,
    uint64_t want,
    size_t r,
    size_t wr,
    zc_bb_tier_t tier,
    zc_bb_tier_t want_tier
) {{
    if (st != ZC_BB_OK || got != want || r != wr || tier != want_tier) {{
        fprintf(stderr, "FAIL %s: st=%d tier=%d(want %d) r=%zu(want %zu) got=%" PRIu64 " want=%" PRIu64 "\\n",
                name, (int)st, (int)tier, (int)want_tier, r, wr, got, want);
        exit(1);
    }}
    printf("PASS %-26s | T%d r=%zu | val=%" PRIu64 "\\n", name, (int)tier, r, got);
}}

static void expect_reject(const char *name, zc_bb_status_t st, zc_bb_tier_t tier) {{
    if (st != ZC_BB_ERR_NOT_LOW_RANK || tier != ZC_BB_TIER_NONE) {{
        fprintf(stderr, "FAIL %s: expected NOT_LOW_RANK/T0, got st=%d tier=%d\\n",
                name, (int)st, (int)tier);
        exit(1);
    }}
    printf("PASS %-26s | cleanly rejected across all 3 tiers\\n", name);
}}

int main(void) {{
    uint64_t val = 0ULL;
    size_t rank = 0u;
    zc_bb_tier_t tier = ZC_BB_TIER_NONE;
    zc_bb_status_t st;

    /* Tier 1: C-finite & Koopman */
    st = zc_bb_auto_accelerate_mod(bb_fib_mod, MOD_1E9_7, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("fib_mod(1e5)", st, val, {expected['fib_1e5']}ULL, rank, 2u, tier, ZC_BB_TIER_CFINITE);

    st = zc_bb_auto_accelerate_mod(bb_fib_mod, MOD_1E9_7, 16u, 8u, 1000000000000000000ULL, &val, &rank, &tier);
    expect_ok("fib_mod(1e18)", st, val, {expected['fib_1e18']}ULL, rank, 2u, tier, ZC_BB_TIER_CFINITE);

    st = zc_bb_auto_accelerate_mod(bb_tribonacci_mod, MOD_1E9_7, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("tribonacci_mod(1e5)", st, val, {expected['trib_1e5']}ULL, rank, 3u, tier, ZC_BB_TIER_CFINITE);

    st = zc_bb_auto_accelerate_mod(bb_rec5_mod, MOD_NTT, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("rec5_mod(1e5)", st, val, {expected['rec5_1e5']}ULL, rank, 5u, tier, ZC_BB_TIER_CFINITE);

    st = zc_bb_discover_and_eval_u64(bb_poly4_u64, 16u, 8u, 10000ULL, &val, &rank);
    expect_ok("poly4_u64_crt(1e4)", st, val, {expected['poly4_1e4']}ULL, rank, 5u, ZC_BB_TIER_CFINITE, ZC_BB_TIER_CFINITE);

    st = zc_bb_auto_accelerate_mod(bb_fib_sq_mod, MOD_1E9_7, 16u, 8u, 1000000000000000000ULL, &val, &rank, &tier);
    expect_ok("koopman_fib_sq(1e18)", st, val, {expected['fib_sq_1e18']}ULL, rank, 3u, tier, ZC_BB_TIER_CFINITE);

    st = zc_bb_auto_accelerate_mod(bb_fib_cube_mod, MOD_1E9_7, 16u, 8u, 1000000000000000000ULL, &val, &rank, &tier);
    expect_ok("koopman_fib_cube(1e18)", st, val, {expected['fib_cube_1e18']}ULL, rank, 4u, tier, ZC_BB_TIER_CFINITE);

    /* Tier 2: Nonlinear Projective Mobius-Riccati */
    st = zc_bb_auto_accelerate_mod(bb_mobius_mod, MOD_NTT, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("mobius_riccati(1e5)", st, val, {expected['mobius_1e5']}ULL, rank, 2u, tier, ZC_BB_TIER_MOBIUS);

    st = zc_bb_auto_accelerate_mod(bb_mobius_mod, MOD_NTT, 16u, 8u, 1000000000000000000ULL, &val, &rank, &tier);
    expect_ok("mobius_riccati(1e18)", st, val, {expected['mobius_1e18']}ULL, rank, 2u, tier, ZC_BB_TIER_MOBIUS);

    /* Tier 3: Holonomic / P-Recursive Order-1 via NTT Bostan-Gaudry-Schost */
    st = zc_bb_auto_accelerate_mod(bb_factorial_ntt, MOD_NTT, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("factorial_ntt(1e5)", st, val, {expected['fact_1e5']}ULL, rank, 1u, tier, ZC_BB_TIER_HOLONOMIC);

    st = zc_bb_auto_accelerate_mod(bb_catalan_ntt, MOD_NTT, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("catalan_ntt(1e5)", st, val, {expected['cat_1e5']}ULL, rank, 1u, tier, ZC_BB_TIER_HOLONOMIC);

    st = zc_bb_auto_accelerate_mod(bb_central_binom_ntt, MOD_NTT, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("central_binom_ntt(1e5)", st, val, {expected['cbinom_1e5']}ULL, rank, 1u, tier, ZC_BB_TIER_HOLONOMIC);

    /* Tier 3 on NON-NTT prime 10^9 + 7 via 3-Prime NTT + Lean-verified Garner CRT */
    st = zc_bb_auto_accelerate_mod(bb_factorial_1e9_7, MOD_1E9_7, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("factorial_1e9_7(1e5)", st, val, {expected['fact_1e9_7_1e5']}ULL, rank, 1u, tier, ZC_BB_TIER_HOLONOMIC);

    st = zc_bb_auto_accelerate_mod(bb_catalan_1e9_7, MOD_1E9_7, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_ok("catalan_1e9_7(1e5)", st, val, {expected['cat_1e9_7_1e5']}ULL, rank, 1u, tier, ZC_BB_TIER_HOLONOMIC);

    /* Tier 0: Adversarial non-structured black-box */
    st = zc_bb_auto_accelerate_mod(bb_splitmix64_ntt, MOD_NTT, 16u, 8u, 100000ULL, &val, &rank, &tier);
    expect_reject("adversary_splitmix64", st, tier);

    /* Safety-critical epistemic honesty: piecewise fib-then-zero MUST be flagged EMPIRICAL_ONLY! */
    {{
        zc_bb_report_t rep;
        st = zc_bb_auto_accelerate_report_mod(bb_fib_then_zero, MOD_1E9_7, 16u, 8u, 5000ULL, &rep);
        if (st != ZC_BB_OK || rep.cert != ZC_BB_CERT_EMPIRICAL_ONLY) {{
            fprintf(stderr, "FAIL safety_cert_flag: expected EMPIRICAL_ONLY, got cert=%d\\n", (int)rep.cert);
            exit(1);
        }}
        printf("PASS %-26s | honestly flagged EMPIRICAL_ONLY (q=%" PRIu64 ")\\n",
               "safety_needle_cert_flag", rep.samples_used);
    }}

    printf("ALL 16 THREE-TIER BLACK-BOX CHECKS PASSED\\n");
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
        "mobius_1e5": exact_mobius_mod(100_000, MOD_NTT),
        "mobius_1e18": exact_mobius_mod(10**18, MOD_NTT),
        "fact_1e5": exact_fact_mod(100_000, MOD_NTT),
        "cat_1e5": exact_catalan_mod(100_000, MOD_NTT),
        "cbinom_1e5": exact_central_binom_mod(100_000, MOD_NTT),
        "fact_1e9_7_1e5": exact_fact_mod(100_000, MOD_1E9_7),
        "cat_1e9_7_1e5": exact_catalan_mod(100_000, MOD_1E9_7),
    }

    tmpdir = tempfile.mkdtemp(prefix="zc_bb3_test_")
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

        print("=== [1] Compiling & Running Strict ISO C11 + UBSan Tests (3 Tiers) ===")
        subprocess.run(
            base_flags + ["-fsanitize=undefined", "-fno-sanitize-recover=all", src, "-o", bin_ubsan],
            check=True,
        )
        subprocess.run([bin_ubsan], check=True)

        print("\n=== [2] Compiling & Running Head-to-Head 3-Tier Benchmark ===")
        subprocess.run(base_flags + ["-DRUN_BENCH", src, "-o", bin_bench], check=True)
        subprocess.run([bin_bench], check=True)
        return 0
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
