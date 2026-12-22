#!/usr/bin/env python3
"""Verification & exponential-scale benchmark for csrc/zc_blackbox_wfa.h.

Demonstrates exact Signed Hankel / Tensor-Train collapse of global sums over
2^n inputs WITHOUT source/AST access:
  - n = 20 (2^20 = 1,048,576 states): verified against exact brute force.
  - n = 60 (2^60 = 1.15e18 states): impossible to enumerate; verified against
    exact closed-form / transfer-matrix ground truth in Python.
  - C_4^{otimes 2} (n = 4 bits, 16x16 matrix): discovers signed bond rank 9
    strictly below non-negative rank 16!
  - Adversarial splitmix64(x) black-box: cleanly rejected.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile

MOD_NTT = 998_244_353
ZC_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CSRC_DIR = os.path.join(ZC_ROOT, "csrc")


def exact_ising_sum(n: int, mod: int) -> int:
    # f(x) = prod_{i=0}^{n-2} (3 if x_i == x_{i+1} else 2) * prod_{i=0}^{n-1} (2 if x_i else 1)
    # dp[b] = sum over length-k prefixes ending in bit b
    dp0, dp1 = 1, 2
    for _ in range(1, n):
        ndp0 = (dp0 * 3 + dp1 * 2) % mod
        ndp1 = ((dp0 * 2 + dp1 * 3) * 2) % mod
        dp0, dp1 = ndp0, ndp1
    return (dp0 + dp1) % mod


def exact_sq_linear_sum(n: int, mod: int) -> int:
    # E[ (sum_{i=1..n} i * x_i)^2 ] * 2^n
    # = (sum i^2) * 2^{n-1} + (sum_{i!=j} i*j) * 2^{n-2}
    # = (sum i^2) * 2^{n-2} + (sum i)^2 * 2^{n-2}
    s1 = n * (n + 1) // 2
    s2 = n * (n + 1) * (2 * n + 1) // 6
    return ((s2 + s1 * s1) * pow(2, n - 2, mod)) % mod


def exact_mod3_weighted_sum(n: int, mod: int) -> int:
    # sum_{popcount(x) % 3 == 0} prod_{i} (1 + 2 * x_i)
    dp = [1, 0, 0]
    for _ in range(n):
        ndp = [0, 0, 0]
        for r in range(3):
            ndp[r] = (ndp[r] + dp[r]) % mod
            ndp[(r + 1) % 3] = (ndp[(r + 1) % 3] + dp[r] * 3) % mod
        dp = ndp
    return dp[0]


def exact_signed_diff_prod_plus_sq(n: int, mod: int) -> int:
    # sum_{x in {0,1}^n} ( prod(1 + 3*x_i) - prod(1 + 2*x_i) + (sum (i+1)*x_i)^2 )
    p3 = pow(5, n, mod)  # (1 + 4)^n
    p2 = pow(4, n, mod)  # (1 + 3)^n
    sq = exact_sq_linear_sum(n, mod)
    return (p3 - p2 + sq) % mod


def build_c_harness(expected: dict[str, int]) -> str:
    return f"""
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#include "zc_blackbox_wfa.h"

#define MOD_NTT 998244353ULL

static double now_ms(void) {{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec / 1e6;
}}

/* ---- Opaque multivariate black-box functions ---- */

static uint64_t bb_ising(const uint8_t *x, size_t n) {{
    uint64_t v = x[0] ? 2ULL : 1ULL;
    size_t i;
    for (i = 1u; i < n; ++i) {{
        uint64_t pair = (x[i - 1u] == x[i]) ? 3ULL : 2ULL;
        uint64_t field = x[i] ? 2ULL : 1ULL;
        v = (v * pair) % MOD_NTT;
        v = (v * field) % MOD_NTT;
    }}
    return v;
}}

static uint64_t bb_sq_linear(const uint8_t *x, size_t n) {{
    uint64_t s = 0ULL;
    size_t i;
    for (i = 0u; i < n; ++i) {{
        if (x[i]) {{
            s = (s + (uint64_t)(i + 1u)) % MOD_NTT;
        }}
    }}
    return (s * s) % MOD_NTT;
}}

static uint64_t bb_mod3_weighted(const uint8_t *x, size_t n) {{
    size_t cnt = 0u;
    uint64_t w = 1ULL;
    size_t i;
    for (i = 0u; i < n; ++i) {{
        if (x[i]) {{
            ++cnt;
            w = (w * 3ULL) % MOD_NTT;
        }}
    }}
    return (cnt % 3u == 0u) ? w : 0ULL;
}}

static uint64_t bb_signed_diff_prod_plus_sq(const uint8_t *x, size_t n) {{
    uint64_t p3 = 1ULL;
    uint64_t p2 = 1ULL;
    uint64_t s = 0ULL;
    uint64_t diff;
    size_t i;
    for (i = 0u; i < n; ++i) {{
        if (x[i]) {{
            p3 = (p3 * 4ULL) % MOD_NTT;
            p2 = (p2 * 3ULL) % MOD_NTT;
            s = (s + (uint64_t)(i + 1u)) % MOD_NTT;
        }}
    }}
    diff = (p3 >= p2) ? (p3 - p2) : (p3 + MOD_NTT - p2);
    return (diff + (s * s) % MOD_NTT) % MOD_NTT;
}}

static uint64_t bb_c4_kron2(const uint8_t *x, size_t n) {{
    /* 4 bits -> (i, j) in [0,15] x [0,15], index row = (x0,x1,x2,x3) split into
     * two 2-bit pairs for C_4 (i1,j1) and (i2,j2):
     * Use exact cut (x0,x1,x2,x3) as prefix of length 4 -> row=x0..x3, col=x4..x7. */
    (void)n;
    size_t r1 = ((size_t)x[0] << 1u) | (size_t)x[1];
    size_t r2 = ((size_t)x[2] << 1u) | (size_t)x[3];
    size_t c1 = ((size_t)x[4] << 1u) | (size_t)x[5];
    size_t c2 = ((size_t)x[6] << 1u) | (size_t)x[7];
    int e1 = (c1 == r1) || (c1 == ((r1 + 1u) & 3u));
    int e2 = (c2 == r2) || (c2 == ((r2 + 1u) & 3u));
    return (e1 && e2) ? 1ULL : 0ULL;
}}

static uint64_t bb_splitmix_hash(const uint8_t *x, size_t n) {{
    uint64_t z = 0x9e3779b97f4a7c15ULL;
    size_t i;
    for (i = 0u; i < n; ++i) {{
        z ^= ((uint64_t)x[i] << (i & 63u));
        z = (z ^ (z >> 30u)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27u)) * 0x94d049bb133111ebULL;
        z = z ^ (z >> 31u);
    }}
    return z % MOD_NTT;
}}

static uint64_t brute_force_sum(zc_wfa_fn_t fn, size_t n) {{
    uint64_t total = 0ULL;
    uint64_t lim = 1ULL << n;
    uint8_t bits[64];
    uint64_t mask;
    size_t i;
    for (mask = 0ULL; mask < lim; ++mask) {{
        for (i = 0u; i < n; ++i) {{
            bits[i] = (uint8_t)((mask >> i) & 1ULL);
        }}
        total += fn(bits, n);
        if (total >= MOD_NTT) total -= MOD_NTT;
    }}
    return total;
}}

static void run_case(
    const char *label,
    zc_wfa_fn_t fn,
    size_t n,
    size_t max_rank,
    uint64_t expected_sum,
    size_t expected_rank,
    int do_brute
) {{
    zc_wfa_result_t res;
    zc_wfa_status_t st;
    double t0, t1, wfa_ms;

    t0 = now_ms();
    st = zc_wfa_learn_and_sum_mod(fn, n, MOD_NTT, max_rank, 32u, &res);
    t1 = now_ms();
    wfa_ms = t1 - t0;

    if (st != ZC_WFA_OK || res.total_sum != expected_sum || res.max_bond_rank != expected_rank) {{
        fprintf(stderr, "FAIL %s: st=%d sum=%" PRIu64 "(want %" PRIu64 ") rank=%zu(want %zu)\\n",
                label, (int)st, res.total_sum, expected_sum, res.max_bond_rank, expected_rank);
        exit(1);
    }}

    if (do_brute) {{
        double bf_ms;
        uint64_t bf_sum;
        t0 = now_ms();
        bf_sum = brute_force_sum(fn, n);
        t1 = now_ms();
        bf_ms = t1 - t0;
        if (bf_sum != res.total_sum) {{
            fprintf(stderr, "BRUTE MISMATCH %s: bf=%" PRIu64 " wfa=%" PRIu64 "\\n",
                    label, bf_sum, res.total_sum);
            exit(2);
        }}
        printf("PASS %-24s | n=%2zu | r=%2zu | q=%5" PRIu64 "/2^%zu | bf=%6.2f ms | wfa=%5.2f ms | speedup=%7.1fx\\n",
               label, n, res.max_bond_rank, res.queries_used, n, bf_ms, wfa_ms, bf_ms / (wfa_ms > 0.001 ? wfa_ms : 0.001));
    }} else {{
        printf("PASS %-24s | n=%2zu | r=%2zu | q=%5" PRIu64 "/2^%zu | wfa=%5.2f ms | sum=%" PRIu64 "\\n",
               label, n, res.max_bond_rank, res.queries_used, n, wfa_ms, res.total_sum);
    }}
}}

int main(void) {{
    zc_wfa_result_t res;
    zc_wfa_status_t st;

#ifdef RUN_BENCH
    int bf = 1;
#else
    int bf = 0;
#endif

    printf("=== [A] n = 20 (2^20 = 1,048,576 states) ===\\n");
    run_case("ising_20",          bb_ising,                    20u, 16u, {expected['ising_20']}ULL, 2u, bf);
    run_case("sq_linear_20",      bb_sq_linear,                20u, 16u, {expected['sq_20']}ULL,    3u, bf);
    run_case("mod3_weighted_20",  bb_mod3_weighted,            20u, 16u, {expected['mod3_20']}ULL,  3u, bf);

    printf("\\n=== [B] n = 60 (2^60 = 1.15e18 states — IMPOSSIBLE to enumerate!) ===\\n");
    run_case("ising_60",          bb_ising,                    60u, 16u, {expected['ising_60']}ULL, 2u, 0);
    run_case("mod3_weighted_60",  bb_mod3_weighted,            60u, 16u, {expected['mod3_60']}ULL,  3u, 0);
    run_case("signed_diff_sq_60", bb_signed_diff_prod_plus_sq, 60u, 16u, {expected['sdiff_60']}ULL, 5u, 0);

    printf("\\n=== [C] Signed Rank 9 < Non-Negative Rank 16 on C_4^(otimes 2) ===\\n");
    run_case("c4_kron2_8bit",     bb_c4_kron2,                  8u, 16u, 64ULL,                     9u, bf);

    printf("\\n=== [D] Adversarial Cryptographic Black-Box ===\\n");
    st = zc_wfa_learn_and_sum_mod(bb_splitmix_hash, 20u, MOD_NTT, 16u, 32u, &res);
    if (st != ZC_WFA_ERR_NOT_LOW_RANK) {{
        fprintf(stderr, "FAIL adversary_splitmix20: expected NOT_LOW_RANK, got %d\\n", (int)st);
        return 3;
    }}
    printf("PASS %-24s | cleanly rejected (ZC_WFA_ERR_NOT_LOW_RANK)\\n", "adversary_splitmix20");

    printf("\\nALL SIGNED HANKEL / TENSOR-TRAIN CHECKS PASSED\\n");
    return 0;
}}
"""


def main() -> int:
    expected = {
        "ising_20": exact_ising_sum(20, MOD_NTT),
        "sq_20": exact_sq_linear_sum(20, MOD_NTT),
        "mod3_20": exact_mod3_weighted_sum(20, MOD_NTT),
        "ising_60": exact_ising_sum(60, MOD_NTT),
        "mod3_60": exact_mod3_weighted_sum(60, MOD_NTT),
        "sdiff_60": exact_signed_diff_prod_plus_sq(60, MOD_NTT),
    }

    tmpdir = tempfile.mkdtemp(prefix="zc_wfa_test_")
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

        print("=== [1] Strict ISO C11 + UBSan Verification ===")
        subprocess.run(
            base_flags + ["-fsanitize=undefined", "-fno-sanitize-recover=all", src, "-o", bin_ubsan],
            check=True,
        )
        subprocess.run([bin_ubsan], check=True)

        print("\n=== [2] Release (-O3) Exponential Collapse Benchmark ===")
        subprocess.run(base_flags + ["-DRUN_BENCH", src, "-o", bin_bench], check=True)
        subprocess.run([bin_bench], check=True)
        return 0
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
