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


def exact_ising_tilted_sum(n: int, mod: int, lambdas: list[int]) -> int:
    dp0, dp1 = 1, (2 * lambdas[0]) % mod
    for k in range(1, n):
        ndp0 = (dp0 * 3 + dp1 * 2) % mod
        ndp1 = ((dp0 * 2 + dp1 * 3) * 2 * lambdas[k]) % mod
        dp0, dp1 = ndp0, ndp1
    return (dp0 + dp1) % mod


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

static uint64_t bb_sparse_walsh_40(const uint8_t *x, size_t n) {{
    /* 3-sparse XOR/parity mixture on n = 40 bits (2^40 = 1.1e12 states!):
     *   f(x) = 7 * chi_m1(x) - 11 * chi_m2(x) + 13 * chi_m3(x)  (mod p). */
    const uint64_t masks[3] = {{0x0000000555ULL, 0x00000aaa01ULL, 0x00000f0f0fULL}};
    const int64_t coefs[3] = {{7, -11, 13}};
    uint64_t x_bits = 0ULL;
    int64_t acc = 0;
    size_t i;
    for (i = 0u; i < n; ++i) {{
        if (x[i]) x_bits |= (1ULL << i);
    }}
    for (i = 0u; i < 3u; ++i) {{
        acc += coefs[i] * zc_wfa_parity_sign_u64(masks[i], x_bits);
    }}
    return (acc >= 0) ? ((uint64_t)acc % MOD_NTT) : (MOD_NTT - ((uint64_t)(-acc) % MOD_NTT)) % MOD_NTT;
}}

static uint64_t bb_needle_40(const uint8_t *x, size_t n) {{
    /* Safety-critical needle-in-a-haystack: 1 iff x == 0xdeadbeefULL, else 0. */
    uint64_t v = 0ULL;
    size_t i;
    for (i = 0u; i < n; ++i) {{
        if (x[i]) v |= (1ULL << i);
    }}
    return (v == 0x00000000deadbeefULL) ? 1ULL : 0ULL;
}}

static uint64_t bb_clifford_parity_mix(const uint8_t *x, size_t n) {{
    /* 3-sparse XOR/parity mixture on n=12 bits (4096 nonzero outputs in standard basis!).
     * f(x) = 7 * chi_{0x155}(x) + 11 * chi_{0xaaa}(x) + 13 * chi_{0xfff}(x) (mod p). */
    const uint64_t masks[3] = {{0x155ULL, 0xaaaULL, 0xfffULL}};
    const uint64_t coefs[3] = {{7ULL, 11ULL, 13ULL}};
    uint64_t acc = 0ULL;
    size_t t, i;
    for (t = 0u; t < 3u; ++t) {{
        uint64_t par = 0ULL;
        for (i = 0u; i < n; ++i) {{
            if (((masks[t] >> i) & 1ULL) && x[i]) par ^= 1ULL;
        }}
        if (par == 0ULL) {{
            acc = (acc + coefs[t]) % MOD_NTT;
        }} else {{
            acc = (acc + MOD_NTT - coefs[t]) % MOD_NTT;
        }}
    }}
    return acc;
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

    printf("\\n=== [E] Cross-Domain Bridges (Folding + Tilting + Clifford/Walsh) ===\\n");
    {{
        uint64_t tr[4] = {{10ULL, 20ULL, 30ULL, 40ULL}};
        uint64_t pr_ok[4] = {{10ULL, 20ULL, 30ULL, 40ULL}};
        uint64_t pr_bad[4] = {{10ULL, 20ULL, 31ULL, 40ULL}};
        uint64_t folded = 0ULL;
        if (!zc_wfa_folded_verify_residuals_mod(tr, pr_ok, 4u, 1234567ULL, MOD_NTT, &folded) || folded != 0ULL) {{
            fprintf(stderr, "FAIL folding clean check\\n");
            return 4;
        }}
        if (zc_wfa_folded_verify_residuals_mod(tr, pr_bad, 4u, 1234567ULL, MOD_NTT, &folded) || folded == 0ULL) {{
            fprintf(stderr, "FAIL folding defect check\\n");
            return 5;
        }}
        printf("PASS %-24s | clean=0, 1-bit defect caught (folded=%" PRIu64 ")\\n", "bridge_folding_sz", folded);
    }}
    {{
        uint64_t lambdas[40];
        size_t idx;
        for (idx = 0u; idx < 40u; ++idx) lambdas[idx] = 2ULL + (uint64_t)(idx % 3u);
        st = zc_wfa_learn_and_sum_tilted_mod(bb_ising, 40u, MOD_NTT, 16u, 32u, lambdas, &res);
        if (st != ZC_WFA_OK || res.total_sum != {expected['ising_tilt_40']}ULL || res.max_bond_rank != 2u) {{
            fprintf(stderr, "FAIL tilted_ising_40: st=%d sum=%" PRIu64 "(want {expected['ising_tilt_40']}) r=%zu\\n",
                    (int)st, res.total_sum, res.max_bond_rank);
            return 6;
        }}
        printf("PASS %-24s | n=40 (2^40) | r=%zu | q=%" PRIu64 " | Z(lam)=%" PRIu64 "\\n",
               "bridge_tilt_ising_40", res.max_bond_rank, res.queries_used, res.total_sum);
    }}
    {{
        uint64_t csum = 0ULL;
        size_t csparse = 0u;
        uint64_t ctop = 0ULL;
        st = zc_wfa_clifford_walsh_collapse_mod(bb_clifford_parity_mix, 12u, MOD_NTT, &csum, &csparse, &ctop);
        if (st != ZC_WFA_OK || csum != 0ULL || csparse != 3u) {{
            fprintf(stderr, "FAIL clifford_walsh_12: st=%d sum=%" PRIu64 " sparsity=%zu(want 3)\\n",
                    (int)st, csum, csparse);
            return 7;
        }}
        printf("PASS %-24s | 4096 dense -> %zu sparse (%.1fx compression, ENUM), sum=%" PRIu64 "\\n",
               "bridge_clifford_enum_12", csparse, 4096.0 / (double)csparse, csum);
    }}
    {{
        zc_wfa_sparse_walsh_result_t km;
        double t0 = now_ms();
        st = zc_wfa_sparse_walsh_km_mod(bb_sparse_walsh_40, 40u, MOD_NTT, 4u, 64u, &km);
        double t1 = now_ms();
        if (st != ZC_WFA_OK || km.num_terms != 3u || km.cert != ZC_WFA_CERT_EMPIRICAL_ONLY) {{
            fprintf(stderr, "FAIL sublinear_km_40: st=%d terms=%zu(want 3) cert=%d\\n",
                    (int)st, km.num_terms, (int)km.cert);
            return 8;
        }}
        printf("PASS %-24s | n=40 (2^40) | %zu terms | q=%" PRIu64 " | %5.2f ms | [SUBLINEAR KM]\\n",
               "bridge_sparse_km_40", km.num_terms, km.queries_used, t1 - t0);
    }}
    {{
        st = zc_wfa_learn_and_sum_mod(bb_needle_40, 40u, MOD_NTT, 16u, 32u, &res);
        if (res.cert != ZC_WFA_CERT_EMPIRICAL_ONLY) {{
            fprintf(stderr, "FAIL needle_cert_flag: expected EMPIRICAL_ONLY, got %d\\n", (int)res.cert);
            return 9;
        }}
        printf("PASS %-24s | honestly flagged EMPIRICAL_ONLY (needle cannot be ruled out)\\n",
               "safety_wfa_needle_flag");
    }}

    printf("\\nALL SIGNED HANKEL / TENSOR-TRAIN + BRIDGE CHECKS PASSED\\n");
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
        "ising_tilt_40": exact_ising_tilted_sum(40, MOD_NTT, [2 + (k % 3) for k in range(40)]),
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
