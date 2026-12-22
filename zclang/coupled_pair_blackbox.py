#!/usr/bin/env python3
"""Coupled Pipeline: Fixed-Point Pair Simplifier -> C11 Black-Box Accelerators.

Phase 1: Collapses nested operations pair-by-pair until fixed point
         (involution, inverse, idempotence, fusion, identity, commutation).
Phase 2: Extracts any surviving scalar/tilt/affine wrapper and routes the
         core opaque black-box straight into:
           - csrc/zc_blackbox_accel.h (3-tier univariate auto-accelerator)
           - csrc/zc_blackbox_wfa.h   (Signed Hankel / Tensor-Train tilted 2^n collapser)
Phase 3: Verifies exact equality under strict ISO C11 (-std=c11 -O3 -Wall -Wextra -Werror).

Usage:
    python3 zclang/coupled_pair_blackbox.py
"""

from __future__ import annotations

import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile

MOD_NTT = 998_244_353
ZC_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CSRC_DIR = os.path.join(ZC_ROOT, "csrc")


def _load_simplifier():
    path = os.path.join(ZC_ROOT, "zclang", "loop_pair_simplifier.py")
    spec = importlib.util.spec_from_file_location("loop_pair_simplifier", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


simp = _load_simplifier()
op, var, ast_size, fmt_expr, simplify_fixpoint = (
    simp.op,
    simp.var,
    simp.ast_size,
    simp.fmt_expr,
    simp.simplify_fixpoint,
)


def extract_outer_scale(expr: tuple) -> tuple[int, tuple]:
    """Extract outer tilt/mul/gauge scalar factor after fixed-point simplification."""
    scale = 1
    cur = expr
    while cur[0] in ("tilt", "mul", "gauge"):
        scale = (scale * int(cur[1])) % MOD_NTT
        cur = cur[2]
    return scale, cur


def exact_fib_mod(n: int, mod: int) -> int:
    def mm(a, b):
        return [
            [(a[0][0] * b[0][0] + a[0][1] * b[1][0]) % mod,
             (a[0][0] * b[0][1] + a[0][1] * b[1][1]) % mod],
            [(a[1][0] * b[0][0] + a[1][1] * b[1][0]) % mod,
             (a[1][0] * b[0][1] + a[1][1] * b[1][1]) % mod],
        ]

    if n == 0:
        return 0
    res = [[1, 0], [0, 1]]
    base = [[1, 1], [1, 0]]
    exp = n - 1
    while exp > 0:
        if exp & 1:
            res = mm(res, base)
        base = mm(base, base)
        exp >>= 1
    return res[0][0] % mod


def exact_ising_sum(n: int, mod: int) -> int:
    dp0, dp1 = 1, 2
    for _ in range(1, n):
        ndp0 = (dp0 * 3 + dp1 * 2) % mod
        ndp1 = ((dp0 * 2 + dp1 * 3) * 2) % mod
        dp0, dp1 = ndp0, ndp1
    return (dp0 + dp1) % mod


def main() -> int:
    # --- Case 1: Deeply nested univariate wrapper around opaque fib_mod(50M) ---
    e1 = op(
        "neg",
        op(
            "not",
            op(
                "not",
                op(
                    "mul",
                    1,
                    op(
                        "neg",
                        op(
                            "add",
                            7,
                            op("sub", 7, op("xor", 42, op("xor", 42, var("fib_50M")))),
                        ),
                    ),
                ),
            ),
        ),
    )
    s1, t1 = simplify_fixpoint(e1)
    scale1, core1 = extract_outer_scale(s1)

    # --- Case 2: Commuted gauge/tilt + intt/ntt + transpose around 2^40 Ising ---
    e2 = op(
        "gauge",
        -1,
        op(
            "tilt",
            3,
            op(
                "gauge",
                -1,
                op(
                    "tilt",
                    2,
                    op("intt", op("ntt", op("transpose", op("transpose", var("ising_40"))))),
                ),
            ),
        ),
    )
    s2, t2 = simplify_fixpoint(e2)
    scale2, core2 = extract_outer_scale(s2)

    # --- Case 3: Adversarial splitmix20 wrapped in cancelling pairs ---
    e3 = op("neg", op("neg", op("intt", op("ntt", var("splitmix_20")))))
    s3, t3 = simplify_fixpoint(e3)
    scale3, core3 = extract_outer_scale(s3)

    print("=== PHASE 1: FIXED-POINT PAIR SIMPLIFICATION ===")
    for name, orig, res, tr, sc, core in [
        ("Case 1 (fib_50M)", e1, s1, t1, scale1, core1),
        ("Case 2 (ising_40)", e2, s2, t2, scale2, core2),
        ("Case 3 (splitmix_20)", e3, s3, t3, scale3, core3),
    ]:
        print(f"  {name:20s} | AST {ast_size(orig):2d} -> {ast_size(res):2d} ({len(tr)} iters) | "
              f"scale={sc} | core={fmt_expr(core)}")

    want_fib = (scale1 * exact_fib_mod(50_000_000, MOD_NTT)) % MOD_NTT
    want_ising = (scale2 * exact_ising_sum(40, MOD_NTT)) % MOD_NTT

    c_src = f"""
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

#include "zc_blackbox_accel.h"
#include "zc_blackbox_wfa.h"

#define MOD_NTT 998244353ULL

static double now_us(void) {{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec / 1e3;
}}

static uint64_t bb_fib_mod(uint64_t n) {{
    uint64_t a = 0ULL, b = 1ULL, i;
    if (n == 0ULL) return 0ULL;
    for (i = 1ULL; i < n; ++i) {{
        uint64_t c = a + b;
        if (c >= MOD_NTT) c -= MOD_NTT;
        a = b; b = c;
    }}
    return b;
}}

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

int main(void) {{
    uint64_t val = 0ULL;
    size_t rank = 0u;
    zc_bb_tier_t tier = ZC_BB_TIER_NONE;
    zc_bb_status_t bst;
    zc_wfa_result_t wres;
    zc_wfa_status_t wst;
    uint64_t lambdas[40];
    size_t i;
    double t0, t1;

    /* Case 1: simplified fib_50M -> 3-tier C11 black-box accelerator */
    t0 = now_us();
    bst = zc_bb_auto_accelerate_mod(bb_fib_mod, MOD_NTT, 16u, 8u, 50000000ULL, &val, &rank, &tier);
    t1 = now_us();
    val = (val * {scale1}ULL) % MOD_NTT;
    if (bst != ZC_BB_OK || val != {want_fib}ULL) {{
        fprintf(stderr, "FAIL Case 1: st=%d val=%" PRIu64 " want={want_fib}\\n", (int)bst, val);
        return 1;
    }}
    printf("PASS Case 1 (fib_50M)    | T%d r=%zu | %6.2f us | val=%" PRIu64 "\\n",
           (int)tier, rank, t1 - t0, val);

    /* Case 2: simplified 6 * ising_40 -> C11 Signed Hankel WFA over 2^40 states */
    for (i = 0u; i < 40u; ++i) lambdas[i] = 1ULL;
    t0 = now_us();
    wst = zc_wfa_learn_and_sum_tilted_mod(bb_ising, 40u, MOD_NTT, 16u, 32u, lambdas, &wres);
    t1 = now_us();
    val = (wres.total_sum * {scale2}ULL) % MOD_NTT;
    if (wst != ZC_WFA_OK || val != {want_ising}ULL) {{
        fprintf(stderr, "FAIL Case 2: st=%d val=%" PRIu64 " want={want_ising}\\n", (int)wst, val);
        return 2;
    }}
    printf("PASS Case 2 (ising_40)   | WFA r=%zu | q=%" PRIu64 "/2^40 | %6.2f ms | val=%" PRIu64 "\\n",
           wres.max_bond_rank, wres.queries_used, (t1 - t0) / 1e3, val);

    /* Case 3: simplified splitmix_20 -> cleanly rejected by WFA */
    wst = zc_wfa_learn_and_sum_mod(bb_splitmix_hash, 20u, MOD_NTT, 16u, 32u, &wres);
    if (wst != ZC_WFA_ERR_NOT_LOW_RANK) {{
        fprintf(stderr, "FAIL Case 3: expected NOT_LOW_RANK, got %d\\n", (int)wst);
        return 3;
    }}
    printf("PASS Case 3 (splitmix20) | cleanly rejected after pair simplification\\n");

    printf("ALL COUPLED PIPELINE CHECKS PASSED\\n");
    return 0;
}}
"""

    tmpdir = tempfile.mkdtemp(prefix="zc_coupled_")
    try:
        src = os.path.join(tmpdir, "coupled.c")
        exe = os.path.join(tmpdir, "coupled")
        with open(src, "w", encoding="utf-8") as f:
            f.write(c_src)
        subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                f"-I{CSRC_DIR}",
                src,
                "-o",
                exe,
            ],
            check=True,
        )
        print("\n=== PHASE 2 & 3: C11 ACCELERATOR EXECUTION (STRICT UBSAN) ===")
        subprocess.run([exe], check=True)
        return 0
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
