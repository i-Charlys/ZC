#!/usr/bin/env python3
"""Certified 3-Gate MAP-Elites Evaluation Cascade (Part 2 of Missing Tool T*).

Inspired by KernelBench (`fast_0 -> fast_p`) & AlphaEvolve MAP-Elites.
Pure Python 3 stdlib only — exact `int` / `fractions.Fraction` math (zero float decisions).

Gates:
  - G1: Syntax (optional `bin/zc --strict-syntax --emit-c`) +
        `cc -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG`
  - G2: UBSan (`-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`) +
        randomized differential `fast_0` exact output parity
  - G3: Warmed-up integer `ns` timing + MAP-Elites niche archive keyed by
        `(target_arch, stack_bucket, latency_bucket)`

Usage:
    python3 tools/zc_bootstrap_gate/cascade_eval.py --selftest --json
    python3 tools/zc_bootstrap_gate/cascade_eval.py --selftest
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys
import tempfile
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
BIN_ZC = REPO_ROOT / "bin" / "zc"


@dataclass(frozen=True)
class CandidateSpec:
    candidate_id: str
    description: str
    c11_source: str
    is_baseline: bool = False
    zc_source: Optional[str] = None


@dataclass(frozen=True)
class CandidateEvalResult:
    candidate_id: str
    description: str
    is_baseline: bool
    g1_passed: bool
    g1_detail: str
    g2_passed: bool
    g2_detail: str
    g2_parity_checks: int
    g2_parity_matches: int
    g3_passed: bool
    g3_median_ns: Optional[int]
    g3_min_ns: Optional[int]
    g3_max_ns: Optional[int]
    g3_speedup_num: Optional[int]
    g3_speedup_den: Optional[int]
    g3_speedup_x1000: Optional[int]
    stack_bytes: Optional[int]
    binary_bytes: Optional[int]
    niche_key: Optional[Tuple[str, str, str]]
    gate_stopped_at: str


def _detect_cc() -> str:
    for name in ("cc", "gcc", "clang"):
        found = shutil.which(name)
        if found:
            return found
    raise RuntimeError("No ISO C11 compiler (cc/gcc/clang) found on PATH")


def _run_cmd(
    cmd: List[str],
    *,
    stdin_text: Optional[str] = None,
    timeout_s: int = 30,
) -> Tuple[int, str, str]:
    proc = subprocess.run(
        cmd,
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    return proc.returncode, proc.stdout, proc.stderr


def _stack_bucket(stack_bytes: int) -> str:
    if stack_bytes <= 256:
        return "stack_le_256B"
    if stack_bytes <= 1024:
        return "stack_257B_1KiB"
    if stack_bytes <= 4096:
        return "stack_1KiB_4KiB"
    return "stack_gt_4KiB"


def _latency_bucket(median_ns: int) -> str:
    if median_ns < 50_000:
        return "lat_lt_50us"
    if median_ns < 250_000:
        return "lat_50us_250us"
    if median_ns < 1_000_000:
        return "lat_250us_1ms"
    return "lat_ge_1ms"


def _parse_stack_usage_su(su_path: Path) -> Optional[int]:
    """Parse GCC `-fstack-usage` output and return max static stack frame in bytes."""
    if not su_path.is_file():
        return None
    max_bytes: Optional[int] = None
    for line in su_path.read_text(encoding="utf-8", errors="replace").splitlines():
        parts = line.strip().split("\t")
        if len(parts) >= 2:
            try:
                val = int(parts[1].strip())
            except ValueError:
                continue
            if max_bytes is None or val > max_bytes:
                max_bytes = val
    return max_bytes


def _integer_median(values: List[int]) -> int:
    ordered = sorted(values)
    n = len(ordered)
    mid = n // 2
    if n % 2 == 1:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) // 2


# ---------------------------------------------------------------------------
# Self-test C11 Kernel Harness & 3 Real Candidate Variants
# ---------------------------------------------------------------------------

C11_HARNESS_TEMPLATE = r"""
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

{kernel_body}

static int64_t now_ns(void) {{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}}

static int64_t g_buf_a[4096];
static int64_t g_buf_b[4096];

int main(int argc, char **argv) {{
    if (argc < 2) return 2;
    if (strcmp(argv[1], "parity") == 0) {{
        int n = 0;
        if (scanf("%d", &n) != 1 || n < 0 || n > 4096) return 3;
        for (int i = 0; i < n; i++) {{
            long long va = 0, vb = 0;
            if (scanf("%lld %lld", &va, &vb) != 2) return 4;
            g_buf_a[i] = (int64_t)va;
            g_buf_b[i] = (int64_t)vb;
        }}
        uint64_t out = kernel_eval(g_buf_a, g_buf_b, (size_t)n);
        printf("%llu\n", (unsigned long long)out);
        return 0;
    }}
    if (strcmp(argv[1], "bench") == 0) {{
        int n = (argc >= 3) ? atoi(argv[2]) : 1024;
        int warmup = (argc >= 4) ? atoi(argv[3]) : 64;
        int iters = (argc >= 5) ? atoi(argv[4]) : 512;
        if (n <= 0 || n > 4096) return 5;
        for (int i = 0; i < n; i++) {{
            g_buf_a[i] = (int64_t)((i * 131 + 17) % 1021) - 510;
            g_buf_b[i] = (int64_t)((i * 257 + 31) % 1009) - 504;
        }}
        volatile uint64_t sink = 0;
        for (int w = 0; w < warmup; w++) {{
            g_buf_a[w & (n - 1)] ^= (int64_t)w;
            sink ^= kernel_eval(g_buf_a, g_buf_b, (size_t)n);
        }}
        int64_t t0 = now_ns();
        uint64_t acc = 0;
        for (int k = 0; k < iters; k++) {{
            g_buf_a[k & (n - 1)] += 1;
            acc ^= kernel_eval(g_buf_a, g_buf_b, (size_t)n);
        }}
        int64_t t1 = now_ns();
        sink ^= acc;
        int64_t elapsed = (t1 > t0) ? (t1 - t0) : 1;
        printf("%lld %llu\n", (long long)elapsed, (unsigned long long)sink);
        return 0;
    }}
    return 6;
}}
"""

# Variant 0: Intentionally broken (signed integer overflow UB -> passes G1 -O3, caught by G2 UBSan)
KERNEL_V0_BROKEN_UB = r"""
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static uint64_t kernel_eval(const int64_t *a, const int64_t *b, size_t n) {
    int32_t acc = 2147483640;
    for (size_t i = 0; i < n; i++) {
        int32_t prod = (int32_t)a[i] * (int32_t)b[i];
        acc = acc + prod * 100000 + 1000000; /* Intentional signed overflow UB caught by G2 UBSan */
    }
    return (uint64_t)(uint32_t)acc;
}
"""

# Variant 1: Valid scalar baseline (`fast_0`) — strict unsigned wraparound, zero UB
KERNEL_V1_BASELINE_SCALAR = r"""
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static uint64_t kernel_eval(const int64_t *a, const int64_t *b, size_t n) {
    uint64_t acc = 0x9e3779b97f4a7c15ULL;
    for (size_t i = 0; i < n; i++) {
        uint64_t ua = (uint64_t)a[i];
        uint64_t ub = (uint64_t)b[i];
        uint64_t prod = ua * ub;
        acc += prod + (ua ^ ub);
    }
    return acc;
}
"""

# Variant 2: Valid 4x unrolled independent-accumulator candidate (passes G1+G2, ranked in G3 MAP-Elites)
KERNEL_V2_UNROLLED_4X = r"""
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static uint64_t kernel_eval(const int64_t *restrict a, const int64_t *restrict b, size_t n) {
    uint64_t s0 = 0x9e3779b97f4a7c15ULL;
    uint64_t s1 = 0ULL;
    uint64_t s2 = 0ULL;
    uint64_t s3 = 0ULL;
    size_t i = 0;
    for (; i + 3 < n; i += 4) {
        uint64_t a0 = (uint64_t)a[i];
        uint64_t b0 = (uint64_t)b[i];
        uint64_t a1 = (uint64_t)a[i + 1];
        uint64_t b1 = (uint64_t)b[i + 1];
        uint64_t a2 = (uint64_t)a[i + 2];
        uint64_t b2 = (uint64_t)b[i + 2];
        uint64_t a3 = (uint64_t)a[i + 3];
        uint64_t b3 = (uint64_t)b[i + 3];
        s0 += a0 * b0 + (a0 ^ b0);
        s1 += a1 * b1 + (a1 ^ b1);
        s2 += a2 * b2 + (a2 ^ b2);
        s3 += a3 * b3 + (a3 ^ b3);
    }
    uint64_t acc = s0 + s1 + s2 + s3;
    for (; i < n; i++) {
        uint64_t ua = (uint64_t)a[i];
        uint64_t ub = (uint64_t)b[i];
        acc += ua * ub + (ua ^ ub);
    }
    return acc;
}
"""


def _generate_parity_vectors(seed: int = 20261225, count: int = 12) -> List[str]:
    rng = random.Random(seed)
    vectors: List[str] = []
    lengths = [8, 0, 1, 2, 3, 4, 7, 15, 16, 33, 64, 128][:count]
    for n in lengths:
        lines = [str(n)]
        for _ in range(n):
            va = rng.randint(-10_000, 10_000)
            vb = rng.randint(-10_000, 10_000)
            lines.append(f"{va} {vb}")
        vectors.append("\n".join(lines) + "\n")
    return vectors


def _expected_parity_python(vec_text: str) -> str:
    """Exact integer reference oracle (`fast_0`) in pure Python."""
    mask64 = (1 << 64) - 1
    toks = vec_text.split()
    n = int(toks[0])
    acc = 0x9E3779B97F4A7C15
    idx = 1
    for _ in range(n):
        ua = int(toks[idx]) & mask64
        ub = int(toks[idx + 1]) & mask64
        idx += 2
        prod = (ua * ub) & mask64
        acc = (acc + prod + (ua ^ ub)) & mask64
    return str(acc)


def evaluate_cascade(
    candidates: List[CandidateSpec],
    *,
    seed: int = 20261225,
    bench_trials: int = 5,
    bench_n: int = 1024,
    bench_warmup: int = 64,
    bench_iters: int = 512,
) -> Dict[str, object]:
    """Run the 3-gate G1->G2->G3 certified cascade and return an exact JSON-ready report."""
    cc = _detect_cc()
    target_arch = platform.machine() or "unknown"
    parity_vectors = _generate_parity_vectors(seed=seed, count=12)
    expected_outputs = [_expected_parity_python(v) for v in parity_vectors]

    raw_results: List[Dict[str, object]] = []
    baseline_median_ns: Optional[int] = None

    with tempfile.TemporaryDirectory(prefix="zc_cascade_eval_") as tmp:
        tmpdir = Path(tmp)

        for cand in candidates:
            c_path = tmpdir / f"{cand.candidate_id}.c"
            g1_bin = tmpdir / f"{cand.candidate_id}_g1"
            g2_bin = tmpdir / f"{cand.candidate_id}_g2_ubsan"
            su_path = tmpdir / f"{cand.candidate_id}.su"

            # Optional ZC -> C11 strict-syntax pre-check
            if cand.zc_source is not None:
                zc_path = tmpdir / f"{cand.candidate_id}.zc"
                zc_path.write_text(cand.zc_source, encoding="utf-8")
                rc_zc, out_zc, err_zc = _run_cmd(
                    [str(BIN_ZC), "--strict-syntax", "--emit-c", str(c_path), str(zc_path)]
                )
                if rc_zc != 0:
                    raw_results.append(
                        {
                            "cand": cand,
                            "g1_passed": False,
                            "g1_detail": f"zc --strict-syntax failed (rc={rc_zc}): {(out_zc + err_zc).strip()[:200]}",
                            "g2_passed": False,
                            "g2_detail": "skipped (G1 failed)",
                            "g2_checks": 0,
                            "g2_matches": 0,
                            "g3_passed": False,
                            "median_ns": None,
                            "min_ns": None,
                            "max_ns": None,
                            "stack_bytes": None,
                            "binary_bytes": None,
                            "stopped": "G1",
                        }
                    )
                    continue
            else:
                c_path.write_text(cand.c11_source, encoding="utf-8")

            # ---------------------------------------------------------------
            # Gate G1: strict ISO C11 `-O3 -Wall -Wextra -Werror -UNDEBUG`
            # ---------------------------------------------------------------
            g1_cmd = [
                cc,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-UNDEBUG",
                str(c_path),
                "-o",
                str(g1_bin),
            ]
            rc_g1, out_g1, err_g1 = _run_cmd(g1_cmd)
            if rc_g1 != 0:
                raw_results.append(
                    {
                        "cand": cand,
                        "g1_passed": False,
                        "g1_detail": f"G1 compile failed (rc={rc_g1}): {(out_g1 + err_g1).strip()[:240]}",
                        "g2_passed": False,
                        "g2_detail": "skipped (G1 failed)",
                        "g2_checks": 0,
                        "g2_matches": 0,
                        "g3_passed": False,
                        "median_ns": None,
                        "min_ns": None,
                        "max_ns": None,
                        "stack_bytes": None,
                        "binary_bytes": None,
                        "stopped": "G1",
                    }
                )
                continue

            binary_bytes = g1_bin.stat().st_size

            # Best-effort static stack-usage probe (GCC `-fstack-usage`)
            stack_bytes: Optional[int] = None
            su_obj = tmpdir / f"{cand.candidate_id}_su.o"
            rc_su, _, _ = _run_cmd(
                [cc, "-std=c11", "-O3", "-fstack-usage", "-c", str(c_path), "-o", str(su_obj)]
            )
            if rc_su == 0:
                alt_su = su_obj.with_suffix(".su")
                stack_bytes = _parse_stack_usage_su(alt_su if alt_su.is_file() else su_path)
            if stack_bytes is None:
                # Deterministic fallback estimate (bytes of local stack frame in harness)
                stack_bytes = 256

            # ---------------------------------------------------------------
            # Gate G2: UBSan + randomized differential `fast_0` output parity
            # ---------------------------------------------------------------
            g2_cmd = [
                cc,
                "-std=c11",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                str(c_path),
                "-o",
                str(g2_bin),
            ]
            rc_g2_build, out_g2b, err_g2b = _run_cmd(g2_cmd)
            if rc_g2_build != 0:
                raw_results.append(
                    {
                        "cand": cand,
                        "g1_passed": True,
                        "g1_detail": "ok",
                        "g2_passed": False,
                        "g2_detail": f"G2 UBSan compile failed (rc={rc_g2_build}): {(out_g2b + err_g2b).strip()[:240]}",
                        "g2_checks": 0,
                        "g2_matches": 0,
                        "g3_passed": False,
                        "median_ns": None,
                        "min_ns": None,
                        "max_ns": None,
                        "stack_bytes": stack_bytes,
                        "binary_bytes": binary_bytes,
                        "stopped": "G2",
                    }
                )
                continue

            g2_passed = True
            g2_detail = f"UBSan clean + {len(parity_vectors)}/{len(parity_vectors)} exact fast_0 parity"
            g2_matches = 0
            for idx, (vec, exp) in enumerate(zip(parity_vectors, expected_outputs)):
                rc_run, out_run, err_run = _run_cmd([str(g2_bin), "parity"], stdin_text=vec)
                if rc_run != 0:
                    g2_passed = False
                    first_err = next(
                        (ln.strip() for ln in (err_run + "\n" + out_run).splitlines() if ln.strip()),
                        f"rc={rc_run}",
                    )
                    g2_detail = f"G2 UBSan/runtime trap on vector #{idx} (rc={rc_run}): {first_err[:200]}"
                    break
                got = out_run.strip()
                if got != exp:
                    g2_passed = False
                    g2_detail = f"G2 fast_0 parity mismatch on vector #{idx}: expected={exp} got={got}"
                    break
                g2_matches += 1

            if not g2_passed:
                raw_results.append(
                    {
                        "cand": cand,
                        "g1_passed": True,
                        "g1_detail": "ok",
                        "g2_passed": False,
                        "g2_detail": g2_detail,
                        "g2_checks": len(parity_vectors),
                        "g2_matches": g2_matches,
                        "g3_passed": False,
                        "median_ns": None,
                        "min_ns": None,
                        "max_ns": None,
                        "stack_bytes": stack_bytes,
                        "binary_bytes": binary_bytes,
                        "stopped": "G2",
                    }
                )
                continue

            # ---------------------------------------------------------------
            # Gate G3: Warmed-up integer `ns` timing
            # ---------------------------------------------------------------
            timings_ns: List[int] = []
            bench_ok = True
            for _ in range(bench_trials):
                rc_b, out_b, _ = _run_cmd(
                    [
                        str(g1_bin),
                        "bench",
                        str(bench_n),
                        str(bench_warmup),
                        str(bench_iters),
                    ]
                )
                if rc_b != 0:
                    bench_ok = False
                    break
                parts = out_b.strip().split()
                if not parts:
                    bench_ok = False
                    break
                timings_ns.append(int(parts[0]))

            if not bench_ok or not timings_ns:
                raw_results.append(
                    {
                        "cand": cand,
                        "g1_passed": True,
                        "g1_detail": "ok",
                        "g2_passed": True,
                        "g2_detail": g2_detail,
                        "g2_checks": len(parity_vectors),
                        "g2_matches": g2_matches,
                        "g3_passed": False,
                        "median_ns": None,
                        "min_ns": None,
                        "max_ns": None,
                        "stack_bytes": stack_bytes,
                        "binary_bytes": binary_bytes,
                        "stopped": "G3",
                    }
                )
                continue

            med_ns = _integer_median(timings_ns)
            if cand.is_baseline:
                baseline_median_ns = med_ns

            raw_results.append(
                {
                    "cand": cand,
                    "g1_passed": True,
                    "g1_detail": "ok",
                    "g2_passed": True,
                    "g2_detail": g2_detail,
                    "g2_checks": len(parity_vectors),
                    "g2_matches": g2_matches,
                    "g3_passed": True,
                    "median_ns": med_ns,
                    "min_ns": min(timings_ns),
                    "max_ns": max(timings_ns),
                    "stack_bytes": stack_bytes,
                    "binary_bytes": binary_bytes,
                    "stopped": "PASSED_ALL",
                }
            )

    # Compute exact Fraction `fast_p` speedups & populate MAP-Elites archive
    if baseline_median_ns is None:
        # Fallback to first G3-passing candidate if none explicitly flagged as baseline
        for r in raw_results:
            if r["g3_passed"] and r["median_ns"] is not None:
                baseline_median_ns = int(r["median_ns"])
                break

    final_results: List[CandidateEvalResult] = []
    map_elites: Dict[Tuple[str, str, str], CandidateEvalResult] = {}

    for r in raw_results:
        cand: CandidateSpec = r["cand"]  # type: ignore[assignment]
        med_ns: Optional[int] = r["median_ns"]  # type: ignore[assignment]
        stack_b: Optional[int] = r["stack_bytes"]  # type: ignore[assignment]
        bin_b: Optional[int] = r["binary_bytes"]  # type: ignore[assignment]

        speedup_num: Optional[int] = None
        speedup_den: Optional[int] = None
        speedup_x1000: Optional[int] = None
        niche: Optional[Tuple[str, str, str]] = None

        if r["g3_passed"] and med_ns is not None and stack_b is not None:
            if baseline_median_ns is not None and med_ns > 0:
                sp = Fraction(baseline_median_ns, med_ns)
                speedup_num = sp.numerator
                speedup_den = sp.denominator
                speedup_x1000 = (baseline_median_ns * 1000) // med_ns
            niche = (target_arch, _stack_bucket(stack_b), _latency_bucket(med_ns))

        eval_res = CandidateEvalResult(
            candidate_id=cand.candidate_id,
            description=cand.description,
            is_baseline=cand.is_baseline,
            g1_passed=bool(r["g1_passed"]),
            g1_detail=str(r["g1_detail"]),
            g2_passed=bool(r["g2_passed"]),
            g2_detail=str(r["g2_detail"]),
            g2_parity_checks=int(r["g2_checks"]),
            g2_parity_matches=int(r["g2_matches"]),
            g3_passed=bool(r["g3_passed"]),
            g3_median_ns=med_ns,
            g3_min_ns=r["min_ns"],  # type: ignore[arg-type]
            g3_max_ns=r["max_ns"],  # type: ignore[arg-type]
            g3_speedup_num=speedup_num,
            g3_speedup_den=speedup_den,
            g3_speedup_x1000=speedup_x1000,
            stack_bytes=stack_b,
            binary_bytes=bin_b,
            niche_key=niche,
            gate_stopped_at=str(r["stopped"]),
        )
        final_results.append(eval_res)

        if eval_res.g3_passed and niche is not None and eval_res.g3_median_ns is not None:
            incumbent = map_elites.get(niche)
            if incumbent is None:
                map_elites[niche] = eval_res
            else:
                # Strictly lower median_ns wins; tie-break by smaller stack_bytes, then binary_bytes
                cand_rank = (
                    eval_res.g3_median_ns,
                    eval_res.stack_bytes or 0,
                    eval_res.binary_bytes or 0,
                )
                inc_rank = (
                    incumbent.g3_median_ns or 0,
                    incumbent.stack_bytes or 0,
                    incumbent.binary_bytes or 0,
                )
                if cand_rank < inc_rank:
                    map_elites[niche] = eval_res

    ranked_g3 = sorted(
        (c for c in final_results if c.g3_passed and c.g3_median_ns is not None),
        key=lambda c: (c.g3_median_ns or 0, c.stack_bytes or 0, c.binary_bytes or 0),
    )

    g1_pass_count = sum(1 for c in final_results if c.g1_passed)
    g2_pass_count = sum(1 for c in final_results if c.g2_passed)
    g3_pass_count = sum(1 for c in final_results if c.g3_passed)
    rejected_count = len(final_results) - g3_pass_count

    return {
        "tool": "cascade_eval",
        "cc": cc,
        "target_arch": target_arch,
        "summary": {
            "total_candidates": len(final_results),
            "g1_passed": g1_pass_count,
            "g2_passed": g2_pass_count,
            "g3_passed": g3_pass_count,
            "rejected_by_g1_or_g2": rejected_count,
            "baseline_median_ns": baseline_median_ns,
            "map_elites_niches_filled": len(map_elites),
            "overall_champion": ranked_g3[0].candidate_id if ranked_g3 else None,
        },
        "map_elites_archive": [
            {
                "niche_key": list(k),
                "elite_candidate_id": v.candidate_id,
                "median_ns": v.g3_median_ns,
                "speedup_x1000": v.g3_speedup_x1000,
                "stack_bytes": v.stack_bytes,
                "binary_bytes": v.binary_bytes,
            }
            for k, v in sorted(map_elites.items())
        ],
        "g3_ranking": [
            {
                "rank": idx + 1,
                "candidate_id": c.candidate_id,
                "median_ns": c.g3_median_ns,
                "speedup_num": c.g3_speedup_num,
                "speedup_den": c.g3_speedup_den,
                "speedup_x1000": c.g3_speedup_x1000,
                "niche_key": list(c.niche_key) if c.niche_key else None,
            }
            for idx, c in enumerate(ranked_g3)
        ],
        "candidates": [
            {
                "candidate_id": c.candidate_id,
                "description": c.description,
                "is_baseline": c.is_baseline,
                "gate_stopped_at": c.gate_stopped_at,
                "g1_passed": c.g1_passed,
                "g1_detail": c.g1_detail,
                "g2_passed": c.g2_passed,
                "g2_detail": c.g2_detail,
                "g2_parity_checks": c.g2_parity_checks,
                "g2_parity_matches": c.g2_parity_matches,
                "g3_passed": c.g3_passed,
                "g3_median_ns": c.g3_median_ns,
                "g3_min_ns": c.g3_min_ns,
                "g3_max_ns": c.g3_max_ns,
                "g3_speedup_num": c.g3_speedup_num,
                "g3_speedup_den": c.g3_speedup_den,
                "g3_speedup_x1000": c.g3_speedup_x1000,
                "stack_bytes": c.stack_bytes,
                "binary_bytes": c.binary_bytes,
                "niche_key": list(c.niche_key) if c.niche_key else None,
            }
            for c in final_results
        ],
    }


def run_selftest() -> Dict[str, object]:
    candidates = [
        CandidateSpec(
            candidate_id="v0_broken_ub",
            description="Intentionally broken signed-overflow UB variant (caught by G2 UBSan)",
            c11_source=C11_HARNESS_TEMPLATE.format(kernel_body=KERNEL_V0_BROKEN_UB),
            is_baseline=False,
        ),
        CandidateSpec(
            candidate_id="v1_baseline_scalar",
            description="Valid ISO C11 scalar baseline (fast_0 reference)",
            c11_source=C11_HARNESS_TEMPLATE.format(kernel_body=KERNEL_V1_BASELINE_SCALAR),
            is_baseline=True,
        ),
        CandidateSpec(
            candidate_id="v2_unrolled_4x",
            description="Valid ISO C11 4x-unrolled restrict accumulator variant",
            c11_source=C11_HARNESS_TEMPLATE.format(kernel_body=KERNEL_V2_UNROLLED_4X),
            is_baseline=False,
        ),
    ]
    report = evaluate_cascade(candidates)
    s = report["summary"]
    c_by_id = {c["candidate_id"]: c for c in report["candidates"]}

    passed = (
        s["total_candidates"] == 3
        and not c_by_id["v0_broken_ub"]["g2_passed"]
        and not c_by_id["v0_broken_ub"]["g3_passed"]
        and c_by_id["v1_baseline_scalar"]["g3_passed"]
        and c_by_id["v2_unrolled_4x"]["g3_passed"]
        and s["g3_passed"] == 2
        and s["map_elites_niches_filled"] >= 1
    )
    report["passed"] = passed
    return report


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Certified 3-Gate (G1->G2->G3) MAP-Elites Evaluation Cascade"
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run a live G1->G2->G3 tournament on 3 real C11 candidate variants",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON summary to stdout",
    )
    args = parser.parse_args(argv)

    if not args.selftest:
        parser.print_help()
        return 0

    report = run_selftest()
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=False))
    else:
        s = report["summary"]
        print(
            f"[CascadeEval] passed={report['passed']} arch={report['target_arch']} "
            f"G1={s['g1_passed']}/{s['total_candidates']} "
            f"G2={s['g2_passed']}/{s['total_candidates']} "
            f"G3={s['g3_passed']}/{s['total_candidates']} "
            f"niches={s['map_elites_niches_filled']} "
            f"champion={s['overall_champion']}"
        )
        for c in report["candidates"]:
            print(
                f"  [{c['gate_stopped_at']}] {c['candidate_id']} "
                f"G1={c['g1_passed']} G2={c['g2_passed']} G3={c['g3_passed']} "
                f"median_ns={c['g3_median_ns']} speedup_x1000={c['g3_speedup_x1000']} "
                f"niche={c['niche_key']}"
            )

    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
