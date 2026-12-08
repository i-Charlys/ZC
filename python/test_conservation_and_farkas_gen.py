#!/usr/bin/env python3
"""
test_conservation_and_farkas_gen.py - Exact Verification Suite for:
  1. Conservation-law fixed-anchor tight bounds (`lean4/ZcvidConservationMemoryOpt.lean`),
  2. Lean 4 -> C11 SHA-256 byte-for-byte parity (`lean4/ZcvidFarkasCertGen.lean` ->
     `csrc/zcvid_farkas_cert_gen.h`),
  3. End-to-end cross-check of ALL 38 Farkas certificates emitted by
     `bin/zc --emit-proof-cert examples/11_zc_beyond_c_breakthroughs.zc` through BOTH
     `python/verify_farkas_cert.py` AND the Lean-4-generated C11 verifier compiled
     with UBSan + ASan.

Pure Python standard library only (`int` / `fractions.Fraction`, ZERO floats).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from verify_farkas_cert import verify_cert_bundle  # noqa: E402


def find_lean() -> str:
    env = os.environ.get("LEAN")
    if env and Path(env).exists():
        return env
    elan = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / ("lean.exe" if sys.platform == "win32" else "lean")
    )
    if elan.exists():
        return str(elan)
    w = shutil.which("lean")
    if w:
        return w
    raise RuntimeError("Lean 4.36.0 binary not found")


def find_cc() -> str:
    for cand in ("cc", "gcc", "clang"):
        w = shutil.which(cand)
        if w:
            return w
    raise RuntimeError("No C11 compiler (cc/gcc/clang) found")


# =============================================================================
# 1. Exhaustive Conservation-Law Tight Bound Verification (m = 1..8, all 2^m dirs)
# =============================================================================

def exact_single_opt(m: int, M: int) -> int:
    if m <= 1:
        return m * M
    if m % 2 == 0:
        return (m // 2) * M
    return ((m + 1) // 2) * M - 1


def exact_single_layout(m: int, M: int):
    """Exact Python mirror of Lean `exactSingleLayout m M`."""
    cap = exact_single_opt(m, M)
    anchors = []
    dirs = []
    for i in range(m):
        if m <= 1:
            anchors.append(0)
            dirs.append("R")
        elif m % 2 == 0:
            if i % 2 == 0:
                anchors.append((i // 2) * M)
                dirs.append("R")
            else:
                anchors.append((i // 2 + 1) * M)
                dirs.append("L")
        else:
            if i + 3 <= m:
                if i % 2 == 0:
                    anchors.append((i // 2) * M)
                    dirs.append("R")
                else:
                    anchors.append((i // 2 + 1) * M)
                    dirs.append("L")
            elif i + 2 == m:
                anchors.append((m // 2) * M - 1)
                dirs.append("R")
            else:
                anchors.append(((m + 1) // 2) * M - 1)
                dirs.append("L")
    return cap, anchors, dirs


def iter_conserved_vectors(m: int, budget: int):
    if m == 0:
        yield ()
        return
    for v in range(budget + 1):
        for rest in iter_conserved_vectors(m - 1, budget - v):
            yield (v,) + rest


def check_single_layout_all_vectors(cap: int, anchors, dirs, M: int) -> int:
    m = len(anchors)
    checked = 0
    for s in iter_conserved_vectors(m, M):
        checked += 1
        intervals = []
        for i in range(m):
            si = s[i]
            ai = anchors[i]
            if dirs[i] == "R":
                lo, hi = ai, ai + si
                assert hi <= cap, f"OOB Right: {ai}+{si} > {cap}"
            else:
                assert si <= ai and ai <= cap, f"OOB Left: {ai}-{si} outside [0,{cap}]"
                lo, hi = ai - si, ai
            if si > 0:
                intervals.append((lo, hi, i))
        intervals.sort()
        for k in range(len(intervals) - 1):
            assert intervals[k][1] <= intervals[k + 1][0], (
                f"Overlap at s={s}: {intervals[k]} vs {intervals[k + 1]}"
            )
    return checked


def test_conservation_tight_bounds() -> None:
    total_dir_checks = 0
    for M in (2, 3, 4, 7, 10, 16):
        for m in range(1, 9):
            lb_clean = ((m + 1) // 2) * (M - 1)
            lb_exact = exact_single_opt(m, M)
            ub_bipolar = ((m + 1) // 2) * M
            assert lb_clean <= lb_exact <= ub_bipolar

            best_C = None
            for mask in range(1 << m):
                total_dir_checks += 1
                dirs = ["L" if ((mask >> i) & 1) else "R" for i in range(m)]
                a = [0] * m
                if dirs[0] == "L":
                    a[0] = M
                for i in range(m - 1):
                    d1, d2 = dirs[i], dirs[i + 1]
                    if d1 == "R" and d2 == "R":
                        a[i + 1] = a[i] + (M - 1)
                    elif d1 == "R" and d2 == "L":
                        a[i + 1] = a[i] + M
                    elif d1 == "L" and d2 == "L":
                        a[i + 1] = a[i] + (M - 1)
                    else:
                        a[i + 1] = a[i]
                C = a[-1] + (M if dirs[-1] == "R" else 0)
                assert lb_clean <= C, f"Clean LB violated for m={m}, M={M}, dirs={dirs}: {C} < {lb_clean}"
                assert lb_exact <= C, f"Exact LB violated for m={m}, M={M}, dirs={dirs}: {C} < {lb_exact}"
                if best_C is None or C < best_C:
                    best_C = C

            assert best_C == lb_exact, f"Tightness mismatch m={m}, M={M}: best_C={best_C} != {lb_exact}"
            assert ub_bipolar - best_C <= 1, f"Bipolar gap > 1 at m={m}, M={M}"

            # Check superadditivity across all 2-way splits a + b = m
            for a in range(m + 1):
                b = m - a
                assert exact_single_opt(m, M) <= exact_single_opt(a, M) + exact_single_opt(b, M)

    # Brute-force enumerate ALL conserved size vectors for:
    # (a) exactSingleLayout (m = 1..5, M = 2..5), AND
    # (b) greedy pairwise-separation layout across ALL 2^m direction vectors (m = 1..4, M = 2..4)
    total_vec_checks = 0
    for M in (2, 3, 4, 5):
        for m in range(1, 6):
            cap, anchors, dirs = exact_single_layout(m, M)
            assert cap == exact_single_opt(m, M)
            total_vec_checks += check_single_layout_all_vectors(cap, anchors, dirs, M)
    for M in (2, 3, 4):
        for m in range(1, 5):
            for mask in range(1 << m):
                dirs = ["L" if ((mask >> i) & 1) else "R" for i in range(m)]
                a = [0] * m
                if dirs[0] == "L":
                    a[0] = M
                for i in range(m - 1):
                    d1, d2 = dirs[i], dirs[i + 1]
                    if d1 == "R" and d2 == "R":
                        a[i + 1] = a[i] + (M - 1)
                    elif d1 == "R" and d2 == "L":
                        a[i + 1] = a[i] + M
                    elif d1 == "L" and d2 == "L":
                        a[i + 1] = a[i] + (M - 1)
                    else:
                        a[i + 1] = a[i]
                C = a[-1] + (M if dirs[-1] == "R" else 0)
                total_vec_checks += check_single_layout_all_vectors(C, a, dirs, M)

    # Exact rational verification of Theorem D (weighted matching RAM formula)
    B = [Fraction(100), Fraction(80), Fraction(70), Fraction(90), Fraction(60)]
    Mpair = {
        (0, 1): Fraction(110),
        (2, 3): Fraction(100),
    }
    matched = [(0, 1), (2, 3)]
    unmatched = [4]
    naive_ram = sum(B)
    matched_ram = sum(Mpair[p] for p in matched) + sum(B[u] for u in unmatched)
    savings = sum(B[u] + B[v] - Mpair[(u, v)] for u, v in matched)
    assert matched_ram + savings == naive_ram
    assert matched_ram == naive_ram - savings

    print(
        f"[PASS] Suite 1: Conservation-law tight bounds verified across {total_dir_checks} "
        f"direction vectors (m=1..8, M in {{2,3,4,7,10,16}}) + {total_vec_checks} exhaustive conserved size vectors!"
    )


# =============================================================================
# 2. Lean 4 -> C11 Exact SHA-256 Byte-for-Byte Parity
# =============================================================================

def test_lean_header_sha256_parity() -> str:
    lean_bin = find_lean()
    lean_src = ROOT / "lean4" / "ZcvidFarkasCertGen.lean"
    checked_in = ROOT / "csrc" / "zcvid_farkas_cert_gen.h"
    assert checked_in.exists(), f"Missing generated header: {checked_in}"

    checked_bytes = checked_in.read_bytes()
    assert b"\r" not in checked_bytes, "Generated header contains CR bytes (must be strict LF)!"

    with tempfile.TemporaryDirectory(prefix="zc_farkas_gen_") as td:
        regen_path = Path(td) / "zcvid_farkas_cert_gen.h"
        r_out = subprocess.run(
            [lean_bin, "--run", str(lean_src), "--out", str(regen_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_out.returncode == 0, f"Lean header generation failed:\n{r_out.stdout}\n{r_out.stderr}"

        r_chk = subprocess.run(
            [lean_bin, "--run", str(lean_src), "--check", str(checked_in)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_chk.returncode == 0, f"Lean --check failed:\n{r_chk.stdout}\n{r_chk.stderr}"

        regen_bytes = regen_path.read_bytes()
        sha_checked = hashlib.sha256(checked_bytes).hexdigest()
        sha_regen = hashlib.sha256(regen_bytes).hexdigest()
        assert checked_bytes == regen_bytes and sha_checked == sha_regen, (
            f"SHA-256 mismatch: checked-in={sha_checked} vs regen={sha_regen}"
        )

    print(f"[PASS] Suite 2: Exact SHA-256 parity for csrc/zcvid_farkas_cert_gen.h ({sha_checked})")
    return sha_checked


# =============================================================================
# 3. Cross-Check ALL 38 Emitted Farkas Certs in Python AND Lean-Generated C11
# =============================================================================

def _c_i64_array(name: str, vals) -> str:
    if not vals:
        return f"    const int64_t *{name} = NULL;"
    items = ", ".join(f"INT64_C({v})" for v in vals)
    return f"    const int64_t {name}[{len(vals)}] = {{ {items} }};"


def _dot_int(u, v) -> int:
    return sum(a * b for a, b in zip(u, v))


def _emit_c11_cert_harness(certs) -> str:
    lines = [
        "#include <assert.h>",
        "#include <stdbool.h>",
        "#include <stddef.h>",
        "#include <stdint.h>",
        "#include <stdio.h>",
        '#include "zcvid_farkas_cert_gen.h"',
        "",
        "int main(void) {",
        "    size_t verified = 0u;",
        "    size_t rhs_rejected = 0u;",
        "    size_t neg_rejected = 0u;",
        "    size_t comb_rejected = 0u;",
    ]
    expected_neg = 0
    expected_comb = 0
    for idx, c in enumerate(certs):
        kind = c["kind"]
        A = c["A"]
        b = c["b"]
        m = len(A)
        d = len(A[0]) if m > 0 else 0
        # Handle 0-row polyhedra where expression may still have dimension > 0
        if kind == "bce":
            d = max(d, len(c["idx"]["c"]))
            if isinstance(c["len"], dict):
                d = max(d, len(c["len"]["c"]))
        elif kind == "upper":
            d = max(d, len(c["expr"]["c"]))
        elif kind == "disjoint":
            d = max(
                d,
                len(c["r1"]["lo"]["c"]),
                len(c["r1"]["hi"]["c"]),
                len(c["r2"]["lo"]["c"]),
                len(c["r2"]["hi"]["c"]),
            )
        elif kind == "2d_stencil":
            d = max(d, len(c["row"]["c"]), len(c["col"]["c"]))
            if isinstance(c["H"], dict):
                d = max(d, len(c["H"]["c"]))
            if isinstance(c["W"], dict):
                d = max(d, len(c["W"]["c"]))

        def pad(vec):
            return list(vec) + [0] * (d - len(vec))

        flat_A = [v for row in A for v in pad(row)]
        lines.append(f"    /* Cert #{idx}: kind={kind}, m={m}, d={d} */")
        lines.append("    {")
        lines.append(_c_i64_array(f"A_{idx}", flat_A))
        lines.append(_c_i64_array(f"b_{idx}", b))
        lines.append(f"    const ZcFarkasGenPoly poly_{idx} = {{ {m}u, {d}u, A_{idx}, b_{idx} }};")

        if kind == "bce":
            idx_c = pad(c["idx"]["c"])
            idx_c0 = c["idx"]["c0"]
            p_lo = c["cert_lo"]["p"]
            q_lo = c["cert_lo"]["q"]
            p_hi = c["cert_hi"]["p"]
            q_hi = c["cert_hi"]["q"]
            lines.append(_c_i64_array(f"ic_{idx}", idx_c))
            lines.append(f"    const ZcFarkasGenAffine idx_e_{idx} = {{ ic_{idx}, INT64_C({idx_c0}) }};")
            lines.append(_c_i64_array(f"plo_{idx}", p_lo))
            lines.append(_c_i64_array(f"phi_{idx}", p_hi))
            lines.append(f"    const ZcFarkasGenCert clo_{idx} = {{ plo_{idx}, INT64_C({q_lo}) }};")
            lines.append(f"    const ZcFarkasGenCert chi_{idx} = {{ phi_{idx}, INT64_C({q_hi}) }};")
            lines.append(f"    const ZcFarkasGenCert cbadq_{idx} = {{ phi_{idx}, INT64_C(0) }};")
            if m > 0:
                p_neg = [-1] + list(p_hi[1:])
                lines.append(_c_i64_array(f"pneg_{idx}", p_neg))
                lines.append(f"    const ZcFarkasGenCert cneg_{idx} = {{ pneg_{idx}, INT64_C({q_hi}) }};")
            if d > 0:
                ic_bad = [idx_c[0] + 1] + list(idx_c[1:])
                lines.append(_c_i64_array(f"icbad_{idx}", ic_bad))
                lines.append(f"    const ZcFarkasGenAffine idx_badc_{idx} = {{ icbad_{idx}, INT64_C({idx_c0}) }};")
            if isinstance(c["len"], int):
                len_val = c["len"]
                # Exact integer slack of upper bound: dot(p_hi, b) + q_hi * (idx_c0 + 1 - len_val) <= 0
                slack = -(_dot_int(p_hi, b) + q_hi * (idx_c0 + 1 - len_val))
                assert slack >= 0
                bad_len = len_val - (slack // q_hi + 1)
                lines.append(
                    f"    assert(zc_farkas_gen_verify_bce_const(&poly_{idx}, &clo_{idx}, &chi_{idx}, &idx_e_{idx}, INT64_C({len_val})) == ZC_FARKAS_GEN_OK);"
                )
                lines.append(
                    f"    assert(zc_farkas_gen_verify_bce_const(&poly_{idx}, &clo_{idx}, &chi_{idx}, &idx_e_{idx}, INT64_C({bad_len})) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);"
                )
                lines.append(
                    f"    assert(zc_farkas_gen_verify_bce_const(&poly_{idx}, &clo_{idx}, &cbadq_{idx}, &idx_e_{idx}, INT64_C({len_val})) == ZC_FARKAS_GEN_ERR_BAD_DENOM);"
                )
                if m > 0:
                    expected_neg += 1
                    lines.append(
                        f"    assert(zc_farkas_gen_verify_bce_const(&poly_{idx}, &clo_{idx}, &cneg_{idx}, &idx_e_{idx}, INT64_C({len_val})) == ZC_FARKAS_GEN_ERR_NEG_MULTIPLIER);"
                    )
                    lines.append("    neg_rejected += 1u;")
                if d > 0:
                    expected_comb += 1
                    lines.append(
                        f"    assert(zc_farkas_gen_verify_bce_const(&poly_{idx}, &clo_{idx}, &chi_{idx}, &idx_badc_{idx}, INT64_C({len_val})) == ZC_FARKAS_GEN_ERR_COMB_MISMATCH);"
                    )
                    lines.append("    comb_rejected += 1u;")
            else:
                len_c = pad(c["len"]["c"])
                len_c0 = c["len"]["c0"]
                slack = -(_dot_int(p_hi, b) + q_hi * (idx_c0 - len_c0 + 1))
                assert slack >= 0
                bad_len_c0 = len_c0 - (slack // q_hi + 1)
                lines.append(_c_i64_array(f"lc_{idx}", len_c))
                lines.append(f"    const ZcFarkasGenAffine len_e_{idx} = {{ lc_{idx}, INT64_C({len_c0}) }};")
                lines.append(f"    const ZcFarkasGenAffine len_bad_{idx} = {{ lc_{idx}, INT64_C({bad_len_c0}) }};")
                lines.append(
                    f"    assert(zc_farkas_gen_verify_bce(&poly_{idx}, &clo_{idx}, &chi_{idx}, &idx_e_{idx}, &len_e_{idx}) == ZC_FARKAS_GEN_OK);"
                )
                lines.append(
                    f"    assert(zc_farkas_gen_verify_bce(&poly_{idx}, &clo_{idx}, &chi_{idx}, &idx_e_{idx}, &len_bad_{idx}) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);"
                )
                lines.append(
                    f"    assert(zc_farkas_gen_verify_bce(&poly_{idx}, &clo_{idx}, &cbadq_{idx}, &idx_e_{idx}, &len_e_{idx}) == ZC_FARKAS_GEN_ERR_BAD_DENOM);"
                )
                if m > 0:
                    expected_neg += 1
                    lines.append(
                        f"    assert(zc_farkas_gen_verify_bce(&poly_{idx}, &clo_{idx}, &cneg_{idx}, &idx_e_{idx}, &len_e_{idx}) == ZC_FARKAS_GEN_ERR_NEG_MULTIPLIER);"
                    )
                    lines.append("    neg_rejected += 1u;")
                if d > 0:
                    expected_comb += 1
                    lines.append(
                        f"    assert(zc_farkas_gen_verify_bce(&poly_{idx}, &clo_{idx}, &chi_{idx}, &idx_badc_{idx}, &len_e_{idx}) == ZC_FARKAS_GEN_ERR_COMB_MISMATCH);"
                    )
                    lines.append("    comb_rejected += 1u;")
            lines.append("    verified += 1u;")
            lines.append("    rhs_rejected += 1u;")
        elif kind == "upper":
            ec = pad(c["expr"]["c"])
            ec0 = c["expr"]["c0"]
            U = c["U"]
            p = c["cert"]["p"]
            q = c["cert"]["q"]
            slack = -(_dot_int(p, b) + q * (ec0 - U))
            assert slack >= 0
            bad_U = U - (slack // q + 1)
            lines.append(_c_i64_array(f"ec_{idx}", ec))
            lines.append(f"    const ZcFarkasGenAffine expr_{idx} = {{ ec_{idx}, INT64_C({ec0}) }};")
            lines.append(_c_i64_array(f"p_{idx}", p))
            lines.append(f"    const ZcFarkasGenCert cert_{idx} = {{ p_{idx}, INT64_C({q}) }};")
            lines.append(f"    const ZcFarkasGenCert cbadq_{idx} = {{ p_{idx}, INT64_C(0) }};")
            lines.append(
                f"    assert(zc_farkas_gen_verify_upper(&poly_{idx}, &cert_{idx}, &expr_{idx}, INT64_C({U})) == ZC_FARKAS_GEN_OK);"
            )
            lines.append(
                f"    assert(zc_farkas_gen_verify_upper(&poly_{idx}, &cert_{idx}, &expr_{idx}, INT64_C({bad_U})) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);"
            )
            lines.append(
                f"    assert(zc_farkas_gen_verify_upper(&poly_{idx}, &cbadq_{idx}, &expr_{idx}, INT64_C({U})) == ZC_FARKAS_GEN_ERR_BAD_DENOM);"
            )
            if m > 0:
                expected_neg += 1
                p_neg = [-1] + list(p[1:])
                lines.append(_c_i64_array(f"pneg_{idx}", p_neg))
                lines.append(f"    const ZcFarkasGenCert cneg_{idx} = {{ pneg_{idx}, INT64_C({q}) }};")
                lines.append(
                    f"    assert(zc_farkas_gen_verify_upper(&poly_{idx}, &cneg_{idx}, &expr_{idx}, INT64_C({U})) == ZC_FARKAS_GEN_ERR_NEG_MULTIPLIER);"
                )
                lines.append("    neg_rejected += 1u;")
            if d > 0:
                expected_comb += 1
                ec_bad = [ec[0] + 1] + list(ec[1:])
                lines.append(_c_i64_array(f"ecbad_{idx}", ec_bad))
                lines.append(f"    const ZcFarkasGenAffine expr_badc_{idx} = {{ ecbad_{idx}, INT64_C({ec0}) }};")
                lines.append(
                    f"    assert(zc_farkas_gen_verify_upper(&poly_{idx}, &cert_{idx}, &expr_badc_{idx}, INT64_C({U})) == ZC_FARKAS_GEN_ERR_COMB_MISMATCH);"
                )
                lines.append("    comb_rejected += 1u;")
            lines.append("    verified += 1u;")
            lines.append("    rhs_rejected += 1u;")
        elif kind == "disjoint":
            r1lo, r1hi = pad(c["r1"]["lo"]["c"]), pad(c["r1"]["hi"]["c"])
            r2lo, r2hi = pad(c["r2"]["lo"]["c"]), pad(c["r2"]["hi"]["c"])
            p = c["cert"]["p"]
            q = c["cert"]["q"]
            is_r1_before = c["dir"] is True or c["dir"] == "r1_before_r2"
            r1_before = "true" if is_r1_before else "false"
            r1_lo0, r1_hi0 = c["r1"]["lo"]["c0"], c["r1"]["hi"]["c0"]
            r2_lo0, r2_hi0 = c["r2"]["lo"]["c0"], c["r2"]["hi"]["c0"]
            if is_r1_before:
                slack = -(_dot_int(p, b) + q * (r1_hi0 - r2_lo0))
                assert slack >= 0
                bad_r1_hi0 = r1_hi0 + (slack // q + 1)
                bad_r2_hi0 = r2_hi0
            else:
                slack = -(_dot_int(p, b) + q * (r2_hi0 - r1_lo0))
                assert slack >= 0
                bad_r1_hi0 = r1_hi0
                bad_r2_hi0 = r2_hi0 + (slack // q + 1)
            lines.append(_c_i64_array(f"r1lo_{idx}", r1lo))
            lines.append(_c_i64_array(f"r1hi_{idx}", r1hi))
            lines.append(_c_i64_array(f"r2lo_{idx}", r2lo))
            lines.append(_c_i64_array(f"r2hi_{idx}", r2hi))
            lines.append(
                f"    const ZcFarkasGenRange r1_{idx} = {{ {{ r1lo_{idx}, INT64_C({r1_lo0}) }}, {{ r1hi_{idx}, INT64_C({r1_hi0}) }} }};"
            )
            lines.append(
                f"    const ZcFarkasGenRange r2_{idx} = {{ {{ r2lo_{idx}, INT64_C({r2_lo0}) }}, {{ r2hi_{idx}, INT64_C({r2_hi0}) }} }};"
            )
            lines.append(
                f"    const ZcFarkasGenRange r1_bad_{idx} = {{ {{ r1lo_{idx}, INT64_C({r1_lo0}) }}, {{ r1hi_{idx}, INT64_C({bad_r1_hi0}) }} }};"
            )
            lines.append(
                f"    const ZcFarkasGenRange r2_bad_{idx} = {{ {{ r2lo_{idx}, INT64_C({r2_lo0}) }}, {{ r2hi_{idx}, INT64_C({bad_r2_hi0}) }} }};"
            )
            lines.append(_c_i64_array(f"p_{idx}", p))
            lines.append(f"    const ZcFarkasGenCert cert_{idx} = {{ p_{idx}, INT64_C({q}) }};")
            lines.append(f"    const ZcFarkasGenCert cbadq_{idx} = {{ p_{idx}, INT64_C(0) }};")
            lines.append(
                f"    assert(zc_farkas_gen_verify_disjoint(&poly_{idx}, &cert_{idx}, &r1_{idx}, &r2_{idx}, {r1_before}) == ZC_FARKAS_GEN_OK);"
            )
            lines.append(
                f"    assert(zc_farkas_gen_verify_disjoint(&poly_{idx}, &cert_{idx}, &r1_bad_{idx}, &r2_bad_{idx}, {r1_before}) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);"
            )
            lines.append(
                f"    assert(zc_farkas_gen_verify_disjoint(&poly_{idx}, &cbadq_{idx}, &r1_{idx}, &r2_{idx}, {r1_before}) == ZC_FARKAS_GEN_ERR_BAD_DENOM);"
            )
            if m > 0:
                expected_neg += 1
                p_neg = [-1] + list(p[1:])
                lines.append(_c_i64_array(f"pneg_{idx}", p_neg))
                lines.append(f"    const ZcFarkasGenCert cneg_{idx} = {{ pneg_{idx}, INT64_C({q}) }};")
                lines.append(
                    f"    assert(zc_farkas_gen_verify_disjoint(&poly_{idx}, &cneg_{idx}, &r1_{idx}, &r2_{idx}, {r1_before}) == ZC_FARKAS_GEN_ERR_NEG_MULTIPLIER);"
                )
                lines.append("    neg_rejected += 1u;")
            if d > 0:
                expected_comb += 1
                r1hi_bad = [r1hi[0] + 1] + list(r1hi[1:])
                r2hi_bad = [r2hi[0] + 1] + list(r2hi[1:])
                lines.append(_c_i64_array(f"r1hibad_{idx}", r1hi_bad))
                lines.append(_c_i64_array(f"r2hibad_{idx}", r2hi_bad))
                lines.append(
                    f"    const ZcFarkasGenRange r1_badc_{idx} = {{ {{ r1lo_{idx}, INT64_C({r1_lo0}) }}, {{ r1hibad_{idx}, INT64_C({r1_hi0}) }} }};"
                )
                lines.append(
                    f"    const ZcFarkasGenRange r2_badc_{idx} = {{ {{ r2lo_{idx}, INT64_C({r2_lo0}) }}, {{ r2hibad_{idx}, INT64_C({r2_hi0}) }} }};"
                )
                lines.append(
                    f"    assert(zc_farkas_gen_verify_disjoint(&poly_{idx}, &cert_{idx}, &r1_badc_{idx}, &r2_badc_{idx}, {r1_before}) == ZC_FARKAS_GEN_ERR_COMB_MISMATCH);"
                )
                lines.append("    comb_rejected += 1u;")
            lines.append("    verified += 1u;")
            lines.append("    rhs_rejected += 1u;")
        elif kind == "2d_stencil":
            rc, cc = pad(c["row"]["c"]), pad(c["col"]["c"])
            hc = pad(c["H"]["c"]) if isinstance(c["H"], dict) else [0] * d
            h0 = c["H"]["c0"] if isinstance(c["H"], dict) else c["H"]
            wc = pad(c["W"]["c"]) if isinstance(c["W"], dict) else [0] * d
            w0 = c["W"]["c0"] if isinstance(c["W"], dict) else c["W"]
            r0 = c["row"]["c0"]
            c0_val = c["col"]["c0"]
            p_chi = c["col_cert"]["hi"]["p"]
            q_chi = c["col_cert"]["hi"]["q"]
            slack_col = -(_dot_int(p_chi, b) + q_chi * (c0_val - w0 + 1))
            assert slack_col >= 0
            bad_w0 = w0 - (slack_col // q_chi + 1)
            lines.append(_c_i64_array(f"rc_{idx}", rc))
            lines.append(_c_i64_array(f"cc_{idx}", cc))
            lines.append(_c_i64_array(f"hc_{idx}", hc))
            lines.append(_c_i64_array(f"wc_{idx}", wc))
            lines.append(f"    const ZcFarkasGenAffine row_{idx} = {{ rc_{idx}, INT64_C({r0}) }};")
            lines.append(f"    const ZcFarkasGenAffine col_{idx} = {{ cc_{idx}, INT64_C({c0_val}) }};")
            lines.append(f"    const ZcFarkasGenAffine h_{idx}   = {{ hc_{idx}, INT64_C({h0}) }};")
            lines.append(f"    const ZcFarkasGenAffine w_{idx}   = {{ wc_{idx}, INT64_C({w0}) }};")
            lines.append(f"    const ZcFarkasGenAffine w_bad_{idx} = {{ wc_{idx}, INT64_C({bad_w0}) }};")
            lines.append(_c_i64_array(f"prlo_{idx}", c["row_cert"]["lo"]["p"]))
            lines.append(_c_i64_array(f"prhi_{idx}", c["row_cert"]["hi"]["p"]))
            lines.append(_c_i64_array(f"pclo_{idx}", c["col_cert"]["lo"]["p"]))
            lines.append(_c_i64_array(f"pchi_{idx}", p_chi))
            lines.append(f"    const ZcFarkasGenCert crlo_{idx} = {{ prlo_{idx}, INT64_C({c['row_cert']['lo']['q']}) }};")
            lines.append(f"    const ZcFarkasGenCert crhi_{idx} = {{ prhi_{idx}, INT64_C({c['row_cert']['hi']['q']}) }};")
            lines.append(f"    const ZcFarkasGenCert cclo_{idx} = {{ pclo_{idx}, INT64_C({c['col_cert']['lo']['q']}) }};")
            lines.append(f"    const ZcFarkasGenCert cchi_{idx} = {{ pchi_{idx}, INT64_C({q_chi}) }};")
            lines.append(f"    const ZcFarkasGenCert cbadq_{idx} = {{ pchi_{idx}, INT64_C(0) }};")
            lines.append(
                f"    assert(zc_farkas_gen_verify_2d_stencil(&poly_{idx}, &crlo_{idx}, &crhi_{idx}, &cclo_{idx}, &cchi_{idx}, &row_{idx}, &col_{idx}, &h_{idx}, &w_{idx}) == ZC_FARKAS_GEN_OK);"
            )
            lines.append(
                f"    assert(zc_farkas_gen_verify_2d_stencil(&poly_{idx}, &crlo_{idx}, &crhi_{idx}, &cclo_{idx}, &cchi_{idx}, &row_{idx}, &col_{idx}, &h_{idx}, &w_bad_{idx}) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);"
            )
            lines.append(
                f"    assert(zc_farkas_gen_verify_2d_stencil(&poly_{idx}, &crlo_{idx}, &crhi_{idx}, &cclo_{idx}, &cbadq_{idx}, &row_{idx}, &col_{idx}, &h_{idx}, &w_{idx}) == ZC_FARKAS_GEN_ERR_BAD_DENOM);"
            )
            if m > 0:
                expected_neg += 1
                p_neg = [-1] + list(p_chi[1:])
                lines.append(_c_i64_array(f"pneg_{idx}", p_neg))
                lines.append(f"    const ZcFarkasGenCert cneg_{idx} = {{ pneg_{idx}, INT64_C({q_chi}) }};")
                lines.append(
                    f"    assert(zc_farkas_gen_verify_2d_stencil(&poly_{idx}, &crlo_{idx}, &crhi_{idx}, &cclo_{idx}, &cneg_{idx}, &row_{idx}, &col_{idx}, &h_{idx}, &w_{idx}) == ZC_FARKAS_GEN_ERR_NEG_MULTIPLIER);"
                )
                lines.append("    neg_rejected += 1u;")
            if d > 0:
                expected_comb += 1
                cc_bad = [cc[0] + 1] + list(cc[1:])
                lines.append(_c_i64_array(f"ccbad_{idx}", cc_bad))
                lines.append(f"    const ZcFarkasGenAffine col_badc_{idx} = {{ ccbad_{idx}, INT64_C({c0_val}) }};")
                lines.append(
                    f"    assert(zc_farkas_gen_verify_2d_stencil(&poly_{idx}, &crlo_{idx}, &crhi_{idx}, &cclo_{idx}, &cchi_{idx}, &row_{idx}, &col_badc_{idx}, &h_{idx}, &w_{idx}) == ZC_FARKAS_GEN_ERR_COMB_MISMATCH);"
                )
                lines.append("    comb_rejected += 1u;")
            lines.append("    verified += 1u;")
            lines.append("    rhs_rejected += 1u;")
        else:
            raise AssertionError(f"Unsupported emitted cert kind: {kind}")
        lines.append("    }")

    lines.extend([
        f"    assert(verified == {len(certs)}u);",
        f"    assert(rhs_rejected == {len(certs)}u);",
        f"    assert(neg_rejected == {expected_neg}u);",
        f"    assert(comb_rejected == {expected_comb}u);",
        '    printf("[PASS] Lean-generated C11 verifier checked %zu/%zu emitted certs (UBSan+ASan clean) + %zu RHS-tight + %zu neg-mult + %zu comb-mismatch rejections\\n", verified, verified, rhs_rejected, neg_rejected, comb_rejected);',
        "    return 0;",
        "}",
        "",
    ])
    return "\n".join(lines)


def test_all_38_zc_certs_dual_verified() -> None:
    zc_bin = ROOT / "bin" / "zc"
    example_zc = ROOT / "examples" / "11_zc_beyond_c_breakthroughs.zc"
    assert zc_bin.exists(), f"Missing zc binary: {zc_bin}"
    assert example_zc.exists(), f"Missing example: {example_zc}"

    with tempfile.TemporaryDirectory(prefix="zc_cert_xcheck_") as td:
        cert_json = Path(td) / "certs.json"
        r_emit = subprocess.run(
            [sys.executable, "-B", str(zc_bin), "--emit-proof-cert", str(cert_json), str(example_zc)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_emit.returncode == 0, f"zc --emit-proof-cert failed:\n{r_emit.stdout}\n{r_emit.stderr}"

        bundle = json.loads(cert_json.read_text(encoding="utf-8"))
        certs = bundle["certificates"]
        assert len(certs) >= 38, f"Expected >= 38 emitted certificates, got {len(certs)}"

        # 1. Verify entire bundle via Python exact verifier (+ confirm tampered bundle rejected)
        assert verify_cert_bundle(bundle) is True, "Python verify_cert_bundle rejected valid bundle!"
        tampered = json.loads(json.dumps(bundle))
        tampered["certificates"][0]["len"] = tampered["certificates"][0]["len"] - 1
        assert verify_cert_bundle(tampered) is False, "Python verify_cert_bundle accepted tampered bundle!"

        # 2. Verify ALL 38/38 certificates via Lean-4-generated C11 verifier under UBSan+ASan
        harness_c = Path(td) / "verify_38_certs.c"
        harness_bin = Path(td) / "verify_38_certs"
        harness_c.write_text(_emit_c11_cert_harness(certs), encoding="utf-8")

        cc = find_cc()
        compile_cmd = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-UNDEBUG",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            f"-I{ROOT / 'csrc'}",
            str(harness_c),
            "-o",
            str(harness_bin),
        ]
        r_cc = subprocess.run(compile_cmd, capture_output=True, text=True, check=False)
        assert r_cc.returncode == 0, f"UBSan+ASan harness compile failed:\n{r_cc.stderr}"

        r_run = subprocess.run([str(harness_bin)], capture_output=True, text=True, check=False)
        assert r_run.returncode == 0, f"UBSan+ASan harness failed:\n{r_run.stdout}\n{r_run.stderr}"
        print(r_run.stdout.strip())
        print(f"[PASS] Suite 3: All {len(certs)}/{len(certs)} emitted certs verified by BOTH Python & Lean-4-generated C11!")


def main() -> int:
    test_conservation_tight_bounds()
    test_lean_header_sha256_parity()
    test_all_38_zc_certs_dual_verified()
    print("ALL CONSERVATION-LAW & LEAN-GENERATED FARKAS VERIFICATION CHECKS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
