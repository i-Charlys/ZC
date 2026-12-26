#!/usr/bin/env python3
"""Wave 2 Workstream 2 — Compiler Core 0.01% Comprehensive E2E Verification Suite.

Verifies all 7 deliverables + strict zero-float AST audit:
  1. ELINA connected-component split (`zclang/contract_verifier.py`)
  2. RaML degree<=3 polynomial potential & non-monotone `(q_alloc, q_free)` RAM (`zclang/aara_verifier.py`)
  3. MiniMalloc (ASPLOS 2023) 2D ST-IR exact canonical DFS (`zclang/mem_budget.py`)
  4. Cranelift acyclic `aegraphs` + FMCAD 2022 c-graph offline O(k) certs (`zclang/egraph_opt.py`)
  5. Bitwuzla >=33-bit abstraction-refinement + `TernaryWord64` & Manthan2 pre-extraction (`zclang/neurosym.py`)
  6. Salsa `Durability` + signature-hash `backdating` in `compiler_zc/zc1.zc`
  7. Pure Lean 4.36.0 Core formal proofs (`lean4/ZcCoreIRCert.lean`, 30 theorems, 0 sorry, 0 warnings)
"""

from __future__ import annotations

import ast
from fractions import Fraction
import math
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Set

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.aara_verifier import (
    NonMonotoneRamPotential,
    analyze_non_monotone_ram,
    raml_eval_binom_poly,
    raml_linear_shift,
    raml_potential_diff,
    solve_non_monotone_ram_lp,
    solve_raml_nested_loop_bound,
    solve_raml_polynomial_bound,
)
from zclang.contract_verifier import (
    TIER_PROVED,
    _Aff,
    _Ineq,
    _prove_system_infeasible_with_cg,
    decompose_constraints_by_components,
    prove_linear_implication_elina,
    verify_contract_cert_bundle,
    verify_contracts,
)
from zclang.driver import compile_source, detect_c_compiler
from zclang.egraph_opt import (
    AEGraph,
    CERTIFIED_RULES,
    EGraphCert,
    ProofStep,
    eval_term,
    ir_add,
    ir_const,
    ir_mul,
    ir_shl,
    ir_sub,
    ir_var,
    ir_xor,
    optimize_term,
    verify_egraph_cert,
)
from zclang.formatter import format_source
from zclang.mem_budget import (
    BufferSpec,
    pack_overlays_minimalloc,
    plan_phase_overlays,
    verify_overlay_disjoint,
)
from zclang.neurosym import (
    MASK64,
    TernaryWord64,
    bitwuzla_abref_check,
    bitwuzla_eval_ternary,
    inspect_holes,
    manthan2_pre_extract,
    synthesize_hole,
    _bin,
    _ident,
    _lit_int,
)
from zclang.parser import parse_source
from zclang.strict_syntax import find_legacy_syntax
from zclang.typecheck import check_program


# ---------------------------------------------------------------------------
# 1. ELINA Connected-Component Split (`zclang/contract_verifier.py`)
# ---------------------------------------------------------------------------


def test_elina_component_split() -> None:
    # Build 12 independent 2-variable components (24 vars, 48 premises)
    premises: List[_Ineq] = []
    for k in range(12):
        xk = _Aff.var(f"x{k}")
        yk = _Aff.var(f"y{k}")
        premises.extend(
            [
                _Ineq.ge(xk, _Aff.lit(0)),
                _Ineq.le(xk, _Aff.lit(100)),
                _Ineq.ge(yk, xk.add(_Aff.lit(5))),
                _Ineq.le(yk, xk.add(_Aff.lit(10))),
            ]
        )

    # Goal only references component 0: prove y0 >= 5 (negated: y0 <= 4)
    neg_goal = [_Ineq.le(_Aff.var("y0"), _Aff.lit(4))]
    decomp = decompose_constraints_by_components(
        premises + neg_goal, goal_vars={"y0"}
    )
    assert decomp.components_count == 12, f"expected 12 components, got {decomp.components_count}"
    assert decomp.pruned_constraints == 44, f"expected 44 pruned, got {decomp.pruned_constraints}"
    assert len(decomp.relevant_constraints) == 5

    # Compare ELINA vs monolithic solver on UNSAT case (exact equivalence + speedup)
    t0 = time.perf_counter_ns()
    res_elina = prove_linear_implication_elina(premises, neg_goal)
    t1 = time.perf_counter_ns()
    st_mono, _, _, _ = _prove_system_infeasible_with_cg(premises + neg_goal)
    t2 = time.perf_counter_ns()

    assert res_elina["status"] == "UNSAT" == st_mono
    assert res_elina["components_count"] == 12
    assert res_elina["pruned_constraints"] == 44
    assert res_elina["cert"] is not None
    bundle = {
        "kind": "bundle",
        "certificates": [
            {
                "kind": "contract_ensures",
                "fn": "elina_test",
                "obligation": "y0 >= 5",
                "vars": res_elina["cert"]["vars"],
                "A": res_elina["cert"]["A"],
                "b": res_elina["cert"]["b"],
                "cg_cuts": res_elina["cert"]["cg_cuts"],
                "cert": res_elina["cert"]["cert"],
            }
        ],
    }
    assert verify_contract_cert_bundle(bundle), "ELINA certificate failed independent verifier"

    # Compare ELINA vs monolithic on SAT_INT counterexample case (y0 >= 100 -> false!)
    neg_goal_sat = [_Ineq.le(_Aff.var("y0"), _Aff.lit(99))]
    res_sat = prove_linear_implication_elina(premises, neg_goal_sat)
    st_mono_sat, _, _, _ = _prove_system_infeasible_with_cg(premises + neg_goal_sat)
    assert res_sat["status"] == "SAT_INT" == st_mono_sat
    cex = res_sat["counterexample"]
    assert cex is not None and cex["y0"] <= 99 and cex["y0"] >= cex["x0"] + 5

    # Soundness check: dead-branch contradiction in UNRELATED component 7 MUST still yield UNSAT!
    dead_premises = list(premises) + [
        _Ineq.ge(_Aff.var("x7"), _Aff.lit(200))  # contradicts x7 <= 100 in comp 7!
    ]
    res_dead = prove_linear_implication_elina(dead_premises, neg_goal_sat)
    assert res_dead["status"] == "UNSAT", "ELINA missed dead-branch contradiction in unrelated component"

    # Constant contradiction resolves immediately with maximum pruning
    const_bad = list(premises) + [_Ineq.le(_Aff.lit(1), _Aff.lit(0))]
    res_const = prove_linear_implication_elina(const_bad, neg_goal_sat)
    assert res_const["status"] == "UNSAT"
    assert res_const["pruned_constraints"] == len(const_bad) + len(neg_goal_sat) - 1

    # End-to-end ZC contract verification exposing components_count & pruned_constraints
    zc_src = """\
fn multi_indep(a: u8, b: u8, c: u8, d: u8, e: u8, f: u8) -> i64
    requires(a <= 20u8)
    requires(b <= 30u8)
    requires(c <= 40u8)
    requires(d <= 50u8)
    requires(e <= 60u8)
    requires(f <= 70u8)
    ensures(result >= 0 && result <= 20)
{
    i64(a)
}
"""
    prog = parse_source(zc_src, filename="elina_e2e.zc")
    tc = check_program(prog)
    rep = verify_contracts(prog, tc, strict=True)
    assert rep.records[0].status == TIER_PROVED
    assert rep.components_count >= 5, f"expected >= 5 components, got {rep.components_count}"
    assert rep.pruned_constraints >= 10, f"expected >= 10 pruned constraints, got {rep.pruned_constraints}"
    rep_dict = rep.to_dict()
    assert rep_dict["components_count"] == rep.components_count
    assert rep_dict["pruned_constraints"] == rep.pruned_constraints

    elina_us = (t1 - t0) // 1000
    mono_us = (t2 - t1) // 1000
    print(
        f"  [PASS] 1. ELINA Component Split: 12 comps, 44/49 pruned "
        f"(ELINA={elina_us}us vs mono={mono_us}us), dead-branch & E2E verified"
    )


# ---------------------------------------------------------------------------
# 2. RaML Polynomial Potential (deg <= 3) & Non-Monotone RAM Accounting
# ---------------------------------------------------------------------------


def test_raml_poly_and_nonmonotone_ram() -> None:
    # Exact binomial linear-shift identity over rational Fractions
    q_vec = (Fraction(3, 2), Fraction(5, 3), Fraction(7, 4), Fraction(11, 6))
    shifted = raml_linear_shift(q_vec)
    diff = raml_potential_diff(q_vec)
    assert shifted == (
        q_vec[0] + q_vec[1],
        q_vec[1] + q_vec[2],
        q_vec[2] + q_vec[3],
        q_vec[3],
    )
    for n in range(0, 26):
        lhs = raml_eval_binom_poly(q_vec, n + 1)
        rhs_shift = raml_eval_binom_poly(shifted, n)
        rhs_diff = raml_eval_binom_poly(q_vec, n) + raml_eval_binom_poly(diff, n)
        assert lhs == rhs_shift == rhs_diff, f"RaML shift identity failed at n={n}"

    # Degree-3 triangular nested loop: sum_{i<n} sum_{j<i} sum_{k<j} 4 == 4 * C(n, 3)
    tri3 = solve_raml_nested_loop_bound(3, 4, base_cost=16, triangular=True)
    assert tri3.lp_status == "OPTIMAL" and tri3.dual_verified
    assert tri3.coeffs_q == (Fraction(16), Fraction(0), Fraction(0), Fraction(4))
    for n in range(0, 18):
        exact_cost = 16 + 4 * math.comb(n, 3)
        assert tri3.eval_at(n) == Fraction(exact_cost)

    # Degree-3 rectangular nested loop: base + 2 * n^3 == base + 2*C(n,1) + 12*C(n,2) + 12*C(n,3)
    rect3 = solve_raml_nested_loop_bound(3, 2, base_cost=8, triangular=False)
    assert rect3.lp_status == "OPTIMAL" and rect3.dual_verified
    assert rect3.coeffs_q == (Fraction(8), Fraction(2), Fraction(12), Fraction(12))
    for n in range(0, 18):
        assert rect3.eval_at(n) == Fraction(8 + 2 * (n ** 3))

    # Arbitrary fractional step cost via pure linear Fraction LP
    frac_bound = solve_raml_polynomial_bound(
        [Fraction(1, 2), Fraction(3, 2), Fraction(5, 2)],
        base_cost=Fraction(1, 4),
        degree=3,
    )
    assert frac_bound.dual_verified
    assert frac_bound.coeffs_q == (
        Fraction(1, 4),
        Fraction(1, 2),
        Fraction(3, 2),
        Fraction(5, 2),
    )

    # Non-monotone (q_alloc, q_free) high-water mark RAM accounting
    # 1. Two sequential 4096 B scoped arenas -> peak stays 4096 B (NOT 8192 B!)
    a1 = NonMonotoneRamPotential.scoped_arena(4096)
    a2 = NonMonotoneRamPotential.scoped_arena(4096)
    seq_arenas = a1.seq(a2)
    assert seq_arenas.hwm_bytes == Fraction(4096)
    assert seq_arenas.q_free == Fraction(4096)
    assert seq_arenas.net_bytes == Fraction(0)

    # 2. 1000-iteration arena loop -> O(1) peak RAM = 2048 B!
    loop_arena = NonMonotoneRamPotential.scoped_arena(2048).repeat(1000)
    assert loop_arena.hwm_bytes == Fraction(2048)
    assert loop_arena.net_bytes == Fraction(0)

    # 3. Complex alloc / free / arena trace: exact conservation + dual-certified LP parity
    events = [
        ("alloc", 1024),
        ("arena_scope", 4096),  # peak = 5120, back to 1024
        ("alloc", 2048),        # live = 3072
        ("free", 1024),         # live = 2048
        ("arena_scope", 3072),  # peak = 5120, back to 2048
        ("alloc", 512),         # live = 2560
    ]
    pot_monoid = analyze_non_monotone_ram(events)
    pot_lp, lp_res, dual_ok = solve_non_monotone_ram_lp(events)
    assert dual_ok and lp_res.status == "OPTIMAL"
    assert pot_monoid == pot_lp
    assert pot_monoid.hwm_bytes == Fraction(5120)
    assert pot_monoid.net_bytes == Fraction(2560)
    assert pot_monoid.q_free == Fraction(2560)

    print(
        f"  [PASS] 2. RaML Poly (deg<=3) & Non-Monotone RAM: "
        f"n^3={rect3.describe()}, arena_seq=4096B (0 growth), HWM LP dual-verified={pot_lp.hwm_bytes}B"
    )


# ---------------------------------------------------------------------------
# 3. MiniMalloc (ASPLOS 2023) 2D ST-IR Exact Canonical DFS (`zclang/mem_budget.py`)
# ---------------------------------------------------------------------------


def test_minimalloc_2d_packing() -> None:
    # Classic 2D space-time counterexample where ALL 5 greedy heuristics waste memory (128 B -> 120 B)!
    counterexample_bufs = [
        BufferSpec("b0", 48, 8, 2, 2),
        BufferSpec("b1", 8, 8, 2, 4),
        BufferSpec("b2", 16, 8, 3, 4),
        BufferSpec("b3", 8, 8, 0, 3),
        BufferSpec("b4", 8, 8, 1, 5),
        BufferSpec("b5", 16, 8, 0, 2),
        BufferSpec("b6", 16, 8, 1, 5),
        BufferSpec("b7", 16, 8, 0, 4),
        BufferSpec("b8", 56, 8, 4, 4),
    ]
    greedy = plan_phase_overlays(counterexample_bufs)
    mm = pack_overlays_minimalloc(counterexample_bufs)
    assert verify_overlay_disjoint(mm.plan)
    assert greedy.overlay_bytes == 128, f"expected greedy 128 B, got {greedy.overlay_bytes}"
    assert mm.minimalloc_overlay_bytes == 120, f"expected MiniMalloc 120 B, got {mm.minimalloc_overlay_bytes}"
    assert mm.minimalloc_overlay_bytes < mm.greedy_overlay_bytes
    assert mm.minimalloc_overlay_bytes == mm.lower_bound_bytes
    assert mm.is_provably_optimal and not mm.used_fallback

    # Multi-component + strict alignment + pinned globals test
    mixed_bufs = [
        BufferSpec("pin0", 64, 32, 0, 10, pinned_global=True),
        BufferSpec("a0", 32, 16, 0, 1),
        BufferSpec("a1", 48, 32, 1, 2),
        BufferSpec("a2", 32, 16, 2, 3),
        BufferSpec("c0", 128, 64, 5, 6),
        BufferSpec("c1", 64, 64, 6, 7),
        BufferSpec("c2", 128, 64, 7, 8),
    ]
    mm_mix = pack_overlays_minimalloc(mixed_bufs)
    assert verify_overlay_disjoint(mm_mix.plan)
    assert mm_mix.minimalloc_overlay_bytes <= mm_mix.greedy_overlay_bytes
    assert mm_mix.plan.pinned_bytes == 64

    # Deterministic fallback when DFS node cap is tightly bounded
    mm_fb1 = pack_overlays_minimalloc(counterexample_bufs, max_dfs_nodes=2)
    mm_fb2 = pack_overlays_minimalloc(counterexample_bufs, max_dfs_nodes=2)
    assert mm_fb1.used_fallback
    assert verify_overlay_disjoint(mm_fb1.plan)
    assert mm_fb1.minimalloc_overlay_bytes <= mm_fb1.greedy_overlay_bytes
    assert mm_fb1.plan == mm_fb2.plan, "MiniMalloc fallback must be strictly deterministic"

    print(
        f"  [PASS] 3. MiniMalloc 2D ST-IR DFS: counterexample greedy={mm.greedy_overlay_bytes}B -> "
        f"MiniMalloc={mm.minimalloc_overlay_bytes}B (lb={mm.lower_bound_bytes}B, "
        f"nodes={mm.dfs_nodes_visited}, opt={mm.is_provably_optimal}), fallback deterministic"
    )


# ---------------------------------------------------------------------------
# 4. Cranelift Acyclic `aegraphs` + FMCAD 2022 c-graph Certs (`zclang/egraph_opt.py`)
# ---------------------------------------------------------------------------


def test_cranelift_aegraph_and_fmcad_certs() -> None:
    x, y, z = ir_var("x"), ir_var("y"), ir_var("z")

    # Exercise every required algebra rule + CSE + constant folding
    cases = [
        (ir_add(x, ir_const(0)), x),
        (ir_add(ir_const(0), x), x),
        (ir_mul(x, ir_const(1)), x),
        (ir_mul(ir_const(1), x), x),
        (ir_mul(x, ir_const(0)), ir_const(0)),
        (ir_mul(ir_const(0), x), ir_const(0)),
        (ir_mul(x, ir_const(32)), ir_shl(x, ir_const(5))),
        (ir_mul(ir_const(64), x), ir_shl(x, ir_const(6))),
        (ir_xor(ir_xor(x, y), y), x),
        (ir_xor(ir_xor(y, x), y), x),
        (ir_xor(y, ir_xor(y, x)), x),
        (ir_xor(y, ir_xor(x, y)), x),
        (ir_sub(x, x), ir_const(0)),
        (ir_xor(x, x), ir_const(0)),
        (ir_sub(x, ir_const(0)), x),
        (ir_add(ir_const(17), ir_const(25)), ir_const(42)),
        (
            ir_add(
                ir_mul(
                    ir_xor(ir_xor(ir_mul(ir_add(x, ir_const(0)), ir_const(1)), y), y),
                    ir_const(16),
                ),
                ir_add(ir_mul(ir_sub(z, z), ir_const(99)), ir_sub(ir_add(ir_const(3), ir_const(5)), ir_const(8))),
            ),
            ir_shl(x, ir_const(4)),
        ),
    ]

    rng = random.Random(2026)
    seen_theorems: Set[str] = set()
    for src_t, expected_t in cases:
        cert = optimize_term(src_t, bitwidth=64)
        assert cert.target == expected_t, (
            f"aegraph target mismatch: {src_t.to_sexpr()} -> {cert.target.to_sexpr()}, expected {expected_t.to_sexpr()}"
        )
        ok, msg = verify_egraph_cert(cert)
        assert ok, f"verify_egraph_cert failed on {src_t.to_sexpr()}: {msg}"
        assert cert.target_cost <= cert.source_cost
        for s in cert.steps:
            seen_theorems.add(s.lean_theorem)
        # Semantic equivalence across 20 64-bit random assignments
        for _ in range(20):
            env = {
                "x": rng.getrandbits(64),
                "y": rng.getrandbits(64),
                "z": rng.getrandbits(64),
            }
            assert eval_term(src_t, env) == eval_term(cert.target, env)

    # CSE / GVN deduplication test
    shared = ir_add(x, y)
    cse_term = ir_sub(shared, shared)
    cse_cert = optimize_term(cse_term)
    ok_cse, _ = verify_egraph_cert(cse_cert)
    assert ok_cse and cse_cert.target == ir_const(0) and cse_cert.cse_hits >= 1

    # Tampered certificate rejection test (offline verifier MUST fail closed!)
    valid_cert = optimize_term(ir_mul(x, ir_const(8)))
    ok_v, _ = verify_egraph_cert(valid_cert)
    assert ok_v
    tampered_wrong_shift = EGraphCert(
        source=valid_cert.source,
        target=ir_shl(x, ir_const(4)),
        steps=(
            ProofStep(
                lhs=valid_cert.source,
                rhs=ir_shl(x, ir_const(4)),
                rule_id="mul_pow2_shl",
                lean_theorem=CERTIFIED_RULES["mul_pow2_shl"],
                path=(),
            ),
        ),
        bitwidth=64,
        nodes_created=valid_cert.nodes_created,
        cse_hits=0,
        source_cost=valid_cert.source_cost,
        target_cost=2,
    )
    ok_t, _ = verify_egraph_cert(tampered_wrong_shift)
    assert not ok_t, "offline verifier MUST reject forged shift exponent!"

    # Acyclic no-AC-blowup stress test: 40-term sum chain -> strictly O(n) nodes, NOT 2^40!
    chain = ir_var("v0")
    for i in range(1, 40):
        chain = ir_add(chain, ir_var(f"v{i}"))
    t0 = time.perf_counter_ns()
    chain_cert = optimize_term(chain)
    t1 = time.perf_counter_ns()
    ok_ch, _ = verify_egraph_cert(chain_cert)
    assert ok_ch and chain_cert.nodes_created <= 85

    # Verify EVERY Lean theorem ID in CERTIFIED_RULES exists verbatim in lean4/ZcCoreIRCert.lean
    lean_txt = (REPO_ROOT / "lean4" / "ZcCoreIRCert.lean").read_text(encoding="utf-8")
    for rule_id, thm_full in CERTIFIED_RULES.items():
        short_name = thm_full.split(".")[-1]
        assert re.search(rf"\btheorem\s+{re.escape(short_name)}\b", lean_txt), (
            f"Lean theorem `{thm_full}` for rule `{rule_id}` missing from lean4/ZcCoreIRCert.lean!"
        )

    print(
        f"  [PASS] 4. Cranelift aegraph & FMCAD c-graph Certs: {len(cases)} cases, "
        f"{len(seen_theorems)} Lean-tagged rules, 40-term chain={chain_cert.nodes_created} nodes "
        f"in {(t1 - t0) // 1000}us, tamper rejected"
    )


# ---------------------------------------------------------------------------
# 5. Bitwuzla >=33-Bit Ternary/AbRef & Manthan2 Unate/FindUniqueDef (`zclang/neurosym.py`)
# ---------------------------------------------------------------------------


def test_bitwuzla_and_manthan2() -> None:
    # 5a. TernaryWord64 soundness across ALL 8 modular 64-bit operations
    rng = random.Random(1337)
    for _ in range(80):
        # Generate random valid ternary masks (zeros & ones == 0)
        mask_a = rng.getrandbits(64)
        val_a = rng.getrandbits(64)
        tw_a = TernaryWord64(zeros=(~val_a) & mask_a, ones=val_a & mask_a)
        mask_b = rng.getrandbits(64)
        val_b = rng.getrandbits(64)
        tw_b = TernaryWord64(zeros=(~val_b) & mask_b, ones=val_b & mask_b)
        assert tw_a.contains(val_a) and tw_b.contains(val_b)

        # Concrete witness matching tw_a, tw_b
        xa = (rng.getrandbits(64) & (~tw_a.zeros)) | tw_a.ones
        xb = (rng.getrandbits(64) & (~tw_b.zeros)) | tw_b.ones
        xa &= MASK64
        xb &= MASK64
        assert tw_a.contains(xa) and tw_b.contains(xb)

        assert (tw_a & tw_b).contains(xa & xb)
        assert (tw_a | tw_b).contains(xa | xb)
        assert (tw_a ^ tw_b).contains(xa ^ xb)
        assert (tw_a + tw_b).contains((xa + xb) & MASK64)
        assert (tw_a - tw_b).contains((xa - xb) & MASK64)
        assert (tw_a * tw_b).contains((xa * xb) & MASK64)
        sh_amt = rng.randint(0, 65)
        tw_sh = TernaryWord64.const(sh_amt)
        assert (tw_a << tw_sh).contains(((xa << sh_amt) & MASK64) if sh_amt < 64 else 0)
        assert (tw_a >> tw_sh).contains((xa >> sh_amt) if sh_amt < 64 else 0)

    # Exact precision checks: (x * 8) & 7 == 0 -> PROVED_TERNARY
    env_u = {"x": TernaryWord64.unknown(), "y": TernaryWord64.unknown()}
    lhs_low = _bin("&", _bin("*", _ident("x"), _lit_int(8)), _lit_int(7))
    rhs_zero = _lit_int(0)
    res_proved = bitwuzla_abref_check(lhs_low, rhs_zero, env_u, width=64)
    assert res_proved.status == "PROVED_TERNARY"

    # Disjoint ternary bitmasks: (x | 1) == (y << 1) -> REFUTED_TERNARY in 0 rounds!
    lhs_odd = _bin("|", _ident("x"), _lit_int(1))
    rhs_even = _bin("<<", _ident("y"), _lit_int(1))
    res_refuted = bitwuzla_abref_check(lhs_odd, rhs_even, env_u, width=64)
    assert res_refuted.status == "REFUTED_TERNARY" and res_refuted.refined_widths == ()

    # >=33-bit abstraction-refinement catches a bug invisible at 8/16/32 bits!
    # `(x & 0xFFFFFFFF) == x` holds for ALL 8-bit and 16-bit values, fails at 33 bits!
    lhs_mask32 = _bin("&", _ident("x"), _lit_int(0xFFFFFFFF))
    rhs_x = _ident("x")
    res_33 = bitwuzla_abref_check(lhs_mask32, rhs_x, env_u, width=64)
    assert res_33.status == "COUNTEREXAMPLE"
    assert res_33.counterexample is not None
    cex_x = res_33.counterexample["x"]
    assert (cex_x & 0xFFFFFFFF) != cex_x and cex_x >= (1 << 32)
    assert 33 in res_33.refined_widths

    # 5b. Manthan2 FindUniqueDef + Unate pre-extraction before CEGIS!
    src_unique = """\
fn affine_unique(x: i64) -> i64
    requires(x >= 0 && x <= 1000)
    ensures(result + 3 == 2 * x)
{
    synth()
}
"""
    prog_u = parse_source(src_unique, filename="m2_unique.zc")
    m2_u = manthan2_pre_extract(prog_u.items[0], {"x"})
    assert m2_u.result_polarity == "unique" and len(m2_u.unique_defs) >= 1
    rep_u = inspect_holes(src_unique, "m2_unique.zc")
    sol_u = synthesize_hole(src_unique, "m2_unique.zc", rep_u.holes[0])
    assert sol_u.verified and sol_u.proof_kind == "PROVED_FARKAS"
    assert sol_u.cegis_iters == 1, f"FindUniqueDef should solve in 1 iter, got {sol_u.cegis_iters}"

    src_pos_unate = """\
fn upper_envelop(a: i64, b: i64) -> i64
    requires(a >= -100 && a <= 100 && b >= -100 && b <= 100)
    ensures(result >= a && result >= b)
{
    synth()
}
"""
    prog_pu = parse_source(src_pos_unate, filename="m2_unate.zc")
    m2_pu = manthan2_pre_extract(prog_pu.items[0], {"a", "b"})
    assert m2_pu.result_polarity == "positive_unate"
    rep_pu = inspect_holes(src_pos_unate, "m2_unate.zc")
    sol_pu = synthesize_hole(src_pos_unate, "m2_unate.zc", rep_pu.holes[0])
    assert sol_pu.verified and sol_pu.proof_kind == "PROVED_FARKAS"
    assert sol_pu.cegis_iters == 1, f"positive_unate should solve in 1 iter, got {sol_pu.cegis_iters}"

    print(
        f"  [PASS] 5. Bitwuzla >=33b Ternary/AbRef & Manthan2: "
        f"80x8-op ternary sound, 33-bit cex=0x{cex_x:x} (widths={res_33.refined_widths}), "
        f"FindUniqueDef & positive_unate solved in 1 CEGIS iter"
    )


# ---------------------------------------------------------------------------
# 6. Salsa Durability + Signature-Hash Backdating in `compiler_zc/zc1.zc`
# ---------------------------------------------------------------------------


def _parse_zc1_stats(stdout: str) -> Dict[str, int]:
    out: Dict[str, int] = {}
    for tok in stdout.strip().split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            try:
                out[k] = int(v)
            except ValueError:
                pass
    return out


def test_zc1_salsa_backdating() -> None:
    zc1_path = REPO_ROOT / "compiler_zc" / "zc1.zc"
    src_zc1 = zc1_path.read_text(encoding="utf-8")
    assert find_legacy_syntax(src_zc1, str(zc1_path)) == []
    assert format_source(src_zc1, str(zc1_path)) == src_zc1

    cc = detect_c_compiler()
    with tempfile.TemporaryDirectory(prefix="zc1_salsa_") as td:
        tmp = Path(td)
        zc1_bin = tmp / "zc1_salsa_bin"
        rc_c, _, _, _ = compile_source(
            src_zc1,
            filename=str(zc1_path),
            out_bin=str(zc1_bin),
            opt="O3",
            strict_syntax=True,
        )
        assert rc_c == 0
        exe = zc1_bin if zc1_bin.exists() else tmp / "zc1_salsa_bin.exe"

        def _mod_src(
            *,
            leaf_bias: int = 10,
            extra_comment: str = "",
            extra_param: bool = False,
        ) -> str:
            if extra_param:
                leaf_sig = "fn leaf_calc(x: i64, bonus: i64) -> i64"
                leaf_body = f"    x * 3 + {leaf_bias} + bonus"
                mid_call = "    leaf_calc(a + 1, 2) + 5"
            else:
                leaf_sig = "fn leaf_calc(x: i64) -> i64"
                leaf_body = f"    x * 3 + {leaf_bias}"
                mid_call = "    leaf_calc(a + 1) + 5"
            return (
                f"// Salsa backdating test {extra_comment}\n"
                f"pub fn pure_helper(v: i64) -> i64 {{\n"
                f"    v * 2 + 1\n"
                f"}}\n\n"
                f"{leaf_sig} {{\n"
                f"    // comment {extra_comment}\n"
                f"{leaf_body}\n"
                f"}}\n\n"
                f"fn mid_calc(a: i64) -> i64 {{\n"
                f"{mid_call}\n"
                f"}}\n\n"
                f"fn main() -> i32 {{\n"
                f"    r := mid_calc(4) + pure_helper(3)\n"
                f'    print_i64("salsa_res", r)\n'
                f"    0i32\n"
                f"}}\n"
            )

        cache_f = tmp / "salsa.zc1cache"

        def _run_rev(name: str, src: str) -> tuple[Dict[str, int], str]:
            in_zc = tmp / f"{name}.zc"
            out_c = tmp / f"{name}.c"
            out_e = tmp / f"{name}_exe"
            in_zc.write_text(src, encoding="utf-8")
            p = subprocess.run(
                [str(exe), str(in_zc), str(out_c), "--cache", str(cache_f)],
                capture_output=True,
                text=True,
                timeout=30,
            )
            assert p.returncode == 0, f"{name} zc1 failed: {p.stdout} {p.stderr}"
            st = _parse_zc1_stats(p.stdout)
            p_cc = subprocess.run(
                [cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", str(out_c), "-o", str(out_e)],
                capture_output=True,
                text=True,
                timeout=30,
            )
            assert p_cc.returncode == 0, f"{name} cc failed: {p_cc.stderr}"
            p_run = subprocess.run([str(out_e)], capture_output=True, text=True, timeout=30)
            assert p_run.returncode == 0
            return st, p_run.stdout

        # Rev 1: Cold compile (4 fns compiled)
        st1, out1 = _run_rev("rev1_cold", _mod_src(leaf_bias=10))
        assert st1["fns_total"] == 4 and st1["fns_recompiled"] == 4 and st1["fns_cached"] == 0
        assert st1["salsa_rev"] == 1
        assert out1 == "salsa_res: 37\n"  # (5*3 + 10) + 5 + (3*2 + 1) = 37

        # Rev 2: Comment-only edit -> 0 recompiled, 4 cached, 4 backdated!
        st2, out2 = _run_rev("rev2_comment", _mod_src(leaf_bias=10, extra_comment="edited comment!"))
        assert st2["fns_recompiled"] == 0 and st2["fns_cached"] == 4
        assert st2["fns_backdated"] == 4 and st2["durability_skipped"] == 4
        assert st2["salsa_rev"] == 2
        assert out2 == out1

        # Rev 3: Body-only edit inside `leaf_calc` (signature UNCHANGED) ->
        # Salsa backdating keeps downstream caller `mid_calc`, `main`, `pure_helper` CACHED!
        st3, out3 = _run_rev("rev3_body", _mod_src(leaf_bias=100))
        assert st3["fns_recompiled"] == 1 and st3["fns_cached"] == 3
        assert st3["fns_backdated"] == 4 and st3["durability_skipped"] == 3
        assert st3["salsa_rev"] == 3
        assert out3 == "salsa_res: 127\n"  # (5*3 + 100) + 5 + 7 = 127

        # Rev 4: Signature change on `leaf_calc` -> `leaf_calc` & caller `mid_calc` recompile,
        # while `pure_helper` and `main` (which doesn't call `leaf_calc`) stay CACHED!
        st4, out4 = _run_rev("rev4_sig", _mod_src(leaf_bias=100, extra_param=True))
        assert st4["fns_recompiled"] == 2 and st4["fns_cached"] == 2
        assert st4["fns_backdated"] == 3  # 3 unchanged signatures backdated, 1 changed
        assert st4["salsa_rev"] == 4
        assert out4 == "salsa_res: 129\n"

    print(
        "  [PASS] 6. Salsa Durability & Backdating in zc1.zc: "
        "rev1=4/4 cold, rev2=0/4 comment-edit, rev3=1/4 body-edit (3/4 callers backdated), "
        "rev4=2/4 sig-edit (2/4 unrelated cached)"
    )


# ---------------------------------------------------------------------------
# 7. Zero-Float AST Audit & Lean 4 Formal Certification
# ---------------------------------------------------------------------------


def _find_lean_bin() -> Optional[str]:
    env_bin = os.environ.get("LEAN_BIN") or os.environ.get("LEAN4_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    pinned = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / "lean"
    )
    if pinned.is_file():
        return str(pinned)
    pinned_win = pinned.with_suffix(".exe")
    if pinned_win.is_file():
        return str(pinned_win)
    return shutil.which("lean")


def test_zero_float_ast_audit_and_lean4() -> None:
    strict_no_div_files = [
        REPO_ROOT / "zclang" / "contract_verifier.py",
        REPO_ROOT / "zclang" / "mem_budget.py",
        REPO_ROOT / "zclang" / "egraph_opt.py",
        REPO_ROOT / "zclang" / "neurosym.py",
    ]
    all_py_files = strict_no_div_files + [REPO_ROOT / "zclang" / "aara_verifier.py"]

    for fpath in all_py_files:
        tree = ast.parse(fpath.read_text(encoding="utf-8"), filename=str(fpath))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal `{node.value}` found in {fpath}:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found in {fpath}:{node.lineno}")
            if (
                fpath in strict_no_div_files
                and isinstance(node, ast.BinOp)
                and isinstance(node.op, ast.Div)
            ):
                raise AssertionError(f"float `/` operator found in {fpath}:{node.lineno}")

    # Verify Lean 4.36.0 pure core compilation & axioms
    lean_file = REPO_ROOT / "lean4" / "ZcCoreIRCert.lean"
    lean_src = lean_file.read_text(encoding="utf-8")
    thm_names = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", lean_src, flags=re.MULTILINE)
    assert len(thm_names) >= 10, f"expected >= 10 Lean theorems, found {len(thm_names)}"
    assert "sorry" not in re.sub(r"/-!.*?-/", "", lean_src, flags=re.DOTALL)

    lean_bin = _find_lean_bin()
    if lean_bin is None:
        print(
            f"  [PASS] 7. Zero-Float AST Audit (5 modules, 0 floats) & static Lean check "
            f"({len(thm_names)} theorems, 0 sorry) [SKIP: `lean` not found on PATH]"
        )
        return

    p_lean = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(lean_file)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert p_lean.returncode == 0, f"Lean 4 check failed:\n{p_lean.stdout}\n{p_lean.stderr}"
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    for line in p_lean.stdout.splitlines():
        if "depends on axioms:" in line:
            m = re.search(r"\[(.*?)\]", line)
            assert m is not None
            axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
            assert axs <= allowed_axioms, f"disallowed axiom in Lean output: {line}"
        assert "sorryAx" not in line, f"sorryAx detected: {line}"

    print(
        f"  [PASS] 7. Zero-Float AST Audit (5 modules, 0 floats) & Lean 4.36.0 "
        f"({len(thm_names)} theorems, 0 warnings, 0 sorry, standard axioms only)"
    )


def main() -> int:
    print("Running Wave 2 Workstream 2 — Compiler Core 0.01% E2E Verification Suite...")
    test_elina_component_split()
    test_raml_poly_and_nonmonotone_ram()
    test_minimalloc_2d_packing()
    test_cranelift_aegraph_and_fmcad_certs()
    test_bitwuzla_and_manthan2()
    test_zc1_salsa_backdating()
    test_zero_float_ast_audit_and_lean4()
    print("\nALL WAVE 2 WORKSTREAM 2 COMPILER CORE 0.01% TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
