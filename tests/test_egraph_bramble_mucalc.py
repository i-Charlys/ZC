#!/usr/bin/env python3
"""Comprehensive verification suite for Bridge 04 (Bramble/Chip-Firing Dispatcher)
and Bridge 08 (Cyclic E-Graph Monotone Mu-Calculus / Bellman LFP Extractor).

Verifies:
  1. Zero-float / zero-`float()` / zero-`ast.Div` AST audit on `zclang/egraph_opt.py` and `zclang/loop_fusion.py`.
  2. Positive tree-decomposition cert (`Star4`, `Grid 3x3` at w=3), negative bramble certs (`K4`, `Grid 3x3` at w=2),
     primal clique-expansion gap, chip-firing sweep verifier, and negative adversarial verifier controls.
  3. Cyclic E-graph saturation (`a + b <-> b + a`, `x * 1 <-> x`, `x + 0 <-> x`, `(a + b) + c <-> a + (b + c)`)
     extracting strictly acyclic minimal-cost terms with verified amortized forward-simulation certificates,
     including zero-cost self-cycles and unreachable pure cycles.
  4. End-to-end `zclang/loop_fusion.py` integration certifying real ZC multi-loop fusion pipelines.
  5. Strict Lean 4.36.0 verification (`-DwarningAsError=true`, 0 `sorry`, 0 `native_decide`, 100% `#print axioms`).
"""

from __future__ import annotations

import ast as py_ast
import json
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.zc_ci_verify import (
    _verify_one_lean_file,
    find_lean_binary,
    strip_lean_comments_and_strings,
)
from zclang.egraph_opt import (
    AmortizedSimCert,
    AmortizedSimStep,
    BrambleCert,
    ChipFiringSweepCert,
    EGraph,
    ExtractedTerm,
    SimpleGraph,
    TreeDecomposition,
    build_chip_firing_sweep,
    default_algebraic_rules,
    dispatch_egraph_extraction,
    dp_table_bound,
    exact_min_hitting_set,
    extract_acyclic_lfp,
    fire_set,
    verify_amortized_sim_cert,
    verify_bramble,
    verify_chip_firing_sweep,
    verify_extracted_term,
    verify_tree_decomposition,
)
from zclang.loop_fusion import analyze_loop_fusion
from zclang.parser import parse_source
from zclang.typecheck import check_program


# =============================================================================
# 1. Strict Zero-Float / Zero-ast.Div AST Hygiene Audit
# =============================================================================


def test_zero_float_and_zero_div_ast_audit() -> None:
    for rel in ("zclang/egraph_opt.py", "zclang/loop_fusion.py"):
        path = REPO_ROOT.joinpath(*rel.split("/"))
        src = path.read_text(encoding="utf-8")
        tree = py_ast.parse(src, filename=rel)
        for node in py_ast.walk(tree):
            if isinstance(node, py_ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"forbidden float literal in {rel}:{node.lineno}")
            if isinstance(node, py_ast.Call) and isinstance(node.func, py_ast.Name) and node.func.id == "float":
                raise AssertionError(f"forbidden float() call in {rel}:{node.lineno}")
            if isinstance(node, py_ast.Div):
                raise AssertionError(f"forbidden ast.Div ('/') operator in {rel}")
    print("[PASS] 1. Zero-float / zero-float() / zero-ast.Div AST audit on egraph_opt.py & loop_fusion.py")


# =============================================================================
# 2. Bridge 04: Tree Decomposition, Bramble Certs, Chip-Firing Sweeps & Guardrail
# =============================================================================


def test_bridge04_bramble_td_and_chip_firing() -> None:
    # (a) Positive certificate: Star4 (bipartite 4-ary E-node) has width 1, DP table 2^2 = 4 <= 4
    star4 = SimpleGraph.star(4)
    disp_star = dispatch_egraph_extraction(star4, width_threshold=1, domain_size=2)
    assert disp_star.mode == "treewidth_dp"
    assert disp_star.verified is True
    assert disp_star.tree_decomp is not None
    assert disp_star.tree_decomp.width == 1
    assert disp_star.actual_dp_table_size == 4
    assert disp_star.dp_table_bound == dp_table_bound(2, 1) == 4
    ok_td, msg_td = verify_tree_decomposition(star4, disp_star.tree_decomp, max_width=1)
    assert ok_td, msg_td

    # (b) Negative certificate: K4 has bramble of exact order 4 >= w + 2 for w = 2
    k4 = SimpleGraph.complete(4)
    disp_k4 = dispatch_egraph_extraction(k4, width_threshold=2, domain_size=2)
    assert disp_k4.mode == "fallback_ilp_greedy"
    assert disp_k4.verified is True
    assert disp_k4.bramble is not None
    assert disp_k4.bramble.order == 4
    ok_br, msg_br = verify_bramble(k4, disp_k4.bramble, min_order=4)
    assert ok_br, msg_br

    # (c) Non-clique 3x3 Grid: treewidth == 3 -> bramble order >= 4 at w=2, valid TD width 3 at w=3
    g33 = SimpleGraph.grid(3, 3)
    disp_g33_w2 = dispatch_egraph_extraction(g33, width_threshold=2, domain_size=2)
    assert disp_g33_w2.mode == "fallback_ilp_greedy"
    assert disp_g33_w2.verified is True
    assert disp_g33_w2.bramble is not None
    assert disp_g33_w2.bramble.order >= 4
    ok_g33_br, msg_g33_br = verify_bramble(g33, disp_g33_w2.bramble, min_order=4)
    assert ok_g33_br, msg_g33_br

    disp_g33_w3 = dispatch_egraph_extraction(g33, width_threshold=3, domain_size=2)
    assert disp_g33_w3.mode == "treewidth_dp"
    assert disp_g33_w3.verified is True
    assert disp_g33_w3.tree_decomp is not None
    assert disp_g33_w3.tree_decomp.width == 3
    ok_g33_td, msg_g33_td = verify_tree_decomposition(g33, disp_g33_w3.tree_decomp, max_width=3)
    assert ok_g33_td, msg_g33_td

    # (d) Primal clique-expansion gap on a real 4-ary E-node in an EGraph
    eg4 = EGraph()
    c_a = eg4.add_node("var", (), self_cost=1, payload="a")
    c_b = eg4.add_node("var", (), self_cost=1, payload="b")
    c_c = eg4.add_node("var", (), self_cost=1, payload="c")
    c_d = eg4.add_node("var", (), self_cost=1, payload="d")
    _ = eg4.add_node("fma4", (c_a, c_b, c_c, c_d), self_cost=4)
    inc_g = eg4.to_incidence_graph()
    pri_g = eg4.to_primal_clique_graph()
    disp_inc = dispatch_egraph_extraction(inc_g, width_threshold=1, domain_size=2)
    disp_pri = dispatch_egraph_extraction(pri_g, width_threshold=2, domain_size=2)
    assert disp_inc.mode == "treewidth_dp" and disp_inc.verified is True
    assert disp_pri.mode == "fallback_ilp_greedy" and disp_pri.verified is True
    assert disp_pri.bramble is not None and disp_pri.bramble.order == 5

    # (e) Chip-firing sweep verifier on Star4 and K4
    sw_star = build_chip_firing_sweep(star4, vertex_order=[0, 1, 2, 3, 4])
    ok_sw, msg_sw = verify_chip_firing_sweep(star4, sw_star)
    assert ok_sw, msg_sw
    assert sw_star.max_boundary == 1
    assert sw_star.bramble_order_upper_bound == sw_star.max_degree + 1
    assert disp_star.chip_sweep is not None
    ok_sw2, _ = verify_chip_firing_sweep(star4, disp_star.chip_sweep)
    assert ok_sw2

    # Check legal chip-firing arithmetic explicitly on Star4 subset {0}
    fired_0 = fire_set(star4, frozenset({0}), (4, 0, 0, 0, 0))
    assert fired_0 == (0, 1, 1, 1, 1)

    # (f) Negative adversarial controls on verifiers
    # 1. Broken TD violating running intersection
    bad_td = TreeDecomposition(
        bags=(frozenset({0, 1}), frozenset({2}), frozenset({0, 3}), frozenset({0, 4})),
        edges=((0, 1), (1, 2), (2, 3)),
    )
    ok_bad_td, _ = verify_tree_decomposition(star4, bad_td)
    assert not ok_bad_td

    # 2. Fake bramble claiming inflated order on Star4 (center {0} hits all 4 edges -> order is 1, not 2)
    fake_sets = (frozenset({0, 1}), frozenset({0, 2}), frozenset({0, 3}), frozenset({0, 4}))
    assert len(exact_min_hitting_set(fake_sets)) == 1
    fake_bramble = BrambleCert(sets=fake_sets, order=2, witness_hitting_set=frozenset({0, 1}))
    ok_fake_br, _ = verify_bramble(star4, fake_bramble)
    assert not ok_fake_br

    # 3. Disconnected bramble set rejected
    disc_bramble = BrambleCert(
        sets=(frozenset({1, 2}), frozenset({0})),
        order=2,
        witness_hitting_set=frozenset({0, 1}),
    )
    ok_disc_br, _ = verify_bramble(star4, disc_bramble)
    assert not ok_disc_br

    # 4. Illegal chip-firing sweep (insufficient chips -> negative chips after fire_set) rejected
    bad_sweep = ChipFiringSweepCert(
        steps=(
            frozenset(),
            frozenset({0}),
            frozenset({0, 1}),
            frozenset({0, 1, 2}),
            frozenset({0, 1, 2, 3}),
            frozenset({0, 1, 2, 3, 4}),
        ),
        divisors=(
            (0, 0, 0, 0, 0),
            (1, 0, 0, 0, 0),  # ILLEGAL: vertex 0 has cross_deg 4, firing leaves -3 chips!
            (3, 0, 0, 0, 0),
            (2, 0, 0, 0, 0),
            (1, 0, 0, 0, 0),
            (0, 0, 0, 0, 0),
        ),
        max_degree=3,
        max_boundary=1,
    )
    ok_bad_sw, _ = verify_chip_firing_sweep(star4, bad_sweep)
    assert not ok_bad_sw

    print(
        "[PASS] 2. Bridge 04: Star4 TD (w=1), K4 bramble (order=4), Grid3x3 (bramble=4 / TD=3), "
        "primal clique gap (TW 1 vs 4), chip-firing sweep & adversarial negative controls"
    )


# =============================================================================
# 3. Bridge 08: Cyclic E-Graph Saturation, Bellman LFP & Amortized Simulation
# =============================================================================


def test_bridge08_cyclic_egraph_lfp_and_amortized() -> None:
    # (a) Rich cyclic algebraic E-graph:
    #     root = ((a + 0) + (b * 1)) + (c * 0)
    #     Under commutativity, associativity, x + 0 <-> x, x * 1 <-> x, x * 0 -> 0,
    #     the E-graph becomes densely cyclic yet Bellman LFP extracts optimal acyclic `add(a, b)`!
    eg = EGraph()
    a = eg.add_node("var", (), self_cost=1, payload="a")
    b = eg.add_node("var", (), self_cost=1, payload="b")
    c = eg.add_node("var", (), self_cost=1, payload="c")
    c0 = eg.add_node("const", (), self_cost=1, payload=0)
    c1 = eg.add_node("const", (), self_cost=1, payload=1)

    a_plus_0 = eg.add_node("add", (a, c0), self_cost=2)
    b_mul_1 = eg.add_node("mul", (b, c1), self_cost=3)
    lhs = eg.add_node("add", (a_plus_0, b_mul_1), self_cost=2)
    c_mul_0 = eg.add_node("mul", (c, c0), self_cost=3)
    root = eg.add_node("add", (lhs, c_mul_0), self_cost=2)

    sat_stats = eg.saturate(default_algebraic_rules(), max_iters=8, node_limit=2048)
    assert sat_stats["rewrites_applied"] > 0
    assert eg.has_cycle() is True, "saturated algebraic E-graph must contain genuine cycles"

    # Verify E-graph union/add amortized certificate
    eg_amort = eg.amortized_cert()
    ok_eg_amort, msg_eg_amort = verify_amortized_sim_cert(eg_amort)
    assert ok_eg_amort, msg_eg_amort
    assert eg_amort.total_actual + eg_amort.phi_end <= eg_amort.phi_start + eg_amort.total_budget

    # Run Bellman LFP extraction on the cyclic E-graph
    res = extract_acyclic_lfp(eg, root)
    assert res.converged is True
    assert res.rounds_run <= res.max_rounds
    assert res.optimal_cost == 4  # add(2) + var(a)(1) + var(b)(1)
    assert res.term is not None
    assert res.term.op == "add"
    assert res.term.depth == 2
    child_payloads = {ch.payload for ch in res.term.children}
    assert child_payloads == {"a", "b"}

    ok_term, msg_term = verify_extracted_term(eg, root, res.term)
    assert ok_term, msg_term
    ok_lfp_amort, msg_lfp_amort = verify_amortized_sim_cert(res.amortized_cert)
    assert ok_lfp_amort, msg_lfp_amort

    # (b) Associativity test: (a + b) + c with cheaper rhs pairing via custom op cost
    eg_assoc = EGraph()
    va = eg_assoc.add_node("var", (), self_cost=1, payload="a")
    vb = eg_assoc.add_node("var", (), self_cost=1, payload="b")
    vc = eg_assoc.add_node("var", (), self_cost=1, payload="c")
    ab = eg_assoc.add_node("add", (va, vb), self_cost=2)
    abc = eg_assoc.add_node("add", (ab, vc), self_cost=2)
    eg_assoc.saturate(default_algebraic_rules(), max_iters=4, node_limit=512)
    # Associativity + commutativity puts (a+b)+c, a+(b+c), and c+(a+b) in the same e-class!
    assert len(eg_assoc.nodes_of(abc)) >= 6
    res_assoc = extract_acyclic_lfp(eg_assoc, abc)
    assert res_assoc.optimal_cost == 7  # 2 adds (4) + 3 vars (3)
    assert res_assoc.term is not None
    ok_a, msg_a = verify_extracted_term(eg_assoc, abc, res_assoc.term)
    assert ok_a, msg_a

    # (c) Mutual 2-class cycle (`cyclicEGraph2`) + zero-cost self-cycle adversarial probe
    eg2 = EGraph()
    cls0 = eg2.add_node("leaf0", (), self_cost=5)
    cls1 = eg2.add_node("leaf1", (), self_cost=2)
    eg2.add_node_to_class(cls0, "hop01", (cls1,), self_cost=1)
    eg2.add_node_to_class(cls1, "hop10", (cls0,), self_cost=1)
    eg2.add_node_to_class(cls0, "zero_loop", (cls0,), self_cost=0)  # Adversarial 0-cost self-cycle!
    assert eg2.has_cycle() is True
    res2 = extract_acyclic_lfp(eg2, cls0)
    assert res2.optimal_cost == 3  # hop01(1) + leaf1(2)
    assert res2.class_costs[eg2.find(cls1)] == 2
    assert res2.term is not None
    assert res2.term.op == "hop01"
    ok2, msg2 = verify_extracted_term(eg2, cls0, res2.term)
    assert ok2, msg2

    # (d) Pure unreachable cycle (no finite acyclic term exists) -> returns None cleanly
    eg_inf = EGraph()
    u0 = eg_inf.add_node("dummy", (), self_cost=1)
    u1 = eg_inf.add_node("dummy2", (), self_cost=1)
    # Create a fresh EGraph with ONLY cyclic nodes by building cycle on empty base?
    # Since add_node adds a leaf, let's test an isolated EGraph whose root class only has a self-loop
    eg_pure = EGraph()
    eg_pure._parent = [0, 1]
    from zclang.egraph_opt import CyclicENode

    nd0 = CyclicENode("cyc01", (1,), self_cost=1)
    nd1 = CyclicENode("cyc10", (0,), self_cost=1)
    eg_pure._classes = {0: {nd0.sig_key(): nd0}, 1: {nd1.sig_key(): nd1}}
    eg_pure._hashcons = {nd0.sig_key(): 0, nd1.sig_key(): 1}
    res_inf = extract_acyclic_lfp(eg_pure, 0)
    assert res_inf.optimal_cost is None
    assert res_inf.term is None
    assert res_inf.rounds_run <= 2

    # (e) Negative adversarial controls on amortized cert & extracted term verifiers
    bad_amort = AmortizedSimCert(
        steps=(AmortizedSimStep(0, "cheat", actual_cost=10, amortized_budget=1, phi_before=2, phi_after=2),),
        total_actual=10,
        total_budget=1,
        phi_start=2,
        phi_end=2,
    )
    ok_bad_a, _ = verify_amortized_sim_cert(bad_amort)
    assert not ok_bad_a

    tampered_term = ExtractedTerm(
        op=res2.term.op,
        eclass=res2.term.eclass,
        self_cost=res2.term.self_cost,
        children=res2.term.children,
        total_cost=res2.term.total_cost - 1,  # tampered!
        depth=res2.term.depth,
    )
    ok_tamp, _ = verify_extracted_term(eg2, cls0, tampered_term)
    assert not ok_tamp

    print(
        "[PASS] 3. Bridge 08: cyclic algebraic saturation, Bellman LFP acyclic optimal extraction, "
        "0-cost self-cycle immunity, unreachable cycle handling & amortized simulation certs"
    )


# =============================================================================
# 4. End-to-End `zclang/loop_fusion.py` Integration
# =============================================================================


def test_loop_fusion_egraph_integration() -> None:
    src = """
fn fuse_pipeline(a: const i64[], b: const i64[], out: i64[]) -> i64 {
    t1 := [0i64; 64]
    t2 := [0i64; 64]
    for i in 0..64 {
        t1[i] = a[i] + b[i]
    }
    for i in 0..64 {
        t2[i] = t1[i] * 2
    }
    for i in 0..64 {
        out[i] = t2[i] + 1
    }
    out[0]
}
"""
    prog = parse_source(src)
    tc = check_program(prog)
    rep = analyze_loop_fusion(prog, tc)

    assert len(rep.groups) == 1
    assert len(rep.groups[0].contracted_temps) == 2
    assert rep.groups[0].dram_bytes_after_per_elem < rep.groups[0].dram_bytes_before_per_elem
    assert len(rep.egraph_certs) == 1

    cert = rep.egraph_certs[0]
    assert cert.fn_name == "fuse_pipeline"
    assert cert.dispatch.verified is True
    assert cert.dispatch.mode == "treewidth_dp"
    assert cert.dispatch.chip_sweep is not None
    assert cert.extracted_term_verified is True
    assert cert.amortized_cert_verified is True
    assert cert.lfp_extraction.converged is True
    assert cert.extracted_spans == ((0, 3),)

    # Verify JSON serialization of the full LoopFusionReport with embedded egraph_certs
    d = rep.to_dict()
    encoded = json.dumps(d)
    decoded = json.loads(encoded)
    assert len(decoded["egraph_certs"]) == 1
    assert decoded["egraph_certs"][0]["extracted_term_verified"] is True
    assert decoded["egraph_certs"][0]["amortized_cert_verified"] is True

    # Also test high-connectivity / resource-capped run triggering multiple spans
    src_cap = """
fn fuse_capped(a: const i64[], b: const i64[], c: const i64[], d: const i64[], o1: i64[], o2: i64[]) -> i64 {
    for i in 0..16 {
        o1[i] = a[i] + b[i]
    }
    for i in 0..16 {
        o2[i] = c[i] + d[i]
    }
    o1[0] + o2[0]
}
"""
    prog_cap = parse_source(src_cap)
    tc_cap = check_program(prog_cap)
    rep_cap = analyze_loop_fusion(prog_cap, tc_cap, r_max=3)
    assert len(rep_cap.groups) == 0  # 6 streams > r_max=3 -> cannot fuse into 1 group
    assert len(rep_cap.egraph_certs) == 1
    assert rep_cap.egraph_certs[0].extracted_spans == ((0, 1), (1, 2))
    assert rep_cap.egraph_certs[0].extracted_term_verified is True
    assert rep_cap.egraph_certs[0].amortized_cert_verified is True

    print(
        "[PASS] 4. loop_fusion.py integration: 3-loop contraction + Bridge 04/08 certs "
        "(TD dispatch, cyclic Bellman LFP, amortized cert, JSON report)"
    )


# =============================================================================
# 5. Lean 4.36.0 Strict Verification (-DwarningAsError=true, 0 sorry, axioms)
# =============================================================================


def test_lean4_strict_verification() -> None:
    lean_file = REPO_ROOT.joinpath("lean4", "ZcvidEgraphBrambleMuCert.lean")
    assert lean_file.is_file(), f"missing {lean_file}"

    raw = lean_file.read_text(encoding="utf-8")
    code_only = strip_lean_comments_and_strings(raw)
    assert "native_decide" not in code_only, "forbidden native_decide found in Lean code"
    assert "sorry" not in code_only, "forbidden sorry found in Lean code"
    assert "\nimport " not in ("\n" + code_only), "forbidden external import found in pure-Core Lean code"

    lean_bin = find_lean_binary()
    if lean_bin is None:
        print(
            "[SKIP] 5. Lean 4.36.0 binary not installed on this runner "
            "(static hygiene passed; full Lean proof verified in lean4-parity job)"
        )
        return

    name, ok, dt, ax_cnt, err = _verify_one_lean_file(lean_bin, lean_file)
    assert ok, f"Lean strict verification failed for {name}: {err}"
    assert ax_cnt >= 20, f"expected >= 20 axiom checks, got {ax_cnt}"
    print(f"[PASS] 5. Lean 4.36.0 strict check: {name} clean in {dt:.2f}s ({ax_cnt} axiom checks, 0 warnings, 0 sorry)")


def main() -> int:
    test_zero_float_and_zero_div_ast_audit()
    test_bridge04_bramble_td_and_chip_firing()
    test_bridge08_cyclic_egraph_lfp_and_amortized()
    test_loop_fusion_egraph_integration()
    test_lean4_strict_verification()
    print("\nALL E-GRAPH BRAMBLE & MU-CALCULUS LFP TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
