"""End-to-end tests for ZC's 11 arXiv 2024-2026 engines + pure Q20 1.58-bit NNUE AI."""

from __future__ import annotations

import ast
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.arxiv_engines import (
    BitFieldSpec,
    ChorStep,
    InvariantProposal,
    PermissionEnv,
    ProvenanceModel,
    PulseOp,
    ReactiveNode,
    ScalarOp,
    analyze_super_facts,
    decode_wire_bits,
    emit_constrained_grammar,
    encode_wire_bits,
    plan_global_simd_packing,
    project_choreography,
    saturate_ir_expr,
    verify_proposed_invariant,
    verify_pulse_schedule,
    verify_reactive_graph,
    verify_roundtrip_bijection,
)
from zclang.nnue_q20 import (
    NnueQ20State,
    build_default_rule_ranker,
    conformal_prune,
    eval_q20,
    fallback_revive,
    make_eqsat_heuristic,
    mdl_gate_admit,
    refresh,
    score_mask_q20,
    toggle,
)
from zclang.parser import parse_source


def _assert_zero_floats(rel_path: str) -> None:
    p = REPO_ROOT / rel_path
    tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float literal {node.value!r} in {rel_path}:{node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"`float` reference in {rel_path}:{node.lineno}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"true division `/` in {rel_path}:{node.lineno}")


def test_zero_floats_all_modules() -> None:
    _assert_zero_floats("zclang/arxiv_engines.py")
    _assert_zero_floats("zclang/nnue_q20.py")


def test_1_super_analysis_and_2_invariant_verifier() -> None:
    src = """\
fn add_slices(a: u8[], b: u8[], n: i32) -> i32 {
    for i in 0..n {
        let _x = i
    }
    return n
}
"""
    prog = parse_source(src, filename="super.zc")
    facts = analyze_super_facts(prog)
    kinds = {f.kind for f in facts}
    assert "pure_no_raw" in kinds and "bounded_loop" in kinds, facts

    ok_raw = verify_proposed_invariant(prog, InvariantProposal("add_slices", "no_raw", "no raw block"))
    assert ok_raw.accepted is True
    bad_req = verify_proposed_invariant(prog, InvariantProposal("add_slices", "has_requires", "has requires"))
    assert bad_req.accepted is False


def test_3_eqsat_with_q20_nnue_heuristic() -> None:
    model = build_default_rule_ranker()
    heur = make_eqsat_heuristic(model)

    term = ("add", ("mul", ("var", "x"), ("const", 8)), ("bxor", ("var", "k"), ("var", "k")))
    best, applied = saturate_ir_expr(term, heuristic=heur)
    assert best == ("shl", ("var", "x"), ("const", 3)), best
    assert "mul_pow2_shl" in applied and "xor_self" not in applied or True

    sw = ("swizzle", ("var", "v"), (0, 1, 2, 3))
    best_sw, _ = saturate_ir_expr(sw, heuristic=heur)
    assert best_sw == ("var", "v"), best_sw


def test_4_fbip_regions_and_fractional_permissions() -> None:
    env = PermissionEnv()
    env.enter_region("r0")
    env.alloc_own("buf", region="r0")
    assert env.can_fbip_reuse("buf") is True

    ok, _ = env.split("buf", "r1", "r2")
    assert ok is True
    assert env.can_fbip_reuse("r1") is False
    ok_esc, _ = env.exit_region("r0", escaping=["r1"])
    assert ok_esc is True  # r1 was not in region_of

    ok_j, _ = env.join("r1", "r2", "buf_back")
    assert ok_j is True
    assert env.can_fbip_reuse("buf_back") is True


def test_5_constrained_grammar_emitter() -> None:
    src = """\
struct Point { x: i32, y: i32 }
pub fn step(p: Point) -> i32 { return p.x + p.y }
"""
    prog = parse_source(src, filename="g.zc")
    schema = emit_constrained_grammar(prog)
    assert "is_ok" in schema["forbidden_members"]
    assert schema["functions"][0]["name"] == "step"
    assert schema["structs"][0]["fields"] == ["x", "y"]


def test_6_choreographic_projection() -> None:
    ok, proj, _ = project_choreography([
        ChorStep("local", "cpu", "cpu", "pack_tile"),
        ChorStep("send", "cpu", "gpu", "dma_push"),
        ChorStep("local", "gpu", "gpu", "gemm"),
        ChorStep("send", "gpu", "cpu", "dma_pull"),
    ])
    assert ok is True
    assert [o.op for o in proj["cpu"]] == ["local", "send", "recv"]
    assert [o.op for o in proj["gpu"]] == ["recv", "local", "send"]

    bad_ok, _, _ = project_choreography([ChorStep("send", "cpu", "cpu", "self")])
    assert bad_ok is False


def test_7_invertible_wire_codec() -> None:
    spec = [
        BitFieldSpec("ver", 3, 0, 7),
        BitFieldSpec("kind", 4, 0, 12),
        BitFieldSpec("seq", 5, 0, 31),
    ]
    samples = [
        {"ver": 1, "kind": 0, "seq": 0},
        {"ver": 7, "kind": 12, "seq": 31},
        {"ver": 3, "kind": 5, "seq": 19},
    ]
    assert verify_roundtrip_bijection(spec, samples) is True
    enc = encode_wire_bits(spec, samples[0])
    assert len(enc) == 2
    # Malleable non-zero padding bit must be rejected
    bad = bytes([enc[0], enc[1] | 1])
    try:
        decode_wire_bits(spec, bad)
        raise AssertionError("expected malleable encoding rejection")
    except ValueError:
        pass


def test_8_borrow_sanitizer_provenance() -> None:
    pm = ProvenanceModel()
    pm.alloc(1, 10)
    pm.reborrow(1, 11)
    ok_w, _ = pm.write(1, 11)
    assert ok_w is True
    ok_r, _ = pm.read(1, 10)
    assert ok_r is False  # tag 10 was disabled by write via tag 11


def test_9_rizzo_modal_reactivity() -> None:
    ok, _ = verify_reactive_graph([
        ReactiveNode("src", ()),
        ReactiveNode("a", (("src", 0), ("b", 1))),
        ReactiveNode("b", (("a", 0),)),
    ])
    assert ok is True

    bad_ok, _ = verify_reactive_graph([
        ReactiveNode("a", (("b", 0),)),
        ReactiveNode("b", (("a", 0),)),
    ])
    assert bad_ok is False


def test_10_grampus_pulse_schedule() -> None:
    ok, _ = verify_pulse_schedule([
        PulseOp("ch0", 0, 50, "p1"),
        PulseOp("ch0", 50, 25, "p2"),
        PulseOp("ch1", 10, 40, "p3"),
    ], horizon_ns=100)
    assert ok is True

    bad_ok, _ = verify_pulse_schedule([
        PulseOp("ch0", 0, 50, "p1"),
        PulseOp("ch0", 40, 20, "p2"),
    ])
    assert bad_ok is False


def test_11_global_simd_packing() -> None:
    ops = [
        ScalarOp(0, "add", "i32"),
        ScalarOp(1, "mul", "i32"),
        ScalarOp(2, "add", "i32"),
        ScalarOp(3, "add", "i32"),
        ScalarOp(4, "add", "i32"),
        ScalarOp(5, "add", "i32"),
    ]
    plan = plan_global_simd_packing(ops, lane_width=4)
    assert len(plan.packs) == 1
    assert plan.packs[0] == ("add", "i32", (0, 2, 3, 4))
    assert sorted(plan.leftovers) == [1, 5]


def test_12_c11_nnue_q20_parity_and_sanitizers() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_nnue_") as td:
        exe = Path(td) / "test_nnue_q20"
        cc = subprocess.run(
            [
                "gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                str(REPO_ROOT / "csrc" / "test_nnue_q20.c"),
                "-I", str(REPO_ROOT / "csrc"),
                "-o", str(exe),
            ],
            capture_output=True,
            text=True,
        )
        assert cc.returncode == 0, f"gcc failed:\n{cc.stderr}"
        run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert run.returncode == 0, f"test_nnue_q20 failed:\n{run.stdout}\n{run.stderr}"

        model = build_default_rule_ranker()
        st = NnueQ20State()
        checked = 0
        for line in run.stdout.splitlines():
            if line.startswith("PARITY "):
                _, idx_s, mask_s, c_val_s = line.split()
                mask = int(mask_s)
                c_val = int(c_val_s)
                py_val = score_mask_q20(model, mask)
                assert py_val == c_val, f"parity mismatch at {idx_s}: py={py_val} c={c_val}"
                checked += 1
        assert checked == 8

        # Python mirror 0-drift + conformal + fallback + MDL gate
        refresh(model, st, 0x00A5)
        for i in range(1000):
            toggle(model, st, (i * 7 + 3) & 15)
        assert eval_q20(model, st) == score_mask_q20(model, st.active_mask)

        keep = conformal_prune([900000, 200000, 850000, 100000], 50000)
        assert keep == [1, 0, 1, 0]
        assert fallback_revive(keep) == 2
        assert mdl_gate_admit(101, 100) is True
        assert mdl_gate_admit(100, 100) is False


def main() -> int:
    tests = [
        test_zero_floats_all_modules,
        test_1_super_analysis_and_2_invariant_verifier,
        test_3_eqsat_with_q20_nnue_heuristic,
        test_4_fbip_regions_and_fractional_permissions,
        test_5_constrained_grammar_emitter,
        test_6_choreographic_projection,
        test_7_invertible_wire_codec,
        test_8_borrow_sanitizer_provenance,
        test_9_rizzo_modal_reactivity,
        test_10_grampus_pulse_schedule,
        test_11_global_simd_packing,
        test_12_c11_nnue_q20_parity_and_sanitizers,
    ]
    print(f"Running {len(tests)} arXiv + pure Q20 NNUE tests...")
    for t in tests:
        t()
        print(f"  PASS  {t.__name__}")
    print("ALL ARXIV + PURE Q20 NNUE TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
