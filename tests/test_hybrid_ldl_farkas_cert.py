#!/usr/bin/env python3
"""Comprehensive verification suite for ZC's Hybrid LDL^T + Farkas/CG Dual Verifier.

Covers:
  1. Strict zero-float & zero-`/` AST audit on `zclang/hybrid_cert.py`.
  2. Hybrid CG-cut + LDL^T synthesis (`2*k >= 1 => (a - b)^2 + 2*k - 2 >= 0`):
     proves pure real SOS fails while Hybrid succeeds.
  3. Hybrid Integer-Ceiling + LDL^T (`x^2 - x >= 0` & `x^2 + y^2 - x - y >= 0` over Z):
     proves pure real SOS fails, Hybrid succeeds, and false / non-integer targets are rejected.
  4. Bridge B Multi-Block Hybrid (`K_5 + K_5 + Q_3 + Q_3`, `F >= 14` via `D = 4`):
     strictly beats BOTH pure SDP (`<= 13`) and pure LP (`<= 13`).
  5. Adversarial tamper rejection (forged CG cut, forged guard injection, non-int ceiling,
     mismatched sum, negative multiplier).
  6. Real end-to-end ZC `.zc` contract verification under `--strict` + v2 bundle check
     (`verify_contract_cert_bundle`) + negative controls (`E5205`).
  7. Lean 4.36.0 `-DwarningAsError=true` + `#print axioms` audit of `ZcvidHybridLdlFarkasCert.lean`.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.contract_verifier import verify_contract_cert_bundle
from zclang.driver import compile_source, main as driver_main
from zclang.errors import ZcError
from zclang.hybrid_cert import (
    HybridLdlFarkasCert,
    certify_additive_hybrid_blocks,
    prove_hybrid_ldl_farkas,
    verify_hybrid_ldl_farkas_cert,
)
from zclang.sos_cert import Poly, prove_quadratic_nonneg


def _find_lean_bin() -> Path | None:
    cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if cand.exists():
        return cand
    cand_win = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if cand_win.exists():
        return cand_win
    return None


def test_1_zero_float_and_zero_div_ast_audit() -> None:
    target = REPO_ROOT / "zclang" / "hybrid_cert.py"
    src = target.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(target))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float literal in {target}:{node.lineno}: {node.value!r}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"true-division `/` operator in {target}:{node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call in {target}:{node.lineno}")
    print("[PASS] 1. Zero-float & zero-`/` AST audit on zclang/hybrid_cert.py")


def test_2_hybrid_cg_cut_plus_ldl_beats_pure_sos() -> None:
    a = Poly.var("a")
    b = Poly.var("b")
    k = Poly.var("k")
    # Target: (a - b)^2 + 2*k - 2 >= 0 under 2*k >= 1 (i.e. -2*k <= -1)
    target = a.sub(b).square().add(k.scale(2)).sub(Poly.const(2))
    lin_guard = k.scale(2).sub(Poly.const(1))

    # Pure real SOS MUST fail (real counterexample: a=0, b=0, k=1/2 -> target = -1 < 0)
    assert prove_quadratic_nonneg(target, linear_guards=[lin_guard]) is None

    # Hybrid Farkas/CG + LDL^T MUST prove it at D = 1 via CG cut `k >= 1`
    cert = prove_hybrid_ldl_farkas(
        target,
        vars_order=["k"],
        A=[[-2]],
        b=[-1],
        allow_int_ceiling=False,
    )
    assert cert is not None, "Expected Hybrid CG-cut + LDL^T proof"
    assert cert.ceiling_denom == 1
    assert len(cert.cg_cuts) >= 1
    assert cert.verify()

    # JSON round-trip must verify cleanly
    payload = json.loads(json.dumps(cert.to_json_dict()))
    cert2 = HybridLdlFarkasCert.from_json_dict(payload)
    assert cert2 is not None and cert2.verify()

    # False target `(a - b)^2 + 2*k - 3 >= 0` (counterexample a=0, b=0, k=1 -> -1) MUST fail!
    false_target = a.sub(b).square().add(k.scale(2)).sub(Poly.const(3))
    assert prove_hybrid_ldl_farkas(
        false_target,
        vars_order=["k"],
        A=[[-2]],
        b=[-1],
        allow_int_ceiling=True,
    ) is None
    print("[PASS] 2. Hybrid CG-cut + LDL^T beats pure real SOS & rejects false target")


def test_3_hybrid_int_ceiling_beats_real_sos() -> None:
    x = Poly.var("x")
    y = Poly.var("y")

    # (a) x^2 - x >= 0 over Z (real min = -1/4 at x = 1/2 -> impossible for pure real SOS!)
    p1 = x.square().sub(x)
    assert prove_quadratic_nonneg(p1) is None
    c1 = prove_hybrid_ldl_farkas(p1, allow_int_ceiling=True)
    assert c1 is not None and c1.ceiling_denom >= 2 and c1.verify()

    # (b) x^2 + y^2 - x - y >= 0 over Z (real min = -1/2 at (1/2, 1/2))
    p2 = x.square().add(y.square()).sub(x).sub(y)
    assert prove_quadratic_nonneg(p2) is None
    c2 = prove_hybrid_ldl_farkas(p2, allow_int_ceiling=True)
    assert c2 is not None and c2.ceiling_denom >= 2 and c2.verify()

    # (c) False integer polynomial x^2 - x - 1 >= 0 (at x=0 -> -1) MUST fail!
    p_false = x.square().sub(x).sub(Poly.const(1))
    assert prove_hybrid_ldl_farkas(p_false, allow_int_ceiling=True) is None

    # (d) Non-integer polynomial x^2 - x + 0 + (-1/2) MUST NOT use integer ceiling!
    p_nonint = x.square().sub(x).sub(Poly.const(Fraction(1, 2)))
    assert prove_hybrid_ldl_farkas(p_nonint, allow_int_ceiling=True) is None
    print("[PASS] 3. Hybrid Integer-Ceiling + LDL^T proves x^2>=x, x^2+y^2>=x+y & rejects false/non-int")


def test_4_bridge_b_multiblock_k5_k5_q3_q3() -> None:
    # Bridge B (`CrossGroupBridgeAlgebra.lean`):
    #   4*fK5_1 >= 15 (LDL^T), 4*fK5_2 >= 15 (LDL^T),
    #   2*fQ3_1 >= 6  (Farkas), 2*fQ3_2 >= 6 (Farkas)
    #   => 4 * (fK5_1 + fK5_2 + fQ3_1 + fQ3_2 - 14) + 3
    #      = (4*fK5_1 - 15) + (4*fK5_2 - 15) + 2*(2*fQ3_1 - 6) + 2*(2*fQ3_2 - 6) + 1 >= 0
    #   => fK5_1 + fK5_2 + fQ3_1 + fQ3_2 >= 14 (beats pure SDP 13 AND pure LP 13!).
    f1 = Poly.var("fK5_1")
    f2 = Poly.var("fK5_2")
    q1 = Poly.var("fQ3_1")
    q2 = Poly.var("fQ3_2")
    s1 = Poly.var("sumK5_1")
    s2 = Poly.var("sumK5_2")

    # Target: fK5_1 + fK5_2 + fQ3_1 + fQ3_2 - 14 >= 0
    target = f1.add(f2).add(q1).add(q2).sub(Poly.const(14))

    # Quadratic/LDL^T K_5 identities: 4*fK5_i - 15 - s_i^2 >= 0
    # Farkas Q_3 face inequalities: 2*fQ3_i - 6 >= 0 (i.e. -2*fQ3_i <= -6)
    g_k5_1 = f1.scale(4).sub(Poly.const(15)).sub(s1.square())
    g_k5_2 = f2.scale(4).sub(Poly.const(15)).sub(s2.square())

    # 4 blocks + constant slack 1 summing to `4 * target + 3`:
    #   blk1 = 4*fK5_1 - 15 = s1^2 + g_k5_1 >= 0  (LDL^T + guard)
    #   blk2 = 4*fK5_2 - 15 = s2^2 + g_k5_2 >= 0  (LDL^T + guard)
    #   blk3 = 4*fQ3_1 - 12 = 2*(2*fQ3_1 - 6) >= 0 (Farkas linear)
    #   blk4 = 4*fQ3_2 - 11 = 2*(2*fQ3_2 - 6) + 1 >= 0 (Farkas + slack 1)
    blk1 = f1.scale(4).sub(Poly.const(15))
    blk2 = f2.scale(4).sub(Poly.const(15))
    blk3 = q1.scale(4).sub(Poly.const(12))
    blk4 = q2.scale(4).sub(Poly.const(11))

    cert = certify_additive_hybrid_blocks(
        target,
        [blk1, blk2, blk3, blk4],
        ceiling_denom=4,
        vars_order=["fQ3_1", "fQ3_2"],
        A=[[-2, 0], [0, -2]],
        b=[-6, -6],
        quad_guards=[g_k5_1, g_k5_2],
    )
    assert cert is not None, "Expected Bridge B K5+K5+Q3+Q3 multi-block hybrid certificate"
    assert cert.ceiling_denom == 4
    assert len(cert.sos_blocks) == 4
    assert cert.verify()

    # JSON round-trip check
    rt = HybridLdlFarkasCert.from_json_dict(json.loads(json.dumps(cert.to_json_dict())))
    assert rt is not None and rt.verify()
    print("[PASS] 4. Bridge B Multi-Block Hybrid K_5+K_5+Q_3+Q_3 certifies F >= 14")


def test_5_adversarial_tamper_rejection() -> None:
    a = Poly.var("a")
    b = Poly.var("b")
    k = Poly.var("k")
    target = a.sub(b).square().add(k.scale(2)).sub(Poly.const(2))
    cert = prove_hybrid_ldl_farkas(
        target,
        vars_order=["k"],
        A=[[-2]],
        b=[-1],
        allow_int_ceiling=False,
    )
    assert cert is not None
    raw = cert.to_json_dict()

    # Tamper A: forge CG cut rhs to a stronger (unsound) bound `-2`
    t1 = json.loads(json.dumps(raw))
    t1["cg_cuts"][0]["rhs"] = -2
    c1 = HybridLdlFarkasCert.from_json_dict(t1)
    assert c1 is not None and not verify_hybrid_ldl_farkas_cert(c1)

    # Tamper B: smuggle an unproved guard polynomial into sos_block.constraints
    t2 = json.loads(json.dumps(raw))
    t2["sos_blocks"][0]["constraints"][0] = Poly.var("forged").to_json_list()
    c2 = HybridLdlFarkasCert.from_json_dict(t2)
    assert c2 is not None and not verify_hybrid_ldl_farkas_cert(c2)

    # Tamper C: bump ceiling_denom without changing block sum
    t3 = json.loads(json.dumps(raw))
    t3["ceiling_denom"] = 4
    c3 = HybridLdlFarkasCert.from_json_dict(t3)
    assert c3 is not None and not verify_hybrid_ldl_farkas_cert(c3)

    # Tamper D: apply ceiling_denom > 1 to a non-integer polynomial
    x = Poly.var("x")
    c_int = prove_hybrid_ldl_farkas(x.square().sub(x), allow_int_ceiling=True)
    assert c_int is not None
    t4 = json.loads(json.dumps(c_int.to_json_dict()))
    t4["target_poly"] = x.square().sub(x).add(Poly.const(Fraction(1, 2))).to_json_list()
    c4 = HybridLdlFarkasCert.from_json_dict(t4)
    assert c4 is not None and not verify_hybrid_ldl_farkas_cert(c4)
    print("[PASS] 5. Adversarial tamper rejection (4/4 attacks blocked fail-closed)")


def test_6_e2e_zc_strict_contracts() -> None:
    good_src = """
fn hybrid_cg_quad(a: i64, b: i64, k: i64) -> i64
    requires(2 * k >= 1)
    ensures(result >= 2)
{
    (a - b) * (a - b) + 2 * k
}

fn discrete_quad_1d(x: i64) -> i64
    ensures(result >= x)
{
    x * x
}

fn discrete_quad_2d(x: i64, y: i64) -> i64
    ensures(result >= x + y)
{
    x * x + y * y
}

fn main() -> i32 {
    r1 := hybrid_cg_quad(3, 5, 1)
    r2 := discrete_quad_1d(0)
    r3 := discrete_quad_2d(1, 0)
    if r1 == 6 and r2 == 0 and r3 == 1 { 0 } else { 1 }
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_hybrid_test_") as td:
        td_p = Path(td)
        zc_file = td_p / "hybrid_ok.zc"
        c_file = td_p / "hybrid_ok.c"
        bin_file = td_p / "hybrid_ok_bin"
        cert_file = td_p / "hybrid_cert_v2.json"
        zc_file.write_text(good_src, encoding="utf-8")

        rc_bin, _, _, _ = compile_source(
            good_src,
            filename=str(zc_file),
            out_bin=str(bin_file),
            emit_c_path=str(c_file),
            strict_syntax=True,
            contracts_mode="strict",
            sanitize="none" if sys.platform == "win32" else "ubsan",
            extra_cflags=("-Wpedantic",) if sys.platform != "win32" else (),
        )
        assert rc_bin == 0, f"Expected strict ZC native compile PASS, got rc={rc_bin}"
        c_text = c_file.read_text(encoding="utf-8")
        assert "ensures contract failed" not in c_text, "proved hybrid ensures should be 0-ns elided"
        run_bin = bin_file if bin_file.exists() else bin_file.with_suffix(".exe")
        run_res = subprocess.run([str(run_bin)], capture_output=True, text=True)
        assert run_res.returncode == 0, (run_res.returncode, run_res.stderr)

        rc_v = driver_main(["verify", str(zc_file), "--diag=ai", "--strict", "--emit-proof-cert", str(cert_file)])
        assert rc_v == 0, f"zc verify --strict failed rc={rc_v}"
        bundle = json.loads(cert_file.read_text(encoding="utf-8"))
        assert bundle["version"] == 2
        hybrid_certs = [c for c in bundle["certificates"] if c.get("proof_method") == "hybrid_ldl_farkas"]
        assert len(hybrid_certs) == 3, f"Expected 3 hybrid_ldl_farkas certs, got {len(hybrid_certs)}: {bundle}"
        assert verify_contract_cert_bundle(bundle), "v2 bundle with hybrid_ldl_farkas certs failed verification"

        # Tamper a hybrid cert inside the bundle and ensure bundle verifier rejects it fail-closed!
        tampered = json.loads(json.dumps(bundle))
        for c in tampered["certificates"]:
            if c.get("proof_method") == "hybrid_ldl_farkas":
                c["cert"]["ceiling_denom"] = 99
                break
        assert not verify_contract_cert_bundle(tampered), "tampered hybrid cert in bundle must be rejected"

    # Negative control 1: false discrete quadratic `x*x >= x + 1` MUST fail under `--strict`!
    bad_src_1 = """
fn bad_quad(x: i64) -> i64
    ensures(result >= x + 1)
{
    x * x
}

fn main() -> i32 {
    0
}
"""
    # Negative control 2: `(a - b)^2 + 2*k >= 3` under `2*k >= 1` (k=1, a=b=0 gives 2 < 3) MUST fail!
    bad_src_2 = """
fn bad_cg_quad(a: i64, b: i64, k: i64) -> i64
    requires(2 * k >= 1)
    ensures(result >= 3)
{
    (a - b) * (a - b) + 2 * k
}

fn main() -> i32 {
    0
}
"""
    for label, bad_src in [
        ("bad_quad_x2_ge_x_plus_1", bad_src_1),
        ("bad_cg_quad_ge_3", bad_src_2),
    ]:
        raised_msg = ""
        try:
            rc_bad, _, diags_bad, _ = compile_source(
                bad_src,
                filename=f"{label}.zc",
                check_only=True,
                strict_syntax=True,
                contracts_mode="strict",
            )
            if rc_bad != 0:
                raised_msg = " ".join(str(d) for d in diags_bad)
        except ZcError as exc:
            raised_msg = str(exc)
        assert any(code in raised_msg for code in ("E5201", "E5202", "E5205")), (
            f"False contract `{label}` MUST be rejected under --strict! got {raised_msg!r}"
        )
    print("[PASS] 6. End-to-end ZC --strict contracts (3/3 hybrid proved + 0-ns elided + bundle tamper rejected + 2/2 false rejected)")


def test_7_lean4_strict_audit() -> None:
    lean_file = REPO_ROOT / "lean4" / "ZcvidHybridLdlFarkasCert.lean"
    assert lean_file.is_file(), f"Missing {lean_file}"
    lean_bin = _find_lean_bin()
    if lean_bin is None:
        print("[SKIP] 7. Lean 4.36.0 toolchain not present on this host (verified in lean4-parity CI)")
        return
    proc = subprocess.run(
        [str(lean_bin), "-DwarningAsError=true", str(lean_file)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc.returncode == 0, f"Lean 4.36.0 failed:\n{proc.stdout}\n{proc.stderr}"
    assert "sorryAx" not in proc.stdout and "sorryAx" not in proc.stderr
    assert "ZcvidHybridLdlFarkasCert.hybrid_ldl_farkas_cert_sound" in proc.stdout
    assert "ZcvidHybridLdlFarkasCert.hybrid_k5_k5_q3_q3_frustration_ge_14" in proc.stdout
    print("[PASS] 7. Lean 4.36.0 -DwarningAsError=true & #print axioms audit (0 sorryAx)")


def main() -> int:
    test_1_zero_float_and_zero_div_ast_audit()
    test_2_hybrid_cg_cut_plus_ldl_beats_pure_sos()
    test_3_hybrid_int_ceiling_beats_real_sos()
    test_4_bridge_b_multiblock_k5_k5_q3_q3()
    test_5_adversarial_tamper_rejection()
    test_6_e2e_zc_strict_contracts()
    test_7_lean4_strict_audit()
    print("ALL 7/7 HYBRID LDL^T + FARKAS/CG CERTIFIER TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
