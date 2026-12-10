#!/usr/bin/env python3
"""Comprehensive verification suite for ZC's Exact Rational LDL^T SOS Certificate Engine.

Covers:
  1. Strict zero-float & zero-`/` AST audit across `sos_cert.py`, `nonlinear_cert.py`, `contract_verifier.py`.
  2. Exact rational LDL^T matrix decomposition, reconstruction, and non-PSD rejection.
  3. Positive & negative SOS-LDL^T + Positivstellensatz synthesis, independent rational/int verification,
     JSON round-trip, and tamper rejection.
  4. End-to-end ZC quadratic `requires`/`ensures`/`invariant` proofs via `compile_source(..., contracts_mode="strict")`,
     v2 proof bundle verification (`verify_contract_cert_bundle`), and negative controls (`E5205`, unsigned wraparound).
  5. Lean 4.36.0 `-DwarningAsError=true` + `#print axioms` audit + live Python-to-Lean4 exported certificate compilation.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.contract_verifier import verify_contract_cert_bundle
from zclang.driver import compile_source, main as driver_main
from zclang.errors import ZcError
from zclang.nonlinear_cert import (
    certify_sos_psd_matrix,
)
from zclang.sos_cert import (
    Poly,
    SosLdlCertificate,
    certify_2d_index_sos,
    certify_sos_quadratic_nonneg,
    eval_ldl_poly,
    ldl_decompose,
    ldl_to_weighted_squares,
    prove_quadratic_nonneg,
    reconstruct_ldl_matrix,
    verify_int_scaled_cert,
    verify_sos_ldl_cert,
)


def _find_lean_bin() -> Path:
    cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if cand.exists():
        return cand
    cand_win = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if cand_win.exists():
        return cand_win
    raise FileNotFoundError(f"Lean 4.36.0 binary not found at {cand}")


# ============================================================================
# 1. Strict Zero-Float & Zero-Div AST Audit
# ============================================================================


def test_strict_zero_float_ast_audit() -> None:
    targets = (
        "zclang/sos_cert.py",
        "zclang/nonlinear_cert.py",
        "zclang/contract_verifier.py",
    )
    for rel in targets:
        path = REPO_ROOT / rel
        src = path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=rel)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal found in {rel}:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found in {rel}:{node.lineno}")
            if isinstance(node, ast.Div):
                raise AssertionError(f"true-division `/` operator found in {rel}:{node.lineno}")
    print("[PASS] 1. Strict zero-float & zero-Div AST audit (sos_cert, nonlinear_cert, contract_verifier)")


# ============================================================================
# 2. Exact Rational LDL^T Matrix Decomposition & Reconstruction
# ============================================================================


def test_ldl_decompose_exact_and_negative() -> None:
    # Strict PD with rational factors: [[2, -1], [-1, 1]] -> L=[[1,0],[-1/2,1]], D=[2, 1/2]
    Q_pd = [[2, -1], [-1, 1]]
    res = ldl_decompose(Q_pd)
    assert res is not None
    assert res.D == (Fraction(2, 1), Fraction(1, 2)), res.D
    assert res.L == ((Fraction(1, 1), Fraction(0, 1)), (Fraction(-1, 2), Fraction(1, 1))), res.L
    assert reconstruct_ldl_matrix(res.L, res.D) == (
        (Fraction(2, 1), Fraction(-1, 1)),
        (Fraction(-1, 1), Fraction(1, 1)),
    )

    # Rank-deficient PSD (zero pivot in column 0): [[0, 0], [0, 3]]
    Q_zp = [[0, 0], [0, 3]]
    res_zp = ldl_decompose(Q_zp)
    assert res_zp is not None and res_zp.D == (Fraction(0, 1), Fraction(3, 1))
    assert reconstruct_ldl_matrix(res_zp.L, res_zp.D) == (
        (Fraction(0, 1), Fraction(0, 1)),
        (Fraction(0, 1), Fraction(3, 1)),
    )

    # 3x3 rank-2 graph Laplacian PSD: [[1, -1, 0], [-1, 2, -1], [0, -1, 1]]
    Q_lap = [[1, -1, 0], [-1, 2, -1], [0, -1, 1]]
    ok_lap, ldl_lap, reason_lap = certify_sos_psd_matrix(Q_lap)
    assert ok_lap and ldl_lap is not None and reason_lap == "CERTIFIED"
    assert ldl_lap.D == (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    wsq = ldl_to_weighted_squares(ldl_lap.L, ldl_lap.D, ((("a", 1),), (("b", 1),), (("c", 1),)))
    assert len(wsq) == 2

    # 4x4 Hilbert-like PD rational matrix: Q[i,j] = 1/(i+j+1)
    Q_hilb = [[Fraction(1, i + j + 1) for j in range(4)] for i in range(4)]
    ok_h, ldl_h, _ = certify_sos_psd_matrix(Q_hilb)
    assert ok_h and ldl_h is not None
    assert all(d > 0 for d in ldl_h.D)

    # Negative controls: indefinite, negative diag, zero-pivot-nonzero-offdiag, asymmetric
    assert ldl_decompose([[1, 0], [0, -1]]) is None
    assert ldl_decompose([[-1, 0], [0, 1]]) is None
    assert ldl_decompose([[0, 1], [1, 1]]) is None  # zero pivot with nonzero off-diagonal!
    assert ldl_decompose([[1, 2], [2, 1]]) is None  # det = -3 < 0
    assert ldl_decompose([[1, 2], [0, 1]]) is None  # non-symmetric
    ok_bad, _, _ = certify_sos_psd_matrix([[1, 2], [2, 1]])
    assert not ok_bad
    print("[PASS] 2. Exact rational LDL^T decomposition, reconstruction, and non-PSD rejection")


# ============================================================================
# 3. Positive & Negative SOS Synthesis, Independent Verification & Tamper Checks
# ============================================================================


def test_sos_synthesis_verify_and_tamper() -> None:
    x, y, z = Poly.var("x"), Poly.var("y"), Poly.var("z")
    i, j, R, C = Poly.var("i"), Poly.var("j"), Poly.var("R"), Poly.var("C")
    d, n, m = Poly.var("d"), Poly.var("n"), Poly.var("m")
    one = Poly.const(1)

    # 3a. AM-GM: x^2 + y^2 - 2xy >= 0
    p_amgm = x.square().add(y.square()).sub(x.mul(y).scale(2))
    c_amgm = prove_quadratic_nonneg(p_amgm)
    assert c_amgm is not None and c_amgm.verify() and verify_int_scaled_cert(c_amgm.to_int_scaled())

    # 3b. Strict PD: 2x^2 - 2xy + y^2 >= 0
    p_spd = x.square().scale(2).sub(x.mul(y).scale(2)).add(y.square())
    c_spd = prove_quadratic_nonneg(p_spd)
    assert c_spd is not None and c_spd.verify() and verify_int_scaled_cert(c_spd.to_int_scaled())

    # 3c. Cyclic 3-var: x^2 + y^2 + z^2 - xy - yz - zx >= 0
    p_cyc = x.square().add(y.square()).add(z.square()).sub(x.mul(y)).sub(y.mul(z)).sub(z.mul(x))
    c_cyc = prove_quadratic_nonneg(p_cyc)
    assert c_cyc is not None and c_cyc.verify() and verify_int_scaled_cert(c_cyc.to_int_scaled())

    # 3d. 2D grid indexing: i * C + j < R * C
    r_2d = certify_2d_index_sos("i", "j", "R", "C")
    assert r_2d.certified and r_2d.certificate is not None
    assert len(r_2d.certificate.multipliers) == 4  # compact pruned certificate!

    # 3e. Hybrid SOS + linear guards: (2x - y)^2 + x >= 0 given x >= 0
    p_hyb = x.scale(2).sub(y).square().add(x)
    r_hyb = certify_sos_quadratic_nonneg(p_hyb, linear_guards=(x,))
    assert r_hyb.certified and r_hyb.certificate is not None

    # 3f. Scaled DSOS + Schmüdgen product: (2x - y)^2 + (x - 1)(y - 1) >= 0 given x >= 1, y >= 1
    p_sdsos = x.scale(2).sub(y).square().add(x.sub(one).mul(y.sub(one)))
    r_sdsos = certify_sos_quadratic_nonneg(p_sdsos, linear_guards=(x.sub(one), y.sub(one)))
    assert r_sdsos.certified and r_sdsos.certificate is not None

    # 3g. Loop variant d*d <= n: (d + 1)^2 <= n, d >= 0 => d^2 < n
    p_loop = n.sub(d.square()).sub(one)
    r_loop = certify_sos_quadratic_nonneg(
        p_loop,
        linear_guards=(d,),
        quad_guards=(n.sub(d.add(one).square()),),
    )
    assert r_loop.certified and r_loop.certificate is not None

    # 3h. Monotone quadratic guard: d^2 <= n <= m => d^2 <= m
    r_mono = certify_sos_quadratic_nonneg(
        m.sub(d.square()),
        linear_guards=(m.sub(n),),
        quad_guards=(n.sub(d.square()),),
    )
    assert r_mono.certified and r_mono.certificate is not None

    # 3i. JSON serialization round-trip
    for cert in (c_amgm, c_spd, c_cyc, r_2d.certificate, r_hyb.certificate, r_loop.certificate):
        jdict = cert.to_json_dict()
        rt = SosLdlCertificate.from_json_dict(json.loads(json.dumps(jdict)))
        assert rt is not None and rt.verify() and verify_int_scaled_cert(rt.to_int_scaled())

    # 3j. Tamper rejections on verify_sos_ldl_cert & verify_int_scaled_cert
    assert not verify_sos_ldl_cert(
        c_spd.target_poly,
        c_spd.monomials,
        c_spd.L,
        (Fraction(-1, 1), c_spd.D[1]),  # negative D[0]!
        c_spd.multipliers,
        c_spd.constraints,
    )
    assert not verify_sos_ldl_cert(
        c_spd.target_poly,
        c_spd.monomials,
        ((Fraction(1, 1), Fraction(1, 1)), (Fraction(-1, 2), Fraction(1, 1))),  # upper-tri nonzero!
        c_spd.D,
        c_spd.multipliers,
        c_spd.constraints,
    )
    assert not verify_sos_ldl_cert(
        c_spd.target_poly.sub(one),  # shifted target mismatch!
        c_spd.monomials,
        c_spd.L,
        c_spd.D,
        c_spd.multipliers,
        c_spd.constraints,
    )
    assert not verify_sos_ldl_cert(
        r_hyb.certificate.target_poly,
        r_hyb.certificate.monomials,
        r_hyb.certificate.L,
        r_hyb.certificate.D,
        (Fraction(-1, 1),),  # negative multiplier!
        r_hyb.certificate.constraints,
    )
    bad_scaled = dict(c_spd.to_int_scaled())
    bad_scaled["D_int"] = [-1, 1]
    assert not verify_int_scaled_cert(bad_scaled)

    # 3k. Negative non-SOS counterexamples MUST be rejected!
    assert prove_quadratic_nonneg(x.square().sub(x.scale(2))) is None  # x^2 - 2x < 0 at x=1
    assert prove_quadratic_nonneg(x.square().sub(y.square())) is None  # indefinite
    assert prove_quadratic_nonneg(x.mul(y)) is None  # indefinite
    assert prove_quadratic_nonneg(p_amgm.sub(one)) is None  # (x-y)^2 - 1 < 0 at x=y
    assert prove_quadratic_nonneg(x.mul(x).mul(x)) is None  # degree 3
    assert prove_quadratic_nonneg(
        R.mul(C).sub(i.mul(C)).sub(j).sub(one),
        linear_guards=(i, R.sub(i).sub(one), j),  # missing j < C!
    ) is None
    assert not certify_sos_quadratic_nonneg(x.square().sub(x.scale(2))).certified
    print("[PASS] 3. Positive/negative SOS synthesis, independent verification, JSON & tamper checks")


# ============================================================================
# 4. End-to-End ZC Quadratic Contracts (`--contracts=strict`, v2 Bundle & E5205)
# ============================================================================


def test_e2e_zc_quadratic_contracts_and_negative_controls() -> None:
    proved_src = """
fn am_gm_sq(x: i64, y: i64) -> i64
    ensures(result >= 0)
{
    x * x - 2 * x * y + y * y
}

fn strict_pd(x: i64, y: i64) -> i64
    ensures(result >= 0)
{
    2 * x * x - 2 * x * y + y * y
}

fn sq_plus_one(x: i64) -> i64
    ensures(result > 0)
{
    x * x + 1
}

fn grid_2d(i: i64, j: i64, rows: i64, cols: i64) -> i64
    requires(0 <= i and i < rows)
    requires(0 <= j and j < cols)
    ensures(0 <= result and result < rows * cols)
{
    off := i * cols + j
    off
}

fn consume_grid(i: i64, j: i64, rows: i64, cols: i64) -> i64
    requires(i * cols + j < rows * cols)
{
    i * cols + j
}

fn call_grid(i: i64, j: i64, rows: i64, cols: i64) -> i64
    requires(0 <= i and i < rows)
    requires(0 <= j and j < cols)
{
    consume_grid(i, j, rows, cols)
}

fn isqrt_loop(n: i64) -> i64
    requires(n >= 0)
    ensures(result * result <= n)
{
    d := 0
    while d < n and (d + 1) * (d + 1) <= n
        invariant(0 <= d)
        invariant(d * d <= n)
    {
        d += 1
    }
    d
}

fn bounded_u8_sq(x: u8) -> u8
    requires(x <= 15u8)
    ensures(result > 0u8)
{
    x * x + 1u8
}

fn main() -> i64 {
    r1 := am_gm_sq(7, 3)
    r2 := strict_pd(3, 5)
    r3 := sq_plus_one(-9)
    r4 := grid_2d(2, 3, 4, 5)
    r5 := call_grid(1, 2, 4, 5)
    r6 := isqrt_loop(20)
    r7 := bounded_u8_sq(10u8) as i64
    if r1 == 16 and r2 == 13 and r3 == 82 and r4 == 13 and r5 == 7 and r6 == 4 and r7 == 101 {
        0
    } else {
        1
    }
}
"""
    # 4a. Strict compile check (zero warnings, zero E5205!)
    rc, _, _, warns = compile_source(
        proved_src,
        filename="sos_e2e_ok.zc",
        check_only=True,
        contracts_mode="strict",
    )
    assert rc == 0 and not warns, (rc, warns)

    # 4b. Emit C11 + compile & execute with UBSan (skipped on win32/MinGW) + verify v2 proof certificate bundle!
    with tempfile.TemporaryDirectory(prefix="zc_sos_e2e_") as td:
        td_p = Path(td)
        exe_ext = ".exe" if sys.platform == "win32" else ""
        zc_file = td_p / "sos_ok.zc"
        c_file = td_p / "sos_ok.c"
        bin_file = td_p / f"sos_ok{exe_ext}"
        cert_file = td_p / "sos_cert_v2.json"
        zc_file.write_text(proved_src, encoding="utf-8")

        rc_bin, _, _, _ = compile_source(
            proved_src,
            filename=str(zc_file),
            out_bin=str(bin_file),
            emit_c_path=str(c_file),
            contracts_mode="strict",
            sanitize="none" if sys.platform == "win32" else "ubsan",
            extra_cflags=("-Wpedantic",) if sys.platform != "win32" else (),
        )
        assert rc_bin == 0
        c_text = c_file.read_text(encoding="utf-8")
        assert "ensures contract failed" not in c_text, "proved quadratic ensures should be 0-ns elided"
        run_bin = bin_file if bin_file.exists() else bin_file.with_suffix(".exe")
        run_res = subprocess.run([str(run_bin)], capture_output=True, text=True)
        assert run_res.returncode == 0, (run_res.returncode, run_res.stderr)

        rc_v = driver_main(["verify", str(zc_file), "--diag=ai", "--strict", "--emit-proof-cert", str(cert_file)])
        assert rc_v == 0, f"zc verify failed rc={rc_v}"
        bundle = json.loads(cert_file.read_text(encoding="utf-8"))
        assert bundle["version"] == 2
        sos_certs = [c for c in bundle["certificates"] if c.get("proof_method") == "sos_ldl"]
        assert len(sos_certs) >= 6, f"expected >= 6 SOS-LDL certs, got {len(sos_certs)}"
        assert verify_contract_cert_bundle(bundle), "v2 bundle with SOS-LDL certs failed verification"

        # Tamper one SOS cert inside the bundle and ensure verify_contract_cert_bundle rejects it!
        tampered = json.loads(json.dumps(bundle))
        for c in tampered["certificates"]:
            if c.get("proof_method") == "sos_ldl":
                c["cert"]["D"] = [[-1, 1] for _ in c["cert"]["D"]]
                break
        assert not verify_contract_cert_bundle(tampered), "tampered SOS cert in bundle must be rejected"

    # 4c. Negative controls MUST raise E5205 under contracts_mode="strict"!
    neg_cases = [
        ("non_sos_x2_minus_2x", "fn f(x: i64) -> i64 ensures(result >= 0) { x * x - 2 * x }"),
        ("indefinite_x2_minus_y2", "fn f(x: i64, y: i64) -> i64 ensures(result >= 0) { x * x - y * y }"),
        ("u8_wrap_unbounded", "fn f(x: u8) -> u8 ensures(result > 0u8) { x * x + 31u8 }"),
        ("u8_wrap_tight_x15", "fn f(x: u8) -> u8 requires(x <= 15u8) ensures(result > 0u8) { x * x + 31u8 }"),
        (
            "grid_missing_j_lt_cols",
            "fn f(i: i64, j: i64, rows: i64, cols: i64) -> i64 requires(0 <= i and i < rows and 0 <= j) ensures(result < rows * cols) { i * cols + j }",
        ),
        ("cubic_x3", "fn f(x: i64) -> i64 ensures(result >= 0) { x * x * x }"),
        (
            "while_entry_branch_leak_post_loop",
            """
fn exploit(c: bool, x: i64, w: i64) -> i64
    ensures(result + w * w >= 0)
{
    z := 0
    if c { z = x * x } else { z = -100 }
    i := 0
    while i < 1 invariant(i >= 0) { i += 1 }
    z
}
""",
        ),
        (
            "while_entry_branch_leak_in_loop_call",
            """
fn consume(v: i64, w: i64) -> i64
    requires(v + w * w >= 0)
{
    v
}
fn exploit_in_loop(c: bool, x: i64, w: i64) -> i64 {
    z := 0
    if c { z = x * x } else { z = -100 }
    i := 0
    while i < 1 invariant(i >= 0) {
        _ := consume(z, w)
        i += 1
    }
    0
}
""",
        ),
        (
            "while_entry_branch_leak_env_var_mutation",
            """
fn exploit_env_mut(c: bool, x: i64, w: i64) -> i64
    ensures(result + w * w >= 0)
{
    vx := x
    z := vx * vx
    if c { z = -100 } else { vx = 1 }
    i := 0
    while i < 1 invariant(i >= 0) { i += 1 }
    z
}
""",
        ),
    ]
    for name, src in neg_cases:
        try:
            compile_source(src, filename=f"{name}.zc", check_only=True, contracts_mode="strict")
            raise AssertionError(f"expected E5205 on negative control `{name}`")
        except ZcError as exc:
            assert exc.diagnostics[0].code in ("E5201", "E5202", "E5205"), (name, exc.diagnostics)
            if not name.startswith("while_entry_branch_leak"):
                assert exc.diagnostics[0].code == "E5205", (name, exc.diagnostics)

    print("[PASS] 4. E2E ZC quadratic contracts (--strict, UBSan 0-ns elision, v2 SOS bundle, E5205 negative controls)")


# ============================================================================
# 5. Lean 4.36.0 `-DwarningAsError=true`, `#print axioms`, & Exported Snippet
# ============================================================================


def test_lean4_sos_ldl_cert_and_axioms() -> None:
    lean_file = REPO_ROOT / "lean4" / "ZcvidSosLdlCert.lean"
    lean_src = lean_file.read_text(encoding="utf-8")

    # Static code check (strip Lean comments): zero `sorry` and zero `native_decide`
    code_no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.DOTALL)
    code_only = re.sub(r"--[^\n]*", "", code_no_block)
    assert not re.search(r"\bsorry\b", code_only), "forbidden `sorry` found in ZcvidSosLdlCert.lean"
    assert "native_decide" not in code_only, "forbidden `native_decide` found in ZcvidSosLdlCert.lean"

    try:
        lean_bin = _find_lean_bin()
    except FileNotFoundError:
        print(
            "[SKIP] 5. Lean 4.36.0 binary not installed on this runner "
            "(static hygiene passed; full Lean proof verified in lean4-parity job)"
        )
        return

    # Compile with `-DwarningAsError=true`
    res = subprocess.run(
        [str(lean_bin), "-DwarningAsError=true", str(lean_file)],
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"Lean compilation failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"

    # Verify via CI gate `scripts/zc_ci_verify.py::_verify_one_lean_file`
    from scripts.zc_ci_verify import _verify_one_lean_file

    ci_name, ci_ok, ci_sec, ci_ax_count, ci_detail = _verify_one_lean_file(lean_bin, lean_file)
    assert ci_ok and ci_ax_count == 29, (ci_name, ci_ok, ci_sec, ci_ax_count, ci_detail)

    # Verify `#print axioms` strictly within {propext, Classical.choice, Quot.sound}
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    theorems = [
        "ZcvidSosLdlCert.evalLdl_nonneg",
        "ZcvidSosLdlCert.evalQuadLdl_eq_evalLdl",
        "ZcvidSosLdlCert.evalQuadLdl_nonneg",
        "ZcvidSosLdlCert.evalLdlQ_nonneg",
        "ZcvidSosLdlCert.sos_plus_nonneg_guards_nonneg",
        "ZcvidSosLdlCert.checked_sos_cert_sound",
        "ZcvidSosLdlCert.schmudgen_prod_nonneg",
        "ZcvidSosLdlCert.schmudgen_prod_list_nonneg",
        "ZcvidSosLdlCert.zc_contract_2d_grid_bound",
        "ZcvidSosLdlCert.zc_contract_am_gm_quadratic",
        "ZcvidSosLdlCert.zc_contract_strict_pd",
        "ZcvidSosLdlCert.zc_contract_strict_pd_rat",
        "ZcvidSosLdlCert.zc_contract_sq_plus_one_pos",
        "ZcvidSosLdlCert.zc_contract_loop_variant_sq_step",
        "ZcvidSosLdlCert.zc_contract_loop_variant_sq_mono",
        "ZcvidSosLdlCert.zc_contract_cauchy_schwarz_2d",
        "ZcvidSosLdlCert.zc_contract_u8_bounded_sq_no_wrap",
    ]

    # Also test compiling a LIVE Python-exported Lean 4 certificate snippet!
    x, y = Poly.var("x"), Poly.var("y")
    cert_exp = prove_quadratic_nonneg(x.scale(2).sub(y).square().add(x), linear_guards=(x,))
    assert cert_exp is not None
    exported_snippet = cert_exp.to_lean4_snippet("zc_exported_hyb")

    combined = (
        lean_src
        + "\n\n"
        + exported_snippet
        + "\n\n"
        + "\n".join(f"#print axioms {t}" for t in theorems + ["zc_exported_hyb_sound"])
        + "\n"
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as tf:
        tf.write(combined)
        tmp_path = Path(tf.name)
    try:
        res_ax = subprocess.run(
            [str(lean_bin), "-DwarningAsError=true", str(tmp_path)],
            capture_output=True,
            text=True,
        )
        assert res_ax.returncode == 0, f"Lean axioms/export check failed:\n{res_ax.stdout}\n{res_ax.stderr}"
        for line in res_ax.stdout.splitlines():
            m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
            if m:
                ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
                bad = [a for a in ax_list if a not in allowed_axioms]
                assert not bad, f"disallowed axioms for {m.group(1)}: {bad}"
    finally:
        tmp_path.unlink(missing_ok=True)

    print(f"[PASS] 5. Lean 4.36.0 -DwarningAsError=true + #print axioms ({len(theorems)} theorems + live exported cert)")


def main() -> int:
    test_strict_zero_float_ast_audit()
    test_ldl_decompose_exact_and_negative()
    test_sos_synthesis_verify_and_tamper()
    test_e2e_zc_quadratic_contracts_and_negative_controls()
    test_lean4_sos_ldl_cert_and_axioms()
    print("\nALL SOS-LDL CERTIFICATE ENGINE & LEAN 4.36.0 TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
