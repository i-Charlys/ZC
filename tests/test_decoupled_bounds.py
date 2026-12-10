#!/usr/bin/env python3
"""Comprehensive verification suite for Decoupled Asymmetric Bounds & Multi-Branch Ranking.

Covers:
  1. Strict zero-float & zero-`ast.Div` AST audit on `aara_verifier.py` and `contract_verifier.py`.
  2. Direct exact-rational unit tests for `synthesize_decoupled_ranking_lp`,
     `verify_decoupled_ranking_cert`, and `synthesize_decoupled_potentials_lp`.
  3. E2E positive asymmetric multi-branch `while` loops proved terminating by AARA +
     compiled & executed under `-O3 -Wall -Wextra -Werror` AND UBSan (`-Wpedantic`).
  4. E2E positive decoupled upper+lower postconditions (`Phi_sup` + `Phi_inf`, no conserved
     equality!) proved under `--contracts=strict` + v2 proof bundle verification + `-O3`/UBSan.
  5. Strictly fail-closed negative controls:
     - 1 violating branch -> `E5001` (AARA) / `E5205` (contracts),
     - missing `else` / oscillating loop -> `E5001`,
     - unsigned wraparound -> `E5001` (AARA) / `E5205` (contracts),
     - false postcondition -> `E5205`,
     - entry-branch leak attempt -> `E5205`.
  6. Lean 4.36.0 Pure Core `lean4/ZcvidDecoupledBoundsCert.lean` verification:
     `-DwarningAsError=true`, 0 imports, 0 `sorry`, 0 `native_decide`,
     `scripts/zc_ci_verify.py::_verify_one_lean_file`, and 100% `#print axioms` audit.
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.aara_verifier import (
    DecoupledRankingCertificate,
    synthesize_decoupled_ranking_lp,
    verify_decoupled_ranking_cert,
)
from zclang.contract_verifier import (
    synthesize_decoupled_potentials_lp,
    verify_contract_cert_bundle,
)
from zclang.driver import compile_source, main as driver_main
from zclang.errors import ZcError


def _find_lean_bin() -> Path:
    cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if cand.exists():
        return cand
    cand_win = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if cand_win.exists():
        return cand_win
    raise FileNotFoundError(f"Lean 4.36.0 binary not found at {cand}")


def _find_cc() -> str:
    for cc in ("gcc", "clang", "cc"):
        found = shutil.which(cc)
        if found:
            return found
    raise RuntimeError("No C11 compiler (gcc/clang/cc) found in PATH")


def _compile_and_run_c11_o3_and_ubsan(
    c_src: str, tmp_dir: Path, stem: str
) -> Tuple[int, int]:
    """Compile generated C11 under BOTH `-O3 -Werror` and UBSan `-Wpedantic` and run both."""
    cc = _find_cc()
    c_path = tmp_dir / f"{stem}.c"
    c_path.write_text(c_src, encoding="utf-8")
    csrc_inc = str(REPO_ROOT / "csrc")

    bin_o3 = tmp_dir / f"{stem}_o3"
    cmd_o3 = [
        cc,
        "-std=c11",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-UNDEBUG",
        f"-I{csrc_inc}",
        str(c_path),
        "-o",
        str(bin_o3),
        "-lm",
    ]
    r_o3 = subprocess.run(cmd_o3, capture_output=True, text=True)
    assert r_o3.returncode == 0, f"-O3 compile failed:\n{r_o3.stderr}\n{r_o3.stdout}"
    run_o3 = subprocess.run([str(bin_o3)], capture_output=True, text=True)
    assert run_o3.returncode == 0, f"-O3 run failed (rc={run_o3.returncode}): {run_o3.stderr}"

    bin_ub = tmp_dir / f"{stem}_ubsan"
    cmd_ub = [
        cc,
        "-std=c11",
        "-O1",
        "-fsanitize=undefined",
        "-fno-sanitize-recover=all",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wpedantic",
        f"-I{csrc_inc}",
        str(c_path),
        "-o",
        str(bin_ub),
        "-lm",
    ]
    r_ub = subprocess.run(cmd_ub, capture_output=True, text=True)
    assert r_ub.returncode == 0, f"UBSan compile failed:\n{r_ub.stderr}\n{r_ub.stdout}"
    run_ub = subprocess.run([str(bin_ub)], capture_output=True, text=True)
    assert run_ub.returncode == 0, f"UBSan run failed (rc={run_ub.returncode}): {run_ub.stderr}"
    assert run_o3.stdout == run_ub.stdout, (run_o3.stdout, run_ub.stdout)
    return run_o3.returncode, run_ub.returncode


# ============================================================================
# 1. Strict Zero-Float & Zero-`ast.Div` AST Audit
# ============================================================================


def test_zero_float_and_zero_div_ast_audit() -> None:
    targets = (
        "zclang/aara_verifier.py",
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
    print("[PASS] 1. Strict zero-float & zero-Div AST audit (aara_verifier.py, contract_verifier.py)")


# ============================================================================
# 2. Direct Exact-Rational Synthesis & Certificate Tamper Unit Tests
# ============================================================================


def test_exact_lp_synthesizers_and_tamper() -> None:
    # 2a. Asymmetric ranking LP: (-1, +2) vs (+1, -4) under a >= 1, b >= 1 -> Phi = 3a + b
    G = [[1, 0], [0, 1]]
    g = [1, 1]
    eye2 = [[1, 0], [0, 1]]
    branches = [
        (eye2, [-1, 2], G, g),
        (eye2, [1, -4], G, g),
    ]
    cert = synthesize_decoupled_ranking_lp(["a", "b"], [(G, g)], branches)
    assert cert is not None
    assert cert.weights == (3, 1), cert
    assert cert.lower_bound == 4, cert
    assert cert.branch_deltas_max == (-1, -1), cert
    assert verify_decoupled_ranking_cert(cert, [(G, g)], branches)

    # Tampering with weight breaks independent integer verification!
    bad_cert = DecoupledRankingCertificate(
        var_names=cert.var_names,
        weights=(1, 1),
        lower_bound=cert.lower_bound,
        guard_mu_int=cert.guard_mu_int,
        branch_nu_int=cert.branch_nu_int,
        branch_deltas_max=cert.branch_deltas_max,
    )
    assert not verify_decoupled_ranking_cert(bad_cert, [(G, g)], branches)

    # Adding a single violating branch (0, 0) makes LP infeasible -> None!
    bad_branches = branches + [(eye2, [0, 0], G, g)]
    assert synthesize_decoupled_ranking_lp(["a", "b"], [(G, g)], bad_branches) is None

    # 2b. Decoupled one-sided potentials (NO conserved equality!):
    #     (-2, +1) vs (-1, +2) -> Phi_sup = (2, 1) and Phi_inf = (1, 2)
    pots_2d = synthesize_decoupled_potentials_lp([[-2, 1], [-1, 2]])
    assert ((2, 1), "sup") in pots_2d, pots_2d
    assert ((1, 2), "inf") in pots_2d, pots_2d

    # 2c. 3-variable token bucket (-2, 1, 0), (0, -1, 1), (-1, 0, 2) -> (2, 1, 1) sup & (1, 2, 2) inf
    pots_3d = synthesize_decoupled_potentials_lp([[-2, 1, 0], [0, -1, 1], [-1, 0, 2]])
    assert ((2, 1, 1), "sup") in pots_3d, pots_3d
    assert ((1, 2, 2), "inf") in pots_3d, pots_3d

    # 2d. Signed decoupled weights: (+1, +2) vs (+2, +1) -> (2, -1) inf & (1, -2) sup
    pots_signed = synthesize_decoupled_potentials_lp([[1, 2], [2, 1]])
    assert ((2, -1), "inf") in pots_signed, pots_signed
    assert ((1, -2), "sup") in pots_signed, pots_signed

    print("[PASS] 2. Exact rational ranking & decoupled potential cone unit tests + tamper rejection")


# ============================================================================
# 3. E2E Positive Asymmetric AARA Loops + `-O3` & UBSan Execution
# ============================================================================


def test_e2e_aara_decoupled_ranking_o3_and_ubsan() -> None:
    src = """
fn asym_dual(n: i64) -> i64 {
    a := n
    b := n
    steps := 0
    while a > 0 && b > 0 {
        if a > b {
            a -= 1
            b += 2
        } else {
            a += 1
            b -= 4
        }
        steps += 1
    }
    steps
}

fn dual_stride(n: i64) -> i64 {
    a := n
    b := n
    steps := 0
    while a > 0 && b > 0 {
        if a >= b {
            a -= 2
            b += 1
        } else {
            a += 1
            b -= 3
        }
        steps += 1
    }
    steps
}

fn guarded_u16_dual(n: u16) -> u16 {
    a := n
    b := n
    steps := 0u16
    while a >= 2u16 && a <= 1000u16 && b >= 3u16 && b <= 1000u16 {
        if a >= b {
            a -= 2u16
            b += 1u16
        } else {
            a += 1u16
            b -= 3u16
        }
        steps = steps +% 1u16
    }
    steps
}

fn main() -> i64 {
    s1 := asym_dual(20)
    s2 := dual_stride(20)
    s3 := guarded_u16_dual(20u16)
    // Verify bounded termination and exact deterministic step counts
    if s1 <= 0 || s1 > 80 { return 1 }
    if s2 <= 0 || s2 > 40 { return 2 }
    if s3 == 0u16 || s3 > 40u16 { return 3 }
    0
}
"""
    rc, c_out, analysis, _ = compile_source(
        src, filename="aara_decoupled_pos.zc", check_only=False, dump_analysis=True
    )
    assert rc == 0 and c_out is not None and analysis is not None
    aara_fns = analysis["aara"]["functions"]

    r1 = aara_fns["asym_dual"].get("decoupled_rankings", [])
    assert len(r1) == 1 and r1[0]["weights"] == [3, 1, 0] and r1[0]["lower_bound"] == 4, r1

    r2 = aara_fns["dual_stride"].get("decoupled_rankings", [])
    assert len(r2) == 1 and all(d <= -1 for d in r2[0]["branch_deltas_max"]), r2

    r3 = aara_fns["guarded_u16_dual"].get("decoupled_rankings", [])
    assert len(r3) == 1 and all(d <= -1 for d in r3[0]["branch_deltas_max"]), r3

    with tempfile.TemporaryDirectory(prefix="zc_decoupled_aara_") as td:
        _compile_and_run_c11_o3_and_ubsan(c_out, Path(td), "aara_decoupled_pos")

    print("[PASS] 3. E2E AARA multi-branch decoupled ranking (i64 + guarded u16) + -O3 & UBSan execution")


# ============================================================================
# 4. E2E Positive Decoupled Upper+Lower Postconditions (`--contracts=strict`)
# ============================================================================


def test_e2e_decoupled_contracts_strict_bundle_and_ubsan() -> None:
    src = """
fn trade_tokens(n: i64) -> i64
    requires(n >= 0 && n <= 100000)
    ensures(result <= 2 * n && 2 * result >= n)
{
    a := n
    b := 0
    while a > 0 {
        if a >= 2 {
            a -= 2
            b += 1
        } else {
            a -= 1
            b += 2
        }
    }
    b
}

fn trade_tokens_annotated(n: i64) -> i64
    requires(n >= 0 && n <= 100000)
    ensures(result <= 2 * n && 2 * result >= n)
{
    a := n
    b := 0
    while a > 0
        invariant(a >= 0)
        decreases(a)
    {
        if a >= 2 {
            a -= 2
            b += 1
        } else {
            a -= 1
            b += 2
        }
    }
    b
}

fn bucket3(n: i64, mode: i64) -> i64
    requires(n >= 0 && n <= 10000)
    ensures(result <= 2 * n && 2 * result >= n)
{
    a := n
    b := 0
    c := 0
    while a > 0 && b >= 0 {
        if a >= 2 && mode == 0 {
            a -= 2
            b += 1
        } else if b >= 1 && mode == 1 {
            b -= 1
            c += 1
        } else {
            a -= 1
            c += 2
        }
    }
    b + c
}

fn asym_credit_debit(n: i64) -> i64
    requires(n >= 0 && n <= 10000)
    ensures(result >= 0 && result <= 2 * n)
{
    a := n
    b := 0
    while a > 0 {
        if a >= 2 {
            a -= 2
            b += 1
        } else {
            a -= 1
            b += 1
        }
    }
    b
}

fn main() -> i64 {
    t1 := trade_tokens(11)
    t2 := trade_tokens_annotated(11)
    b0 := bucket3(11, 0)
    b1 := bucket3(11, 1)
    b2 := bucket3(11, 2)
    cd := asym_credit_debit(11)
    if t1 != t2 { return 1 }
    if t1 > 22 || 2 * t1 < 11 { return 2 }
    if b0 > 22 || 2 * b0 < 11 { return 3 }
    if b1 > 22 || 2 * b1 < 11 { return 4 }
    if b2 > 22 || 2 * b2 < 11 { return 5 }
    if cd < 0 || cd > 22 { return 6 }
    0
}
"""
    rc, c_out, analysis, _ = compile_source(
        src,
        filename="decoupled_contracts_ok.zc",
        check_only=False,
        contracts_mode="strict",
        dump_analysis=True,
    )
    assert rc == 0 and c_out is not None and analysis is not None

    # Verify decoupled upper+lower potentials were synthesized for trade_tokens and bucket3
    c_invs = analysis["contracts"].get("decoupled_invariants", [])
    trade_dirs = {
        (tuple(d["weights"]), d["direction"])
        for d in c_invs
        if d["fn"] == "trade_tokens" and d["vars"] == ["a", "b"]
    }
    assert ((2, 1), "sup") in trade_dirs and ((1, 2), "inf") in trade_dirs, trade_dirs

    b3_dirs = {
        (tuple(d["weights"]), d["direction"])
        for d in c_invs
        if d["fn"] == "bucket3" and d["vars"] == ["a", "b", "c"]
    }
    assert ((2, 1, 1), "sup") in b3_dirs and ((1, 2, 2), "inf") in b3_dirs, b3_dirs

    # Verify AARA also proved bucket3 terminates via decoupled multi-branch ranking!
    b3_rank = analysis["aara"]["functions"]["bucket3"].get("decoupled_rankings", [])
    assert len(b3_rank) == 1 and all(d <= -1 for d in b3_rank[0]["branch_deltas_max"]), b3_rank

    # Verify v2 proof certificate bundle via `zc verify --emit-proof-cert`
    with tempfile.TemporaryDirectory(prefix="zc_decoupled_cert_") as td:
        td_path = Path(td)
        zc_file = td_path / "decoupled_contracts_ok.zc"
        cert_file = td_path / "bundle.json"
        zc_file.write_text(src, encoding="utf-8")
        v_rc = driver_main(
            ["verify", str(zc_file), "--strict", "--emit-proof-cert", str(cert_file)]
        )
        assert v_rc == 0, f"zc verify failed with rc={v_rc}"
        bundle = json.loads(cert_file.read_text(encoding="utf-8"))
        assert verify_contract_cert_bundle(bundle), "v2 proof certificate bundle failed verification!"

        # Compile & execute emitted C11 with -O3 and UBSan (0-ns contract elision!)
        _compile_and_run_c11_o3_and_ubsan(c_out, td_path, "decoupled_contracts_ok")

    print("[PASS] 4. E2E decoupled upper+lower contracts (--contracts=strict, v2 cert bundle, -O3 & UBSan)")


# ============================================================================
# 5. Strictly Fail-Closed Negative Controls (`E5001` & `E5205`)
# ============================================================================


def test_negative_controls_fail_closed() -> None:
    # 5a. AARA negative controls -> MUST reject with E5001
    aara_neg = [
        (
            "aara_one_violating_branch",
            """
fn bad_branch(n: i64, c1: bool, c2: bool) -> i64 {
    a := n
    b := n
    while a > 0 && b > 0 {
        if c1 {
            a -= 2
            b += 1
        } else if c2 {
            a += 1
            b -= 3
        } else {
            a += 1
            b += 0
        }
    }
    a + b
}
""",
        ),
        (
            "aara_oscillating_infinite",
            """
fn osc_inf(n: i64, flag: bool) -> i64 {
    a := n
    b := n
    while a > 0 && b > 0 {
        if flag {
            a -= 2
            b += 1
        } else {
            a += 2
            b -= 1
        }
    }
    a
}
""",
        ),
        (
            "aara_missing_else",
            """
fn missing_else(n: i64, flag: bool) -> i64 {
    a := n
    b := n
    while a > 0 && b > 0 {
        if flag {
            a -= 2
            b += 1
        }
    }
    a
}
""",
        ),
        (
            "aara_u8_wraparound",
            """
fn u8_wrap(n: u8, flag: bool) -> u8 {
    a := n
    b := n
    while a > 0u8 && b > 0u8 {
        if flag {
            a -= 2u8
            b += 1u8
        } else {
            a += 1u8
            b -= 3u8
        }
    }
    a
}
""",
        ),
    ]
    for name, src in aara_neg:
        try:
            compile_source(src, filename=f"{name}.zc", check_only=True)
            raise AssertionError(f"expected E5001 on AARA negative control `{name}`")
        except ZcError as exc:
            assert any(d.code == "E5001" for d in exc.diagnostics), (name, exc.diagnostics)

    # 5b. Contract negative controls under `--contracts=strict` -> MUST reject with E5205
    contract_neg = [
        (
            "contract_violating_branch_breaks_sup",
            """
fn bad_sup_branch(n: i64, flag: bool) -> i64
    requires(n >= 0 && n <= 100000)
    ensures(result <= 2 * n)
{
    a := n
    b := 0
    while a > 0 {
        if a >= 2 && flag {
            a -= 2
            b += 1
        } else {
            a -= 1
            b += 3
        }
    }
    b
}
""",
        ),
        (
            "contract_u8_wraparound",
            """
fn u8_trade_wrap(n: u8) -> u8
    requires(n <= 200u8)
    ensures(result >= n)
{
    a := n
    b := 0u8
    while a > 0u8 {
        if a >= 2u8 {
            a -= 2u8
            b += 1u8
        } else {
            a -= 1u8
            b += 2u8
        }
    }
    b
}
""",
        ),
        (
            "contract_false_upper_postcondition",
            """
fn false_upper(n: i64) -> i64
    requires(n >= 0 && n <= 100000)
    ensures(result <= n)
{
    a := n
    b := 0
    while a > 0 {
        if a >= 2 {
            a -= 2
            b += 1
        } else {
            a -= 1
            b += 2
        }
    }
    b
}
""",
        ),
        (
            "contract_false_lower_postcondition",
            """
fn false_lower(n: i64) -> i64
    requires(n >= 0 && n <= 100000)
    ensures(result >= n)
{
    a := n
    b := 0
    while a > 0 {
        if a >= 2 {
            a -= 2
            b += 1
        } else {
            a -= 1
            b += 2
        }
    }
    b
}
""",
        ),
        (
            "contract_entry_branch_leak_guard",
            """
fn entry_leak(n: i64, c: bool) -> i64
    requires(n >= 0 && n <= 100000)
    ensures(result <= 2 * n)
{
    a := n
    if c {
        a = n + 50
    }
    b := 0
    while a > 0 {
        if a >= 2 {
            a -= 2
            b += 1
        } else {
            a -= 1
            b += 2
        }
    }
    b
}
""",
        ),
    ]
    for name, src in contract_neg:
        try:
            compile_source(src, filename=f"{name}.zc", check_only=True, contracts_mode="strict")
            raise AssertionError(f"expected E5205 on contract negative control `{name}`")
        except ZcError as exc:
            assert any(d.code == "E5205" for d in exc.diagnostics), (name, exc.diagnostics)

    print("[PASS] 5. Fail-closed negative controls (4 AARA E5001 + 5 contract E5205 cases)")


# ============================================================================
# 6. Lean 4.36.0 Pure Core Proof & 100% `#print axioms` Audit
# ============================================================================


def test_lean4_decoupled_bounds_cert_and_axioms() -> None:
    lean_bin = _find_lean_bin()
    lean_file = REPO_ROOT / "lean4" / "ZcvidDecoupledBoundsCert.lean"
    lean_src = lean_file.read_text(encoding="utf-8")

    # Strip Lean comments and verify 0 imports, 0 `sorry`, 0 `native_decide`
    code_no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.DOTALL)
    code_only = re.sub(r"--[^\n]*", "", code_no_block)
    assert not re.search(r"^\s*import\b", code_only, flags=re.MULTILINE), "forbidden `import` in Pure Core file"
    assert not re.search(r"\b(sorry|sorryAx)\b", code_only), "forbidden `sorry` in ZcvidDecoupledBoundsCert.lean"
    assert "native_decide" not in code_only, "forbidden `native_decide` in ZcvidDecoupledBoundsCert.lean"

    # Compile directly with `-DwarningAsError=true`
    res = subprocess.run(
        [str(lean_bin), "-DwarningAsError=true", str(lean_file)],
        capture_output=True,
        text=True,
    )
    assert res.returncode == 0, f"Lean compilation failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"

    # Verify via CI gate `scripts/zc_ci_verify.py::_verify_one_lean_file`
    from scripts.zc_ci_verify import _verify_one_lean_file

    ci_name, ci_ok, ci_sec, ci_ax_count, ci_detail = _verify_one_lean_file(str(lean_bin), lean_file)
    assert ci_ok and ci_ax_count >= 18, (ci_name, ci_ok, ci_sec, ci_ax_count, ci_detail)

    # Verify EVERY public theorem in the file is audited by `#print axioms` strictly within allowed axioms
    expected_theorems = [
        "ZcvidDecoupledBoundsCert.dot_scaleVec_left",
        "ZcvidDecoupledBoundsCert.dot_addVec_left",
        "ZcvidDecoupledBoundsCert.dot_addVec_right",
        "ZcvidDecoupledBoundsCert.dot_combineGe_ge",
        "ZcvidDecoupledBoundsCert.phi_sup_nonincreasing_trace",
        "ZcvidDecoupledBoundsCert.phi_inf_nondecreasing_trace",
        "ZcvidDecoupledBoundsCert.decoupled_pair_bounds_trace",
        "ZcvidDecoupledBoundsCert.decoupled_guarded_exit_bounds",
        "ZcvidDecoupledBoundsCert.decoupled_guarded_trace_inv",
        "ZcvidDecoupledBoundsCert.decoupled_strict_slack_beats_conserved",
        "ZcvidDecoupledBoundsCert.asymmetric_ranking_step_bound",
        "ZcvidDecoupledBoundsCert.asymmetric_ranking_terminates_bounded",
        "ZcvidDecoupledBoundsCert.asymmetric_ranking_acc",
        "ZcvidDecoupledBoundsCert.farkas_weighted_ranking_sound",
        "ZcvidDecoupledBoundsCert.single_bad_branch_breaks_termination",
        "ZcvidDecoupledBoundsCert.unsigned_wrap_breaks_ranking",
        "ZcvidDecoupledBoundsCert.zc_dual_counter_3a_b_cert",
        "ZcvidDecoupledBoundsCert.zc_trade_tokens_decoupled_bounds",
        "ZcvidDecoupledBoundsCert.zc_bucket3_no_conserved_linear",
        "ZcvidDecoupledBoundsCert.zc_bucket3_decoupled_bounds",
        "ZcvidDecoupledBoundsCert.zc_bucket3_ranking_terminates",
    ]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    combined_out = res.stdout

    # Parse both single-line and multi-line `#print axioms` records
    found_theorems = set()
    for m in re.finditer(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", combined_out, flags=re.DOTALL
    ):
        tname = m.group(1)
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        bad = [a for a in ax_list if a not in allowed_axioms]
        assert not bad, f"disallowed axioms for {tname}: {bad}"
        found_theorems.add(tname)
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", combined_out):
        found_theorems.add(m.group(1))

    missing = [t for t in expected_theorems if t not in found_theorems]
    assert not missing, f"missing #print axioms checks: {missing}"
    assert len(found_theorems) == len(expected_theorems) == 21, (len(found_theorems), found_theorems)

    print(
        f"[PASS] 6. Lean 4.36.0 -DwarningAsError=true + _verify_one_lean_file + 100% #print axioms "
        f"({len(expected_theorems)} theorems, {ci_sec:.2f}s)"
    )


def main() -> int:
    test_zero_float_and_zero_div_ast_audit()
    test_exact_lp_synthesizers_and_tamper()
    test_e2e_aara_decoupled_ranking_o3_and_ubsan()
    test_e2e_decoupled_contracts_strict_bundle_and_ubsan()
    test_negative_controls_fail_closed()
    test_lean4_decoupled_bounds_cert_and_axioms()
    print("\nALL DECOUPLED ASYMMETRIC BOUNDS & MULTI-BRANCH RANKING TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
