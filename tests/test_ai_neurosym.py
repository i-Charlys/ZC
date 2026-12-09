#!/usr/bin/env python3
"""Comprehensive tests for AI Revolution #1:
  - Neuro-Symbolic Typed Holes (`_?`, `hole("name")`, `synth()`, `synth("hint")`)
  - Exact Farkas LP Variable Bounds & Hole Inspection (`zc holes`)
  - Exact Farkas CEGIS Program Synthesis (`zc synth [--apply] [--dry-run]`)
  - End-to-End C11 `-O3 -Wall -Wextra -Werror` + UBSan compilation & execution of 6 real systems functions
  - Honest Unsatisfiable Spec Rejection (`E2091`, `UNSAT_FARKAS`)
  - Single-Call Sub-50ms Coding-Agent Oracle (`zc agent-loop --diag=ai`)
  - Formatter idempotence (`zc fmt --check`) & Zero-Float AST audit on `zclang/neurosym.py`
"""

from __future__ import annotations

import ast as py_ast
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.ast import HoleExpr, TryExpr, WildcardPat
from zclang.diag_explain import get_explanation
from zclang.diag_fix import apply_text_edits
from zclang.driver import compile_source, main as driver_main
from zclang.errors import EXIT_OK, EXIT_TYPE, TextEdit
from zclang.formatter import format_source
from zclang.neurosym import (
    inspect_holes,
    run_agent_loop,
    synthesize_hole,
    synthesize_source,
)
from zclang.parser import parse_source
from zclang.typecheck import inspect_program_holes


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = driver_main(argv, prog="zc")
    return rc, out_buf.getvalue(), err_buf.getvalue()


def _compile_and_run(src: str, *, sanitize: str = "none") -> tuple[int, str]:
    with tempfile.TemporaryDirectory(prefix="zc_neurosym_") as td:
        out_bin = str(Path(td) / "prog")
        c_path = str(Path(td) / "prog.c")
        rc, _, _, _ = compile_source(
            src,
            filename=str(Path(td) / "prog.zc"),
            out_bin=out_bin,
            emit_c_path=c_path,
            opt="O3",
            sanitize=sanitize,
            contracts_mode="strict",
        )
        assert rc == EXIT_OK, f"compile failed with rc={rc}"
        proc = subprocess.run([out_bin], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        return proc.returncode, proc.stdout


# ---------------------------------------------------------------------------
# 1. Parser: `_?`, `hole()`, `synth()`, while keeping `_` wildcard & `x?` intact
# ---------------------------------------------------------------------------


def test_parse_holes_and_preserve_wildcard_and_try() -> None:
    src = """
fn try_helper(x: i64 ! i64) -> i64 ! i64 {
    v := x?
    return Ok(v + 1)
}

fn switch_helper(k: i64) -> i64 {
    return switch k {
        0 => 10,
        _ => _?,
    }
}

fn hole_forms(a: i64) -> i64 {
    x: i64 := hole("first")
    y: i64 := hole()
    z: i64 := synth("hint")
    return synth()
}
"""
    prog = parse_source(src, filename="parse_holes.zc")
    holes: list[HoleExpr] = []
    tries: list[TryExpr] = []
    wilds: list[WildcardPat] = []

    def _walk(node: object) -> None:
        if isinstance(node, HoleExpr):
            holes.append(node)
        elif isinstance(node, TryExpr):
            tries.append(node)
        elif isinstance(node, WildcardPat):
            wilds.append(node)
        if hasattr(node, "__dataclass_fields__"):
            for fname in node.__dataclass_fields__:
                val = getattr(node, fname)
                if isinstance(val, tuple):
                    for item in val:
                        _walk(item)
                else:
                    _walk(val)

    _walk(prog)
    assert len(tries) == 1, f"expected 1 TryExpr (`x?`), got {len(tries)}"
    assert len(wilds) == 1, f"expected 1 WildcardPat (`_ =>`), got {len(wilds)}"
    assert len(holes) == 5, f"expected 5 HoleExpr nodes, got {len(holes)}"
    assert [(h.name, h.is_synth) for h in holes] == [
        (None, False),
        ("first", False),
        (None, False),
        ("hint", True),
        (None, True),
    ]
    print("[PASS] Parser handles `_?`, `hole()`, `synth()` without breaking `_` wildcard or `expr?`")


# ---------------------------------------------------------------------------
# 2. `zc holes --diag=ai`: Expected Types, Exact Farkas Bounds, Obligations, Zero Cascading Noise
# ---------------------------------------------------------------------------


def test_zc_holes_cli_and_farkas_bounds() -> None:
    src = """
fn bounded_holes(head: i64, cap: i64, byte_v: u8) -> i64
    requires(cap > 0 and cap <= 64 and 0 <= head and head < cap)
    ensures(0 <= result and result < cap)
{
    a: i64 := _?
    if head >= 10 {
        b: i64 := hole("in_then")
    } else {
        c: u8 := hole("in_else")
    }
    for i in 0..16 {
        d: i64 := _?
    }
    return synth("wrap")
}
"""
    # Check non-fatal multi-hole collection with ZERO cascading E2001 errors!
    prog = parse_source(src, filename="holes_demo.zc")
    raw_holes, diags, _ = inspect_program_holes(prog)
    assert len(raw_holes) == 5, f"expected 5 holes, got {len(raw_holes)}"
    err_codes = [d.code for d in diags if d.is_error()]
    assert err_codes == ["E2090"] * 5, f"expected strictly 5 E2090 with zero cascading noise, got {err_codes}"

    with tempfile.TemporaryDirectory(prefix="zc_holes_") as td:
        p = Path(td) / "holes_demo.zc"
        p.write_text(src, encoding="utf-8")
        rc, stdout, stderr = _run_cli(["holes", str(p), "--diag=ai"])
        assert rc == EXIT_OK, f"zc holes failed: rc={rc}, stderr={stderr}"
        data = json.loads(stdout)
        assert data["hole_count"] == 5
        assert data["elapsed_ms"] < 200  # typically < 10 ms

        h0 = data["holes"][0]
        assert h0["expected_type"] == "i64"
        assert h0["enclosing_fn"] == "bounded_holes"
        assert len(h0["obligations"]) == 1
        assert len(h0["candidates"]) >= 1

        scope0 = {b["name"]: b for b in h0["in_scope"]}
        assert scope0["cap"]["bounds"] == {"min": 1, "max": 64}, scope0["cap"]
        assert scope0["head"]["bounds"] == {"min": 0, "max": 63}, scope0["head"]
        assert scope0["byte_v"]["bounds"] == {"min": 0, "max": 255}, scope0["byte_v"]

        # Hole 1 inside `if head >= 10`: head in [10, 63]
        h1 = data["holes"][1]
        assert h1["name"] == "in_then"
        scope1 = {b["name"]: b for b in h1["in_scope"]}
        assert scope1["head"]["bounds"] == {"min": 10, "max": 63}, scope1["head"]

        # Hole 2 inside `else`: head in [0, 9], expected type u8
        h2 = data["holes"][2]
        assert h2["name"] == "in_else"
        assert h2["expected_type"] == "u8"
        scope2 = {b["name"]: b for b in h2["in_scope"]}
        assert scope2["head"]["bounds"] == {"min": 0, "max": 9}, scope2["head"]

        # Hole 3 inside `for i in 0..16`: i in [0, 15]
        h3 = data["holes"][3]
        scope3 = {b["name"]: b for b in h3["in_scope"]}
        assert scope3["i"]["bounds"] == {"min": 0, "max": 15}, scope3["i"]

        # Hole 4 is `synth("wrap")`
        h4 = data["holes"][4]
        assert h4["is_synth"] is True
        assert h4["name"] == "wrap"
        assert h4["expected_type"] == "i64"

    # In-process timing check (< 50 ms locally, < 200 ms on loaded CI VMs)
    rep = inspect_holes(src, "holes_demo.zc")
    inspect_budget_ms = 200 if os.environ.get("CI") else 50
    assert rep.elapsed_ms < inspect_budget_ms, (
        f"inspect_holes took {rep.elapsed_ms} ms (expected < {inspect_budget_ms} ms)"
    )
    print(f"[PASS] zc holes --diag=ai (5 holes, exact Farkas bounds, 0 cascading noise, {rep.elapsed_ms} ms)")


# ---------------------------------------------------------------------------
# 3. `zc synth --apply` E2E: Synthesize, Prove (PROVED_FARKAS), Compile (-O3 -Werror + UBSan) & Run 6 Systems Functions
# ---------------------------------------------------------------------------


def test_zc_synth_six_systems_functions_e2e() -> None:
    src = """fn ring_advance(head: i64, cap: i64) -> i64
    requires(cap > 0 and 0 <= head and head < cap)
    ensures(0 <= result and result < cap)
    ensures(head + 1 != cap or result == 0)
    ensures(head + 1 == cap or result == head + 1)
=> synth()

fn safe_sub_sat(a: i64, b: i64) -> i64
    requires(a >= 0 and b >= 0)
    ensures(result >= 0)
    ensures((a >= b and result == a - b) or (a < b and result == 0))
=> synth()

fn clamp_i64(x: i64, lo: i64, hi: i64) -> i64
    requires(lo <= hi)
    ensures(lo <= result and result <= hi)
    ensures(x >= lo or result == lo)
    ensures(x <= hi or result == hi)
    ensures(x < lo or x > hi or result == x)
=> synth()

fn min_i64(a: i64, b: i64) -> i64
    ensures(result <= a and result <= b)
    ensures(result == a or result == b)
=> synth()

fn max_i64(a: i64, b: i64) -> i64
    ensures(result >= a and result >= b)
    ensures(result == a or result == b)
=> synth()

fn abs_diff(a: i64, b: i64) -> i64
    ensures(result >= 0)
    ensures((a >= b and result == a - b) or (a < b and result == b - a))
=> synth()

fn main() -> i32 {
    if ring_advance(0, 4) != 1 => return 1i32
    if ring_advance(3, 4) != 0 => return 2i32
    if ring_advance(0, 1) != 0 => return 3i32
    if safe_sub_sat(10, 3) != 7 => return 4i32
    if safe_sub_sat(3, 10) != 0 => return 5i32
    if safe_sub_sat(5, 5) != 0 => return 6i32
    if clamp_i64(-5, 0, 10) != 0 => return 7i32
    if clamp_i64(25, 0, 10) != 10 => return 8i32
    if clamp_i64(7, 0, 10) != 7 => return 9i32
    if min_i64(12, -3) != -3 => return 10i32
    if min_i64(-8, 4) != -8 => return 11i32
    if max_i64(12, -3) != 12 => return 12i32
    if max_i64(-8, 4) != 4 => return 13i32
    if abs_diff(10, 3) != 7 => return 14i32
    if abs_diff(3, 10) != 7 => return 15i32
    if abs_diff(-4, 6) != 10 => return 16i32
    return 0i32
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_synth_e2e_") as td:
        p = Path(td) / "systems6.zc"
        p.write_text(src, encoding="utf-8")

        # 3a. Dry-run must NOT modify the file
        rc_dry, out_dry, err_dry = _run_cli(["synth", str(p), "--dry-run", "--diag=ai"])
        assert rc_dry == EXIT_OK, f"dry-run failed: rc={rc_dry}, err={err_dry}"
        dry_data = json.loads(out_dry)
        assert dry_data["applied"] is False
        assert dry_data["dry_run"] is True
        assert p.read_text(encoding="utf-8") == src, "--dry-run modified file on disk!"

        # 3b. Apply verified synthesis patches directly to file
        rc_app, out_app, err_app = _run_cli(["synth", str(p), "--apply", "--diag=ai"])
        assert rc_app == EXIT_OK, f"synth --apply failed: rc={rc_app}, err={err_app}"
        app_data = json.loads(out_app)
        assert app_data["status"] == "synthesized"
        assert app_data["applied"] is True
        sols = app_data["solutions"]
        assert len(sols) == 6
        for sol in sols:
            assert sol["verified"] is True, f"not verified: {sol}"
            assert sol["proof_kind"] == "PROVED_FARKAS", f"unexpected proof_kind: {sol}"
            assert sol["cegis_iters"] >= 1
            assert sol["counterexamples_pruned"] >= 1, f"expected CEGIS pruning: {sol}"

        patched_src = p.read_text(encoding="utf-8")
        assert "synth()" not in patched_src

        # 3c. Verify the patched file with `zc verify --strict --diag=ai`
        rc_ver, out_ver, err_ver = _run_cli(["verify", str(p), "--strict", "--diag=ai"])
        assert rc_ver == EXIT_OK, f"zc verify --strict failed: rc={rc_ver}, err={err_ver}"
        ver_data = json.loads(out_ver)
        assert ver_data["status"] == "verified"
        assert ver_data["runtime_checked_count"] == 0
        assert ver_data["proved_count"] >= 14

        # 3d. Compile with GCC -std=c11 -O3 -Wall -Wextra -Werror and execute!
        exit_rc, _ = _compile_and_run(patched_src, sanitize="none")
        assert exit_rc == 0, f"synthesized binary returned non-zero: {exit_rc}"

        # 3e. Also run under UBSan (`-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`)!
        ub_rc, _ = _compile_and_run(patched_src, sanitize="ubsan")
        assert ub_rc == 0, f"synthesized binary failed under UBSan: {ub_rc}"

        summary = ", ".join(
            f"{s['enclosing_fn']}={s['elapsed_ms']}ms({s['cegis_iters']}it/{s['counterexamples_pruned']}pruned)"
            for s in sols
        )
        print(f"[PASS] zc synth --apply 6 systems fns PROVED_FARKAS + GCC -O3 -Werror + UBSan: {summary}")


def test_synth_block_hole_with_local_let() -> None:
    """Verify `_?` synthesis inside a multi-statement block `{ nxt := head + 1; _? }`."""
    src = """fn ring_step(head: i64, cap: i64) -> i64
    requires(cap > 0 and 0 <= head and head < cap)
    ensures(0 <= result and result < cap)
    ensures(head + 1 != cap or result == 0)
    ensures(head + 1 == cap or result == head + 1)
{
    nxt := head + 1
    _?
}
"""
    sols, diags, patched, ms = synthesize_source(src, "ring_block.zc")
    assert not diags
    assert len(sols) == 1
    assert sols[0].verified is True
    assert sols[0].proof_kind == "PROVED_FARKAS"
    assert "_?" not in patched
    print(f"[PASS] Block `_?` with local `let` synthesized `{sols[0].code}` in {ms} ms")


# ---------------------------------------------------------------------------
# 4. Honest Unsatisfiable Spec Rejection (`E2091`, `synth_unsatisfiable`)
# ---------------------------------------------------------------------------


def test_synth_unsatisfiable_e2091() -> None:
    src = """fn impossible(x: i64) -> i64
    requires(x > 0)
    ensures(result > x and result < x)
=> synth()
"""
    with tempfile.TemporaryDirectory(prefix="zc_unsat_") as td:
        p = Path(td) / "impossible.zc"
        p.write_text(src, encoding="utf-8")
        rc, stdout, _stderr = _run_cli(["synth", str(p), "--diag=ai"])
        assert rc == EXIT_TYPE, f"expected EXIT_TYPE (3), got {rc}"
        data = json.loads(stdout)
        assert data["status"] == "unsatisfiable"
        assert len(data["solutions"]) == 1
        sol = data["solutions"][0]
        assert sol["verified"] is False
        assert sol["proof_kind"] == "UNSAT_FARKAS"
        assert sol["error_code"] == "E2091"
        assert len(data["diagnostics"]) == 1
        assert data["diagnostics"][0]["code"] == "E2091"
        assert data["diagnostics"][0]["kind"] == "synth_unsatisfiable"

    # Also check `zc explain E2090` and `zc explain E2091`
    for code in ("E2090", "E2091"):
        exp = get_explanation(code)
        assert exp is not None, f"missing explanation for {code}"
        rc_ex, out_ex, _ = _run_cli(["explain", code, "--diag=ai"])
        assert rc_ex == EXIT_OK
        assert json.loads(out_ex)["code"] == code
    print("[PASS] zc synth honestly reports E2091 (UNSAT_FARKAS) & zc explain E2090/E2091")


# ---------------------------------------------------------------------------
# 5. Single-Call Sub-50ms Coding-Agent Oracle (`zc agent-loop --diag=ai`)
# ---------------------------------------------------------------------------


def test_agent_loop_sub50ms_roundtrip() -> None:
    src = """fn ring_advance(head: i64, cap: i64) -> i64
    requires(cap > 0 and 0 <= head and head < cap)
    ensures(0 <= result and result < cap)
    ensures(head + 1 != cap or result == 0)
    ensures(head + 1 == cap or result == head + 1)
=> synth()
"""
    with tempfile.TemporaryDirectory(prefix="zc_agent_loop_") as td:
        p = Path(td) / "agent_ring.zc"
        p.write_text(src, encoding="utf-8")

        # Round 1: Single-call oracle sees hole + synthesizes PROVED_FARKAS fix in < 50 ms
        rc1, out1, err1 = _run_cli(["agent-loop", str(p), "--diag=ai"])
        assert rc1 == EXIT_OK, f"agent-loop failed: rc={rc1}, err={err1}"
        r1 = json.loads(out1)
        for key in (
            "status",
            "diagnostics",
            "holes",
            "synthesized_fixes",
            "contracts",
            "proof_cert_ready",
            "elapsed_ms",
        ):
            assert key in r1, f"missing key `{key}` in agent-loop JSON"
        assert r1["status"] == "holes"
        assert r1["proof_cert_ready"] is False
        assert len(r1["holes"]) == 1
        assert len(r1["synthesized_fixes"]) == 1
        fix = r1["synthesized_fixes"][0]
        assert fix["verified"] is True
        assert fix["proof_kind"] == "PROVED_FARKAS"
        assert fix["edit"] is not None
        loop_budget_ms = 250 if os.environ.get("CI") else 50
        assert r1["elapsed_ms"] < loop_budget_ms, (
            f"agent-loop round 1 took {r1['elapsed_ms']} ms (>= {loop_budget_ms} ms)"
        )

        # Apply the returned edit directly
        ed_d = fix["edit"]
        edit = TextEdit(
            file=ed_d["file"],
            start_line=ed_d["start_line"],
            start_col=ed_d["start_col"],
            end_line=ed_d["end_line"],
            end_col=ed_d["end_col"],
            new_text=ed_d["new_text"],
        )
        patched = apply_text_edits(src, [edit], filename=str(p))
        p.write_text(patched, encoding="utf-8")

        # Round 2: Single-call oracle confirms 0 errors, 0 holes, PROVED contracts, proof_cert_ready=True in < 50 ms
        rc2, out2, err2 = _run_cli(["agent-loop", str(p), "--diag=ai"])
        assert rc2 == EXIT_OK, f"agent-loop round 2 failed: rc={rc2}, err={err2}"
        r2 = json.loads(out2)
        assert r2["status"] == "ok"
        assert r2["diagnostics"] == []
        assert r2["holes"] == []
        assert r2["synthesized_fixes"] == []
        assert r2["contracts"]["proved_count"] == 3
        assert r2["contracts"]["runtime_checked_count"] == 0
        assert r2["proof_cert_ready"] is True
        assert r2["elapsed_ms"] < loop_budget_ms, (
            f"agent-loop round 2 took {r2['elapsed_ms']} ms (>= {loop_budget_ms} ms)"
        )
        print(
            f"[PASS] zc agent-loop --diag=ai roundtrip "
            f"(round1={r1['elapsed_ms']} ms -> round2={r2['elapsed_ms']} ms, proof_cert_ready=True)"
        )


# ---------------------------------------------------------------------------
# 6. `zc fmt --check` Idempotence on `_?` and `synth()` + Zero-Float AST Audit
# ---------------------------------------------------------------------------


def test_formatter_preserves_holes_and_idempotent() -> None:
    raw = """fn demo(x: i64, y: i64 ! i64) -> i64 ! i64 {
    v := y?
    a: i64 := _?
    b: i64 := hole("mid")
    c: i64 := synth("hint")
    d: i64 := synth()
    return switch x {
        0 => Ok(a + b + c + d + v),
        _ => Ok(_?),
    }
}
"""
    fmt1 = format_source(raw, filename="fmt_holes.zc")
    fmt2 = format_source(fmt1, filename="fmt_holes.zc")
    assert fmt1 == fmt2, f"formatter not idempotent:\n{fmt1}\nvs\n{fmt2}"
    assert "_?" in fmt1, "formatter mangled `_?`"
    assert "_ ?" not in fmt1, "formatter inserted space inside `_?`"
    assert "y?" in fmt1, "formatter mangled `y?`"
    assert "synth()" in fmt1
    assert 'synth("hint")' in fmt1
    assert 'hole("mid")' in fmt1

    with tempfile.TemporaryDirectory(prefix="zc_fmt_holes_") as td:
        p = Path(td) / "fmt_holes.zc"
        p.write_text(fmt1, encoding="utf-8")
        rc, _, err = _run_cli(["fmt", "--check", str(p)])
        assert rc == EXIT_OK, f"zc fmt --check failed: {err}"
    print("[PASS] zc fmt --check preserves `_?` / `synth()` / `hole()` with strict idempotence")


def test_neurosym_zero_float_ast_audit() -> None:
    """Strictly verify ZERO float literals, float() calls, or `/` divisions in `zclang/neurosym.py`."""
    neuro_path = REPO_ROOT / "zclang" / "neurosym.py"
    tree = py_ast.parse(neuro_path.read_text(encoding="utf-8"), filename=str(neuro_path))
    violations: list[str] = []
    for node in py_ast.walk(tree):
        if isinstance(node, py_ast.Constant) and isinstance(node.value, float):
            violations.append(f"L{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, py_ast.Name) and node.id == "float":
            violations.append(f"L{node.lineno}: reference to `float`")
        elif isinstance(node, py_ast.BinOp) and isinstance(node.op, py_ast.Div):
            violations.append(f"L{node.lineno}: true-division `/` operator (use `//` or `Fraction`)")
    assert not violations, f"Zero-float audit failed on zclang/neurosym.py:\n" + "\n".join(violations)
    print("[PASS] Zero-float AST audit passed on zclang/neurosym.py (0 floats, 0 float(), 0 `/` ops)")


def main() -> int:
    test_parse_holes_and_preserve_wildcard_and_try()
    test_zc_holes_cli_and_farkas_bounds()
    test_zc_synth_six_systems_functions_e2e()
    test_synth_block_hole_with_local_let()
    test_synth_unsatisfiable_e2091()
    test_agent_loop_sub50ms_roundtrip()
    test_formatter_preserves_holes_and_idempotent()
    test_neurosym_zero_float_ast_audit()
    print("\nALL AI REVOLUTION #1 NEURO-SYMBOLIC TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
