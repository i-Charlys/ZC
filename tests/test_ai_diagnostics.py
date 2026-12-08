#!/usr/bin/env python3
"""Comprehensive tests for Chantier A: AI-First Diagnostics Core, Explain DB,
Speculative Fix Verification, CLI (`--diag`, `zc explain`, `zc fix`),
Farkas/AARA counterexamples, and QTT/Region rich diagnostics.
"""

from __future__ import annotations

import ast
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.aara_verifier import find_affine_collision_counterexample
from zclang.diag_explain import (
    EXPLANATIONS,
    format_explanation_ai,
    format_explanation_human,
    format_explanation_list_ai,
    get_explanation,
)
from zclang.diag_fix import (
    apply_text_edits,
    apply_verified_fixes,
    verify_diagnostic_fixes,
)
from zclang.driver import compile_source, main as driver_main
from zclang.errors import (
    EXIT_AARA,
    EXIT_CLI_IO,
    EXIT_OK,
    EXIT_QTT_REGION,
    EXIT_STORAGE,
    EXIT_TYPE,
    Diagnostic,
    DiagnosticFix,
    ErrorCollector,
    RelatedSpan,
    SourceSpan,
    TextEdit,
    ZcError,
    format_diagnostic_human,
    format_diagnostics_ai,
    format_diagnostics_human,
    format_diagnostics_json,
    format_diagnostics_sarif,
)
from zclang.lsp_server import _diag_to_lsp


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = driver_main(argv, prog="zc")
    return rc, out_buf.getvalue(), err_buf.getvalue()


def test_backward_compat_and_error_collector() -> None:
    sp = SourceSpan("demo.zc", 2, 5, 2, 10)
    d_legacy = Diagnostic("E2001", "error", "type mismatch", sp, "cast it")
    assert d_legacy.kind == ""
    assert d_legacy.root is True
    assert d_legacy.related == ()
    assert d_legacy.facts == {}
    assert d_legacy.fixes == ()
    assert set(d_legacy.to_dict().keys()) == {"code", "severity", "message", "span", "hint"}

    err = ZcError.single("E2001", "boom", sp, "hint text")
    assert err.exit_code == EXIT_TYPE
    assert len(err.diagnostics) == 1

    # ErrorCollector multi-error accumulation + dedup + cap
    col = ErrorCollector(max_errors=3)
    col.error("E2001", "err 1", SourceSpan("a.zc", 1, 1, 1, 2), kind="type_mismatch")
    col.error("E2001", "err 1", SourceSpan("a.zc", 1, 1, 1, 2), kind="type_mismatch")  # dedup
    col.warning("W2001", "warn 1", SourceSpan("a.zc", 2, 1, 2, 2))
    col.error("E2001", "err 2", SourceSpan("a.zc", 3, 1, 3, 2))
    col.error("E2012", "err 3", SourceSpan("a.zc", 4, 1, 4, 2))
    col.error("E2015", "err 4 capped", SourceSpan("a.zc", 5, 1, 5, 2))

    assert col.has_errors()
    assert col.count() == 3
    assert len(col.errors()) == 3
    assert len(col.warnings()) == 1

    raised = col.to_zc_error()
    assert raised is not None
    assert len(raised.diagnostics) == 3
    assert raised.exit_code == EXIT_TYPE
    print("[PASS] Diagnostic backward compatibility & ErrorCollector")


def test_renderers_human_ai_json_sarif() -> None:
    main_src = "fn main() -> i64 {\n    p := make_pt()\n    return p.x_pos\n}\n"
    defs_src = "struct Point {\n    x: i64,\n    y: i64,\n}\n"

    prim_span = SourceSpan("main.zc", 3, 14, 3, 19)
    local_span = SourceSpan("main.zc", 2, 5, 2, 6)
    def_span = SourceSpan("defs.zc", 1, 1, 1, 13)

    fix = DiagnosticFix(
        title="replace `x_pos` with `x`",
        edits=(TextEdit.from_span(prim_span, "x"),),
        confidence="exact",
        verified=True,
    )
    diag = Diagnostic(
        code="E2001",
        severity="error",
        message="struct `Point` has no field `x_pos`",
        span=prim_span,
        hint="did you mean `x`?",
        kind="unknown_field",
        root=True,
        related=(
            RelatedSpan(local_span, "`p` has type `Point`", role="context"),
            RelatedSpan(def_span, "struct `Point` defined here", role="definition"),
        ),
        facts={
            "receiver_type": "Point",
            "available_fields": ["x", "y"],
            "counterexample": {"field": "x_pos"},
        },
        fixes=(fix,),
    )

    sources = {"main.zc": main_src, "defs.zc": defs_src}

    # 1. Human multi-span renderer (same-file + cross-file `:::` + verified fix preview)
    human = format_diagnostics_human([diag], source=main_src, sources=sources)
    assert "main.zc:3:14: error[E2001]: struct `Point` has no field `x_pos`" in human
    assert "^^^^^" in human
    assert "`p` has type `Point`" in human
    assert "::: defs.zc:1:1" in human
    assert "struct Point {" in human
    assert "= fix [verified]: replace `x_pos` with `x`" in human
    assert "= counterexample: field=x_pos" in human

    # 2. AI token-dense JSON renderer
    ai_str = format_diagnostics_ai([diag], source=main_src, sources=sources)
    assert "\x1b[" not in ai_str  # zero ANSI
    assert "\n" not in ai_str  # ultra-compact single-line JSON
    ai_obj = json.loads(ai_str)
    assert ai_obj["exit_code"] == EXIT_TYPE
    assert len(ai_obj["diagnostics"]) == 1
    d0 = ai_obj["diagnostics"][0]
    for key in ("code", "severity", "kind", "root", "loc", "src", "message", "related", "facts", "fixes"):
        assert key in d0, f"missing AI key {key}"
    assert d0["code"] == "E2001"
    assert d0["kind"] == "unknown_field"
    assert d0["root"] is True
    assert d0["loc"] == "main.zc:3:14"
    assert "p.x_pos" in d0["src"]
    assert len(d0["related"]) == 2
    assert d0["related"][1]["loc"] == "defs.zc:1:1"
    assert "struct Point" in d0["related"][1]["src"]
    assert d0["facts"]["available_fields"] == ["x", "y"]
    assert d0["fixes"][0]["verified"] is True
    assert d0["fixes"][0]["edits"][0]["new_text"] == "x"

    # 3. Standard JSON renderer
    json_obj = json.loads(format_diagnostics_json([diag]))
    assert json_obj["exit_code"] == EXIT_TYPE
    assert json_obj["diagnostics"][0]["kind"] == "unknown_field"
    assert len(json_obj["diagnostics"][0]["fixes"]) == 1

    # 4. SARIF 2.1.0 renderer
    sarif_obj = json.loads(format_diagnostics_sarif([diag]))
    assert sarif_obj["version"] == "2.1.0"
    run0 = sarif_obj["runs"][0]
    assert run0["tool"]["driver"]["name"] == "zc"
    assert any(r["id"] == "E2001" for r in run0["tool"]["driver"]["rules"])
    res0 = run0["results"][0]
    assert res0["ruleId"] == "E2001"
    assert res0["level"] == "error"
    assert res0["locations"][0]["physicalLocation"]["region"]["startLine"] == 3
    assert len(res0["relatedLocations"]) == 2
    assert len(res0["fixes"]) == 1

    # 5. LSP relatedInformation wiring
    lsp_diag = _diag_to_lsp(diag, "main.zc", main_src.splitlines())
    assert "relatedInformation" in lsp_diag
    assert len(lsp_diag["relatedInformation"]) == 2
    assert lsp_diag["relatedInformation"][0]["message"] == "`p` has type `Point`"
    print("[PASS] Multi-span human, AI JSON, standard JSON, SARIF 2.1.0, and LSP renderers")


def test_explain_db_and_cli() -> None:
    required_codes = [
        "E0001", "E1001", "E1005", "E2001", "E2012", "E2015",
        "E3001", "E3002", "E3007", "E4002", "E5001", "E5101", "E5102",
        "E6002", "E6003", "W4001", "W4002",
    ]
    for code in required_codes:
        exp = get_explanation(code)
        assert exp is not None, f"missing explanation for {code}"
        assert exp.title and exp.cause and exp.bad and exp.good and exp.fix
        # Ensure canonical ZC syntax in all `good` examples
        assert "let " not in exp.good, f"legacy `let` in good example for {code}"
        assert "Slice<" not in exp.good, f"legacy `Slice<` in good example for {code}"
        assert "::" not in exp.good, f"legacy `::` in good example for {code}"

    # Direct formatters
    e2012 = get_explanation("e2012")
    assert e2012 is not None
    h = format_explanation_human(e2012)
    assert "E2012:" in h and "Cause:" in h and "Good:" in h
    ai = json.loads(format_explanation_ai(e2012))
    assert ai["code"] == "E2012"
    lst_ai = json.loads(format_explanation_list_ai())
    assert len(lst_ai["codes"]) == len(EXPLANATIONS)

    # CLI subcommand `zc explain`
    rc, out, err = _run_cli(["explain", "E2012"])
    assert rc == EXIT_OK and "E2012" in out and err == ""

    rc, out, err = _run_cli(["explain", "E5101", "--diag=ai"])
    assert rc == EXIT_OK and err == ""
    assert json.loads(out)["code"] == "E5101"

    rc, out, err = _run_cli(["explain", "E2015", "--diag=ai"])
    assert rc == EXIT_OK
    assert json.loads(out)["code"] == "E2015"

    rc, out, err = _run_cli(["explain", "--list"])
    assert rc == EXIT_OK and "E2012" in out and "E5101" in out

    rc, out, err = _run_cli(["explain", "E9999"])
    assert rc == EXIT_CLI_IO and "unknown diagnostic code" in err
    print("[PASS] Explain DB & `zc explain` CLI (human + AI + --list)")


def test_text_edits_and_speculative_fix_verification() -> None:
    src = "fn main() -> i64 {\n    x := 10\n    return y + z\n}\n"
    e1 = TextEdit("t.zc", 3, 12, 3, 13, "x")
    e2 = TextEdit("t.zc", 3, 16, 3, 17, "x")
    patched = apply_text_edits(src, [e1, e2], filename="t.zc")
    assert "return x + x" in patched

    # Overlap detection
    try:
        apply_text_edits(
            src,
            [TextEdit("t.zc", 3, 12, 3, 15, "a"), TextEdit("t.zc", 3, 14, 3, 17, "b")],
            filename="t.zc",
        )
        raise AssertionError("expected ValueError on overlapping edits")
    except ValueError:
        pass

    # Speculative Fix Verification on real ZC compiler frontend
    bad_src = "fn main() -> i64 {\n    val := 42\n    return val_typo\n}\n"
    typo_span = SourceSpan("typo.zc", 3, 12, 3, 20)
    wrong_fix = DiagnosticFix(
        title="replace with `nope`",
        edits=(TextEdit.from_span(typo_span, "nope"),),
        confidence="heuristic",
    )
    right_fix = DiagnosticFix(
        title="replace with `val`",
        edits=(TextEdit.from_span(typo_span, "val"),),
        confidence="likely",
    )
    diag = Diagnostic(
        code="E2001",
        severity="error",
        message="unknown identifier `val_typo`",
        span=typo_span,
        kind="unknown_ident",
        fixes=(wrong_fix, right_fix),
    )

    def _real_check(s: str, fn: str) -> list[Diagnostic]:
        _, _, _, warns = compile_source(s, filename=fn, check_only=True)
        return warns

    verified = verify_diagnostic_fixes(bad_src, "typo.zc", [diag], _real_check)
    assert len(verified) == 1
    # Verified fix promoted to front!
    assert verified[0].fixes[0].title == "replace with `val`"
    assert verified[0].fixes[0].verified is True
    assert verified[0].fixes[1].title == "replace with `nope`"
    assert verified[0].fixes[1].verified is False

    # apply_verified_fixes applies only verified fixes
    fixed_src, applied = apply_verified_fixes(bad_src, verified, filename="typo.zc")
    assert len(applied) == 1
    assert "return val\n" in fixed_src
    # Confirm fixed source compiles cleanly!
    rc, _, _, _ = compile_source(fixed_src, filename="typo.zc", check_only=True)
    assert rc == EXIT_OK

    # Exception & recursion safety in verify_diagnostic_fixes
    def _exploding_check(s: str, fn: str) -> list[Diagnostic]:
        raise RuntimeError("boom inside speculative check")

    safe_res = verify_diagnostic_fixes(bad_src, "typo.zc", [diag], _exploding_check)
    assert all(fx.verified is False for fx in safe_res[0].fixes)

    reentered = {"called": 0}

    def _recursive_check(s: str, fn: str) -> list[Diagnostic]:
        reentered["called"] += 1
        # Must short-circuit safely due to recursion guard
        verify_diagnostic_fixes(s, fn, [diag], _recursive_check)
        return []

    rec_res = verify_diagnostic_fixes(bad_src, "typo.zc", [diag], _recursive_check)
    assert reentered["called"] == 2
    assert rec_res[0].fixes[0].verified is True
    print("[PASS] TextEdit engine, Speculative Fix Verification & apply_verified_fixes")


def test_cli_diag_modes_and_zc_fix() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_ai_diag_") as td:
        p = Path(td) / "legacy.zc"
        legacy_src = "fn main() -> i64 {\n    let x: i64 = 42\n    return x\n}\n"
        p.write_text(legacy_src, encoding="utf-8")

        # 1. `--strict-syntax --diag=ai` runs speculative fix verification automatically!
        rc, out, err = _run_cli(["--check-only", "--strict-syntax", "--diag=ai", str(p)])
        assert rc == EXIT_STORAGE
        assert out == ""
        assert "\x1b[" not in err
        ai_payload = json.loads(err)
        assert ai_payload["exit_code"] == EXIT_STORAGE
        assert ai_payload["diagnostics"][0]["code"] == "E4002"
        assert ai_payload["diagnostics"][0]["fixes"][0]["verified"] is True

        # 2. `--error-format=sarif` alias produces valid SARIF 2.1.0
        rc, out, err = _run_cli(["--check-only", "--strict-syntax", "--error-format=sarif", str(p)])
        assert rc == EXIT_STORAGE
        sarif = json.loads(err)
        assert sarif["version"] == "2.1.0"
        assert sarif["runs"][0]["results"][0]["ruleId"] == "E4002"

        # 3. `--diag=human` displays verified fix badge
        rc, out, err = _run_cli(["--check-only", "--strict-syntax", "--diag=human", str(p)])
        assert rc == EXIT_STORAGE
        assert "[verified]" in err

        # 4. `zc fix --dry-run` previews diff without mutating file
        rc, out, err = _run_cli(["fix", "--strict-syntax", "--dry-run", str(p)])
        assert rc == EXIT_OK
        assert "would apply 1 verified fix" in out
        assert p.read_text(encoding="utf-8") == legacy_src

        # 5. `zc fix` writes verified fix to disk and file now passes `--strict-syntax`!
        rc, out, err = _run_cli(["fix", "--strict-syntax", str(p)])
        assert rc == EXIT_OK
        assert "applied 1 verified fix" in out
        new_src = p.read_text(encoding="utf-8")
        assert "x: i64 := 42" in new_src

        rc, out, err = _run_cli(["--check-only", "--strict-syntax", str(p)])
        assert rc == EXIT_OK, f"expected clean strict compile after zc fix, got stderr: {err}"
    print("[PASS] CLI `--diag=human|ai|json|sarif`, auto speculative verification, and `zc fix`")


def test_farkas_counterexamples_and_aara_diagnostics() -> None:
    # 1. Exact integer Diophantine counterexample finder
    ce1 = find_affine_collision_counterexample(1, 0, 1, 1)
    assert ce1 is not None
    i1, j1, idx1 = ce1
    assert i1 != j1 and i1 >= 0 and j1 >= 0
    assert i1 == j1 + 1 == idx1

    # Provably disjoint: 2*i vs 2*j + 1 (even vs odd)
    assert find_affine_collision_counterexample(2, 0, 2, 1) is None

    # Provably disjoint identical injective index: 3*i + 2 vs 3*j + 2 only equals at i == j
    assert find_affine_collision_counterexample(3, 2, 3, 2) is None

    # Non-trivial coprime strides: 2*i vs 3*j + 1
    ce2 = find_affine_collision_counterexample(2, 0, 3, 1)
    assert ce2 is not None
    i2, j2, idx2 = ce2
    assert i2 != j2 and i2 >= 0 and j2 >= 0
    assert 2 * i2 == 3 * j2 + 1 == idx2

    # Bounded range check: 1*i vs 1*j + 5 in [0, 4) cannot collide; in [0, 6) collides at (5, 0, 5)
    assert find_affine_collision_counterexample(1, 0, 1, 5, lo=0, hi=4) is None
    ce3 = find_affine_collision_counterexample(1, 0, 1, 5, lo=0, hi=6)
    assert ce3 == (5, 0, 5)

    # Stride-0 write collision
    ce4 = find_affine_collision_counterexample(0, 7, 0, 7)
    assert ce4 == (0, 1, 7)

    # 2. AARA budget E5001 concrete counterexample & related span
    aara_src = """#[aara(budget = 16)]
fn alloc_too_much() -> i64 {
    v := i64[..16]
    v.push(1)
    return v[0]
}
fn main() -> i64 { return alloc_too_much() }
"""
    try:
        compile_source(aara_src, filename="aara_fail.zc", check_only=True)
        raise AssertionError("expected E5001 budget failure")
    except ZcError as exc:
        assert exc.exit_code == EXIT_AARA
        d = exc.primary
        assert d.code == "E5001"
        assert d.kind == "aara_budget_exceeded"
        assert "farkas_y_int" in d.facts
        assert d.facts["budget_bytes"] == 16
        assert "counterexample" in d.facts
        assert d.facts["counterexample"]["required_bytes"] > 16
        assert any(r.role == "expected" for r in d.related)
    print("[PASS] Farkas exact integer counterexamples & AARA rich E5001 diagnostics")


def test_qtt_region_rich_diagnostics() -> None:
    # 1. Escaping local slice (E3006) carries kind + related declaration span
    esc_src = """fn bad_slice() -> const i64[] {
    a: i64[4] := [1, 2, 3, 4]
    return a[0..4]
}
fn main() -> i64 { return 0 }
"""
    try:
        compile_source(esc_src, filename="esc.zc", check_only=True)
        raise AssertionError("expected escaping slice error")
    except ZcError as exc:
        assert exc.exit_code == EXIT_QTT_REGION
        d = exc.primary
        assert d.code == "E3006"
        assert d.kind == "escaping_slice"
        assert len(d.related) >= 1
        assert d.related[0].span.start_line == 2
        assert "`a`" in d.related[0].label

    # 2. Outlives assignment of inner-scope slice to outer binding (E3007)
    outlives_src = """fn bad_outlives(p: const i64[]) -> i64 {
    s: const i64[] := p
    region {
        local_arr: i64[2] := [10, 20]
        s = local_arr[0..2]
    }
    return s[0]
}
fn main() -> i64 {
    arr: i64[2] := [1, 2]
    return bad_outlives(arr[0..2])
}
"""
    try:
        compile_source(outlives_src, filename="outlives.zc", check_only=True)
        raise AssertionError("expected E3007 outlives violation")
    except ZcError as exc:
        assert exc.exit_code == EXIT_QTT_REGION
        d = exc.primary
        assert d.code == "E3007"
        assert d.kind in ("outlives_violation", "escaping_slice")
        assert any(r.role == "definition" and r.span.start_line == 2 for r in d.related)
        assert any(r.role == "origin" and r.span.start_line == 4 for r in d.related)
        assert d.facts["target"] == "s"

    # 3. Linear use-after-move (E3001) carries declaration + first-consume spans
    lin_src = """fn eat(own x: i64) -> i64 { return x }
fn main() -> i64 {
    own v: i64 := 7
    a := eat(v)
    b := eat(v)
    return a + b
}
"""
    try:
        compile_source(lin_src, filename="lin.zc", check_only=True)
        raise AssertionError("expected E3001 linear use-after-move")
    except ZcError as exc:
        assert exc.exit_code == EXIT_QTT_REGION
        d = exc.primary
        assert d.code == "E3001"
        assert d.kind == "linear_use_after_move"
        assert any(r.role == "definition" and r.span.start_line == 3 for r in d.related)
        assert any(r.role == "conflict" and r.span.start_line == 4 for r in d.related)
        assert d.facts["variable"] == "v"

    # 4. Slice shrink violation (E3007) carries slice decl + pop conflict span
    shrink_src = """fn main() -> i64 {
    #[storage(lifo)] v := i64[..8]
    push(v, 1)
    push(v, 2)
    s: const i64[] := v[0..2]
    _ := pop(v)
    return s[0]
}
"""
    try:
        compile_source(shrink_src, filename="shrink.zc", check_only=True)
        raise AssertionError("expected E3007 slice shrink violation")
    except ZcError as exc:
        assert exc.exit_code == EXIT_QTT_REGION
        d = exc.primary
        assert d.code == "E3007"
        assert d.kind == "slice_shrink_violation"
        assert any(r.role == "definition" and r.span.start_line == 5 for r in d.related)
        assert any(r.role == "conflict" and r.span.start_line == 6 for r in d.related)
        assert d.facts["slice"] == "s"
        assert d.facts["backing_array"] == "v"
    print("[PASS] QTT/Region rich diagnostics (E3001, E3006, E3007 with related spans & facts)")


def test_zero_floats_in_new_modules() -> None:
    for rel in ("zclang/errors.py", "zclang/diag_explain.py", "zclang/diag_fix.py"):
        tree = ast.parse((REPO_ROOT / rel).read_text(encoding="utf-8"), filename=rel)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal in {rel}:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call in {rel}:{node.lineno}")
    print("[PASS] Zero float literals / float() calls in errors.py, diag_explain.py, diag_fix.py")


def main() -> int:
    test_backward_compat_and_error_collector()
    test_renderers_human_ai_json_sarif()
    test_explain_db_and_cli()
    test_text_edits_and_speculative_fix_verification()
    test_cli_diag_modes_and_zc_fix()
    test_farkas_counterexamples_and_aara_diagnostics()
    test_qtt_region_rich_diagnostics()
    test_zero_floats_in_new_modules()
    print("ALL AI DIAGNOSTICS TESTS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
