#!/usr/bin/env python3
"""End-to-end tests for human- & machine-friendly introspection (`zc inspect-fn`, `zc query`)
and improved `.is_ok` / `.is_some` diagnostics.

Pure Python 3 stdlib only. Zero floats in zclang/oracle.py enforced via AST audit.
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN_ZC = REPO_ROOT / "bin" / "zc"

SAMPLE_ZC = """
struct Particle {
    x: f32
    y: f32
    hp: i32
}

pub fn clamp_pos(x: i64) -> i64
    requires(x >= 0)
    ensures(result >= 0)
{
    if x > 100 => return 100
    return x
}

pub fn run_step(p: Particle, n: i64) -> i64
    requires(n >= 0)
{
    c := clamp_pos(n)
    return c + i64(p.hp)
}

fn check_res() -> bool {
    r: i64 ! i32 := Ok(1)
    return switch r {
        Ok(v) => v == 1
        Err(_) => false
    }
}

fn main() -> i32 {
    p := Particle { x: 1.0f32, y: 2.0f32, hp: 10i32 }
    _ := run_step(p, 50)
    _ := check_res()
    return 0
}
"""


def _run_zc(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", str(BIN_ZC), *args],
        capture_output=True,
        text=True,
    )


def test_zero_floats_in_oracle() -> None:
    src = (REPO_ROOT / "zclang" / "oracle.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} forbidden in zclang/oracle.py")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError("`float` reference forbidden in zclang/oracle.py")


def test_inspect_fn_human_and_json() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_oracle_") as td:
        p = Path(td) / "sample.zc"
        p.write_text(SAMPLE_ZC, encoding="utf-8")

        r_json = _run_zc("inspect-fn", str(p), "clamp_pos", "--json")
        assert r_json.returncode == 0, f"inspect-fn failed:\n{r_json.stderr}"
        data = json.loads(r_json.stdout)
        assert data["name"] == "clamp_pos"
        assert data["c_symbol"] == "zc_fn_clamp_pos"
        assert data["env_elided"] is True, f"expected env_elided=True: {data}"
        assert "ZcRtEnv" not in data["c_prototype"]
        assert any(c["fn"] == "run_step" for c in data["callers"])

        r_hum = _run_zc("inspect-fn", str(p), "clamp_pos")
        assert r_hum.returncode == 0
        assert "zc_fn_clamp_pos" in r_hum.stdout
        assert "env elided   : True" in r_hum.stdout


def test_query_modes() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_query_") as td:
        p = Path(td) / "sample.zc"
        p.write_text(SAMPLE_ZC, encoding="utf-8")

        # symbols
        r_sym = _run_zc("query", str(p), "symbols", "--json")
        assert r_sym.returncode == 0, r_sym.stderr
        syms = {x["name"]: x["kind"] for x in json.loads(r_sym.stdout)["results"]}
        assert syms["Particle"] == "struct"
        assert syms["clamp_pos"] == "fn"
        assert syms["run_step"] == "fn"

        # callers:<fn>
        r_cal = _run_zc("query", str(p), "callers:clamp_pos", "--json")
        assert r_cal.returncode == 0, r_cal.stderr
        assert any(x["fn"] == "run_step" for x in json.loads(r_cal.stdout)["results"])

        # callees:<fn>
        r_cee = _run_zc("query", str(p), "callees:run_step", "--json")
        assert r_cee.returncode == 0, r_cee.stderr
        assert any(x["name"] == "clamp_pos" for x in json.loads(r_cee.stdout)["results"])

        # layout:<Struct>
        r_lay = _run_zc("query", str(p), "layout:Particle", "--json")
        assert r_lay.returncode == 0, r_lay.stderr
        lay = json.loads(r_lay.stdout)
        assert lay["struct"] == "Particle"
        assert {f["name"] for f in lay["fields"]} == {"x", "y", "hp"}

        # effects
        r_eff = _run_zc("query", str(p), "effects", "--json")
        assert r_eff.returncode == 0, r_eff.stderr
        eff_map = {x["fn"]: x for x in json.loads(r_eff.stdout)["results"]}
        assert eff_map["clamp_pos"]["env_elided"] is True
        assert eff_map["clamp_pos"]["uses_raw"] is False


def test_is_ok_is_some_hints() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_hint_") as td:
        p1 = Path(td) / "bad_res.zc"
        p1.write_text("fn main() -> i32 { r: i64 ! i32 := Ok(1); if r.is_ok => return 0; return 1 }\n", encoding="utf-8")
        r1 = _run_zc(str(p1), "--check-only")
        assert r1.returncode != 0
        assert "switch r" in (r1.stderr + r1.stdout)

        p2 = Path(td) / "bad_opt.zc"
        p2.write_text("fn main() -> i32 { o: ?i64 := Some(1); if o.is_some => return 0; return 1 }\n", encoding="utf-8")
        r2 = _run_zc(str(p2), "--check-only")
        assert r2.returncode != 0
        assert "switch o" in (r2.stderr + r2.stdout)


def test_query_debt_and_similar() -> None:
    src = """\
// shortcut: max 64 entries, switch to table when count > 64
// shortcut: linear scan only
fn clamp_pos(x: i32) -> i32 {
    if x < 0 { return 0 }
    return x
}

fn main() -> i32 {
    return clamp_pos(5)
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_debt_") as td:
        p = Path(td) / "debt.zc"
        p.write_text(src, encoding="utf-8")

        r_debt = _run_zc("query", str(p), "debt", "--json")
        assert r_debt.returncode == 0, r_debt.stderr
        rows = json.loads(r_debt.stdout)["results"]
        assert len(rows) == 2, rows
        assert rows[0]["missing_trigger"] is False
        assert "table" in rows[0]["trigger"]
        assert rows[1]["missing_trigger"] is True

        r_debt_h = _run_zc("query", str(p), "debt")
        assert r_debt_h.returncode == 0, r_debt_h.stderr
        assert "[MISSING TRIGGER]" in r_debt_h.stdout

        r_sim = _run_zc("query", str(p), "similar:clamp", "--json")
        assert r_sim.returncode == 0, r_sim.stderr
        hits = json.loads(r_sim.stdout)["results"]
        assert any(h["name"] == "clamp_pos" and h["scope"] == "local" for h in hits), hits


def test_lean_levels_and_check_flag() -> None:
    src = """\
// shortcut: fixed buf, upgrade if input > 64
// shortcut: no trigger here
fn helper_once(x: i32) -> i32 {
    return x + 1
}

fn wrap_helper(x: i32) -> i32 {
    return helper_once(x)
}

fn unused_fn(x: i32) -> i32 {
    return x + 2
}

fn unchecked_branch(x: i32) -> i32 {
    if x > 0 { return x }
    return 0
}

fn main() -> i32 {
    return wrap_helper(1) + unchecked_branch(2)
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_lean_") as td:
        p = Path(td) / "lean.zc"
        p.write_text(src, encoding="utf-8")

        r_lite = _run_zc("lean", str(p), "--level=lite", "--json")
        assert r_lite.returncode == 0, r_lite.stderr
        lite_codes = {f["code"] for f in json.loads(r_lite.stdout)["findings"]}
        assert "W3001" in lite_codes and "W3002" in lite_codes, lite_codes
        assert "W3003" not in lite_codes and "W3004" not in lite_codes, lite_codes

        r_full = _run_zc("lean", str(p), "--level=full", "--json")
        assert r_full.returncode == 0, r_full.stderr
        full_codes = {f["code"] for f in json.loads(r_full.stdout)["findings"]}
        assert {"W3001", "W3002", "W3003", "W3004"}.issubset(full_codes), full_codes
        assert "W3005" not in full_codes, full_codes

        r_ultra = _run_zc("lean", str(p), "--level=ultra", "--json")
        assert r_ultra.returncode == 0, r_ultra.stderr
        ultra_codes = {f["code"] for f in json.loads(r_ultra.stdout)["findings"]}
        assert "W3005" in ultra_codes, ultra_codes

        r_chk = _run_zc(str(p), "--check-only", "--lean=full")
        assert r_chk.returncode == 0, r_chk.stderr
        assert "lean[full]:" in r_chk.stdout
        assert "warning[W3001]" in r_chk.stdout


def test_query_axioms_and_trust() -> None:
    clean_src = """\
fn pure_add(x: i32) -> i32
    requires(x >= 0)
{
    return x + 1
}
fn main() -> i32 { return pure_add(1) }
"""
    unsafe_src = """\
// shortcut: no trigger
fn sneaky(x: i32) -> i32 {
    raw { let _y = x }
    return x
}
fn main() -> i32 { return sneaky(1) }
"""
    with tempfile.TemporaryDirectory(prefix="zc_ax_") as td:
        p_clean = Path(td) / "clean.zc"
        p_clean.write_text(clean_src, encoding="utf-8")
        r_clean = _run_zc("query", str(p_clean), "axioms", "--json")
        assert r_clean.returncode == 0, r_clean.stderr
        d_clean = json.loads(r_clean.stdout)
        assert d_clean["total_boundaries"] == 0, d_clean
        assert d_clean["contracted_fns"] == 1, d_clean

        p_ffi = Path(td) / "ffi.zc"
        p_ffi.write_text('extern "C" {\n    fn puts(s: cstr) -> i32\n}\nfn main() -> i32 { return 0 }\n', encoding="utf-8")
        d_ffi = json.loads(_run_zc("query", str(p_ffi), "axioms", "--json").stdout)
        assert [e["fn"] for e in d_ffi["extern_fns"]] == ["puts"], d_ffi
        d_add = _run_zc("diff-contracts", str(p_clean), str(p_ffi))
        assert d_add.returncode != 0 and "extern" in d_add.stdout, d_add.stdout

        p_unsafe = Path(td) / "unsafe.zc"
        p_unsafe.write_text(unsafe_src, encoding="utf-8")
        r_u = _run_zc("query", str(p_unsafe), "trust")
        assert r_u.returncode == 0, r_u.stderr
        assert "[raw{}]" in r_u.stdout and "[shortcut]" in r_u.stdout
        assert "2 trusted boundary(ies)" in r_u.stdout


def test_verify_strict_and_json() -> None:
    clean_src = """\
pub fn clamp_pos(x: i64) -> i64
    requires(x >= 0)
    ensures(result >= 0)
{
    if x > 100 => return 100
    return x
}

fn main() -> i32 {
    _ := clamp_pos(10)
    return 0
}
"""
    unsafe_src = """\
// shortcut: no trigger here
pub fn danger(x: i64) -> i64 {
    raw { return x }
}

fn main() -> i32 {
    _ := danger(1)
    return 0
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_verify_") as td:
        p_clean = Path(td) / "clean.zc"
        p_clean.write_text(clean_src, encoding="utf-8")
        r_ok = _run_zc("proof-gate", str(p_clean), "--strict", "--require-contracts", "--json")
        assert r_ok.returncode == 0, f"expected strict verify pass:\n{r_ok.stdout}\n{r_ok.stderr}"
        d_ok = json.loads(r_ok.stdout)
        assert d_ok["ok"] is True, d_ok
        assert d_ok["summary"]["raw_blocks"] == 0
        assert d_ok["summary"]["violated"] == 0

        p_unsafe = Path(td) / "unsafe.zc"
        p_unsafe.write_text(unsafe_src, encoding="utf-8")
        r_bad = _run_zc("proof-gate", str(p_unsafe), "--strict", "--json")
        assert r_bad.returncode == 1, f"expected strict verify block:\n{r_bad.stdout}"
        d_bad = json.loads(r_bad.stdout)
        assert d_bad["ok"] is False, d_bad
        assert d_bad["summary"]["raw_blocks"] == 1
        assert d_bad["summary"]["missing_triggers"] == 1
        assert len(d_bad["blocking_issues"]) >= 2

        r_hum = _run_zc("proof-gate", str(p_unsafe), "--strict")
        assert r_hum.returncode == 1
        assert "BLOCKED" in r_hum.stdout and "[BLOCK]" in r_hum.stdout


def test_diff_contracts_anti_cheat() -> None:
    base_src = """\
pub fn safe_inc(x: i64) -> i64
    requires(x >= 0)
    ensures(result >= x)
{
    return x + 1
}
"""
    same_spec_src = """\
pub fn safe_inc(x: i64) -> i64
    requires(x >= 0)
    ensures(result >= x)
{
    return x + 2
}
"""
    cheated_src = """\
pub fn safe_inc(x: i64) -> i64
    requires(x >= 10)
    ensures(result >= 0)
{
    raw { return x }
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_diffc_") as td:
        p_base = Path(td) / "base.zc"
        p_same = Path(td) / "same.zc"
        p_cheat = Path(td) / "cheat.zc"
        p_base.write_text(base_src, encoding="utf-8")
        p_same.write_text(same_spec_src, encoding="utf-8")
        p_cheat.write_text(cheated_src, encoding="utf-8")

        r_ok = _run_zc("diff-contracts", str(p_base), str(p_same), "--json")
        assert r_ok.returncode == 0, f"expected intact spec:\n{r_ok.stdout}\n{r_ok.stderr}"
        assert json.loads(r_ok.stdout)["ok"] is True

        r_bad = _run_zc("diff-contracts", str(p_base), str(p_cheat), "--json")
        assert r_bad.returncode == 1, f"expected spec violation:\n{r_bad.stdout}"
        d_bad = json.loads(r_bad.stdout)
        kinds = {v["kind"] for v in d_bad["violations"]}
        assert {"requires_changed", "ensures_changed", "raw_added"} <= kinds, d_bad


def test_diff_contracts_transitive_and_duplicate() -> None:
    base_src = """\
const LIMIT: i64 = 100
pub fn bounded(x: i64) -> i64
    requires(x >= 0 && x <= LIMIT)
{
    x + 1
}
"""
    tampered_const = """\
const LIMIT: i64 = 999
pub fn bounded(x: i64) -> i64
    requires(x >= 0 && x <= LIMIT)
{
    x + 1
}
"""
    dup_fn_src = """\
const LIMIT: i64 = 100
pub fn bounded(x: i64) -> i64
    requires(x >= 0 && x <= LIMIT)
{
    x + 1
}
pub fn bounded(x: i64) -> i64
    requires(x >= 0 && x <= LIMIT)
{
    x + 2
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_difftr_") as td:
        p_base = Path(td) / "base.zc"
        p_const = Path(td) / "const.zc"
        p_dup = Path(td) / "dup.zc"
        p_base.write_text(base_src, encoding="utf-8")
        p_const.write_text(tampered_const, encoding="utf-8")
        p_dup.write_text(dup_fn_src, encoding="utf-8")

        r_const = _run_zc("diff-contracts", str(p_base), str(p_const), "--json")
        assert r_const.returncode == 1, f"expected transitive violation:\n{r_const.stdout}"
        kinds_c = {v["kind"] for v in json.loads(r_const.stdout)["violations"]}
        assert "transitive_spec_changed" in kinds_c, r_const.stdout

        r_dup = _run_zc("diff-contracts", str(p_base), str(p_dup), "--json")
        assert r_dup.returncode == 1, f"expected duplicate violation:\n{r_dup.stdout}"
        kinds_d = {v["kind"] for v in json.loads(r_dup.stdout)["violations"]}
        assert "duplicate_fn" in kinds_d, r_dup.stdout


def main() -> int:
    tests = [
        test_zero_floats_in_oracle,
        test_inspect_fn_human_and_json,
        test_query_modes,
        test_is_ok_is_some_hints,
        test_query_debt_and_similar,
        test_lean_levels_and_check_flag,
        test_query_axioms_and_trust,
        test_verify_strict_and_json,
        test_diff_contracts_anti_cheat,
        test_diff_contracts_transitive_and_duplicate,
    ]
    print(f"Running {len(tests)} AI/human oracle CLI tests...")
    for t in tests:
        t()
        print(f"  PASS  {t.__name__}")
    print("ALL AI/HUMAN ORACLE CLI TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
