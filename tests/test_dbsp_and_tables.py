#!/usr/bin/env python3
"""Comprehensive verification suite for ZC 2.0 Algebraic DBSP, State-Partitioned
Tables, First-Class Time (Snapshot/Diff/Patch/Fork), and Lean 4.36.0 Formal Proofs.

Stdlib-only Python 3 (zero float decisions). Covers:
  1. Lean 4.36.0 pure Core verification (0 warnings, 0 sorry, standard axioms only) on:
       - lean4/ZcvidDbspAlgebra.lean (all 6 core DBSP + partition + snapshot/diff/patch theorems)
  2. Static zero-malloc / zero-<stdlib.h> / zero-float / zero-POSIX / zero-__int128 audit on:
       - csrc/zcvid_dbsp.h
       - csrc/zcvid_table_state.h
     plus zero-malloc / zero-<stdlib.h> audit on csrc/test_dbsp_table.c and zero-mut audit
     on stdlib/std/dbsp.zc.
  3. Strict ISO C11 `-O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` (with 100-tick
     exact equivalence oracles and real benchmarks) AND
     UBSan+ASan `-O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all -Wpedantic`
     execution of `csrc/test_dbsp_table.c`.
  4. Canonical ZC syntax (`--strict-syntax`, `zc fmt --check`) and native E2E execution
     of `stdlib/std/dbsp.zc`.
"""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
STDLIB_DIR = REPO_ROOT / "stdlib" / "std"
ZC_BIN = REPO_ROOT / "bin" / "zc"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", " ", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", " ", out)
    return out


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_cc() -> str:
    for cand in ("gcc", "clang", "cc"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C11 compiler found on PATH")


def find_lean4() -> str:
    env_lean = os.environ.get("LEAN4_BIN") or os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    elan_cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if elan_cand.is_file():
        return str(elan_cand)
    elan_win = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if elan_win.is_file():
        return str(elan_win)
    path_lean = shutil.which("lean")
    if path_lean:
        return path_lean
    raise RuntimeError("Lean 4.36.0 executable not found")


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, cwd=str(REPO_ROOT))
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


# ============================================================================
# Suite 1: Lean 4.36.0 Pure Core Verification (`lean4/ZcvidDbspAlgebra.lean`)
# ============================================================================

def suite_1_lean4_dbsp_algebra() -> dict[str, set[str]]:
    lean = find_lean4()
    fpath = LEAN_DIR / "ZcvidDbspAlgebra.lean"
    assert fpath.is_file(), f"Missing Lean module: {fpath}"

    raw_src = fpath.read_text(encoding="utf-8")
    code_src = strip_lean_comments(raw_src)
    assert not re.search(r"^\s*import\s+", code_src, re.MULTILINE), (
        "ZcvidDbspAlgebra.lean must be standalone pure Lean 4 Core (no imports)"
    )
    assert not re.search(r"\bsorry\b", code_src), "ZcvidDbspAlgebra.lean contains 'sorry'"

    out = run_checked([lean, str(fpath)], "lean4:ZcvidDbspAlgebra.lean", require_empty_stderr=True)
    assert "warning:" not in out.lower(), f"Lean emitted warnings:\n{out}"
    assert "sorryAx" not in out, f"Lean depends on sorryAx:\n{out}"

    required_thms = [
        "ZcvidDbspAlgebra.dbsp_integrate_differentiate",
        "ZcvidDbspAlgebra.dbsp_differentiate_integrate",
        "ZcvidDbspAlgebra.dbsp_linear_incremental",
        "ZcvidDbspAlgebra.dbsp_bilinear_leibniz_join",
        "ZcvidDbspAlgebra.zsetEquiJoin_bilinear",
        "ZcvidDbspAlgebra.dbsp_chain_rule",
        "ZcvidDbspAlgebra.state_partition_transition_conserves_total",
        "ZcvidDbspAlgebra.snapshot_diff_patch_roundtrip",
        "ZcvidDbspAlgebra.snapshot_diff_self_empty",
        "ZcvidDbspAlgebra.snapshot_apply_empty",
    ]

    axiom_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_axiom_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    thm_axioms: dict[str, set[str]] = {}

    for line in out.splitlines():
        line_s = line.strip()
        if not line_s:
            continue
        m1 = axiom_re.match(line_s)
        m2 = no_axiom_re.match(line_s)
        if m1:
            thm = m1.group(1)
            axioms = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            assert not bad, f"{thm} uses disallowed axioms: {bad}"
            thm_axioms[thm] = axioms
        elif m2:
            thm_axioms[m2.group(1)] = set()
        else:
            raise AssertionError(f"Unexpected Lean output: {line_s}")

    for req in required_thms:
        assert req in thm_axioms, f"Missing required audited theorem `{req}`"

    all_used = sorted({ax for s in thm_axioms.values() for ax in s})
    print(
        f"[PASS] Lean 4.36.0 ZcvidDbspAlgebra.lean: {len(thm_axioms)} audited theorems, "
        f"0 warnings, 0 sorry, axioms={all_used}"
    )
    return thm_axioms


# ============================================================================
# Suite 2: Static Zero-Malloc / Zero-<stdlib.h> / Zero-Float / Zero-POSIX Audit
# ============================================================================

def suite_2_static_c11_audit() -> None:
    banned_tokens_headers = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
        "float", "double", "__int128", "__uint128_t",
    }
    banned_headers = (
        r"<\s*stdlib\.h\s*>",
        r"<\s*math\.h\s*>",
        r"<\s*unistd\.h\s*>",
        r"<\s*pthread\.h\s*>",
        r"<\s*fcntl\.h\s*>",
        r"<\s*sys/[^>]+>",
    )

    for hdr_name in ("zcvid_dbsp.h", "zcvid_table_state.h"):
        hdr = CSRC_DIR / hdr_name
        assert hdr.is_file(), f"Missing header: {hdr}"
        raw = hdr.read_text(encoding="utf-8")
        code = strip_c_comments_and_strings(raw)
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))
        bad_toks = sorted(banned_tokens_headers & tokens)
        assert not bad_toks, f"{hdr_name} contains banned tokens: {bad_toks}"
        for hpat in banned_headers:
            assert not re.search(rf"#\s*include\s*{hpat}", code), (
                f"{hdr_name} includes banned header matching {hpat}"
            )
        fp_lits = re.findall(r"\b\d+\.\d+[fFlL]?\b", code)
        assert not fp_lits, f"{hdr_name} contains floating-point literals: {fp_lits}"
        print(f"[PASS] Static C11 audit {hdr_name}: 0 malloc, 0 <stdlib.h>, 0 float, 0 POSIX, 0 __int128")

    # Also verify csrc/test_dbsp_table.c uses 0 malloc and 0 <stdlib.h>
    test_c = CSRC_DIR / "test_dbsp_table.c"
    assert test_c.is_file(), f"Missing {test_c}"
    test_code = strip_c_comments_and_strings(test_c.read_text(encoding="utf-8"))
    test_toks = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", test_code))
    bad_test_alloc = sorted(banned_tokens_headers & test_toks)
    assert not bad_test_alloc, f"test_dbsp_table.c contains banned tokens: {bad_test_alloc}"
    assert not re.search(r"#\s*include\s*<\s*stdlib\.h\s*>", test_code), (
        "test_dbsp_table.c must not include <stdlib.h>"
    )
    print("[PASS] Static C11 audit test_dbsp_table.c: 0 malloc, 0 <stdlib.h>, 0 float")

    # Verify stdlib/std/dbsp.zc has zero `mut` keyword
    dbsp_zc = STDLIB_DIR / "dbsp.zc"
    assert dbsp_zc.is_file(), f"Missing {dbsp_zc}"
    zc_code = strip_c_comments_and_strings(dbsp_zc.read_text(encoding="utf-8"))
    assert not re.search(r"\bmut\b", zc_code), "stdlib/std/dbsp.zc must be zero-mut"
    print("[PASS] Static ZC audit stdlib/std/dbsp.zc: zero `mut` keyword")


# ============================================================================
# Suite 3: Strict ISO C11 -O3 (with Benchmarks) & UBSan+ASan Execution
# ============================================================================

def suite_3_c11_tests_and_benchmarks() -> list[str]:
    cc = find_cc()
    test_src = CSRC_DIR / "test_dbsp_table.c"
    assert test_src.is_file(), f"Missing {test_src}"

    bench_lines: list[str] = []

    with tempfile.TemporaryDirectory(prefix="zc20_dbsp_") as tmpdir:
        tmp = Path(tmpdir)
        bin_o3 = tmp / "test_dbsp_o3"
        bin_san = tmp / "test_dbsp_san"

        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-UNDEBUG", f"-I{CSRC_DIR}",
                str(test_src), "-o", str(bin_o3),
            ],
            "compile:O3",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([str(bin_o3), "--bench"], "run:O3+bench", require_empty_stderr=True)
        assert "ALL ZC 2.0 DBSP & StateTable C11 tests PASSED." in out_o3
        for tag in ("[BENCH 1]", "[BENCH 2]", "[BENCH 3]", "[BENCH 4a]", "[BENCH 4b]"):
            matches = [ln.strip() for ln in out_o3.splitlines() if tag in ln]
            assert matches, f"Missing benchmark output line for {tag}"
            bench_lines.append(matches[0])

        run_checked(
            [
                cc, "-std=c11", "-O1", "-g",
                "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", str(test_src), "-o", str(bin_san),
            ],
            "compile:UBSan+ASan",
            require_empty_stderr=True,
        )
        out_san = run_checked([str(bin_san)], "run:UBSan+ASan", require_empty_stderr=True)
        assert "ALL ZC 2.0 DBSP & StateTable C11 tests PASSED." in out_san

    print("[PASS] C11 -O3 (100-tick exact oracles + 4 real benchmarks) & UBSan+ASan PASSED")
    for bl in bench_lines:
        print(f"       {bl}")
    return bench_lines


# ============================================================================
# Suite 4: stdlib/std/dbsp.zc Canonical Syntax, Formatter, and Native E2E Run
# ============================================================================

def suite_4_stdlib_dbsp_zc() -> None:
    dbsp_zc = STDLIB_DIR / "dbsp.zc"
    assert dbsp_zc.is_file(), f"Missing {dbsp_zc}"
    assert ZC_BIN.is_file(), f"Missing ZC compiler binary {ZC_BIN}"

    run_checked(
        [str(ZC_BIN), "--strict-syntax", "--check-only", "--emit-lib", str(dbsp_zc)],
        "zc:strict-syntax:dbsp.zc",
        require_empty_stderr=True,
    )
    run_checked(
        [str(ZC_BIN), "fmt", "--check", str(dbsp_zc)],
        "zc:fmt:dbsp.zc",
        require_empty_stderr=True,
    )

    e2e_src = """import "std/dbsp"

fn run_dbsp_e2e() -> i32 ! i32 {
    // 1. ZcZSet exact Abelian cancellation
    z_buf := [zeroed[ZcZSetEntry](); 32]
    z := zeroed[ZcZSet]()
    _ := zset_init(z, z_buf) ?
    _ := zset_insert(z, 7u64, 3i32) ?
    _ := zset_insert(z, 7u64, -3i32) ?
    if zset_nnz(z) != 0u32 => return Ok(1i32)

    // 2. ZcDbspGroupSum O(|Delta|) insert + update + delete
    gs_buf := [zeroed[ZcDbspGroupAggEntry](); 32]
    gs := zeroed[ZcDbspGroupSum]()
    _ := group_sum_init(gs, gs_buf) ?
    _ := group_sum_apply_one(gs, 10u64, 50i64, 1i32) ?
    _ := group_sum_apply_one(gs, 10u64, 70i64, 1i32) ?
    _ := group_sum_apply_one(gs, 10u64, 50i64, -1i32) ?
    if group_sum_get_sum(gs, 10u64) != 70i64 => return Ok(2i32)
    if group_sum_get_count(gs, 10u64) != 1i64 => return Ok(3i32)

    // 3. ZcDbspReachState cyclic bridge retraction
    r_buf := [0u8; 4096]
    r_st := zeroed[ZcDbspReachState]()
    _ := reach_init(r_st, 8u32, 32u32, r_buf) ?
    _ := reach_set_root(r_st, 0u32, true, z) ?
    _ := reach_add_edge(r_st, 0u32, 1u32, z) ?
    _ := reach_add_edge(r_st, 1u32, 2u32, z) ?
    _ := reach_add_edge(r_st, 2u32, 1u32, z) ?
    if reach_count(r_st) != 3u32 => return Ok(4i32)
    _ := reach_remove_edge(r_st, 0u32, 1u32, z) ?
    if reach_count(r_st) != 1u32 => return Ok(5i32)
    if reach_is_reachable(r_st, 1u32) => return Ok(6i32)

    // 4. ZcDbspMinMax O(log N) heap delete-min
    mm_buf := [0u8; 4096]
    mm := zeroed[ZcDbspMinMax]()
    _ := minmax_init(mm, 16u32, mm_buf) ?
    _ := minmax_upsert(mm, 1u64, 10i64) ?
    _ := minmax_upsert(mm, 2u64, 30i64) ?
    _ := minmax_upsert(mm, 3u64, 20i64) ?
    _ := minmax_delete(mm, 1u64) ?
    mn := minmax_get_min(mm) ?
    mx := minmax_get_max(mm) ?
    if mn != 20i64 => return Ok(7i32)
    if mx != 30i64 => return Ok(8i32)

    // 5. ZcStateTable partitioned state move + snapshot + restore + fork
    cols := [ZcColDesc { elem_size: 8u32, elem_align: 8u32 }]
    t_buf := [0u8; 4096]
    f_buf := [0u8; 4096]
    s_buf := [0u8; 4096]
    tbl := zeroed[ZcStateTable]()
    forked := zeroed[ZcStateTable]()
    snap := zeroed[ZcTableSnapshot]()
    _ := table_init(tbl, 16u32, 2u32, cols, t_buf) ?
    _ := table_init(forked, 16u32, 2u32, cols, f_buf) ?
    h := table_spawn(tbl, 0u32) ?
    _ := table_set_i64(tbl, h, 0u32, 100i64) ?
    _ := table_snapshot(tbl, snap, s_buf) ?
    _ := table_fork(tbl, forked) ?
    _ := table_move_state(tbl, h, 1u32) ?
    if table_state_count(tbl, 0u32) != 0u32 => return Ok(9i32)
    if table_state_count(tbl, 1u32) != 1u32 => return Ok(10i32)
    if table_state_count(forked, 0u32) != 1u32 => return Ok(11i32)
    hp := table_get_i64(tbl, h, 0u32) ?
    if hp != 100i64 => return Ok(12i32)
    _ := table_restore(tbl, snap) ?
    if !table_equal(tbl, forked) => return Ok(13i32)

    Ok(0i32)
}

pub fn main() -> i32 {
    switch run_dbsp_e2e() {
        Ok(rc) => rc,
        Err(e) => e,
    }
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_dbsp_e2e_") as tmpdir:
        tmp = Path(tmpdir)
        prog_zc = tmp / "dbsp_e2e.zc"
        prog_bin = tmp / "dbsp_e2e"
        prog_zc.write_text(e2e_src, encoding="utf-8")
        run_checked(
            [str(ZC_BIN), "--strict-syntax", "--opt", "O3", str(prog_zc), "-o", str(prog_bin)],
            "zc:compile:dbsp_e2e",
        )
        run_checked([str(prog_bin)], "zc:run:dbsp_e2e")
    print("[PASS] stdlib/std/dbsp.zc: --strict-syntax, zc fmt --check, and E2E native execution")


def main() -> int:
    suite_1_lean4_dbsp_algebra()
    suite_2_static_c11_audit()
    suite_3_c11_tests_and_benchmarks()
    suite_4_stdlib_dbsp_zc()
    print("\nALL ZC 2.0 DBSP, StateTable, and Lean 4.36.0 verification suites PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
