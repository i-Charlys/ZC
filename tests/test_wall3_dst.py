#!/usr/bin/env python3
"""Comprehensive verification suite for Wall 3 DST, ZCRUDP #3/#4, and Lean 4 Proofs (Walls 3 & 4).

Stdlib-only Python 3. Covers:
  1. Lean 4.36.0 pure Core verification (0 warnings, 0 sorry, standard axioms only) on:
       - lean4/ZcrudpMultipathFec.lean
       - lean4/ZcrudpMixedScheduler.lean
       - lean4/ZcvidSimDst.lean
       - lean4/ZcvidContractCert.lean
  2. Static zero-malloc / zero-<stdlib.h> / zero-float / zero-POSIX / zero-__int128 audit on:
       - csrc/zcvid_sim_dst.h
       - csrc/zcrudp_multipath_fec.h
       - csrc/zcrudp_mixed_scheduler.h
  3. Strict ISO C11 `-O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` and
     UBSan+ASan `-O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all -Wpedantic`
     execution of `csrc/test_sim_dst.c` (10,000 simulated hours < 1s, torn-write durability,
     ZCRUDP #3/#4 DST stress).
  4. 100-seed Swarm DST & 1-seed exact bug replay cross-process FNV-1a digest equality.
  5. Canonical ZC syntax (`--strict-syntax`, `zc fmt --check`) and end-to-end execution of
     `stdlib/std/sim.zc`.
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
    # Remove Lean line comments (-- ...) and block comments (/- ... -/)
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
# Suite 1: Lean 4.36.0 Pure Core Verification (All 4 Modules)
# ============================================================================

def suite_1_lean4_proofs() -> dict[str, int]:
    lean = find_lean4()
    modules: list[tuple[str, list[str]]] = [
        (
            "ZcrudpMultipathFec.lean",
            [
                "ZcrudpMultipathFec.joint_cauchy_dominates_dup2x",
                "ZcrudpMultipathFec.constructive_cauchy_beats_dup2x",
                "ZcrudpMultipathFec.commonShockMiss_mono_left",
                "ZcrudpMultipathFec.deadline_feasibility_sound",
                "ZcrudpMultipathFec.split_conservation",
            ],
        ),
        (
            "ZcrudpMixedScheduler.lean",
            [
                "ZcrudpMixedScheduler.horizontal_deviation_bound",
                "ZcrudpMixedScheduler.wc_delay_ceil_sound",
                "ZcrudpMixedScheduler.token_reserve_isolation",
                "ZcrudpMixedScheduler.crit_never_blocked_by_low",
                "ZcrudpMixedScheduler.optimal_frame_drop_soundness",
            ],
        ),
        (
            "ZcvidSimDst.lean",
            [
                "ZcvidSimDst.min_event_unique",
                "ZcvidSimDst.heap_extract_min_determinism",
                "ZcvidSimDst.virtual_clock_monotone",
                "ZcvidSimDst.virtual_clock_monotone_trace",
                "ZcvidSimDst.fsync_durability_across_crash",
                "ZcvidSimDst.crash_preserves_clean_sectors",
                "ZcvidSimDst.fsync_then_unfsynced_other_sector_survives",
            ],
        ),
        (
            "ZcvidContractCert.lean",
            [
                "ZcvidContractCert.farkas_upper_sound",
                "ZcvidContractCert.cgCut_sound",
                "ZcvidContractCert.checkCgCutCert_sound",
                "ZcvidContractCert.cgCut_closes_integrality_gap_example",
                "ZcvidContractCert.inductive_inv_sound",
                "ZcvidContractCert.decreases_terminates",
                "ZcvidContractCert.decreases_no_infinite_trace",
                "ZcvidContractCert.contract_chain_sound",
            ],
        ),
    ]

    axiom_counts: dict[str, int] = {}
    axiom_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_axiom_re = re.compile(r"^'([^']+)' does not depend on any axioms$")

    for fname, required_thms in modules:
        fpath = LEAN_DIR / fname
        assert fpath.is_file(), f"Missing Lean module: {fpath}"
        raw_src = fpath.read_text(encoding="utf-8")
        code_src = strip_lean_comments(raw_src)
        assert not re.search(r"^\s*import\s+", code_src, re.MULTILINE), (
            f"{fname} must be standalone pure Lean 4 Core (no imports)"
        )
        assert not re.search(r"\bsorry\b", code_src), f"{fname} contains 'sorry'"

        out = run_checked([lean, str(fpath)], f"lean4:{fname}", require_empty_stderr=True)
        assert "warning:" not in out.lower(), f"{fname} emitted warnings:\n{out}"
        assert "sorryAx" not in out, f"{fname} depends on sorryAx:\n{out}"

        printed_thms: set[str] = set()
        for line in out.splitlines():
            line_s = line.strip()
            if not line_s:
                continue
            m1 = axiom_re.match(line_s)
            m2 = no_axiom_re.match(line_s)
            if m1:
                thm_name = m1.group(1)
                axioms = {a.strip() for a in m1.group(2).split(",") if a.strip()}
                bad = axioms - ALLOWED_AXIOMS
                assert not bad, f"{fname}:{thm_name} uses disallowed axioms: {bad}"
                printed_thms.add(thm_name)
            elif m2:
                printed_thms.add(m2.group(1))
            else:
                raise AssertionError(f"Unexpected Lean output in {fname}: {line_s}")

        for req in required_thms:
            assert req in printed_thms, f"{fname} missing required audited theorem `{req}`"
        axiom_counts[fname] = len(printed_thms)
        print(f"[PASS] Lean 4.36.0 {fname}: {len(printed_thms)} audited theorems, 0 warnings, 0 sorry")

    return axiom_counts


# ============================================================================
# Suite 2: Static Zero-Malloc / Zero-<stdlib.h> / Zero-Float / Zero-POSIX Audit
# ============================================================================

def suite_2_static_c11_audit() -> None:
    banned_tokens = {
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
    audited_headers = (
        CSRC_DIR / "zcvid_sim_dst.h",
        CSRC_DIR / "zcrudp_multipath_fec.h",
        CSRC_DIR / "zcrudp_mixed_scheduler.h",
    )

    for hdr in audited_headers:
        assert hdr.is_file(), f"Missing header: {hdr}"
        raw = hdr.read_text(encoding="utf-8")
        code = strip_c_comments_and_strings(raw)
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))
        bad_toks = sorted(banned_tokens & tokens)
        assert not bad_toks, f"{hdr.name} contains banned tokens: {bad_toks}"
        for hpat in banned_headers:
            assert not re.search(rf"#\s*include\s*{hpat}", code), (
                f"{hdr.name} includes banned header matching {hpat}"
            )
        # Check for floating-point literals (e.g. 1.0, 0.5f) in stripped code
        fp_lits = re.findall(r"\b\d+\.\d+[fFlL]?\b", code)
        assert not fp_lits, f"{hdr.name} contains floating-point literals: {fp_lits}"
        print(f"[PASS] Static C11 audit {hdr.name}: 0 malloc, 0 <stdlib.h>, 0 float, 0 POSIX, 0 __int128")


# ============================================================================
# Suite 3 & 4: Strict ISO C11 -O3 & UBSan+ASan + 100-Seed Swarm + 1-Seed Replay
# ============================================================================

def suite_3_and_4_c11_and_swarm_dst() -> None:
    cc = find_cc()
    test_src = CSRC_DIR / "test_sim_dst.c"
    assert test_src.is_file(), f"Missing {test_src}"

    with tempfile.TemporaryDirectory(prefix="zc_wall3_dst_") as tmpdir:
        tmp = Path(tmpdir)
        bin_o3 = tmp / "test_sim_dst_o3"
        bin_san = tmp / "test_sim_dst_san"

        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-UNDEBUG", f"-I{CSRC_DIR}",
                str(test_src), "-o", str(bin_o3),
            ],
            "compile:O3",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([str(bin_o3)], "run:O3", require_empty_stderr=True)
        assert "ALL Wall 3 DST & ZCRUDP #3/#4 C11 tests PASSED." in out_o3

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
        assert "ALL Wall 3 DST & ZCRUDP #3/#4 C11 tests PASSED." in out_san

        # Verify bit-exact FNV-1a trace digests match between -O3 and UBSan+ASan!
        dig_o3 = re.findall(r"FNV-1a=(0x[0-9a-f]{16})", out_o3)
        dig_san = re.findall(r"FNV-1a=(0x[0-9a-f]{16})", out_san)
        assert len(dig_o3) >= 2 and dig_o3 == dig_san, (
            f"Trace digest mismatch between -O3 ({dig_o3}) and UBSan+ASan ({dig_san})"
        )
        print(f"[PASS] C11 -O3 & UBSan+ASan: identical FNV-1a digests {dig_o3}")

        # 100-seed Swarm DST cross-process determinism
        sw1 = run_checked([str(bin_o3), "--swarm-seeds", "100"], "swarm:100:run1", require_empty_stderr=True).strip()
        sw2 = run_checked([str(bin_o3), "--swarm-seeds", "100"], "swarm:100:run2", require_empty_stderr=True).strip()
        assert "SWARM_SEEDS=100 VIOLATIONS=0" in sw1
        assert sw1 == sw2, f"100-seed Swarm DST not deterministic:\n  {sw1}\n  {sw2}"
        print(f"[PASS] 100-seed Swarm DST: {sw1}")

        # 1-seed exact bug replay cross-process determinism
        rep1 = run_checked([str(bin_o3), "--replay-seed", "3", "--bug"], "replay:bug:run1", require_empty_stderr=True).strip()
        rep2 = run_checked([str(bin_san), "--replay-seed", "3", "--bug"], "replay:bug:san", require_empty_stderr=True).strip()
        assert "VIOLATION=1" in rep1
        assert rep1 == rep2, f"1-seed bug replay mismatch:\n  {rep1}\n  {rep2}"
        print(f"[PASS] 1-seed exact bug replay (-O3 == UBSan+ASan): {rep1}")

        # Fixed WAL on the exact same failing seed=3 has 0 violations
        fix1 = run_checked([str(bin_o3), "--replay-seed", "3"], "replay:fixed", require_empty_stderr=True).strip()
        assert "VIOLATION=0" in fix1
        print(f"[PASS] 1-seed fixed WAL replay: {fix1}")


# ============================================================================
# Suite 5: stdlib/std/sim.zc Canonical Syntax, Formatter, and E2E Run
# ============================================================================

def suite_5_stdlib_sim_zc() -> None:
    sim_zc = STDLIB_DIR / "sim.zc"
    assert sim_zc.is_file(), f"Missing {sim_zc}"
    assert ZC_BIN.is_file(), f"Missing ZC compiler binary {ZC_BIN}"

    run_checked(
        [str(ZC_BIN), "--strict-syntax", "--check-only", "--emit-lib", str(sim_zc)],
        "zc:strict-syntax:sim.zc",
        require_empty_stderr=True,
    )
    run_checked(
        [str(ZC_BIN), "fmt", "--check", str(sim_zc)],
        "zc:fmt:sim.zc",
        require_empty_stderr=True,
    )

    # Compile & execute an end-to-end ZC harness importing std/sim
    e2e_src = """import "std/sim"

fn run_sim_check() -> i32 ! i32 {
    w := zeroed[ZcSimWorld]()
    _ := sim_init(w, 0x12345678u64, 4u16) ?
    _ := sim_schedule_timer(w, 0u16, 1000000000u64, 42u32, 7u32) ?
    payload := [1u8, 2u8, 3u8, 4u8]
    _ := sim_net_send(w, 0u16, 1u16, 99u32, payload) ?
    ev1 := sim_step(w) ?
    ev2 := sim_step(w) ?
    now := sim_now_ns(w)
    dig := sim_trace_digest(w)
    if ev1.tag != 99u32 => return Ok(1i32)
    if ev2.tag != 42u32 => return Ok(2i32)
    if now != 1000000000u64 => return Ok(3i32)
    if dig == 0u64 => return Ok(4i32)
    Ok(0i32)
}

pub fn main() -> i32 {
    switch run_sim_check() {
        Ok(rc) => rc,
        Err(e) => e,
    }
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_sim_e2e_") as tmpdir:
        tmp = Path(tmpdir)
        prog_zc = tmp / "sim_e2e.zc"
        prog_bin = tmp / "sim_e2e"
        prog_zc.write_text(e2e_src, encoding="utf-8")
        run_checked(
            [str(ZC_BIN), "--strict-syntax", "--opt", "O3", str(prog_zc), "-o", str(prog_bin)],
            "zc:compile:sim_e2e",
        )
        run_checked([str(prog_bin)], "zc:run:sim_e2e")
    print("[PASS] stdlib/std/sim.zc: --strict-syntax, zc fmt --check, and E2E native execution")


def main() -> int:
    suite_1_lean4_proofs()
    suite_2_static_c11_audit()
    suite_3_and_4_c11_and_swarm_dst()
    suite_5_stdlib_sim_zc()
    print("\nALL Wall 3 DST, ZCRUDP #3/#4, and Lean 4 (Walls 3 & 4) verification suites PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
