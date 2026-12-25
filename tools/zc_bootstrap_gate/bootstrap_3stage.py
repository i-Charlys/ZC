#!/usr/bin/env python3
"""3-Stage Bootstrap Gate for ZC (`compiler_zc/zc1.zc`).

Runs the complete, honest, zero-float bootstrap verification pipeline:
  1. Kill-Switch Guard (`tBudgetNoneDisables`):
     - Fail-closed policy check: refuses execution if `strict_syntax` is disabled
       or `check_budget` is None/<=0 (no silent bypass of static checks).
     - Live E4002 probe across Stage 0 (`bin/zc`), Stage 1 (`zc1`), and Stage 2 (`zc2`)
       confirming legacy syntax (`let`, `::`) is rejected at every stage.
  2. Stage 0 (`bin/zc`) -> Stage 1 (`zc1`):
     - Verifies `zc fmt --check compiler_zc/zc1.zc` and compiles `zc1.zc` under
       `--strict-syntax -O3` into a fresh temporary directory (zero repo pollution).
  3. Stage 1 (`zc1`) -> Stage 2 (`zc2.c` -> `zc2`) -> Stage 3 (`zc3.c`):
     - Runs Stage 1 self-compile twice (Run A & Run B) to verify bit-exact
       determinism: `sha256(zc2_runA.c) == sha256(zc2_runB.c)`.
     - Compiles `zc2_runA.c` with strict C11 (`-std=c11 -O3 -Wall -Wextra -UNDEBUG`).
     - Runs Stage 2 self-compile twice (Run A & Run B) to verify bit-exact
       determinism: `sha256(zc3_runA.c) == sha256(zc3_runB.c)`.
     - Reports **100% honestly** whether full `sha256(zc2.c) == sha256(zc3.c)`
       holds today, or records the exact remaining gap in `PassGraveyard`.
  4. Supported `.zc` Corpus Verification (Stage 1 & Stage 2):
     - Compiles a canonical corpus of real `.zc` programs with Stage 1 (Run A & B)
       and Stage 2, verifying determinism, Stage1==Stage2 C11 fixed point, strict
       C11 compilation (`-Werror`), and exact runtime output parity.

Invariants:
  - Pure Python stdlib only.
  - Strictly zero floats (all durations are integer nanoseconds via `time.monotonic_ns()`).
  - Automatic cleanup of all temporary build artifacts via `tempfile.TemporaryDirectory`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

THIS_DIR = Path(__file__).resolve().parent
ZC_REPO_ROOT = THIS_DIR.parent.parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from pass_graveyard import PassGraveyard, assert_no_floats

BIN_ZC = ZC_REPO_ROOT / "bin" / "zc"
ZC1_SRC = ZC_REPO_ROOT / "compiler_zc" / "zc1.zc"
STDLIB_DIR = ZC_REPO_ROOT / "stdlib"
CSRC_DIR = ZC_REPO_ROOT / "csrc"


class GateGuardViolation(RuntimeError):
    """Raised fail-closed when a required bootstrap guard is disabled or bypassed."""


@dataclass(frozen=True)
class GatePolicy:
    """Fail-closed gate policy enforcing `tBudgetNoneDisables`."""

    strict_syntax: bool = True
    check_budget: Optional[int] = 1000
    require_determinism: bool = True
    require_fmt_clean: bool = True


def enforce_tbudget_none_disables(policy: GatePolicy) -> None:
    """Enforce the `tBudgetNoneDisables` kill-switch guard (fail-closed).

    If `check_budget` is None or <= 0, or if `strict_syntax` is False/None,
    or if `require_determinism` is False, the gate MUST reject rather than
    silently skipping verification checks.
    """
    if policy.check_budget is None or isinstance(policy.check_budget, bool) or policy.check_budget <= 0:
        raise GateGuardViolation(
            "tBudgetNoneDisables: check_budget is None or <= 0; refusing to bypass bootstrap checks"
        )
    if policy.strict_syntax is not True:
        raise GateGuardViolation(
            "tBudgetNoneDisables: strict_syntax cannot be disabled in bootstrap gate"
        )
    if policy.require_determinism is not True:
        raise GateGuardViolation(
            "tBudgetNoneDisables: determinism verification cannot be disabled in bootstrap gate"
        )


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _detect_cc() -> str:
    for env_key in ("ZC_CC", "CC"):
        val = os.environ.get(env_key, "").strip()
        if val:
            found = shutil.which(val)
            if found:
                return found
    for candidate in ("gcc", "clang", "cc"):
        found = shutil.which(candidate)
        if found:
            return found
    raise RuntimeError("No C11 compiler (gcc/clang/cc) found in PATH")


def _parse_zc1_stats(stdout: str) -> Dict[str, int]:
    stats: Dict[str, int] = {}
    for tok in stdout.strip().split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            try:
                stats[k] = int(v)
            except ValueError:
                pass
    return stats


def _cc_compile_c11(
    cc: str,
    c_path: Path,
    out_exe: Path,
    *,
    werror: bool = False,
    include_dirs: Sequence[Path] = (),
) -> subprocess.CompletedProcess[str]:
    cmd = [
        cc,
        "-std=c11",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Wno-unused-function",
        "-UNDEBUG",
    ]
    if werror:
        cmd.append("-Werror")
    for inc in include_dirs:
        cmd.append(f"-I{inc}")
    cmd.extend([str(c_path), "-o", str(out_exe)])
    return subprocess.run(cmd, capture_output=True, text=True, timeout=120)


# Canonical self-contained `.zc` corpus supported by zc1 & zc2
CORPUS_PROGRAMS: Tuple[Tuple[str, str, str], ...] = (
    (
        "fib_inclusive",
        """\
fn fib_iter(n: i64) -> i64 {
    a := 0
    b := 1
    for _i in 0..n {
        t := a + b
        a = b
        b = t
    }
    a
}

fn sum_inclusive(n: i64) -> i64 {
    acc := 0
    for i in 0..=n {
        acc += i
    }
    acc
}

fn main() -> i32 {
    f20 := fib_iter(20)
    s100 := sum_inclusive(100)
    print_i64("fib20", f20)
    print_i64("sum100", s100)
    cold if f20 != 6765 || s100 != 5050 => return 1i32
    0i32
}
""",
        "fib20: 6765\nsum100: 5050\n",
    ),
    (
        "struct_ref_enum_switch",
        """\
enum Mode: u8 {
    Idle = 0
    Active = 1
    Done = 2
}

struct Counter {
    mode: Mode
    total: i64
}

fn step(c: &Counter, delta: i64) {
    c.total += delta
    if c.total >= 30 {
        c.mode = Mode.Done
    } else {
        c.mode = Mode.Active
    }
}

fn mode_weight(m: Mode) -> i64 {
    switch m {
        Mode.Idle => 0
        Mode.Active => 10
        Mode.Done => 100
    }
}

fn main() -> i32 {
    c := Counter { mode: Mode.Idle, total: 0 }
    step(&c, 12)
    step(&c, 20)
    ans := c.total + mode_weight(c.mode)
    print_i64("counter_ans", ans)
    cold if ans != 132 => return 1i32
    0i32
}
""",
        "counter_ans: 132\n",
    ),
    (
        "flags_bytestr_slice",
        """\
flags Caps: u8 {
    Read
    Write
    Exec
    None = 0
    RW = Read | Write
}

fn prefix_match(hay: const u8[], pre: const u8[]) -> bool {
    if hay.len < pre.len {
        return false
    }
    for i in 0..pre.len {
        if hay[i] != pre[i] {
            return false
        }
    }
    true
}

fn main() -> i32 {
    caps: Caps := Caps.Read | Caps.Write
    cold if caps != Caps.RW || !caps.has(Caps.Read) => return 1i32
    tag := b"ZC_BOOT"
    cold if tag.len != 7 || !prefix_match(tag, b"ZC_") => return 2i32
    print_i64("caps_bits", i64(caps.bits()))
    0i32
}
""",
        "caps_bits: 3\n",
    ),
)

LEGACY_PROBES: Tuple[Tuple[str, str], ...] = (
    ("legacy_let", "fn main() -> i32 {\n    let x := 1\n    0i32\n}\n"),
    ("legacy_coloncolon", "fn main() -> i32 {\n    x := Foo::Bar\n    0i32\n}\n"),
)


def _probe_strict_syntax_guard(
    stage_label: str,
    cmd_builder: Any,
    tmp: Path,
    graveyard: PassGraveyard,
) -> Dict[str, Any]:
    """Verify a compiler stage rejects all legacy syntax probes with E4002."""
    probe_results: List[Dict[str, Any]] = []
    all_rejected = True
    for name, src in LEGACY_PROBES:
        probe_path = tmp / f"probe_{stage_label}_{name}.zc"
        probe_path.write_text(src, encoding="utf-8")
        cmd = cmd_builder(probe_path)
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        combined = proc.stdout + "\n" + proc.stderr
        rejected = proc.returncode != 0
        has_e4002 = "E4002" in combined
        ok = rejected and has_e4002
        if not ok:
            all_rejected = False
            graveyard.record_dead_end(
                "guard_violation",
                {"stage": stage_label, "probe": name, "returncode": proc.returncode},
                pass_name="strict_syntax_guard",
                reason=f"Stage {stage_label} failed to reject {name} with E4002",
            )
        probe_results.append(
            {
                "probe": name,
                "returncode": proc.returncode,
                "rejected": rejected,
                "has_e4002": has_e4002,
                "passed": ok,
            }
        )
    return {
        "stage": stage_label,
        "all_rejected_with_e4002": all_rejected,
        "probes": probe_results,
    }


def _test_kill_switch_policy_selfcheck() -> Dict[str, Any]:
    """Verify `enforce_tbudget_none_disables` fails closed on every bypass attempt."""
    cases = [
        ("budget_none", GatePolicy(strict_syntax=True, check_budget=None, require_determinism=True)),
        ("budget_zero", GatePolicy(strict_syntax=True, check_budget=0, require_determinism=True)),
        ("budget_negative", GatePolicy(strict_syntax=True, check_budget=-5, require_determinism=True)),
        ("strict_syntax_false", GatePolicy(strict_syntax=False, check_budget=100, require_determinism=True)),
        ("determinism_false", GatePolicy(strict_syntax=True, check_budget=100, require_determinism=False)),
    ]
    rejected_cases: List[str] = []
    for label, bad_policy in cases:
        try:
            enforce_tbudget_none_disables(bad_policy)
        except GateGuardViolation:
            rejected_cases.append(label)
        else:
            raise AssertionError(f"Kill-switch guard failed to reject invalid policy case: {label}")
    # Also verify valid policy passes
    enforce_tbudget_none_disables(GatePolicy())
    return {
        "tBudgetNoneDisables_enforced": True,
        "bypass_cases_rejected": len(rejected_cases),
        "bypass_cases_total": len(cases),
        "rejected_case_names": rejected_cases,
    }


def run_bootstrap_gate(
    *,
    policy: Optional[GatePolicy] = None,
    graveyard_path: Optional[Path] = None,
) -> Dict[str, Any]:
    """Run the full 3-stage bootstrap gate, corpus check, determinism & guard checks."""
    active_policy = policy if policy is not None else GatePolicy()
    enforce_tbudget_none_disables(active_policy)

    if not BIN_ZC.is_file():
        raise FileNotFoundError(f"Stage-0 compiler not found: {BIN_ZC}")
    if not ZC1_SRC.is_file():
        raise FileNotFoundError(f"Stage-1 source not found: {ZC1_SRC}")

    cc = _detect_cc()
    graveyard = PassGraveyard(graveyard_path)
    t_total_start = time.monotonic_ns()
    zc1_src_sha256 = _sha256_file(ZC1_SRC)
    exe_suffix = ".exe" if sys.platform == "win32" else ""

    kill_switch_policy = _test_kill_switch_policy_selfcheck()

    with tempfile.TemporaryDirectory(prefix="zc_bootstrap_3stage_") as td:
        tmp = Path(td)

        # ------------------------------------------------------------------
        # Stage 0: fmt --check + compile compiler_zc/zc1.zc -> zc1_stage1
        # ------------------------------------------------------------------
        fmt_proc = subprocess.run(
            [sys.executable, "-B", str(BIN_ZC), "fmt", "--check", str(ZC1_SRC)],
            capture_output=True,
            text=True,
            timeout=60,
        )
        fmt_clean = fmt_proc.returncode == 0
        if active_policy.require_fmt_clean and not fmt_clean:
            graveyard.record_dead_end(
                "guard_violation",
                {"stage": "stage0_fmt", "zc1_src_sha256": zc1_src_sha256},
                pass_name="zc_fmt_check",
                reason="compiler_zc/zc1.zc failed `zc fmt --check`",
            )

        guard_s0 = _probe_strict_syntax_guard(
            "stage0_bin_zc",
            lambda p: [sys.executable, "-B", str(BIN_ZC), "--strict-syntax", "--check-only", str(p)],
            tmp,
            graveyard,
        )

        zc1_bin = tmp / f"zc1_stage1{exe_suffix}"
        t_s0_start = time.monotonic_ns()
        s0_proc = subprocess.run(
            [
                sys.executable,
                "-B",
                str(BIN_ZC),
                "--strict-syntax",
                "--opt",
                "O3",
                str(ZC1_SRC),
                "-o",
                str(zc1_bin),
            ],
            capture_output=True,
            text=True,
            timeout=120,
        )
        t_s0_ns = time.monotonic_ns() - t_s0_start
        if s0_proc.returncode != 0 or not zc1_bin.is_file():
            graveyard.record_dead_end(
                "rejected_lowering",
                {"stage": "stage0_to_stage1", "zc1_src_sha256": zc1_src_sha256},
                pass_name="stage0_bin_zc",
                reason=f"Stage-0 build of zc1.zc failed (rc={s0_proc.returncode})",
                counterexample={"stderr": s0_proc.stderr[:500]},
            )
            raise RuntimeError(f"Stage-0 build of zc1.zc failed:\n{s0_proc.stdout}\n{s0_proc.stderr}")

        # Stage-1 strict-syntax live probe
        guard_s1 = _probe_strict_syntax_guard(
            "stage1_zc1",
            lambda p: [str(zc1_bin), "--check", str(p), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
            tmp,
            graveyard,
        )

        # ------------------------------------------------------------------
        # Stage 1 -> Stage 2: zc1 compiles compiler_zc/zc1.zc twice (Run A & B)
        # ------------------------------------------------------------------
        zc2_a_c = tmp / "zc2_runA.c"
        zc2_b_c = tmp / "zc2_runB.c"

        t_s1a_start = time.monotonic_ns()
        r_s1a = subprocess.run(
            [str(zc1_bin), str(ZC1_SRC), str(zc2_a_c), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
            capture_output=True,
            text=True,
            timeout=120,
        )
        t_s1a_ns = time.monotonic_ns() - t_s1a_start

        t_s1b_start = time.monotonic_ns()
        r_s1b = subprocess.run(
            [str(zc1_bin), str(ZC1_SRC), str(zc2_b_c), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
            capture_output=True,
            text=True,
            timeout=120,
        )
        t_s1b_ns = time.monotonic_ns() - t_s1b_start

        s1_selfcompile_ok = (
            r_s1a.returncode == 0
            and r_s1b.returncode == 0
            and zc2_a_c.is_file()
            and zc2_b_c.is_file()
        )
        s1_stats = _parse_zc1_stats(r_s1a.stdout) if s1_selfcompile_ok else {}
        zc2_runA_sha256: Optional[str] = _sha256_file(zc2_a_c) if zc2_a_c.is_file() else None
        zc2_runB_sha256: Optional[str] = _sha256_file(zc2_b_c) if zc2_b_c.is_file() else None
        s1_deterministic = (
            s1_selfcompile_ok
            and zc2_runA_sha256 is not None
            and zc2_runA_sha256 == zc2_runB_sha256
        )

        # ------------------------------------------------------------------
        # Stage 2 -> Stage 3: compile zc2_runA.c -> zc2_bin, then zc2 compiles zc1.zc twice
        # ------------------------------------------------------------------
        zc2_bin = tmp / f"zc2_stage2{exe_suffix}"
        zc3_a_c = tmp / "zc3_runA.c"
        zc3_b_c = tmp / "zc3_runB.c"

        s2_c11_ok = False
        s2_selfcompile_ok = False
        s2_deterministic = False
        s2_stats: Dict[str, int] = {}
        zc3_runA_sha256: Optional[str] = None
        zc3_runB_sha256: Optional[str] = None
        t_s2_cc_ns = 0
        t_s2a_ns = 0
        t_s2b_ns = 0
        guard_s2: Optional[Dict[str, Any]] = None
        remaining_gap: Optional[str] = None

        if not s1_selfcompile_ok:
            remaining_gap = (
                f"Stage-1 zc1 failed to compile compiler_zc/zc1.zc "
                f"(rcA={r_s1a.returncode}, rcB={r_s1b.returncode}): {(r_s1a.stdout + r_s1a.stderr)[:300]}"
            )
            graveyard.record_dead_end(
                "bootstrap_mismatch",
                {"stage": "stage1_selfcompile", "zc1_src_sha256": zc1_src_sha256},
                pass_name="zc1_selfcompile",
                reason=remaining_gap,
            )
        else:
            t_cc_start = time.monotonic_ns()
            cc_s2 = _cc_compile_c11(cc, zc2_a_c, zc2_bin, werror=False, include_dirs=(CSRC_DIR,))
            t_s2_cc_ns = time.monotonic_ns() - t_cc_start
            s2_c11_ok = cc_s2.returncode == 0 and zc2_bin.is_file()

            if not s2_c11_ok:
                remaining_gap = f"Stage-2 C11 compile of zc2.c failed: {cc_s2.stderr[:300]}"
                graveyard.record_dead_end(
                    "bootstrap_mismatch",
                    {"stage": "stage2_cc", "zc2_sha256": zc2_runA_sha256},
                    pass_name="c11_backend",
                    reason=remaining_gap,
                )
            else:
                guard_s2 = _probe_strict_syntax_guard(
                    "stage2_zc2",
                    lambda p: [str(zc2_bin), "--check", str(p), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
                    tmp,
                    graveyard,
                )

                t_s2a_start = time.monotonic_ns()
                r_s2a = subprocess.run(
                    [str(zc2_bin), str(ZC1_SRC), str(zc3_a_c), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                t_s2a_ns = time.monotonic_ns() - t_s2a_start

                t_s2b_start = time.monotonic_ns()
                r_s2b = subprocess.run(
                    [str(zc2_bin), str(ZC1_SRC), str(zc3_b_c), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                t_s2b_ns = time.monotonic_ns() - t_s2b_start

                s2_selfcompile_ok = (
                    r_s2a.returncode == 0
                    and r_s2b.returncode == 0
                    and zc3_a_c.is_file()
                    and zc3_b_c.is_file()
                )
                s2_stats = _parse_zc1_stats(r_s2a.stdout) if s2_selfcompile_ok else {}
                zc3_runA_sha256 = _sha256_file(zc3_a_c) if zc3_a_c.is_file() else None
                zc3_runB_sha256 = _sha256_file(zc3_b_c) if zc3_b_c.is_file() else None
                s2_deterministic = (
                    s2_selfcompile_ok
                    and zc3_runA_sha256 is not None
                    and zc3_runA_sha256 == zc3_runB_sha256
                )
                if not s2_selfcompile_ok:
                    remaining_gap = (
                        f"Stage-2 zc2 failed to compile compiler_zc/zc1.zc "
                        f"(rcA={r_s2a.returncode}, rcB={r_s2b.returncode}): {(r_s2a.stdout + r_s2a.stderr)[:300]}"
                    )

        stage2_eq_stage3 = (
            s1_selfcompile_ok
            and s2_selfcompile_ok
            and s1_deterministic
            and s2_deterministic
            and zc2_runA_sha256 is not None
            and zc2_runA_sha256 == zc3_runA_sha256
        )
        if not stage2_eq_stage3 and remaining_gap is None:
            remaining_gap = (
                f"SHA-256 mismatch between zc2.c ({zc2_runA_sha256}) and zc3.c ({zc3_runA_sha256})"
            )
            graveyard.record_dead_end(
                "bootstrap_mismatch",
                {
                    "stage": "stage2_vs_stage3",
                    "zc2_sha256": zc2_runA_sha256,
                    "zc3_sha256": zc3_runA_sha256,
                },
                pass_name="bootstrap_fixed_point",
                reason=remaining_gap,
            )

        # ------------------------------------------------------------------
        # Supported `.zc` Corpus Verification (Stage 1 Run A/B + Stage 2)
        # ------------------------------------------------------------------
        corpus_results: List[Dict[str, Any]] = []
        corpus_all_passed = True
        for name, src, expected_stdout in CORPUS_PROGRAMS:
            zc_file = tmp / f"corpus_{name}.zc"
            zc_file.write_text(src, encoding="utf-8")
            s1_c_a = tmp / f"corpus_{name}_s1A.c"
            s1_c_b = tmp / f"corpus_{name}_s1B.c"
            s2_c = tmp / f"corpus_{name}_s2.c"
            exe_path = tmp / f"corpus_{name}_exe{exe_suffix}"

            p1a = subprocess.run(
                [str(zc1_bin), str(zc_file), str(s1_c_a), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
                capture_output=True,
                text=True,
                timeout=60,
            )
            p1b = subprocess.run(
                [str(zc1_bin), str(zc_file), str(s1_c_b), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
                capture_output=True,
                text=True,
                timeout=60,
            )
            s1_ok = p1a.returncode == 0 and p1b.returncode == 0 and s1_c_a.is_file() and s1_c_b.is_file()
            sha_s1a = _sha256_file(s1_c_a) if s1_c_a.is_file() else None
            sha_s1b = _sha256_file(s1_c_b) if s1_c_b.is_file() else None
            det_ok = s1_ok and sha_s1a == sha_s1b

            sha_s2: Optional[str] = None
            s1_eq_s2 = False
            if s2_c11_ok:
                p2 = subprocess.run(
                    [str(zc2_bin), str(zc_file), str(s2_c), "--strict-syntax", "--stdlib-dir", str(STDLIB_DIR)],
                    capture_output=True,
                    text=True,
                    timeout=60,
                )
                if p2.returncode == 0 and s2_c.is_file():
                    sha_s2 = _sha256_file(s2_c)
                    s1_eq_s2 = sha_s1a == sha_s2

            run_ok = False
            actual_stdout = ""
            if s1_ok:
                cc_p = _cc_compile_c11(cc, s1_c_a, exe_path, werror=True)
                if cc_p.returncode == 0:
                    run_p = subprocess.run([str(exe_path)], capture_output=True, text=True, timeout=30)
                    actual_stdout = run_p.stdout
                    run_ok = run_p.returncode == 0 and actual_stdout == expected_stdout

            item_pass = s1_ok and det_ok and run_ok and (s1_eq_s2 if s2_c11_ok else True)
            if not item_pass:
                corpus_all_passed = False
                graveyard.record_dead_end(
                    "rejected_lowering",
                    {"corpus": name, "sha_s1a": sha_s1a, "sha_s2": sha_s2},
                    pass_name="corpus_verify",
                    reason=f"Corpus item {name} failed (s1_ok={s1_ok}, det_ok={det_ok}, run_ok={run_ok}, s1_eq_s2={s1_eq_s2})",
                )
            corpus_results.append(
                {
                    "name": name,
                    "s1_ok": s1_ok,
                    "determinism_ok": det_ok,
                    "s1_eq_s2": s1_eq_s2,
                    "c11_werror_and_run_ok": run_ok,
                    "sha256_s1_runA": sha_s1a,
                    "sha256_s1_runB": sha_s1b,
                    "sha256_s2": sha_s2,
                    "passed": item_pass,
                }
            )

        t_total_ns = time.monotonic_ns() - t_total_start

        all_guards_ok = (
            kill_switch_policy["tBudgetNoneDisables_enforced"]
            and guard_s0["all_rejected_with_e4002"]
            and guard_s1["all_rejected_with_e4002"]
            and (guard_s2["all_rejected_with_e4002"] if guard_s2 is not None else True)
        )
        overall_pass = (
            fmt_clean
            and all_guards_ok
            and s1_deterministic
            and s2_deterministic
            and stage2_eq_stage3
            and corpus_all_passed
        )

        report: Dict[str, Any] = {
            "status": "PASS" if overall_pass else "FAIL",
            "honest_fixed_point_status": (
                "FULL_STAGE2_EQ_STAGE3_BIT_IDENTICAL"
                if stage2_eq_stage3
                else "SUBSET_ONLY_GAP_REMAINS"
            ),
            "stage2_eq_stage3": stage2_eq_stage3,
            "remaining_gap": remaining_gap,
            "cc": cc,
            "zc1_src_sha256": zc1_src_sha256,
            "fmt_check_clean": fmt_clean,
            "stage0_to_stage1": {
                "passed": True,
                "wall_ns": t_s0_ns,
            },
            "stage1_to_stage2": {
                "selfcompile_ok": s1_selfcompile_ok,
                "determinism_runA_eq_runB": s1_deterministic,
                "sha256_zc2_runA": zc2_runA_sha256,
                "sha256_zc2_runB": zc2_runB_sha256,
                "out_bytes": s1_stats.get("out_bytes", zc2_a_c.stat().st_size if zc2_a_c.is_file() else 0),
                "tokens": s1_stats.get("tokens", 0),
                "fns_total": s1_stats.get("fns_total", 0),
                "zc1_compile_ns": s1_stats.get("compile_ns", 0),
                "wall_runA_ns": t_s1a_ns,
                "wall_runB_ns": t_s1b_ns,
            },
            "stage2_to_stage3": {
                "c11_build_ok": s2_c11_ok,
                "c11_build_wall_ns": t_s2_cc_ns,
                "selfcompile_ok": s2_selfcompile_ok,
                "determinism_runA_eq_runB": s2_deterministic,
                "sha256_zc3_runA": zc3_runA_sha256,
                "sha256_zc3_runB": zc3_runB_sha256,
                "out_bytes": s2_stats.get("out_bytes", zc3_a_c.stat().st_size if zc3_a_c.is_file() else 0),
                "tokens": s2_stats.get("tokens", 0),
                "fns_total": s2_stats.get("fns_total", 0),
                "zc2_compile_ns": s2_stats.get("compile_ns", 0),
                "wall_runA_ns": t_s2a_ns,
                "wall_runB_ns": t_s2b_ns,
            },
            "corpus": {
                "total": len(corpus_results),
                "passed": sum(1 for item in corpus_results if item["passed"]),
                "all_passed": corpus_all_passed,
                "items": corpus_results,
            },
            "guards": {
                "all_passed": all_guards_ok,
                "kill_switch_policy": kill_switch_policy,
                "stage0_strict_syntax": guard_s0,
                "stage1_strict_syntax": guard_s1,
                "stage2_strict_syntax": guard_s2,
            },
            "graveyard_summary": graveyard.summary(),
            "total_wall_ns": t_total_ns,
            "temp_artifacts_cleaned": True,
        }
        assert_no_floats(report)
        return report


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="3-Stage Bootstrap Gate for ZC (`compiler_zc/zc1.zc`)."
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run the full 3-stage bootstrap, determinism, corpus, and kill-switch selftest",
    )
    parser.add_argument("--json", action="store_true", help="Emit deterministic JSON report")
    parser.add_argument(
        "--graveyard",
        type=str,
        default=None,
        help="Optional path to persistent PassGraveyard JSON file",
    )
    args = parser.parse_args(argv)

    graveyard_path = Path(args.graveyard) if args.graveyard else None
    report = run_bootstrap_gate(policy=GatePolicy(), graveyard_path=graveyard_path)

    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2, ensure_ascii=True))
    else:
        s1 = report["stage1_to_stage2"]
        s2 = report["stage2_to_stage3"]
        print(
            f"[{report['status']}] 3-Stage Bootstrap Gate ({report['honest_fixed_point_status']})\n"
            f"  zc1.zc SHA256      : {report['zc1_src_sha256']}\n"
            f"  Stage1->2 zc2.c    : {s1['sha256_zc2_runA']} (det={s1['determinism_runA_eq_runB']}, {s1['out_bytes']} B, {s1['fns_total']} fns)\n"
            f"  Stage2->3 zc3.c    : {s2['sha256_zc3_runA']} (det={s2['determinism_runA_eq_runB']}, {s2['out_bytes']} B, {s2['fns_total']} fns)\n"
            f"  stage2 == stage3   : {report['stage2_eq_stage3']}\n"
            f"  corpus             : {report['corpus']['passed']}/{report['corpus']['total']} PASS\n"
            f"  guards (E4002+KS)  : {report['guards']['all_passed']}\n"
            f"  total_wall_ns      : {report['total_wall_ns']}"
        )

    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
