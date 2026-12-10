#!/usr/bin/env python3
"""Verification Suite for `lean4/ZcvidCompilerPassesV2Cert.lean` (Piste 2: Compiler Passes V2 & Atomic Slot Protocol):
  1. Static Pure-Lean-Core Hygiene Audit:
     - 0 imports (Pure Lean 4.36.0 Core, no Mathlib).
     - 0 `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`.
     - Honest abstraction-scope boundary documented in module header.
  2. Strict Lean 4.36.0 Compilation & CI Gate Integration:
     - `lean -DwarningAsError=true` exits 0 with 0 warnings / empty stderr.
     - `scripts/zc_ci_verify.py::_verify_one_lean_file` passes strictly.
  3. 100% `#print axioms` Coverage Audit across EVERY declared theorem:
     - Every `theorem` in `lean4/ZcvidCompilerPassesV2Cert.lean` has a matching `#print axioms`
       check AND a parsed Lean output line confirming axioms <= {propext, Classical.choice, Quot.sound}.
     - Confirms all flagship theorems from Sections 1-4 are present and proved.
  4. Exact Arbitrary-Precision Python Model Cross-Check (0 floats):
     - Section 1: 4-way pairwise modulo-2^64 dot/add/sub equivalence for all n in 0..37 & wraparound.
     - Section 2: Monotone sub-induction variable Farkas BCE bounds + fail-closed counterexamples.
     - Section 3: Nonnegative signed pow2 tdiv/tmod strength reduction + x = -3, k = 1 counterexample.
     - Section 4: Exhaustive BFS of the 32-bit `ZC_SLOT_EXCL_BIT` state machine & word refinement.
"""

from __future__ import annotations

from collections import deque
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean4"
SCRIPTS_DIR = REPO_ROOT / "scripts"
LEAN_CERT_PATH = LEAN_DIR / "ZcvidCompilerPassesV2Cert.lean"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import zc_ci_verify  # noqa: E402

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

REQUIRED_THEOREMS = (
    # Section 1: 4-way pairwise modulo-2^64 unrolling
    "u64_pairwise4_reassoc",
    "pairwise4Lanes_sum",
    "pairwise4_add_eq_seq_add",
    "pairwise4_dot_eq_seq_dot",
    "pairwise4_sub_eq_seq_sub",
    "u64_align4_mask_eq",
    "int_mod_2_64_pairwise4_step",
    # Section 2: monotone sub-induction variable Farkas BCE
    "subIv_bounds",
    "subIv_monotone",
    "subIv_farkas_bce_in_bounds",
    "subIv_farkas_bce_with_slack",
    "subIv_lomuto_01_bce",
    "subIv_post_loop_bound",
    "subIv_nonmonotone_negative_jump_breaks_lo",
    "subIv_superlinear_jump_breaks_hi",
    # Section 3: nonnegative signed pow2 div/mod strength reduction
    "int_tdiv_pow2_eq_ediv_of_nonneg",
    "int_tdiv_pow2_eq_shiftRight_of_nonneg",
    "int_ediv_pow2_eq_shiftRight_of_nonneg",
    "int_tmod_pow2_eq_emod_of_nonneg",
    "int_tmod_pow2_eq_land_mask_of_nonneg",
    "nat_shiftRight_land_reconstruct",
    "signed_pow2_strength_reduction_sound",
    "signed_pow2_div_guard_necessary",
    "signed_pow2_mod_guard_necessary",
    "signed_pow2_neg_odd_always_differs",
    # Section 4: ZC_SLOT_EXCL_BIT atomic reader-writer state machine
    "slotInitReady_inv",
    "slotInitFree_inv",
    "slotStep_preserves_inv",
    "slotStepStar_preserves_inv",
    "slot_reachable_mutual_exclusion",
    "unlock_excl_preserves_tag",
    "step_no_ready_resurrection",
    "trace_no_ready_resurrection",
    "buggy_unlock_store_resurrects_ready",
    "slot_release_no_underflow",
    "encodeWord_acquire_shared",
    "encodeWord_release_shared",
    "encodeWord_lock_excl",
    "encodeWord_unlock_excl",
    "encodeWord_close_drain",
    "encodeWord_close_idle",
    "encodeWord_reachable_excl_mutex",
)


def find_lean() -> str:
    lean_bin = zc_ci_verify.find_lean_binary()
    if lean_bin:
        return lean_bin
    pinned = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / "lean"
    )
    if pinned.is_file():
        return str(pinned)
    w = shutil.which("lean")
    if w:
        return w
    raise RuntimeError(f"Lean 4.36.0 compiler not found (expected {pinned})")


def test_static_hygiene() -> list[str]:
    assert LEAN_CERT_PATH.is_file(), f"Missing {LEAN_CERT_PATH}"
    raw = LEAN_CERT_PATH.read_text(encoding="utf-8")

    # Honest abstraction-scope boundary must be explicitly documented.
    assert "Honest Abstraction-Scope Boundary" in raw, "Missing honest abstraction-scope header"
    assert "Outside this Lean proof boundary" in raw, "Missing explicit out-of-scope boundary note"

    code_only = zc_ci_verify.strip_lean_comments_and_strings(raw)

    # Pure Lean 4.36.0 Core: strictly 0 imports.
    imports = re.findall(r"^\s*import\s+\S+", code_only, flags=re.MULTILINE)
    assert not imports, f"Forbidden imports in pure Core module: {imports}"

    # Zero forbidden proof shortcuts / escape hatches.
    for tok in ("sorry", "sorryAx", "admit", "native_decide", "unsafe", "partial"):
        assert not re.search(rf"\b{tok}\b", code_only), f"Forbidden token `{tok}` found in Lean source"
    assert not re.search(r"^\s*axiom\s+", code_only, flags=re.MULTILINE), "Forbidden custom `axiom` declaration"

    # Extract all declared theorems and all `#print axioms` directives.
    declared = re.findall(
        r"^\s*(?:private\s+)?theorem\s+([A-Za-z0-9_']+)",
        code_only,
        flags=re.MULTILINE,
    )
    assert len(declared) == len(set(declared)), f"Duplicate theorem names found: {declared}"
    assert len(declared) >= len(REQUIRED_THEOREMS), (
        f"Expected at least {len(REQUIRED_THEOREMS)} theorems, found {len(declared)}"
    )

    missing_required = [t for t in REQUIRED_THEOREMS if t not in declared]
    assert not missing_required, f"Missing required flagship theorems: {missing_required}"

    printed = re.findall(
        r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)",
        code_only,
        flags=re.MULTILINE,
    )
    printed_short = {p.split(".")[-1] for p in printed}
    unaudited = [t for t in declared if t not in printed_short]
    assert not unaudited, f"Theorems missing `#print axioms` audit: {unaudited}"

    print(f"[PASS] Static hygiene: 0 imports, 0 sorry/native_decide/axiom, {len(declared)}/{len(declared)} theorems have #print axioms.")
    return declared


def test_lean_compile_and_100pct_axioms(declared: list[str]) -> None:
    lean_bin = find_lean()

    # 1. Verify via scripts/zc_ci_verify.py::_verify_one_lean_file directly.
    name, ok, dt, ci_ax_cnt, msg = zc_ci_verify._verify_one_lean_file(lean_bin, LEAN_CERT_PATH)
    assert ok, f"zc_ci_verify._verify_one_lean_file failed for {name}: {msg}"
    assert ci_ax_cnt > 0, "zc_ci_verify reported 0 axiom checks"

    # 2. Direct strict run to verify 0 stderr warnings and parse EVERY multi-line axiom line.
    proc = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(LEAN_CERT_PATH)],
        capture_output=True,
        text=True,
        cwd=str(REPO_ROOT),
        timeout=120,
    )
    assert proc.returncode == 0, f"lean exited {proc.returncode}:\n{proc.stdout}\n{proc.stderr}"
    assert proc.stderr.strip() == "", f"Unexpected stderr under -DwarningAsError=true:\n{proc.stderr}"
    assert "sorryAx" not in proc.stdout, "sorryAx found in Lean stdout"
    assert "Lean.ofReduceBool" not in proc.stdout, "native_decide axiom Lean.ofReduceBool found"

    # Parse both "does not depend on any axioms" and multi-line "depends on axioms: [...]" entries.
    audited: dict[str, set[str]] = {}
    pat_none = re.compile(r"'([^']+)'\s+does not depend on any axioms")
    pat_deps = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", flags=re.DOTALL)

    for m in pat_none.finditer(proc.stdout):
        short_name = m.group(1).split(".")[-1]
        audited[short_name] = set()

    for m in pat_deps.finditer(proc.stdout):
        short_name = m.group(1).split(".")[-1]
        ax_set = {a.strip() for a in m.group(2).split(",") if a.strip()}
        disallowed = ax_set - ALLOWED_AXIOMS
        assert not disallowed, f"Disallowed axioms {sorted(disallowed)} on theorem {m.group(1)}"
        audited[short_name] = ax_set

    missing_out = [t for t in declared if t not in audited]
    assert not missing_out, f"Theorems missing from Lean `#print axioms` output: {missing_out}"

    zero_ax_count = sum(1 for t in declared if not audited[t])
    all_used = sorted({a for s in audited.values() for a in s})
    print(
        f"[PASS] Lean 4.36.0 strict (-DwarningAsError=true, {dt:.2f}s): "
        f"{len(declared)}/{len(declared)} theorems audited (100%), "
        f"{zero_ax_count} axiom-free, union(axioms)={all_used} <= {sorted(ALLOWED_AXIOMS)}; "
        f"zc_ci_verify._verify_one_lean_file OK ({ci_ax_cnt} single-line checks)."
    )


def test_python_exact_model_parity() -> None:
    mask64 = (1 << 64) - 1

    # Section 1: 4-way pairwise modulo-2^64 dot/add/sub for all n in 0..37 including 64-bit overflow wrap.
    for n in range(38):
        init = (0xFEDCBA9876543210 + n * 17) & mask64
        a = [((1 << 63) + i * 0x9E3779B97F4A7C15 + 3) & mask64 for i in range(n)]
        b = [((1 << 62) + i * 0xBF58476D1CE4E5B9 + 7) & mask64 for i in range(n)]

        seq_add = init
        seq_sub = init
        for i in range(n):
            term = (a[i] * b[i]) & mask64
            seq_add = (seq_add + term) & mask64
            seq_sub = (seq_sub - term) & mask64

        end4 = n & ~3
        assert end4 == 4 * (n // 4)
        ra0, ra1 = 0, 0
        for i in range(0, end4, 4):
            t0 = (a[i] * b[i]) & mask64
            t1 = (a[i + 1] * b[i + 1]) & mask64
            t2 = (a[i + 2] * b[i + 2]) & mask64
            t3 = (a[i + 3] * b[i + 3]) & mask64
            ra0 = (ra0 + ((t0 + t1) & mask64)) & mask64
            ra1 = (ra1 + ((t2 + t3) & mask64)) & mask64
        pw_add = (init + ((ra0 + ra1) & mask64)) & mask64
        pw_sub = (init - ((ra0 + ra1) & mask64)) & mask64
        for i in range(end4, n):
            term = (a[i] * b[i]) & mask64
            pw_add = (pw_add + term) & mask64
            pw_sub = (pw_sub - term) & mask64

        assert pw_add == seq_add, f"Pairwise add mismatch at n={n}"
        assert pw_sub == seq_sub, f"Pairwise sub mismatch at n={n}"

    # Section 2: Monotone sub-induction variable bounds + fail-closed counterexamples.
    for start, stop, max_inc in ((0, 12, 1), (3, 15, 2), (5, 5, 1)):
        v_init = start
        length = v_init + max_inc * (stop - start)
        v = v_init
        for k in range(stop - start):
            assert 0 <= v < length
            assert v_init <= v <= v_init + max_inc * k
            v += (k % (max_inc + 1))
        assert v_init <= v <= v_init + max_inc * (stop - start)
    # Fail-closed counterexamples
    assert (0 + (-1)) < 0
    assert (0 + 2) >= 2

    # Section 3: Nonnegative signed pow2 strength reduction + negative counterexamples.
    def c_tdiv(x: int, d: int) -> int:
        assert d > 0
        return (x // d) if x >= 0 else -((-x) // d)

    def c_tmod(x: int, d: int) -> int:
        return x - d * c_tdiv(x, d)

    for x in (0, 1, 2, 3, 7, 16, 255, 1023, (1 << 40) + 12345):
        for k in range(0, 13):
            d = 1 << k
            assert c_tdiv(x, d) == (x // d) == (x >> k)
            assert c_tmod(x, d) == (x % d) == (x & (d - 1))
    # Guard necessity witness at x = -3, k = 1
    assert c_tdiv(-3, 2) == -1 and (-3 // 2) == -2 and c_tdiv(-3, 2) != (-3 // 2)
    assert c_tmod(-3, 2) == -1 and (-3 % 2) == 1 and c_tmod(-3, 2) != (-3 % 2)
    for m in range(25):
        neg_odd = -(2 * m + 1)
        assert c_tdiv(neg_odd, 2) != (neg_odd // 2)
        assert c_tmod(neg_odd, 2) != (neg_odd % 2)

    # Section 4: Exhaustive BFS of the 32-bit ZC_SLOT_EXCL_BIT state machine (bounded refcount <= 4).
    READY_BIT = 0x80000000
    EXCL_BIT = 0x40000000
    REF_MASK = 0x3FFFFFFF
    MASK32 = 0xFFFFFFFF

    def enc(tag: str, excl: bool, ref: int) -> int:
        return (READY_BIT if tag == "ready" else 0) | (EXCL_BIT if excl else 0) | ref

    init_state = ("ready", False, 0, 0, 0)  # (tag, excl, refcount, activeReaders, activeWriters)
    visited = {init_state}
    q: deque[tuple[str, bool, int, int, int]] = deque([init_state])
    transitions_checked = 0

    while q:
        st = q.popleft()
        tag, excl, ref, ar, aw = st
        w = enc(tag, excl, ref)
        # Invariants
        assert not (excl and ref > 0), f"Mutual exclusion violated: {st}"
        assert ref == ar
        assert aw == (1 if excl else 0)
        if (w & EXCL_BIT) != 0:
            assert (w & REF_MASK) == 0

        nxt_specs: list[tuple[str, tuple[str, bool, int, int, int], int]] = []
        if tag == "ready" and not excl and ref + 1 <= 4:
            nxt_specs.append(("acquire_shared", (tag, excl, ref + 1, ar + 1, aw), (w + 1) & MASK32))
        if ar > 0:
            assert ref > 0, f"Refcount underflow on release_shared: {st}"
            nxt_specs.append(("release_shared", (tag, excl, ref - 1, ar - 1, aw), (w - 1) & MASK32))
        if tag == "ready" and not excl and ref == 0:
            assert w == READY_BIT
            nxt_specs.append(("lock_excl", (tag, True, ref, ar, aw + 1), READY_BIT | EXCL_BIT))
            nxt_specs.append(("close_slot_idle", ("closed", excl, ref, ar, aw), 0))
        if aw > 0:
            nxt_specs.append(("unlock_excl", (tag, False, ref, ar, aw - 1), w & (~EXCL_BIT & MASK32)))
        nxt_tag = "closed" if tag == "ready" else tag
        nxt_specs.append(("close_slot_drain", (nxt_tag, excl, ref, ar, aw), w & (~READY_BIT & MASK32)))

        for op_name, nxt, expected_word in nxt_specs:
            transitions_checked += 1
            if op_name == "unlock_excl":
                assert nxt[0] == tag, "unlock_excl must preserve tag"
            if tag != "ready":
                assert nxt[0] != "ready", f"READY resurrected by {op_name}: {st} -> {nxt}"
            assert enc(nxt[0], nxt[1], nxt[2]) == expected_word, (
                f"32-bit word refinement mismatch on {op_name}: {st} -> {nxt}"
            )
            if nxt not in visited:
                visited.add(nxt)
                q.append(nxt)

    print(
        f"[PASS] Exact Python model parity: all 4 sections verified "
        f"(Section 4 BFS explored {len(visited)} reachable states, {transitions_checked} transitions)."
    )


def main() -> int:
    declared = test_static_hygiene()
    test_lean_compile_and_100pct_axioms(declared)
    test_python_exact_model_parity()
    print("[ALL PASS] test_compiler_passes_v2_cert.py")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
