#!/usr/bin/env python3
"""Exact stdlib-only model checker & verification suite for:
Batched Vectorized UDP (sendmmsg/recvmmsg) & Structured Zero-Malloc I/O Ring.

Constraints strictly enforced:
  - Python 3 standard library ONLY (ZERO numpy, ZERO floating-point literals or casts).
  - Exact arbitrary-precision `int` and `fractions.Fraction` arithmetic.
  - Mirrors `lean4/ZcvidStructuredIoRing.lean` and `csrc/zcvid_syscall_batch.h`.
"""

from __future__ import annotations

import ast
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import re


# ============================================================================
# Suite 1: Exhaustive Reachability Model Check (N = 1 .. 4 slots)
# ============================================================================

IDLE = 0
STAGED = 1
IN_FLIGHT = 2
COMPLETED = 3


@dataclass(frozen=True)
class IoRingState:
    slots: tuple[int, ...]
    in_flight: int
    region_open: bool


def count_in_flight(slots: tuple[int, ...]) -> int:
    return sum(1 for s in slots if s == IN_FLIGHT)


def count_staged(slots: tuple[int, ...]) -> int:
    return sum(1 for s in slots if s == STAGED)


def userspace_writable(state: int) -> bool:
    return state in (IDLE, COMPLETED)


def try_stage(r: IoRingState, idx: int) -> IoRingState | None:
    if not r.region_open or not userspace_writable(r.slots[idx]):
        return None
    new_slots = list(r.slots)
    new_slots[idx] = STAGED
    return IoRingState(tuple(new_slots), r.in_flight, r.region_open)


def try_submit_batch(r: IoRingState) -> IoRingState | None:
    if not r.region_open:
        return None
    staged = count_staged(r.slots)
    new_slots = tuple(IN_FLIGHT if s == STAGED else s for s in r.slots)
    return IoRingState(new_slots, r.in_flight + staged, r.region_open)


def try_complete_one(r: IoRingState, idx: int) -> IoRingState | None:
    if not r.region_open or r.slots[idx] != IN_FLIGHT:
        return None
    new_slots = list(r.slots)
    new_slots[idx] = COMPLETED
    return IoRingState(tuple(new_slots), r.in_flight - 1, r.region_open)


def try_complete_all(r: IoRingState) -> IoRingState | None:
    if not r.region_open:
        return None
    new_slots = tuple(COMPLETED if s == IN_FLIGHT else s for s in r.slots)
    return IoRingState(new_slots, 0, r.region_open)


def try_rollback_one(r: IoRingState, idx: int) -> IoRingState | None:
    if not r.region_open or r.slots[idx] != IN_FLIGHT:
        return None
    new_slots = list(r.slots)
    new_slots[idx] = STAGED
    return IoRingState(tuple(new_slots), r.in_flight - 1, r.region_open)


def try_post_rx(r: IoRingState, idx: int) -> IoRingState | None:
    if not r.region_open or not userspace_writable(r.slots[idx]):
        return None
    new_slots = list(r.slots)
    new_slots[idx] = IN_FLIGHT
    return IoRingState(tuple(new_slots), r.in_flight + 1, r.region_open)


def try_cancel_rx(r: IoRingState, idx: int) -> IoRingState | None:
    if not r.region_open or r.slots[idx] != IN_FLIGHT:
        return None
    new_slots = list(r.slots)
    new_slots[idx] = IDLE
    return IoRingState(tuple(new_slots), r.in_flight - 1, r.region_open)


def try_reclaim(r: IoRingState, idx: int) -> IoRingState | None:
    if not r.region_open or not userspace_writable(r.slots[idx]):
        return None
    new_slots = list(r.slots)
    new_slots[idx] = IDLE
    return IoRingState(tuple(new_slots), r.in_flight, r.region_open)


def try_close_region(r: IoRingState) -> IoRingState | None:
    if not r.region_open or r.in_flight != 0:
        return None
    return IoRingState(r.slots, r.in_flight, False)


def legal_successors(r: IoRingState) -> list[IoRingState]:
    succs: list[IoRingState] = []
    n = len(r.slots)
    for i in range(n):
        nxt = try_stage(r, i)
        if nxt is not None:
            succs.append(nxt)
    nxt = try_submit_batch(r)
    if nxt is not None:
        succs.append(nxt)
    for i in range(n):
        nxt = try_complete_one(r, i)
        if nxt is not None:
            succs.append(nxt)
    nxt = try_complete_all(r)
    if nxt is not None:
        succs.append(nxt)
    for i in range(n):
        nxt = try_rollback_one(r, i)
        if nxt is not None:
            succs.append(nxt)
    for i in range(n):
        nxt = try_post_rx(r, i)
        if nxt is not None:
            succs.append(nxt)
    for i in range(n):
        nxt = try_cancel_rx(r, i)
        if nxt is not None:
            succs.append(nxt)
    for i in range(n):
        nxt = try_reclaim(r, i)
        if nxt is not None:
            succs.append(nxt)
    nxt = try_close_region(r)
    if nxt is not None:
        succs.append(nxt)
    return succs


def suite_1_exhaustive_ring_reachability() -> None:
    total_states_checked = 0
    total_edges_checked = 0

    for n in range(1, 5):
        init = IoRingState(tuple(IDLE for _ in range(n)), 0, True)
        visited: set[IoRingState] = {init}
        queue: deque[IoRingState] = deque([init])
        edges = 0

        while queue:
            cur = queue.popleft()

            # Theorem 1: exact in-flight counter invariant
            assert cur.in_flight == count_in_flight(cur.slots), (
                f"inFlight invariant violated for N={n}: {cur}"
            )
            assert 0 <= cur.in_flight <= n

            # Theorem 2: write/reclaim/post_rx guard strictly disjoint from IN_FLIGHT
            for i in range(n):
                if cur.slots[i] == IN_FLIGHT:
                    assert not userspace_writable(cur.slots[i])
                    assert try_stage(cur, i) is None
                    assert try_reclaim(cur, i) is None
                    assert try_post_rx(cur, i) is None
                if userspace_writable(cur.slots[i]):
                    assert cur.slots[i] != IN_FLIGHT

            # Theorem 3: structured region close impossible while in_flight > 0,
            # and every closed state has zero IN_FLIGHT slots & zero outgoing transitions.
            if cur.in_flight > 0:
                assert cur.region_open is True
                assert try_close_region(cur) is None
            if not cur.region_open:
                assert cur.in_flight == 0
                assert all(s != IN_FLIGHT for s in cur.slots)
                assert legal_successors(cur) == []

            for nxt in legal_successors(cur):
                edges += 1
                assert nxt.in_flight == count_in_flight(nxt.slots)
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)

        expected_states = (4 ** n) + (3 ** n)
        assert len(visited) == expected_states, (
            f"N={n}: expected {expected_states} reachable states, got {len(visited)}"
        )
        total_states_checked += len(visited)
        total_edges_checked += edges
        print(
            f"       N={n}: {len(visited):4d} reachable states "
            f"(4^{n} + 3^{n} = {expected_states}), {edges:5d} transitions verified"
        )

    print(
        f"[PASS] Suite 1: Exhaustive I/O ring reachability (N=1..4, "
        f"{total_states_checked} states, {total_edges_checked} transitions)"
    )


# ============================================================================
# Suite 2: Exact ceilDiv Syscall Reduction & Amortized Cost (int / Fraction)
# ============================================================================

def ceil_div(total: int, batch_cap: int) -> int:
    assert total >= 0 and batch_cap >= 1
    return (total + batch_cap - 1) // batch_cap


def unbatched_cost(total: int, c_sys: int, c_pkt: int) -> int:
    return total * (c_sys + c_pkt)


def batched_cost(total: int, batch_cap: int, c_sys: int, c_pkt: int) -> int:
    return ceil_div(total, batch_cap) * c_sys + total * c_pkt


def suite_2_exact_syscall_cost_bounds() -> None:
    checked_pairs = 0

    # Exhaustive grid: total in 0..200, B in 1..64
    for total in range(0, 201):
        for b in range(1, 65):
            q = ceil_div(total, b)
            assert q * b >= total
            if q > 0:
                assert (q - 1) * b < total
            assert q <= total
            if b >= 2 and total >= 2:
                assert q < total
            if total > 0:
                exact_ratio = Fraction(total, b)
                assert Fraction(q - 1) < exact_ratio <= Fraction(q)
            checked_pairs += 1

    # Large boundary values (exact arbitrary-precision int)
    large_cases = [
        (0, 1),
        (0, 64),
        (1, 64),
        (64, 64),
        (65, 64),
        (12800, 32),
        (12800, 64),
        (10**9 + 7, 64),
        ((1 << 63) - 1, 64),
        ((1 << 63) - 1, 1024),
    ]
    for total, b in large_cases:
        q = ceil_div(total, b)
        assert q * b >= total
        if q > 0:
            assert (q - 1) * b < total
        assert q <= total
        if b >= 2 and total >= 2:
            assert q < total
        checked_pairs += 1

    assert ceil_div(12800, 64) == 200
    assert ceil_div(12800, 32) == 400
    assert Fraction(12800, ceil_div(12800, 64)) == Fraction(64, 1)
    assert Fraction(12800, ceil_div(12800, 32)) == Fraction(32, 1)

    # Exact amortized cost & savings identity + Fraction per-packet cost
    checked_costs = 0
    for total in (0, 1, 2, 7, 32, 64, 65, 12800):
        for b in (1, 2, 7, 32, 64):
            q = ceil_div(total, b)
            for c_sys in (0, 1, 500, 2000):
                for c_pkt in (0, 1, 250, 1200):
                    bc = batched_cost(total, b, c_sys, c_pkt)
                    uc = unbatched_cost(total, c_sys, c_pkt)
                    savings = (total - q) * c_sys
                    assert bc <= uc
                    assert bc + savings == uc
                    if b >= 2 and total >= 2 and c_sys >= 1:
                        assert bc < uc
                    if total > 0:
                        amort_batched = Fraction(bc, total)
                        amort_unbatched = Fraction(uc, total)
                        assert amort_batched == Fraction(q, total) * c_sys + c_pkt
                        assert amort_unbatched == Fraction(c_sys + c_pkt, 1)
                        assert amort_batched <= amort_unbatched
                        if bc > 0:
                            speedup = Fraction(uc, bc)
                            assert speedup >= Fraction(1, 1)
                            if total % b == 0:
                                exact_asymptotic = Fraction(
                                    c_sys + c_pkt, Fraction(c_sys, b) + c_pkt
                                )
                                assert speedup == exact_asymptotic
                    checked_costs += 1

    print(
        f"[PASS] Suite 2: Exact ceilDiv & amortized cost bounds "
        f"({checked_pairs} (total,B) pairs, {checked_costs} cost identities verified via int/Fraction)"
    )


# ============================================================================
# Suite 3: Static Zero-Malloc C11 Audit, Lean 4 Audit & Zero-Float Self-Audit
# ============================================================================

def strip_c_comments_and_strings(src: str) -> str:
    """Remove C block comments, line comments, and string/char literals."""
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def strip_lean_comments(src: str) -> str:
    """Remove Lean line comments (-- ...) and non-nested /- ... -/ blocks."""
    pattern = re.compile(r"/-.*?-/", re.DOTALL)
    no_blocks = pattern.sub(" ", src)
    return re.sub(r"--[^\n]*", " ", no_blocks)


def suite_3_static_audits() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    header_path = repo_root / "csrc" / "zcvid_syscall_batch.h"
    ctest_path = repo_root / "csrc" / "test_syscall_batch.c"
    lean_path = repo_root / "lean4" / "ZcvidStructuredIoRing.lean"
    self_path = Path(__file__).resolve()

    banned_allocators = {
        "malloc",
        "calloc",
        "realloc",
        "reallocarray",
        "free",
        "aligned_alloc",
        "posix_memalign",
        "valloc",
        "pvalloc",
        "alloca",
        "strdup",
        "strndup",
    }

    # 3a. Audit C11 header & test for zero dynamic heap allocation
    for c_file in (header_path, ctest_path):
        raw = c_file.read_text(encoding="utf-8")
        cleaned = strip_c_comments_and_strings(raw)
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", cleaned))
        found = sorted(banned_allocators & tokens)
        assert not found, f"{c_file.name} references banned heap allocators: {found}"

    # Verify required C11 API symbols & Linux vectorized syscall primitives in header
    hdr_code = strip_c_comments_and_strings(header_path.read_text(encoding="utf-8"))
    for sym in (
        "ZC_IO_MAX_BATCH",
        "ZC_IO_MAX_PKT_BYTES",
        "ZC_IO_IDLE",
        "ZC_IO_STAGED",
        "ZC_IO_IN_FLIGHT",
        "ZC_IO_COMPLETED",
        "ZcIoBatchRing",
        "_Alignas",
        "zc_io_ring_init",
        "zc_io_ring_stage_tx",
        "zc_io_ring_submit_tx_batch",
        "zc_io_ring_recv_batch",
        "zc_io_ring_close",
        "sendmmsg",
        "recvmmsg",
        "SYS_io_uring_setup",
    ):
        assert sym in hdr_code, f"Missing required symbol `{sym}` in {header_path.name}"

    # 3b. Audit Lean 4 file for zero sorry/native_decide/custom axiom & all 5 theorems
    lean_code = strip_lean_comments(lean_path.read_text(encoding="utf-8"))
    lean_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lean_code))
    for forbidden in ("sorry", "sorryAx", "admit", "native_decide", "axiom"):
        assert forbidden not in lean_tokens, (
            f"Forbidden token `{forbidden}` found in {lean_path.name}"
        )
    for thm in (
        "inFlight_count_invariant",
        "no_userspace_write_while_inflight",
        "structured_region_exit_safe",
        "reachable_closed_implies_safe",
        "batch_syscall_reduction_exact",
        "amortized_syscall_cost_bound",
    ):
        assert thm in lean_tokens, f"Missing required Lean theorem `{thm}` in {lean_path.name}"

    # 3c. Self-audit this Python script via AST: zero floating-point literals or casts
    tree = ast.parse(self_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Floating-point literal found in {self_path.name}: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Floating-point cast found in {self_path.name}")

    print(
        "[PASS] Suite 3: Static zero-malloc C11 audit, Lean 4 theorem/axiom-hygiene audit, "
        "and AST zero-float self-audit"
    )


def main() -> None:
    suite_1_exhaustive_ring_reachability()
    suite_2_exact_syscall_cost_bounds()
    suite_3_static_audits()
    print("ALL PYTHON SYSCALL BATCH VERIFICATION SUITES PASSED")


if __name__ == "__main__":
    main()
