#!/usr/bin/env python3
"""Stdlib-only exact verification suite for Linux io_uring zero-malloc UDP batching.

Enforces:
  - Python 3 standard library ONLY (ZERO numpy, ZERO float literals or float() casts).
  - Exact arbitrary-precision `int` and `fractions.Fraction` arithmetic.
  - Static zero-malloc / zero-liburing / C11 atomic memory-ordering audit of
    `csrc/zcvid_io_uring.h` and `csrc/test_io_uring.c`.
  - Exact power-of-two SQ/CQ ring index wraparound arithmetic across `uint32_t`
    overflow boundaries (`UINT32_MAX - 5 .. UINT32_MAX + 5`).
  - Dual-mode strict ISO C11 compilation verification of `csrc/zcvid_io_uring.h`
    under BOTH native Linux `io_uring` AND `-DZC_URING_FORCE_FALLBACK`.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


UINT32_MAX = (1 << 32) - 1
MASK32 = UINT32_MAX


# ============================================================================
# Suite 1: Static Zero-Malloc, Zero-liburing & API/Memory-Ordering Audit
# ============================================================================

def strip_c_comments_and_strings(src: str) -> str:
    """Remove C block comments, line comments, and string/char literals."""
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def suite_1_static_zero_malloc_audit() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    header_path = repo_root / "csrc" / "zcvid_io_uring.h"
    ctest_path = repo_root / "csrc" / "test_io_uring.c"

    assert header_path.is_file(), f"Missing {header_path}"
    assert ctest_path.is_file(), f"Missing {ctest_path}"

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

    for c_file in (header_path, ctest_path):
        raw = c_file.read_text(encoding="utf-8")
        cleaned = strip_c_comments_and_strings(raw)
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", cleaned))
        found = sorted(banned_allocators & tokens)
        assert not found, f"{c_file.name} references banned heap allocators: {found}"

    # Verify ZERO external liburing include anywhere in header or test
    for c_file in (header_path, ctest_path):
        c_raw = c_file.read_text(encoding="utf-8")
        assert "liburing.h" not in c_raw, f"{c_file.name} must not depend on liburing.h"
        assert not re.search(r"#\s*include\s*<liburing\.h>", c_raw)
    hdr_raw = header_path.read_text(encoding="utf-8")

    hdr_code = strip_c_comments_and_strings(hdr_raw)
    required_symbols = (
        "ZC_URING_MAX_BATCH",
        "ZC_URING_MAX_PKT_BYTES",
        "ZcIoUring",
        "ZcUringSlotState",
        "ZcUringStatus",
        "ZC_URING_IDLE",
        "ZC_URING_STAGED",
        "ZC_URING_IN_FLIGHT",
        "ZC_URING_COMPLETED",
        "ZC_URING_ERR_IN_FLIGHT",
        "zc_uring_init",
        "zc_uring_stage_tx",
        "zc_uring_submit_tx_batch",
        "zc_uring_recv_batch",
        "zc_uring_reclaim_slot",
        "zc_uring_reclaim_all_completed",
        "zc_uring_close",
        "SYS_io_uring_setup",
        "SYS_io_uring_enter",
        "IORING_OP_SENDMSG",
        "IORING_OP_RECVMSG",
        "IORING_ENTER_GETEVENTS",
        "IORING_SETUP_SQPOLL",
        "memory_order_acquire",
        "memory_order_release",
        "memory_order_seq_cst",
        "_Alignas",
        "ZC_URING_FORCE_FALLBACK",
    )
    for sym in required_symbols:
        assert sym in hdr_code, f"Missing required symbol `{sym}` in {header_path.name}"

    print(
        f"[PASS] Suite 1: Zero-malloc, zero-liburing & C11 atomic API audit "
        f"({len(required_symbols)} required symbols verified)"
    )


# ============================================================================
# Suite 2: Exact Power-of-Two SQ/CQ Ring Index Wraparound Across uint32_t
# ============================================================================

def ring_used_u32(head: int, tail: int) -> int:
    return (tail - head) & MASK32


def ring_free_u32(head: int, tail: int, entries: int) -> int:
    used = ring_used_u32(head, tail)
    assert used <= entries
    return entries - used


def ring_index_u32(seq: int, mask: int) -> int:
    return (seq & MASK32) & mask


def suite_2_ring_wraparound_arithmetic() -> None:
    power_of_two_sizes = (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024)
    boundary_checks = 0
    sim_steps = 0

    for entries in power_of_two_sizes:
        assert entries > 0 and (entries & (entries - 1)) == 0
        mask = entries - 1

        # 2a. Exhaustive head in [UINT32_MAX - 5 .. UINT32_MAX + 5] & every occupancy 0..entries
        for delta in range(-5, 6):
            head = (UINT32_MAX + delta) & MASK32
            for occ in range(0, entries + 1):
                tail = (head + occ) & MASK32
                used = ring_used_u32(head, tail)
                free = ring_free_u32(head, tail, entries)
                assert used == occ, (
                    f"used mismatch entries={entries} head={head} tail={tail}: {used} != {occ}"
                )
                assert free == entries - occ
                assert used + free == entries

                # Verify ring_index(seq, mask) == seq % entries even across 0xFFFFFFFF -> 0
                if occ <= 64 or occ == entries:
                    seen_indices: set[int] = set()
                    for k in range(occ):
                        seq = (head + k) & MASK32
                        idx = ring_index_u32(seq, mask)
                        assert 0 <= idx < entries
                        assert idx == seq % entries
                        assert idx not in seen_indices, (
                            f"duplicate ring slot index {idx} for entries={entries}"
                        )
                        seen_indices.add(idx)
                boundary_checks += 1

        # 2b. Full FIFO producer-consumer SQ/CQ simulation straddling UINT32_MAX wrap
        head = (UINT32_MAX - 5) & MASK32
        tail = head
        ring_slots: list[int | None] = [None] * entries
        next_produce_id = 0
        next_consume_id = 0

        for step in range(2 * entries + 16):
            batch_cap = min(entries, 64)
            want_push = min(batch_cap, ring_free_u32(head, tail, entries), 1 + (step * 7) % batch_cap)
            for _ in range(want_push):
                idx = ring_index_u32(tail, mask)
                assert ring_slots[idx] is None
                ring_slots[idx] = next_produce_id
                next_produce_id += 1
                tail = (tail + 1) & MASK32
                sim_steps += 1

            avail = ring_used_u32(head, tail)
            want_pop = avail if step % 3 == 0 else min(avail, 1 + (step * 5) % max(1, avail))
            for _ in range(want_pop):
                idx = ring_index_u32(head, mask)
                assert ring_slots[idx] == next_consume_id
                ring_slots[idx] = None
                next_consume_id += 1
                head = (head + 1) & MASK32
                sim_steps += 1

        # Drain remaining entries and verify exact FIFO parity
        while ring_used_u32(head, tail) > 0:
            idx = ring_index_u32(head, mask)
            assert ring_slots[idx] == next_consume_id
            ring_slots[idx] = None
            next_consume_id += 1
            head = (head + 1) & MASK32
        assert next_consume_id == next_produce_id
        assert head == tail
        assert ring_used_u32(head, tail) == 0
        assert ring_free_u32(head, tail, entries) == entries

    # 2c. Exact Fraction syscall reduction identities for benchmark workload (12800 pkts, B=64)
    total_pkts = 12800
    batch_size = 64
    unbatched_syscalls = 2 * total_pkts
    batched_syscalls = 2 * (total_pkts // batch_size)
    assert unbatched_syscalls == 25600
    assert batched_syscalls == 400
    assert Fraction(unbatched_syscalls, batched_syscalls) == Fraction(64, 1)

    print(
        f"[PASS] Suite 2: Exact power-of-two SQ/CQ wraparound across UINT32_MAX - 5 .. UINT32_MAX + 5 "
        f"({boundary_checks} boundary pairs, {sim_steps} FIFO wrap steps verified)"
    )


# ============================================================================
# Suite 3: Dual-Mode Strict ISO C11 Compile Check (Native + FORCE_FALLBACK)
# ============================================================================

COMPILE_SMOKE_C = r"""
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include "zcvid_io_uring.h"
#include <assert.h>

int main(void) {
    static ZcIoUring u;
    assert(zc_uring_init(&u, 64u, false) == ZC_URING_OK);
    assert(u.open == true);
#if defined(ZC_URING_FORCE_FALLBACK)
    assert(u.using_io_uring == false);
#endif
    uint8_t msg[16] = { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };
    assert(zc_uring_stage_tx(&u, 0u, msg, 16u, NULL, 0) == ZC_URING_OK);
    assert(zc_uring_mark_staged_in_flight(&u, NULL, NULL) == ZC_URING_OK);
    assert(zc_uring_close(&u) == ZC_URING_ERR_IN_FLIGHT);
    assert(zc_uring_complete_all(&u) == ZC_URING_OK);
    assert(zc_uring_reclaim_all_completed(&u) == ZC_URING_OK);
    assert(zc_uring_close(&u) == ZC_URING_OK);
    assert(zc_uring_close(&u) == ZC_URING_ERR_CLOSED);
    return 0;
}
"""


COMPILE_HEADER_AFTER_STDIO_C = r"""
#include <stdio.h>
#include "zcvid_io_uring.h"
#include <assert.h>

int main(void) {
    static ZcIoUring u;
    assert(zc_uring_init(&u, 64u, false) == ZC_URING_OK);
    assert(u.open == true);
    assert(zc_uring_close(&u) == ZC_URING_OK);
    return 0;
}
"""


def suite_3_dual_mode_c11_compile_check() -> None:
    compiler = shutil.which("gcc") or shutil.which("cc")
    assert compiler is not None, "No C11 compiler (gcc/cc) found in PATH"

    repo_root = Path(__file__).resolve().parent.parent
    csrc_dir = repo_root / "csrc"

    with tempfile.TemporaryDirectory(prefix="zc_uring_check_") as tmp:
        tmp_path = Path(tmp)
        smoke_c = tmp_path / "smoke_uring.c"
        smoke_c.write_text(COMPILE_SMOKE_C, encoding="utf-8")
        after_stdio_c = tmp_path / "after_stdio.c"
        after_stdio_c.write_text(COMPILE_HEADER_AFTER_STDIO_C, encoding="utf-8")

        modes = (
            ("native_io_uring", smoke_c, []),
            ("force_fallback", smoke_c, ["-DZC_URING_FORCE_FALLBACK"]),
            (
                "force_posix_fallback",
                smoke_c,
                ["-DZC_URING_FORCE_FALLBACK", "-DZC_URING_FORCE_POSIX_FALLBACK"],
            ),
            ("header_after_stdio", after_stdio_c, []),
        )
        for label, src_file, extra_flags in modes:
            out_bin = tmp_path / f"smoke_{label}"
            cmd = [
                compiler,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                f"-I{csrc_dir}",
                *extra_flags,
                str(src_file),
                "-o",
                str(out_bin),
            ]
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            assert proc.returncode == 0, (
                f"Compile failed for mode={label}:\nCMD: {' '.join(cmd)}\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )
            assert proc.stderr.strip() == "", (
                f"Unexpected compiler warnings for mode={label}:\n{proc.stderr}"
            )
            run_proc = subprocess.run([str(out_bin)], capture_output=True, text=True, check=False)
            assert run_proc.returncode == 0, (
                f"Smoke binary failed for mode={label} (rc={run_proc.returncode}):\n"
                f"{run_proc.stderr}"
            )

    print(
        "[PASS] Suite 3: Multi-mode strict ISO C11 compile & smoke execution "
        "(native io_uring + FORCE_FALLBACK + POSIX fallback + header-after-stdio, 0 warnings)"
    )


# ============================================================================
# Suite 4: AST Zero-Float Self-Audit
# ============================================================================

def suite_4_zero_float_self_audit() -> None:
    self_path = Path(__file__).resolve()
    tree = ast.parse(self_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Floating-point literal in {self_path.name}: {node.value!r}")
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "float"
        ):
            raise AssertionError(f"Floating-point cast `float(...)` in {self_path.name}")
    print("[PASS] Suite 4: AST zero-float self-audit (0 float literals, 0 float() casts)")


def main() -> None:
    suite_1_static_zero_malloc_audit()
    suite_2_ring_wraparound_arithmetic()
    suite_3_dual_mode_c11_compile_check()
    suite_4_zero_float_self_audit()
    print("ALL PYTHON IO_URING VERIFICATION SUITES PASSED")


if __name__ == "__main__":
    main()
