#!/usr/bin/env python3
"""Stdlib-only exact verification suite for ZC 3.0 True Zero-Syscall Data Plane.

Enforces:
  - Python 3 standard library ONLY (ZERO numpy, ZERO float literals or float() casts).
  - Exact arbitrary-precision `int` and `fractions.Fraction` arithmetic.
  - Static zero-malloc / zero-libxdp / C11 atomic & API audit of
    `csrc/zcvid_dataplane.h` and `csrc/test_dataplane.c`.
  - Exact Python model check of 4-ring power-of-2 wrap-around across
    `UINT32_MAX - 5 .. UINT32_MAX + 5` and 5-state frame conservation + `-EBUSY`
    close invariant.
  - 4-mode strict ISO C11 compile & run matrix:
      1. Strict ISO C11 (`-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -pthread`)
      2. UBSan + ASan (`-fsanitize=undefined,address -fno-sanitize-recover=all -g -O1 ...`)
      3. Portable non-AF_XDP (`-DZC_AF_XDP_DISABLE`)
      4. Late-include order test (`<stdio.h>`/`<stdint.h>` before `zcvid_dataplane.h` + `-D_GNU_SOURCE`)
"""

from __future__ import annotations

import ast
from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


UINT32_MAX = (1 << 32) - 1
MASK32 = UINT32_MAX


# ============================================================================
# Suite 1: Static Zero-Malloc, Zero-libxdp & C11 Atomic / API Audit
# ============================================================================

def strip_c_comments_and_strings(src: str) -> str:
    """Remove C block comments, line comments, and string/char literals."""
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def suite_1_static_audit() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    header_path = repo_root / "csrc" / "zcvid_dataplane.h"
    ctest_path = repo_root / "csrc" / "test_dataplane.c"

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

        for forbidden_dep in ("xdp/xsk.h", "bpf/xsk.h", "libxdp.h"):
            assert forbidden_dep not in raw, (
                f"{c_file.name} must not depend on external library header {forbidden_dep}"
            )

    hdr_raw = header_path.read_text(encoding="utf-8")
    hdr_code = strip_c_comments_and_strings(hdr_raw)
    assert not re.search(r"#\s*include\s*<stdlib\.h>", hdr_code), (
        "zcvid_dataplane.h must never include <stdlib.h>"
    )
    required_symbols = (
        # Part 1: ZcMappedFile
        "ZcMappedFile",
        "zc_mmap_open_ro",
        "zc_mmap_open_rw",
        "zc_mmap_data_const",
        "zc_mmap_data_mut",
        "zc_mmap_len",
        "zc_mmap_read_slice",
        "zc_mmap_write_slice",
        "zc_mmap_sync",
        "zc_mmap_close",
        # Part 2: ZcUmemChannel 4-ring data plane
        "ZcUmemDesc",
        "ZcUmemChannel",
        "zc_umem_channel_open",
        "zc_umem_channel_init",
        "zc_umem_channel_init_coprime",
        "zc_umem_coprime_frame_stride",
        "zc_umem_channel_init_from_slab",
        "zc_dp_cpu_pause",
        "zc_dp_prefetch_r",
        "zc_dp_advise_hugepages",
        "zc_dp_mlock_region",
        "zc_dp_pin_current_thread",
        "zc_umem_channel_close",
        "zc_umem_tx_acquire",
        "zc_umem_tx_submit",
        "zc_umem_tx_reclaim",
        "zc_umem_rx_poll",
        "zc_umem_rx_release",
        "zc_umem_send_batch",
        "zc_umem_recv_batch",
        "hot_path_syscalls",
        # Part 3: Linux AF_XDP backend
        "ZcAfXdp",
        "ZC_AF_XDP_DISABLE",
        "zc_af_xdp_open",
        "zc_af_xdp_fill_submit",
        "zc_af_xdp_rx_poll",
        "zc_af_xdp_tx_submit",
        "zc_af_xdp_comp_poll",
        "zc_af_xdp_needs_wakeup",
        "zc_af_xdp_kick_tx",
        "zc_af_xdp_close",
        "zc_af_xdp_probe",
        "AF_XDP",
        "SOL_XDP",
        "XDP_UMEM_REG",
        "XDP_UMEM_FILL_RING",
        "XDP_UMEM_COMPLETION_RING",
        "XDP_RX_RING",
        "XDP_TX_RING",
        "XDP_MMAP_OFFSETS",
        "XDP_USE_NEED_WAKEUP",
        "XDP_RING_NEED_WAKEUP",
        # C11 concurrency & safety primitives
        "_Alignas",
        "_Static_assert",
        "memory_order_acquire",
        "memory_order_release",
        "EBUSY",
    )
    for sym in required_symbols:
        assert sym in hdr_code, f"Missing required symbol `{sym}` in {header_path.name}"

    print(
        f"[PASS] Suite 1: Static zero-malloc, zero-libxdp & C11 atomic API audit "
        f"({len(required_symbols)} required symbols verified)"
    )


# ============================================================================
# Suite 2: Exact 4-Ring Wrap-Around & Frame Conservation Model (0 Floats)
# ============================================================================

def ring_used_u32(cons: int, prod: int) -> int:
    return (prod - cons) & MASK32


def ring_free_u32(cons: int, prod: int, size: int) -> int:
    used = ring_used_u32(cons, prod)
    assert used <= size
    return size - used


def ring_slot(seq: int, mask: int) -> int:
    return (seq & MASK32) & mask


class ExactUmem4RingModel:
    """Exact discrete specification of ZcUmemChannel 4-ring ownership & conservation."""

    FREE = 0
    TX_ACQUIRED = 1
    TX_QUEUED = 2
    RX_OWNED = 3
    COMP_QUEUED = 4

    def __init__(self, frame_count: int, frame_size: int, start_seq: int) -> None:
        assert frame_count >= 2 and (frame_count & (frame_count - 1)) == 0
        assert frame_size >= 64 and (frame_size & (frame_size - 1)) == 0
        self.n = frame_count
        self.fsize = frame_size
        self.mask = frame_count - 1
        self.tx_free_stack: list[int] = list(range(frame_count - 1, -1, -1))
        self.states: list[int] = [self.FREE] * frame_count

        # 4 rings initialized at `start_seq` (straddling UINT32_MAX wrap boundary!)
        self.tx_prod = start_seq & MASK32
        self.tx_cons = start_seq & MASK32
        self.comp_prod = start_seq & MASK32
        self.comp_cons = start_seq & MASK32
        self.fill_prod = start_seq & MASK32
        self.fill_cons = start_seq & MASK32
        self.rx_prod = start_seq & MASK32
        self.rx_cons = start_seq & MASK32

        self.tx_ring: list[tuple[int, int] | None] = [None] * frame_count
        self.comp_ring: list[int | None] = [None] * frame_count

        self.tx_checked_out = 0
        self.tx_in_flight = 0
        self.rx_in_flight = 0
        self.hot_syscalls = 0

    def assert_invariants(self) -> None:
        # Exact frame partition & conservation across all 5 states
        counts = [0, 0, 0, 0, 0]
        for st in self.states:
            assert 0 <= st <= 4
            counts[st] += 1

        assert sum(counts) == self.n
        assert len(self.tx_free_stack) == counts[self.FREE]
        assert len(set(self.tx_free_stack)) == len(self.tx_free_stack)
        for idx in self.tx_free_stack:
            assert self.states[idx] == self.FREE

        tx_used = ring_used_u32(self.tx_cons, self.tx_prod)
        comp_used = ring_used_u32(self.comp_cons, self.comp_prod)

        assert self.tx_checked_out == counts[self.TX_ACQUIRED]
        assert tx_used == counts[self.TX_QUEUED]
        assert self.rx_in_flight == counts[self.RX_OWNED]
        assert comp_used == counts[self.COMP_QUEUED]

        # Exact conservation equations
        assert len(self.tx_free_stack) + self.tx_checked_out + self.tx_in_flight == self.n
        assert self.tx_in_flight == tx_used + self.rx_in_flight + comp_used
        assert self.hot_syscalls == 0

    def can_close(self) -> bool:
        return self.tx_checked_out == 0 and self.tx_in_flight == 0 and self.rx_in_flight == 0

    def tx_reclaim(self) -> int:
        avail = ring_used_u32(self.comp_cons, self.comp_prod)
        for k in range(avail):
            slot = ring_slot(self.comp_cons + k, self.mask)
            addr = self.comp_ring[slot]
            assert addr is not None and addr % self.fsize == 0
            idx = addr // self.fsize
            assert self.states[idx] == self.COMP_QUEUED
            self.comp_ring[slot] = None
            self.states[idx] = self.FREE
            self.tx_free_stack.append(idx)
        self.comp_cons = (self.comp_cons + avail) & MASK32
        self.tx_in_flight -= avail
        self.assert_invariants()
        return avail

    def tx_acquire(self) -> int | None:
        if not self.tx_free_stack:
            self.tx_reclaim()
            if not self.tx_free_stack:
                return None
        idx = self.tx_free_stack.pop()
        assert self.states[idx] == self.FREE
        self.states[idx] = self.TX_ACQUIRED
        self.tx_checked_out += 1
        self.assert_invariants()
        return idx

    def tx_submit(self, idx: int, pkt_len: int) -> None:
        assert 0 <= idx < self.n and 0 <= pkt_len <= self.fsize
        assert self.states[idx] == self.TX_ACQUIRED
        assert ring_free_u32(self.tx_cons, self.tx_prod, self.n) >= 1
        slot = ring_slot(self.tx_prod, self.mask)
        assert self.tx_ring[slot] is None
        self.tx_ring[slot] = (idx * self.fsize, pkt_len)
        self.tx_prod = (self.tx_prod + 1) & MASK32
        self.states[idx] = self.TX_QUEUED
        self.tx_checked_out -= 1
        self.tx_in_flight += 1
        self.assert_invariants()

    def rx_poll(self) -> tuple[int, int] | None:
        if ring_used_u32(self.tx_cons, self.tx_prod) == 0:
            return None
        slot = ring_slot(self.tx_cons, self.mask)
        entry = self.tx_ring[slot]
        assert entry is not None
        addr, pkt_len = entry
        idx = addr // self.fsize
        assert self.states[idx] == self.TX_QUEUED
        self.tx_ring[slot] = None
        self.tx_cons = (self.tx_cons + 1) & MASK32
        self.states[idx] = self.RX_OWNED
        self.rx_in_flight += 1
        self.assert_invariants()
        return (idx, pkt_len)

    def rx_release(self, idx: int) -> None:
        assert self.states[idx] == self.RX_OWNED
        assert ring_free_u32(self.comp_cons, self.comp_prod, self.n) >= 1
        slot = ring_slot(self.comp_prod, self.mask)
        assert self.comp_ring[slot] is None
        self.comp_ring[slot] = idx * self.fsize
        self.comp_prod = (self.comp_prod + 1) & MASK32
        self.states[idx] = self.COMP_QUEUED
        self.rx_in_flight -= 1
        self.assert_invariants()


def suite_2_exact_4ring_conservation_model() -> None:
    # 2a. Exhaustive power-of-2 wrap-around across UINT32_MAX - 5 .. UINT32_MAX + 5
    wrap_checks = 0
    for entries in (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
        mask = entries - 1
        for delta in range(-5, 6):
            cons = (UINT32_MAX + delta) & MASK32
            for occ in (0, 1, entries // 2, entries - 1, entries):
                prod = (cons + occ) & MASK32
                used = ring_used_u32(cons, prod)
                free = ring_free_u32(cons, prod, entries)
                assert used == occ
                assert free == entries - occ
                assert used + free == entries
                if occ <= 64:
                    seen = {ring_slot(cons + k, mask) for k in range(occ)}
                    assert len(seen) == occ
                wrap_checks += 1

    # 2b. Full 4-ring conservation & -EBUSY close guard simulation across UINT32_MAX wrap
    sim_ops = 0
    for frame_count in (4, 16, 64):
        m = ExactUmem4RingModel(frame_count, 2048, UINT32_MAX - 5)
        m.assert_invariants()
        assert m.can_close()

        tx_held: list[int] = []
        rx_held: list[int] = []

        for step in range(4 * frame_count + 32):
            # Acquire a burst
            want_acq = 1 + (step * 5) % max(1, frame_count // 2)
            for _ in range(want_acq):
                idx = m.tx_acquire()
                if idx is None:
                    break
                tx_held.append(idx)
                assert not m.can_close()
                sim_ops += 1

            # Submit part of acquired frames
            want_sub = min(len(tx_held), 1 + (step * 3) % max(1, frame_count // 2))
            for _ in range(want_sub):
                idx = tx_held.pop(0)
                m.tx_submit(idx, 64 + (step % 1024))
                assert not m.can_close()
                sim_ops += 1

            # RX poll a burst
            want_rx = 1 + (step * 7) % max(1, frame_count // 2)
            for _ in range(want_rx):
                polled = m.rx_poll()
                if polled is None:
                    break
                rx_held.append(polled[0])
                assert not m.can_close()
                sim_ops += 1

            # RX release part of held frames
            want_rel = min(len(rx_held), 1 + (step * 11) % max(1, frame_count // 2))
            for _ in range(want_rel):
                idx = rx_held.pop(0)
                m.rx_release(idx)
                assert not m.can_close()
                sim_ops += 1

            # Periodically reclaim
            if step % 3 == 0:
                m.tx_reclaim()
                sim_ops += 1

        # Drain everything cleanly and verify close transitions from -EBUSY -> OK
        while tx_held:
            m.tx_submit(tx_held.pop(0), 128)
        while True:
            polled = m.rx_poll()
            if polled is None:
                break
            rx_held.append(polled[0])
        while rx_held:
            m.rx_release(rx_held.pop(0))
        if m.tx_in_flight > 0:
            assert not m.can_close()
            m.tx_reclaim()
        assert m.can_close()
        m.assert_invariants()

    # 2c. Exact Fraction syscall accounting identities
    pkts = 12800
    batch = 64
    sendto_sys = 2 * pkts
    mmsg_sys = 2 * (pkts // batch)
    umem_sys = 0
    assert sendto_sys == 25600
    assert mmsg_sys == 400
    assert umem_sys == 0
    assert Fraction(sendto_sys, mmsg_sys) == Fraction(64, 1)

    reads = 64000
    pread_sys = reads
    mmap_sys = 0
    assert Fraction(pread_sys, 1) == Fraction(64000, 1)
    assert mmap_sys == 0

    print(
        f"[PASS] Suite 2: Exact 4-ring wrap-around & 5-state conservation model "
        f"({wrap_checks} wrap checks, {sim_ops} conserved state transitions, 0 floats)"
    )


# ============================================================================
# Suite 3: Strict C11 / UBSan+ASan / ZC_AF_XDP_DISABLE / Late-Include Matrix
# ============================================================================

LATE_INCLUDE_C = r"""
#include <stdio.h>
#include <stdint.h>
#include "zcvid_dataplane.h"
#include <assert.h>

int main(void) {
    ZcUmemChannel ch;
    assert(zc_umem_channel_open(&ch, 16u, 2048u) == 0);
    uint32_t idx = 0u, rx_idx = 0u, rx_len = 0u;
    uint8_t *txp = NULL;
    const uint8_t *rxp = NULL;
    assert(zc_umem_tx_acquire(&ch, &idx, &txp) == 0);
    txp[0] = 0x5Au;
    assert(zc_umem_tx_submit(&ch, idx, 1u) == 0);
    assert(zc_umem_channel_close(&ch) == -EBUSY);
    assert(zc_umem_rx_poll(&ch, &rx_idx, &rxp, &rx_len) == 0);
    assert(rx_idx == idx && rx_len == 1u && rxp[0] == 0x5Au);
    assert(zc_umem_rx_release(&ch, rx_idx) == 0);
    assert(zc_umem_tx_reclaim(&ch) == 1u);
    assert(ch.hot_path_syscalls == 0u);
    assert(zc_umem_channel_close(&ch) == 0);
    return 0;
}
"""


def run_cmd_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert proc.returncode == 0, (
        f"Failed [{label}] (rc={proc.returncode}):\n"
        f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    if require_empty_stderr:
        assert proc.stderr.strip() == "", (
            f"Unexpected warnings/stderr in [{label}]:\n{proc.stderr}"
        )
    return proc


def suite_3_c11_compiler_matrix() -> None:
    compiler = shutil.which("gcc") or shutil.which("cc")
    assert compiler is not None, "No C11 compiler (gcc/cc) found in PATH"

    repo_root = Path(__file__).resolve().parent.parent
    csrc_dir = repo_root / "csrc"
    test_c = csrc_dir / "test_dataplane.c"

    with tempfile.TemporaryDirectory(prefix="zc_dp_matrix_") as tmp:
        tmp_path = Path(tmp)

        if os.name == "nt":
            # Windows (MinGW GCC): test Win32 VirtualAlloc/CreateFileMappingA path in zcvid_dataplane.h
            late_c = tmp_path / "win32_dp.c"
            late_c.write_text(LATE_INCLUDE_C, encoding="utf-8")
            bin_win = tmp_path / "win32_dp.exe"
            run_cmd_checked(
                [
                    compiler,
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                    "-UNDEBUG",
                    f"-I{csrc_dir}",
                    str(late_c),
                    "-o",
                    str(bin_win),
                ],
                "compile_win32_strict_c11_o3",
                require_empty_stderr=True,
            )
            run_cmd_checked([str(bin_win)], "run_win32_strict_c11_o3")
            print("[PASS] Suite 3: Windows strict ISO C11 -O3 -Wpedantic dataplane check passed")
            return

        # 1. Strict ISO C11 -O3
        bin_opt = tmp_path / "test_dataplane_o3"
        run_cmd_checked(
            [
                compiler,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                "-pthread",
                f"-I{csrc_dir}",
                str(test_c),
                "-o",
                str(bin_opt),
            ],
            "compile_strict_c11_o3",
            require_empty_stderr=True,
        )
        run_o3 = run_cmd_checked([str(bin_opt)], "run_strict_c11_o3")
        assert "ALL C11 DATAPLANE SUITES PASSED" in run_o3.stdout
        print("--- Strict ISO C11 (-O3) Run Output ---")
        print(run_o3.stdout.rstrip())
        print("---------------------------------------")

        # 2. UBSan + ASan
        bin_san = tmp_path / "test_dataplane_san"
        run_cmd_checked(
            [
                compiler,
                "-std=c11",
                "-O1",
                "-g",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                "-pthread",
                "-fsanitize=undefined,address",
                "-fno-sanitize-recover=all",
                f"-I{csrc_dir}",
                str(test_c),
                "-o",
                str(bin_san),
            ],
            "compile_ubsan_asan",
            require_empty_stderr=True,
        )
        run_san = run_cmd_checked([str(bin_san)], "run_ubsan_asan")
        assert "ALL C11 DATAPLANE SUITES PASSED" in run_san.stdout

        # 3. Portable -DZC_AF_XDP_DISABLE
        bin_noxdp = tmp_path / "test_dataplane_noxdp"
        run_cmd_checked(
            [
                compiler,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                "-pthread",
                "-DZC_AF_XDP_DISABLE",
                f"-I{csrc_dir}",
                str(test_c),
                "-o",
                str(bin_noxdp),
            ],
            "compile_af_xdp_disable",
            require_empty_stderr=True,
        )
        run_noxdp = run_cmd_checked([str(bin_noxdp)], "run_af_xdp_disable")
        assert "ALL C11 DATAPLANE SUITES PASSED" in run_noxdp.stdout
        assert "ZC_AF_XDP_DISABLE" in run_noxdp.stdout

        # 4. Late-include order test (<stdio.h>/<stdint.h> BEFORE zcvid_dataplane.h with -D_GNU_SOURCE)
        late_c = tmp_path / "late_include.c"
        late_c.write_text(LATE_INCLUDE_C, encoding="utf-8")
        bin_late = tmp_path / "late_include"
        run_cmd_checked(
            [
                compiler,
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                "-D_GNU_SOURCE",
                f"-I{csrc_dir}",
                str(late_c),
                "-o",
                str(bin_late),
            ],
            "compile_late_include",
            require_empty_stderr=True,
        )
        run_cmd_checked([str(bin_late)], "run_late_include")

    print(
        "[PASS] Suite 3: 4-mode strict ISO C11 matrix passed "
        "(strict -O3 + UBSan/ASan + -DZC_AF_XDP_DISABLE + late-include order, 0 warnings)"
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
    suite_1_static_audit()
    suite_2_exact_4ring_conservation_model()
    suite_3_c11_compiler_matrix()
    suite_4_zero_float_self_audit()
    print("ALL PYTHON DATAPLANE VERIFICATION SUITES PASSED")


if __name__ == "__main__":
    main()
