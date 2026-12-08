#!/usr/bin/env python3
"""Comprehensive verification & benchmark suite for Wave 2 C11 Runtime Optimizations.

Covers:
  - #25 Data Plane (`csrc/zcvid_dataplane.h`): cached `cached_cons`/`cached_prod`
    indices + precomputed Granlund-Montgomery magic division in `zc_umem_addr_to_idx`.
  - #25 `io_uring` (`csrc/zcvid_io_uring.h`): Control-Plane `IORING_REGISTER_BUFFERS`
    & `IORING_REGISTER_FILES` + `IOSQE_FIXED_FILE` with transparent fallback.
  - #23 Portable SIMD Algebra (`csrc/zclang_rt.h`): `f64x2/4`, `i64x2/4`, `u64x2/4`,
    `i16x8/16`, `cmpeq/cmplt/cmpgt/movemask`, `min/max/abs/sqrt`, aligned & streaming
    stores across NEON / SSE2-AVX2 / strict scalar fallback.
  - #27a FBIP Nullary Tagged Sentinels (`csrc/zclang_rt.h`): 1-branch short-circuit
    with 0 slab allocation and 0 refcount traffic, `ZC_IM_NONE` exclusion, sentinel
    child storage in `zc_rt_fbip_alloc` / `zc_rt_fbip_reuse_write`.
  - #21 Header-Only Hot-Path Inline Shim (`csrc/zclang_std_shim_inline.h` +
    `csrc/zclang_std_shim.c`): multi-TU linking, shared extern pools, direct `*_inline`
    and `#define ZC_SHIM_HEADER_INLINE 1` modes, plus fallback flags matrix.

Stdlib-only Python 3. Compiles and executes C11 harnesses under:
  1. Strict ISO C11 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`
  2. UBSan `-std=c11 -O1 -g -fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`
  3. Scalar SIMD `-DZC_RT_FORCE_SCALAR_SIMD` & `io_uring` fallback `-DZC_URING_FORCE_FALLBACK`
  4. Shim fallback `-DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 -DZC_DMA_FORCE_NO_ATOMICS=1`
"""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_cc() -> str:
    for cand in ("gcc", "cc", "clang"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C11 compiler found on PATH")


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(
            f"[{label}] produced unexpected stderr:\n{proc.stderr}"
        )
    return proc.stdout


# ============================================================================
# Suite 1: Static Zero-Malloc & Zero-<stdlib.h> Audit
# ============================================================================

def suite_1_static_audit() -> None:
    banned_allocators = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
    }
    audited_no_stdlib = (
        CSRC_DIR / "zcvid_dataplane.h",
        CSRC_DIR / "zcvid_io_uring.h",
        CSRC_DIR / "zclang_std_shim_inline.h",
    )
    for path in audited_no_stdlib:
        assert path.is_file(), f"Missing {path}"
        raw = path.read_text(encoding="utf-8")
        code = strip_c_comments_and_strings(raw)
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))
        found = sorted(banned_allocators & tokens)
        assert not found, f"{path.name} references banned allocators: {found}"
        assert not re.search(r"#\s*include\s*<stdlib\.h>", code), (
            f"{path.name} must not include <stdlib.h>"
        )

    # Check required Wave 2 symbols
    dp = strip_c_comments_and_strings((CSRC_DIR / "zcvid_dataplane.h").read_text(encoding="utf-8"))
    for sym in ("cached_cons", "cached_prod", "stride_magic_mult", "zc_dp_magic_u32_init"):
        assert sym in dp, f"Missing `{sym}` in zcvid_dataplane.h"

    ur = strip_c_comments_and_strings((CSRC_DIR / "zcvid_io_uring.h").read_text(encoding="utf-8"))
    for sym in (
        "IORING_REGISTER_BUFFERS", "IORING_REGISTER_FILES", "IOSQE_FIXED_FILE",
        "zc_uring_register_buffers", "zc_uring_register_files", "zc_uring_init_with_files",
    ):
        assert sym in ur, f"Missing `{sym}` in zcvid_io_uring.h"

    rt = strip_c_comments_and_strings((CSRC_DIR / "zclang_rt.h").read_text(encoding="utf-8"))
    for sym in (
        "ZC_FBIP_SENTINEL_BIT", "zc_rt_fbip_sentinel", "zc_rt_fbip_is_sentinel",
        "zc_rt_fbip_tag", "zc_rt_fbip_retain", "zc_rt_fbip_release", "zc_rt_fbip_is_unique",
        "zc_f64x2", "zc_f64x4", "zc_i64x2", "zc_u64x2", "zc_i64x4", "zc_u64x4",
        "zc_i16x8", "zc_i16x16",
        "zc_rt_f64x4_sqrt", "zc_rt_f64x4_cmplt", "zc_rt_f64x4_movemask",
        "zc_rt_i16x8_cmpeq", "zc_rt_i16x8_movemask", "zc_rt_i16x16_abs",
        "ZC_RT_DEF_SIMD128_ALIGNED_IO", "ZC_RT_DEF_SIMD256_ALIGNED_IO",
        "zc_rt_f32x4_stream_store", "zc_rt_f64x4_stream_store",
    ):
        assert sym in rt, f"Missing `{sym}` in zclang_rt.h"

    sh = strip_c_comments_and_strings((CSRC_DIR / "zclang_std_shim_inline.h").read_text(encoding="utf-8"))
    for sym in (
        "ZC_SHIM_HEADER_INLINE",
        "zc_std_seqlock_read_u64x4_inline",
        "zc_std_tbuf_read_inline",
        "zc_std_now_ns_inline",
        "zc_std_vvec_len_inline",
    ):
        assert sym in sh, f"Missing `{sym}` in zclang_std_shim_inline.h"

    print("[PASS] Suite 1: Static zero-malloc, zero-<stdlib.h> & Wave 2 API audit")


# ============================================================================
# Suite 2: #25 Data Plane + io_uring + #23 SIMD + #27a FBIP C11 Test Harness
# ============================================================================

WAVE2_CORE_TEST_C = r"""
#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include "zcvid_dataplane.h"
#include "zcvid_io_uring.h"
#include "zclang_rt.h"

#include <arpa/inet.h>
#include <assert.h>
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/socket.h>
#include <time.h>

#ifdef ZC_WAVE2_RUN_BENCH
static uint64_t now_ns(void) {
    struct timespec ts;
    assert(clock_gettime(CLOCK_MONOTONIC, &ts) == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}
#endif

/* ---- 1. Test #25 Data Plane: Magic Division & Cached Indices ---- */

typedef struct {
    ZcUmemChannel *ch;
    uint32_t       total;
    uint64_t       sum;
} UmemRxArg;

static void *umem_rx_worker(void *arg) {
    UmemRxArg *a = (UmemRxArg *)arg;
    uint64_t sum = 0u;
    for (uint32_t i = 0u; i < a->total; ++i) {
        uint32_t idx = 0u, len = 0u;
        const uint8_t *p = NULL;
        while (zc_umem_rx_poll(a->ch, &idx, &p, &len) == -EAGAIN) {
            zc_dp_cpu_pause();
        }
        assert(len == 64u);
        uint32_t v = 0u;
        memcpy(&v, p, sizeof(v));
        assert(v == i);
        sum += (uint64_t)v;
        assert(zc_umem_rx_release(a->ch, idx) == 0);
    }
    a->sum = sum;
    return NULL;
}

static void test_dataplane_wave2(void) {
    /* Verify magic division exactness across power-of-2 and coprime strides */
    const uint32_t strides[] = { 64u, 2048u, 2112u, 2176u, 4160u, 4224u, 16512u, 1048704u };
    const uint32_t fsize_for[] = { 64u, 2048u, 2048u, 2048u, 4096u, 4096u, 16384u, 1048576u };
    for (size_t s = 0u; s < sizeof(strides) / sizeof(strides[0]); ++s) {
        ZcUmemSharedRegion shm;
        memset(&shm, 0, sizeof(shm));
        ZcUmemLayout lay;
        assert(zc_umem_compute_layout_strided(64u, fsize_for[s], strides[s], &lay));
        shm.frame_count  = 64u;
        shm.frame_size   = fsize_for[s];
        shm.frame_stride = strides[s];
        shm.frame_shift  = zc_dp_ctz_pow2_u32(fsize_for[s]);
        if (zc_dp_is_pow2_u32(strides[s])) {
            shm.frame_stride_is_pow2 = 1u;
            shm.frame_stride_shift   = zc_dp_ctz_pow2_u32(strides[s]);
        } else {
            uint32_t d = strides[s] >> 6u;
            shm.frame_stride_is_pow2 = 0u;
            shm.stride_magic_d       = d;
            zc_dp_magic_u32_init(d, &shm.stride_magic_mult, &shm.stride_magic_shift, &shm.stride_magic_add);
        }

        for (uint32_t idx = 0u; idx < 65536u; idx += (idx < 512u ? 1u : 137u)) {
            uint64_t base = zc_umem_idx_to_addr(&shm, idx);
            assert(base == (uint64_t)idx * (uint64_t)strides[s]);
            assert(zc_umem_addr_to_idx(&shm, base) == idx);
            /* Also test interior byte offsets within frame */
            assert(zc_umem_addr_to_idx(&shm, base + 17u) == idx);
            assert(zc_umem_addr_to_idx(&shm, base + (uint64_t)(strides[s] - 1u)) == idx);
        }
        /* Huge out-of-range addr (> 256 GiB) falls back cleanly to exact 64-bit div */
        uint64_t huge_addr = (UINT64_C(1) << 40) + (uint64_t)strides[s] * 7u;
        assert(zc_umem_addr_to_idx(&shm, huge_addr) == (uint32_t)(huge_addr / (uint64_t)strides[s]));
    }

    /* Verify multi-thread SPSC with coprime stride + cached_cons/cached_prod */
    ZcUmemChannel ch;
    assert(zc_umem_channel_init_coprime(&ch, 256u, 2048u) == 0);
    assert(ch.shm->frame_stride_is_pow2 == 0u);
    assert(ch.shm->stride_magic_d == (ch.frame_stride >> 6u));
    assert(ch.cached_cons == 0u && ch.cached_prod == 0u);

    const uint32_t total = 100000u;
    UmemRxArg rx_arg = { &ch, total, 0u };
    pthread_t tid;
    assert(pthread_create(&tid, NULL, umem_rx_worker, &rx_arg) == 0);

    for (uint32_t i = 0u; i < total; ++i) {
        uint32_t idx = 0u;
        uint8_t *p = NULL;
        while (zc_umem_tx_acquire(&ch, &idx, &p) == -EAGAIN) {
            zc_dp_cpu_pause();
        }
        memcpy(p, &i, sizeof(i));
        assert(zc_umem_tx_submit(&ch, idx, 64u) == 0);
    }
    assert(pthread_join(tid, NULL) == 0);
    while (zc_umem_tx_in_flight(&ch) > 0u) {
        (void)zc_umem_tx_reclaim(&ch);
    }
    uint64_t expect = ((uint64_t)(total - 1u) * (uint64_t)total) / UINT64_C(2);
    assert(rx_arg.sum == expect);
    assert(zc_umem_total_in_flight(&ch) == 0u);
    assert(ch.hot_path_syscalls == 0u);
    assert(zc_umem_channel_close(&ch) == 0);
    printf("[PASS] #25 DataPlane: magic-div addr_to_idx + cached_cons/cached_prod SPSC (100k pkts, coprime stride)\n");
}

/* ---- 2. Test #25 io_uring Fixed Buffers & Fixed Files ---- */

static void test_io_uring_wave2(void) {
    int rx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    int tx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    assert(rx_fd >= 0 && tx_fd >= 0);

    struct sockaddr_in rx_addr;
    memset(&rx_addr, 0, sizeof(rx_addr));
    rx_addr.sin_family      = AF_INET;
    rx_addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    rx_addr.sin_port        = 0u;
    assert(bind(rx_fd, (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) == 0);
    socklen_t alen = (socklen_t)sizeof(rx_addr);
    assert(getsockname(rx_fd, (struct sockaddr *)&rx_addr, &alen) == 0);
    rx_addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    static ZcIoUring tx_u;
    static ZcIoUring rx_u;
    int tx_fds[1] = { tx_fd };
    int rx_fds[1] = { rx_fd };

    assert(zc_uring_init_with_files(&tx_u, 128u, false, tx_fds, 1u) == ZC_URING_OK);
    assert(zc_uring_init_with_files(&rx_u, 128u, false, rx_fds, 1u) == ZC_URING_OK);

    /* Reject invalid registration args cleanly */
    assert(zc_uring_register_files(&tx_u, NULL, 1u) == ZC_URING_ERR_INVALID_ARG);
    assert(zc_uring_register_files(&tx_u, tx_fds, 0u) == ZC_URING_ERR_INVALID_ARG);
    int bad_fd[1] = { -1 };
    assert(zc_uring_register_files(&tx_u, bad_fd, 1u) == ZC_URING_ERR_INVALID_ARG);

    /* Stage & transmit 32 packets using registered fixed files (or transparent fallback) */
    uint8_t pkt[64];
    for (uint32_t i = 0u; i < 32u; ++i) {
        memset(pkt, (int)(0xA0u + i), sizeof(pkt));
        memcpy(pkt, &i, sizeof(i));
        assert(zc_uring_stage_tx(&tx_u, i, pkt, (uint32_t)sizeof(pkt),
                                 (const struct sockaddr *)&rx_addr,
                                 (socklen_t)sizeof(rx_addr)) == ZC_URING_OK);
    }
    uint32_t sent = 0u;
    uint64_t tx_sys = 0u;
    assert(zc_uring_submit_tx_batch(&tx_u, tx_fd, &sent, &tx_sys) == ZC_URING_OK);
    assert(sent == 32u);

    uint32_t got_total = 0u;
    uint32_t seen_mask = 0u;
    while (got_total < 32u) {
        uint32_t slots[ZC_URING_MAX_BATCH];
        uint32_t lens[ZC_URING_MAX_BATCH];
        uint32_t got = 0u;
        uint64_t rx_sys = 0u;
        assert(zc_uring_recv_batch(&rx_u, rx_fd, 32u - got_total, slots, lens, &got, &rx_sys) == ZC_URING_OK);
        for (uint32_t k = 0u; k < got; ++k) {
            assert(lens[k] == sizeof(pkt));
            uint32_t seq = 0u;
            memcpy(&seq, rx_u.pkts[slots[k]], sizeof(seq));
            assert(seq < 32u);
            seen_mask |= (1u << seq);
        }
        got_total += got;
    }
    assert(seen_mask == 0xFFFFFFFFu);

    /* Verify unregister refuses when a slot is IN_FLIGHT */
    assert(zc_uring_stage_tx(&tx_u, 0u, pkt, 16u, (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) == ZC_URING_OK);
    assert(zc_uring_mark_staged_in_flight(&tx_u, NULL, NULL) == ZC_URING_OK);
    assert(zc_uring_unregister_files(&tx_u) == ZC_URING_ERR_IN_FLIGHT);
    assert(zc_uring_unregister_buffers(&tx_u) == ZC_URING_ERR_IN_FLIGHT);
    assert(zc_uring_complete_all(&tx_u) == ZC_URING_OK);
    assert(zc_uring_reclaim_all_completed(&tx_u) == ZC_URING_OK);

    /* Explicitly unregister & re-register cleanly */
    assert(zc_uring_unregister_files(&tx_u) == ZC_URING_OK);
    assert(!zc_uring_files_registered(&tx_u));
    assert(zc_uring_unregister_buffers(&tx_u) == ZC_URING_OK);
    assert(!zc_uring_buffers_registered(&tx_u));
    assert(zc_uring_register_buffers(&tx_u) == ZC_URING_OK);
    assert(zc_uring_register_files(&tx_u, tx_fds, 1u) == ZC_URING_OK);

    printf("[PASS] #25 io_uring: native=%d reg_bufs=%d(err=%d) reg_files=%d(err=%d) fixed_idx=%d\n",
           (int)tx_u.using_io_uring,
           (int)zc_uring_buffers_registered(&tx_u), tx_u.buffers_reg_errno,
           (int)zc_uring_files_registered(&tx_u), tx_u.files_reg_errno,
           zc_uring_find_registered_file(&tx_u, tx_fd));

    assert(zc_uring_close(&tx_u) == ZC_URING_OK);
    assert(zc_uring_close(&rx_u) == ZC_URING_OK);
    (void)close(tx_fd);
    (void)close(rx_fd);
}

/* ---- 3. Test #23 Portable SIMD Algebra Expansion ---- */

static void test_simd_wave2(void) {
    /* f64x2 & f64x4 */
    _Alignas(32) double d_a[4] = { 4.0, -9.0, 16.0, -25.0 };
    _Alignas(32) double d_b[4] = { 1.0,  2.0, 20.0, -25.0 };
    _Alignas(32) double d_out[4] = {0};

    zc_f64x2 va2 = zc_rt_f64x2_load_aligned(d_a);
    zc_f64x2 vb2 = zc_rt_f64x2_load_aligned(d_b);
    assert(zc_rt_f64x2_movemask(va2) == 0x2u);
    assert(zc_rt_u64x2_movemask(zc_rt_f64x2_cmplt(va2, vb2)) == 0x2u);
    assert(zc_rt_u64x2_movemask(zc_rt_f64x2_cmpgt(va2, vb2)) == 0x1u);
    assert(zc_rt_f64x2_hsum(zc_rt_f64x2_sqrt(zc_rt_f64x2_abs(va2))) == 5.0);
    assert(zc_rt_f64x2_hsum(zc_rt_f64x2_min(va2, vb2)) == -8.0);
    assert(zc_rt_f64x2_hsum(zc_rt_f64x2_max(va2, vb2)) == 6.0);
    assert(zc_rt_f64x2_hsum(zc_rt_f64x2_fma(va2, vb2, zc_rt_f64x2_splat(10.0))) == 6.0);
    zc_rt_f64x2_stream_store(d_out, zc_rt_f64x2_select(zc_rt_f64x2_cmplt(va2, vb2), va2, vb2));
    assert(d_out[0] == 1.0 && d_out[1] == -9.0);

    zc_f64x4 va4 = zc_rt_f64x4_load_aligned(d_a);
    zc_f64x4 vb4 = zc_rt_f64x4_load_aligned(d_b);
    assert(zc_rt_f64x4_movemask(va4) == 0xAu); /* lanes 1 and 3 negative */
    assert(zc_rt_u64x4_movemask(zc_rt_f64x4_cmpeq(va4, vb4)) == 0x8u);
    assert(zc_rt_u64x4_movemask(zc_rt_f64x4_cmplt(va4, vb4)) == 0x6u);
    assert(zc_rt_u64x4_movemask(zc_rt_f64x4_cmpgt(va4, vb4)) == 0x1u);
    zc_f64x4 vsq4 = zc_rt_f64x4_sqrt(zc_rt_f64x4_abs(va4));
    zc_rt_f64x4_stream_store(d_out, vsq4);
    assert(d_out[0] == 2.0 && d_out[1] == 3.0 && d_out[2] == 4.0 && d_out[3] == 5.0);
    assert(zc_rt_f64x4_hsum(vsq4) == 14.0);
    assert(zc_rt_f64x4_hsum(zc_rt_f64x4_min(va4, vb4)) == (1.0 - 9.0 + 16.0 - 25.0));
    assert(zc_rt_f64x4_hsum(zc_rt_f64x4_max(va4, vb4)) == (4.0 + 2.0 + 20.0 - 25.0));

    /* i64x2 / u64x2 / i64x4 / u64x4 (including signed/unsigned sign-bit boundary & INT64_MIN) */
    _Alignas(32) int64_t i64_a[4] = { -100, 50, INT64_MIN, 7 };
    _Alignas(32) int64_t i64_b[4] = {   10, 50,         0, -3 };
    _Alignas(32) int64_t i64_o[4] = {0};
    zc_i64x4 vi64a = zc_rt_i64x4_load_aligned(i64_a);
    zc_i64x4 vi64b = zc_rt_i64x4_load_aligned(i64_b);
    assert(zc_rt_i64x4_movemask(vi64a) == 0x5u); /* lanes 0, 2 negative */
    assert(zc_rt_u64x4_movemask(zc_rt_i64x4_cmpeq(vi64a, vi64b)) == 0x2u);
    assert(zc_rt_u64x4_movemask(zc_rt_i64x4_cmplt(vi64a, vi64b)) == 0x5u);
    assert(zc_rt_u64x4_movemask(zc_rt_i64x4_cmpgt(vi64a, vi64b)) == 0x8u);
    zc_rt_i64x4_store_aligned(i64_o, zc_rt_i64x4_abs(vi64a));
    assert(i64_o[0] == 100 && i64_o[1] == 50 && i64_o[2] == INT64_MIN && i64_o[3] == 7);
    zc_rt_i64x4_stream_store(i64_o, zc_rt_i64x4_mul(zc_rt_i64x4_splat(1000000LL), zc_rt_i64x4_splat(3000000LL)));
    assert(i64_o[0] == 3000000000000LL && i64_o[3] == 3000000000000LL);

    _Alignas(32) uint64_t u64_a[4] = { 1u, UINT64_C(0x8000000000000005), 100u, UINT64_MAX };
    _Alignas(32) uint64_t u64_b[4] = { 2u, UINT64_C(5),                  100u, UINT64_C(0x7FFFFFFFFFFFFFFF) };
    zc_u64x4 vu64a = zc_rt_u64x4_load_aligned(u64_a);
    zc_u64x4 vu64b = zc_rt_u64x4_load_aligned(u64_b);
    assert(zc_rt_u64x4_movemask(zc_rt_u64x4_cmplt(vu64a, vu64b)) == 0x1u);
    assert(zc_rt_u64x4_movemask(zc_rt_u64x4_cmpgt(vu64a, vu64b)) == 0xAu);
    assert(zc_rt_u64x4_movemask(zc_rt_u64x4_cmpeq(vu64a, vu64b)) == 0x4u);
    assert(zc_rt_u64x4_hsum(zc_rt_u64x4_min(vu64a, vu64b)) == (1u + 5u + 100u + UINT64_C(0x7FFFFFFFFFFFFFFF)));

    /* i16x8 & i16x16 */
    _Alignas(32) int16_t s16_a[16];
    _Alignas(32) int16_t s16_b[16];
    _Alignas(32) int16_t s16_o[16];
    for (int k = 0; k < 16; ++k) {
        s16_a[k] = (int16_t)((k % 2 == 0) ? -(k + 1) : (k + 1));
        s16_b[k] = (int16_t)(k - 4);
    }
    zc_i16x8 v16a = zc_rt_i16x8_load_aligned(s16_a);
    zc_i16x8 v16b = zc_rt_i16x8_load_aligned(s16_b);
    assert(zc_rt_i16x8_movemask(v16a) == 0x55u); /* even lanes 0,2,4,6 negative */
    zc_rt_i16x8_store_aligned(s16_o, zc_rt_i16x8_abs(v16a));
    for (int k = 0; k < 8; ++k) assert(s16_o[k] == (int16_t)(k + 1));
    assert(zc_rt_i16x8_hsum(zc_rt_i16x8_mul(v16a, v16b)) ==
           (-1*-4 + 2*-3 + -3*-2 + 4*-1 + -5*0 + 6*1 + -7*2 + 8*3));

    zc_i16x16 w16a = zc_rt_i16x16_load_aligned(s16_a);
    zc_i16x16 w16b = zc_rt_i16x16_load_aligned(s16_b);
    assert(zc_rt_i16x16_movemask(w16a) == 0x5555u);
    zc_i16x16 w16gt = zc_rt_i16x16_cmpgt(w16a, w16b);
    uint32_t expect_gt16 = 0u;
    for (int k = 0; k < 16; ++k) if (s16_a[k] > s16_b[k]) expect_gt16 |= (1u << (unsigned)k);
    assert(zc_rt_i16x16_movemask(w16gt) == expect_gt16);
    zc_rt_i16x16_stream_store(s16_o, zc_rt_i16x16_max(w16a, w16b));
    for (int k = 0; k < 16; ++k) {
        int16_t em = (s16_a[k] > s16_b[k]) ? s16_a[k] : s16_b[k];
        assert(s16_o[k] == em);
    }

    /* Expanded ops on u8x16/u8x32, i32x4/i32x8, u32x4/u32x8, f32x4/f32x8 */
    _Alignas(32) uint8_t u8a[32], u8b[32];
    for (unsigned k = 0u; k < 32u; ++k) { u8a[k] = (uint8_t)(k * 7u); u8b[k] = (uint8_t)(128u); }
    zc_u8x32 vu8a = zc_rt_u8x32_load_aligned(u8a);
    zc_u8x32 vu8b = zc_rt_u8x32_load_aligned(u8b);
    uint32_t m_u8gt = zc_rt_u8x32_movemask(zc_rt_u8x32_cmpgt(vu8a, vu8b));
    uint32_t expect_u8gt = 0u;
    for (unsigned k = 0u; k < 32u; ++k) if (u8a[k] > u8b[k]) expect_u8gt |= (1u << k);
    assert(m_u8gt == expect_u8gt);

    _Alignas(32) float f32a[8] = { -1.0f, 4.0f, -9.0f, 16.0f, 25.0f, -36.0f, 49.0f, 64.0f };
    _Alignas(32) float f32o[8] = { 0.0f };
    zc_f32x4 vf32_4 = zc_rt_f32x4_load_aligned(f32a);
    zc_rt_f32x4_store_aligned(f32o, zc_rt_f32x4_abs(vf32_4));
    assert(f32o[0] == 1.0f && f32o[2] == 9.0f);
    zc_rt_f32x4_stream_store(f32o + 4, zc_rt_f32x4_sqrt(zc_rt_f32x4_abs(vf32_4)));
    assert(f32o[4] == 1.0f && f32o[7] == 4.0f);
    zc_f32x8 vf32 = zc_rt_f32x8_load_aligned(f32a);
    assert(zc_rt_f32x8_movemask(vf32) == 0x25u); /* lanes 0, 2, 5 negative */
    assert(zc_rt_f32x8_hsum(zc_rt_f32x8_sqrt(zc_rt_f32x8_abs(vf32))) == 36.0f);

    _Alignas(32) int32_t i32a[8] = { INT32_MIN, -5, 0, 7, -11, 13, -17, 19 };
    _Alignas(32) int32_t i32o[8] = {0};
    zc_rt_i32x8_stream_store(i32o, zc_rt_i32x8_abs(zc_rt_i32x8_load_aligned(i32a)));
    assert(i32o[0] == INT32_MIN && i32o[1] == 5 && i32o[4] == 11 && i32o[6] == 17);

    printf("[PASS] #23 SIMD Algebra: f64x2/4, i64x2/4, u64x2/4, i16x8/16, cmp/movemask, min/max/abs/sqrt, aligned/stream I/O\n");
}

/* ---- 4. Test #27a FBIP Nullary Tagged Sentinels ---- */

static void test_fbip_sentinels_wave2(void) {
    static _Alignas(64) uint8_t slab_buf[128u * ZC_IM_CELL_BYTES];
    ZcFbipSlab slab;
    assert(zc_fbip_slab_init(&slab, slab_buf, sizeof(slab_buf), 128u) == ZC_IM_OK);

    uint32_t nil_h   = zc_rt_fbip_sentinel(0u);
    uint32_t empty_h = zc_rt_fbip_sentinel(42u);
    uint32_t max_h   = zc_rt_fbip_sentinel(0xFFFFu);

    assert(zc_rt_fbip_is_sentinel(nil_h));
    assert(zc_rt_fbip_is_sentinel(empty_h));
    assert(zc_rt_fbip_is_sentinel(max_h));
    assert(!zc_rt_fbip_is_sentinel(ZC_IM_NONE));
    assert(!zc_rt_fbip_is_sentinel(0u));
    assert(!zc_rt_fbip_is_sentinel(127u));

    assert(zc_rt_fbip_sentinel_tag(nil_h) == 0u);
    assert(zc_rt_fbip_sentinel_tag(empty_h) == 42u);
    assert(zc_rt_fbip_sentinel_tag(max_h) == 0xFFFFu);
    assert(zc_rt_fbip_tag(&slab, empty_h) == 42u);
    assert(!zc_rt_fbip_is_unique(&slab, nil_h));
    assert(!zc_rt_fbip_is_unique(&slab, ZC_IM_NONE));

    /* Zero slab traffic on retain/release/drop_or_reuse (even with NULL slab!) */
    zc_rt_fbip_retain(NULL, nil_h);
    zc_rt_fbip_inc_rc(NULL, empty_h);
    zc_rt_fbip_release(NULL, nil_h);
    zc_rt_fbip_drop(NULL, empty_h);
    ZcReuseTok tok = { 123u, 24u, true };
    assert(!zc_rt_fbip_drop_or_reuse(NULL, nil_h, &tok));
    assert(!tok.valid && tok.addr == ZC_IM_NONE);
    assert(slab.alloc_count == 0u && slab.live_count == 0u);

    /* Build Cons(10, Cons(20, Nil)) storing sentinel Nil in child slot */
    uint32_t n2 = zc_rt_fbip_alloc(&slab, 1u, 20, nil_h, ZC_IM_NONE);
    uint32_t n1 = zc_rt_fbip_alloc(&slab, 1u, 10, n2, ZC_IM_NONE);
    assert(slab.alloc_count == 2u && slab.live_count == 2u);
    assert(zc_rt_fbip_tag(&slab, n1) == 1u);
    assert(zc_rt_fbip_is_unique(&slab, n1));
    assert(zc_slab_left(&slab, n2) == nil_h);
    assert(zc_rt_fbip_tag(&slab, zc_slab_left(&slab, n2)) == 0u);

    /* Retain -> no longer unique; drop_or_reuse decrements RC and returns false */
    zc_rt_fbip_retain(&slab, n1);
    assert(!zc_rt_fbip_is_unique(&slab, n1));
    ZcReuseTok t1 = {0};
    assert(!zc_rt_fbip_drop_or_reuse(&slab, n1, &t1));
    assert(!t1.valid && zc_rt_fbip_is_unique(&slab, n1));

    /* Unique drop_or_reuse -> in-place reuse_write with sentinel child */
    assert(zc_rt_fbip_drop_or_reuse(&slab, n1, &t1));
    assert(t1.valid && t1.addr == n1);
    uint32_t n1_reused = zc_rt_fbip_reuse_write(&slab, &t1, 1u, 99, empty_h, nil_h);
    assert(n1_reused == n1);
    assert(slab.alloc_count == 2u && slab.reuse_count == 1u);
    assert(zc_slab_left(&slab, n1_reused) == empty_h);
    assert(zc_slab_right(&slab, n1_reused) == nil_h);
    zc_rt_fbip_release(&slab, n1_reused);
    zc_rt_fbip_release(&slab, n2);
    assert(slab.live_count == 0u);

    printf("[PASS] #27a FBIP Sentinels: 0 slab alloc, 0 RC traffic, ZC_IM_NONE excluded, Cons(_, Nil) reuse verified\n");
}

/* ---- 5. Benchmarks (Before vs After) ---- */

#ifdef ZC_WAVE2_RUN_BENCH
static volatile uint64_t g_bench_sink = 0u;

static void run_benchmarks(void) {
    /* Bench A: zc_umem_addr_to_idx (magic div) vs runtime 64-bit div (coprime 2176 B) */
    {
        ZcUmemSharedRegion shm;
        memset(&shm, 0, sizeof(shm));
        const uint32_t stride = 2176u;
        shm.frame_stride = stride;
        shm.frame_stride_is_pow2 = 0u;
        shm.stride_magic_d = stride >> 6u;
        zc_dp_magic_u32_init(shm.stride_magic_d, &shm.stride_magic_mult,
                             &shm.stride_magic_shift, &shm.stride_magic_add);
        volatile uint64_t rt_stride = stride;
        const uint32_t N = 5000000u;

        uint64_t t0 = now_ns();
        uint64_t s_div = 0u;
        for (uint32_t i = 0u; i < N; ++i) {
            uint64_t addr = (uint64_t)(i & 1023u) * (uint64_t)stride;
            s_div += (uint32_t)(addr / rt_stride);
        }
        uint64_t t1 = now_ns();

        uint64_t t2 = now_ns();
        uint64_t s_mag = 0u;
        for (uint32_t i = 0u; i < N; ++i) {
            uint64_t addr = (uint64_t)(i & 1023u) * (uint64_t)stride;
            s_mag += zc_umem_addr_to_idx(&shm, addr);
        }
        uint64_t t3 = now_ns();
        assert(s_div == s_mag);
        g_bench_sink ^= s_mag;
        double ns_div = (double)(t1 - t0) / (double)N;
        double ns_mag = (double)(t3 - t2) / (double)N;
        printf("[BENCH] zc_umem_addr_to_idx (coprime 2176 B, 5M ops): div=%.2f ns vs magic=%.2f ns (%.2fx)\n",
               ns_div, ns_mag, ns_div / (ns_mag > 0.01 ? ns_mag : 0.01));
    }

    /* Bench B: ZcUmemChannel cached_cons/cached_prod vs uncached atomic loads */
    {
        ZcUmemChannel ch;
        assert(zc_umem_channel_init_coprime(&ch, 256u, 2048u) == 0);
        const uint32_t rounds = 20000u;
        const uint32_t burst  = 32u;
        uint32_t idx_buf[32];

        /* Baseline simulating uncached remote acquire load every single packet */
        uint64_t t0 = now_ns();
        uint64_t acc_base = 0u;
        for (uint32_t r = 0u; r < rounds; ++r) {
            for (uint32_t k = 0u; k < burst; ++k) {
                uint8_t *p = NULL;
                assert(zc_umem_tx_acquire(&ch, &idx_buf[k], &p) == 0);
                /* Force cache miss by invalidating cached_cons each packet */
                ch.cached_cons = atomic_load_explicit(&ch.shm->tx.prod, memory_order_relaxed) - ch.frame_count;
                assert(zc_umem_tx_submit(&ch, idx_buf[k], 64u) == 0);
            }
            for (uint32_t k = 0u; k < burst; ++k) {
                uint32_t rx_i = 0u, rx_l = 0u;
                const uint8_t *rx_p = NULL;
                /* Force cache miss on RX cached_prod each packet */
                ch.cached_prod = atomic_load_explicit(&ch.shm->tx.cons, memory_order_relaxed);
                assert(zc_umem_rx_poll(&ch, &rx_i, &rx_p, &rx_l) == 0);
                acc_base += rx_i;
                assert(zc_umem_rx_release(&ch, rx_i) == 0);
            }
            (void)zc_umem_tx_reclaim(&ch);
        }
        uint64_t t1 = now_ns();

        /* Optimized cached_cons / cached_prod path */
        uint64_t t2 = now_ns();
        uint64_t acc_opt = 0u;
        for (uint32_t r = 0u; r < rounds; ++r) {
            for (uint32_t k = 0u; k < burst; ++k) {
                uint8_t *p = NULL;
                assert(zc_umem_tx_acquire(&ch, &idx_buf[k], &p) == 0);
                assert(zc_umem_tx_submit(&ch, idx_buf[k], 64u) == 0);
            }
            for (uint32_t k = 0u; k < burst; ++k) {
                uint32_t rx_i = 0u, rx_l = 0u;
                const uint8_t *rx_p = NULL;
                assert(zc_umem_rx_poll(&ch, &rx_i, &rx_p, &rx_l) == 0);
                acc_opt += rx_i;
                assert(zc_umem_rx_release(&ch, rx_i) == 0);
            }
            (void)zc_umem_tx_reclaim(&ch);
        }
        uint64_t t3 = now_ns();
        assert(acc_base == acc_opt);
        g_bench_sink ^= acc_opt;
        assert(zc_umem_channel_close(&ch) == 0);
        double pkts = (double)rounds * (double)burst;
        double ns_base = (double)(t1 - t0) / pkts;
        double ns_opt  = (double)(t3 - t2) / pkts;
        printf("[BENCH] ZcUmemChannel TX+RX (640k pkts, B=32): uncached=%.2f ns/pkt vs cached=%.2f ns/pkt (%.2fx)\n",
               ns_base, ns_opt, ns_base / (ns_opt > 0.01 ? ns_opt : 0.01));
    }

    /* Bench C: SIMD f64x4 + i16x8 vs scalar */
    {
        static _Alignas(32) double da[1024], db[1024];
        for (uint32_t i = 0u; i < 1024u; ++i) { da[i] = (double)(i + 1u) * 0.25; db[i] = (double)(i & 31u) + 1.0; }
        const uint32_t iters = 4000u;

        uint64_t t0 = now_ns();
        double s_sc = 0.0;
        for (uint32_t it = 0u; it < iters; ++it) {
            double acc = 0.0;
            for (uint32_t i = 0u; i < 1024u; ++i) {
                acc += sqrt(da[i] * db[i] + 1.0);
            }
            s_sc += acc;
        }
        uint64_t t1 = now_ns();

        uint64_t t2 = now_ns();
        double s_vd = 0.0;
        zc_f64x4 vone = zc_rt_f64x4_splat(1.0);
        for (uint32_t it = 0u; it < iters; ++it) {
            zc_f64x4 acc = zc_rt_f64x4_splat(0.0);
            for (uint32_t i = 0u; i < 1024u; i += 4u) {
                zc_f64x4 va = zc_rt_f64x4_load_aligned(&da[i]);
                zc_f64x4 vb = zc_rt_f64x4_load_aligned(&db[i]);
                acc = zc_rt_f64x4_add(acc, zc_rt_f64x4_sqrt(zc_rt_f64x4_fma(va, vb, vone)));
            }
            s_vd += zc_rt_f64x4_hsum(acc);
        }
        uint64_t t3 = now_ns();
        assert(fabs(s_sc - s_vd) < 1e-6);
        g_bench_sink ^= (uint64_t)s_vd;
        double ns_sc = (double)(t1 - t0) / (double)iters;
        double ns_vd = (double)(t3 - t2) / (double)iters;
        printf("[BENCH] SIMD f64x4 fma+sqrt (1024 doubles): scalar=%.1f ns vs f64x4=%.1f ns (%.2fx)\n",
               ns_sc, ns_vd, ns_sc / (ns_vd > 0.1 ? ns_vd : 0.1));

        static _Alignas(32) int16_t sa[1024], sb[1024];
        for (uint32_t i = 0u; i < 1024u; ++i) { sa[i] = (int16_t)((i * 13u) & 63u) - 32; sb[i] = (int16_t)((i * 7u) & 31u) - 16; }
        uint64_t t4 = now_ns();
        int32_t i_sc = 0;
        for (uint32_t it = 0u; it < iters * 4u; ++it) {
            int16_t acc = 0;
            for (uint32_t i = 0u; i < 1024u; ++i) {
                int16_t p = (int16_t)((uint16_t)sa[i] * (uint16_t)sb[i]);
                int16_t m = (p > sa[i]) ? p : sa[i];
                acc = (int16_t)((uint16_t)acc + (uint16_t)m);
            }
            i_sc += acc;
        }
        uint64_t t5 = now_ns();

        uint64_t t6 = now_ns();
        int32_t i_vd = 0;
        for (uint32_t it = 0u; it < iters * 4u; ++it) {
            zc_i16x8 acc = zc_rt_i16x8_splat(0);
            for (uint32_t i = 0u; i < 1024u; i += 8u) {
                zc_i16x8 va = zc_rt_i16x8_load_aligned(&sa[i]);
                zc_i16x8 vb = zc_rt_i16x8_load_aligned(&sb[i]);
                zc_i16x8 m  = zc_rt_i16x8_max(zc_rt_i16x8_mul(va, vb), va);
                acc = zc_rt_i16x8_add(acc, m);
            }
            i_vd += zc_rt_i16x8_hsum(acc);
        }
        uint64_t t7 = now_ns();
        assert(i_sc == i_vd);
        g_bench_sink ^= (uint64_t)(uint32_t)i_vd;
        double ns_isc = (double)(t5 - t4) / (double)(iters * 4u);
        double ns_ivd = (double)(t7 - t6) / (double)(iters * 4u);
        printf("[BENCH] SIMD i16x8 mul+max+sum (1024 i16): scalar=%.1f ns vs i16x8=%.1f ns (%.2fx)\n",
               ns_isc, ns_ivd, ns_isc / (ns_ivd > 0.1 ? ns_ivd : 0.1));
    }

    /* Bench D: FBIP Sentinel (0 alloc, 0 RC) vs Slab Alloc+RC+Drop */
    {
        static _Alignas(64) uint8_t slab_buf[16u * ZC_IM_CELL_BYTES];
        ZcFbipSlab slab;
        assert(zc_fbip_slab_init(&slab, slab_buf, sizeof(slab_buf), 16u) == ZC_IM_OK);
        const uint32_t N = 5000000u;
        volatile uint16_t vtag_mask = 3u;

        /* Use non-static slab pointer barrier so -O3 cannot DSE slab writes */
        ZcFbipSlab * volatile pslab = &slab;

        uint64_t t0 = now_ns();
        uint64_t c_slab = 0u;
        for (uint32_t i = 0u; i < N; ++i) {
            ZcFbipSlab *s = pslab;
            uint16_t tag = (uint16_t)(i & (uint32_t)vtag_mask);
            s->bump = 0u;
            uint32_t h = zc_rt_fbip_alloc(s, tag, 0, ZC_IM_NONE, ZC_IM_NONE);
            zc_rt_fbip_retain(s, h);
            c_slab += (uint64_t)zc_rt_fbip_tag(s, h) + (uint64_t)zc_rt_fbip_is_unique(s, h);
            zc_rt_fbip_release(s, h);
            zc_rt_fbip_release(s, h);
        }
        uint64_t t1 = now_ns();

        uint64_t t2 = now_ns();
        uint64_t c_sent = 0u;
        uint64_t allocs_before = slab.alloc_count;
        for (uint32_t i = 0u; i < N; ++i) {
            ZcFbipSlab *s = pslab;
            uint16_t tag = (uint16_t)(i & (uint32_t)vtag_mask);
            uint32_t h = zc_rt_fbip_sentinel(tag);
            zc_rt_fbip_retain(s, h);
            c_sent += (uint64_t)zc_rt_fbip_tag(s, h) + (uint64_t)zc_rt_fbip_is_unique(s, h);
            zc_rt_fbip_release(s, h);
            zc_rt_fbip_release(s, h);
        }
        uint64_t t3 = now_ns();
        assert(c_slab == c_sent);
        assert(slab.alloc_count == allocs_before); /* Strictly 0 slab allocs! */
        g_bench_sink ^= c_sent;
        double ns_slab = (double)(t1 - t0) / (double)N;
        double ns_sent = (double)(t3 - t2) / (double)N;
        printf("[BENCH] FBIP Nullary (5M ops): slab=%.2f ns/op vs sentinel=%.2f ns/op (%.2fx, 0 slab allocs)\n",
               ns_slab, ns_sent, ns_slab / (ns_sent > 0.01 ? ns_sent : 0.01));
    }
}
#endif /* ZC_WAVE2_RUN_BENCH */

int main(void) {
    test_dataplane_wave2();
    test_io_uring_wave2();
    test_simd_wave2();
    test_fbip_sentinels_wave2();
#ifdef ZC_WAVE2_RUN_BENCH
    run_benchmarks();
#endif
    printf("ALL WAVE 2 CORE RUNTIME TESTS PASSED\n");
    return 0;
}
"""


# ============================================================================
# Suite 3: #21 Multi-TU Header-Only Inline Shim Test & Benchmark
# ============================================================================

SHIM_TU1_C = r"""
#include "zclang_std_shim_inline.h"
#include <assert.h>
#include <stdio.h>

extern void    *zc_std_seqlock_open(int32_t *out_err);
extern int32_t  zc_std_seqlock_write_u64x4(void *h, uint64_t a, uint64_t b, uint64_t c, uint64_t d);
extern int32_t  zc_std_seqlock_read_u64x4(void *h, uint64_t *out4, int64_t out4_len);
extern void     zc_std_seqlock_close(void *h);
extern void    *zc_std_tbuf_open(uint64_t slot_bytes, int32_t *out_err);
extern int32_t  zc_std_tbuf_publish(void *h, const uint8_t *src, int64_t src_len);
extern int64_t  zc_std_tbuf_read_latest(void *h, uint8_t *dst, int64_t dst_len);
extern void     zc_std_tbuf_close(void *h);
extern void    *zc_std_vvec_open(uint64_t reserve_bytes, uint64_t commit_gran, int32_t *out_err);
extern int32_t  zc_std_vvec_push_u64(void *h, uint64_t v);
extern uint64_t zc_std_vvec_get_u64(void *h, uint64_t idx, int32_t *out_err);
extern uint64_t zc_std_vvec_len_u64(void *h);
extern void     zc_std_vvec_close(void *h);
extern uint64_t zc_std_now_ns(void);

extern int check_macro_inline_tu2(void *sl, void *tb, void *vv);

int main(void) {
    int32_t err = 0;
    uint64_t t0 = zc_std_now_ns_inline();
    assert(t0 > 0u);

    /* SeqLock: open via .c symbol, read/write via inline & exported symbols */
    void *sl = zc_std_seqlock_open(&err);
    assert(sl != NULL && err == 0);
    assert(zc_std_seqlock_write_u64x4_inline(sl, 101u, 202u, 303u, 404u) == 0);
    uint64_t out4[4] = {0};
    assert(zc_std_seqlock_read_u64x4(sl, out4, 4) == 0);
    assert(out4[0] == 101u && out4[1] == 202u && out4[2] == 303u && out4[3] == 404u);
    memset(out4, 0, sizeof(out4));
    assert(zc_std_seqlock_read_u64x4_inline(sl, out4, 4) == 0);
    assert(out4[0] == 101u && out4[3] == 404u);
    assert(zc_std_seqlock_read_u64x4_inline(NULL, out4, 4) == -9);
    assert(zc_std_seqlock_read_u64x4_inline(sl, NULL, 4) == -22);

    /* TripleBuf: open via .c symbol, publish/read via inline & exported symbols */
    void *tb = zc_std_tbuf_open(64u, &err);
    assert(tb != NULL && err == 0);
    uint8_t msg[16];
    for (uint8_t k = 0u; k < 16u; ++k) msg[k] = (uint8_t)(0x50u + k);
    uint8_t dst[16] = {0};
    assert(zc_std_tbuf_publish_inline(tb, msg, 16) == 0);
    assert(zc_std_tbuf_read_inline(tb, dst, 16) == 16);
    assert(memcmp(msg, dst, 16u) == 0);
    assert(zc_std_tbuf_read_inline(NULL, dst, 16) == -9);

    /* VmemVec: open via .c symbol, push/len/get via inline & exported symbols */
    void *vv = zc_std_vvec_open(65536u, 16384u, &err);
    assert(vv != NULL && err == 0);
    assert(zc_std_vvec_push_u64_inline(vv, 777u) == 0);
    assert(zc_std_vvec_push_u64(vv, 888u) == 0);
    assert(zc_std_vvec_len_inline(vv) == 2u);
    assert(zc_std_vvec_len_u64(vv) == 2u);
    assert(zc_std_vvec_get_u64_inline(vv, 0u, &err) == 777u && err == 0);
    assert(zc_std_vvec_get_u64_inline(vv, 1u, &err) == 888u && err == 0);
    assert(zc_std_vvec_len_inline(NULL) == 0u);

    /* Second TU using #define ZC_SHIM_HEADER_INLINE 1 */
    assert(check_macro_inline_tu2(sl, tb, vv) == 0);

#ifdef ZC_WAVE2_RUN_BENCH
    {
        const uint32_t N = 4000000u;
        uint64_t b0 = zc_std_now_ns_inline();
        uint64_t sum_ext = 0u;
        for (uint32_t i = 0u; i < N; ++i) {
            uint64_t r4[4];
            assert(zc_std_seqlock_read_u64x4(sl, r4, 4) == 0);
            sum_ext += r4[0];
        }
        uint64_t b1 = zc_std_now_ns_inline();

        uint64_t b2 = zc_std_now_ns_inline();
        uint64_t sum_inl = 0u;
        for (uint32_t i = 0u; i < N; ++i) {
            uint64_t r4[4];
            assert(zc_std_seqlock_read_u64x4_inline(sl, r4, 4) == 0);
            sum_inl += r4[0];
        }
        uint64_t b3 = zc_std_now_ns_inline();
        assert(sum_ext == sum_inl);
        double ns_ext = (double)(b1 - b0) / (double)N;
        double ns_inl = (double)(b3 - b2) / (double)N;
        printf("[BENCH] #21 SeqLock read (4M ops, no LTO): cross-TU=%.2f ns vs inline=%.2f ns (%.2fx)\n",
               ns_ext, ns_inl, ns_ext / (ns_inl > 0.01 ? ns_inl : 0.01));
    }
#endif

    zc_std_vvec_close(vv);
    zc_std_tbuf_close(tb);
    zc_std_seqlock_close(sl);

    /* Closed handles must be rejected cleanly by inline paths too */
    assert(zc_std_seqlock_read_u64x4_inline(sl, out4, 4) == -9);
    assert(zc_std_tbuf_read_inline(tb, dst, 16) == -9);
    assert(zc_std_vvec_len_inline(vv) == 0u);

    uint64_t t1 = zc_std_now_ns_inline();
    assert(t1 >= t0);
    printf("[PASS] #21 Inline Shim: multi-TU linking, shared extern pools, direct + macro inline verified\n");
    return 0;
}
"""

SHIM_TU2_C = r"""
#define ZC_SHIM_HEADER_INLINE 1
#include "zclang_std_shim_inline.h"

int check_macro_inline_tu2(void *sl, void *tb, void *vv) {
    uint64_t out4[4] = {0};
    if (zc_std_seqlock_read_u64x4(sl, out4, 4) != 0) return 1;
    if (out4[0] != 101u || out4[1] != 202u || out4[2] != 303u || out4[3] != 404u) return 2;
    uint8_t dst[16] = {0};
    if (zc_std_tbuf_read_latest(tb, dst, 16) != 16) return 3;
    if (dst[0] != 0x50u || dst[15] != 0x5Fu) return 4;
    if (zc_std_vvec_len_u64(vv) != 2u) return 5;
    int32_t err = 0;
    if (zc_std_vvec_get_u64(vv, 1u, &err) != 888u || err != 0) return 6;
    if (zc_std_now_ns() == 0u) return 7;
    return 0;
}
"""


def suite_2_core_matrix(cc: str) -> None:
    with tempfile.TemporaryDirectory(prefix="zc_wave2_core_") as td:
        cfile = Path(td) / "test_wave2_core.c"
        cfile.write_text(WAVE2_CORE_TEST_C, encoding="utf-8")

        modes = [
            ("core_O3_bench", ["-O3", "-DZC_WAVE2_RUN_BENCH"]),
            ("core_UBSan", ["-O1", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=all"]),
            ("core_scalar_simd_uring_fb", ["-O3", "-DZC_RT_FORCE_SCALAR_SIMD", "-DZC_URING_FORCE_FALLBACK"]),
            ("core_scalar_UBSan", ["-O1", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                                   "-DZC_RT_FORCE_SCALAR_SIMD", "-DZC_URING_FORCE_FALLBACK"]),
        ]
        for label, extra in modes:
            exe = Path(td) / label
            cmd = [
                cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                "-pthread", f"-I{CSRC_DIR}", *extra, str(cfile), "-o", str(exe), "-lm",
            ]
            run_checked(cmd, f"compile:{label}", require_empty_stderr=True)
            out = run_checked([str(exe)], f"run:{label}")
            assert "ALL WAVE 2 CORE RUNTIME TESTS PASSED" in out
            if label == "core_O3_bench":
                print(out.strip())
            else:
                print(f"[PASS] Matrix mode `{label}`")


def suite_3_inline_shim_matrix(cc: str) -> None:
    with tempfile.TemporaryDirectory(prefix="zc_wave2_shim_") as td:
        tu1 = Path(td) / "tu1.c"
        tu2 = Path(td) / "tu2.c"
        tu1.write_text(SHIM_TU1_C, encoding="utf-8")
        tu2.write_text(SHIM_TU2_C, encoding="utf-8")

        modes = [
            ("shim_O3_bench", ["-O3", "-DZC_WAVE2_RUN_BENCH"]),
            ("shim_UBSan", ["-O1", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=all"]),
            ("shim_fallback_no_uring_dp_atomics", [
                "-O3",
                "-DZC_SHIM_HAVE_URING_HEADER=0",
                "-DZC_SHIM_HAVE_DATAPLANE_HEADER=0",
                "-DZC_DMA_FORCE_NO_ATOMICS=1",
            ]),
        ]
        for label, extra in modes:
            # Compile each TU to a separate .o (no LTO!) to prove real cross-TU linking & inlining
            objs = []
            for idx, src in enumerate((CSRC_DIR / "zclang_std_shim.c", tu1, tu2)):
                obj = Path(td) / f"{label}_{idx}.o"
                cmd_c = [
                    cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    "-pthread", f"-I{CSRC_DIR}", *extra, "-c", str(src), "-o", str(obj),
                ]
                run_checked(cmd_c, f"compile:{label}:obj{idx}", require_empty_stderr=True)
                objs.append(str(obj))

            exe = Path(td) / label
            link_flags = ["-pthread"]
            if any("fsanitize=undefined" in f for f in extra):
                link_flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
            run_checked([cc, *objs, *link_flags, "-o", str(exe)], f"link:{label}", require_empty_stderr=True)
            out = run_checked([str(exe)], f"run:{label}")
            assert "[PASS] #21 Inline Shim" in out
            if label == "shim_O3_bench":
                print(out.strip())
            else:
                print(f"[PASS] Matrix mode `{label}`")


def main() -> None:
    cc = find_cc()
    suite_1_static_audit()
    suite_2_core_matrix(cc)
    suite_3_inline_shim_matrix(cc)
    print("ALL WAVE 2 RUNTIME VERIFICATION & BENCHMARK SUITES PASSED")


if __name__ == "__main__":
    main()
