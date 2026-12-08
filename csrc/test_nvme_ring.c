/*
 * test_nvme_ring.c - Tests & Honest Real-Disk Benchmarks for ZC 4.5
 *                    Amdahl-First SSD/NVMe Ring, `disk soa`, `u4` Streaming,
 *                    Tiered Continuous Ring & GPU 32-Bank SRAM Proofs.
 *
 * Strictly ISO C11:
 *   - ZERO malloc/calloc/realloc/free, NO <stdlib.h>
 *   - ZERO float/double (exact uint64_t nanosecond & tenth-MB/s integer math)
 *   - Strict-aliasing safe (memcpy everywhere)
 *   - Always unlinks all temporary test files cleanly on exit.
 */

#include "zcvid_nvme_ring.h"

#include <inttypes.h>
#include <stdio.h>
#include <time.h>

#if defined(_WIN32)
#  include <process.h>
#  define ZC_TEST_PID() ((unsigned long)_getpid())
#  define ZC_TEST_UNLINK(p) _unlink(p)
#else
#  define ZC_TEST_PID() ((unsigned long)getpid())
#  define ZC_TEST_UNLINK(p) unlink(p)
#endif

static uint64_t zc_now_ns(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq, ctr;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&ctr);
    return (uint64_t)ctr.QuadPart * UINT64_C(1000000000) / (uint64_t)freq.QuadPart;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
#endif
}

static uint64_t zc_mb_per_sec_tenths(uint64_t bytes, uint64_t elapsed_ns) {
    if (elapsed_ns == 0u) {
        return 0u;
    }
    /* (bytes / 1e6) / (elapsed_ns / 1e9) * 10 = (bytes * 10000) / elapsed_ns */
    if (bytes <= UINT64_MAX / UINT64_C(10000)) {
        return (bytes * UINT64_C(10000)) / elapsed_ns;
    }
    return (bytes / elapsed_ns) * UINT64_C(10000);
}

static uint64_t zc_speedup_hundredths(uint64_t slow_ns, uint64_t fast_ns) {
    if (fast_ns == 0u) {
        return 0u;
    }
    if (slow_ns <= UINT64_MAX / UINT64_C(100)) {
        return (slow_ns * UINT64_C(100)) / fast_ns;
    }
    return (slow_ns / fast_ns) * UINT64_C(100);
}

/* Deterministic mixing pattern for bit-exact verification. */
static uint32_t zc_pattern_u32(uint64_t idx) {
    uint64_t x = idx * UINT64_C(0x9E3779B97F4A7C15) + UINT64_C(0xBF58476D1CE4E5B9);
    x ^= (x >> 30u);
    x *= UINT64_C(0x94D049BB133111EB);
    x ^= (x >> 31u);
    return (uint32_t)x;
}

/* Pick a real-disk temp directory (/var/tmp on Linux, fallback "."). */
static void zc_make_temp_path(char *buf, size_t cap, const char *tag) {
    unsigned long pid = ZC_TEST_PID();
#if defined(_WIN32)
    (void)snprintf(buf, cap, ".\\zc_nvme_%s_%lu.bin", tag, pid);
#else
    if (access("/var/tmp", W_OK) == 0) {
        (void)snprintf(buf, cap, "/var/tmp/zc_nvme_%s_%lu.bin", tag, pid);
    } else {
        (void)snprintf(buf, cap, "./zc_nvme_%s_%lu.bin", tag, pid);
    }
#endif
}

static int zc_write_raw_file(const char *path, const uint8_t *data, size_t len) {
#if defined(_WIN32)
    int fd = _open(path, _O_WRONLY | _O_CREAT | _O_TRUNC | _O_BINARY, _S_IREAD | _S_IWRITE);
    if (fd < 0) {
        return -errno;
    }
#else
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        return -errno;
    }
#  if defined(__linux__)
    {
        int fa = posix_fallocate(fd, 0, (off_t)len);
        (void)fa;
    }
#  endif
#endif
    int rc = zc_nvme_portable_pwrite_all(fd, data, len, 0u);
    (void)zc_nvme_close_file(fd);
    return rc;
}

#define CHECK(cond)                                                          \
    do {                                                                     \
        if (!(cond)) {                                                       \
            fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond); \
            return -1;                                                       \
        }                                                                    \
    } while (0)

/* =========================================================================
 * Test 1: ZcNvmeRing QD=1..32 Bit-Exactness, -EBUSY Close Guard & Edge Cases
 * ========================================================================= */

static int test_nvme_ring_and_inflight_safety(const char *raw_path, const uint8_t *ref_buf, size_t file_bytes) {
    printf("[Test 1] ZcNvmeRing QD=1..32 async reads, -EBUSY close guard & edge cases...\n");

    /* Invalid argument checks */
    {
        ZcNvmeRing bad;
        CHECK(zc_nvme_ring_init(NULL, 16u, 65536u) == -EINVAL);
        CHECK(zc_nvme_ring_init(&bad, 0u, 65536u) == -EINVAL);
        CHECK(zc_nvme_ring_init(&bad, ZC_NVME_MAX_QD + 1u, 65536u) == -EINVAL);
        CHECK(zc_nvme_ring_init(&bad, 8u, 0u) == -EINVAL);
        CHECK(zc_nvme_ring_close(NULL) == -EINVAL);
        CHECK(zc_nvme_open_file(NULL, true, NULL, NULL) == -EINVAL);
    }

    int  fd        = -1;
    bool is_direct = false;
    int  rc        = zc_nvme_open_file(raw_path, true, &fd, &is_direct);
    CHECK(rc == 0 && fd >= 0);

    const uint32_t chunk_bytes = 65536u;
    const uint32_t qds[4]      = {1u, 4u, 16u, 32u};
    bool           uring_seen  = false;

    for (size_t qi = 0u; qi < 4u; ++qi) {
        uint32_t qd = qds[qi];
        ZcNvmeRing ring;
        rc = zc_nvme_ring_init(&ring, qd, chunk_bytes);
        CHECK(rc == 0);
        CHECK(ring.open);
        CHECK(ring.slot_stride >= chunk_bytes);
        CHECK((ring.slot_stride % ring.page_size) == 0u);
        uring_seen = ring.using_io_uring;

        /* Verify every DMA slot buffer is OS page-aligned for O_DIRECT. */
        for (uint32_t s = 0u; s < qd; ++s) {
            uintptr_t addr = (uintptr_t)zc_nvme_slot_buf(&ring, s);
            CHECK(addr != 0u);
            CHECK((addr % ring.page_size) == 0u);
        }

        /* Bounds & state error checks */
        CHECK(zc_nvme_ring_submit_read(&ring, fd, qd, 0u, chunk_bytes) == -ERANGE);
        CHECK(zc_nvme_ring_submit_read(&ring, fd, 0u, 0u, 0u) == -ERANGE);
        CHECK(zc_nvme_ring_submit_read(&ring, fd, 0u, 0u, (uint32_t)ring.slot_stride + 1u) == -ERANGE);

        /* Stage `qd` concurrent reads at distinct offsets and flush in 1 batch. */
        for (uint32_t s = 0u; s < qd; ++s) {
            uint64_t off = (uint64_t)s * (uint64_t)chunk_bytes;
            CHECK(off + chunk_bytes <= file_bytes);
            CHECK(zc_nvme_ring_submit_read(&ring, fd, s, off, chunk_bytes) == 0);
        }
        /* Re-staging an already-STAGED slot must return -EBUSY. */
        CHECK(zc_nvme_ring_submit_read(&ring, fd, 0u, 0u, chunk_bytes) == -EBUSY);

        int flushed = zc_nvme_ring_flush(&ring);
        CHECK(flushed == (int)qd);
        CHECK(ring.in_flight == qd);
        CHECK(ring.staged_count == 0u);

        /* Structured IN_FLIGHT safety: MUST refuse close with -EBUSY! */
        CHECK(zc_nvme_ring_close(&ring) == -EBUSY);
        CHECK(ring.open);
        CHECK(ring.in_flight == qd);

        /* Re-staging an IN_FLIGHT slot must return -EBUSY. */
        CHECK(zc_nvme_ring_submit_read(&ring, fd, 0u, 0u, chunk_bytes) == -EBUSY);

        /* Reap all `qd` reads and verify bit-exact match vs ref_buf AND pread. */
        uint32_t reaped_total = 0u;
        uint64_t seen_mask    = 0u;
        while (reaped_total < qd) {
            uint32_t slots[ZC_NVME_MAX_QD];
            int32_t  res[ZC_NVME_MAX_QD];
            uint32_t got = 0u;
            rc = zc_nvme_ring_reap(&ring, 1u, slots, res, qd, &got);
            CHECK(rc == 0 && got > 0u);
            for (uint32_t k = 0u; k < got; ++k) {
                uint32_t s = slots[k];
                CHECK(s < qd);
                CHECK((seen_mask & (UINT64_C(1) << s)) == 0u);
                seen_mask |= (UINT64_C(1) << s);
                CHECK(res[k] == (int32_t)chunk_bytes);
                uint64_t off = (uint64_t)s * (uint64_t)chunk_bytes;
                CHECK(memcmp(zc_nvme_slot_buf(&ring, s), ref_buf + off, chunk_bytes) == 0);
            }
            reaped_total += got;
        }
        CHECK(ring.in_flight == 0u);

        /* Cross-check slot 0 directly against portable pread. */
        {
            uint8_t *pread_buf = zc_nvme_os_alloc_pages(chunk_bytes);
            CHECK(pread_buf != NULL);
            int32_t pr = zc_nvme_portable_pread(fd, pread_buf, chunk_bytes, 0u);
            CHECK(pr == (int32_t)chunk_bytes);
            CHECK(memcmp(zc_nvme_slot_buf(&ring, 0u), pread_buf, chunk_bytes) == 0);
            zc_nvme_os_free_pages(pread_buf, chunk_bytes);
        }

        /* Now close succeeds, and double-close is completely safe (-EBADF). */
        CHECK(zc_nvme_ring_close(&ring) == 0);
        CHECK(!ring.open);
        CHECK(zc_nvme_ring_close(&ring) == -EBADF);
    }

    (void)zc_nvme_close_file(fd);
    printf("  PASS: QD=1..32 bit-exact, -EBUSY close guard & double-close safe "
           "(io_uring=%s, O_DIRECT=%s, page_size=%zu B)\n",
           uring_seen ? "ACTIVE" : "FALLBACK",
           is_direct ? "ACTIVE" : "BUFFERED",
           zc_nvme_os_page_size());
    return 0;
}

/* =========================================================================
 * Test 2: `disk soa` Column Pruning (16 cols x 65,536 rows -> exact 8x reduction)
 * ========================================================================= */

static int test_disk_soa_pruning(
    const char      *aos_path,
    const char      *soa_path,
    ZcDiskSoaHeader *out_soa_hdr,
    uint64_t        *out_ref_sum
) {
    printf("[Test 2] `disk soa` 16-col x 65,536-row table -> 2-col pruned query (exact 8x I/O)...\n");

    const uint32_t num_cols    = 16u;
    const uint64_t num_rows    = 65536u;
    const uint32_t elem_bytes  = (uint32_t)sizeof(uint32_t);
    const size_t   col_bytes   = (size_t)(num_rows * elem_bytes);   /* 262,144 B */
    const size_t   table_bytes = (size_t)num_cols * col_bytes;      /* 4,194,304 B = 4 MiB */

    uint8_t *aos_mem = zc_nvme_os_alloc_pages(table_bytes);
    uint8_t *soa_mem = zc_nvme_os_alloc_pages(table_bytes);
    CHECK(aos_mem != NULL && soa_mem != NULL);

    const void *col_ptrs[16];
    for (uint32_t c = 0u; c < num_cols; ++c) {
        col_ptrs[c] = soa_mem + (size_t)c * col_bytes;
    }

    const uint32_t col_a = 3u;
    const uint32_t col_b = 11u;
    uint64_t ref_sum = 0u;

    for (uint64_t r = 0u; r < num_rows; ++r) {
        for (uint32_t c = 0u; c < num_cols; ++c) {
            uint32_t val = zc_pattern_u32(r * UINT64_C(16) + (uint64_t)c);
            size_t aos_off = (size_t)(r * num_cols + c) * sizeof(uint32_t);
            size_t soa_off = (size_t)c * col_bytes + (size_t)r * sizeof(uint32_t);
            memcpy(aos_mem + aos_off, &val, sizeof(val));
            memcpy(soa_mem + soa_off, &val, sizeof(val));
            if (c == col_a || c == col_b) {
                ref_sum += (uint64_t)val;
            }
        }
    }

    int rc = zc_write_raw_file(aos_path, aos_mem, table_bytes);
    CHECK(rc == 0);

    ZcDiskSoaHeader written_hdr;
    rc = zc_disk_soa_write_file(soa_path, num_cols, num_rows, elem_bytes, col_ptrs, &written_hdr);
    CHECK(rc == 0);

    /* Open `disk soa` slab with O_DIRECT and read ONLY 2/16 columns via QD=16 ring. */
    int  soa_fd    = -1;
    bool is_direct = false;
    rc = zc_nvme_open_file(soa_path, true, &soa_fd, &is_direct);
    CHECK(rc == 0 && soa_fd >= 0);

    ZcNvmeRing ring;
    rc = zc_nvme_ring_init(&ring, 16u, 65536u);
    CHECK(rc == 0);

    ZcDiskSoaHeader disk_hdr;
    rc = zc_disk_soa_read_header(&ring, soa_fd, &disk_hdr);
    CHECK(rc == 0);
    CHECK(disk_hdr.num_cols == num_cols && disk_hdr.num_rows == num_rows &&
          disk_hdr.elem_bytes == elem_bytes);

    uint8_t *dst_a = zc_nvme_os_alloc_pages(col_bytes);
    uint8_t *dst_b = zc_nvme_os_alloc_pages(col_bytes);
    CHECK(dst_a != NULL && dst_b != NULL);

    uint8_t *dst_bufs[16];
    memset(dst_bufs, 0, sizeof(dst_bufs));
    dst_bufs[col_a] = dst_a;
    dst_bufs[col_b] = dst_b;

    uint64_t col_mask      = (UINT64_C(1) << col_a) | (UINT64_C(1) << col_b);
    uint64_t soa_disk_read = 0u;
    rc = zc_disk_soa_read_columns(&ring, soa_fd, &disk_hdr, col_mask, dst_bufs, &soa_disk_read);
    CHECK(rc == 0);

    /* Assert EXACT 8x fewer disk bytes read: 524,288 B vs 4,194,304 B! */
    CHECK(soa_disk_read == UINT64_C(524288));
    CHECK((uint64_t)table_bytes == UINT64_C(4194304));
    CHECK(soa_disk_read * UINT64_C(8) == (uint64_t)table_bytes);

    /* Verify bit-exact column content and exact 64-bit column sum. */
    CHECK(memcmp(dst_a, soa_mem + (size_t)col_a * col_bytes, col_bytes) == 0);
    CHECK(memcmp(dst_b, soa_mem + (size_t)col_b * col_bytes, col_bytes) == 0);

    uint64_t soa_sum = 0u;
    for (uint64_t r = 0u; r < num_rows; ++r) {
        uint32_t va = 0u;
        uint32_t vb = 0u;
        memcpy(&va, dst_a + (size_t)r * sizeof(uint32_t), sizeof(va));
        memcpy(&vb, dst_b + (size_t)r * sizeof(uint32_t), sizeof(vb));
        soa_sum += (uint64_t)va + (uint64_t)vb;
    }
    CHECK(soa_sum == ref_sum);

    CHECK(zc_nvme_ring_close(&ring) == 0);
    (void)zc_nvme_close_file(soa_fd);

    zc_nvme_os_free_pages(dst_a, col_bytes);
    zc_nvme_os_free_pages(dst_b, col_bytes);
    zc_nvme_os_free_pages(aos_mem, table_bytes);
    zc_nvme_os_free_pages(soa_mem, table_bytes);

    if (out_soa_hdr != NULL) {
        *out_soa_hdr = disk_hdr;
    }
    if (out_ref_sum != NULL) {
        *out_ref_sum = ref_sum;
    }

    printf("  PASS: `disk soa` read %" PRIu64 " B vs %" PRIu64 " B AoS (exact 8x I/O pruning), "
           "sum=%" PRIu64 " bit-exact (O_DIRECT=%s)\n",
           soa_disk_read, (uint64_t)table_bytes, soa_sum,
           is_direct ? "ACTIVE" : "BUFFERED");
    return 0;
}

/* =========================================================================
 * Test 3: Zero-Materialization `u4` Bit-Packed Streaming (8x smaller on disk)
 * ========================================================================= */

static int test_u4_zero_materialization_stream(
    const char     *u32_path,
    const char     *u4_path,
    const uint32_t *activations,
    uint64_t        num_weights,
    uint64_t       *out_ref_dot
) {
    printf("[Test 3] Zero-materialization `u4` bit-packed streaming (%" PRIu64 " weights)...\n",
           num_weights);

    uint64_t u4_bytes  = zc_u4_packed_size(num_weights);         /* 1,048,576 B = 1 MiB */
    uint64_t u32_bytes = num_weights * (uint64_t)sizeof(uint32_t); /* 8,388,608 B = 8 MiB */
    CHECK(u4_bytes == UINT64_C(1048576));
    CHECK(u32_bytes == UINT64_C(8388608));
    CHECK(u4_bytes * UINT64_C(8) == u32_bytes);

    uint8_t *raw_u4_weights = zc_nvme_os_alloc_pages((size_t)num_weights);
    uint8_t *packed_u4      = zc_nvme_os_alloc_pages((size_t)u4_bytes);
    uint8_t *unpacked_u32   = zc_nvme_os_alloc_pages((size_t)u32_bytes);
    CHECK(raw_u4_weights != NULL && packed_u4 != NULL && unpacked_u32 != NULL);

    uint64_t ref_dot = 0u;
    for (uint64_t i = 0u; i < num_weights; ++i) {
        uint8_t  w   = (uint8_t)(zc_pattern_u32(i + UINT64_C(777)) & 0x0Fu);
        uint32_t w32 = (uint32_t)w;
        raw_u4_weights[i] = w;
        memcpy(unpacked_u32 + (size_t)i * sizeof(uint32_t), &w32, sizeof(w32));
        ref_dot += (uint64_t)w * (uint64_t)activations[i];
    }

    CHECK(zc_u4_pack_bytes(raw_u4_weights, num_weights, packed_u4) == 0);
    CHECK(zc_write_raw_file(u4_path, packed_u4, (size_t)u4_bytes) == 0);
    CHECK(zc_write_raw_file(u32_path, unpacked_u32, (size_t)u32_bytes) == 0);

    /* Stream u4 packed file via ZcNvmeRing QD=16 with ZERO unpacked u32[] RAM materialization! */
    int  u4_fd     = -1;
    bool is_direct = false;
    int  rc        = zc_nvme_open_file(u4_path, true, &u4_fd, &is_direct);
    CHECK(rc == 0 && u4_fd >= 0);

    ZcNvmeRing ring;
    CHECK(zc_nvme_ring_init(&ring, 16u, 65536u) == 0);

    uint64_t stream_dot   = 0u;
    uint64_t stream_bytes = 0u;
    rc = zc_nvme_stream_dot_u4(
        &ring, u4_fd, 0u, num_weights, activations, &stream_dot, &stream_bytes
    );
    CHECK(rc == 0);
    CHECK(stream_bytes == u4_bytes);
    CHECK(stream_dot == ref_dot);
    CHECK(ring.in_flight == 0u);

    /* Edge case: odd weight count across multiple chunks (131,073 weights). */
    {
        uint64_t odd_n   = UINT64_C(131073);
        uint64_t odd_ref = 0u;
        for (uint64_t i = 0u; i < odd_n; ++i) {
            odd_ref += (uint64_t)raw_u4_weights[i] * (uint64_t)activations[i];
        }
        uint64_t odd_dot   = 0u;
        uint64_t odd_bytes = 0u;
        rc = zc_nvme_stream_dot_u4(&ring, u4_fd, 0u, odd_n, activations, &odd_dot, &odd_bytes);
        CHECK(rc == 0);
        CHECK(odd_bytes == zc_u4_packed_size(odd_n));
        CHECK(odd_dot == odd_ref);
    }

    CHECK(zc_nvme_ring_close(&ring) == 0);
    (void)zc_nvme_close_file(u4_fd);

    zc_nvme_os_free_pages(raw_u4_weights, (size_t)num_weights);
    zc_nvme_os_free_pages(packed_u4, (size_t)u4_bytes);
    zc_nvme_os_free_pages(unpacked_u32, (size_t)u32_bytes);

    if (out_ref_dot != NULL) {
        *out_ref_dot = ref_dot;
    }

    printf("  PASS: `u4` streamed %" PRIu64 " B vs %" PRIu64 " B `u32` (exact 8x smaller), "
           "dot=%" PRIu64 " bit-exact with 0 RAM materialization (O_DIRECT=%s)\n",
           stream_bytes, u32_bytes, stream_dot, is_direct ? "ACTIVE" : "BUFFERED");
    return 0;
}

/* =========================================================================
 * Test 4: ZcTieredRing (128 chunks = 8 MiB), Little's Law & GPU 32-Bank SRAM
 * ========================================================================= */

typedef struct TieredVerifyCtx {
    const uint8_t *ref_buf;
    uint64_t       expected_idx;
    uint64_t       total_bytes;
    uint64_t       checksum;
    uint32_t       chunk_bytes;
} TieredVerifyCtx;

static int tiered_verify_cb(
    const uint8_t *chunk_ptr,
    uint32_t       chunk_len,
    uint64_t       chunk_idx,
    void          *ctx
) {
    TieredVerifyCtx *c = (TieredVerifyCtx *)ctx;
    if (chunk_idx != c->expected_idx) {
        return -EINVAL;
    }
    uint64_t off = chunk_idx * (uint64_t)c->chunk_bytes;
    if (memcmp(chunk_ptr, c->ref_buf + off, (size_t)chunk_len) != 0) {
        return -EIO;
    }
    uint64_t acc = 0u;
    for (uint32_t i = 0u; i < chunk_len; i += 4u) {
        uint32_t w = 0u;
        memcpy(&w, chunk_ptr + i, sizeof(w));
        acc += (uint64_t)w;
    }
    c->checksum     += acc;
    c->total_bytes  += (uint64_t)chunk_len;
    c->expected_idx += 1u;
    return 0;
}

static int test_tiered_ring_little_law_and_gpu_32bank(
    const char    *raw_path,
    const uint8_t *ref_buf,
    size_t         file_bytes
) {
    printf("[Test 4] ZcTieredRing (128 chunks = 8 MiB), Little's Law & GPU 32-Bank SRAM...\n");

    /* 4a. ZcTieredRing continuous sliding window over 128 x 64 KiB = 8 MiB */
    int  fd        = -1;
    bool is_direct = false;
    int  rc        = zc_nvme_open_file(raw_path, true, &fd, &is_direct);
    CHECK(rc == 0 && fd >= 0);

    ZcNvmeRing ring;
    CHECK(zc_nvme_ring_init(&ring, 32u, 65536u) == 0);

    TieredVerifyCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.ref_buf     = ref_buf;
    ctx.chunk_bytes = 65536u;

    rc = zc_tiered_ring_stream(&ring, fd, (uint64_t)file_bytes, 65536u, 16u, tiered_verify_cb, &ctx);
    CHECK(rc == 0);
    CHECK(ctx.expected_idx == UINT64_C(128));
    CHECK(ctx.total_bytes == (uint64_t)file_bytes);
    CHECK(ring.in_flight == 0u);
    CHECK(zc_nvme_ring_close(&ring) == 0);
    (void)zc_nvme_close_file(fd);

    /* 4b. Little's Law exactness (matching Lean Theorems 1 & 2) */
    CHECK(zc_little_law_min_depth(0u, 5000u) == 0u);
    CHECK(zc_little_law_min_depth(100000u, 5000u) == 20u);
    CHECK(zc_little_law_min_depth(100001u, 5000u) == 21u);
    CHECK(zc_little_law_min_depth(1u, 5000u) == 1u);
    for (uint64_t lat = 1u; lat <= 200u; ++lat) {
        for (uint64_t calc = 1u; calc <= 32u; ++calc) {
            uint64_t d = zc_little_law_min_depth(lat, calc);
            CHECK(d >= 1u);
            CHECK(d * calc >= lat);
            CHECK((d - 1u) * calc < lat);
        }
    }

    /* 4c. GPU 32-Bank SRAM conflict-free bijection (matching Lean Theorem 5a) */
    {
        uint32_t bad_stride = 32u;
        uint32_t bad_mask   = 0u;
        for (uint32_t t = 0u; t < 32u; ++t) {
            bad_mask |= (UINT32_C(1) << ((t * bad_stride) % 32u));
        }
        /* stride=32 collapses all 32 warp lanes onto bank 0 (1/32 bank -> 32-way conflict!) */
        CHECK(bad_mask == UINT32_C(1));

        uint32_t good_stride = zc_gpu_sram_coprime_stride(32u);
        CHECK(good_stride == 33u);
        uint32_t good_mask = 0u;
        for (uint32_t t = 0u; t < 32u; ++t) {
            good_mask |= (UINT32_C(1) << ((t * good_stride) % 32u));
        }
        /* stride=33 hits all 32/32 distinct banks (0 conflicts!) */
        CHECK(good_mask == UINT32_C(0xFFFFFFFF));

        /* Exhaustively verify every odd stride 1..63 hits 32/32 banks. */
        for (uint32_t cols = 0u; cols < 64u; ++cols) {
            uint32_t st = zc_gpu_sram_coprime_stride(cols);
            CHECK((st & 1u) == 1u);
            uint32_t mask = 0u;
            for (uint32_t t = 0u; t < 32u; ++t) {
                mask |= (UINT32_C(1) << ((t * st) % 32u));
            }
            CHECK(mask == UINT32_C(0xFFFFFFFF));
        }
    }

    /* 4d. AARA SRAM tile-fusion budget check (matching Lean Theorem 5b) */
    CHECK(zc_sram_tile_fits(16384u, 16384u, 16384u, 49152u));
    CHECK(!zc_sram_tile_fits(16384u, 16384u, 16385u, 49152u));

    printf("  PASS: ZcTieredRing 128/128 chunks bit-exact (checksum=%" PRIu64 "), "
           "Little's Law tight, GPU SRAM stride=33 -> 32/32 banks vs stride=32 -> 1/32 bank\n",
           ctx.checksum);
    return 0;
}

/* =========================================================================
 * Benchmark Suite: Honest Real-Disk NVMe / SSD Measurements (O_DIRECT)
 * ========================================================================= */

static int bench_real_disk_suite(
    const char            *raw_path,
    size_t                 raw_bytes,
    const char            *aos_path,
    const char            *soa_path,
    const ZcDiskSoaHeader *soa_hdr,
    uint64_t               soa_ref_sum,
    const char            *u32_path,
    const char            *u4_path,
    const uint32_t        *activations,
    uint64_t               num_weights,
    uint64_t               ref_dot
) {
    printf("\n=== Honest Real-Disk Benchmarks (file dir: %s) ===\n", raw_path);

    /* ---------------------------------------------------------------------
     * Benchmark 1: pread QD=1 vs ZcNvmeRing io_uring QD=32 (8 MiB file)
     * --------------------------------------------------------------------- */
    {
        int  fd        = -1;
        bool is_direct = false;
        CHECK(zc_nvme_open_file(raw_path, true, &fd, &is_direct) == 0);

        const uint32_t chunk_bytes = 65536u;
        const uint64_t num_chunks  = (uint64_t)raw_bytes / (uint64_t)chunk_bytes; /* 128 */
        const uint32_t passes      = 4u; /* 32 MiB total read */
        uint64_t       total_read  = (uint64_t)raw_bytes * (uint64_t)passes;

        /* 1a. Synchronous pread QD=1 */
        uint8_t *pbuf = zc_nvme_os_alloc_pages(chunk_bytes);
        CHECK(pbuf != NULL);
        uint64_t pread_sum = 0u;
        uint64_t t0 = zc_now_ns();
        for (uint32_t p = 0u; p < passes; ++p) {
            for (uint64_t c = 0u; c < num_chunks; ++c) {
                int32_t r = zc_nvme_portable_pread(fd, pbuf, chunk_bytes, c * chunk_bytes);
                CHECK(r == (int32_t)chunk_bytes);
                uint32_t first = 0u;
                memcpy(&first, pbuf, sizeof(first));
                pread_sum += (uint64_t)first;
            }
        }
        uint64_t pread_ns = zc_now_ns() - t0;
        zc_nvme_os_free_pages(pbuf, chunk_bytes);

        /* 1b. ZcNvmeRing io_uring QD=32 */
        ZcNvmeRing ring;
        CHECK(zc_nvme_ring_init(&ring, 32u, chunk_bytes) == 0);
        bool uring_active = ring.using_io_uring;

        uint64_t ring_sum = 0u;
        uint64_t t1 = zc_now_ns();
        for (uint32_t p = 0u; p < passes; ++p) {
            uint64_t next_c = 0u;
            uint32_t free_slots[32];
            uint32_t n_free = 32u;
            for (uint32_t i = 0u; i < 32u; ++i) {
                free_slots[i] = i;
            }
            while (next_c < num_chunks || ring.in_flight > 0u) {
                uint32_t staged = 0u;
                while (next_c < num_chunks && n_free > 0u) {
                    uint32_t s = free_slots[--n_free];
                    CHECK(zc_nvme_ring_submit_read(&ring, fd, s, next_c * chunk_bytes, chunk_bytes) == 0);
                    next_c++;
                    staged++;
                }
                if (staged > 0u) {
                    CHECK(zc_nvme_ring_flush(&ring) == (int)staged);
                }
                uint32_t rslots[32];
                int32_t  rres[32];
                uint32_t got = 0u;
                uint32_t half  = (ring.in_flight >= 4u) ? (ring.in_flight / 2u) : 1u;
                uint32_t min_w = (next_c >= num_chunks) ? ring.in_flight : half;
                CHECK(zc_nvme_ring_reap(&ring, min_w, rslots, rres, 32u, &got) == 0);
                for (uint32_t k = 0u; k < got; ++k) {
                    CHECK(rres[k] == (int32_t)chunk_bytes);
                    uint32_t first = 0u;
                    memcpy(&first, zc_nvme_slot_buf(&ring, rslots[k]), sizeof(first));
                    ring_sum += (uint64_t)first;
                    free_slots[n_free++] = rslots[k];
                }
            }
        }
        uint64_t ring_ns = zc_now_ns() - t1;
        uint64_t ring_syscalls = ring.io_syscalls;
        CHECK(ring_sum == pread_sum);
        CHECK(zc_nvme_ring_close(&ring) == 0);
        (void)zc_nvme_close_file(fd);

        uint64_t pread_mbs = zc_mb_per_sec_tenths(total_read, pread_ns);
        uint64_t ring_mbs  = zc_mb_per_sec_tenths(total_read, ring_ns);
        uint64_t spd       = zc_speedup_hundredths(pread_ns, ring_ns);
        printf("[Bench 1] pread QD=1 vs ZcNvmeRing QD=32 (%" PRIu64 " B = 4x8 MiB, io_uring=%s, O_DIRECT=%s)\n",
               total_read, uring_active ? "ACTIVE" : "FALLBACK", is_direct ? "ACTIVE" : "BUFFERED");
        printf("  pread QD=1      : %" PRIu64 " us | %" PRIu64 ".%" PRIu64 " MB/s | %" PRIu64 " B | syscalls=%" PRIu64 "\n",
               pread_ns / 1000u, pread_mbs / 10u, pread_mbs % 10u, total_read, num_chunks * passes);
        printf("  ZcNvmeRing QD=32: %" PRIu64 " us | %" PRIu64 ".%" PRIu64 " MB/s | %" PRIu64 " B | syscalls=%" PRIu64 " | ratio=%" PRIu64 ".%02" PRIu64 "x\n",
               ring_ns / 1000u, ring_mbs / 10u, ring_mbs % 10u, total_read, ring_syscalls, spd / 100u, spd % 100u);
    }

    /* ---------------------------------------------------------------------
     * Benchmark 2: Full 16-col AoS scan (4 MiB) vs `disk soa` 2-col scan (512 KiB)
     * --------------------------------------------------------------------- */
    {
        const uint32_t passes    = 4u;
        const size_t   aos_size  = 4194304u;
        const size_t   col_bytes = 262144u;
        const uint32_t col_a     = 3u;
        const uint32_t col_b     = 11u;

        int  aos_fd = -1, soa_fd = -1;
        bool aos_dir = false, soa_dir = false;
        CHECK(zc_nvme_open_file(aos_path, true, &aos_fd, &aos_dir) == 0);
        CHECK(zc_nvme_open_file(soa_path, true, &soa_fd, &soa_dir) == 0);

        ZcNvmeRing ring;
        CHECK(zc_nvme_ring_init(&ring, 16u, 65536u) == 0);
        bool uring_active = ring.using_io_uring;

        /* 2a. Full 16-col AoS scan via ZcNvmeRing QD=16 */
        uint8_t *aos_buf = zc_nvme_os_alloc_pages(aos_size);
        CHECK(aos_buf != NULL);
        uint64_t aos_sum = 0u;
        uint64_t t0 = zc_now_ns();
        for (uint32_t p = 0u; p < passes; ++p) {
            uint64_t nchunks = aos_size / 65536u;
            uint64_t next_c  = 0u;
            uint32_t fslots[16];
            uint32_t nf = 16u;
            uint64_t slot_off[16];
            for (uint32_t i = 0u; i < 16u; ++i) {
                fslots[i]   = i;
                slot_off[i] = 0u;
            }
            while (next_c < nchunks || ring.in_flight > 0u) {
                uint32_t st = 0u;
                while (next_c < nchunks && nf > 0u) {
                    uint32_t s = fslots[--nf];
                    slot_off[s] = next_c * 65536u;
                    CHECK(zc_nvme_ring_submit_read(&ring, aos_fd, s, slot_off[s], 65536u) == 0);
                    next_c++;
                    st++;
                }
                if (st > 0u) {
                    CHECK(zc_nvme_ring_flush(&ring) == (int)st);
                }
                uint32_t rslots[16];
                int32_t  rres[16];
                uint32_t got = 0u;
                uint32_t half = (ring.in_flight >= 4u) ? (ring.in_flight / 2u) : 1u;
                uint32_t mw   = (next_c >= nchunks) ? ring.in_flight : half;
                CHECK(zc_nvme_ring_reap(&ring, mw, rslots, rres, 16u, &got) == 0);
                for (uint32_t k = 0u; k < got; ++k) {
                    CHECK(rres[k] == 65536);
                    memcpy(aos_buf + slot_off[rslots[k]], zc_nvme_slot_buf(&ring, rslots[k]), 65536u);
                    fslots[nf++] = rslots[k];
                }
            }
            uint64_t pass_sum = 0u;
            for (uint64_t r = 0u; r < 65536u; ++r) {
                uint32_t va = 0u, vb = 0u;
                memcpy(&va, aos_buf + (size_t)(r * 16u + col_a) * 4u, 4u);
                memcpy(&vb, aos_buf + (size_t)(r * 16u + col_b) * 4u, 4u);
                pass_sum += (uint64_t)va + (uint64_t)vb;
            }
            CHECK(pass_sum == soa_ref_sum);
            aos_sum = pass_sum;
        }
        uint64_t aos_ns = zc_now_ns() - t0;
        zc_nvme_os_free_pages(aos_buf, aos_size);

        /* 2b. `disk soa` 2-col pruned scan via ZcNvmeRing QD=16 */
        uint8_t *dst_a = zc_nvme_os_alloc_pages(col_bytes);
        uint8_t *dst_b = zc_nvme_os_alloc_pages(col_bytes);
        CHECK(dst_a != NULL && dst_b != NULL);
        uint8_t *dst_bufs[16];
        memset(dst_bufs, 0, sizeof(dst_bufs));
        dst_bufs[col_a] = dst_a;
        dst_bufs[col_b] = dst_b;
        uint64_t col_mask = (UINT64_C(1) << col_a) | (UINT64_C(1) << col_b);

        uint64_t soa_bytes_total = 0u;
        uint64_t soa_sum         = 0u;
        uint64_t t1 = zc_now_ns();
        for (uint32_t p = 0u; p < passes; ++p) {
            uint64_t bred = 0u;
            CHECK(zc_disk_soa_read_columns(&ring, soa_fd, soa_hdr, col_mask, dst_bufs, &bred) == 0);
            soa_bytes_total += bred;
            uint64_t pass_sum = 0u;
            for (uint64_t r = 0u; r < 65536u; ++r) {
                uint32_t va = 0u, vb = 0u;
                memcpy(&va, dst_a + (size_t)r * 4u, 4u);
                memcpy(&vb, dst_b + (size_t)r * 4u, 4u);
                pass_sum += (uint64_t)va + (uint64_t)vb;
            }
            CHECK(pass_sum == soa_ref_sum);
            soa_sum = pass_sum;
        }
        uint64_t soa_ns = zc_now_ns() - t1;
        CHECK(aos_sum == soa_sum);

        zc_nvme_os_free_pages(dst_a, col_bytes);
        zc_nvme_os_free_pages(dst_b, col_bytes);
        CHECK(zc_nvme_ring_close(&ring) == 0);
        (void)zc_nvme_close_file(aos_fd);
        (void)zc_nvme_close_file(soa_fd);

        uint64_t aos_bytes_total = (uint64_t)aos_size * (uint64_t)passes;
        uint64_t aos_mbs = zc_mb_per_sec_tenths(aos_bytes_total, aos_ns);
        uint64_t soa_mbs = zc_mb_per_sec_tenths(soa_bytes_total, soa_ns);
        uint64_t spd     = zc_speedup_hundredths(aos_ns, soa_ns);
        printf("[Bench 2] Full 16-col AoS vs `disk soa` 2-col pruned (4 passes, io_uring=%s, O_DIRECT=%s/%s)\n",
               uring_active ? "ACTIVE" : "FALLBACK",
               aos_dir ? "ACTIVE" : "BUFFERED", soa_dir ? "ACTIVE" : "BUFFERED");
        printf("  AoS 16-col scan : %" PRIu64 " us | %" PRIu64 ".%" PRIu64 " MB/s | %" PRIu64 " B read\n",
               aos_ns / 1000u, aos_mbs / 10u, aos_mbs % 10u, aos_bytes_total);
        printf("  disk soa 2-col  : %" PRIu64 " us | %" PRIu64 ".%" PRIu64 " MB/s | %" PRIu64 " B read (8x less I/O) | speedup=%" PRIu64 ".%02" PRIu64 "x\n",
               soa_ns / 1000u, soa_mbs / 10u, soa_mbs % 10u, soa_bytes_total, spd / 100u, spd % 100u);
    }

    /* ---------------------------------------------------------------------
     * Benchmark 3: Unpacked u32 (8 MiB) scan+dot vs u4 packed (1 MiB) zero-mat
     * --------------------------------------------------------------------- */
    {
        const uint32_t passes    = 4u;
        const uint64_t u32_bytes = num_weights * UINT64_C(4); /* 8 MiB */
        const uint64_t u4_bytes  = zc_u4_packed_size(num_weights); /* 1 MiB */

        int  u32_fd = -1, u4_fd = -1;
        bool u32_dir = false, u4_dir = false;
        CHECK(zc_nvme_open_file(u32_path, true, &u32_fd, &u32_dir) == 0);
        CHECK(zc_nvme_open_file(u4_path, true, &u4_fd, &u4_dir) == 0);

        ZcNvmeRing ring;
        CHECK(zc_nvme_ring_init(&ring, 16u, 65536u) == 0);
        bool uring_active = ring.using_io_uring;

        /* 3a. Unpacked u32 (8 MiB) streaming dot via ZcNvmeRing QD=16 */
        uint64_t t0 = zc_now_ns();
        for (uint32_t p = 0u; p < passes; ++p) {
            uint64_t nchunks = u32_bytes / 65536u;
            uint64_t next_c  = 0u;
            uint32_t fslots[16];
            uint32_t nf = 16u;
            uint64_t slot_wstart[16];
            for (uint32_t i = 0u; i < 16u; ++i) {
                fslots[i]      = i;
                slot_wstart[i] = 0u;
            }
            uint64_t dot = 0u;
            while (next_c < nchunks || ring.in_flight > 0u) {
                uint32_t st = 0u;
                while (next_c < nchunks && nf > 0u) {
                    uint32_t s = fslots[--nf];
                    slot_wstart[s] = next_c * (65536u / 4u);
                    CHECK(zc_nvme_ring_submit_read(&ring, u32_fd, s, next_c * 65536u, 65536u) == 0);
                    next_c++;
                    st++;
                }
                if (st > 0u) {
                    CHECK(zc_nvme_ring_flush(&ring) == (int)st);
                }
                uint32_t rslots[16];
                int32_t  rres[16];
                uint32_t got = 0u;
                uint32_t half = (ring.in_flight >= 4u) ? (ring.in_flight / 2u) : 1u;
                uint32_t mw   = (next_c >= nchunks) ? ring.in_flight : half;
                CHECK(zc_nvme_ring_reap(&ring, mw, rslots, rres, 16u, &got) == 0);
                for (uint32_t k = 0u; k < got; ++k) {
                    uint32_t s = rslots[k];
                    CHECK(rres[k] == 65536);
                    const uint8_t  *buf = zc_nvme_slot_buf(&ring, s);
                    const uint32_t *act = activations + slot_wstart[s];
                    for (uint32_t j = 0u; j < (65536u / 4u); ++j) {
                        uint32_t w = 0u;
                        memcpy(&w, buf + (size_t)j * 4u, 4u);
                        dot += (uint64_t)w * (uint64_t)act[j];
                    }
                    fslots[nf++] = s;
                }
            }
            CHECK(dot == ref_dot);
        }
        uint64_t u32_ns = zc_now_ns() - t0;

        /* 3b. u4 bit-packed (1 MiB) zero-materialization streaming dot */
        uint64_t u4_disk_total = 0u;
        uint64_t t1 = zc_now_ns();
        for (uint32_t p = 0u; p < passes; ++p) {
            uint64_t dot = 0u, db = 0u;
            CHECK(zc_nvme_stream_dot_u4(&ring, u4_fd, 0u, num_weights, activations, &dot, &db) == 0);
            CHECK(dot == ref_dot);
            u4_disk_total += db;
        }
        uint64_t u4_ns = zc_now_ns() - t1;

        CHECK(zc_nvme_ring_close(&ring) == 0);
        (void)zc_nvme_close_file(u32_fd);
        (void)zc_nvme_close_file(u4_fd);

        uint64_t u32_disk_total = u32_bytes * (uint64_t)passes;
        uint64_t u32_mbs = zc_mb_per_sec_tenths(u32_disk_total, u32_ns);
        uint64_t u4_eff_mbs = zc_mb_per_sec_tenths(u32_disk_total, u4_ns);
        uint64_t u4_raw_mbs = zc_mb_per_sec_tenths(u4_disk_total, u4_ns);
        uint64_t spd = zc_speedup_hundredths(u32_ns, u4_ns);
        (void)u4_bytes;
        printf("[Bench 3] Unpacked u32 (8 MiB) vs u4 packed (1 MiB) zero-mat dot (4 passes, io_uring=%s, O_DIRECT=%s/%s)\n",
               uring_active ? "ACTIVE" : "FALLBACK",
               u32_dir ? "ACTIVE" : "BUFFERED", u4_dir ? "ACTIVE" : "BUFFERED");
        printf("  u32 unpacked    : %" PRIu64 " us | %" PRIu64 ".%" PRIu64 " MB/s | %" PRIu64 " B read\n",
               u32_ns / 1000u, u32_mbs / 10u, u32_mbs % 10u, u32_disk_total);
        printf("  u4 zero-mat     : %" PRIu64 " us | %" PRIu64 ".%" PRIu64 " MB/s disk (%" PRIu64 ".%" PRIu64 " MB/s eff) | %" PRIu64 " B read (8x less I/O) | speedup=%" PRIu64 ".%02" PRIu64 "x\n",
               u4_ns / 1000u,
               u4_raw_mbs / 10u, u4_raw_mbs % 10u,
               u4_eff_mbs / 10u, u4_eff_mbs % 10u,
               u4_disk_total, spd / 100u, spd % 100u);
    }

    return 0;
}

int main(void) {
    char raw_path[256];
    char aos_path[256];
    char soa_path[256];
    char u32_path[256];
    char u4_path[256];

    zc_make_temp_path(raw_path, sizeof(raw_path), "raw8m");
    zc_make_temp_path(aos_path, sizeof(aos_path), "aos4m");
    zc_make_temp_path(soa_path, sizeof(soa_path), "soa4m");
    zc_make_temp_path(u32_path, sizeof(u32_path), "u32_8m");
    zc_make_temp_path(u4_path,  sizeof(u4_path),  "u4_1m");

    const size_t   raw_bytes   = 8388608u; /* 8 MiB */
    const uint64_t num_weights = UINT64_C(2097152);
    const size_t   act_bytes   = (size_t)(num_weights * sizeof(uint32_t));

    uint8_t  *ref_buf     = zc_nvme_os_alloc_pages(raw_bytes);
    uint32_t *activations = (uint32_t *)(void *)zc_nvme_os_alloc_pages(act_bytes);
    if (ref_buf == NULL || activations == NULL) {
        fprintf(stderr, "FAIL: OS page allocation failed\n");
        zc_nvme_os_free_pages(ref_buf, raw_bytes);
        zc_nvme_os_free_pages((uint8_t *)(void *)activations, act_bytes);
        return 1;
    }

    for (size_t i = 0u; i < raw_bytes / 4u; ++i) {
        uint32_t v = zc_pattern_u32((uint64_t)i);
        memcpy(ref_buf + i * 4u, &v, sizeof(v));
    }
    for (uint64_t i = 0u; i < num_weights; ++i) {
        activations[i] = (zc_pattern_u32(i + UINT64_C(12345)) & 0xFFFFu) + 1u;
    }

    int rc = zc_write_raw_file(raw_path, ref_buf, raw_bytes);
    ZcDiskSoaHeader soa_hdr;
    memset(&soa_hdr, 0, sizeof(soa_hdr));
    uint64_t soa_ref_sum = 0u;
    uint64_t ref_dot     = 0u;

    if (rc == 0) {
        rc = test_nvme_ring_and_inflight_safety(raw_path, ref_buf, raw_bytes);
    }
    if (rc == 0) {
        rc = test_disk_soa_pruning(aos_path, soa_path, &soa_hdr, &soa_ref_sum);
    }
    if (rc == 0) {
        rc = test_u4_zero_materialization_stream(u32_path, u4_path, activations, num_weights, &ref_dot);
    }
    if (rc == 0) {
        rc = test_tiered_ring_little_law_and_gpu_32bank(raw_path, ref_buf, raw_bytes);
    }
    if (rc == 0) {
        rc = bench_real_disk_suite(
            raw_path, raw_bytes,
            aos_path, soa_path, &soa_hdr, soa_ref_sum,
            u32_path, u4_path, activations, num_weights, ref_dot
        );
    }

    /* Always unlink all temp files cleanly on exit. */
    (void)ZC_TEST_UNLINK(raw_path);
    (void)ZC_TEST_UNLINK(aos_path);
    (void)ZC_TEST_UNLINK(soa_path);
    (void)ZC_TEST_UNLINK(u32_path);
    (void)ZC_TEST_UNLINK(u4_path);

    zc_nvme_os_free_pages(ref_buf, raw_bytes);
    zc_nvme_os_free_pages((uint8_t *)(void *)activations, act_bytes);

    if (rc != 0) {
        fprintf(stderr, "FAILED (rc=%d)\n", rc);
        return 1;
    }
    printf("\nALL ZC 4.5 NVMe RING TESTS & REAL-DISK BENCHMARKS PASSED.\n");
    return 0;
}
