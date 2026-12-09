/*
 * test_dma_uma.c - Comprehensive Single-Thread + Multi-Thread Verification
 *                  & Honest Lock-Free Sharing Benchmarks for ZC 4.5 DMA/UMA
 *
 * Strictly ISO C11:
 *   - ZERO dynamic heap allocation (NO <stdlib.h>, zero dynamic allocator calls)
 *   - ZERO binary floating-point types or arithmetic (exact uint64_t integer math)
 *   - Links with -pthread on POSIX
 */

#include "zcvid_dma_uma.h"

#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <time.h>

#define ZC_CHECK(cond)                                                     \
    do {                                                                   \
        if (!(cond)) {                                                     \
            fprintf(stderr, "CHECK FAILED at %s:%d: %s\n",                 \
                    __FILE__, __LINE__, #cond);                            \
            return 1;                                                      \
        }                                                                  \
    } while (0)

static uint64_t zc_now_ns(void) {
    struct timespec ts;
    (void)clock_gettime(CLOCK_MONOTONIC, &ts);
    return ((uint64_t)ts.tv_sec * 1000000000ULL) + (uint64_t)ts.tv_nsec;
}

static void zc_wait_barrier(zc_dma_atomic_u64_t *ready_cnt, uint64_t target) {
    (void)zc_dma_atomic_fetch_add_u64_rlx(ready_cnt, 1u);
    while (zc_dma_atomic_load_u64_acq(ready_cnt) < target) {
        zc_dma_cpu_relax();
    }
}

/* =========================================================================
 * Test 1: Sealed memfd UMA Buffer, DMA Coherency & Multi-Engine RW Ownership
 * ========================================================================= */

static int test_uma_memfd_coherency_and_ownership(void) {
    ZcUmaBuffer buf;
    int rc = zc_uma_open(&buf, 65536u, ZC_DMA_COHERENT_HARDWARE);
    ZC_CHECK(rc == 0);
    ZC_CHECK(buf.base != NULL);
    ZC_CHECK(buf.mapped_bytes >= 65536u);
    ZC_CHECK((buf.mapped_bytes % buf.page_size) == 0u);
    ZC_CHECK(((uintptr_t)buf.base % buf.page_size) == 0u);

#if defined(__linux__) && defined(SYS_memfd_create)
    ZC_CHECK(buf.backend == ZC_UMA_BACKEND_LINUX_MEMFD_SEALED);
    ZC_CHECK(buf.sealed == true);
    ZC_CHECK((buf.seals_mask & (uint32_t)(F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL)) ==
             (uint32_t)(F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL));
    /* Confirm external truncation is blocked by kernel sealing (eliminates SIGBUS). */
    ZC_CHECK(ftruncate(buf.fd, 0) == -1);
#endif

    /* Multi-engine simultaneous readers: CPU + GPU + NPU all reading concurrently. */
    ZC_CHECK(zc_uma_acquire_read(&buf, ZC_ENGINE_CPU) == 0);
    ZC_CHECK(zc_uma_acquire_read(&buf, ZC_ENGINE_GPU) == 0);
    ZC_CHECK(zc_uma_acquire_read(&buf, ZC_ENGINE_NPU) == 0);
    ZC_CHECK(zc_uma_active_readers(&buf) == 3u);
    ZC_CHECK(zc_uma_active_writer(&buf) == ZC_ENGINE_NONE);

    /* Writer MUST be rejected with -EBUSY while any reader is active. */
    ZC_CHECK(zc_uma_acquire_write(&buf, ZC_ENGINE_NIC) == -EBUSY);
    /* Close MUST be rejected with -EBUSY while any reader is active. */
    ZC_CHECK(zc_uma_close(&buf) == -EBUSY);

    /* Release all 3 readers cleanly. */
    ZC_CHECK(zc_uma_release_read(&buf, ZC_ENGINE_NPU) == 0);
    ZC_CHECK(zc_uma_release_read(&buf, ZC_ENGINE_GPU) == 0);
    ZC_CHECK(zc_uma_release_read(&buf, ZC_ENGINE_CPU) == 0);
    ZC_CHECK(zc_uma_active_readers(&buf) == 0u);
    /* Extra release must fail. */
    ZC_CHECK(zc_uma_release_read(&buf, ZC_ENGINE_CPU) == -EINVAL);

    /* Exclusive writer: GPU acquires write lock. */
    uint64_t dev_sync_before = zc_dma_atomic_load_u64_acq(&buf.sync_for_device_count);
    uint64_t cpu_sync_before = zc_dma_atomic_load_u64_acq(&buf.sync_for_cpu_count);

    ZC_CHECK(zc_uma_acquire_write(&buf, ZC_ENGINE_GPU) == 0);
    ZC_CHECK(zc_uma_active_readers(&buf) == 0u);
    ZC_CHECK(zc_uma_active_writer(&buf) == ZC_ENGINE_GPU);

    /* Simultaneous reader, second writer, wrong-engine release, and close MUST fail. */
    ZC_CHECK(zc_uma_acquire_read(&buf, ZC_ENGINE_CPU) == -EBUSY);
    ZC_CHECK(zc_uma_acquire_write(&buf, ZC_ENGINE_NPU) == -EBUSY);
    ZC_CHECK(zc_uma_release_write(&buf, ZC_ENGINE_CPU) == -EPERM);
    ZC_CHECK(zc_uma_close(&buf) == -EBUSY);

    /* Write deterministic test bytes via memcpy (strict-aliasing safe). */
    uint64_t magic = 0x5A433435554D4121ULL;
    memcpy(buf.base, &magic, sizeof(magic));

    /* Release exclusive GPU writer -> automatically executes DMA coherency sync barriers. */
    ZC_CHECK(zc_uma_release_write(&buf, ZC_ENGINE_GPU) == 0);
    ZC_CHECK(zc_uma_active_writer(&buf) == ZC_ENGINE_NONE);
    ZC_CHECK(zc_dma_atomic_load_u64_acq(&buf.sync_for_device_count) > dev_sync_before);
    ZC_CHECK(zc_dma_atomic_load_u64_acq(&buf.sync_for_cpu_count) > cpu_sync_before);

    /* Verify explicit IDLE -> IN_FLIGHT -> COMPLETED -> IDLE DMA handoff lifecycle. */
    ZC_CHECK(zc_dma_handoff_begin(&buf, 0u, 4096u) == 0);
    ZC_CHECK(zc_dma_handoff_begin(&buf, 0u, 4096u) == -EBUSY);
    ZC_CHECK(zc_uma_close(&buf) == -EBUSY); /* IN_FLIGHT blocks close! */
    ZC_CHECK(zc_dma_handoff_complete(&buf, 0u, 4096u) == 0);
    ZC_CHECK(zc_dma_handoff_reset(&buf) == 0);

    /* Verify non-coherent explicit coherency mode sync counters & range checks. */
    buf.coherency = ZC_DMA_NONCOHERENT_EXPLICIT;
    ZC_CHECK(zc_dma_sync_for_device(&buf, 4096u, 8192u) == 0);
    ZC_CHECK(zc_dma_sync_for_cpu(&buf, 4096u, 8192u) == 0);
    ZC_CHECK(zc_dma_sync_for_device(&buf, buf.mapped_bytes, 1u) == -ERANGE);

    uint64_t readback = 0u;
    memcpy(&readback, buf.base, sizeof(readback));
    ZC_CHECK(readback == magic);

    /* Probe /dev/udmabuf cleanly without failing on restricted environments. */
    ZcUdmabufProbe uprobe;
    zc_dma_probe_udmabuf(&uprobe);

    uint64_t final_dev_syncs = zc_dma_atomic_load_u64_acq(&buf.sync_for_device_count);
    uint64_t final_cpu_syncs = zc_dma_atomic_load_u64_acq(&buf.sync_for_cpu_count);

    /* Clean close succeeds once idle. */
    ZC_CHECK(zc_uma_close(&buf) == 0);
    ZC_CHECK(buf.base == NULL);

    printf("[PASS] Test 1 (UMA memfd + Coherency + RW Ownership): sealed=%s, page=%zu, "
           "sync_dev=%" PRIu64 ", sync_cpu=%" PRIu64 ", udmabuf=(present=%s, accessible=%s, errno=%d)\n",
#if defined(__linux__) && defined(SYS_memfd_create)
           "true",
#else
           "posix/win32",
#endif
           zc_dma_os_page_size(),
           final_dev_syncs,
           final_cpu_syncs,
           uprobe.present ? "true" : "false",
           uprobe.accessible ? "true" : "false",
           uprobe.err_no);
    return 0;
}

/* =========================================================================
 * Test 2: DMA Scatter-Gather List (SGL) Exact Page-Split Conservation
 * ========================================================================= */

static int verify_sgl_case(const ZcUmaBuffer *buf,
                           uint64_t off,
                           uint64_t len,
                           uint32_t gran,
                           uint32_t expected_segs) {
    ZcDmaSgl sgl;
    int rc = zc_dma_build_sgl(buf, off, len, gran, &sgl);
    ZC_CHECK(rc == 0);
    ZC_CHECK(sgl.count == expected_segs);
    ZC_CHECK(sgl.total_bytes == len);
    ZC_CHECK(sgl.page_gran == gran);

    uint64_t sum = 0u;
    uint64_t expected_addr = (uint64_t)(uintptr_t)(buf->base + off);
    uint64_t cur_off = off;

    for (uint32_t i = 0u; i < sgl.count; ++i) {
        const ZcDmaSgEntry *e = &sgl.entries[i];
        ZC_CHECK(e->len > 0u);
        ZC_CHECK(e->len <= gran);
        ZC_CHECK(e->addr == expected_addr);

        /* Must never cross a page_gran boundary relative to buffer offset. */
        uint64_t in_page = cur_off & ((uint64_t)gran - 1u);
        ZC_CHECK(in_page + (uint64_t)e->len <= (uint64_t)gran);

        if (i == 0u) {
            ZC_CHECK((e->flags & ZC_DMA_SG_FLAG_FIRST) != 0u);
        } else {
            ZC_CHECK((e->flags & ZC_DMA_SG_FLAG_FIRST) == 0u);
            /* Every interior/trailing segment starts on exact page_gran boundary! */
            ZC_CHECK(in_page == 0u);
            ZC_CHECK((e->flags & ZC_DMA_SG_FLAG_PAGE_ALIGNED) != 0u);
        }
        if (i + 1u == sgl.count) {
            ZC_CHECK((e->flags & ZC_DMA_SG_FLAG_LAST) != 0u);
        } else {
            ZC_CHECK((e->flags & ZC_DMA_SG_FLAG_LAST) == 0u);
        }

        expected_addr += (uint64_t)e->len;
        cur_off += (uint64_t)e->len;
        sum += (uint64_t)e->len;
    }

    ZC_CHECK(sum == len);
    return 0;
}

static int test_dma_sgl_conservation(void) {
    ZcUmaBuffer buf;
    const size_t six_mib = (size_t)6u * 1024u * 1024u;
    ZC_CHECK(zc_uma_open(&buf, six_mib, ZC_DMA_COHERENT_HARDWARE) == 0);

    /* 4 KiB granularity: aligned & unaligned cross-boundary splits */
    ZC_CHECK(verify_sgl_case(&buf, 0u, 16384u, 4096u, 4u) == 0);
    ZC_CHECK(verify_sgl_case(&buf, 123u, 10000u, 4096u, 3u) == 0);
    ZC_CHECK(verify_sgl_case(&buf, 4095u, 2u, 4096u, 2u) == 0);
    ZC_CHECK(verify_sgl_case(&buf, 777u, 500u, 4096u, 1u) == 0);

    /* 16 KiB granularity (Apple Silicon / ARM64-16k pages) */
    ZC_CHECK(verify_sgl_case(&buf, 0u, 65536u, 16384u, 4u) == 0);
    ZC_CHECK(verify_sgl_case(&buf, 1000u, 50000u, 16384u, 4u) == 0);

    /* 2 MiB hugepage granularity */
    const uint32_t two_mib = 2u * 1024u * 1024u;
    ZC_CHECK(verify_sgl_case(&buf, 0u, (uint64_t)six_mib, two_mib, 3u) == 0);
    ZC_CHECK(verify_sgl_case(&buf, 123456u, 4500000u, two_mib, 3u) == 0);

    /* Zero-length SGL */
    ZcDmaSgl sgl;
    ZC_CHECK(zc_dma_build_sgl(&buf, 1024u, 0u, 4096u, &sgl) == 0);
    ZC_CHECK(sgl.count == 0u && sgl.total_bytes == 0u);

    /* Error & overflow rejections */
    ZC_CHECK(zc_dma_build_sgl(&buf, 0u, 4096u, 0u, &sgl) == -EINVAL);
    ZC_CHECK(zc_dma_build_sgl(&buf, 0u, 4096u, 3000u, &sgl) == -EINVAL); /* non-pow2 */
    ZC_CHECK(zc_dma_build_sgl(&buf, (uint64_t)six_mib, 1u, 4096u, &sgl) == -ERANGE);
    ZC_CHECK(zc_dma_build_sgl(&buf, UINT64_MAX - 16u, 64u, 4096u, &sgl) == -ERANGE);
    /* Exceeding ZC_DMA_MAX_SGL (64 * 4 KiB = 256 KiB; 65 pages -> -E2BIG) */
    ZC_CHECK(zc_dma_build_sgl(&buf, 0u, 65u * 4096u, 4096u, &sgl) == -E2BIG);
    ZC_CHECK(sgl.count == 0u);

    ZC_CHECK(zc_uma_close(&buf) == 0);
    printf("[PASS] Test 2 (DMA SGL Conservation): 4KiB / 16KiB / 2MiB exact byte conservation & overflow guards verified\n");
    return 0;
}

/* =========================================================================
 * Test 3: Multi-Thread ZcSeqLock (1 Writer + 3 Readers, 200,000 Updates)
 * ========================================================================= */

typedef struct ZcTelemetry64 {
    uint64_t a;
    uint64_t b;
    uint64_t c;
    uint64_t d;
    uint64_t e;
    uint64_t f;
    uint64_t g;
    uint64_t checksum;
} ZcTelemetry64;

_Static_assert(sizeof(ZcTelemetry64) == 64u, "ZcTelemetry64 must be exactly 64 bytes");

static inline ZcTelemetry64 zc_make_telemetry(uint64_t seq) {
    ZcTelemetry64 t;
    t.a = seq;
    t.b = seq * 3ULL + 7ULL;
    t.c = seq ^ 0xA5A5A5A55A5A5A5AULL;
    t.d = (seq << 13) ^ (seq >> 7);
    t.e = seq * 0x9E3779B97F4A7C15ULL;
    t.f = ~seq;
    t.g = seq + 0x123456789ABCDEF0ULL;
    t.checksum = t.a ^ t.b ^ t.c ^ t.d ^ t.e ^ t.f ^ t.g;
    return t;
}

static inline bool zc_check_telemetry(const ZcTelemetry64 *t) {
    ZcTelemetry64 exp = zc_make_telemetry(t->a);
    return (t->b == exp.b) && (t->c == exp.c) && (t->d == exp.d) &&
           (t->e == exp.e) && (t->f == exp.f) && (t->g == exp.g) &&
           (t->checksum == exp.checksum);
}

#define SEQLOCK_TEST_UPDATES 200000ULL
#define SEQLOCK_NUM_READERS  3u

typedef struct SeqTestCtx {
    ZcSeqLock sl;
    zc_dma_atomic_u64_t ready_cnt;
    zc_dma_atomic_u64_t writer_done;
} SeqTestCtx;

typedef struct SeqReaderArg {
    SeqTestCtx *ctx;
    uint64_t reads_done;
    uint64_t total_retries;
    uint64_t torn_reads;
    uint64_t max_seen_a;
    uint64_t non_monotone;
} SeqReaderArg;

static void *seqlock_writer_fn(void *arg) {
    SeqTestCtx *ctx = (SeqTestCtx *)arg;
    zc_wait_barrier(&ctx->ready_cnt, 1u + SEQLOCK_NUM_READERS);
    for (uint64_t i = 1u; i <= SEQLOCK_TEST_UPDATES; ++i) {
        ZcTelemetry64 rec = zc_make_telemetry(i);
        (void)zc_seqlock_write(&ctx->sl, &rec, (uint32_t)sizeof(rec));
    }
    zc_dma_atomic_store_u64_rel(&ctx->writer_done, 1u);
    return NULL;
}

static void *seqlock_reader_fn(void *arg) {
    SeqReaderArg *ra = (SeqReaderArg *)arg;
    SeqTestCtx *ctx = ra->ctx;
    uint64_t prev_a = 0u;
    zc_wait_barrier(&ctx->ready_cnt, 1u + SEQLOCK_NUM_READERS);

    for (;;) {
        ZcTelemetry64 snap;
        memset(&snap, 0, sizeof(snap));
        uint64_t retries = 0u;
        (void)zc_seqlock_read(&ctx->sl, &snap, (uint32_t)sizeof(snap), &retries);
        ra->reads_done += 1u;
        ra->total_retries += retries;
        if (!zc_check_telemetry(&snap)) {
            ra->torn_reads += 1u;
        }
        if (snap.a < prev_a) {
            ra->non_monotone += 1u;
        }
        prev_a = snap.a;
        if (snap.a > ra->max_seen_a) {
            ra->max_seen_a = snap.a;
        }
        if (zc_dma_atomic_load_u64_acq(&ctx->writer_done) != 0u &&
            ra->reads_done >= SEQLOCK_TEST_UPDATES) {
            break;
        }
    }
    /* One final read after writer_done to confirm latest value = SEQLOCK_TEST_UPDATES. */
    ZcTelemetry64 final_snap;
    memset(&final_snap, 0, sizeof(final_snap));
    uint64_t r = 0u;
    (void)zc_seqlock_read(&ctx->sl, &final_snap, (uint32_t)sizeof(final_snap), &r);
    if (!zc_check_telemetry(&final_snap) || final_snap.a != SEQLOCK_TEST_UPDATES) {
        ra->torn_reads += 1u;
    }
    ra->max_seen_a = final_snap.a;
    return NULL;
}

static int test_seqlock_multithread(void) {
    SeqTestCtx ctx;
    ZC_CHECK(zc_seqlock_init(&ctx.sl, (uint32_t)sizeof(ZcTelemetry64)) == 0);
    ZcTelemetry64 init_rec = zc_make_telemetry(0u);
    ZC_CHECK(zc_seqlock_write(&ctx.sl, &init_rec, (uint32_t)sizeof(init_rec)) == 0);
    zc_dma_atomic_init_u64(&ctx.ready_cnt, 0u);
    zc_dma_atomic_init_u64(&ctx.writer_done, 0u);

    pthread_t writer_th;
    pthread_t reader_th[SEQLOCK_NUM_READERS];
    SeqReaderArg rargs[SEQLOCK_NUM_READERS];
    memset(rargs, 0, sizeof(rargs));

    for (uint32_t i = 0u; i < SEQLOCK_NUM_READERS; ++i) {
        rargs[i].ctx = &ctx;
        ZC_CHECK(pthread_create(&reader_th[i], NULL, seqlock_reader_fn, &rargs[i]) == 0);
    }
    ZC_CHECK(pthread_create(&writer_th, NULL, seqlock_writer_fn, &ctx) == 0);

    ZC_CHECK(pthread_join(writer_th, NULL) == 0);
    uint64_t total_reads = 0u;
    uint64_t total_retries = 0u;
    for (uint32_t i = 0u; i < SEQLOCK_NUM_READERS; ++i) {
        ZC_CHECK(pthread_join(reader_th[i], NULL) == 0);
        ZC_CHECK(rargs[i].torn_reads == 0u);
        ZC_CHECK(rargs[i].non_monotone == 0u);
        ZC_CHECK(rargs[i].max_seen_a == SEQLOCK_TEST_UPDATES);
        total_reads += rargs[i].reads_done;
        total_retries += rargs[i].total_retries;
    }

    printf("[PASS] Test 3 (ZcSeqLock 1W+3R): %" PRIu64 " updates, %" PRIu64
           " total reader snapshots, %" PRIu64 " retries, 0 torn reads, 0 mutexes\n",
           (uint64_t)SEQLOCK_TEST_UPDATES,
           total_reads,
           total_retries);
    return 0;
}

/* =========================================================================
 * Test 4: Wait-Free ZcTripleBuf Backed by ZcUmaBuffer (100,000 4 KiB Frames)
 * ========================================================================= */

#define TBUF_TEST_FRAMES 100000ULL
#define TBUF_FRAME_BYTES 4096u
#define TBUF_FRAME_WORDS (TBUF_FRAME_BYTES / 8u)

typedef struct TBufTestCtx {
    ZcTripleBuf tb;
    zc_dma_atomic_u64_t ready_cnt;
    zc_dma_atomic_u64_t writer_done;
    uint64_t reader_frames_checked;
    uint64_t reader_torn_frames;
    uint64_t reader_non_monotone;
    uint64_t reader_last_frame_id;
} TBufTestCtx;

static inline uint64_t tbuf_word_pattern(uint64_t frame_id, uint64_t word_idx) {
    return (frame_id * 0x9E3779B97F4A7C15ULL) ^ (word_idx * 0xBF58476D1CE4E5B9ULL) ^ 0xCAFEBABE12345678ULL;
}

static bool tbuf_verify_frame(const uint8_t *slot, uint64_t *out_frame_id) {
    uint64_t fid = 0u;
    memcpy(&fid, slot, sizeof(fid));
    for (uint64_t w = 1u; w < TBUF_FRAME_WORDS; ++w) {
        uint64_t actual = 0u;
        memcpy(&actual, slot + (size_t)(w * 8u), sizeof(actual));
        if (actual != tbuf_word_pattern(fid, w)) {
            return false;
        }
    }
    *out_frame_id = fid;
    return true;
}

static void *tbuf_writer_fn(void *arg) {
    TBufTestCtx *ctx = (TBufTestCtx *)arg;
    zc_wait_barrier(&ctx->ready_cnt, 2u);

    for (uint64_t fid = 1u; fid <= TBUF_TEST_FRAMES; ++fid) {
        uint8_t *slot = zc_tbuf_writer_slot(&ctx->tb);
        memcpy(slot, &fid, sizeof(fid));
        for (uint64_t w = 1u; w < TBUF_FRAME_WORDS; ++w) {
            uint64_t pat = tbuf_word_pattern(fid, w);
            memcpy(slot + (size_t)(w * 8u), &pat, sizeof(pat));
        }
        (void)zc_tbuf_writer_publish(&ctx->tb);
    }
    zc_dma_atomic_store_u64_rel(&ctx->writer_done, 1u);
    return NULL;
}

static void *tbuf_reader_fn(void *arg) {
    TBufTestCtx *ctx = (TBufTestCtx *)arg;
    uint64_t prev_fid = 0u;
    zc_wait_barrier(&ctx->ready_cnt, 2u);

    for (;;) {
        if (zc_tbuf_reader_acquire(&ctx->tb)) {
            const uint8_t *slot = zc_tbuf_reader_slot(&ctx->tb);
            uint64_t fid = 0u;
            if (!tbuf_verify_frame(slot, &fid)) {
                ctx->reader_torn_frames += 1u;
            } else {
                if (fid <= prev_fid) {
                    ctx->reader_non_monotone += 1u;
                }
                prev_fid = fid;
                ctx->reader_last_frame_id = fid;
            }
            ctx->reader_frames_checked += 1u;
        } else {
            if (zc_dma_atomic_load_u64_acq(&ctx->writer_done) != 0u) {
                /* Drain final published frame if any. */
                if (zc_tbuf_reader_acquire(&ctx->tb)) {
                    const uint8_t *slot = zc_tbuf_reader_slot(&ctx->tb);
                    uint64_t fid = 0u;
                    if (!tbuf_verify_frame(slot, &fid)) {
                        ctx->reader_torn_frames += 1u;
                    } else {
                        if (fid <= prev_fid) {
                            ctx->reader_non_monotone += 1u;
                        }
                        prev_fid = fid;
                        ctx->reader_last_frame_id = fid;
                    }
                    ctx->reader_frames_checked += 1u;
                }
                break;
            }
            zc_dma_cpu_relax();
        }
    }
    return NULL;
}

static int test_triple_buf_multithread(void) {
    ZcUmaBuffer uma;
    size_t pg = zc_dma_os_page_size();
    size_t stride = 0u;
    ZC_CHECK(zc_dma_align_up(TBUF_FRAME_BYTES, pg, &stride));
    ZC_CHECK(zc_uma_open(&uma, stride * 3u, ZC_DMA_COHERENT_HARDWARE) == 0);

    TBufTestCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ZC_CHECK(zc_tbuf_init(&ctx.tb, &uma, TBUF_FRAME_BYTES) == 0);
    zc_dma_atomic_init_u64(&ctx.ready_cnt, 0u);
    zc_dma_atomic_init_u64(&ctx.writer_done, 0u);

    pthread_t wth;
    pthread_t rth;
    ZC_CHECK(pthread_create(&rth, NULL, tbuf_reader_fn, &ctx) == 0);
    ZC_CHECK(pthread_create(&wth, NULL, tbuf_writer_fn, &ctx) == 0);
    ZC_CHECK(pthread_join(wth, NULL) == 0);
    ZC_CHECK(pthread_join(rth, NULL) == 0);

    ZC_CHECK(ctx.reader_torn_frames == 0u);
    ZC_CHECK(ctx.reader_non_monotone == 0u);
    ZC_CHECK(ctx.reader_frames_checked > 0u);
    ZC_CHECK(ctx.reader_last_frame_id == TBUF_TEST_FRAMES);
    /* Confirm slot indices remain a valid permutation of {0, 1, 2}. */
    uint32_t f = ctx.tb.reader_idx;
    uint32_t m = (uint32_t)(zc_dma_atomic_load_u64_acq(&ctx.tb.mid_packed) & ZC_TBUF_IDX_MASK);
    uint32_t b = ctx.tb.writer_idx;
    ZC_CHECK(f < 3u && m < 3u && b < 3u);
    ZC_CHECK(f != m && f != b && m != b);
    ZC_CHECK((f + m + b) == 3u);

    ZC_CHECK(zc_uma_close(&uma) == 0);

    printf("[PASS] Test 4 (ZcTripleBuf 4KiB UMA): %" PRIu64 " frames published, %" PRIu64
           " acquired & bit-verified (last=%" PRIu64 "), 0 torn frames, 0 locks, 0 copies\n",
           (uint64_t)TBUF_TEST_FRAMES,
           ctx.reader_frames_checked,
           ctx.reader_last_frame_id);
    return 0;
}

/* =========================================================================
 * Test 5: Simultaneous Disjoint-Slice Multi-Engine Parallel Writes (4 MiB UMA)
 * ========================================================================= */

#define DISJOINT_WORKERS   4u
#define DISJOINT_SLICE_LEN (1024ULL * 1024ULL) /* 1 MiB per engine -> 4 MiB total */

typedef struct DisjointWorkerArg {
    uint8_t *slice_ptr;
    uint64_t slice_len;
    uint32_t engine_id;
    zc_dma_atomic_u64_t *ready_cnt;
} DisjointWorkerArg;

static inline uint64_t disjoint_word_val(uint32_t engine_id, uint64_t word_idx) {
    return (((uint64_t)engine_id) << 48) ^ (word_idx * 0x2545F4914F6CDD1DULL) ^ 0xD15C0117ULL;
}

static void *disjoint_writer_fn(void *arg) {
    DisjointWorkerArg *wa = (DisjointWorkerArg *)arg;
    zc_wait_barrier(wa->ready_cnt, DISJOINT_WORKERS);

    uint64_t nwords = wa->slice_len / 8u;
    for (uint64_t w = 0u; w < nwords; ++w) {
        uint64_t v = disjoint_word_val(wa->engine_id, w);
        memcpy(wa->slice_ptr + (size_t)(w * 8u), &v, sizeof(v));
    }
    return NULL;
}

static int test_simultaneous_disjoint_parallel_writes(void) {
    ZcUmaBuffer uma;
    const size_t total_bytes = (size_t)(DISJOINT_WORKERS * DISJOINT_SLICE_LEN);
    ZC_CHECK(zc_uma_open(&uma, total_bytes, ZC_DMA_COHERENT_HARDWARE) == 0);

    /* First verify overlapping plan is REJECTED by Farkas verifier! */
    ZcSimultaneousSlicePlan bad_plan;
    zc_uma_plan_init(&bad_plan);
    ZC_CHECK(zc_uma_plan_add(&bad_plan, 0u, 1024u, ZC_ENGINE_CPU, 0u) == 0);
    ZC_CHECK(zc_uma_plan_add(&bad_plan, 1023u, 1024u, ZC_ENGINE_GPU, 0u) == 0);
    ZC_CHECK(zc_uma_verify_disjoint_plan(&uma, &bad_plan) == -EINVAL);
    ZC_CHECK(zc_uma_plan_slice_ptr(&uma, &bad_plan, 0u) == NULL);

    /* Now build certified 4-way 1 MiB disjoint partition (4 MiB total). */
    ZcSimultaneousSlicePlan plan;
    zc_uma_plan_init(&plan);
    const uint32_t engines[DISJOINT_WORKERS] = {
        ZC_ENGINE_CPU, ZC_ENGINE_GPU, ZC_ENGINE_NPU, ZC_ENGINE_NIC
    };
    for (uint32_t i = 0u; i < DISJOINT_WORKERS; ++i) {
        ZC_CHECK(zc_uma_plan_add(&plan,
                                 (uint64_t)i * DISJOINT_SLICE_LEN,
                                 DISJOINT_SLICE_LEN,
                                 engines[i],
                                 0u) == 0);
    }
    ZC_CHECK(zc_uma_verify_disjoint_plan(&uma, &plan) == 0);
    ZC_CHECK(plan.certified == 1u);

    zc_dma_atomic_u64_t ready_cnt;
    zc_dma_atomic_init_u64(&ready_cnt, 0u);
    pthread_t workers[DISJOINT_WORKERS];
    DisjointWorkerArg wargs[DISJOINT_WORKERS];

    for (uint32_t i = 0u; i < DISJOINT_WORKERS; ++i) {
        wargs[i].slice_ptr = zc_uma_plan_slice_ptr(&uma, &plan, i);
        ZC_CHECK(wargs[i].slice_ptr != NULL);
        wargs[i].slice_len = DISJOINT_SLICE_LEN;
        wargs[i].engine_id = engines[i];
        wargs[i].ready_cnt = &ready_cnt;
        ZC_CHECK(pthread_create(&workers[i], NULL, disjoint_writer_fn, &wargs[i]) == 0);
    }
    for (uint32_t i = 0u; i < DISJOINT_WORKERS; ++i) {
        ZC_CHECK(pthread_join(workers[i], NULL) == 0);
    }

    /* Publish coherency barrier & verify 100% bit-exact output across all 4 MiB. */
    ZC_CHECK(zc_dma_sync_for_cpu(&uma, 0u, (uint64_t)total_bytes) == 0);
    for (uint32_t i = 0u; i < DISJOINT_WORKERS; ++i) {
        const uint8_t *base = uma.base + (size_t)((uint64_t)i * DISJOINT_SLICE_LEN);
        uint64_t nwords = DISJOINT_SLICE_LEN / 8u;
        for (uint64_t w = 0u; w < nwords; ++w) {
            uint64_t got = 0u;
            memcpy(&got, base + (size_t)(w * 8u), sizeof(got));
            ZC_CHECK(got == disjoint_word_val(engines[i], w));
        }
    }

    ZC_CHECK(zc_uma_close(&uma) == 0);
    printf("[PASS] Test 5 (Simultaneous Disjoint Parallel Writes): 4 threads x 1 MiB = 4 MiB "
           "same ZcUmaBuffer, 0 mutexes, 100%% bit-exact verified\n");
    return 0;
}

/* =========================================================================
 * Test 6: Honest Benchmark (pthread_mutex_t vs ZcSeqLock vs ZcTripleBuf)
 * ========================================================================= */

#define BENCH_READS_PER_READER 200000ULL
#define BENCH_READER_THREADS   3u
#define BENCH_TBUF_PUBLISHES   100000ULL
#define BENCH_WRITER_PERIOD_NS 20000ULL /* 50 kHz shared-state writer (apples-to-apples) */

static void zc_pace_until_ns(uint64_t target_ns, const zc_dma_atomic_u64_t *stop_flag) {
    while (zc_now_ns() < target_ns &&
           zc_dma_atomic_load_u64_acq(stop_flag) == 0u) {
        zc_dma_cpu_relax();
    }
}

typedef struct MutexBenchCtx {
    pthread_mutex_t mu;
    ZcTelemetry64 state;
    zc_dma_atomic_u64_t ready_cnt;
    zc_dma_atomic_u64_t stop_writer;
    uint64_t writer_updates;
} MutexBenchCtx;

typedef struct MutexReaderArg {
    MutexBenchCtx *ctx;
    uint64_t checksum_sink;
    uint64_t torn;
} MutexReaderArg;

static void *mutex_bench_writer_fn(void *arg) {
    MutexBenchCtx *ctx = (MutexBenchCtx *)arg;
    uint64_t seq = 1u;
    zc_wait_barrier(&ctx->ready_cnt, 1u + BENCH_READER_THREADS);
    uint64_t next_tick = zc_now_ns() + BENCH_WRITER_PERIOD_NS;
    while (zc_dma_atomic_load_u64_acq(&ctx->stop_writer) == 0u) {
        ZcTelemetry64 rec = zc_make_telemetry(seq++);
        (void)pthread_mutex_lock(&ctx->mu);
        ctx->state = rec;
        (void)pthread_mutex_unlock(&ctx->mu);
        zc_pace_until_ns(next_tick, &ctx->stop_writer);
        next_tick += BENCH_WRITER_PERIOD_NS;
    }
    ctx->writer_updates = seq - 1u;
    return NULL;
}

static void *mutex_bench_reader_fn(void *arg) {
    MutexReaderArg *ra = (MutexReaderArg *)arg;
    MutexBenchCtx *ctx = ra->ctx;
    uint64_t acc = 0u;
    zc_wait_barrier(&ctx->ready_cnt, 1u + BENCH_READER_THREADS);
    for (uint64_t i = 0u; i < BENCH_READS_PER_READER; ++i) {
        ZcTelemetry64 snap;
        (void)pthread_mutex_lock(&ctx->mu);
        snap = ctx->state;
        (void)pthread_mutex_unlock(&ctx->mu);
        if (!zc_check_telemetry(&snap)) {
            ra->torn += 1u;
        }
        acc ^= snap.checksum;
    }
    ra->checksum_sink = acc;
    return NULL;
}

typedef struct SeqBenchCtx {
    ZcSeqLock sl;
    zc_dma_atomic_u64_t ready_cnt;
    zc_dma_atomic_u64_t stop_writer;
    uint64_t writer_updates;
} SeqBenchCtx;

typedef struct SeqBenchReaderArg {
    SeqBenchCtx *ctx;
    uint64_t checksum_sink;
    uint64_t retries;
    uint64_t torn;
} SeqBenchReaderArg;

static void *seq_bench_writer_fn(void *arg) {
    SeqBenchCtx *ctx = (SeqBenchCtx *)arg;
    uint64_t seq = 1u;
    zc_wait_barrier(&ctx->ready_cnt, 1u + BENCH_READER_THREADS);
    uint64_t next_tick = zc_now_ns() + BENCH_WRITER_PERIOD_NS;
    while (zc_dma_atomic_load_u64_acq(&ctx->stop_writer) == 0u) {
        ZcTelemetry64 rec = zc_make_telemetry(seq++);
        (void)zc_seqlock_write(&ctx->sl, &rec, (uint32_t)sizeof(rec));
        zc_pace_until_ns(next_tick, &ctx->stop_writer);
        next_tick += BENCH_WRITER_PERIOD_NS;
    }
    ctx->writer_updates = seq - 1u;
    return NULL;
}

static void *seq_bench_reader_fn(void *arg) {
    SeqBenchReaderArg *ra = (SeqBenchReaderArg *)arg;
    SeqBenchCtx *ctx = ra->ctx;
    uint64_t acc = 0u;
    uint64_t total_ret = 0u;
    zc_wait_barrier(&ctx->ready_cnt, 1u + BENCH_READER_THREADS);
    for (uint64_t i = 0u; i < BENCH_READS_PER_READER; ++i) {
        ZcTelemetry64 snap;
        memset(&snap, 0, sizeof(snap));
        uint64_t ret = 0u;
        (void)zc_seqlock_read(&ctx->sl, &snap, (uint32_t)sizeof(snap), &ret);
        total_ret += ret;
        if (!zc_check_telemetry(&snap)) {
            ra->torn += 1u;
        }
        acc ^= snap.checksum;
    }
    ra->retries = total_ret;
    ra->checksum_sink = acc;
    return NULL;
}

typedef struct TBufBenchCtx {
    ZcTripleBuf tb;
    zc_dma_atomic_u64_t ready_cnt;
    zc_dma_atomic_u64_t writer_done;
    uint64_t acquired;
    uint64_t sink;
} TBufBenchCtx;

static void *tbuf_bench_writer_fn(void *arg) {
    TBufBenchCtx *ctx = (TBufBenchCtx *)arg;
    zc_wait_barrier(&ctx->ready_cnt, 2u);
    for (uint64_t fid = 1u; fid <= BENCH_TBUF_PUBLISHES; ++fid) {
        uint8_t *slot = zc_tbuf_writer_slot(&ctx->tb);
        /* Stamp frame header + trailer (zero-copy in-place UMA slot). */
        uint64_t tag = fid ^ 0x5A434652414D4500ULL;
        memcpy(slot, &fid, sizeof(fid));
        memcpy(slot + (TBUF_FRAME_BYTES - sizeof(tag)), &tag, sizeof(tag));
        (void)zc_tbuf_writer_publish(&ctx->tb);
    }
    zc_dma_atomic_store_u64_rel(&ctx->writer_done, 1u);
    return NULL;
}

static void *tbuf_bench_reader_fn(void *arg) {
    TBufBenchCtx *ctx = (TBufBenchCtx *)arg;
    uint64_t acc = 0u;
    uint64_t acq = 0u;
    zc_wait_barrier(&ctx->ready_cnt, 2u);
    for (;;) {
        if (zc_tbuf_reader_acquire(&ctx->tb)) {
            const uint8_t *slot = zc_tbuf_reader_slot(&ctx->tb);
            uint64_t fid = 0u;
            uint64_t tag = 0u;
            memcpy(&fid, slot, sizeof(fid));
            memcpy(&tag, slot + (TBUF_FRAME_BYTES - sizeof(tag)), sizeof(tag));
            acc ^= (fid ^ tag);
            acq += 1u;
        } else if (zc_dma_atomic_load_u64_acq(&ctx->writer_done) != 0u) {
            break;
        } else {
            zc_dma_cpu_relax();
        }
    }
    ctx->acquired = acq;
    ctx->sink = acc;
    return NULL;
}

static int bench_lockfree_sharing(void) {
    const uint64_t total_reads = BENCH_READS_PER_READER * BENCH_READER_THREADS;

    /* (A) Baseline: pthread_mutex_t (3 reader threads x 200,000 reads + 1 writer) */
    MutexBenchCtx mctx;
    memset(&mctx, 0, sizeof(mctx));
    ZC_CHECK(pthread_mutex_init(&mctx.mu, NULL) == 0);
    mctx.state = zc_make_telemetry(0u);
    zc_dma_atomic_init_u64(&mctx.ready_cnt, 0u);
    zc_dma_atomic_init_u64(&mctx.stop_writer, 0u);

    pthread_t mwth;
    pthread_t mrth[BENCH_READER_THREADS];
    MutexReaderArg mrargs[BENCH_READER_THREADS];
    memset(mrargs, 0, sizeof(mrargs));

    uint64_t t0 = zc_now_ns();
    for (uint32_t i = 0u; i < BENCH_READER_THREADS; ++i) {
        mrargs[i].ctx = &mctx;
        ZC_CHECK(pthread_create(&mrth[i], NULL, mutex_bench_reader_fn, &mrargs[i]) == 0);
    }
    ZC_CHECK(pthread_create(&mwth, NULL, mutex_bench_writer_fn, &mctx) == 0);
    for (uint32_t i = 0u; i < BENCH_READER_THREADS; ++i) {
        ZC_CHECK(pthread_join(mrth[i], NULL) == 0);
        ZC_CHECK(mrargs[i].torn == 0u);
    }
    uint64_t t1 = zc_now_ns();
    zc_dma_atomic_store_u64_rel(&mctx.stop_writer, 1u);
    ZC_CHECK(pthread_join(mwth, NULL) == 0);
    (void)pthread_mutex_destroy(&mctx.mu);
    uint64_t mutex_ns = (t1 > t0) ? (t1 - t0) : 1u;

    /* (B) ZcSeqLock (3 reader threads x 200,000 reads + 1 writer, 0 reader atomic stores) */
    SeqBenchCtx sctx;
    memset(&sctx, 0, sizeof(sctx));
    ZC_CHECK(zc_seqlock_init(&sctx.sl, (uint32_t)sizeof(ZcTelemetry64)) == 0);
    ZcTelemetry64 sinit = zc_make_telemetry(0u);
    ZC_CHECK(zc_seqlock_write(&sctx.sl, &sinit, (uint32_t)sizeof(sinit)) == 0);
    zc_dma_atomic_init_u64(&sctx.ready_cnt, 0u);
    zc_dma_atomic_init_u64(&sctx.stop_writer, 0u);

    pthread_t swth;
    pthread_t srth[BENCH_READER_THREADS];
    SeqBenchReaderArg srargs[BENCH_READER_THREADS];
    memset(srargs, 0, sizeof(srargs));

    uint64_t s0 = zc_now_ns();
    for (uint32_t i = 0u; i < BENCH_READER_THREADS; ++i) {
        srargs[i].ctx = &sctx;
        ZC_CHECK(pthread_create(&srth[i], NULL, seq_bench_reader_fn, &srargs[i]) == 0);
    }
    ZC_CHECK(pthread_create(&swth, NULL, seq_bench_writer_fn, &sctx) == 0);
    uint64_t seq_retries = 0u;
    uint64_t sink_xor = 0u;
    for (uint32_t i = 0u; i < BENCH_READER_THREADS; ++i) {
        ZC_CHECK(pthread_join(srth[i], NULL) == 0);
        ZC_CHECK(srargs[i].torn == 0u);
        seq_retries += srargs[i].retries;
        sink_xor ^= srargs[i].checksum_sink ^ mrargs[i].checksum_sink;
    }
    uint64_t s1 = zc_now_ns();
    zc_dma_atomic_store_u64_rel(&sctx.stop_writer, 1u);
    ZC_CHECK(pthread_join(swth, NULL) == 0);
    uint64_t seqlock_ns = (s1 > s0) ? (s1 - s0) : 1u;

    /* (C) ZcTripleBuf wait-free 4 KiB frame publish + simultaneous reader */
    ZcUmaBuffer uma;
    size_t pg = zc_dma_os_page_size();
    size_t stride = 0u;
    ZC_CHECK(zc_dma_align_up(TBUF_FRAME_BYTES, pg, &stride));
    ZC_CHECK(zc_uma_open(&uma, stride * 3u, ZC_DMA_COHERENT_HARDWARE) == 0);
    TBufBenchCtx tbctx;
    memset(&tbctx, 0, sizeof(tbctx));
    ZC_CHECK(zc_tbuf_init(&tbctx.tb, &uma, TBUF_FRAME_BYTES) == 0);
    zc_dma_atomic_init_u64(&tbctx.ready_cnt, 0u);
    zc_dma_atomic_init_u64(&tbctx.writer_done, 0u);

    pthread_t tbw;
    pthread_t tbr;
    uint64_t b0 = zc_now_ns();
    ZC_CHECK(pthread_create(&tbr, NULL, tbuf_bench_reader_fn, &tbctx) == 0);
    ZC_CHECK(pthread_create(&tbw, NULL, tbuf_bench_writer_fn, &tbctx) == 0);
    ZC_CHECK(pthread_join(tbw, NULL) == 0);
    ZC_CHECK(pthread_join(tbr, NULL) == 0);
    uint64_t b1 = zc_now_ns();
    ZC_CHECK(zc_uma_close(&uma) == 0);
    uint64_t tbuf_ns = (b1 > b0) ? (b1 - b0) : 1u;
    sink_xor ^= tbctx.sink;

    /* Exact integer formatting (0 binary floating-point ops!). */
    uint64_t mutex_ns_per_read = mutex_ns / total_reads;
    uint64_t seqlock_ns_per_read = seqlock_ns / total_reads;
    uint64_t speedup_x100 = (mutex_ns * UINT64_C(100)) / seqlock_ns;
    uint64_t mutex_kops = (total_reads * UINT64_C(1000000)) / mutex_ns;
    uint64_t seqlock_kops = (total_reads * UINT64_C(1000000)) / seqlock_ns;
    uint64_t tbuf_ns_per_pub = tbuf_ns / (uint64_t)BENCH_TBUF_PUBLISHES;
    uint64_t tbuf_kpub_s = ((uint64_t)BENCH_TBUF_PUBLISHES * UINT64_C(1000000)) / tbuf_ns;

    printf("\n=== Honest Lock-Free Sharing Benchmark (3R + 1W, %" PRIu64 " total 64B reads) ===\n",
           total_reads);
    printf("  pthread_mutex_t : %" PRIu64 ".%03" PRIu64 " ms | %" PRIu64 " ns/read | %" PRIu64
           " kReads/s | writer_updates=%" PRIu64 "\n",
           mutex_ns / UINT64_C(1000000), (mutex_ns % UINT64_C(1000000)) / UINT64_C(1000),
           mutex_ns_per_read, mutex_kops, mctx.writer_updates);
    printf("  ZcSeqLock       : %" PRIu64 ".%03" PRIu64 " ms | %" PRIu64 " ns/read | %" PRIu64
           " kReads/s | writer_updates=%" PRIu64 " | retries=%" PRIu64 " (0 reader atomic stores)\n",
           seqlock_ns / UINT64_C(1000000), (seqlock_ns % UINT64_C(1000000)) / UINT64_C(1000),
           seqlock_ns_per_read, seqlock_kops, sctx.writer_updates, seq_retries);
    printf("  ZcSeqLock speedup vs pthread_mutex_t: %" PRIu64 ".%02" PRIu64 "x\n",
           speedup_x100 / UINT64_C(100), speedup_x100 % UINT64_C(100));
    printf("  ZcTripleBuf 4KiB: %" PRIu64 ".%03" PRIu64 " ms for %" PRIu64 " publishes | %" PRIu64
           " ns/publish | %" PRIu64 " kFrames/s | reader_acquired=%" PRIu64 " (sink=0x%" PRIx64 ")\n",
           tbuf_ns / UINT64_C(1000000), (tbuf_ns % UINT64_C(1000000)) / UINT64_C(1000),
           (uint64_t)BENCH_TBUF_PUBLISHES, tbuf_ns_per_pub, tbuf_kpub_s,
           tbctx.acquired, sink_xor);
    return 0;
}

/* =========================================================================
 * Test 6: Wave 2 ARM64 SGL Single-DSB, Dynamic Page Reclaim & ZcFabricSlab
 * ========================================================================= */

static int test_sgl_single_dsb_reclaim_and_fabric_slab(void) {
    ZcUmaBuffer buf;
    const size_t os_pg = zc_dma_os_page_size();
    const size_t req_sz = os_pg * 16u;
    ZC_CHECK(zc_uma_open(&buf, req_sz, ZC_DMA_NONCOHERENT_EXPLICIT) == 0);

    /* 6a. Batched SGL sync amortizes 16 entries -> 1 single trailing DSB! */
    ZcDmaSgl sgl;
    ZC_CHECK(zc_dma_build_sgl(&buf, 0u, (uint64_t)req_sz, (uint32_t)os_pg, &sgl) == 0);
    ZC_CHECK(sgl.count == 16u);

    ZcDmaSglSyncStats st;
    ZC_CHECK(zc_dma_sgl_sync_batched(&buf, &sgl, ZC_DMA_SYNC_TO_DEVICE, &st) == 0);
    ZC_CHECK(st.entries_synced == 16u);
    ZC_CHECK(st.bytes_synced == (uint64_t)req_sz);
    ZC_CHECK(st.dsb_barriers_issued == 1u);
    ZC_CHECK(st.dsb_barriers_saved == 15u);
    ZC_CHECK(st.cachelines_touched >= req_sz / (size_t)ZC_DMA_CACHELINE_BYTES);

    /* Out-of-bounds SGL entry must fail closed with -ERANGE */
    ZcDmaSgl bad_sgl = sgl;
    bad_sgl.entries[bad_sgl.count - 1u].len += (uint32_t)os_pg;
    ZC_CHECK(zc_dma_sgl_sync_batched(&buf, &bad_sgl, ZC_DMA_SYNC_TO_CPU, &st) == -ERANGE);

    /* 6b. Dynamic page_size-aware madvise reclamation threshold (never hardcoded 8 KiB!) */
    ZC_CHECK(zc_dma_reclaim_threshold_bytes(4096u, 2u) == 8192u);
    ZC_CHECK(zc_dma_reclaim_threshold_bytes(16384u, 2u) == 32768u); /* Apple Silicon 16 KiB! */
    ZC_CHECK(zc_dma_reclaim_threshold_bytes(65536u, 2u) == 131072u);
    ZC_CHECK(zc_dma_reclaim_threshold_bytes(0u, 0u) == os_pg * 2u);

    /* Reclaim must refuse -EBUSY while reader/writer/DMA active */
    size_t reclaimed = 999u;
    ZC_CHECK(zc_uma_acquire_read(&buf, ZC_ENGINE_CPU) == 0);
    ZC_CHECK(zc_dma_try_reclaim_pages(&buf, 0u, (uint64_t)req_sz, 2u, &reclaimed) == -EBUSY);
    ZC_CHECK(zc_uma_release_read(&buf, ZC_ENGINE_CPU) == 0);

    /* Below threshold (1 page < 2 pages): no-op (reclaimed == 0) */
    ZC_CHECK(zc_dma_try_reclaim_pages(&buf, 0u, (uint64_t)os_pg, 2u, &reclaimed) == 0);
    ZC_CHECK(reclaimed == 0u);
    /* Above threshold (4 pages >= 2 pages): exact page-aligned span reclaimed */
    ZC_CHECK(zc_dma_try_reclaim_pages(&buf, 0u, (uint64_t)(os_pg * 4u), 2u, &reclaimed) == 0);
    ZC_CHECK(reclaimed == os_pg * 4u);

    /* 6c. ZcFabricSlab unified cross-engine descriptor (UMA/DMA/NVMe/GPU/SimDst) */
    ZcFabricSlab slab;
    ZC_CHECK(zc_fabric_slab_init(&slab, &buf, 0u, (uint64_t)(os_pg * 8u),
                                 ZC_FABRIC_DOMAIN_UMA, ZC_ENGINE_CPU) == 0);
    ZC_CHECK(slab.sgl.count == 8u);
    ZC_CHECK(slab.epoch == 1u);

    /* Begin op -> IN_FLIGHT blocks both domain transfer and release with -EBUSY */
    ZcDmaSglSyncStats op_st;
    ZC_CHECK(zc_fabric_slab_begin_op(&slab, ZC_DMA_SYNC_TO_DEVICE, &op_st) == 0);
    ZC_CHECK(op_st.dsb_barriers_issued == 1u && op_st.dsb_barriers_saved == 7u);
    ZC_CHECK(zc_fabric_slab_transfer_domain(&slab, ZC_FABRIC_DOMAIN_GPU, ZC_ENGINE_GPU) == -EBUSY);
    ZC_CHECK(zc_fabric_slab_release(&slab) == -EBUSY);

    /* End op -> transitions across DMA -> NVME -> GPU -> SIMDST cleanly */
    ZC_CHECK(zc_fabric_slab_end_op(&slab, ZC_DMA_SYNC_TO_CPU, &op_st) == 0);
    ZC_CHECK(zc_fabric_slab_end_op(&slab, ZC_DMA_SYNC_TO_CPU, &op_st) == -EINVAL);
    ZC_CHECK(zc_fabric_slab_transfer_domain(&slab, ZC_FABRIC_DOMAIN_DMA, ZC_ENGINE_NIC) == 0);
    ZC_CHECK(zc_fabric_slab_transfer_domain(&slab, ZC_FABRIC_DOMAIN_NVME, ZC_ENGINE_NVME) == 0);
    ZC_CHECK(zc_fabric_slab_transfer_domain(&slab, ZC_FABRIC_DOMAIN_GPU, ZC_ENGINE_GPU) == 0);
    ZC_CHECK(zc_fabric_slab_transfer_domain(&slab, ZC_FABRIC_DOMAIN_SIMDST, ZC_ENGINE_CPU) == 0);
    ZC_CHECK(slab.epoch == 5u && slab.domain == ZC_FABRIC_DOMAIN_SIMDST);
    ZC_CHECK(zc_fabric_slab_release(&slab) == 0);
    ZC_CHECK(zc_uma_close(&buf) == 0);

    printf("[PASS] Test 6 (Wave 2 SGL Single-DSB + Dynamic Reclaim + ZcFabricSlab): "
           "nents=%u -> 1 DSB (saved=%u), reclaim_thresh(16K)=%zuB, slab_epochs=5\n",
           st.entries_synced, st.dsb_barriers_saved,
           zc_dma_reclaim_threshold_bytes(16384u, 2u));
    return 0;
}

int main(void) {
    printf("=== ZC 4.5 SoC DMA/UMA & Lock-Free Sharing Test Suite ===\n");
#if defined(ZC_DMA_ATOMIC_BACKEND_C11)
    printf("Atomic backend: ISO C11 <stdatomic.h>\n");
#elif defined(ZC_DMA_ATOMIC_BACKEND_WIN32)
    printf("Atomic backend: Win32 Interlocked64 fallback\n");
#elif defined(ZC_DMA_ATOMIC_BACKEND_BUILTIN)
    printf("Atomic backend: GCC/Clang __atomic builtin fallback (no <stdatomic.h>)\n");
#endif

    if (test_uma_memfd_coherency_and_ownership() != 0) {
        return 1;
    }
    if (test_dma_sgl_conservation() != 0) {
        return 1;
    }
    if (test_seqlock_multithread() != 0) {
        return 1;
    }
    if (test_triple_buf_multithread() != 0) {
        return 1;
    }
    if (test_simultaneous_disjoint_parallel_writes() != 0) {
        return 1;
    }
    if (test_sgl_single_dsb_reclaim_and_fabric_slab() != 0) {
        return 1;
    }
    if (bench_lockfree_sharing() != 0) {
        return 1;
    }

    printf("\nALL ZC 4.5 DMA/UMA & LOCK-FREE SHARING TESTS PASSED!\n");
    return 0;
}
