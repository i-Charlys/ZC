/*
 * test_virtio_vrooom.c — Strict ISO C11 verification of `zc_virtio_vrooom.h`
 *   1. VirtIO 1.4 split virtqueue ring-count safety & no over-publish
 *   2. Bounded descriptor-chain walk & cycle detection
 *   3. Zero-copy IN_FLIGHT DMA close rejection (-EBUSY)
 *   4. VROOOM bounded generational pool ("No OOM", ABA rejection)
 *   5. 64B command token slab & 128B SPSC cache-line separation
 *   6. Disjoint SuperTile pixel ownership
 *   7. Wuffs checked subslice & FNV-1a cursor
 *   8. Minimalloc offline interval packer (offset reuse & disjointness proof check)
 */

#include "zc_virtio_vrooom.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(ZC_VV_TEST_PTHREAD)
#include <pthread.h>
#endif

static void test_virtio_queue_and_dma(void) {
    assert(zc_vv_page_size() >= 4096u);

    ZcVirtioQueue q;
    assert(zc_virtio_queue_init(&q, 4u) == ZC_VV_OK);
    assert(zc_virtio_try_close(&q) == ZC_VV_OK);

    uint16_t slot = 0u;
    for (uint16_t i = 0u; i < 4u; ++i) {
        assert(zc_virtio_publish(&q, &slot) == ZC_VV_OK);
        assert(slot == i);
    }
    /* Full queue must reject over-publish. */
    assert(zc_virtio_publish(&q, &slot) == ZC_VV_ERR_FULL);
    assert(zc_virtio_pending(&q) == 4u);
    /* Close must be rejected while IN_FLIGHT > 0. */
    assert(zc_virtio_try_close(&q) == ZC_VV_ERR_BUSY);

    for (uint16_t i = 0u; i < 4u; ++i) {
        assert(zc_virtio_consume(&q, &slot) == ZC_VV_OK);
        assert(slot == i);
    }
    assert(zc_virtio_consume(&q, &slot) == ZC_VV_ERR_EMPTY);
    assert(zc_virtio_try_close(&q) == ZC_VV_OK);

    /* Acyclic 3-descriptor chain */
    ZcVirtioDesc good[4];
    memset(good, 0, sizeof(good));
    good[0].len = 128u; good[0].flags = ZC_VV_DESC_F_NEXT; good[0].next = 2u;
    good[2].len = 256u; good[2].flags = ZC_VV_DESC_F_NEXT; good[2].next = 1u;
    good[1].len = 64u;  good[1].flags = 0u;
    uint16_t steps = 0u;
    uint64_t total = 0u;
    assert(zc_virtio_walk_chain(good, 4u, 0u, &steps, &total) == ZC_VV_OK);
    assert(steps == 3u && total == 448u);

    /* Reject non-power-of-two / out-of-range qsize. */
    assert(zc_virtio_queue_init(&q, 0u) == ZC_VV_ERR_ARG);
    assert(zc_virtio_queue_init(&q, 3u) == ZC_VV_ERR_ARG);
    assert(zc_virtio_queue_init(&q, 6u) == ZC_VV_ERR_ARG);
    assert(zc_virtio_queue_init(&q, 4097u) == ZC_VV_ERR_ARG);
    assert(zc_virtio_queue_init(&q, 65535u) == ZC_VV_ERR_ARG);

    /* uint16_t wraparound (65535 -> 0) must remain exact with power-of-2 bitmask. */
    q.avail_idx = 65534u;
    q.used_idx = 65534u;
    q.in_flight = 0u;
    for (uint16_t i = 0u; i < 4u; ++i) {
        assert(zc_virtio_publish(&q, &slot) == ZC_VV_OK);
        assert(slot == (uint16_t)((65534u + i) & 3u));
    }
    assert(zc_virtio_pending(&q) == 4u);
    assert(zc_virtio_publish(&q, &slot) == ZC_VV_ERR_FULL);
    for (uint16_t i = 0u; i < 4u; ++i) {
        assert(zc_virtio_consume(&q, &slot) == ZC_VV_OK);
        assert(slot == (uint16_t)((65534u + i) & 3u));
    }
    assert(zc_virtio_pending(&q) == 0u);
    assert(zc_virtio_try_close(&q) == ZC_VV_OK);

    /* Cyclic chain must terminate and return ZC_VV_ERR_LOOP */
    good[1].flags = ZC_VV_DESC_F_NEXT;
    good[1].next = 0u;
    assert(zc_virtio_walk_chain(good, 4u, 0u, &steps, &total) == ZC_VV_ERR_LOOP);

    /* Indirect descriptor flag must be rejected. */
    good[0].flags = ZC_VV_DESC_F_INDIRECT;
    good[0].addr = 0x1000u;
    good[0].len = 64u;
    assert(zc_virtio_walk_chain(good, 4u, 0u, &steps, &total) == ZC_VV_ERR_ARG);

    /* d.addr + d.len uint64_t overflow must be rejected. */
    good[0].flags = 0u;
    good[0].addr = UINT64_MAX - 16u;
    good[0].len = 32u;
    assert(zc_virtio_walk_chain(good, 4u, 0u, &steps, &total) == ZC_VV_ERR_OOB);
}

static void test_vrooom_pool_ring_tiles(void) {
    ZcVrooomPoolSlot slots[4];
    ZcVrooomPool pool;
    assert(zc_vrooom_pool_init(&pool, slots, 4u) == ZC_VV_OK);

    ZcVrooomHandle hs[4];
    for (uint32_t i = 0u; i < 4u; ++i) {
        assert(zc_vrooom_pool_alloc(&pool, &hs[i]) == ZC_VV_OK);
        assert(zc_vrooom_pool_valid(&pool, hs[i]));
    }
    ZcVrooomHandle extra;
    assert(zc_vrooom_pool_alloc(&pool, &extra) == ZC_VV_ERR_FULL);

    /* Free and verify stale handle rejection (anti-ABA). */
    assert(zc_vrooom_pool_free(&pool, hs[1]) == ZC_VV_OK);
    assert(!zc_vrooom_pool_valid(&pool, hs[1]));
    assert(zc_vrooom_pool_free(&pool, hs[1]) == ZC_VV_ERR_STALE);

    assert(zc_vrooom_pool_alloc(&pool, &extra) == ZC_VV_OK);
    assert(extra.idx == hs[1].idx);
    assert(extra.gen == hs[1].gen + 1u);

    /* Full 32-bit generation counter (no 16-bit wrap at 65535). */
    assert(zc_vv_next_gen(0u) == 1u);
    assert(zc_vv_next_gen(65535u) == 65536u);
    assert(zc_vv_next_gen(UINT32_MAX) == 1u);

    /* NULL slots and corrupted free_head bounds checks. */
    ZcVrooomPool bad_pool = { NULL, 4u, 0u, 0u };
    assert(zc_vrooom_pool_alloc(&bad_pool, &extra) == ZC_VV_ERR_ARG);
    assert(zc_vrooom_pool_free(&bad_pool, hs[0]) == ZC_VV_ERR_ARG);
    assert(!zc_vrooom_pool_valid(&bad_pool, hs[0]));

    ZcVrooomPoolSlot corrupt_slots[2];
    ZcVrooomPool corrupt_pool;
    assert(zc_vrooom_pool_init(&corrupt_pool, corrupt_slots, 2u) == ZC_VV_OK);
    corrupt_pool.free_head = 99u;
    assert(zc_vrooom_pool_alloc(&corrupt_pool, &extra) == ZC_VV_ERR_OOB);

    /* 64B command slab + 128B SPSC ring */
    ZcVrooomCmd backing[4];
    ZcVrooomSpscRing ring;
    assert(zc_vrooom_spsc_init(&ring, backing, 4u) == ZC_VV_OK);
    for (uint32_t i = 0u; i < 4u; ++i) {
        ZcVrooomCmd cmd;
        memset(&cmd, 0, sizeof(cmd));
        cmd.opcode = 10u + i;
        cmd.arg0 = (uint64_t)i * 100u;
        assert(zc_vrooom_spsc_push(&ring, &cmd) == ZC_VV_OK);
    }
    ZcVrooomCmd tmp;
    memset(&tmp, 0, sizeof(tmp));
    assert(zc_vrooom_spsc_push(&ring, &tmp) == ZC_VV_ERR_FULL);
    for (uint32_t i = 0u; i < 4u; ++i) {
        assert(zc_vrooom_spsc_pop(&ring, &tmp) == ZC_VV_OK);
        assert(tmp.opcode == 10u + i && tmp.arg0 == (uint64_t)i * 100u);
    }
    assert(zc_vrooom_spsc_pop(&ring, &tmp) == ZC_VV_ERR_EMPTY);

    /* SuperTile disjoint ownership across 3x3 grid + overflow rejection */
    for (uint32_t y1 = 0u; y1 < 3u; ++y1) {
        for (uint32_t x1 = 0u; x1 < 3u; ++x1) {
            ZcSuperTileRect r1;
            assert(zc_supertile_rect(64u, 64u, x1, y1, &r1) == ZC_VV_OK);
            for (uint32_t y2 = 0u; y2 < 3u; ++y2) {
                for (uint32_t x2 = 0u; x2 < 3u; ++x2) {
                    ZcSuperTileRect r2;
                    assert(zc_supertile_rect(64u, 64u, x2, y2, &r2) == ZC_VV_OK);
                    if (x1 != x2 || y1 != y2) {
                        assert(zc_supertile_disjoint(r1, r2));
                    } else {
                        assert(!zc_supertile_disjoint(r1, r2));
                    }
                }
            }
        }
    }
    ZcSuperTileRect ovf;
    assert(zc_supertile_rect(64u, 64u, UINT32_MAX, 0u, &ovf) == ZC_VV_ERR_OOB);
    assert(zc_supertile_rect(0u, 64u, 0u, 0u, &ovf) == ZC_VV_ERR_ARG);
}

#if defined(ZC_VV_TEST_PTHREAD)
typedef struct SpscThreadCtx {
    ZcVrooomSpscRing *ring;
    uint32_t count;
} SpscThreadCtx;

static void *spsc_producer(void *arg) {
    SpscThreadCtx *ctx = (SpscThreadCtx *)arg;
    for (uint32_t i = 0u; i < ctx->count; ++i) {
        ZcVrooomCmd cmd;
        memset(&cmd, 0, sizeof(cmd));
        cmd.opcode = i;
        cmd.arg0 = (uint64_t)i * 7u;
        while (zc_vrooom_spsc_push(ctx->ring, &cmd) == ZC_VV_ERR_FULL) {
        }
    }
    return NULL;
}

static void *spsc_consumer(void *arg) {
    SpscThreadCtx *ctx = (SpscThreadCtx *)arg;
    for (uint32_t i = 0u; i < ctx->count; ++i) {
        ZcVrooomCmd cmd;
        memset(&cmd, 0, sizeof(cmd));
        while (zc_vrooom_spsc_pop(ctx->ring, &cmd) == ZC_VV_ERR_EMPTY) {
        }
        assert(cmd.opcode == i && cmd.arg0 == (uint64_t)i * 7u);
    }
    return NULL;
}

static void test_spsc_concurrent_pthread(void) {
    ZcVrooomCmd backing[64];
    ZcVrooomSpscRing ring;
    assert(zc_vrooom_spsc_init(&ring, backing, 64u) == ZC_VV_OK);
    SpscThreadCtx ctx = { &ring, 50000u };
    pthread_t prod, cons;
    assert(pthread_create(&prod, NULL, spsc_producer, &ctx) == 0);
    assert(pthread_create(&cons, NULL, spsc_consumer, &ctx) == 0);
    assert(pthread_join(prod, NULL) == 0);
    assert(pthread_join(cons, NULL) == 0);
    ZcVrooomCmd tmp;
    assert(zc_vrooom_spsc_pop(&ring, &tmp) == ZC_VV_ERR_EMPTY);
}
#endif

static void test_wuffs_and_minimalloc(void) {
    static const uint8_t data[] = "zc_virtio_vrooom_wuffs";
    ZcWuffsSlice root, sub;
    assert(zc_wuffs_slice_init(&root, data, sizeof(data) - 1u, 0u, sizeof(data) - 1u) == ZC_VV_OK);
    assert(zc_wuffs_subslice(root, 3u, 6u, &sub) == ZC_VV_OK);
    assert(sub.len == 6u);
    assert(zc_wuffs_subslice(root, 20u, 10u, &sub) == ZC_VV_ERR_OOB);
    assert(zc_wuffs_fnv1a32(sub) != 0u);

    /* NULL + 0 guard in zc_wuffs_fnv1a32 (no NULL pointer arithmetic UB). */
    ZcWuffsSlice empty_null;
    assert(zc_wuffs_slice_init(&empty_null, NULL, 0u, 0u, 0u) == ZC_VV_OK);
    assert(zc_wuffs_fnv1a32(empty_null) == 2166136261u);

    /* Buffer 0 and Buffer 2 have disjoint lifetimes and should reuse offset 0. */
    ZcMmBuffer bufs[3] = {
        { 0u, 0u, 2u, 128u, 64u, 0u },
        { 1u, 1u, 4u, 256u, 64u, 0u },
        { 2u, 2u, 5u,  96u, 64u, 0u },
    };
    uint32_t peak = 0u;
    assert(zc_mm_pack(bufs, 3u, &peak) == ZC_VV_OK);
    assert(zc_mm_verify_pack(bufs, 3u));
    assert(bufs[0].off == 0u);
    assert(bufs[1].off == 128u);
    assert(bufs[2].off == 0u); /* reused! */
    assert(peak == 384u);      /* strictly < 128 + 256 + 96 = 480 */

    /* Align-up overflow & non-power-of-two align rejection (anti-DoS). */
    uint32_t aligned = 0u;
    assert(!zc_mm_align_up(UINT32_MAX, 64u, &aligned));
    assert(!zc_mm_align_up(16u, 3u, &aligned));

    ZcMmBuffer bad_align[1] = { { 0u, 0u, 1u, 16u, 3u, 0u } };
    assert(zc_mm_pack(bad_align, 1u, &peak) == ZC_VV_ERR_ARG);

    ZcMmBuffer huge_ovf[2] = {
        { 0u, 0u, 2u, UINT32_MAX - 15u, 16u, 0u },
        { 1u, 0u, 2u, 32u, 16u, 0u },
    };
    assert(zc_mm_pack(huge_ovf, 2u, &peak) == ZC_VV_ERR_OOB);
}

int main(void) {
    test_virtio_queue_and_dma();
    test_vrooom_pool_ring_tiles();
    test_wuffs_and_minimalloc();
#if defined(ZC_VV_TEST_PTHREAD)
    test_spsc_concurrent_pthread();
    puts("test_virtio_vrooom: ALL PASSED (including concurrent pthread SPSC)");
#else
    puts("test_virtio_vrooom: ALL PASSED");
#endif
    return 0;
}
