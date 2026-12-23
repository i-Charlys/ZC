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

    /* Cyclic chain must terminate and return ZC_VV_ERR_LOOP */
    good[1].flags = ZC_VV_DESC_F_NEXT;
    good[1].next = 0u;
    assert(zc_virtio_walk_chain(good, 4u, 0u, &steps, &total) == ZC_VV_ERR_LOOP);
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

    /* SuperTile disjoint ownership across 3x3 grid */
    for (uint32_t y1 = 0u; y1 < 3u; ++y1) {
        for (uint32_t x1 = 0u; x1 < 3u; ++x1) {
            ZcSuperTileRect r1 = zc_supertile_rect(64u, 64u, x1, y1);
            for (uint32_t y2 = 0u; y2 < 3u; ++y2) {
                for (uint32_t x2 = 0u; x2 < 3u; ++x2) {
                    ZcSuperTileRect r2 = zc_supertile_rect(64u, 64u, x2, y2);
                    if (x1 != x2 || y1 != y2) {
                        assert(zc_supertile_disjoint(r1, r2));
                    } else {
                        assert(!zc_supertile_disjoint(r1, r2));
                    }
                }
            }
        }
    }
}

static void test_wuffs_and_minimalloc(void) {
    static const uint8_t data[] = "zc_virtio_vrooom_wuffs";
    ZcWuffsSlice root, sub;
    assert(zc_wuffs_slice_init(&root, data, sizeof(data) - 1u, 0u, sizeof(data) - 1u) == ZC_VV_OK);
    assert(zc_wuffs_subslice(root, 3u, 6u, &sub) == ZC_VV_OK);
    assert(sub.len == 6u);
    assert(zc_wuffs_subslice(root, 20u, 10u, &sub) == ZC_VV_ERR_OOB);
    assert(zc_wuffs_fnv1a32(sub) != 0u);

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
}

int main(void) {
    test_virtio_queue_and_dma();
    test_vrooom_pool_ring_tiles();
    test_wuffs_and_minimalloc();
    puts("test_virtio_vrooom: ALL PASSED");
    return 0;
}
