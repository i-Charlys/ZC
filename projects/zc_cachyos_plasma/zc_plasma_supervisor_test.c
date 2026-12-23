/* Host C11 test harness for ZC-generated zc_plasma_supervisor_gen.c.
 *
 * Build & run with:
 *   ../../bin/zc --strict-syntax --emit-lib --emit-c /tmp/zc_plasma_supervisor_gen.c zc_plasma_supervisor.zc
 *   gcc -std=c11 -O3 -UNDEBUG -Wall -Wextra -Werror -I../../csrc zc_plasma_supervisor_test.c -o /tmp/zc_plasma_test && /tmp/zc_plasma_test
 *   clang -std=c11 -O2 -g -UNDEBUG -Wall -Wextra -Werror -Wpedantic -fsanitize=undefined -fno-sanitize-recover=all -I../../csrc zc_plasma_supervisor_test.c -o /tmp/zc_plasma_ubsan && /tmp/zc_plasma_ubsan
 */

#include <assert.h>
#include <stdint.h>
#include <stdio.h>

#ifndef ZC_PLASMA_GEN_HEADER
#define ZC_PLASMA_GEN_HEADER "/tmp/zc_plasma_supervisor_gen.c"
#endif

#include ZC_PLASMA_GEN_HEADER

enum {
    TEST_PLASMA_MAX_TILES = 16u,
    TEST_SHM_OK = 0u,
    TEST_SHM_ERR_DIM = 1u,
    TEST_SHM_ERR_STRIDE = 2u,
    TEST_SHM_ERR_OVERFLOW = 3u,
    TEST_SHM_ERR_BOUNDS = 4u,
};
#define TEST_PLASMA_MAX_SHM_BYTES 268435456ULL

int main(void) {
    /* Verify ZC emitted zero-padding alignment-sorted structs */
    _Static_assert(sizeof(ZcStruct_ZcShmBufferSpec) == 32u, "ZcShmBufferSpec must be 32B packed");
    _Static_assert(sizeof(ZcStruct_ZcTileSlot) == 32u, "ZcTileSlot must be 32B packed");

    /* 1. wl_shm bounds / stride / overflow validation */
    ZcStruct_ZcShmBufferSpec ok_buf = {
        .offset = 0u,
        .pool_size = (uint64_t)1920u * 1080u * 4u,
        .width = 1920u,
        .height = 1080u,
        .stride = 1920u * 4u,
        .bytes_per_pixel = 4u,
    };
    assert(zc_fn_zc_validate_wl_shm(ok_buf) == TEST_SHM_OK);

    ZcStruct_ZcShmBufferSpec bad_dim = ok_buf;
    bad_dim.width = 0u;
    assert(zc_fn_zc_validate_wl_shm(bad_dim) == TEST_SHM_ERR_DIM);

    ZcStruct_ZcShmBufferSpec huge_dim = ok_buf;
    huge_dim.height = 20000u;
    assert(zc_fn_zc_validate_wl_shm(huge_dim) == TEST_SHM_ERR_DIM);

    ZcStruct_ZcShmBufferSpec bad_stride = ok_buf;
    bad_stride.stride = 1920u * 4u - 1u;
    assert(zc_fn_zc_validate_wl_shm(bad_stride) == TEST_SHM_ERR_STRIDE);

    ZcStruct_ZcShmBufferSpec bad_overflow = {
        .offset = 0u,
        .pool_size = TEST_PLASMA_MAX_SHM_BYTES,
        .width = 1024u,
        .height = 16384u,
        .stride = 0xFFFFFFFFu,
        .bytes_per_pixel = 4u,
    };
    assert(zc_fn_zc_validate_wl_shm(bad_overflow) == TEST_SHM_ERR_OVERFLOW);

    ZcStruct_ZcShmBufferSpec bad_bounds = ok_buf;
    bad_bounds.offset = 64u;
    assert(zc_fn_zc_validate_wl_shm(bad_bounds) == TEST_SHM_ERR_BOUNDS);

    /* 2. Bounded generational tile scheduler (no OOM + anti-ABA + disjoint commit) */
    ZcStruct_ZcTileScheduler sched = zc_fn_zc_tile_sched_init();
    assert(sched.cap == TEST_PLASMA_MAX_TILES);
    assert(sched.active == 0u);

    uint32_t ids[TEST_PLASMA_MAX_TILES];
    uint32_t gens[TEST_PLASMA_MAX_TILES];
    for (uint32_t i = 0u; i < TEST_PLASMA_MAX_TILES; ++i) {
        uint32_t col = i % 4u;
        uint32_t row = i / 4u;
        ids[i] = zc_fn_zc_tile_acquire(&sched, col * 128u, row * 128u, 128u, 128u);
        assert(ids[i] == i);
        gens[i] = sched.slots.data[i].gen;
    }
    assert(sched.active == TEST_PLASMA_MAX_TILES);

    /* Full pool rejects 17th tile cleanly (no OOM) */
    assert(zc_fn_zc_tile_acquire(&sched, 900u, 900u, 64u, 64u) == TEST_PLASMA_MAX_TILES);
    assert(sched.dropped_frames == 1u);

    /* Pairwise disjoint 4x4 grid commits cleanly */
    assert(zc_fn_zc_tile_commit_frame(&sched) == 1u);
    assert(sched.frame_seq == 1u);

    /* Release with stale gen fails (anti-ABA) */
    assert(zc_fn_zc_tile_release(&sched, ids[0], gens[0] + 99u) == 0u);

    /* Release slot 0 with exact gen succeeds and bumps gen */
    assert(zc_fn_zc_tile_release(&sched, ids[0], gens[0]) == 1u);
    assert(sched.slots.data[0].gen == gens[0] + 1u);
    assert(sched.active == TEST_PLASMA_MAX_TILES - 1u);

    /* Double release rejected */
    assert(zc_fn_zc_tile_release(&sched, ids[0], gens[0]) == 0u);

    /* Acquire overlapping tile -> commit rejects cleanly */
    assert(zc_fn_zc_tile_acquire(&sched, 128u, 0u, 64u, 64u) == 0u);
    assert(zc_fn_zc_tile_commit_frame(&sched) == 0u);
    assert(sched.dropped_frames == 2u);

    printf("zc_plasma_supervisor_test: ALL PASSED (frame_seq=%llu dropped=%llu)\n",
           (unsigned long long)sched.frame_seq,
           (unsigned long long)sched.dropped_frames);
    return 0;
}
