/*
 * test_runara_2d.c — Exhaustive ISO C11 Test & Benchmark Suite for zc_runara_2d.h
 *
 * Build & verify:
 *   gcc -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG test_runara_2d.c -o /tmp/test_runara_2d_opt
 *   gcc -std=c11 -O1 -g -fsanitize=undefined -fno-sanitize-recover=all \
 *       -Wall -Wextra -Wpedantic -Werror test_runara_2d.c -o /tmp/test_runara_2d_ubsan
 */

#define _POSIX_C_SOURCE 200809L

#include "zc_runara_2d.h"

#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

_Static_assert(sizeof(ZcRnInstance) == 32u, "ZcRnInstance size check");
_Static_assert(_Alignof(ZcRnInstance) == 32u, "ZcRnInstance align check");

static uint64_t now_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static void test_instance_pack_roundtrip(void) {
    ZcRnInstance src;
    memset(&src, 0, sizeof(src));
    src.x = -12345;
    src.y = 67890;
    src.w = 320u;
    src.h = 240u;
    src.color_rgba8 = 0xDEADBEEFu;
    src.uv_u0 = 100u;
    src.uv_v0 = 200u;
    src.uv_u1 = 60000u;
    src.uv_v1 = 65535u;
    src.corner_radius_q4 = 96u; /* 6.0 px */
    src.flags = (uint16_t)(ZC_RN_FLAG_TEXTURED | ZC_RN_FLAG_ROUNDED);

    uint8_t dma_buf[32];
    zc_rn_instance_pack(dma_buf, &src);

    ZcRnInstance dst;
    memset(&dst, 0, sizeof(dst));
    zc_rn_instance_unpack(&dst, dma_buf);

    assert(dst.x == src.x);
    assert(dst.y == src.y);
    assert(dst.w == src.w);
    assert(dst.h == src.h);
    assert(dst.color_rgba8 == src.color_rgba8);
    assert(dst.uv_u0 == src.uv_u0);
    assert(dst.uv_v0 == src.uv_v0);
    assert(dst.uv_u1 == src.uv_u1);
    assert(dst.uv_v1 == src.uv_v1);
    assert(dst.corner_radius_q4 == src.corner_radius_q4);
    assert(dst.flags == src.flags);
}

static void test_rect_intersect_overflow_safety(void) {
    ZcRnRect a = {10, 20, 100u, 50u};
    ZcRnRect b = {60, 40, 80u, 60u};
    ZcRnRect out;

    assert(zc_rn_rect_intersect(a, b, &out));
    assert(out.x == 60 && out.y == 40 && out.w == 50u && out.h == 30u);

    /* Touching edges have zero area -> false. */
    ZcRnRect edge = {110, 20, 20u, 50u};
    assert(!zc_rn_rect_intersect(a, edge, &out));
    assert(zc_rn_rect_is_empty(out));

    /* Zero-dim rect -> false. */
    ZcRnRect zero = {10, 20, 0u, 50u};
    assert(!zc_rn_rect_intersect(a, zero, &out));

    /* Extreme INT32_MIN / INT32_MAX coordinates without UB or overflow. */
    ZcRnRect lo = {INT32_MIN, INT32_MIN, 100u, 100u};
    ZcRnRect hi = {INT32_MAX - 10, INT32_MAX - 10, UINT32_MAX, UINT32_MAX};
    assert(!zc_rn_rect_intersect(lo, hi, &out));

    ZcRnRect big1 = {INT32_MIN, -50, UINT32_MAX, 100u};
    ZcRnRect big2 = {1000, -10, 200u, 20u};
    assert(zc_rn_rect_intersect(big1, big2, &out));
    assert(out.x == 1000 && out.y == -10 && out.w == 200u && out.h == 20u);

    /* Large right edge crossing INT32_MAX. */
    ZcRnRect cross1 = {INT32_MAX - 5, 0, 100u, 10u};
    ZcRnRect cross2 = {INT32_MAX - 2, 0, 10u, 10u};
    assert(zc_rn_rect_intersect(cross1, cross2, &out));
    assert(out.x == INT32_MAX - 2 && out.y == 0 && out.w == 10u && out.h == 10u);
}

static void test_adjacent_batch_merging(void) {
    ZcRnInstance instances[128];
    ZcRnBatch batches[16];
    ZcRnRect scissors[8] = {0};
    ZcRnRenderer r;

    assert(zc_rn_init(&r, instances, 128u, batches, 16u, scissors, 8u) == ZC_RN_OK);
    ZcRnRect vp = {0, 0, 1920u, 1080u};
    assert(zc_rn_begin_frame(&r, vp) == ZC_RN_OK);

    for (uint32_t i = 0u; i < 100u; ++i) {
        assert(zc_rn_push_quad(&r, (int32_t)(i * 10u), 10, 8u, 8u,
                               0xFF00AAFFu, 1u, 0u, ZC_RN_FLAG_NONE) == ZC_RN_OK);
    }
    assert(zc_rn_flush(&r) == ZC_RN_OK);

    assert(r.telemetry.submitted_quads == 100u);
    assert(r.telemetry.emitted_instances == 100u);
    assert(r.telemetry.culled_quads == 0u);
    assert(r.batch_count == 1u);
    assert(r.telemetry.batches_emitted == 1u);
    assert(r.telemetry.batches_merged == 99u);
    assert(r.batches[0].first_instance == 0u);
    assert(r.batches[0].instance_count == 100u);
}

static void test_batch_breaks(void) {
    ZcRnInstance instances[32];
    ZcRnBatch batches[16];
    ZcRnRect scissors[8] = {0};
    ZcRnRenderer r;

    assert(zc_rn_init(&r, instances, 32u, batches, 16u, scissors, 8u) == ZC_RN_OK);
    ZcRnRect vp = {0, 0, 1920u, 1080u};
    assert(zc_rn_begin_frame(&r, vp) == ZC_RN_OK);

    /* Batch 0: tex=1, pipe=1, scissor=empty (2 instances) */
    assert(zc_rn_push_textured(&r, 10, 10, 16u, 16u, 0xFFFFFFFFu, 1u, 1u, 0u, 0u, 65535u, 65535u, 0u, 0u) == ZC_RN_OK);
    assert(zc_rn_push_textured(&r, 30, 10, 16u, 16u, 0xFFFFFFFFu, 1u, 1u, 0u, 0u, 65535u, 65535u, 0u, 0u) == ZC_RN_OK);

    /* Break on texture_id -> Batch 1: tex=2, pipe=1, scissor=empty (1 instance) */
    assert(zc_rn_push_textured(&r, 50, 10, 16u, 16u, 0xFFFFFFFFu, 2u, 1u, 0u, 0u, 65535u, 65535u, 0u, 0u) == ZC_RN_OK);

    /* Break on pipeline_id -> Batch 2: tex=2, pipe=2, scissor=empty (1 instance) */
    assert(zc_rn_push_textured(&r, 70, 10, 16u, 16u, 0xFFFFFFFFu, 2u, 2u, 0u, 0u, 65535u, 65535u, 0u, 0u) == ZC_RN_OK);

    /* Break on scissor -> Batch 3: tex=2, pipe=2, scissor={0,0,500,500} (2 instances) */
    ZcRnRect sc1 = {0, 0, 500u, 500u};
    assert(zc_rn_push_scissor(&r, sc1) == ZC_RN_OK);
    assert(zc_rn_push_textured(&r, 90, 10, 16u, 16u, 0xFFFFFFFFu, 2u, 2u, 0u, 0u, 65535u, 65535u, 0u, 0u) == ZC_RN_OK);
    assert(zc_rn_push_textured(&r, 110, 10, 16u, 16u, 0xFFFFFFFFu, 2u, 2u, 0u, 0u, 65535u, 65535u, 0u, 0u) == ZC_RN_OK);

    /* Pop scissor -> Break back to scissor=empty -> Batch 4 (1 instance) */
    assert(zc_rn_pop_scissor(&r) == ZC_RN_OK);
    assert(zc_rn_push_textured(&r, 130, 10, 16u, 16u, 0xFFFFFFFFu, 2u, 2u, 0u, 0u, 65535u, 65535u, 0u, 0u) == ZC_RN_OK);

    assert(zc_rn_flush(&r) == ZC_RN_OK);
    assert(r.batch_count == 5u);
    assert(r.telemetry.emitted_instances == 7u);
    assert(r.telemetry.batches_emitted == 5u);
    assert(r.telemetry.batches_merged == 2u);

    assert(r.batches[0].first_instance == 0u && r.batches[0].instance_count == 2u);
    assert(r.batches[1].first_instance == 2u && r.batches[1].instance_count == 1u);
    assert(r.batches[2].first_instance == 3u && r.batches[2].instance_count == 1u);
    assert(r.batches[3].first_instance == 4u && r.batches[3].instance_count == 2u);
    assert(zc_rn_rect_equal(r.batches[3].scissor_rect, sc1));
    assert(r.batches[4].first_instance == 6u && r.batches[4].instance_count == 1u);
    assert(zc_rn_rect_is_empty(r.batches[4].scissor_rect));
}

static void test_scissor_and_damage_culling(void) {
    ZcRnInstance instances[32];
    ZcRnBatch batches[16];
    ZcRnRect scissors[4] = {0};
    ZcRnRenderer r;

    assert(zc_rn_init(&r, instances, 32u, batches, 16u, scissors, 4u) == ZC_RN_OK);
    ZcRnRect vp = {0, 0, 800u, 600u};
    assert(zc_rn_begin_frame(&r, vp) == ZC_RN_OK);

    /* Viewport culling when scissor stack empty. */
    assert(zc_rn_push_quad(&r, 800, 0, 20u, 20u, 0xFF0000FFu, 0u, 0u, 0u) == ZC_RN_OK); /* culled */
    assert(zc_rn_push_quad(&r, -25, 0, 20u, 20u, 0xFF0000FFu, 0u, 0u, 0u) == ZC_RN_OK); /* culled */
    assert(zc_rn_push_quad(&r, 790, 0, 20u, 20u, 0xFF0000FFu, 0u, 0u, 0u) == ZC_RN_OK); /* partial -> emitted */

    /* Scissor culling. */
    ZcRnRect sc = {100, 100, 100u, 100u};
    assert(zc_rn_push_scissor(&r, sc) == ZC_RN_OK);
    assert(zc_rn_push_quad(&r, 0, 0, 50u, 50u, 0x00FF00FFu, 0u, 0u, 0u) == ZC_RN_OK);    /* culled */
    assert(zc_rn_push_quad(&r, 90, 90, 20u, 20u, 0x00FF00FFu, 0u, 0u, 0u) == ZC_RN_OK);  /* partial -> emitted */

    /* Nested non-overlapping scissor -> empty, must cull everything and NOT widen. */
    ZcRnRect disjoint = {500, 500, 50u, 50u};
    assert(zc_rn_push_scissor(&r, disjoint) == ZC_RN_OK);
    ZcRnRect cur;
    assert(zc_rn_current_scissor(&r, &cur));
    assert(zc_rn_rect_is_empty(cur));
    assert(zc_rn_push_quad(&r, 120, 120, 10u, 10u, 0xFFFFFFFFu, 0u, 0u, 0u) == ZC_RN_OK); /* culled */
    assert(zc_rn_push_quad(&r, 510, 510, 10u, 10u, 0xFFFFFFFFu, 0u, 0u, 0u) == ZC_RN_OK); /* culled */
    assert(zc_rn_pop_scissor(&r) == ZC_RN_OK);
    assert(zc_rn_pop_scissor(&r) == ZC_RN_OK);

    /* Damage rect culling (Leif). */
    ZcRnRect dmg = {200, 200, 50u, 50u};
    assert(zc_rn_set_damage_rect(&r, dmg) == ZC_RN_OK);
    assert(zc_rn_push_quad(&r, 10, 10, 50u, 50u, 0x112233FFu, 0u, 0u, 0u) == ZC_RN_OK);   /* culled */
    assert(zc_rn_push_quad(&r, 240, 240, 20u, 20u, 0x112233FFu, 0u, 0u, 0u) == ZC_RN_OK); /* partial -> emitted */

    /* Empty damage rect culls everything. */
    assert(zc_rn_set_damage_rect(&r, zc_rn_rect_empty()) == ZC_RN_OK);
    assert(zc_rn_push_quad(&r, 210, 210, 10u, 10u, 0x112233FFu, 0u, 0u, 0u) == ZC_RN_OK); /* culled */
    zc_rn_clear_damage_rect(&r);
    assert(zc_rn_push_quad(&r, 210, 210, 10u, 10u, 0x112233FFu, 0u, 0u, 0u) == ZC_RN_OK); /* emitted */

    assert(r.telemetry.submitted_quads == 11u);
    assert(r.telemetry.emitted_instances == 4u);
    assert(r.telemetry.culled_quads == 7u);
}

static void check_atlas_packing_with_padding(uint32_t padding) {
    enum { N = 128 };
    ZcRnAtlasShelf shelves[128];
    ZcRnAtlas atlas;
    ZcRnAtlasRegion regions[N];

    assert(zc_rn_atlas_init(&atlas, 512u, 512u, padding, shelves, 128u) == ZC_RN_OK);

    /* Deterministic pseudo-random varying widths/heights (xorshift32). */
    uint32_t rng = 0x13579BDFu ^ padding;
    for (uint32_t i = 0u; i < N; ++i) {
        rng ^= rng << 13;
        rng ^= rng >> 17;
        rng ^= rng << 5;
        uint32_t w = 8u + (rng % 37u);
        uint32_t h = 8u + ((rng >> 8) % 33u);

        int rc = zc_rn_atlas_pack(&atlas, w, h, &regions[i]);
        assert(rc == ZC_RN_OK);

        /* Border padding & bounds check. */
        assert(regions[i].x >= padding);
        assert(regions[i].y >= padding);
        assert((uint64_t)regions[i].x + regions[i].w + padding <= atlas.width);
        assert((uint64_t)regions[i].y + regions[i].h + padding <= atlas.height);

        /* UV range & strict monotonicity check. */
        assert(regions[i].uv_u0 < regions[i].uv_u1);
        assert(regions[i].uv_v0 < regions[i].uv_v1);
        assert(regions[i].uv_u1 <= ZC_RN_UV_MAX);
        assert(regions[i].uv_v1 <= ZC_RN_UV_MAX);
    }

    assert(atlas.region_count == N);

    /* Exhaustive pairwise non-overlap check INCLUDING padding margin. */
    for (uint32_t i = 0u; i < N; ++i) {
        for (uint32_t j = i + 1u; j < N; ++j) {
            ZcRnRect a = {
                (int32_t)regions[i].x,
                (int32_t)regions[i].y,
                regions[i].w + padding,
                regions[i].h + padding
            };
            ZcRnRect b = {
                (int32_t)regions[j].x,
                (int32_t)regions[j].y,
                regions[j].w + padding,
                regions[j].h + padding
            };
            assert(!zc_rn_rect_intersect(a, b, NULL));
        }
    }

    /* Reset and verify immediate reuse. */
    zc_rn_atlas_reset(&atlas);
    assert(atlas.region_count == 0u && atlas.shelf_count == 0u && atlas.used_pixels == 0u);
    ZcRnAtlasRegion r0;
    assert(zc_rn_atlas_pack(&atlas, 16u, 16u, &r0) == ZC_RN_OK);
    assert(r0.x == padding && r0.y == padding);
}

static void test_errors_and_limits(void) {
    /* Invalid init arguments. */
    ZcRnInstance instances[2];
    ZcRnBatch batches[1];
    ZcRnRect scissors[1] = {0};
    ZcRnRenderer r;

    assert(zc_rn_init(NULL, instances, 2u, batches, 1u, scissors, 1u) == ZC_RN_ERR_INVALID_ARG);
    assert(zc_rn_init(&r, instances, 0u, batches, 1u, scissors, 1u) == ZC_RN_ERR_INVALID_ARG);
    assert(zc_rn_init(&r, instances, 2u, batches, 1u, NULL, 1u) == ZC_RN_ERR_INVALID_ARG);
    assert(zc_rn_init(&r, instances, 2u, batches, 1u, scissors, 1u) == ZC_RN_OK);

    ZcRnRect vp = {0, 0, 100u, 100u};
    assert(zc_rn_begin_frame(&r, vp) == ZC_RN_OK);

    /* Zero-dim quad rejected. */
    assert(zc_rn_push_quad(&r, 0, 0, 0u, 10u, 0xFFFFFFFFu, 0u, 0u, 0u) == ZC_RN_ERR_INVALID_ARG);
    assert(zc_rn_push_quad(&r, 0, 0, 10u, 0u, 0xFFFFFFFFu, 0u, 0u, 0u) == ZC_RN_ERR_INVALID_ARG);

    /* Scissor stack empty / full. */
    assert(zc_rn_pop_scissor(&r) == ZC_RN_ERR_STACK_EMPTY);
    assert(zc_rn_push_scissor(&r, vp) == ZC_RN_OK);
    assert(zc_rn_push_scissor(&r, vp) == ZC_RN_ERR_STACK_FULL);
    assert(zc_rn_pop_scissor(&r) == ZC_RN_OK);

    /* Batch full rejection without corrupting instance count. */
    assert(zc_rn_push_quad(&r, 0, 0, 10u, 10u, 0xFFFFFFFFu, 1u, 0u, 0u) == ZC_RN_OK);
    assert(zc_rn_push_quad(&r, 10, 0, 10u, 10u, 0xFFFFFFFFu, 2u, 0u, 0u) == ZC_RN_ERR_BATCH_FULL);
    assert(r.instance_count == 1u && r.batch_count == 1u);

    /* Queue full rejection. */
    assert(zc_rn_push_quad(&r, 10, 0, 10u, 10u, 0xFFFFFFFFu, 1u, 0u, 0u) == ZC_RN_OK);
    assert(zc_rn_push_quad(&r, 20, 0, 10u, 10u, 0xFFFFFFFFu, 1u, 0u, 0u) == ZC_RN_ERR_QUEUE_FULL);
    assert(r.instance_count == 2u && r.telemetry.submitted_quads == 2u);

    /* Atlas invalid args, overflow, and full rejections. */
    ZcRnAtlasShelf shelves[2];
    ZcRnAtlas atlas;
    ZcRnAtlasRegion reg;
    assert(zc_rn_atlas_init(&atlas, 0u, 64u, 1u, shelves, 2u) == ZC_RN_ERR_INVALID_ARG);
    assert(zc_rn_atlas_init(&atlas, 64u, 64u, 33u, shelves, 2u) == ZC_RN_ERR_INVALID_ARG);
    assert(zc_rn_atlas_init(&atlas, 64u, 64u, 1u, shelves, 2u) == ZC_RN_OK);

    assert(zc_rn_atlas_pack(&atlas, 0u, 10u, &reg) == ZC_RN_ERR_INVALID_ARG);
    assert(zc_rn_atlas_pack(&atlas, UINT32_MAX, 10u, &reg) == ZC_RN_ERR_OVERFLOW);
    assert(zc_rn_atlas_pack(&atlas, 10u, UINT32_MAX, &reg) == ZC_RN_ERR_OVERFLOW);
    assert(zc_rn_atlas_pack(&atlas, 63u, 10u, &reg) == ZC_RN_ERR_ATLAS_FULL); /* 63+2 > 64 */

    /* Fill both shelves (cap=2), third shelf height must fail ATLAS_FULL. */
    assert(zc_rn_atlas_pack(&atlas, 62u, 10u, &reg) == ZC_RN_OK);
    assert(zc_rn_atlas_pack(&atlas, 62u, 12u, &reg) == ZC_RN_OK);
    assert(zc_rn_atlas_pack(&atlas, 10u, 14u, &reg) == ZC_RN_ERR_ATLAS_FULL);
}

static void benchmark_10k_quads(void) {
    enum { QUADS = 10000, ITERS = 200 };
    static ZcRnInstance instances[QUADS];
    static ZcRnBatch batches[QUADS];
    static ZcRnRect scissors[16];
    ZcRnRenderer r;

    assert(zc_rn_init(&r, instances, QUADS, batches, QUADS, scissors, 16u) == ZC_RN_OK);
    ZcRnRect vp = {0, 0, 1920u, 1080u};

    /* Warmup. */
    for (int k = 0; k < 5; ++k) {
        assert(zc_rn_begin_frame(&r, vp) == ZC_RN_OK);
        for (uint32_t i = 0u; i < QUADS; ++i) {
            uint32_t tex = (i / 250u) & 3u; /* 40 runs of 250 quads */
            assert(zc_rn_push_textured(
                &r,
                (int32_t)((i * 7u) % 1900u),
                (int32_t)((i * 11u) % 1060u),
                12u, 12u,
                0xAABBCCFFu,
                tex, 1u,
                0u, 0u, 32768u, 32768u,
                16u, ZC_RN_FLAG_ROUNDED
            ) == ZC_RN_OK);
        }
        assert(zc_rn_flush(&r) == ZC_RN_OK);
    }

    uint64_t t0 = now_ns();
    for (int k = 0; k < ITERS; ++k) {
        assert(zc_rn_begin_frame(&r, vp) == ZC_RN_OK);
        for (uint32_t i = 0u; i < QUADS; ++i) {
            uint32_t tex = (i / 250u) & 3u; /* 40 runs of 250 quads */
            assert(zc_rn_push_textured(
                &r,
                (int32_t)((i * 7u) % 1900u),
                (int32_t)((i * 11u) % 1060u),
                12u, 12u,
                0xAABBCCFFu,
                tex, 1u,
                0u, 0u, 32768u, 32768u,
                16u, ZC_RN_FLAG_ROUNDED
            ) == ZC_RN_OK);
        }
        assert(zc_rn_flush(&r) == ZC_RN_OK);
    }
    uint64_t t1 = now_ns();

    uint64_t total_quads = (uint64_t)QUADS * (uint64_t)ITERS;
    uint64_t elapsed_ns = t1 - t0;
    uint64_t ns_per_quad_x100 = (elapsed_ns * 100ull) / total_quads;
    uint64_t merge_pct_x100 = (r.telemetry.batches_merged * 10000ull) / r.telemetry.submitted_quads;

    printf("BENCH 10k quads x %d iters: %llu.%02llu ns/quad | batches=%u | merged=%llu (%llu.%02llu%%)\n",
           ITERS,
           (unsigned long long)(ns_per_quad_x100 / 100ull),
           (unsigned long long)(ns_per_quad_x100 % 100ull),
           r.batch_count,
           (unsigned long long)r.telemetry.batches_merged,
           (unsigned long long)(merge_pct_x100 / 100ull),
           (unsigned long long)(merge_pct_x100 % 100ull));
}

int main(void) {
    test_instance_pack_roundtrip();
    test_rect_intersect_overflow_safety();
    test_adjacent_batch_merging();
    test_batch_breaks();
    test_scissor_and_damage_culling();
    check_atlas_packing_with_padding(1u);
    check_atlas_packing_with_padding(2u);
    test_errors_and_limits();
    benchmark_10k_quads();
    printf("PASS test_runara_2d: all assertions succeeded (0 warnings, 0 malloc, 32B ZcRnInstance)\n");
    return 0;
}
