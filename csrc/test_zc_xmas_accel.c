#include <assert.h>
#include <stdio.h>
#include <string.h>

#include "zc_xmas_accel.h"

static uint32_t g_lookup_calls = 0u;

static uint32_t fake_lookup_version(const void *cfg) {
    const uint32_t *v = (const uint32_t *)cfg;
    g_lookup_calls += 1u;
    return *v;
}

static uint32_t fast_item_transform(uint32_t item, uint32_t version) {
    return (item * 1664525u + version) ^ (item >> 3u);
}

static void test_nvfp4_mla(void) {
    static ZcNvfp4MlaToken tok;
    float latent[512];
    float rope[64];
    float q_lat[512];
    float q_rope[64];
    float ref_dot = 0.0f;

    assert(sizeof(ZcNvfp4MlaToken) == 352u);
    for (uint32_t i = 0u; i < 512u; ++i) {
        float v = ((float)((int)(i % 13u) - 6)) * 0.5f;
        latent[i] = v;
        q_lat[i] = (i & 1u) ? 0.25f : -0.125f;
        ref_dot += v * q_lat[i];
    }
    for (uint32_t i = 0u; i < 64u; ++i) {
        float v = ((float)((int)(i % 9u) - 4)) * 0.25f;
        rope[i] = v;
        q_rope[i] = 0.5f;
        ref_dot += v * q_rope[i];
    }
    zc_nvfp4_mla_pack_token(&tok, latent, rope);
    float got_dot = zc_nvfp4_mla_dot_f32(&tok, q_lat, q_rope);
    float err = zc_xa_fabsf(got_dot - ref_dot);
    /* Quantized E2M1 + E4M3 should stay tightly bounded on exact representable inputs */
    assert(err < 2.0f);
    printf("[PASS] test_nvfp4_mla (sizeof=%u, ref=%.4f, got=%.4f, err=%.4f)\n",
           (unsigned)sizeof(ZcNvfp4MlaToken), (double)ref_dot, (double)got_dot, (double)err);
}

static void test_bgv_mux_4096(void) {
    static uint32_t flags[4096];
    static uint32_t L[4096];
    static uint32_t R[4096];
    static uint32_t out[4096];

    for (uint32_t i = 0u; i < 4096u; ++i) {
        flags[i] = i & 1u;
        L[i] = (i * 17u + 7u) % ZC_BGV_MOD_65537;
        R[i] = (i * 31u + 42u) % ZC_BGV_MOD_65537;
    }
    flags[0] = 1u; L[0] = 7u; R[0] = 42u;
    flags[1] = 0u; L[1] = 7u; R[1] = 42u;
    flags[2] = 1u; L[2] = 0u; R[2] = 65536u;
    flags[3] = 0u; L[3] = 65536u; R[3] = 0u;

    zc_bgv_mux_batch_mod65537(out, flags, L, R, 4096u);
    for (uint32_t i = 0u; i < 4096u; ++i) {
        uint64_t b = (uint64_t)(flags[i] & 1u);
        uint32_t ref = (uint32_t)((b * (uint64_t)L[i] + (1u - b) * (uint64_t)R[i]) % (uint64_t)ZC_BGV_MOD_65537);
        assert(out[i] == ref);
    }
    printf("[PASS] test_bgv_mux_4096 (4096/4096 exact mod 65537)\n");
}

static void test_bitplane4(void) {
    enum { ROWS = 8u, COLS = 130u, WPR = 3u };
    static int8_t weights[ROWS * COLS];
    static int32_t x[COLS];
    static uint64_t p0[ROWS * WPR], p1[ROWS * WPR], p2[ROWS * WPR], p3[ROWS * WPR];
    uint64_t *bufs[4] = { p0, p1, p2, p3 };
    int64_t y_exact[ROWS];
    int64_t y_draft[ROWS];

    for (uint32_t r = 0u; r < ROWS; ++r) {
        for (uint32_t c = 0u; c < COLS; ++c) {
            weights[r * COLS + c] = (int8_t)(((int)((r * 19u + c * 7u) % 16u)) - 8);
        }
    }
    for (uint32_t c = 0u; c < COLS; ++c) {
        x[c] = (int32_t)((int)(c % 11u) - 5);
    }
    ZcBitPlane4Matrix mat;
    assert(zc_bitplane4_pack(&mat, weights, ROWS, COLS, bufs, ROWS * WPR) == 0);
    zc_bitplane4_gemv_exact(&mat, x, y_exact);
    zc_bitplane4_gemv_msb2_draft(&mat, x, y_draft);

    int64_t dot_agree = 0;
    for (uint32_t r = 0u; r < ROWS; ++r) {
        int64_t ref = 0;
        for (uint32_t c = 0u; c < COLS; ++c) {
            ref += (int64_t)weights[r * COLS + c] * (int64_t)x[c];
        }
        assert(y_exact[r] == ref);
        dot_agree += (y_exact[r] * y_draft[r] >= 0) ? 1 : 0;
    }
    assert(dot_agree >= (ROWS / 2));
    printf("[PASS] test_bitplane4 (exact=%u/%u rows, msb2 sign-agree=%lld/%u)\n",
           (unsigned)ROWS, (unsigned)ROWS, (long long)dot_agree, (unsigned)ROWS);
}

static void test_bitmask_template_cache(void) {
    ZcBitmaskTemplateCache cache;
    zc_bitmask_cache_init(&cache);
    uint32_t masked[3] = { 1u, 33u, 127u };
    uint32_t row_miss[8];
    uint32_t row_hit[8];

    assert(zc_bitmask_fill_row(&cache, row_miss, 8u, masked, 3u) == 0);
    assert(zc_bitmask_fill_row(&cache, row_hit, 8u, masked, 3u) == 1);
    assert(memcmp(row_miss, row_hit, sizeof(row_miss)) == 0);
    assert(cache.hits == 1u && cache.misses == 1u);
    assert((row_hit[0] & (1u << 1u)) == 0u);
    assert((row_hit[1] & (1u << 1u)) == 0u);
    assert((row_hit[3] & (1u << 31u)) == 0u);
    assert(row_hit[2] == 0xFFFFFFFFu);
    printf("[PASS] test_bitmask_template_cache (hits=%llu, misses=%llu)\n",
           (unsigned long long)cache.hits, (unsigned long long)cache.misses);
}

static void test_hoisted_batch_dispatch(void) {
    uint32_t cfg_ver = 1013904223u;
    uint32_t inp[64];
    uint32_t out[64];
    for (uint32_t i = 0u; i < 64u; ++i) {
        inp[i] = i * 3u + 1u;
    }
    g_lookup_calls = 0u;
    ZcHoistedBatchCtx ctx = zc_hoisted_batch_prepare(fake_lookup_version, &cfg_ver, fast_item_transform);
    zc_hoisted_batch_run(&ctx, inp, out, 64u);
    assert(g_lookup_calls == 1u); /* hoisted out of 64-item loop */
    for (uint32_t i = 0u; i < 64u; ++i) {
        assert(out[i] == fast_item_transform(inp[i], cfg_ver));
    }
    printf("[PASS] test_hoisted_batch_dispatch (lookup_calls=%u for 64 items)\n", (unsigned)g_lookup_calls);
}

int main(void) {
    test_nvfp4_mla();
    test_bgv_mux_4096();
    test_bitplane4();
    test_bitmask_template_cache();
    test_hoisted_batch_dispatch();
    printf("[ALL PASS] test_zc_xmas_accel.c (5/5)\n");
    return 0;
}
