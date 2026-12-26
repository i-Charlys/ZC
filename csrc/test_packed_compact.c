/*
 * test_packed_compact.c - Standalone strict C11 verification for
 *                         zc_packed_compact.h (zero-malloc incremental compaction).
 */

#include <assert.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zc_packed_compact.h"

static void test_inline_workspace_lifecycle(void) {
    static _Alignas(16) uint8_t arena[65536];
    static ZcPackBuffer b;

    ZcPackConfig cfg = zc_pack_default_config();
    cfg.capacity_bytes = (uint32_t)sizeof(arena);
    cfg.max_slots      = 128u;
    cfg.max_edges      = 256u;
    cfg.window_bytes   = 256u;

    /* NULL backing buffer must be rejected (zero hidden heap allocation). */
    assert(!zc_pack_init(&b, &cfg, NULL));

    assert(zc_pack_init(&b, &cfg, arena));
    assert(zc_pack_verify_invariants(&b));

    /* Insert a small DAG of variable-size records with inline relative edges. */
    ZcPackHandle handles[32];
    for (uint32_t i = 0u; i < 32u; ++i) {
        uint8_t payload[64];
        uint32_t plen = 8u + (i % 7u) * 8u;
        memset(payload, (int)(0xA0u + i), (size_t)plen);

        ZcPackHandle targets[2];
        uint32_t etags[2] = { 1u, 2u };
        uint16_t deg = 0u;
        if (i >= 1u) {
            targets[deg++] = handles[i - 1u];
        }
        if (i >= 3u) {
            targets[deg++] = handles[i - 3u];
        }
        handles[i] = zc_pack_insert(&b, (uint16_t)(100u + i), payload, plen,
                                    deg > 0u ? targets : NULL,
                                    deg > 0u ? etags : NULL,
                                    deg);
        assert(!zc_pack_handle_is_null(handles[i]));
        assert(zc_pack_verify_invariants(&b));
    }

    /* Delete every third record -> bounded local compaction + coalescing. */
    for (uint32_t i = 0u; i < 32u; i += 3u) {
        assert(zc_pack_delete(&b, handles[i]));
        assert(!zc_pack_is_alive(&b, handles[i]));
        assert(zc_pack_verify_invariants(&b));
    }

    /* Resize surviving records: shrink, grow in-place, and relocate. */
    for (uint32_t i = 0u; i < 32u; ++i) {
        if (!zc_pack_is_alive(&b, handles[i])) continue;
        uint8_t buf[160];
        uint32_t new_len = (i % 2u == 0u) ? 4u : 120u;
        memset(buf, (int)(0x30u + i), (size_t)new_len);
        assert(zc_pack_resize(&b, handles[i], buf, new_len));
        assert(zc_pack_verify_invariants(&b));

        uint8_t verify[160];
        uint32_t got_len = 0u;
        uint16_t got_tag = 0u;
        assert(zc_pack_read_payload(&b, handles[i], verify, (uint32_t)sizeof(verify),
                                    &got_len, &got_tag));
        assert(got_len == new_len);
        assert(got_tag == (uint16_t)(100u + i));
        assert(memcmp(verify, buf, (size_t)new_len) == 0);
    }

    /* Run bounded compaction steps and verify hard pause cap. */
    for (uint32_t step = 0u; step < 64u; ++step) {
        (void)zc_pack_compact_step(&b, cfg.window_bytes);
        assert(zc_pack_verify_invariants(&b));
    }

    /* Verify relative-offset edge traversal across surviving edges. */
    for (uint32_t i = 1u; i < 32u; ++i) {
        if (!zc_pack_is_alive(&b, handles[i])) continue;
        int32_t rel = 0;
        ZcPackHandle dst = zc_pack_follow_edge_rel(&b, handles[i], 0u, &rel);
        if (zc_pack_is_alive(&b, handles[i - 1u])) {
            assert(zc_pack_handle_eq(dst, handles[i - 1u]));
        } else {
            assert(zc_pack_handle_is_null(dst));
        }
    }

    ZcPackStats st = zc_pack_stats(&b);
    assert(st.max_compact_step_bytes <= (uint64_t)cfg.window_bytes);
    assert(st.live_bytes + st.hole_bytes == st.used_bytes);

    /* Delete remaining records and confirm full hole evaporation to 0 bytes. */
    for (uint32_t i = 0u; i < 32u; ++i) {
        if (zc_pack_is_alive(&b, handles[i])) {
            assert(zc_pack_delete(&b, handles[i]));
            assert(zc_pack_verify_invariants(&b));
        }
    }
    st = zc_pack_stats(&b);
    assert(st.active_records == 0u);
    assert(st.used_bytes == 0u);
    assert(st.active_holes == 0u);

    zc_pack_destroy(&b);
}

static void test_external_workspace_large_capacity(void) {
    static _Alignas(16) uint8_t arena[131072];
    static _Alignas(16) uint8_t meta_ws[262144];
    static ZcPackBuffer b;

    ZcPackConfig cfg = zc_pack_default_config();
    cfg.capacity_bytes = (uint32_t)sizeof(arena);
    cfg.max_slots      = 1500u; /* > ZC_PACK_INLINE_MAX_SLOTS */
    cfg.max_edges      = 2048u;
    cfg.window_bytes   = 512u;

    size_t need = zc_pack_workspace_bytes(&cfg);
    assert(need > 0u && need <= sizeof(meta_ws));

    /* Without external workspace, > inline cap must cleanly fail. */
    assert(!zc_pack_init(&b, &cfg, arena));
    /* Undersized external workspace must cleanly fail. */
    assert(!zc_pack_init_with_workspace(&b, &cfg, arena, meta_ws, need - 32u));
    /* Properly sized external workspace succeeds with zero heap. */
    assert(zc_pack_init_with_workspace(&b, &cfg, arena, meta_ws, sizeof(meta_ws)));
    assert(b.uses_external_workspace);
    assert(zc_pack_verify_invariants(&b));

    ZcPackHandle prev = zc_pack_handle_null();
    for (uint32_t i = 0u; i < 1200u; ++i) {
        uint64_t val = (uint64_t)i * 7ULL + 13ULL;
        ZcPackHandle h = zc_pack_insert(&b, 1u, &val, (uint32_t)sizeof(val),
                                        zc_pack_handle_is_null(prev) ? NULL : &prev,
                                        NULL,
                                        zc_pack_handle_is_null(prev) ? 0u : 1u);
        assert(!zc_pack_handle_is_null(h));
        prev = h;
    }
    assert(zc_pack_verify_invariants(&b));
    assert(zc_pack_stats(&b).active_records == 1200u);

    zc_pack_destroy(&b);
}

static void test_lazy_init_poisoned_backing(void) {
#if UINTPTR_MAX == UINT64_MAX
    /* Confirm zero struct growth (high-water marks fit inside existing padding holes). */
    _Static_assert(sizeof(ZcPackBuffer) == 57552u, "ZcPackBuffer size must remain 57552 B");
    _Static_assert(offsetof(ZcPackBuffer, inline_slots) == 192u,
                   "ZcPackBuffer inline_slots offset must remain 192 B");
#endif

    static _Alignas(16) uint8_t arena[65536];
    static ZcPackBuffer b;

    memset(arena, 0xA5, sizeof(arena));
    memset(&b, 0xA5, sizeof(b));

    ZcPackConfig cfg = zc_pack_default_config();
    cfg.capacity_bytes = (uint32_t)sizeof(arena);
    cfg.max_slots      = 256u;
    cfg.max_edges      = 512u;
    cfg.window_bytes   = 256u;

    assert(zc_pack_init(&b, &cfg, arena));
    assert(b.slots_inited == 0u && b.revs_inited == 0u);
    /* Untouched inline workspace & arena bytes must retain 0xA5 poison (proves 0 eager memset). */
    {
        uint8_t slot_byte = 0u;
        memcpy(&slot_byte, &b.inline_slots[100], 1u);
        assert(slot_byte == 0xA5u);
        assert(arena[4096] == 0xA5u);
        assert(arena[sizeof(arena) - 1u] == 0xA5u);
    }
    assert(zc_pack_verify_invariants(&b));

    ZcPackHandle h0 = { 0u };
    ZcPackHandle h500 = { 500u };
    assert(!zc_pack_is_alive(&b, h0));
    assert(!zc_pack_is_alive(&b, h500));
    assert(!zc_pack_delete(&b, h0));
    assert(!zc_pack_resize(&b, h0, NULL, 16u));

    /* Insert 16 records with edges on poisoned backing buffer. */
    ZcPackHandle hs[16];
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint8_t p[13];
        memset(p, (int)(0x10u + i), sizeof(p));
        ZcPackHandle tgt = (i > 0u) ? hs[i - 1u] : zc_pack_handle_null();
        hs[i] = zc_pack_insert(&b, (uint16_t)(i + 1u), p, (uint32_t)sizeof(p),
                               (i > 0u) ? &tgt : NULL, NULL, (i > 0u) ? 1u : 0u);
        assert(!zc_pack_handle_is_null(hs[i]));
        assert(zc_pack_verify_invariants(&b));
    }
    assert(b.slots_inited == 16u && b.revs_inited == 15u);
    assert(arena[sizeof(arena) - 1u] == 0xA5u);

    /* Case 2a: grow tail record hs[15] with NULL payload (zero-extend) and non-NULL payload. */
    assert(zc_pack_resize(&b, hs[15], NULL, 37u));
    assert(zc_pack_verify_invariants(&b));
    {
        uint8_t out[64];
        uint32_t got_len = 0u;
        assert(zc_pack_read_payload(&b, hs[15], out, (uint32_t)sizeof(out), &got_len, NULL));
        assert(got_len == 37u);
        for (uint32_t k = 0u; k < 13u; ++k) assert(out[k] == (uint8_t)(0x10u + 15u));
        for (uint32_t k = 13u; k < 37u; ++k) assert(out[k] == 0u);
    }

    /* Delete alternating records -> holes, then exercise Case 1 (shrink), 2b (right hole),
     * 2c (left hole), 2d (relocate) and free-list slot reuse + bump expansion. */
    for (uint32_t i = 1u; i < 15u; i += 2u) {
        assert(zc_pack_delete(&b, hs[i]));
        assert(zc_pack_verify_invariants(&b));
    }
    assert(zc_pack_resize(&b, hs[0], NULL, 5u));
    assert(zc_pack_verify_invariants(&b));
    {
        uint8_t grow_buf[73];
        memset(grow_buf, 0x5Au, sizeof(grow_buf));
        assert(zc_pack_resize(&b, hs[2], grow_buf, 73u));
        assert(zc_pack_verify_invariants(&b));
        assert(zc_pack_resize(&b, hs[4], NULL, 91u));
        assert(zc_pack_verify_invariants(&b));
        assert(zc_pack_resize(&b, hs[6], grow_buf, 61u));
        assert(zc_pack_verify_invariants(&b));
    }
    for (uint32_t s = 0u; s < 16u; ++s) {
        (void)zc_pack_compact_step(&b, cfg.window_bytes);
        assert(zc_pack_verify_invariants(&b));
    }
    /* Re-insert 10 records: 7 reuse free list, 3 expand slots_inited from 16 -> 19. */
    for (uint32_t r = 0u; r < 10u; ++r) {
        uint64_t val = UINT64_C(0xBEEF0000) + r;
        ZcPackHandle nh = zc_pack_insert(&b, 77u, &val, (uint32_t)sizeof(val), NULL, NULL, 0u);
        assert(!zc_pack_handle_is_null(nh));
        assert(zc_pack_verify_invariants(&b));
    }
    assert(b.slots_inited == 19u);

    /* Teardown must zero header only (untouched inline_slots[100] stays 0xA5). */
    zc_pack_destroy(&b);
    {
        uint8_t slot_byte = 0u;
        memcpy(&slot_byte, &b.inline_slots[100], 1u);
        assert(slot_byte == 0xA5u);
    }
    assert(!zc_pack_is_alive(&b, hs[0]));
    assert(!zc_pack_delete(&b, hs[0]));
    assert(zc_pack_handle_is_null(zc_pack_insert(&b, 1u, NULL, 0u, NULL, NULL, 0u)));

    /* Also verify lazy-init on poisoned external workspace. */
    static _Alignas(16) uint8_t ext_ws[131072];
    memset(ext_ws, 0xA5, sizeof(ext_ws));
    memset(arena, 0xA5, sizeof(arena));
    cfg.max_slots = 512u;
    cfg.max_edges = 512u;
    assert(zc_pack_init_with_workspace(&b, &cfg, arena, ext_ws, sizeof(ext_ws)));
    assert(ext_ws[sizeof(ext_ws) - 1u] == 0xA5u);
    assert(arena[sizeof(arena) - 1u] == 0xA5u);
    assert(zc_pack_verify_invariants(&b));
    {
        uint32_t payload = 0x12345678u;
        ZcPackHandle eh = zc_pack_insert(&b, 9u, &payload, (uint32_t)sizeof(payload), NULL, NULL, 0u);
        assert(!zc_pack_handle_is_null(eh));
        assert(zc_pack_verify_invariants(&b));
    }
    assert(ext_ws[sizeof(ext_ws) - 1u] == 0xA5u);
    zc_pack_destroy(&b);
}

int main(void) {
    test_inline_workspace_lifecycle();
    test_external_workspace_large_capacity();
    test_lazy_init_poisoned_backing();
    printf("test_packed_compact: ALL PASSED (0 malloc, lazy-init & invariants verified)\n");
    return 0;
}
