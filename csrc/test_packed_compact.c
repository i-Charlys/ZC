/*
 * test_packed_compact.c - Standalone strict C11 verification for
 *                         zcvid_packed_compact.h (zero-malloc incremental compaction).
 */

#include <assert.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_packed_compact.h"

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

int main(void) {
    test_inline_workspace_lifecycle();
    test_external_workspace_large_capacity();
    printf("test_packed_compact: ALL PASSED (0 malloc, invariants verified)\n");
    return 0;
}
