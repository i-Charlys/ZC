/*
 * test_vmem.c - Comprehensive C11 Tests & Honest Zero-Copy MMU Benchmark
 *               for ZC 4.0 (csrc/zc_vmem.h)
 *
 * Strictly ISO C11:
 *   - ZERO dynamic C heap calls (never includes <stdlib.h>)
 *   - ZERO floating-point types or arithmetic
 *   - Compiles cleanly under:
 *       * -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *       * -std=c11 -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all
 */

#include "zc_vmem.h"

#include <inttypes.h>
#include <stdio.h>
#include <time.h>

#define ZC_TEST_ASSERT(cond, msg)                                                 \
    do {                                                                          \
        if (!(cond)) {                                                            \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));     \
            return 1;                                                             \
        }                                                                         \
    } while (0)

static uint64_t now_ns(void) {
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

/* =========================================================================
 * Test 1: ZcVmemRegion + ZcVmemVec Address Stability (8 B -> 16 MiB) + Decommit
 * ========================================================================= */
static int test_vmem_region_and_address_stability(void) {
    ZcVmemVec v;
    const size_t reserve_256m = (size_t)256u * 1024u * 1024u;
    const size_t gran_64k     = (size_t)64u * 1024u;

    ZC_TEST_ASSERT(zc_vvec_init(&v, reserve_256m, gran_64k) == ZC_VMEM_OK,
                   "zc_vvec_init 256 MiB failed");
    ZC_TEST_ASSERT(v.region.base != NULL, "base must be non-NULL");
    ZC_TEST_ASSERT(v.region.committed_bytes == 0u, "initial committed_bytes must be 0");
    ZC_TEST_ASSERT(v.region.commit_calls == 0u, "initial commit_calls must be 0");
    ZC_TEST_ASSERT(v.region.page_size >= 4096u, "page_size >= 4096");
    ZC_TEST_ASSERT(v.region.reserved_bytes >= reserve_256m, "reserved_bytes >= 256 MiB");
    ZC_TEST_ASSERT((v.region.reserved_bytes % v.region.page_size) == 0u,
                   "reserved_bytes page-aligned");

    /* Push 1st u64 and record exact virtual addresses of element 0 and element 42 */
    const uint64_t seed0 = UINT64_C(0xCAFEBABE00000000);
    ZC_TEST_ASSERT(zc_vvec_push_u64(&v, seed0) == ZC_VMEM_OK, "push 0 failed");

    uint8_t *p0  = zc_vvec_data(&v);
    uint8_t *p42 = p0 + (size_t)42u * sizeof(uint64_t);
    ZC_TEST_ASSERT(p0 != NULL, "p0 non-NULL");
    ZC_TEST_ASSERT(v.region.commit_calls == 1u, "first push triggers exactly 1 commit");

    /* Push up to 1,000,000 u64s (8,000,000 bytes) */
    const size_t N1 = 1000000u;
    for (size_t i = 1u; i < N1; ++i) {
        uint64_t val = seed0 ^ (uint64_t)i * UINT64_C(0x9E3779B97F4A7C15);
        ZC_TEST_ASSERT(zc_vvec_push_u64(&v, val) == ZC_VMEM_OK, "push u64 failed");
    }

    ZC_TEST_ASSERT(zc_vvec_len_u64(&v) == N1, "len_u64 == 1,000,000");
    ZC_TEST_ASSERT(zc_vvec_data(&v) == p0, "p0 virtual address MUST NOT MOVE after 1M pushes");
    ZC_TEST_ASSERT(zc_vvec_data(&v) + (size_t)42u * sizeof(uint64_t) == p42,
                   "p42 virtual address MUST NOT MOVE after 1M pushes");

    /* Verify direct reads via original p0 and p42 (via memcpy, strict-aliasing safe) */
    uint64_t v0_direct = 0u, v42_direct = 0u;
    memcpy(&v0_direct, p0, sizeof(uint64_t));
    memcpy(&v42_direct, p42, sizeof(uint64_t));
    ZC_TEST_ASSERT(v0_direct == seed0, "p0 value bit-exact");
    ZC_TEST_ASSERT(v42_direct == (seed0 ^ UINT64_C(42) * UINT64_C(0x9E3779B97F4A7C15)),
                   "p42 value bit-exact");

    /* Verify all 1,000,000 values bit-exact */
    for (size_t i = 0u; i < N1; ++i) {
        uint64_t expected = (i == 0u) ? seed0
                                      : (seed0 ^ (uint64_t)i * UINT64_C(0x9E3779B97F4A7C15));
        ZC_TEST_ASSERT(zc_vvec_at_u64(&v, i) == expected, "1M value mismatch");
    }

    /* Continue growing to 16 MiB (2,097,152 u64s) and re-assert exact address stability */
    const size_t N16M = (size_t)2097152u;
    for (size_t i = N1; i < N16M; ++i) {
        uint64_t val = seed0 ^ (uint64_t)i * UINT64_C(0x9E3779B97F4A7C15);
        ZC_TEST_ASSERT(zc_vvec_push_u64(&v, val) == ZC_VMEM_OK, "push up to 16 MiB failed");
    }
    ZC_TEST_ASSERT(zc_vvec_data(&v) == p0, "p0 unchanged after growing 8 B -> 16 MiB");
    ZC_TEST_ASSERT(v.region.committed_bytes >= N16M * sizeof(uint64_t), "committed >= 16 MiB");

    /* Test zc_vmem_decommit: shrink physical backing to 64 KiB while keeping 256 MiB reservation! */
    const size_t keep_bytes = (size_t)65536u;
    size_t committed_before_decommit = v.region.committed_bytes;
    ZC_TEST_ASSERT(zc_vmem_decommit(&v.region, keep_bytes) == ZC_VMEM_OK,
                   "zc_vmem_decommit failed");
    ZC_TEST_ASSERT(v.region.base == p0, "decommit preserves virtual base address");
    ZC_TEST_ASSERT(v.region.reserved_bytes >= reserve_256m, "decommit preserves reservation");
    ZC_TEST_ASSERT(v.region.committed_bytes < committed_before_decommit,
                   "decommit reduces committed_bytes");
    ZC_TEST_ASSERT(v.region.committed_bytes >= keep_bytes,
                   "decommit keeps at least keep_bytes");
    ZC_TEST_ASSERT((v.region.committed_bytes % v.region.page_size) == 0u,
                   "decommitted watermark page-aligned");
    ZC_TEST_ASSERT(v.region.decommit_calls == 1u, "decommit_calls == 1");
    v.len_bytes = keep_bytes;

    /* Prefix [0, 8192) u64s must remain 100% bit-exact at p0 & p42 */
    for (size_t i = 0u; i < keep_bytes / sizeof(uint64_t); ++i) {
        uint64_t expected = (i == 0u) ? seed0
                                      : (seed0 ^ (uint64_t)i * UINT64_C(0x9E3779B97F4A7C15));
        ZC_TEST_ASSERT(zc_vvec_at_u64(&v, i) == expected, "prefix after decommit corrupted");
    }

    /* Re-commit cleanly after decommit without moving p0 */
    for (size_t i = keep_bytes / sizeof(uint64_t); i < 100000u; ++i) {
        ZC_TEST_ASSERT(zc_vvec_push_u64(&v, (uint64_t)i + UINT64_C(777)) == ZC_VMEM_OK,
                       "re-commit push failed");
    }
    ZC_TEST_ASSERT(zc_vvec_data(&v) == p0, "p0 still unchanged after decommit + re-commit");
    ZC_TEST_ASSERT(zc_vvec_at_u64(&v, 99999u) == UINT64_C(100776), "re-committed value exact");

    /* O(1) reset & reuse without extra commits */
    uint64_t commits_before_reset = v.region.commit_calls;
    zc_vvec_reset(&v);
    ZC_TEST_ASSERT(zc_vvec_len_bytes(&v) == 0u, "reset len == 0");
    ZC_TEST_ASSERT(zc_vvec_push_u64(&v, UINT64_C(123456789)) == ZC_VMEM_OK, "post-reset push");
    ZC_TEST_ASSERT(v.region.commit_calls == commits_before_reset, "reset reuse does 0 commits");

    /* ZcVmemText test */
    ZcVmemText txt;
    ZC_TEST_ASSERT(zc_vvec_init(&txt, (size_t)4u * 1024u * 1024u, 0u) == ZC_VMEM_OK,
                   "txt init failed");
    ZC_TEST_ASSERT(zc_vvec_append_str(&txt, "ZC4.0-") == ZC_VMEM_OK, "append_str 1");
    ZC_TEST_ASSERT(zc_vvec_append_str(&txt, "MMU-ZeroCopy") == ZC_VMEM_OK, "append_str 2");
    ZC_TEST_ASSERT(zc_vvec_len_bytes(&txt) == 18u, "txt len == 18");
    ZC_TEST_ASSERT(memcmp(zc_vvec_data(&txt), "ZC4.0-MMU-ZeroCopy", 18u) == 0, "txt exact");
    ZC_TEST_ASSERT(zc_vvec_destroy(&txt) == ZC_VMEM_OK, "txt destroy");

    /* Idempotent destroy */
    ZC_TEST_ASSERT(zc_vvec_destroy(&v) == ZC_VMEM_OK, "v destroy 1");
    ZC_TEST_ASSERT(zc_vvec_destroy(&v) == ZC_VMEM_OK, "v destroy 2 (idempotent)");

    printf("  [PASS] test_vmem_region_and_address_stability "
           "(OS page=%zu B, 256 MiB reserve, 8 B->16 MiB 0-move, decommit+recommit OK)\n",
           zc_vmem_os_page_size());
    return 0;
}

/* =========================================================================
 * Test 2: ZcFlatTape (10,000+ Node Pointerless Succinct Tree + Popcount Rank)
 * ========================================================================= */
static int test_flat_tape_succinct(void) {
    ZcFlatTape tape;
    ZC_TEST_ASSERT(zc_tape_init(&tape, 65536u, (size_t)4u * 1024u * 1024u, (size_t)65536u) ==
                       ZC_VMEM_OK,
                   "zc_tape_init failed");

    /*
     * Build a nested 10,002-node tree:
     *   root OBJECT_OPEN (1)
     *     500 items, each 20 nodes:
     *       item OBJECT_OPEN (1)
     *         key "rec_XXX" (1), i64 id (1)
     *         inner ARRAY_OPEN (1)
     *           5 i64 values (5)
     *           nested OBJECT_OPEN (1)
     *             "tag" (1), "val_XXX" (1), i64 score (1)
     *             deep ARRAY_OPEN (1)
     *               3 i64 values (3)
     *             deep ARRAY_CLOSE (1)
     *           nested OBJECT_CLOSE (1)
     *         inner ARRAY_CLOSE (1)
     *       item OBJECT_CLOSE (1)
     *   root OBJECT_CLOSE (1)
     * Total = 2 + 500 * 21 = 10,502 nodes! 0 pointers per node!
     */
    const uint32_t NUM_ITEMS = 500u;
    uint32_t item_open_idx[500];
    uint32_t item_close_idx[500];
    uint32_t str_node_idx[500];

    uint32_t root_open = 0u, root_close = 0u;
    ZC_TEST_ASSERT(zc_tape_begin_container(&tape, ZC_TAPE_OBJECT_OPEN, &root_open) == ZC_VMEM_OK,
                   "root open");
    ZC_TEST_ASSERT(root_open == 0u, "root_open == 0");

    for (uint32_t k = 0u; k < NUM_ITEMS; ++k) {
        char buf[32];
        int blen = snprintf(buf, sizeof(buf), "rec_%04" PRIu32, k);
        ZC_TEST_ASSERT(blen > 0, "snprintf rec");

        uint32_t obj_open = 0u, arr_open = 0u, nest_open = 0u, deep_open = 0u;
        uint32_t tmp_idx = 0u;

        ZC_TEST_ASSERT(zc_tape_begin_container(&tape, ZC_TAPE_OBJECT_OPEN, &obj_open) == ZC_VMEM_OK,
                       "item open");
        item_open_idx[k] = obj_open;

        ZC_TEST_ASSERT(zc_tape_push_str(&tape, buf, (size_t)blen, &str_node_idx[k]) == ZC_VMEM_OK,
                       "push rec str");
        ZC_TEST_ASSERT(zc_tape_push_i64(&tape, (int64_t)k * 100 - 5000, &tmp_idx) == ZC_VMEM_OK,
                       "push id i64");

        ZC_TEST_ASSERT(zc_tape_begin_container(&tape, ZC_TAPE_ARRAY_OPEN, &arr_open) == ZC_VMEM_OK,
                       "arr open");
        for (uint32_t j = 0u; j < 5u; ++j) {
            ZC_TEST_ASSERT(zc_tape_push_i64(&tape, (int64_t)(k * 10u + j), &tmp_idx) == ZC_VMEM_OK,
                           "push arr elem");
        }

        ZC_TEST_ASSERT(zc_tape_begin_container(&tape, ZC_TAPE_OBJECT_OPEN, &nest_open) ==
                           ZC_VMEM_OK,
                       "nest open");
        ZC_TEST_ASSERT(zc_tape_push_str(&tape, "tag", 3u, &tmp_idx) == ZC_VMEM_OK, "push tag");
        ZC_TEST_ASSERT(zc_tape_push_str(&tape, buf, (size_t)blen, &tmp_idx) == ZC_VMEM_OK,
                       "push val str");
        ZC_TEST_ASSERT(zc_tape_push_i64(&tape, (int64_t)k * 7, &tmp_idx) == ZC_VMEM_OK,
                       "push score");

        ZC_TEST_ASSERT(zc_tape_begin_container(&tape, ZC_TAPE_ARRAY_OPEN, &deep_open) == ZC_VMEM_OK,
                       "deep open");
        for (uint32_t d = 0u; d < 3u; ++d) {
            ZC_TEST_ASSERT(zc_tape_push_i64(&tape, (int64_t)d, &tmp_idx) == ZC_VMEM_OK,
                           "push deep elem");
        }
        ZC_TEST_ASSERT(zc_tape_end_container(&tape, deep_open, &tmp_idx) == ZC_VMEM_OK,
                       "deep close");
        ZC_TEST_ASSERT(zc_tape_end_container(&tape, nest_open, &tmp_idx) == ZC_VMEM_OK,
                       "nest close");
        ZC_TEST_ASSERT(zc_tape_end_container(&tape, arr_open, &tmp_idx) == ZC_VMEM_OK,
                       "arr close");
        ZC_TEST_ASSERT(zc_tape_end_container(&tape, obj_open, &item_close_idx[k]) == ZC_VMEM_OK,
                       "item close");
    }

    ZC_TEST_ASSERT(zc_tape_end_container(&tape, root_open, &root_close) == ZC_VMEM_OK,
                   "root close");
    ZC_TEST_ASSERT(tape.node_count == 10502u, "tape.node_count == 10,502");
    ZC_TEST_ASSERT(root_close == 10501u, "root_close == 10,501");

    /* O(1) root subtree skip: jumps over all 10,002 nodes in 1 step! */
    ZC_TEST_ASSERT(zc_tape_skip_subtree(&tape, 0u) == tape.node_count,
                   "root O(1) skip == node_count");

    /* Walk top-level children using O(1) subtree skip: must take exactly 500 steps */
    uint32_t cur = 1u;
    uint32_t visited = 0u;
    while (cur < root_close) {
        ZC_TEST_ASSERT(visited < NUM_ITEMS, "visited within NUM_ITEMS");
        ZC_TEST_ASSERT(cur == item_open_idx[visited], "child index matches item_open_idx");
        uint32_t next = zc_tape_skip_subtree(&tape, cur);
        ZC_TEST_ASSERT(next == item_close_idx[visited] + 1u, "O(1) skip == close_idx + 1");
        ZC_TEST_ASSERT(next > cur && next <= tape.node_count, "skip progress & bounds");
        cur = next;
        visited += 1u;
    }
    ZC_TEST_ASSERT(visited == NUM_ITEMS, "visited all 500 top-level subtrees in O(1) each");
    ZC_TEST_ASSERT(cur == root_close, "landed exactly on root_close");

    /* Verify hardware popcount prefix rank exhaustively for EVERY index 0..node_count */
    uint32_t naive_opens = 0u;
    for (uint32_t i = 0u; i <= tape.node_count; ++i) {
        uint32_t fast_rank = zc_tape_count_containers_prefix(&tape, i);
        ZC_TEST_ASSERT(fast_rank == naive_opens, "popcount prefix rank mismatch");
        if (i < tape.node_count) {
            ZcTapeNode n;
            ZC_TEST_ASSERT(zc_tape_get_node(&tape, i, &n) == ZC_VMEM_OK, "get_node");
            if (zc_tape_is_open_kind(n.kind)) {
                naive_opens += 1u;
            }
        }
    }
    /* Expected containers: 1 root + 500 * 4 = 2001 */
    ZC_TEST_ASSERT(naive_opens == 2001u, "total containers == 2001");

    /* Verify string pool reads */
    for (uint32_t k = 0u; k < NUM_ITEMS; ++k) {
        char expected[32];
        int elen = snprintf(expected, sizeof(expected), "rec_%04" PRIu32, k);
        const uint8_t *sptr = NULL;
        uint32_t slen = 0u;
        ZC_TEST_ASSERT(zc_tape_get_str(&tape, str_node_idx[k], &sptr, &slen) == ZC_VMEM_OK,
                       "get_str");
        ZC_TEST_ASSERT(slen == (uint32_t)elen, "str len exact");
        ZC_TEST_ASSERT(memcmp(sptr, expected, (size_t)slen) == 0, "str bytes exact");
    }

    ZC_TEST_ASSERT(zc_tape_destroy(&tape) == ZC_VMEM_OK, "tape destroy");
    printf("  [PASS] test_flat_tape_succinct "
           "(10,502 nodes, 16 B/node, 0 ptrs, O(1) skip & 10,503-point popcount rank verified)\n");
    return 0;
}

/* =========================================================================
 * Test 3: ZcSwissMap (50,000 inserts, 25,000 deletes, 25,000 tombstone-reuse inserts)
 * ========================================================================= */
static int test_swiss_map(void) {
    ZcSwissMap m;
    /* Start with 131072 slots so 50k inserts + 25k deletes + 25k new inserts stay under 7/8
     * and directly exercise tombstone reuse without needing a rehash */
    ZC_TEST_ASSERT(zc_smap_init(&m, 131072u) == ZC_VMEM_OK, "smap init 131072");

    const uint64_t N = 50000u;
    for (uint64_t i = 0u; i < N; ++i) {
        uint64_t k = i * UINT64_C(1000003) + UINT64_C(17);
        uint64_t v = i * UINT64_C(0x5555555555555555) ^ UINT64_C(0x123456789ABCDEF0);
        ZC_TEST_ASSERT(zc_smap_put(&m, k, v) == ZC_VMEM_OK, "smap put 50k");
    }
    ZC_TEST_ASSERT(zc_smap_len(&m) == (size_t)N, "len == 50000");

    /* Verify all 50,000 lookups */
    for (uint64_t i = 0u; i < N; ++i) {
        uint64_t k = i * UINT64_C(1000003) + UINT64_C(17);
        uint64_t expected = i * UINT64_C(0x5555555555555555) ^ UINT64_C(0x123456789ABCDEF0);
        uint64_t got = 0u;
        ZC_TEST_ASSERT(zc_smap_get(&m, k, &got) == ZC_VMEM_OK, "smap get 50k");
        ZC_TEST_ASSERT(got == expected, "smap val exact");
    }

    /* Verify absent keys */
    for (uint64_t i = 0u; i < 5000u; ++i) {
        uint64_t k = (N + i) * UINT64_C(1000003) + UINT64_C(17);
        uint64_t got = 0u;
        ZC_TEST_ASSERT(zc_smap_get(&m, k, &got) == ZC_VMEM_ERR_NOT_FOUND, "absent key");
    }

    /* Delete 25,000 keys (even indices) */
    for (uint64_t i = 0u; i < N; i += 2u) {
        uint64_t k = i * UINT64_C(1000003) + UINT64_C(17);
        ZC_TEST_ASSERT(zc_smap_del(&m, k) == ZC_VMEM_OK, "smap del 25k");
    }
    ZC_TEST_ASSERT(zc_smap_len(&m) == 25000u, "len == 25000 after deletes");
    ZC_TEST_ASSERT(m.tombstones == 25000u, "tombstones == 25000");

    /* Re-insert 25,000 NEW keys (exercising tombstone reuse!) */
    for (uint64_t i = N; i < N + 25000u; ++i) {
        uint64_t k = i * UINT64_C(1000003) + UINT64_C(17);
        uint64_t v = i * UINT64_C(0x3333333333333333) ^ UINT64_C(0xFEDCBA9876543210);
        ZC_TEST_ASSERT(zc_smap_put(&m, k, v) == ZC_VMEM_OK, "smap put new 25k");
    }
    ZC_TEST_ASSERT(zc_smap_len(&m) == 50000u, "len == 50000 after re-inserts");
    ZC_TEST_ASSERT(m.reused_tombstones > 0u, "must reuse tombstones directly");
    uint64_t reused = m.reused_tombstones;

    /* Verify exact presence/absence across all 75,000 keys */
    for (uint64_t i = 0u; i < N; ++i) {
        uint64_t k = i * UINT64_C(1000003) + UINT64_C(17);
        uint64_t got = 0u;
        if ((i & 1u) == 0u) {
            ZC_TEST_ASSERT(zc_smap_get(&m, k, &got) == ZC_VMEM_ERR_NOT_FOUND,
                           "deleted key must stay absent");
        } else {
            uint64_t expected = i * UINT64_C(0x5555555555555555) ^ UINT64_C(0x123456789ABCDEF0);
            ZC_TEST_ASSERT(zc_smap_get(&m, k, &got) == ZC_VMEM_OK, "surviving odd key present");
            ZC_TEST_ASSERT(got == expected, "surviving odd key val exact");
        }
    }
    for (uint64_t i = N; i < N + 25000u; ++i) {
        uint64_t k = i * UINT64_C(1000003) + UINT64_C(17);
        uint64_t expected = i * UINT64_C(0x3333333333333333) ^ UINT64_C(0xFEDCBA9876543210);
        uint64_t got = 0u;
        ZC_TEST_ASSERT(zc_smap_get(&m, k, &got) == ZC_VMEM_OK, "new 25k key present");
        ZC_TEST_ASSERT(got == expected, "new 25k key val exact");
    }
    ZC_TEST_ASSERT(zc_smap_destroy(&m) == ZC_VMEM_OK, "smap destroy");

    /* Also test dynamic zero-malloc rehash from tiny initial_capacity = 16 -> 5,000 keys
     * and verify single-region [ctrl | 16B-aligned slots] layout invariants before & after rehash. */
    ZcSwissMap m2;
    size_t os_page = zc_vmem_os_page_size();
    ZC_TEST_ASSERT(zc_smap_init(&m2, 16u) == ZC_VMEM_OK, "smap2 init 16");
    ZC_TEST_ASSERT(zc_smap_is_initialized(&m2), "smap2 initialized");
    ZC_TEST_ASSERT(m2.region.base != NULL, "smap2 single backing region non-NULL");
    ZC_TEST_ASSERT(m2.ctrl == m2.region.base, "smap2 ctrl starts at region.base");
    ZC_TEST_ASSERT(m2.slots == m2.region.base + m2.slots_offset, "smap2 slots at slots_offset");
    ZC_TEST_ASSERT(m2.slots_offset >= m2.capacity && (m2.slots_offset & 15u) == 0u,
                   "smap2 slots_offset >= cap and 16B-aligned");
    ZC_TEST_ASSERT(((uintptr_t)m2.slots & (uintptr_t)15u) == 0u, "smap2 slots pointer 16B-aligned");
    ZC_TEST_ASSERT(m2.slots_offset + m2.capacity * sizeof(ZcSwissSlot) <= m2.region.committed_bytes,
                   "smap2 ctrl+slots strictly inside single committed region");
    ZC_TEST_ASSERT(m2.region.reserved_bytes == os_page,
                   "smap2 cap=16 fits in exactly 1 OS page (4 KiB x86 / 16 KiB ARM64)");

    for (uint64_t i = 0u; i < 5000u; ++i) {
        ZC_TEST_ASSERT(zc_smap_put(&m2, i, i * 13u + 5u) == ZC_VMEM_OK, "smap2 grow put");
    }
    ZC_TEST_ASSERT(m2.rehash_count > 0u, "smap2 performed zero-malloc rehashes");
    ZC_TEST_ASSERT(m2.ctrl == m2.region.base && m2.slots == m2.region.base + m2.slots_offset,
                   "smap2 single-region layout preserved after rehash");
    ZC_TEST_ASSERT(m2.slots_offset >= m2.capacity && (m2.slots_offset & 15u) == 0u &&
                   ((uintptr_t)m2.slots & (uintptr_t)15u) == 0u,
                   "smap2 16B alignment preserved after rehash");
    ZC_TEST_ASSERT(m2.slots_offset + m2.capacity * sizeof(ZcSwissSlot) <= m2.region.committed_bytes,
                   "smap2 committed bounds valid after rehash");
    for (uint64_t i = 0u; i < 5000u; ++i) {
        uint64_t got = 0u;
        ZC_TEST_ASSERT(zc_smap_get(&m2, i, &got) == ZC_VMEM_OK && got == i * 13u + 5u,
                       "smap2 val exact after rehash");
    }
    /* Update existing key in-place and delete/re-verify */
    ZC_TEST_ASSERT(zc_smap_put(&m2, 42u, 999999u) == ZC_VMEM_OK, "smap2 update existing");
    {
        uint64_t got = 0u;
        ZC_TEST_ASSERT(zc_smap_get(&m2, 42u, &got) == ZC_VMEM_OK && got == 999999u,
                       "smap2 updated value exact");
        ZC_TEST_ASSERT(zc_smap_len(&m2) == 5000u, "smap2 len unchanged on update");
        ZC_TEST_ASSERT(zc_smap_del(&m2, 42u) == ZC_VMEM_OK, "smap2 del key 42");
        ZC_TEST_ASSERT(zc_smap_get(&m2, 42u, &got) == ZC_VMEM_ERR_NOT_FOUND, "smap2 key 42 gone");
    }
    uint64_t rehashes = m2.rehash_count;
    ZC_TEST_ASSERT(zc_smap_destroy(&m2) == ZC_VMEM_OK, "smap2 destroy");
    ZC_TEST_ASSERT(!zc_smap_is_initialized(&m2), "smap2 uninitialized after destroy");
    ZC_TEST_ASSERT(zc_smap_destroy(&m2) == ZC_VMEM_OK, "smap2 idempotent double-destroy");
    {
        uint64_t dummy = 0u;
        ZC_TEST_ASSERT(zc_smap_get(&m2, 1u, &dummy) == ZC_VMEM_ERR_INVALID_ARG,
                       "smap2 get rejected after destroy");
        ZC_TEST_ASSERT(zc_smap_put(&m2, 1u, 2u) == ZC_VMEM_ERR_INVALID_ARG,
                       "smap2 put rejected after destroy");
        ZC_TEST_ASSERT(zc_smap_del(&m2, 1u) == ZC_VMEM_ERR_INVALID_ARG,
                       "smap2 del rejected after destroy");
    }

    /* Overflow rejection in layout & init */
    {
        size_t cb = 0u, so = 0u, tb = 0u;
        ZC_TEST_ASSERT(!zc_smap_layout_bytes(0u, &cb, &so, &tb), "layout cap=0 rejected");
        ZC_TEST_ASSERT(!zc_smap_layout_bytes(24u, &cb, &so, &tb), "layout non-pow2 rejected");
        ZcSwissMap m_bad;
        ZC_TEST_ASSERT(zc_smap_init(&m_bad, SIZE_MAX) == ZC_VMEM_ERR_OVERFLOW,
                       "smap init SIZE_MAX rejected with OVERFLOW");
    }

    printf("  [PASS] test_swiss_map "
           "(single-region layout + 50k put / 25k del / 25k put exact, %" PRIu64 " tombstones reused, %" PRIu64
           " zero-malloc rehashes)\n",
           reused, rehashes);
    return 0;
}

/* =========================================================================
 * Test 4: ZcCsrGraph (1,000 V / 8,000 E) + Tropical (min, +) Shortest Paths
 * ========================================================================= */
#define TEST_CSR_V 1000u
#define TEST_CSR_E 8000u

static int test_csr_graph_tropical(void) {
    ZcCsrGraph g;
    ZC_TEST_ASSERT(zc_csr_init(&g, TEST_CSR_V, TEST_CSR_E, 0u) == ZC_VMEM_OK, "csr init");

    /* Deterministic 1,000-vertex / 8,000-edge directed weighted graph (8 out-edges/vertex) */
    uint64_t rng = UINT64_C(0xD1B54A32D192ED03);
    for (uint32_t u = 0u; u < TEST_CSR_V; ++u) {
        /* 1 backbone edge u -> (u + 1) % V so every vertex is reachable from 0 */
        uint32_t next_v = (u + 1u) % TEST_CSR_V;
        int64_t  w0     = (int64_t)((u * 17u + 3u) % 50u) + 1;
        ZC_TEST_ASSERT(zc_csr_push_edge(&g, next_v, w0) == ZC_VMEM_OK, "csr backbone edge");

        /* 7 deterministic weighted shortcut edges */
        for (uint32_t k = 1u; k < 8u; ++k) {
            rng = zc_vmem_hash64(rng + (uint64_t)u * 31u + (uint64_t)k);
            uint32_t dst = (uint32_t)(rng % (uint64_t)TEST_CSR_V);
            int64_t  w   = (int64_t)((rng >> 16u) % UINT64_C(200)) + 1;
            ZC_TEST_ASSERT(zc_csr_push_edge(&g, dst, w) == ZC_VMEM_OK, "csr shortcut edge");
        }
        ZC_TEST_ASSERT(zc_csr_finish_vertex(&g) == ZC_VMEM_OK, "csr finish vertex");
    }

    ZC_TEST_ASSERT(g.num_verts == TEST_CSR_V, "V == 1000");
    ZC_TEST_ASSERT(g.num_edges == TEST_CSR_E, "E == 8000");

    /* Verify CSR monotone row_offsets invariant (Lean Theorem 4) */
    for (uint32_t u = 0u; u < TEST_CSR_V; ++u) {
        uint32_t b = zc_csr_row_begin(&g, u);
        uint32_t e = zc_csr_row_end(&g, u);
        ZC_TEST_ASSERT(b <= e && e <= g.num_edges, "row_offsets monotone & bounded");
    }

    /* Run synchronous tropical (min, +) Bellman-Ford relaxation until convergence */
    int64_t dist_a[TEST_CSR_V];
    int64_t dist_b[TEST_CSR_V];
    for (uint32_t i = 0u; i < TEST_CSR_V; ++i) {
        dist_a[i] = ZC_CSR_INF;
        dist_b[i] = ZC_CSR_INF;
    }
    dist_a[0] = 0;

    uint32_t iters = 0u;
    bool changed = true;
    int64_t *cur = dist_a;
    int64_t *nxt = dist_b;
    while (changed && iters < TEST_CSR_V) {
        ZC_TEST_ASSERT(zc_csr_tropical_relax_step(&g, cur, nxt, &changed) == ZC_VMEM_OK,
                       "tropical relax step");
        int64_t *tmp = cur;
        cur = nxt;
        nxt = tmp;
        iters += 1u;
    }
    ZC_TEST_ASSERT(!changed, "tropical Bellman-Ford converged in < V steps");

    /* Independent O(V^2) reference Dijkstra (zero malloc, stack arrays only) */
    int64_t ref_dist[TEST_CSR_V];
    uint8_t settled[TEST_CSR_V];
    for (uint32_t i = 0u; i < TEST_CSR_V; ++i) {
        ref_dist[i] = ZC_CSR_INF;
        settled[i]  = 0u;
    }
    ref_dist[0] = 0;
    for (uint32_t step = 0u; step < TEST_CSR_V; ++step) {
        uint32_t best_u = TEST_CSR_V;
        int64_t  best_d = ZC_CSR_INF;
        for (uint32_t u = 0u; u < TEST_CSR_V; ++u) {
            if (!settled[u] && ref_dist[u] < best_d) {
                best_d = ref_dist[u];
                best_u = u;
            }
        }
        if (best_u == TEST_CSR_V) {
            break;
        }
        settled[best_u] = 1u;
        uint32_t rb = zc_csr_row_begin(&g, best_u);
        uint32_t re = zc_csr_row_end(&g, best_u);
        for (uint32_t e = rb; e < re; ++e) {
            uint32_t dst = zc_csr_edge_target(&g, e);
            int64_t  w   = zc_csr_edge_weight(&g, e);
            if (best_d + w < ref_dist[dst]) {
                ref_dist[dst] = best_d + w;
            }
        }
    }

    /* Compare tropical Bellman-Ford vs reference Dijkstra bit-for-bit + verify dual optimality */
    uint8_t has_tight_pred[TEST_CSR_V];
    memset(has_tight_pred, 0, sizeof(has_tight_pred));
    has_tight_pred[0] = 1u;

    for (uint32_t u = 0u; u < TEST_CSR_V; ++u) {
        ZC_TEST_ASSERT(cur[u] == ref_dist[u], "tropical shortest path matches reference exact");
        ZC_TEST_ASSERT(cur[u] < ZC_CSR_INF, "all vertices reachable");
        uint32_t rb = zc_csr_row_begin(&g, u);
        uint32_t re = zc_csr_row_end(&g, u);
        for (uint32_t e = rb; e < re; ++e) {
            uint32_t dst = zc_csr_edge_target(&g, e);
            int64_t  w   = zc_csr_edge_weight(&g, e);
            ZC_TEST_ASSERT(cur[dst] <= cur[u] + w, "dual triangle inequality holds");
            if (dst != 0u && cur[dst] == cur[u] + w) {
                has_tight_pred[dst] = 1u;
            }
        }
    }
    for (uint32_t v = 0u; v < TEST_CSR_V; ++v) {
        ZC_TEST_ASSERT(has_tight_pred[v] == 1u, "every vertex has tight shortest-path predecessor");
    }

    int64_t max_d = 0;
    for (uint32_t v = 0u; v < TEST_CSR_V; ++v) {
        if (cur[v] > max_d) {
            max_d = cur[v];
        }
    }

    ZC_TEST_ASSERT(zc_csr_destroy(&g) == ZC_VMEM_OK, "csr destroy");
    printf("  [PASS] test_csr_graph_tropical "
           "(V=1000, E=8000, converged in %" PRIu32 " steps, max_dist=%" PRId64 ", dual cert OK)\n",
           iters, max_d);
    return 0;
}

/* =========================================================================
 * Honest Benchmark: 1,000,000 u64 Pushes (8 MiB)
 *   ZcVmemVec (0-copy MMU virtual reservation) vs Copy-on-Grow Doubling Array
 *   (Uses direct mmap+memcpy+munmap doubling so BOTH header & test have 0 C heap calls!)
 * ========================================================================= */
typedef struct CopyGrowVec {
    uint8_t *base;
    size_t   cap_bytes;
    size_t   len_bytes;
    uint64_t grow_copies;
    uint64_t bytes_copied_on_grow;
} CopyGrowVec;

static bool copy_grow_os_alloc(size_t bytes, uint8_t **out) {
#if defined(_WIN32)
    void *p = VirtualAlloc(NULL, bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    if (p == NULL) {
        return false;
    }
    *out = (uint8_t *)p;
    return true;
#else
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | ZC_VMEM_MAP_ANON, -1, 0);
    if (p == MAP_FAILED) {
        return false;
    }
    *out = (uint8_t *)p;
    return true;
#endif
}

static void copy_grow_os_release(uint8_t *base, size_t bytes) {
    if (base == NULL) {
        return;
    }
#if defined(_WIN32)
    (void)bytes;
    (void)VirtualFree(base, 0, MEM_RELEASE);
#else
    (void)munmap(base, bytes);
#endif
}

static bool copy_grow_push_u64(CopyGrowVec *cv, uint64_t val, size_t page_size) {
    size_t next_len = cv->len_bytes + sizeof(uint64_t);
    if (next_len > cv->cap_bytes) {
        size_t new_cap = (cv->cap_bytes == 0u) ? page_size : (cv->cap_bytes * 2u);
        while (new_cap < next_len) {
            new_cap *= 2u;
        }
        uint8_t *new_buf = NULL;
        if (!copy_grow_os_alloc(new_cap, &new_buf)) {
            return false;
        }
        if (cv->len_bytes > 0u) {
            memcpy(new_buf, cv->base, cv->len_bytes);
            cv->bytes_copied_on_grow += (uint64_t)cv->len_bytes;
            cv->grow_copies          += 1u;
        }
        copy_grow_os_release(cv->base, cv->cap_bytes);
        cv->base      = new_buf;
        cv->cap_bytes = new_cap;
    }
    memcpy(cv->base + cv->len_bytes, &val, sizeof(uint64_t));
    cv->len_bytes = next_len;
    return true;
}

static int bench_vmem_vs_copy_on_grow(void) {
    const size_t N_PUSH   = 1000000u;
    const size_t ROUNDS   = 5u;
    const size_t page_sz  = zc_vmem_os_page_size();
    const size_t gran_2m  = (size_t)2u * 1024u * 1024u;
    const size_t gran_64k = (size_t)64u * 1024u;

    uint64_t vmem_64k_ns = 0u;
    uint64_t vmem_2m_ns  = 0u;
    uint64_t copy_ns     = 0u;

    uint64_t vmem_64k_commits = 0u;
    uint64_t vmem_2m_commits  = 0u;
    uint64_t copy_reallocs    = 0u;
    uint64_t copy_bytes       = 0u;

    uint64_t chk_vmem_64k = 0u;
    uint64_t chk_vmem_2m  = 0u;
    uint64_t chk_copy     = 0u;

    for (size_t round = 0u; round <= ROUNDS; ++round) {
        /* A1: ZcVmemVec (64 KiB commit granularity, 0 copy on growth) */
        uint64_t t0 = now_ns();
        ZcVmemVec v1;
        ZC_TEST_ASSERT(zc_vvec_init(&v1, (size_t)64u * 1024u * 1024u, gran_64k) == ZC_VMEM_OK,
                       "bench v1 init");
        for (size_t i = 0u; i < N_PUSH; ++i) {
            ZC_TEST_ASSERT(zc_vvec_push_u64(&v1, (uint64_t)i * UINT64_C(2654435761)) == ZC_VMEM_OK,
                           "bench v1 push");
        }
        uint64_t t1 = now_ns();
        uint64_t sum1 = 0u;
        for (size_t i = 0u; i < N_PUSH; i += 1024u) {
            sum1 ^= zc_vvec_at_u64(&v1, i);
        }
        uint64_t c1 = v1.region.commit_calls;
        ZC_TEST_ASSERT(zc_vvec_destroy(&v1) == ZC_VMEM_OK, "bench v1 destroy");

        /* A2: ZcVmemVec (2 MiB commit granularity, 0 copy on growth) */
        uint64_t t2 = now_ns();
        ZcVmemVec v2;
        ZC_TEST_ASSERT(zc_vvec_init(&v2, (size_t)64u * 1024u * 1024u, gran_2m) == ZC_VMEM_OK,
                       "bench v2 init");
        for (size_t i = 0u; i < N_PUSH; ++i) {
            ZC_TEST_ASSERT(zc_vvec_push_u64(&v2, (uint64_t)i * UINT64_C(2654435761)) == ZC_VMEM_OK,
                           "bench v2 push");
        }
        uint64_t t3 = now_ns();
        uint64_t sum2 = 0u;
        for (size_t i = 0u; i < N_PUSH; i += 1024u) {
            sum2 ^= zc_vvec_at_u64(&v2, i);
        }
        uint64_t c2 = v2.region.commit_calls;
        ZC_TEST_ASSERT(zc_vvec_destroy(&v2) == ZC_VMEM_OK, "bench v2 destroy");

        /* B: Copy-on-grow doubling array (mmap + memcpy + munmap) */
        uint64_t t4 = now_ns();
        CopyGrowVec cv;
        memset(&cv, 0, sizeof(cv));
        for (size_t i = 0u; i < N_PUSH; ++i) {
            ZC_TEST_ASSERT(copy_grow_push_u64(&cv, (uint64_t)i * UINT64_C(2654435761), page_sz),
                           "bench cv push");
        }
        uint64_t t5 = now_ns();
        uint64_t sum3 = 0u;
        for (size_t i = 0u; i < N_PUSH; i += 1024u) {
            uint64_t val = 0u;
            memcpy(&val, cv.base + i * sizeof(uint64_t), sizeof(uint64_t));
            sum3 ^= val;
        }
        uint64_t rc = cv.grow_copies;
        uint64_t cb = cv.bytes_copied_on_grow;
        copy_grow_os_release(cv.base, cv.cap_bytes);

        ZC_TEST_ASSERT(sum1 == sum2 && sum2 == sum3, "benchmark checksums must match");

        /* Skip round 0 as warmup */
        if (round > 0u) {
            vmem_64k_ns     += (t1 - t0);
            vmem_2m_ns      += (t3 - t2);
            copy_ns         += (t5 - t4);
            vmem_64k_commits = c1;
            vmem_2m_commits  = c2;
            copy_reallocs    = rc;
            copy_bytes       = cb;
            chk_vmem_64k     = sum1;
            chk_vmem_2m      = sum2;
            chk_copy         = sum3;
        }
    }

    uint64_t avg_vmem_64k_us = (vmem_64k_ns / ROUNDS) / UINT64_C(1000);
    uint64_t avg_vmem_2m_us  = (vmem_2m_ns / ROUNDS) / UINT64_C(1000);
    uint64_t avg_copy_us     = (copy_ns / ROUNDS) / UINT64_C(1000);

    uint64_t ratio_64k_x100 = (vmem_64k_ns > 0u) ? ((copy_ns * UINT64_C(100)) / vmem_64k_ns) : 0u;
    uint64_t ratio_2m_x100  = (vmem_2m_ns > 0u) ? ((copy_ns * UINT64_C(100)) / vmem_2m_ns) : 0u;

    printf("  [BENCH] 1,000,000 u64 pushes (8,000,000 B, avg of %zu rounds, chk=0x%016" PRIx64 "):\n",
           ROUNDS, chk_vmem_64k & chk_vmem_2m & chk_copy);
    printf("    ZcVmemVec (64 KiB gran) : %" PRIu64 " us | commit_calls=%" PRIu64
           " | bytes_copied_on_grow=0 | speedup=%" PRIu64 ".%02" PRIu64 "x\n",
           avg_vmem_64k_us, vmem_64k_commits, ratio_64k_x100 / UINT64_C(100),
           ratio_64k_x100 % UINT64_C(100));
    printf("    ZcVmemVec (2 MiB gran)  : %" PRIu64 " us | commit_calls=%" PRIu64
           " | bytes_copied_on_grow=0 | speedup=%" PRIu64 ".%02" PRIu64 "x\n",
           avg_vmem_2m_us, vmem_2m_commits, ratio_2m_x100 / UINT64_C(100),
           ratio_2m_x100 % UINT64_C(100));
    printf("    Copy-on-Grow Doubling   : %" PRIu64 " us | grow_copies=%" PRIu64
           " | bytes_copied_on_grow=%" PRIu64 " B\n",
           avg_copy_us, copy_reallocs, copy_bytes);

    return 0;
}

int main(void) {
    printf("=== ZC 4.0 MMU Virtual-Reservation Engine C11 Test Suite ===\n");
    if (test_vmem_region_and_address_stability() != 0) {
        return 1;
    }
    if (test_flat_tape_succinct() != 0) {
        return 1;
    }
    if (test_swiss_map() != 0) {
        return 1;
    }
    if (test_csr_graph_tropical() != 0) {
        return 1;
    }
    if (bench_vmem_vs_copy_on_grow() != 0) {
        return 1;
    }
    printf("=== ALL C11 VMEM TESTS & BENCHMARKS PASSED ===\n");
    return 0;
}
