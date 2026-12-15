/*
 * test_boot_arena.c - Comprehensive Verification Suite for the Single-Boot
 * OS-Reserved Static Arena (`csrc/zc_boot_arena.h`, TigerBeetle Model).
 *
 * Strictly ISO C11:
 *   - ZERO stdlib heap allocation (no <stdlib.h>)
 *   - Strict-aliasing safe (memcpy / _Alignas)
 *   - Clean under:
 *       gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *       gcc -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG \
 *           -fsanitize=undefined,address -fno-sanitize-recover=all
 */

#include "zc_boot_arena.h"
#include "zc_multi_bipolar.h"
#include "zc_syscall_batch.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* =========================================================================
 * Suite 1: Page Alignment, Page-Size Rounding, Zero-Fill & Clean Release
 * ========================================================================= */

static void suite_1_reserve_alignment_and_release(void) {
    const size_t ps = zc_boot_arena_os_page_size();
    assert(ps >= ZC_BOOT_ARENA_DEFAULT_ALIGN);
    assert(zc_boot_arena_is_pow2(ps));

    const size_t req_sizes[] = {
        1u,
        127u,
        128u,
        ps - 1u,
        ps,
        ps + 1u,
        256u * 1024u,
        2u * 1024u * 1024u
    };

    for (size_t i = 0u; i < sizeof(req_sizes) / sizeof(req_sizes[0]); ++i) {
        size_t req = req_sizes[i];
        /* Deliberately uninitialized stack struct to verify clean initialization. */
        ZcBootArena arena = {0};
        assert(zc_boot_arena_reserve(&arena, req) == ZC_BOOT_ARENA_OK);

        assert(zc_boot_arena_is_reserved(&arena));
        assert(!zc_boot_arena_is_sealed(&arena));
        assert(arena.base != NULL);
        assert(arena.page_size == ps);
        assert(arena.requested_bytes == req);
        assert(arena.reserved_bytes >= req);
        assert((arena.reserved_bytes % ps) == 0u);
        assert(arena.reserved_bytes < req + ps);
        assert(arena.used_bytes == 0u);
        assert(arena.carve_count == 0u);
        assert(zc_boot_arena_capacity(&arena) == arena.reserved_bytes);
        assert(zc_boot_arena_used(&arena) == 0u);
        assert(zc_boot_arena_remaining(&arena) == arena.reserved_bytes);

        /* OS mapping must be both OS-page-aligned and >= 128-byte aligned. */
        assert(((uintptr_t)arena.base % ps) == 0u);
        assert(((uintptr_t)arena.base % ZC_BOOT_ARENA_DEFAULT_ALIGN) == 0u);

        /* Verify OS anonymous pages are zero-filled on first and last page. */
        assert(arena.base[0] == 0u);
        assert(arena.base[arena.reserved_bytes - 1u] == 0u);

        /* Touch first and last byte to confirm read/write protection. */
        arena.base[0] = 0xA5u;
        arena.base[arena.reserved_bytes - 1u] = 0x5Au;
        assert(arena.base[0] == 0xA5u);
        assert(arena.base[arena.reserved_bytes - 1u] == 0x5Au);

        /* Release & idempotent double-release. */
        assert(zc_boot_arena_release(&arena) == ZC_BOOT_ARENA_OK);
        assert(!zc_boot_arena_is_reserved(&arena));
        assert(!zc_boot_arena_is_sealed(&arena));
        assert(arena.base == NULL);
        assert(zc_boot_arena_capacity(&arena) == 0u);
        assert(zc_boot_arena_remaining(&arena) == 0u);
        assert(zc_boot_arena_release(&arena) == ZC_BOOT_ARENA_OK);
    }

    printf("[PASS] Suite 1: Page alignment (page_size=%zu), rounding, RW zero-fill & idempotent release\n", ps);
}

/* =========================================================================
 * Suite 2: Deterministic 128B & Custom Power-of-Two Carving + Disjointness
 * ========================================================================= */

static void suite_2_carving_alignment_and_disjointness(void) {
    ZcBootArena arena = {0};
    const size_t total = 1024u * 1024u; /* 1 MiB */
    assert(zc_boot_arena_reserve(&arena, total) == ZC_BOOT_ARENA_OK);

    typedef struct {
        size_t bytes;
        size_t req_align;
        size_t min_expected_align;
    } CarveSpec;

    static const CarveSpec specs[] = {
        {    1u,     0u,   128u },
        {   17u,     1u,   128u },
        {   33u,     8u,   128u },
        {   64u,    32u,   128u },
        {  127u,    64u,   128u },
        {  128u,   128u,   128u },
        {  255u,   256u,   256u },
        {  513u,   512u,   512u },
        { 4096u,  4096u,  4096u },
        {  777u,  8192u,  8192u },
        { 1234u, 65536u, 65536u }, /* > 4 KiB page size: tests true address alignment */
        {   19u,     0u,   128u }
    };
    const size_t n_specs = sizeof(specs) / sizeof(specs[0]);
    uint8_t *ptrs[sizeof(specs) / sizeof(specs[0])];

    size_t prev_used = 0u;
    for (size_t i = 0u; i < n_specs; ++i) {
        uint8_t *p = (uint8_t *)zc_boot_arena_carve(&arena, specs[i].bytes, specs[i].req_align);
        assert(p != NULL);
        ptrs[i] = p;

        /* Strictly aligned to max(128, req_align) and monotonic within [base, base + reserved). */
        assert(((uintptr_t)p % ZC_BOOT_ARENA_DEFAULT_ALIGN) == 0u);
        assert(((uintptr_t)p % specs[i].min_expected_align) == 0u);
        assert((uintptr_t)p >= (uintptr_t)arena.base + prev_used);
        assert((uintptr_t)p + specs[i].bytes <= (uintptr_t)arena.base + arena.reserved_bytes);
        assert(arena.used_bytes == (size_t)(p - arena.base) + specs[i].bytes);
        assert(arena.carve_count == (uint32_t)(i + 1u));
        prev_used = arena.used_bytes;

        /* Fill each carved slice with a unique deterministic byte tag. */
        uint8_t tag = (uint8_t)(0x20u + i);
        memset(p, tag, specs[i].bytes);
    }

    /* Verify pairwise byte disjointness: every slice still holds its exact tag. */
    for (size_t i = 0u; i < n_specs; ++i) {
        uint8_t tag = (uint8_t)(0x20u + i);
        for (size_t b = 0u; b < specs[i].bytes; ++b) {
            assert(ptrs[i][b] == tag);
        }
    }

    /* Exact-fit boundary carve consuming every last byte after 128B alignment. */
    size_t cur_used = arena.used_bytes;
    size_t aligned_start = 0u;
    assert(zc_boot_arena_align_up(cur_used, ZC_BOOT_ARENA_DEFAULT_ALIGN, &aligned_start));
    size_t exact_rem = arena.reserved_bytes - aligned_start;
    assert(exact_rem > 0u);
    uint8_t *tail = (uint8_t *)zc_boot_arena_carve(&arena, exact_rem, 128u);
    assert(tail != NULL);
    assert(((uintptr_t)tail % 128u) == 0u);
    assert(zc_boot_arena_remaining(&arena) == 0u);
    tail[0] = 0xFEu;
    tail[exact_rem - 1u] = 0xEDu;

    /* Exhausted arena rejects even a 1-byte carve without mutating cursor or count. */
    uint32_t count_before = arena.carve_count;
    assert(zc_boot_arena_carve(&arena, 1u, 128u) == NULL);
    assert(arena.used_bytes == arena.reserved_bytes);
    assert(arena.carve_count == count_before);

    assert(zc_boot_arena_release(&arena) == ZC_BOOT_ARENA_OK);
    printf("[PASS] Suite 2: Deterministic 128B..64KiB alignment carving, disjointness & exact-fit OOM\n");
}

/* =========================================================================
 * Suite 3: TigerBeetle seal() Discipline, Overflow & Invalid-Arg Guards
 * ========================================================================= */

static void suite_3_seal_and_error_guards(void) {
    ZcBootArena arena;
    memset(&arena, 0, sizeof(arena));

    /* NULL / zero-size / overflow / OS-failure guards on reserve, seal, release, carve. */
    const size_t ps = zc_boot_arena_os_page_size();
    assert(zc_boot_arena_reserve(NULL, 4096u) == ZC_BOOT_ARENA_ERR_INVALID_ARG);
    assert(zc_boot_arena_reserve(&arena, 0u) == ZC_BOOT_ARENA_ERR_INVALID_ARG);
    assert(zc_boot_arena_reserve(&arena, SIZE_MAX) == ZC_BOOT_ARENA_ERR_OVERFLOW);
    assert(zc_boot_arena_reserve(&arena, SIZE_MAX - 1u) == ZC_BOOT_ARENA_ERR_OVERFLOW);
    assert(zc_boot_arena_reserve(&arena, SIZE_MAX - ps + 2u) == ZC_BOOT_ARENA_ERR_OVERFLOW);
    assert(zc_boot_arena_reserve(&arena, SIZE_MAX - ps + 1u) == ZC_BOOT_ARENA_ERR_OS_ALLOC);
    assert(!zc_boot_arena_is_reserved(&arena));

    /* align_up helper boundary & overflow checks. */
    size_t align_out = 999u;
    assert(!zc_boot_arena_align_up(0u, 0u, &align_out));
    assert(!zc_boot_arena_align_up(0u, 3u, &align_out));
    assert(!zc_boot_arena_align_up(0u, 128u, NULL));
    assert(zc_boot_arena_align_up(0u, 128u, &align_out) && align_out == 0u);
    assert(zc_boot_arena_align_up(1u, 128u, &align_out) && align_out == 128u);
    assert(!zc_boot_arena_align_up(SIZE_MAX, 2u, &align_out));
    assert(zc_boot_arena_align_up(SIZE_MAX, 1u, &align_out) && align_out == SIZE_MAX);

    assert(zc_boot_arena_seal(NULL) == ZC_BOOT_ARENA_ERR_INVALID_ARG);
    assert(zc_boot_arena_seal(&arena) == ZC_BOOT_ARENA_ERR_INVALID_ARG);
    assert(zc_boot_arena_release(NULL) == ZC_BOOT_ARENA_ERR_INVALID_ARG);
    assert(zc_boot_arena_release(&arena) == ZC_BOOT_ARENA_OK); /* idempotent on empty */

    assert(zc_boot_arena_carve(NULL, 64u, 128u) == NULL);
    assert(zc_boot_arena_carve(&arena, 64u, 128u) == NULL); /* unreserved */

    /* Reserve 64 KiB and test all invalid carve arguments. */
    assert(zc_boot_arena_reserve(&arena, 64u * 1024u) == ZC_BOOT_ARENA_OK);
    uint8_t *first = (uint8_t *)zc_boot_arena_carve(&arena, 256u, 128u);
    assert(first != NULL);
    memset(first, 0x77, 256u);

    size_t used_snap = arena.used_bytes;
    uint32_t count_snap = arena.carve_count;
    size_t rem_snap = zc_boot_arena_remaining(&arena);

    /* Zero-size, non-power-of-two alignments, overflow sizes, OOM sizes -> all NULL. */
    assert(zc_boot_arena_carve(&arena, 0u, 128u) == NULL);
    assert(zc_boot_arena_carve(&arena, 0u, 0u) == NULL);
    assert(zc_boot_arena_carve(&arena, 64u, 3u) == NULL);
    assert(zc_boot_arena_carve(&arena, 64u, 96u) == NULL);
    assert(zc_boot_arena_carve(&arena, 64u, 129u) == NULL);
    assert(zc_boot_arena_carve(&arena, 64u, 300u) == NULL);
    assert(zc_boot_arena_carve(&arena, SIZE_MAX, 128u) == NULL);
    assert(zc_boot_arena_carve(&arena, SIZE_MAX - 63u, 128u) == NULL);
    assert(zc_boot_arena_carve(&arena, rem_snap + 1u, 128u) == NULL);
    assert(zc_boot_arena_carve(&arena, 1u, (size_t)1u << (sizeof(size_t) * 8u - 1u)) == NULL);
    assert(zc_boot_arena_carve(&arena, 1u, (size_t)1u << (sizeof(size_t) * 8u - 2u)) == NULL);

    /* State must remain untouched after every rejected carve. */
    assert(arena.used_bytes == used_snap);
    assert(arena.carve_count == count_snap);

    /* Seal the arena (end of boot phase -> entering hot path). */
    assert(zc_boot_arena_seal(&arena) == ZC_BOOT_ARENA_OK);
    assert(zc_boot_arena_is_sealed(&arena));
    /* Second seal is idempotent. */
    assert(zc_boot_arena_seal(&arena) == ZC_BOOT_ARENA_OK);
    assert(zc_boot_arena_is_sealed(&arena));

    /* Hot-path carves MUST deterministically return NULL even with ample remaining space! */
    assert(zc_boot_arena_remaining(&arena) >= 32u * 1024u);
    assert(zc_boot_arena_carve(&arena, 1u, 0u) == NULL);
    assert(zc_boot_arena_carve(&arena, 64u, 128u) == NULL);
    assert(zc_boot_arena_carve(&arena, 4096u, 4096u) == NULL);
    assert(arena.used_bytes == used_snap);
    assert(arena.carve_count == count_snap);

    /* Previously carved slice remains valid and intact after seal. */
    for (size_t i = 0u; i < 256u; ++i) {
        assert(first[i] == 0x77u);
    }

    /* Release invalidates arena; post-release carve returns NULL; re-reserve works cleanly. */
    assert(zc_boot_arena_release(&arena) == ZC_BOOT_ARENA_OK);
    assert(zc_boot_arena_carve(&arena, 64u, 128u) == NULL);
    assert(zc_boot_arena_seal(&arena) == ZC_BOOT_ARENA_ERR_INVALID_ARG);

    /* Strict pad > remaining rejection + clean re-reserve lifecycle. */
    assert(zc_boot_arena_reserve(&arena, ps) == ZC_BOOT_ARENA_OK);
    assert(zc_boot_arena_carve(&arena, ps - 16u, 128u) != NULL);
    assert(zc_boot_arena_carve(&arena, 1u, 128u) == NULL);
    assert(zc_boot_arena_carve(&arena, 1u, 256u) == NULL); /* pad > remaining strictly */
    assert(arena.used_bytes == ps - 16u);
    assert(zc_boot_arena_release(&arena) == ZC_BOOT_ARENA_OK);

    printf("[PASS] Suite 3: TigerBeetle seal() hot-path rejection, overflow & zero-size guards\n");
}

/* =========================================================================
 * Suite 4: Real Integration — Zero-Heap Boot Carving into
 *          ZcMultiBipolarArena + ZcIoBatchRing
 * ========================================================================= */

static void suite_4_real_subsystem_integration(void) {
    /* 1. Single OS reservation at process boot (4 MiB). */
    ZcBootArena boot = {0};
    assert(zc_boot_arena_reserve(&boot, 4u * 1024u * 1024u) == ZC_BOOT_ARENA_OK);

    /* 2. Deterministic startup carving for all subsystems. */
    const size_t mb_backing_bytes = 1024u * 1024u; /* 1 MiB for 4 bipolar lanes */
    uint8_t *mb_backing = (uint8_t *)zc_boot_arena_carve(&boot, mb_backing_bytes, 128u);
    assert(mb_backing != NULL);
    assert(((uintptr_t)mb_backing % 128u) == 0u);

    ZcIoBatchRing *io_ring = (ZcIoBatchRing *)zc_boot_arena_carve(&boot, sizeof(ZcIoBatchRing), 128u);
    assert(io_ring != NULL);
    assert(((uintptr_t)io_ring % 128u) == 0u);

    uint8_t *page_buf = (uint8_t *)zc_boot_arena_carve(&boot, 8192u, 4096u);
    assert(page_buf != NULL);
    assert(((uintptr_t)page_buf % 4096u) == 0u);

    /* 3. Seal boot arena: ZERO allocations permitted in the hot path! */
    assert(zc_boot_arena_seal(&boot) == ZC_BOOT_ARENA_OK);
    assert(zc_boot_arena_carve(&boot, 128u, 128u) == NULL);

    /* 4. Hot-path execution: real ZcMultiBipolarArena (4 lanes = 8 non-relocating arrays). */
    ZcMultiBipolarArena mb;
    assert(zc_mb_init(&mb, mb_backing, mb_backing_bytes, 4u, NULL) == ZC_MB_OK);

    ZcMbHandle handles[8];
    for (uint32_t c = 0u; c < 8u; ++c) {
        assert(zc_mb_alloc_by_color(&mb, c, sizeof(uint64_t), &handles[c]) == ZC_MB_OK);
    }

    /* Push 1,000 u64 elements into each of the 8 concurrent arrays; verify pointer stability. */
    const size_t n_elems = 1000u;
    uint8_t *elem0_ptrs[8];
    for (size_t k = 0u; k < n_elems; ++k) {
        for (uint32_t c = 0u; c < 8u; ++c) {
            uint64_t val = ((uint64_t)c << 32u) | (uint64_t)k;
            assert(zc_mb_push_u64(&mb, handles[c], val) == ZC_MB_OK);
            if (k == 0u) {
                elem0_ptrs[c] = zc_mb_elem_ptr(&mb, handles[c], 0u);
                assert(elem0_ptrs[c] != NULL);
            }
        }
    }

    for (uint32_t c = 0u; c < 8u; ++c) {
        /* Zero relocation: element 0 byte address never moved across 8,000 pushes. */
        assert(zc_mb_elem_ptr(&mb, handles[c], 0u) == elem0_ptrs[c]);
        for (size_t k = 0u; k < n_elems; ++k) {
            uint8_t *p = zc_mb_elem_ptr(&mb, handles[c], k);
            assert(p != NULL);
            uint64_t got = 0u;
            memcpy(&got, p, sizeof(got));
            uint64_t exp = ((uint64_t)c << 32u) | (uint64_t)k;
            assert(got == exp);
        }
    }

    /* 5. Hot-path execution: real ZcIoBatchRing carved directly from boot arena. */
    assert(zc_io_ring_init(io_ring) == ZC_IO_OK);
    memset(page_buf, 0xAB, 256u);
    assert(zc_io_ring_stage_tx(io_ring, 0u, page_buf, 256u) == ZC_IO_OK);
    assert(zc_io_ring_begin_submit_staged(io_ring, NULL, NULL) == ZC_IO_OK);
    assert(io_ring->in_flight == 1u);
    assert(zc_io_ring_close(io_ring) == ZC_IO_ERR_IN_FLIGHT_OPEN);
    assert(zc_io_ring_complete_one(io_ring, 0u) == ZC_IO_OK);
    assert(zc_io_ring_close(io_ring) == ZC_IO_OK);

    /* 6. Clean single OS release on shutdown. */
    assert(zc_boot_arena_release(&boot) == ZC_BOOT_ARENA_OK);
    printf("[PASS] Suite 4: Real ZcMultiBipolarArena (8 arrays x 1000 u64) + ZcIoBatchRing backed by sealed boot arena\n");
}

/* =========================================================================
 * Suite 5: Compact Single-Threaded Alignment (`zc_boot_arena_carve_aligned`)
 * ========================================================================= */
static void suite_5_compact_carve_aligned(void) {
    /* 1. Verify exact compact packing: 4096 x 64B @ align=64 fits in exactly 256 KiB! */
    ZcBootArena compact;
    const size_t cap_256k = (size_t)256u * 1024u;
    assert(zc_boot_arena_reserve(&compact, cap_256k) == ZC_BOOT_ARENA_OK);
    uint8_t *prev_end = NULL;
    for (size_t i = 0u; i < 4096u; ++i) {
        uint8_t *p = (uint8_t *)zc_boot_arena_carve_aligned(&compact, 64u, 64u);
        assert(p != NULL);
        assert(((uintptr_t)p & (uintptr_t)63u) == 0u);
        if (prev_end != NULL) {
            assert(p == prev_end);
        }
        prev_end = p + 64u;
    }
    assert(compact.used_bytes == cap_256k);
    assert(compact.carve_count == 4096u);
    /* Exact-fit tail exhausted: one more byte must return NULL without mutating state. */
    assert(zc_boot_arena_carve_aligned(&compact, 1u, 1u) == NULL);
    assert(compact.used_bytes == cap_256k && compact.carve_count == 4096u);
    assert(zc_boot_arena_release(&compact) == ZC_BOOT_ARENA_OK);

    /* 2. Verify all power-of-two alignments: 0 (->128), 1, 2, 4, 8, 16, 32, 64, 128, 256. */
    ZcBootArena a;
    assert(zc_boot_arena_reserve(&a, 65536u) == ZC_BOOT_ARENA_OK);

    uint8_t *p1 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 1u, 1u);
    assert(p1 != NULL && a.used_bytes == 1u);

    uint8_t *p2 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 1u, 2u);
    assert(p2 != NULL && ((uintptr_t)p2 & 1u) == 0u && a.used_bytes == 3u);

    uint8_t *p4 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 1u, 4u);
    assert(p4 != NULL && ((uintptr_t)p4 & 3u) == 0u && a.used_bytes == 5u);

    uint8_t *p8 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 8u, 8u);
    assert(p8 != NULL && ((uintptr_t)p8 & 7u) == 0u && a.used_bytes == 16u);

    uint8_t *p16a = (uint8_t *)zc_boot_arena_carve_aligned(&a, 16u, 16u);
    uint8_t *p16b = (uint8_t *)zc_boot_arena_carve_aligned(&a, 16u, 16u);
    assert(p16a != NULL && p16b != NULL);
    assert(((uintptr_t)p16a & 15u) == 0u && ((uintptr_t)p16b & 15u) == 0u);
    assert(p16b == p16a + 16u);
    assert(a.used_bytes == 48u); /* Strictly compact, NOT promoted to 128B! */

    uint8_t *p32 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 16u, 32u);
    assert(p32 != NULL && ((uintptr_t)p32 & 31u) == 0u && a.used_bytes == 80u);

    uint8_t *p64 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 16u, 64u);
    assert(p64 != NULL && ((uintptr_t)p64 & 63u) == 0u && a.used_bytes == 144u);

    /* align == 0 defaults to 128B. */
    uint8_t *p0 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 8u, 0u);
    assert(p0 != NULL && ((uintptr_t)p0 & 127u) == 0u && a.used_bytes == 264u);

    uint8_t *p128 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 8u, 128u);
    assert(p128 != NULL && ((uintptr_t)p128 & 127u) == 0u && a.used_bytes == 392u);

    uint8_t *p256 = (uint8_t *)zc_boot_arena_carve_aligned(&a, 16u, 256u);
    assert(p256 != NULL && ((uintptr_t)p256 & 255u) == 0u && a.used_bytes == 528u);

    /* Interleaved standard zc_boot_arena_carve MUST still enforce >= 128B floor! */
    uint8_t *pstd = (uint8_t *)zc_boot_arena_carve(&a, 16u, 8u);
    assert(pstd != NULL && ((uintptr_t)pstd & 127u) == 0u && a.used_bytes == 656u);

    /* 3. Non-power-of-two, zero-byte, NULL, overflow, and sealed rejection (no state mutation). */
    size_t saved_used = a.used_bytes;
    uint64_t saved_cnt = a.carve_count;
    const size_t bad_aligns[] = { 3u, 5u, 6u, 12u, 48u, 63u, 65u, 96u, 129u };
    for (size_t i = 0u; i < sizeof(bad_aligns) / sizeof(bad_aligns[0]); ++i) {
        assert(zc_boot_arena_carve_aligned(&a, 16u, bad_aligns[i]) == NULL);
    }
    assert(zc_boot_arena_carve_aligned(NULL, 16u, 16u) == NULL);
    assert(zc_boot_arena_carve_aligned(&a, 0u, 16u) == NULL);
    assert(zc_boot_arena_carve_aligned(&a, SIZE_MAX, 16u) == NULL);
    assert(a.used_bytes == saved_used && a.carve_count == saved_cnt);

    assert(zc_boot_arena_seal(&a) == ZC_BOOT_ARENA_OK);
    assert(zc_boot_arena_carve_aligned(&a, 16u, 16u) == NULL);
    assert(a.used_bytes == saved_used && a.carve_count == saved_cnt);
    assert(zc_boot_arena_release(&a) == ZC_BOOT_ARENA_OK);
    assert(zc_boot_arena_carve_aligned(&a, 16u, 16u) == NULL);

    printf("[PASS] Suite 5: Compact zc_boot_arena_carve_aligned (4096x64B in 256KiB, pow2 1..256, non-pow2/seal guards)\n");
}

int main(void) {
    suite_1_reserve_alignment_and_release();
    suite_2_carving_alignment_and_disjointness();
    suite_3_seal_and_error_guards();
    suite_4_real_subsystem_integration();
    suite_5_compact_carve_aligned();
    printf("ALL C11 BOOT ARENA SUITES PASSED\n");
    return 0;
}
