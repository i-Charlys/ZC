/*
 * test_magic_div_gen.c — Exhaustive ISO C11 verification test suite for the
 * Lean 4.36.0 auto-generated header `csrc/zcvid_magic_div_gen.h`.
 *
 * Build & run (strict ISO C11, zero heap allocation):
 *   gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG \
 *       csrc/test_magic_div_gen.c -o /tmp/test_magic_div_gen && /tmp/test_magic_div_gen
 *   gcc -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG \
 *       -fsanitize=undefined,address -fno-sanitize-recover=all \
 *       csrc/test_magic_div_gen.c -o /tmp/test_magic_div_gen_san && /tmp/test_magic_div_gen_san
 */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "zcvid_magic_div_gen.h"

/* Verify the clean non-reserved ZC_MAGIC_STATIC_ASSERT macro works in ISO C11. */
ZC_MAGIC_STATIC_ASSERT(ZC_MAGIC_GEN_COUNT == 20u, "expected 20 certified magic divisors");
ZC_MAGIC_STATIC_ASSERT(ZC_SOA_STRIDE_GEN_COUNT == 6u, "expected 6 certified SoA stride profiles");

/* Deterministic xorshift64* PRNG (zero stdlib dependency). */
static uint32_t next_u32(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    *state = x;
    return (uint32_t)((x * 2685821657736338717ULL) >> 32u);
}

static void check_magic_input(const ZcMagicGenEntry *e, uint32_t x) {
    uint32_t expected_q = x / e->d;
    uint32_t expected_r = x % e->d;

    uint32_t q = zc_magic_gen_div_u32(x, *e);
    uint32_t r = zc_magic_gen_mod_u32(x, *e);
    uint32_t dm_r = 0xDEADBEEFu;
    uint32_t dm_q = zc_magic_gen_divmod_u32(x, *e, &dm_r);

    assert(q == expected_q);
    assert(r == expected_r);
    assert(dm_q == expected_q);
    assert(dm_r == expected_r);
    assert(zc_magic_gen_divmod_u32(x, *e, NULL) == expected_q);
    assert(e->d * q <= x);
    assert(e->d * q + r == x);
    assert(r < e->d);

    if (e->is_add_shift != 0u) {
        /* Verify zero underflow, zero 32-bit overflow, and ARM NEON vhaddq_u32 parity. */
        uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)e->mult) >> 32u);
        assert(q0 <= x);
        uint32_t t = q0 + ((x - q0) >> 1u);
        uint64_t vhadd = ((uint64_t)x + (uint64_t)q0) >> 1u;
        assert((uint64_t)t == vhadd);
        assert((t >> (e->shift - 1u)) == expected_q);
    }
}

static void test_magic_divisors(void) {
    static const uint32_t expected_divs[ZC_MAGIC_GEN_COUNT] = {
        3u, 5u, 6u, 7u, 10u, 12u, 15u, 24u, 30u, 48u,
        60u, 100u, 120u, 240u, 1000u, 1200u, 1404u, 1472u, 1500u, 48000u
    };

    /* Direct named struct symbol parity against lookup table. */
    assert(zc_magic_gen_lookup(3u)     == &ZC_MAGIC_GEN_D3);
    assert(zc_magic_gen_lookup(5u)     == &ZC_MAGIC_GEN_D5);
    assert(zc_magic_gen_lookup(6u)     == &ZC_MAGIC_GEN_D6);
    assert(zc_magic_gen_lookup(7u)     == &ZC_MAGIC_GEN_D7);
    assert(zc_magic_gen_lookup(10u)    == &ZC_MAGIC_GEN_D10);
    assert(zc_magic_gen_lookup(12u)    == &ZC_MAGIC_GEN_D12);
    assert(zc_magic_gen_lookup(15u)    == &ZC_MAGIC_GEN_D15);
    assert(zc_magic_gen_lookup(24u)    == &ZC_MAGIC_GEN_D24);
    assert(zc_magic_gen_lookup(30u)    == &ZC_MAGIC_GEN_D30);
    assert(zc_magic_gen_lookup(48u)    == &ZC_MAGIC_GEN_D48);
    assert(zc_magic_gen_lookup(60u)    == &ZC_MAGIC_GEN_D60);
    assert(zc_magic_gen_lookup(100u)   == &ZC_MAGIC_GEN_D100);
    assert(zc_magic_gen_lookup(120u)   == &ZC_MAGIC_GEN_D120);
    assert(zc_magic_gen_lookup(240u)   == &ZC_MAGIC_GEN_D240);
    assert(zc_magic_gen_lookup(1000u)  == &ZC_MAGIC_GEN_D1000);
    assert(zc_magic_gen_lookup(1200u)  == &ZC_MAGIC_GEN_D1200);
    assert(zc_magic_gen_lookup(1404u)  == &ZC_MAGIC_GEN_D1404);
    assert(zc_magic_gen_lookup(1472u)  == &ZC_MAGIC_GEN_D1472);
    assert(zc_magic_gen_lookup(1500u)  == &ZC_MAGIC_GEN_D1500);
    assert(zc_magic_gen_lookup(48000u) == &ZC_MAGIC_GEN_D48000);

    /* Non-table divisors must return NULL. */
    static const uint32_t unknown_divs[] = {
        0u, 1u, 2u, 4u, 8u, 9u, 11u, 13u, 14u, 59u, 61u,
        1403u, 1405u, 1499u, 1501u, 47999u, 48001u, UINT32_MAX
    };
    for (size_t i = 0u; i < sizeof(unknown_divs) / sizeof(unknown_divs[0]); ++i) {
        assert(zc_magic_gen_lookup(unknown_divs[i]) == NULL);
    }
    assert(zc_magic_gen_at(ZC_MAGIC_GEN_COUNT) == NULL);
    assert(zc_magic_gen_at(1000u) == NULL);

    /* Confirm both mul-shift and 33-bit add-shift modes are represented. */
    uint32_t mulshift_count = 0u;
    uint32_t addshift_count = 0u;
    uint64_t rng = 0x9E3779B97F4A7C15ULL;

    for (size_t idx = 0u; idx < ZC_MAGIC_GEN_COUNT; ++idx) {
        const ZcMagicGenEntry *e = zc_magic_gen_at(idx);
        assert(e != NULL);
        assert(e->d == expected_divs[idx]);
        assert(zc_magic_gen_lookup(e->d) == e);

        if (e->is_add_shift != 0u) {
            assert(e->shift >= 1u && e->shift <= 32u);
            addshift_count += 1u;
        } else {
            assert(e->shift < 32u);
            mulshift_count += 1u;
        }

        uint32_t d = e->d;
        uint32_t q_max = UINT32_MAX / d;
        uint32_t m_max = q_max * d;

        /* Required boundaries + worst-case rounding cliffs. */
        uint32_t boundaries[] = {
            0u,
            1u,
            2u,
            d - 2u,
            d - 1u,
            d,
            d + 1u,
            2u * d - 1u,
            2u * d,
            2u * d + 1u,
            0x7FFFFFFFu, /* 2^31 - 1 */
            0x80000000u, /* 2^31     */
            0x80000001u, /* 2^31 + 1 */
            m_max - d - 1u,
            m_max - d,
            m_max - 1u,
            m_max,
            UINT32_MAX - 2u,
            UINT32_MAX - 1u,
            UINT32_MAX
        };

        for (size_t b = 0u; b < sizeof(boundaries) / sizeof(boundaries[0]); ++b) {
            check_magic_input(e, boundaries[b]);
        }

        /* 50,000 pseudo-random u32 inputs per divisor entry. */
        for (uint32_t k = 0u; k < 50000u; ++k) {
            uint32_t x = next_u32(&rng);
            check_magic_input(e, x);
        }
    }

    assert(mulshift_count == 18u);
    assert(addshift_count == 2u);
    assert(ZC_MAGIC_GEN_D7.is_add_shift == 1u);
    assert(ZC_MAGIC_GEN_D1404.is_add_shift == 1u);

    /* Defensive behavior on d == 0, d == 1, and out-of-range shift sentinel entries (zero shift UB). */
    ZcMagicGenEntry zero_e = { 0u, 0u, 0u, 0u };
    ZcMagicGenEntry one_e  = { 1u, 0u, 0u, 0u };
    uint32_t rem = 77u;
    assert(zc_magic_gen_div_u32(12345u, zero_e) == 0u);
    assert(zc_magic_gen_mod_u32(12345u, zero_e) == 0u);
    assert(zc_magic_gen_divmod_u32(12345u, zero_e, &rem) == 0u && rem == 0u);
    rem = 77u;
    assert(zc_magic_gen_div_u32(12345u, one_e) == 12345u);
    assert(zc_magic_gen_mod_u32(12345u, one_e) == 0u);
    assert(zc_magic_gen_divmod_u32(12345u, one_e, &rem) == 12345u && rem == 0u);

    /* Shift >= 32 (mul-shift) and shift == 0 / shift >= 33 (add-shift) must never trigger shift UB. */
    ZcMagicGenEntry mul_s32  = { 3u, 0xAAAAAAABu, 32u, 0u };
    ZcMagicGenEntry mul_smax = { 3u, 0xAAAAAAABu, UINT32_MAX, 0u };
    ZcMagicGenEntry add_s0   = { 7u, 0x24924925u, 0u, 1u };
    ZcMagicGenEntry add_s32  = { 7u, 0x24924925u, 32u, 1u };
    ZcMagicGenEntry add_s33  = { 7u, 0x24924925u, 33u, 1u };
    ZcMagicGenEntry add_smax = { 7u, 0x24924925u, UINT32_MAX, 1u };
    assert(zc_magic_gen_div_u32(UINT32_MAX, mul_s32) == 0u);
    assert(zc_magic_gen_div_u32(UINT32_MAX, mul_smax) == 0u);
    assert(zc_magic_gen_div_u32(100u, add_s0) == ((100u + (uint32_t)(((uint64_t)100u * 0x24924925ULL) >> 32u)) >> 1u));
    assert(zc_magic_gen_div_u32(UINT32_MAX, add_s32) == 1u);
    assert(zc_magic_gen_div_u32(UINT32_MAX, add_s33) == 0u);
    assert(zc_magic_gen_div_u32(UINT32_MAX, add_smax) == 0u);
    assert(zc_magic_gen_mod_u32(100u, mul_s32) == 100u);
    assert(zc_magic_gen_mod_u32(100u, add_s33) == 100u);

    printf("[OK] Magic divisors: %u entries (%u mul-shift, %u add-shift) x (20 boundaries + 50,000 PRNG)\n",
           (unsigned)ZC_MAGIC_GEN_COUNT, (unsigned)mulshift_count, (unsigned)addshift_count);
}

static void check_zero_cache_collisions(const ZcSoaStrideGenEntry *s, size_t num_sets) {
    assert(num_sets <= 128u);
    static const size_t bases[] = { 0u, 64u, 128u, 4096u, 1337u, 65536u };
    size_t indices[] = {
        0u, 1u, 15u, 16u, 31u, 32u, 63u,
        (size_t)(s->n_elems / 2u),
        (size_t)(s->n_elems - 1u)
    };

    for (size_t b = 0u; b < sizeof(bases) / sizeof(bases[0]); ++b) {
        for (size_t t = 0u; t < sizeof(indices) / sizeof(indices[0]); ++t) {
            uint8_t seen[128];
            for (size_t k = 0u; k < num_sets; ++k) {
                seen[k] = 0u;
            }
            size_t idx = indices[t];
            for (size_t f = 0u; f < num_sets; ++f) {
                size_t addr = bases[b] + f * (size_t)s->stride_bytes + idx * (size_t)s->elem_bytes;
                size_t set_id = zc_soa_stride_gen_cache_set(addr, (size_t)s->line_bytes, num_sets);
                assert(set_id < num_sets);
                assert(seen[set_id] == 0u);
                seen[set_id] = 1u;
            }
            for (size_t k = 0u; k < num_sets; ++k) {
                assert(seen[k] == 1u);
            }
        }
    }
}

static void test_soa_strides(void) {
    /* Exact constant checks matching Lean 4 certified table. */
    assert(ZC_SOA_STRIDE_GEN_1024_F32_L64  == 4160u);
    assert(ZC_SOA_STRIDE_GEN_1024_F32_L128 == 4224u);
    assert(ZC_SOA_STRIDE_GEN_4096_F32_L64  == 16448u);
    assert(ZC_SOA_STRIDE_GEN_4096_F32_L128 == 16512u);
    assert(ZC_SOA_STRIDE_GEN_8192_F32_L128 == 32896u);
    assert(ZC_SOA_STRIDE_GEN_4096_F64_L128 == 32896u);

    assert(ZC_SOA_STRIDE_GEN_1024_F32_L64_ELEMS  == 1040u);
    assert(ZC_SOA_STRIDE_GEN_1024_F32_L128_ELEMS == 1056u);
    assert(ZC_SOA_STRIDE_GEN_4096_F32_L64_ELEMS  == 4112u);
    assert(ZC_SOA_STRIDE_GEN_4096_F32_L128_ELEMS == 4128u);
    assert(ZC_SOA_STRIDE_GEN_8192_F32_L128_ELEMS == 8224u);
    assert(ZC_SOA_STRIDE_GEN_4096_F64_L128_ELEMS == 4112u);

    assert(zc_soa_stride_gen_lookup(1024u, 4u, 64u)  == &ZC_SOA_STRIDE_GEN_1024_F32_L64_ENTRY);
    assert(zc_soa_stride_gen_lookup(1024u, 4u, 128u) == &ZC_SOA_STRIDE_GEN_1024_F32_L128_ENTRY);
    assert(zc_soa_stride_gen_lookup(4096u, 4u, 64u)  == &ZC_SOA_STRIDE_GEN_4096_F32_L64_ENTRY);
    assert(zc_soa_stride_gen_lookup(4096u, 4u, 128u) == &ZC_SOA_STRIDE_GEN_4096_F32_L128_ENTRY);
    assert(zc_soa_stride_gen_lookup(8192u, 4u, 128u) == &ZC_SOA_STRIDE_GEN_8192_F32_L128_ENTRY);
    assert(zc_soa_stride_gen_lookup(4096u, 8u, 128u) == &ZC_SOA_STRIDE_GEN_4096_F64_L128_ENTRY);

    assert(zc_soa_stride_gen_lookup(2048u, 4u, 128u) == NULL);
    assert(zc_soa_stride_gen_lookup(4096u, 4u, 32u)  == NULL);
    assert(zc_soa_stride_gen_at(ZC_SOA_STRIDE_GEN_COUNT) == NULL);

    /* Defensive cache_set guards. */
    assert(zc_soa_stride_gen_cache_set(4096u, 0u, 64u) == 0u);
    assert(zc_soa_stride_gen_cache_set(4096u, 64u, 0u) == 0u);

    for (size_t idx = 0u; idx < ZC_SOA_STRIDE_GEN_COUNT; ++idx) {
        const ZcSoaStrideGenEntry *s = zc_soa_stride_gen_at(idx);
        assert(s != NULL);
        assert(zc_soa_stride_gen_lookup(s->n_elems, s->elem_bytes, s->line_bytes) == s);

        uint32_t raw_bytes = s->n_elems * s->elem_bytes;
        assert(s->stride_bytes >= raw_bytes);
        assert((s->stride_bytes % s->line_bytes) == 0u);
        assert(((s->stride_bytes / s->line_bytes) % 2u) == 1u);
        assert(s->stride_bytes < raw_bytes + 2u * s->line_bytes);
        assert(s->stride_elems * s->elem_bytes == s->stride_bytes);
        assert(s->stride_elems >= s->n_elems);

        /* Byte-level field disjointness: last byte of field f strictly precedes first byte of field f + 1. */
        size_t field0_last_byte = (size_t)(s->n_elems - 1u) * (size_t)s->elem_bytes + (size_t)(s->elem_bytes - 1u);
        size_t field1_first_byte = (size_t)s->stride_bytes;
        assert(field0_last_byte < field1_first_byte);

        /* Zero set-associative collisions & full bijection across 64 and 128 sets! */
        check_zero_cache_collisions(s, 64u);
        check_zero_cache_collisions(s, 128u);
    }

    printf("[OK] Conflict-free SoA strides: %u profiles verified (odd cache lines, 0 collisions on 64 & 128 sets)\n",
           (unsigned)ZC_SOA_STRIDE_GEN_COUNT);
}

int main(void) {
    test_magic_divisors();
    test_soa_strides();
    printf("[PASS] test_magic_div_gen: all Lean 4 -> C11 certified checks passed!\n");
    return 0;
}
