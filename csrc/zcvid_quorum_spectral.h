/*
 * zcvid_quorum_spectral.h — 1-Instruction Quorums, 27-Byte 3-SF Codebook &
 *                           Exact Integer Spectral Stability Verifier.
 *
 * Strict ISO C11 header-only library:
 *   - 0 malloc / heap allocations
 *   - 0 <stdlib.h>, 0 <math.h>, 0 POSIX headers
 *   - 0 __int128 (fully portable across Linux/macOS/Windows MSVC & MinGW)
 *   - 0 floating-point operations (100% exact integer arithmetic)
 *
 * Three verified systems primitives transferred from the C49a construction:
 *   1. ZcQuorum11:   121 pairwise-intersecting quorums over 10 nodes (H_11 \ {0}),
 *                    242 bytes in L1, 1-instruction overlap check `(a & b) != 0`.
 *   2. ZcCodebookU8: 27 Sperner, 3-sunflower-free 8-bit signatures (U_8),
 *                    27 bytes total, O(1) lookup via static 256-byte LUT.
 *   3. Exact Integer Collatz-Wielandt Spectral Verifier & Witness Finder:
 *                    Certifies strict contraction `rho(M / denom) < 1` or
 *                    lower bound `rho(M) >= r_lb` with overflow-safe 128-bit
 *                    emulated integer arithmetic (no floats, no heap, n <= 64).
 */

#ifndef ZCVID_QUORUM_SPECTRAL_H
#define ZCVID_QUORUM_SPECTRAL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. ZcQuorum11 — 121 Pairwise-Intersecting Quorums (H_11 \ {0}, 242B in L1)
 * ============================================================================ */

#define ZC_QUORUM11_COUNT         121u
#define ZC_QUORUM11_NODES         10u
#define ZC_QUORUM11_FULL_NODES    11u
#define ZC_QUORUM11_MASK_MAX      1023u
#define ZC_QUORUM11_FULL_MASK_MAX 2047u

typedef struct ZcQuorum11 {
    uint16_t mask;
} ZcQuorum11;

/* 121 punctured 10-bit quorum masks (h >> 1 for h in H_11), strictly sorted.
 * Every pair (a, b) satisfies (a & b) != 0 (zero split-brain, 14,641 pairs). */
static const uint16_t ZC_QUORUM11_MASKS[ZC_QUORUM11_COUNT] = {
      63u,  111u,  116u,  127u,  142u,  187u,  189u,  215u,  221u,  223u,  231u,
     233u,  243u,  250u,  254u,  285u,  291u,  318u,  335u,  343u,  350u,  365u,
     375u,  377u,  378u,  379u,  407u,  411u,  429u,  431u,  437u,  438u,  443u,
     446u,  459u,  463u,  466u,  473u,  476u,  486u,  487u,  490u,  492u,  497u,
     501u,  508u,  543u,  567u,  570u,  583u,  605u,  606u,  619u,  622u,  627u,
     633u,  637u,  657u,  671u,  679u,  683u,  687u,  694u,  700u,  701u,  715u,
     717u,  726u,  730u,  731u,  741u,  748u,  750u,  755u,  757u,  758u,  760u,
     783u,  795u,  814u,  815u,  821u,  823u,  825u,  828u,  840u,  851u,  853u,
     859u,  862u,  869u,  870u,  875u,  877u,  882u,  886u,  892u,  903u,  909u,
     919u,  922u,  924u,  926u,  932u,  937u,  938u,  946u,  947u,  953u,  963u,
     966u,  973u,  974u,  980u,  981u,  985u,  993u,  995u, 1002u, 1008u, 1016u
};

/* 121 full 11-bit H_11 masks (Sperner, 3-sunflower-free, p0 = 46, p1 = 75). */
static const uint16_t ZC_QUORUM11_FULL_MASKS[ZC_QUORUM11_COUNT] = {
     127u,  223u,  233u,  254u,  285u,  375u,  379u,  431u,  443u,  446u,  463u,
     466u,  487u,  501u,  508u,  570u,  583u,  637u,  671u,  687u,  701u,  731u,
     750u,  755u,  757u,  758u,  815u,  823u,  859u,  862u,  875u,  877u,  886u,
     892u,  919u,  926u,  932u,  947u,  953u,  973u,  974u,  981u,  985u,  995u,
    1002u, 1016u, 1087u, 1135u, 1140u, 1166u, 1211u, 1213u, 1239u, 1245u, 1255u,
    1267u, 1274u, 1315u, 1342u, 1359u, 1367u, 1374u, 1389u, 1401u, 1402u, 1431u,
    1435u, 1453u, 1461u, 1462u, 1483u, 1497u, 1500u, 1510u, 1514u, 1516u, 1521u,
    1567u, 1591u, 1629u, 1630u, 1643u, 1646u, 1651u, 1657u, 1681u, 1703u, 1707u,
    1718u, 1724u, 1739u, 1741u, 1750u, 1754u, 1765u, 1772u, 1784u, 1807u, 1819u,
    1838u, 1845u, 1849u, 1852u, 1864u, 1875u, 1877u, 1893u, 1894u, 1906u, 1927u,
    1933u, 1946u, 1948u, 1961u, 1962u, 1970u, 1987u, 1990u, 2004u, 2017u, 2032u
};

/* Return the idx-th punctured 10-bit quorum mask, or 0 if out of range. */
static inline uint16_t zc_quorum11_mask(size_t idx) {
    if (idx >= (size_t)ZC_QUORUM11_COUNT) {
        return 0u;
    }
    return ZC_QUORUM11_MASKS[idx];
}

/* Return the idx-th full 11-bit H_11 mask, or 0 if out of range. */
static inline uint16_t zc_quorum11_full_mask(size_t idx) {
    if (idx >= (size_t)ZC_QUORUM11_COUNT) {
        return 0u;
    }
    return ZC_QUORUM11_FULL_MASKS[idx];
}

/* Return the idx-th quorum as a ZcQuorum11 value (mask == 0 if out of range). */
static inline ZcQuorum11 zc_quorum11_get(size_t idx) {
    ZcQuorum11 q;
    q.mask = zc_quorum11_mask(idx);
    return q;
}

/* 1-instruction overlap check: true iff quorums a and b share at least one node. */
static inline bool zc_quorum11_intersects(uint16_t a, uint16_t b) {
    return (uint16_t)(a & b) != 0u;
}

/* Bitmask of nodes shared by quorums a and b. */
static inline uint16_t zc_quorum11_overlap(uint16_t a, uint16_t b) {
    return (uint16_t)(a & b);
}

/* Binary search over sorted 10-bit punctured quorum table. Returns 0..120 or -1. */
static inline int zc_quorum11_find(uint16_t mask) {
    size_t lo = 0u;
    size_t hi = (size_t)ZC_QUORUM11_COUNT;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        uint16_t cur = ZC_QUORUM11_MASKS[mid];
        if (cur == mask) {
            return (int)mid;
        }
        if (cur < mask) {
            lo = mid + 1u;
        } else {
            hi = mid;
        }
    }
    return -1;
}

/* True iff mask is one of the 121 canonical 10-bit punctured quorums. */
static inline bool zc_quorum11_is_member(uint16_t mask) {
    return zc_quorum11_find(mask) >= 0;
}

/* Binary search over sorted 11-bit full H_11 table. Returns 0..120 or -1. */
static inline int zc_quorum11_full_find(uint16_t full_mask) {
    size_t lo = 0u;
    size_t hi = (size_t)ZC_QUORUM11_COUNT;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        uint16_t cur = ZC_QUORUM11_FULL_MASKS[mid];
        if (cur == full_mask) {
            return (int)mid;
        }
        if (cur < full_mask) {
            lo = mid + 1u;
        } else {
            hi = mid;
        }
    }
    return -1;
}

/* True iff full_mask is one of the 121 full 11-bit H_11 sets. */
static inline bool zc_quorum11_full_is_member(uint16_t full_mask) {
    return zc_quorum11_full_find(full_mask) >= 0;
}

/* Portable SWAR popcount for a 16-bit quorum mask (number of nodes in quorum). */
static inline uint8_t zc_quorum11_size(uint16_t mask) {
    uint32_t x = (uint32_t)mask;
    x = x - ((x >> 1) & 0x5555u);
    x = (x & 0x3333u) + ((x >> 2) & 0x3333u);
    x = (x + (x >> 4)) & 0x0F0Fu;
    x = (x + (x >> 8)) & 0x001Fu;
    return (uint8_t)x;
}

/* ============================================================================
 * 2. ZcCodebookU8 — 27 Sperner 3-Sunflower-Free 8-Bit Signatures (U_8, 27B)
 * ============================================================================ */

#define ZC_CODEBOOK_U8_COUNT 27u
#define ZC_CODEBOOK_U8_BITS  8u

typedef struct ZcCodebookU8 {
    uint8_t mask;
} ZcCodebookU8;

/* Canonical 27-byte U_8 signature codebook (Sperner, 3-sunflower-free, sorted). */
static const uint8_t ZC_CODEBOOK_U8_MASKS[ZC_CODEBOOK_U8_COUNT] = {
     31u,  47u,  55u,  59u,  61u,  62u,  77u,  78u,  83u,
     85u,  90u,  99u, 102u, 105u, 116u, 120u, 135u, 139u,
    150u, 153u, 156u, 165u, 170u, 172u, 177u, 178u, 192u
};

/* Static 256-byte O(1) lookup table mapping byte mask -> index 0..26 or -1. */
static const int8_t ZC_CODEBOOK_U8_LUT[256] = {
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,  0,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,  1,
    -1, -1, -1, -1, -1, -1, -1,  2, -1, -1, -1,  3, -1,  4,  5, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,  6,  7, -1,
    -1, -1, -1,  8, -1,  9, -1, -1, -1, -1, 10, -1, -1, -1, -1, -1,
    -1, -1, -1, 11, -1, -1, 12, -1, -1, 13, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 14, -1, -1, -1, 15, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 16, -1, -1, -1, 17, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 18, -1, -1, 19, -1, -1, 20, -1, -1, -1,
    -1, -1, -1, -1, -1, 21, -1, -1, -1, -1, 22, -1, 23, -1, -1, -1,
    -1, 24, 25, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    26, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1
};

/* Return the idx-th 8-bit U_8 signature, or 0 if out of range. */
static inline uint8_t zc_codebook_u8_mask(size_t idx) {
    if (idx >= (size_t)ZC_CODEBOOK_U8_COUNT) {
        return 0u;
    }
    return ZC_CODEBOOK_U8_MASKS[idx];
}

/* Return the idx-th signature as a ZcCodebookU8 value (mask == 0 if out of range). */
static inline ZcCodebookU8 zc_codebook_u8_get(size_t idx) {
    ZcCodebookU8 entry;
    entry.mask = zc_codebook_u8_mask(idx);
    return entry;
}

/* O(1) lookup of an 8-bit signature in U_8. Returns 0..26, or -1 if absent. */
static inline int zc_codebook_u8_find(uint8_t mask) {
    return (int)ZC_CODEBOOK_U8_LUT[mask];
}

/* True iff mask is one of the 27 canonical U_8 signatures. */
static inline bool zc_codebook_u8_is_member(uint8_t mask) {
    return ZC_CODEBOOK_U8_LUT[mask] >= 0;
}

/* True iff distinct masks a and b are incomparable (neither is a subset of the other). */
static inline bool zc_codebook_u8_is_sperner_pair(uint8_t a, uint8_t b) {
    uint8_t ab;
    if (a == b) {
        return false;
    }
    ab = (uint8_t)(a & b);
    return (ab != a) && (ab != b);
}

/* True iff (a, b, c) does NOT form a 3-sunflower (three distinct sets with equal
 * pairwise intersections). Duplicate arguments cannot form 3 distinct sets and
 * return true vacuously. */
static inline bool zc_codebook_u8_check_no_3sunflower(
    uint8_t a,
    uint8_t b,
    uint8_t c
) {
    uint8_t ab;
    uint8_t ac;
    uint8_t bc;
    if ((a == b) || (a == c) || (b == c)) {
        return true;
    }
    ab = (uint8_t)(a & b);
    ac = (uint8_t)(a & c);
    bc = (uint8_t)(b & c);
    return !((ab == ac) && (ab == bc));
}

/* ============================================================================
 * 3. Exact Integer Collatz-Wielandt Spectral Stability Verifier (0 floats!)
 * ============================================================================ */

#define ZC_SPECTRAL_MAX_DIM 64u

/* Portable ISO C11 128-bit unsigned integer (zero compiler extensions). */
typedef struct ZcU128 {
    uint64_t hi;
    uint64_t lo;
} ZcU128;

/* Exact 64x64 -> 128-bit unsigned multiplication (zero overflow possible). */
static inline ZcU128 zc_u128_mul_u64(uint64_t a, uint64_t b) {
    uint64_t a_lo = (uint64_t)(uint32_t)a;
    uint64_t a_hi = a >> 32;
    uint64_t b_lo = (uint64_t)(uint32_t)b;
    uint64_t b_hi = b >> 32;

    uint64_t p00 = a_lo * b_lo;
    uint64_t p01 = a_lo * b_hi;
    uint64_t p10 = a_hi * b_lo;
    uint64_t p11 = a_hi * b_hi;

    /* mid <= 3 * (2^32 - 1) < 2^34; r.hi <= (2^32 - 1)^2 + 2*(2^32 - 2) + 2 = 2^64 - 1. */
    uint64_t mid = (p00 >> 32) + (uint64_t)(uint32_t)p01 + (uint64_t)(uint32_t)p10;
    ZcU128 res;
    res.lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
    res.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return res;
}

/* Overflow-checked 128-bit addition. Returns false iff a + b >= 2^128. */
static inline bool zc_u128_add_checked(ZcU128 a, ZcU128 b, ZcU128 *out) {
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
    uint64_t hi_sum;
    if (a.hi > (UINT64_MAX - b.hi)) {
        return false;
    }
    hi_sum = a.hi + b.hi;
    if (hi_sum > (UINT64_MAX - carry)) {
        return false;
    }
    out->lo = lo;
    out->hi = hi_sum + carry;
    return true;
}

static inline bool zc_u128_lt(ZcU128 a, ZcU128 b) {
    return (a.hi < b.hi) || ((a.hi == b.hi) && (a.lo < b.lo));
}

static inline bool zc_u128_le(ZcU128 a, ZcU128 b) {
    return (a.hi < b.hi) || ((a.hi == b.hi) && (a.lo <= b.lo));
}

/* Exact 128-by-64 unsigned division: *q_out = floor(num / den).
 * Returns false if den == 0 or quotient >= 2^64 (num.hi >= den). */
static inline bool zc_u128_div_u64_checked(ZcU128 num, uint64_t den, uint64_t *q_out) {
    uint64_t rem;
    uint64_t lo;
    uint64_t q;
    unsigned bit;
    if ((den == 0ULL) || (num.hi >= den)) {
        return false;
    }
    rem = num.hi;
    lo = num.lo;
    q = 0ULL;
    for (bit = 0u; bit < 64u; ++bit) {
        uint64_t rem_msb = rem >> 63;
        rem = (rem << 1) | (lo >> 63);
        lo <<= 1;
        q <<= 1;
        if ((rem_msb != 0ULL) || (rem >= den)) {
            rem -= den;
            q |= 1ULL;
        }
    }
    *q_out = q;
    return true;
}

/* Certify strict contraction `rho(M / denom) < 1` via positive integer witness `v`:
 *   n > 0, denom > 0, v[i] > 0 for all i, and
 *   sum_{j=0}^{n-1} M[i*n + j] * v[j] < denom * v[i]  for all i.
 * Fail-closed on NULL pointers, index overflow, or 128-bit sum overflow. */
static inline bool zc_spectral_verify_contraction_u64(
    size_t          n,
    const uint64_t *M,
    uint64_t        denom,
    const uint64_t *v
) {
    size_t i;
    size_t j;
    if ((n == 0u) || (denom == 0ULL) || (M == NULL) || (v == NULL)) {
        return false;
    }
    if (n > (SIZE_MAX / n)) {
        return false;
    }
    for (i = 0u; i < n; ++i) {
        if (v[i] == 0ULL) {
            return false;
        }
    }
    for (i = 0u; i < n; ++i) {
        ZcU128 row_sum;
        ZcU128 rhs;
        const uint64_t *row = M + (i * n);
        row_sum.hi = 0ULL;
        row_sum.lo = 0ULL;
        for (j = 0u; j < n; ++j) {
            ZcU128 term = zc_u128_mul_u64(row[j], v[j]);
            if (!zc_u128_add_checked(row_sum, term, &row_sum)) {
                return false;
            }
        }
        rhs = zc_u128_mul_u64(denom, v[i]);
        if (!zc_u128_lt(row_sum, rhs)) {
            return false;
        }
    }
    return true;
}

/* Certify spectral radius lower bound `rho(M) >= r_lb` via positive integer witness `v`:
 *   n > 0, v[i] > 0 for all i, and
 *   r_lb * v[i] <= sum_{j=0}^{n-1} M[i*n + j] * v[j]  for all i.
 * Fail-closed on NULL pointers, index overflow, or 128-bit sum overflow. */
static inline bool zc_spectral_verify_lower_bound_u64(
    size_t          n,
    const uint64_t *M,
    uint64_t        r_lb,
    const uint64_t *v
) {
    size_t i;
    size_t j;
    if ((n == 0u) || (M == NULL) || (v == NULL)) {
        return false;
    }
    if (n > (SIZE_MAX / n)) {
        return false;
    }
    for (i = 0u; i < n; ++i) {
        if (v[i] == 0ULL) {
            return false;
        }
    }
    for (i = 0u; i < n; ++i) {
        ZcU128 row_sum;
        ZcU128 lhs;
        const uint64_t *row = M + (i * n);
        row_sum.hi = 0ULL;
        row_sum.lo = 0ULL;
        for (j = 0u; j < n; ++j) {
            ZcU128 term = zc_u128_mul_u64(row[j], v[j]);
            if (!zc_u128_add_checked(row_sum, term, &row_sum)) {
                return false;
            }
        }
        lhs = zc_u128_mul_u64(r_lb, v[i]);
        if (!zc_u128_le(lhs, row_sum)) {
            return false;
        }
    }
    return true;
}

/* Stack-only (n <= 64, 0 malloc, 0 floats) exact integer witness finder for
 * `rho(M / denom) < 1` using diagonal-preconditioned Gauss-Seidel iteration.
 * Returns true ONLY if `zc_spectral_verify_contraction_u64` certifies `v_out`. */
static inline bool zc_spectral_find_contraction_witness(
    size_t          n,
    const uint64_t *M,
    uint64_t        denom,
    uint64_t       *v_out,
    size_t          max_iters
) {
    uint64_t v[ZC_SPECTRAL_MAX_DIM];
    uint64_t target_scale = (uint64_t)1ULL << 44;
    const uint64_t cap_scale = (uint64_t)1ULL << 52;
    size_t i;
    size_t iter;

    if ((n == 0u) || (n > (size_t)ZC_SPECTRAL_MAX_DIM) ||
        (denom == 0ULL) || (M == NULL) || (v_out == NULL)) {
        return false;
    }

    /* Fast path (0 iterations): check uniform unit witness v = [1, ..., 1]. */
    for (i = 0u; i < n; ++i) {
        v[i] = 1ULL;
    }
    if (zc_spectral_verify_contraction_u64(n, M, denom, v)) {
        for (i = 0u; i < n; ++i) {
            v_out[i] = v[i];
        }
        return true;
    }

    /* Necessary condition: every diagonal entry must satisfy M[i, i] < denom. */
    for (i = 0u; i < n; ++i) {
        if (M[(i * n) + i] >= denom) {
            return false;
        }
    }

    if (max_iters == 0u) {
        return false;
    }

    /* Initialize at high integer resolution for tight spectral gaps (down to ~10^-12). */
    for (i = 0u; i < n; ++i) {
        v[i] = target_scale;
    }

    for (iter = 0u; iter < max_iters; ++iter) {
        bool overflowed = false;
        uint64_t max_v = 0ULL;

        for (i = 0u; i < n; ++i) {
            uint64_t diag_gap = denom - M[(i * n) + i];
            const uint64_t *row = M + (i * n);
            ZcU128 off_sum;
            uint64_t q = 0ULL;
            size_t j;

            off_sum.hi = 0ULL;
            off_sum.lo = 0ULL;
            for (j = 0u; j < n; ++j) {
                ZcU128 term;
                if (j == i) {
                    continue;
                }
                term = zc_u128_mul_u64(row[j], v[j]);
                if (!zc_u128_add_checked(off_sum, term, &off_sum)) {
                    overflowed = true;
                    break;
                }
            }
            if (overflowed || !zc_u128_div_u64_checked(off_sum, diag_gap, &q) ||
                (q == UINT64_MAX)) {
                overflowed = true;
                break;
            }
            v[i] = q + 1ULL;
        }

        if (overflowed) {
            uint64_t cur_max = 0ULL;
            for (i = 0u; i < n; ++i) {
                if (v[i] > cur_max) {
                    cur_max = v[i];
                }
            }
            if (cur_max <= 1ULL) {
                return false;
            }
            /* Reduce resolution gracefully to handle extreme off-diagonal ratios. */
            if (target_scale > 1ULL) {
                target_scale >>= 16;
                if (target_scale == 0ULL) {
                    target_scale = 1ULL;
                }
            }
            for (i = 0u; i < n; ++i) {
                v[i] = ((v[i] - 1ULL) >> 16) + 1ULL;
            }
            continue;
        }

        /* Certify immediately before any cap-rescaling so extreme ratios
         * (e.g. v[0] = 2^60 + 1, v[1] = 1) are accepted as soon as found. */
        if (zc_spectral_verify_contraction_u64(n, M, denom, v)) {
            for (i = 0u; i < n; ++i) {
                v_out[i] = v[i];
            }
            return true;
        }

        for (i = 0u; i < n; ++i) {
            if (v[i] > max_v) {
                max_v = v[i];
            }
        }

        if (max_v > cap_scale) {
            unsigned sh = 0u;
            uint64_t tmp = max_v;
            while ((tmp > cap_scale) && (sh < 63u)) {
                tmp >>= 1;
                ++sh;
            }
            for (i = 0u; i < n; ++i) {
                v[i] = ((v[i] - 1ULL) >> sh) + 1ULL;
            }
        } else if ((target_scale > 16ULL) && (max_v < (target_scale >> 4))) {
            unsigned sh = 0u;
            uint64_t tmp = max_v;
            while ((tmp < target_scale) && (sh < 44u)) {
                tmp <<= 1;
                ++sh;
            }
            for (i = 0u; i < n; ++i) {
                v[i] <<= sh;
            }
        }
    }

    return false;
}

/* ============================================================================
 * 4. Wave 2: Exact Integer Byzantine Spectral Stability Verifier (0 floats!)
 *
 * Certifies algebraic connectivity (Fiedler value mu_2(G_H)) of an undirected
 * honest subgraph G_H against Byzantine threshold b:
 *   - Necessary condition:            2*b < mu_2(G_H)
 *   - Achievable robust-aggregation:  4*b < mu_2(G_H)
 *
 * Method (100% exact integer arithmetic, ZERO floating-point, ZERO __int128):
 *   Deflated shifted Laplacian:
 *     S(tau) = n * L - n * tau * I + (tau + 1) * J
 *   Eigenvalues of S(tau): { n } U { n * (mu_k - tau) : k = 2..n }.
 *   Therefore S(tau) is strictly positive definite iff mu_2(G_H) > tau!
 *   Certified via:
 *     1. O(n^2) strict diagonal dominance check (instant for dense/complete graphs)
 *     2. Exact Rayleigh indicator-cut upper bound falsification
 *     3. Exact fraction-free Bareiss Sylvester criterion (leading principal minors > 0)
 *        with overflow-checked 128-bit signed intermediate arithmetic.
 * ============================================================================ */

typedef struct ZcI128 {
    bool   neg;
    ZcU128 mag;
} ZcI128;

static inline uint64_t zc_i64_abs_u64(int64_t x) {
    if (x >= 0) {
        return (uint64_t)x;
    }
    return (uint64_t)(-(x + 1)) + UINT64_C(1);
}

static inline ZcI128 zc_i128_mul_i64(int64_t a, int64_t b) {
    ZcI128 r;
    r.mag = zc_u128_mul_u64(zc_i64_abs_u64(a), zc_i64_abs_u64(b));
    r.neg = ((a < 0) != (b < 0)) && ((r.mag.hi != 0ULL) || (r.mag.lo != 0ULL));
    return r;
}

static inline ZcU128 zc_u128_sub_unchecked(ZcU128 a, ZcU128 b) {
    ZcU128 r;
    uint64_t borrow = (a.lo < b.lo) ? 1ULL : 0ULL;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - borrow;
    return r;
}

static inline bool zc_i128_sub_checked(ZcI128 a, ZcI128 b, ZcI128 *out) {
    ZcI128 nb = b;
    if ((nb.mag.hi != 0ULL) || (nb.mag.lo != 0ULL)) {
        nb.neg = !nb.neg;
    }
    if (a.neg == nb.neg) {
        if (!zc_u128_add_checked(a.mag, nb.mag, &out->mag)) {
            return false;
        }
        out->neg = a.neg && ((out->mag.hi != 0ULL) || (out->mag.lo != 0ULL));
        return true;
    }
    if (zc_u128_le(nb.mag, a.mag)) {
        out->mag = zc_u128_sub_unchecked(a.mag, nb.mag);
        out->neg = a.neg && ((out->mag.hi != 0ULL) || (out->mag.lo != 0ULL));
    } else {
        out->mag = zc_u128_sub_unchecked(nb.mag, a.mag);
        out->neg = nb.neg && ((out->mag.hi != 0ULL) || (out->mag.lo != 0ULL));
    }
    return true;
}

/* Exact division of signed 128-bit integer by positive int64_t divisor into int64_t. */
static inline bool zc_i128_div_pos_i64_checked(ZcI128 num, int64_t pos_den, int64_t *out_q) {
    uint64_t q = 0ULL;
    if (pos_den <= 0) {
        return false;
    }
    if (!zc_u128_div_u64_checked(num.mag, (uint64_t)pos_den, &q)) {
        return false;
    }
    if (q > (uint64_t)INT64_MAX) {
        return false;
    }
    *out_q = num.neg ? -(int64_t)q : (int64_t)q;
    return true;
}

typedef enum ZcByzSpectralDecision {
    ZC_BYZ_SPEC_CERT_GT    =  1, /* Certified mu_2(G_H) > tau */
    ZC_BYZ_SPEC_CERT_LE    =  0, /* Certified mu_2(G_H) <= tau */
    ZC_BYZ_SPEC_UNKNOWN    = -1  /* Overflow or invalid input (fail-closed) */
} ZcByzSpectralDecision;

/*
 * Exact integer test: certifies whether mu_2(G_H) > tau for an n x n symmetric
 * non-negative integer adjacency matrix `adj` (zero diagonal, n in [2..64]).
 */
static inline ZcByzSpectralDecision zc_quorum_certify_mu2_gt(
    size_t          n,
    const uint64_t *adj,
    uint64_t        tau
) {
    int64_t  mat[ZC_SPECTRAL_MAX_DIM * ZC_SPECTRAL_MAX_DIM];
    uint64_t deg[ZC_SPECTRAL_MAX_DIM];
    size_t   i;
    size_t   j;
    size_t   k;
    uint64_t min_deg = UINT64_MAX;
    bool     all_diag_dom = true;

    if ((n < 2u) || (n > (size_t)ZC_SPECTRAL_MAX_DIM) || (adj == NULL)) {
        return ZC_BYZ_SPEC_UNKNOWN;
    }

    /* Validate symmetric 0-diagonal non-negative adjacency & compute degrees. */
    for (i = 0u; i < n; ++i) {
        uint64_t d = 0ULL;
        if (adj[(i * n) + i] != 0ULL) {
            return ZC_BYZ_SPEC_UNKNOWN;
        }
        for (j = 0u; j < n; ++j) {
            uint64_t a_ij = adj[(i * n) + j];
            if (a_ij != adj[(j * n) + i]) {
                return ZC_BYZ_SPEC_UNKNOWN;
            }
            if (a_ij > (UINT64_MAX - d)) {
                return ZC_BYZ_SPEC_UNKNOWN;
            }
            d += a_ij;
        }
        deg[i] = d;
        if (d < min_deg) {
            min_deg = d;
        }
    }

    /* Exact Rayleigh cut falsification: for any vertex v, vector x_v = n - 1,
     * x_u = -1 (u != v) satisfies x perp 1 and Rayleigh quotient = (n / (n - 1)) * deg(v).
     * Thus if n * min_deg <= (n - 1) * tau, then mu_2 <= tau strictly! */
    {
        ZcU128 lhs = zc_u128_mul_u64((uint64_t)n, min_deg);
        ZcU128 rhs = zc_u128_mul_u64((uint64_t)(n - 1u), tau);
        if (zc_u128_le(lhs, rhs)) {
            return ZC_BYZ_SPEC_CERT_LE;
        }
    }

    /* Construct exact integer deflated shifted matrix:
     *   S(tau) = n * L - n * tau * I + (tau + 1) * J
     * Check range safety before building. */
    if (tau > (uint64_t)(INT64_MAX / 128)) {
        return ZC_BYZ_SPEC_UNKNOWN;
    }

    for (i = 0u; i < n; ++i) {
        uint64_t off_abs_sum = 0ULL;
        if (deg[i] > (uint64_t)(INT64_MAX / 128)) {
            return ZC_BYZ_SPEC_UNKNOWN;
        }
        for (j = 0u; j < n; ++j) {
            int64_t entry;
            if (i == j) {
                entry = ((int64_t)n * ((int64_t)deg[i] - (int64_t)tau)) + (int64_t)(tau + 1ULL);
            } else {
                entry = -((int64_t)n * (int64_t)adj[(i * n) + j]) + (int64_t)(tau + 1ULL);
                off_abs_sum += zc_i64_abs_u64(entry);
            }
            mat[(i * n) + j] = entry;
        }
        if ((mat[(i * n) + i] <= 0) || ((uint64_t)mat[(i * n) + i] <= off_abs_sum)) {
            all_diag_dom = false;
        }
    }

    /* Fast O(n^2) Gershgorin strict diagonal dominance certificate (handles K_n for all n <= 64!). */
    if (all_diag_dom) {
        return ZC_BYZ_SPEC_CERT_GT;
    }

    /* Exact fraction-free Bareiss Sylvester criterion: S(tau) > 0 iff all pivots > 0. */
    {
        int64_t prev_pivot = 1;
        for (k = 0u; k < n; ++k) {
            int64_t piv = mat[(k * n) + k];
            if (piv <= 0) {
                return ZC_BYZ_SPEC_CERT_LE;
            }
            for (i = k + 1u; i < n; ++i) {
                int64_t a_ik = mat[(i * n) + k];
                for (j = k + 1u; j < n; ++j) {
                    ZcI128 p1 = zc_i128_mul_i64(piv, mat[(i * n) + j]);
                    ZcI128 p2 = zc_i128_mul_i64(a_ik, mat[(k * n) + j]);
                    ZcI128 diff;
                    int64_t next_val = 0;
                    if (!zc_i128_sub_checked(p1, p2, &diff)) {
                        return ZC_BYZ_SPEC_UNKNOWN;
                    }
                    if (!zc_i128_div_pos_i64_checked(diff, prev_pivot, &next_val)) {
                        return ZC_BYZ_SPEC_UNKNOWN;
                    }
                    mat[(i * n) + j] = next_val;
                }
            }
            prev_pivot = piv;
        }
    }
    return ZC_BYZ_SPEC_CERT_GT;
}

/* Exact integer Rayleigh quotient check for any witness vector x perp 1:
 * returns true iff x != 0, sum(x) == 0, and (x^T L x) <= tau * (x^T x),
 * proving mu_2(G_H) <= tau. */
static inline bool zc_quorum_rayleigh_disprove_mu2_gt(
    size_t          n,
    const uint64_t *adj,
    const int64_t  *x,
    uint64_t        tau
) {
    int64_t sum_x = 0;
    ZcU128  norm2;
    ZcU128  quad;
    ZcU128  rhs;
    size_t  i;
    size_t  j;

    if ((n < 2u) || (n > (size_t)ZC_SPECTRAL_MAX_DIM) || (adj == NULL) || (x == NULL)) {
        return false;
    }

    norm2.hi = 0ULL;
    norm2.lo = 0ULL;
    quad.hi  = 0ULL;
    quad.lo  = 0ULL;

    for (i = 0u; i < n; ++i) {
        uint64_t ax = zc_i64_abs_u64(x[i]);
        ZcU128 sq = zc_u128_mul_u64(ax, ax);
        sum_x += x[i];
        if (!zc_u128_add_checked(norm2, sq, &norm2)) {
            return false;
        }
    }
    if ((sum_x != 0) || ((norm2.hi == 0ULL) && (norm2.lo == 0ULL))) {
        return false;
    }

    /* x^T L x = sum_{i < j} adj[i, j] * (x[i] - x[j])^2 */
    for (i = 0u; i < n; ++i) {
        for (j = i + 1u; j < n; ++j) {
            uint64_t w = adj[(i * n) + j];
            if (w != 0ULL) {
                uint64_t diff = zc_i64_abs_u64(x[i] - x[j]);
                ZcU128 d2 = zc_u128_mul_u64(diff, diff);
                ZcU128 term;
                if (d2.hi != 0ULL) {
                    return false;
                }
                term = zc_u128_mul_u64(w, d2.lo);
                if (!zc_u128_add_checked(quad, term, &quad)) {
                    return false;
                }
            }
        }
    }
    if (norm2.hi != 0ULL) {
        return false;
    }
    rhs = zc_u128_mul_u64(tau, norm2.lo);
    return zc_u128_le(quad, rhs);
}

typedef struct ZcByzSpectralResult {
    bool     graph_valid;
    bool     necessary_ok;   /* Exact: 2*b < mu_2(G_H) */
    bool     robust_agg_ok;  /* Exact: 4*b < mu_2(G_H) */
    bool     exact_certified;
    uint64_t min_degree;
    uint64_t mu2_floor_lb;   /* Certified integer lower bound: mu_2(G_H) > mu2_floor_lb - 1 */
} ZcByzSpectralResult;

/*
 * Verify Byzantine spectral stability of honest graph `adj` (n x n symmetric)
 * under up to `b` Byzantine neighbors:
 *   - Checks necessary condition `2*b < mu_2(G_H)`
 *   - Checks achievable robust-aggregation bound `4*b < mu_2(G_H)`
 * Returns true iff `graph_valid && necessary_ok && exact_certified`.
 */
static inline bool zc_quorum_verify_spectral_stability(
    size_t               n,
    const uint64_t      *adj,
    uint64_t             b,
    ZcByzSpectralResult *out_res
) {
    ZcByzSpectralResult res;
    ZcByzSpectralDecision d_nec;
    ZcByzSpectralDecision d_rob;
    size_t i;
    size_t j;

    res.graph_valid     = false;
    res.necessary_ok    = false;
    res.robust_agg_ok   = false;
    res.exact_certified = false;
    res.min_degree      = 0ULL;
    res.mu2_floor_lb    = 0ULL;

    if ((n < 2u) || (n > (size_t)ZC_SPECTRAL_MAX_DIM) || (adj == NULL) ||
        (b > (UINT64_MAX / 4ULL))) {
        if (out_res != NULL) {
            *out_res = res;
        }
        return false;
    }

    res.min_degree = UINT64_MAX;
    for (i = 0u; i < n; ++i) {
        uint64_t d = 0ULL;
        if (adj[(i * n) + i] != 0ULL) {
            if (out_res != NULL) {
                *out_res = res;
            }
            return false;
        }
        for (j = 0u; j < n; ++j) {
            if (adj[(i * n) + j] != adj[(j * n) + i]) {
                if (out_res != NULL) {
                    *out_res = res;
                }
                return false;
            }
            d += adj[(i * n) + j];
        }
        if (d < res.min_degree) {
            res.min_degree = d;
        }
    }
    res.graph_valid = true;

    d_nec = zc_quorum_certify_mu2_gt(n, adj, 2ULL * b);
    d_rob = zc_quorum_certify_mu2_gt(n, adj, 4ULL * b);

    res.necessary_ok    = (d_nec == ZC_BYZ_SPEC_CERT_GT);
    res.robust_agg_ok   = (d_rob == ZC_BYZ_SPEC_CERT_GT);
    res.exact_certified = (d_nec != ZC_BYZ_SPEC_UNKNOWN) && (d_rob != ZC_BYZ_SPEC_UNKNOWN);

    /* Exact binary search for largest integer tau with mu_2 > tau -> floor(mu_2) >= tau. */
    if (res.exact_certified && (res.min_degree <= 4096ULL)) {
        uint64_t lo = 0ULL;
        uint64_t hi = res.min_degree + 2ULL;
        while (lo < hi) {
            uint64_t mid = lo + ((hi - lo) >> 1u);
            ZcByzSpectralDecision dm = zc_quorum_certify_mu2_gt(n, adj, mid);
            if (dm == ZC_BYZ_SPEC_CERT_GT) {
                lo = mid + 1ULL;
            } else {
                hi = mid;
            }
        }
        res.mu2_floor_lb = lo;
    }

    if (out_res != NULL) {
        *out_res = res;
    }
    return res.graph_valid && res.necessary_ok && res.exact_certified;
}

/* ============================================================================
 * 5. Wave 3: eAVID Verify-Before-Decode Redundancy Planner & Verifier (0 floats!)
 *
 * Exact MDS Singleton threshold planner comparing three BFT dispersal regimes
 * over `n` replicas with up to `f` Byzantine faults (100% exact integer math):
 *   1. Algebraic-only (no pre-decode cryptographic verification):
 *        - Must correct f erasures + f Byzantine errors algebraically:
 *          k <= n - 3*f, requires n >= 4*f + 1 (for k >= f + 1; ~4x expansion;
 *          at n = 3*f + 1 algebraic-only drops to k = 1, expansion = 3*f + 1 >= 4x).
 *   2. Verified AVID (cryptographic pre-decode verify turns errors into erasures):
 *        - k <= n - 2*f, requires n >= 3*f + 1 (at n = 3*f + 1: k = f + 1, ~3x).
 *   3. Optimistic eAVID (pre-decode verified + healthy-epoch optimistic dispersal):
 *        - Active k = n - f (at n = 3*f + 1: k = 2*f + 1, exact expansion
 *          2*n <= 3*k, i.e. <= 1.5x storage & bandwidth!)
 *        - Automatic safe fallback to k_fallback = n - 2*f (= f + 1 at n = 3*f + 1)
 *          whenever adversarial equivocation or chunk rejection is detected.
 * ============================================================================ */

typedef enum ZcEavidMode {
    ZC_EAVID_MODE_INVALID          = 0,
    ZC_EAVID_MODE_ALGEBRAIC_ONLY   = 1,
    ZC_EAVID_MODE_VERIFIED_AVID    = 2,
    ZC_EAVID_MODE_OPTIMISTIC_EAVID = 3
} ZcEavidMode;

typedef struct ZcEavidPlan {
    bool        valid;
    bool        has_predecode_verify;
    bool        optimistic_mode;
    ZcEavidMode mode;
    uint32_t    n;
    uint32_t    f;
    uint32_t    min_n_required;
    uint32_t    k_algebraic_max;
    uint32_t    k_verified_max;
    uint32_t    k_active;
    uint32_t    k_fallback;
    uint32_t    parity_chunks;
    uint32_t    quorum_chunks;
    uint32_t    expansion_num;
    uint32_t    expansion_den;
    uint32_t    expansion_milli;
} ZcEavidPlan;

static inline ZcEavidPlan zc_eavid_plan_params(
    uint32_t n,
    uint32_t f,
    bool     has_predecode_verify,
    bool     optimistic_mode
) {
    ZcEavidPlan plan;
    uint64_t f3;
    uint64_t f2;
    uint64_t min_n;

    plan.valid                = false;
    plan.has_predecode_verify = has_predecode_verify;
    plan.optimistic_mode      = optimistic_mode;
    plan.mode                 = ZC_EAVID_MODE_INVALID;
    plan.n                    = n;
    plan.f                    = f;
    plan.min_n_required       = 0u;
    plan.k_algebraic_max      = 0u;
    plan.k_verified_max       = 0u;
    plan.k_active             = 0u;
    plan.k_fallback           = 0u;
    plan.parity_chunks        = 0u;
    plan.quorum_chunks        = 0u;
    plan.expansion_num        = 0u;
    plan.expansion_den        = 0u;
    plan.expansion_milli      = 0u;

    /* Guard against overflow in 4*f + 1 */
    if ((n == 0u) || (f > ((UINT32_MAX - 1u) / 4u))) {
        return plan;
    }

    f3 = (uint64_t)f * UINT64_C(3);
    f2 = (uint64_t)f * UINT64_C(2);

    if ((uint64_t)n > f3) {
        plan.k_algebraic_max = (uint32_t)((uint64_t)n - f3);
    }
    if ((uint64_t)n > f2) {
        plan.k_verified_max = (uint32_t)((uint64_t)n - f2);
    }

    /* Optimistic eAVID strictly requires pre-decode verification! */
    if (!has_predecode_verify && optimistic_mode) {
        plan.min_n_required = (uint32_t)((uint64_t)f * UINT64_C(4) + UINT64_C(1));
        return plan;
    }

    if (!has_predecode_verify) {
        /* Algebraic-only: k <= n - 3f, requires n >= 4f + 1 for BFT quorum safety */
        min_n = (uint64_t)f * UINT64_C(4) + UINT64_C(1);
        plan.min_n_required = (uint32_t)min_n;
        if ((uint64_t)n < min_n) {
            return plan;
        }
        plan.mode          = ZC_EAVID_MODE_ALGEBRAIC_ONLY;
        plan.k_active      = plan.k_algebraic_max;
        plan.k_fallback    = plan.k_algebraic_max;
        plan.quorum_chunks = n - f; /* Must receive n - f to tolerate f errors + f erasures */
    } else if (!optimistic_mode) {
        /* Verified AVID: pre-decode verification turns Byzantine corruptions into erasures */
        min_n = (uint64_t)f * UINT64_C(3) + UINT64_C(1);
        plan.min_n_required = (uint32_t)min_n;
        if ((uint64_t)n < min_n) {
            return plan;
        }
        plan.mode          = ZC_EAVID_MODE_VERIFIED_AVID;
        plan.k_active      = plan.k_verified_max; /* f + 1 at n = 3f + 1 */
        plan.k_fallback    = plan.k_verified_max;
        plan.quorum_chunks = plan.k_verified_max; /* Any k verified chunks decode immediately */
    } else {
        /* Optimistic eAVID: k = n - f (= 2f + 1 at n = 3f + 1, <= 1.5x), fallback n - 2f (= f + 1) */
        min_n = (uint64_t)f * UINT64_C(3) + UINT64_C(1);
        plan.min_n_required = (uint32_t)min_n;
        if ((uint64_t)n < min_n) {
            return plan;
        }
        plan.mode          = ZC_EAVID_MODE_OPTIMISTIC_EAVID;
        plan.k_active      = n - f;               /* 2f + 1 at n = 3f + 1 */
        plan.k_fallback    = plan.k_verified_max; /* f + 1 at n = 3f + 1 */
        plan.quorum_chunks = plan.k_active;
    }

    plan.valid           = true;
    plan.parity_chunks   = n - plan.k_active;
    plan.expansion_num   = n;
    plan.expansion_den   = plan.k_active;
    plan.expansion_milli = (uint32_t)(((uint64_t)n * UINT64_C(1000)) / (uint64_t)plan.k_active);
    return plan;
}

/*
 * Verify whether received pre-decode-verified chunk counts can decode in active mode,
 * or whether automatic fallback to `k_fallback` is required (exact integer checks).
 * Returns true iff decoding is guaranteed safe (either active or fallback).
 */
static inline bool zc_eavid_verify_chunk_budget(
    const ZcEavidPlan *plan,
    uint32_t           verified_chunks,
    uint32_t           rejected_chunks,
    bool              *out_use_fallback
) {
    if (out_use_fallback != NULL) {
        *out_use_fallback = false;
    }
    if ((plan == NULL) || !plan->valid) {
        return false;
    }
    if (((uint64_t)verified_chunks + (uint64_t)rejected_chunks) > (uint64_t)plan->n) {
        return false;
    }
    if (plan->mode == ZC_EAVID_MODE_OPTIMISTIC_EAVID) {
        /* Healthy optimistic epoch: zero Byzantine rejections and >= k_active verified chunks */
        if ((rejected_chunks == 0u) && (verified_chunks >= plan->k_active)) {
            return true;
        }
        /* Adversarial epoch: trigger automatic fallback to verified AVID k_fallback (= f+1) */
        if (verified_chunks >= plan->k_fallback) {
            if (out_use_fallback != NULL) {
                *out_use_fallback = true;
            }
            return true;
        }
        return false;
    }
    if (plan->mode == ZC_EAVID_MODE_VERIFIED_AVID) {
        return verified_chunks >= plan->k_active;
    }
    /* Algebraic-only cannot reject corrupted chunks before decode */
    if (rejected_chunks != 0u) {
        return false;
    }
    return verified_chunks >= plan->quorum_chunks;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_QUORUM_SPECTRAL_H */
