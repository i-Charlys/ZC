/*
 * zcvid_ultra_mem.h — ZC 0.01% Ultra-Memory Engine (Strict ISO C11 Header-Only)
 *
 * Strict Portability & Zero-Allocation Guarantees:
 *   - 0 malloc / calloc / realloc / free (all buffers caller-provided)
 *   - 0 <stdlib.h>, 0 <math.h>, 0 POSIX-only headers
 *   - 0 __int128 (100% portable Linux/macOS/Windows MSVC & MinGW)
 *   - Strict aliasing safe (memcpy / byte-level shifts; no raw pointer casts)
 *   - Zero warnings under -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic
 *     -Wvla -Wshadow -Wunused-function -Wstrict-prototypes & ASan+UBSan.
 *
 * Four Ultra-Memory Pillars:
 *   1. Catalytic Memory (`ZcCatalyticBorrow` / `borrow_dirty`):
 *        Reversible XOR, modular u64 +/-, GF(256) multiply-xor gates,
 *        `zc_cat_dag_reach_gf256` (Ben-Or-Cleve / BCKLS catalytic DAG weighted
 *        path count over GF(256) using ONLY dirty borrowed memory), and
 *        `zc_cat_prefix_fold_dirty` (striped prefix-sum fold via reversible +/-
 *        in dirty memory). Restores 100% of dirty bytes verbatim (memcmp == 0).
 *   2. Execute-Without-Decompressing Succinct LOUDS Tree (`ZcLoudsTree`):
 *        2*N + 1 bitvector + 2-level rank directory (uint32_t superblock every
 *        512 bits + uint8_t block popcount every 64 bits -> ~2.375 bits/node,
 *        > 107x smaller than 32B/node pointer trees). Direct O(1) rank1 and
 *        fast select1/select0/first_child/degree/parent without decompression.
 *   3. Adaptive Block Frame-of-Reference Bit-Packing (`ZcFor64Array`):
 *        64-element blocks storing `base_min` + packed `bit_width` (0..32) +
 *        `word_offset` (8B metadata/block = 1 bit/elem overhead) and packed
 *        bitstream. Outliers only widen their single 64-element block. Direct
 *        O(1) random read `zc_for64_get` without decompressing the array.
 *   4. Arbitrary Bit-Width (`1..63` bits) BitBuffer + Fixed-Point `ZcQ8_4` /
 *      `ZcQ12_4` + 5-Byte `ZcPackedEntity5` + Bipolar Opposing Arena
 *      (`ZcBipolarArena`) + Zero-Stack O(1) Schorr-Waite Tree Traversal
 *      (`zc_schorr_waite_tree_sum`).
 */

#ifndef ZCVID_ULTRA_MEM_H
#define ZCVID_ULTRA_MEM_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zcvid_gf256_simd.h"

#if defined(_MSC_VER) && !defined(ZC_UMEM_FORCE_SWAR)
#include <intrin.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 0. Portable Bitwise Primitives (SWAR + Hardware Intrinsics)
 * ============================================================================ */

static inline uint32_t zc_umem_popcount64_swar(uint64_t x) {
    x = x - ((x >> 1u) & 0x5555555555555555ULL);
    x = (x & 0x3333333333333333ULL) + ((x >> 2u) & 0x3333333333333333ULL);
    x = (x + (x >> 4u)) & 0x0F0F0F0F0F0F0F0FULL;
    return (uint32_t)((x * 0x0101010101010101ULL) >> 56u);
}

static inline uint32_t zc_umem_popcount64(uint64_t x) {
#if !defined(ZC_UMEM_FORCE_SWAR) && (defined(__GNUC__) || defined(__clang__))
    return (uint32_t)__builtin_popcountll(x);
#elif !defined(ZC_UMEM_FORCE_SWAR) && defined(_MSC_VER) && (defined(_M_X64) || defined(_M_ARM64))
    return (uint32_t)__popcnt64(x);
#else
    return zc_umem_popcount64_swar(x);
#endif
}

/* Return 0-based bit index (0..63) of the k-th set bit (0-based) in `word`.
 * Precondition: k < zc_umem_popcount64(word). Returns 64 if not found. */
static inline uint32_t zc_umem_select1_u64(uint64_t word, uint32_t k) {
    uint64_t s1 = word - ((word >> 1u) & 0x5555555555555555ULL);
    uint64_t s2 = (s1 & 0x3333333333333333ULL) + ((s1 >> 2u) & 0x3333333333333333ULL);
    uint64_t s4 = (s2 + (s2 >> 4u)) & 0x0F0F0F0F0F0F0F0FULL;
    uint64_t ps = s4 * 0x0101010101010101ULL;
    uint32_t total = (uint32_t)((ps >> 56u) & 0xFFu);
    if (k >= total) {
        return 64u;
    }
    uint32_t byte_pos = 0u;
    uint32_t c;
    c = (uint32_t)((ps >> 24u) & 0xFFu);
    if (k >= c) {
        byte_pos += 32u;
    }
    c = (uint32_t)((ps >> (byte_pos + 8u)) & 0xFFu);
    if (k >= c) {
        byte_pos += 16u;
    }
    c = (uint32_t)((ps >> byte_pos) & 0xFFu);
    if (k >= c) {
        byte_pos += 8u;
    }
    if (byte_pos > 0u) {
        k -= (uint32_t)((ps >> (byte_pos - 8u)) & 0xFFu);
    }
    uint32_t b = (uint32_t)((word >> byte_pos) & 0xFFu);
    uint32_t bit_pos = 0u;
    uint32_t c4 = (uint32_t)((0x4332322132212110ULL >> ((b & 0x0Fu) * 4u)) & 0x0Fu);
    if (k >= c4) {
        k -= c4;
        bit_pos += 4u;
        b >>= 4u;
    }
    uint32_t c2 = (b & 1u) + ((b >> 1u) & 1u);
    if (k >= c2) {
        k -= c2;
        bit_pos += 2u;
        b >>= 2u;
    }
    uint32_t c1 = b & 1u;
    if (k >= c1) {
        bit_pos += 1u;
    }
    return byte_pos + bit_pos;
}

static inline uint32_t zc_umem_select0_u64(uint64_t word, uint32_t k) {
    return zc_umem_select1_u64(~word, k);
}

/* Minimum bit width (0..32) to represent unsigned integer v (0 -> 0). */
static inline uint8_t zc_umem_bit_width_u32(uint32_t v) {
    if (v == 0u) {
        return 0u;
    }
#if !defined(ZC_UMEM_FORCE_SWAR) && (defined(__GNUC__) || defined(__clang__))
    return (uint8_t)(32u - (uint32_t)__builtin_clz(v));
#else
    uint8_t w = 0u;
    if (v >= (1u << 16u)) { v >>= 16u; w = (uint8_t)(w + 16u); }
    if (v >= (1u << 8u))  { v >>= 8u;  w = (uint8_t)(w + 8u);  }
    if (v >= (1u << 4u))  { v >>= 4u;  w = (uint8_t)(w + 4u);  }
    if (v >= (1u << 2u))  { v >>= 2u;  w = (uint8_t)(w + 2u);  }
    if (v >= (1u << 1u))  { v >>= 1u;  w = (uint8_t)(w + 1u);  }
    return (uint8_t)(w + (uint8_t)v);
#endif
}

/* Strict-aliasing-safe, endian-independent u64 load/store in byte buffers. */
static inline uint64_t zc_umem_load_le64(const uint8_t *p) {
    return ((uint64_t)p[0])
         | ((uint64_t)p[1] << 8u)
         | ((uint64_t)p[2] << 16u)
         | ((uint64_t)p[3] << 24u)
         | ((uint64_t)p[4] << 32u)
         | ((uint64_t)p[5] << 40u)
         | ((uint64_t)p[6] << 48u)
         | ((uint64_t)p[7] << 56u);
}

static inline void zc_umem_store_le64(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8u) & 0xFFu);
    p[2] = (uint8_t)((v >> 16u) & 0xFFu);
    p[3] = (uint8_t)((v >> 24u) & 0xFFu);
    p[4] = (uint8_t)((v >> 32u) & 0xFFu);
    p[5] = (uint8_t)((v >> 40u) & 0xFFu);
    p[6] = (uint8_t)((v >> 48u) & 0xFFu);
    p[7] = (uint8_t)((v >> 56u) & 0xFFu);
}

/* ============================================================================
 * 1. PILLAR 1 — Catalytic Memory (`ZcCatalyticBorrow` / `borrow_dirty`)
 * ============================================================================ */

typedef struct ZcCatalyticBorrow {
    uint8_t *buf;
    size_t cap;
} ZcCatalyticBorrow;

/* Borrow an already-full dirty buffer with 0 clean bytes allocated. */
static inline ZcCatalyticBorrow zc_cat_borrow_dirty(uint8_t *dirty, size_t cap) {
    ZcCatalyticBorrow b;
    b.buf = dirty;
    b.cap = cap;
    return b;
}

/* Reversible byte XOR gate (self-inverse). */
static inline bool zc_cat_xor_byte(ZcCatalyticBorrow *cat, size_t idx, uint8_t mask) {
    if (cat == NULL || cat->buf == NULL || idx >= cat->cap) {
        return false;
    }
    cat->buf[idx] = (uint8_t)(cat->buf[idx] ^ mask);
    return true;
}

/* Reversible modular 2^64 addition at byte offset `byte_off` (inverse: zc_cat_sub_u64). */
static inline bool zc_cat_add_u64(ZcCatalyticBorrow *cat, size_t byte_off, uint64_t delta) {
    if (cat == NULL || cat->buf == NULL || cat->cap < 8u || byte_off > cat->cap - 8u) {
        return false;
    }
    uint64_t cur = zc_umem_load_le64(cat->buf + byte_off);
    zc_umem_store_le64(cat->buf + byte_off, cur + delta);
    return true;
}

/* Exact inverse of `zc_cat_add_u64`. */
static inline bool zc_cat_sub_u64(ZcCatalyticBorrow *cat, size_t byte_off, uint64_t delta) {
    if (cat == NULL || cat->buf == NULL || cat->cap < 8u || byte_off > cat->cap - 8u) {
        return false;
    }
    uint64_t cur = zc_umem_load_le64(cat->buf + byte_off);
    zc_umem_store_le64(cat->buf + byte_off, cur - delta);
    return true;
}

/* Exact constant-time GF(256) multiplication modulo x^8 + x^4 + x^3 + x + 1 (0x11B). */
static inline uint8_t zc_cat_gf256_mul(uint8_t a, uint8_t b) {
    uint8_t acc = 0u;
    for (uint32_t i = 0u; i < 8u; ++i) {
        uint8_t mask = (uint8_t)(-(b & 1u));
        acc = (uint8_t)(acc ^ (a & mask));
        uint8_t hi = (uint8_t)(a & 0x80u);
        a = (uint8_t)(a << 1u);
        if (hi != 0u) {
            a = (uint8_t)(a ^ 0x1Bu);
        }
        b = (uint8_t)(b >> 1u);
    }
    return acc;
}

/* Reversible GF(256) multiply-XOR gate: buf[dst_idx] ^= gf256_mul(a, b). Self-inverse. */
static inline bool zc_cat_gf256_madd(ZcCatalyticBorrow *cat, size_t dst_idx,
                                     uint8_t a, uint8_t b) {
    if (cat == NULL || cat->buf == NULL || dst_idx >= cat->cap) {
        return false;
    }
    cat->buf[dst_idx] = (uint8_t)(cat->buf[dst_idx] ^ zc_cat_gf256_mul(a, b));
    return true;
}

/* Reversible register-to-register GF(256) shear gate:
 * buf[dst_idx] ^= gf256_mul(buf[src_idx], coeff).
 * Strictly requires dst_idx != src_idx so the gate is a self-inverse transvection. */
static inline bool zc_cat_gf256_madd_reg(ZcCatalyticBorrow *cat, size_t dst_idx,
                                         size_t src_idx, uint8_t coeff) {
    if (cat == NULL || cat->buf == NULL || dst_idx >= cat->cap ||
        src_idx >= cat->cap || dst_idx == src_idx) {
        return false;
    }
    uint8_t prod = zc_cat_gf256_mul(cat->buf[src_idx], coeff);
    cat->buf[dst_idx] = (uint8_t)(cat->buf[dst_idx] ^ prod);
    return true;
}

/* 16/32-lane vectorized Catalytic GF(256) shear gate (polynomial 0x1B):
 *   dirty_dst[i] ^= gf256_mul(src[i], coeff, 0x1B)   for 0 <= i < len.
 * Rejects overlapping `dirty_dst`/`src` slices to guarantee a strict self-inverse
 * transvection: applying twice restores 100% of `dirty_dst` verbatim (memcmp == 0). */
static inline bool zc_cat_gf256_madd_slice(uint8_t *dirty_dst,
                                           const uint8_t *src,
                                           size_t len,
                                           uint8_t coeff) {
    if (len == 0u) {
        return true;
    }
    if (dirty_dst == NULL || src == NULL) {
        return false;
    }
    uintptr_t d_lo = (uintptr_t)dirty_dst;
    uintptr_t s_lo = (uintptr_t)src;
    if (d_lo == s_lo ||
        (d_lo < s_lo && (s_lo - d_lo) < (uintptr_t)len) ||
        (s_lo < d_lo && (d_lo - s_lo) < (uintptr_t)len)) {
        return false;
    }
    zc_gf256_muladd_buf(dirty_dst, src, len, coeff, ZC_GF256_POLY_0X1B);
    return true;
}

/*
 * Ben-Or-Cleve / BCKLS Catalytic DAG Weighted Path Count over GF(256).
 *
 * Computes the exact GF(256) weighted sum of all directed paths from `src` to `dst`
 * in a topologically ordered DAG (all edges satisfy `edge_src[e] < edge_dst[e] < n_nodes`,
 * and `edge_dst` is sorted non-decreasing).
 *
 * Uses ONLY `cat->buf[0..n_nodes-1]` (already filled with arbitrary dirty data!)
 * as the DP working registers — 0 clean array bytes allocated.
 *
 * Algebraic cancellation over GF(256) (characteristic 2):
 *   Let T be the lower-triangular invertible linear map formed by the forward edge sweep.
 *   1. Apply T to dirty memory `d` -> read `s1 = (T(d))[dst]`.
 *   2. Apply T^{-1} (reverse sweep) -> restores `d`.
 *   3. Perturb `buf[src] ^= 1` (memory is now `d ^ e_src`).
 *   4. Apply T to `d ^ e_src` -> read `s2 = (T(d ^ e_src))[dst] = s1 ^ P(src -> dst)`.
 *   5. Apply T^{-1} and unperturb `buf[src] ^= 1` -> restores 100% of `d` verbatim!
 *   6. `*out_val = s1 ^ s2 = P(src -> dst)`.
 */
static inline bool zc_cat_dag_reach_gf256(
    ZcCatalyticBorrow *cat,
    size_t n_nodes,
    const uint32_t *edge_src,
    const uint32_t *edge_dst,
    const uint8_t *edge_w,
    size_t n_edges,
    uint32_t src,
    uint32_t dst,
    uint8_t *out_val)
{
    if (cat == NULL || cat->buf == NULL || out_val == NULL || n_nodes == 0u ||
        cat->cap < n_nodes || (size_t)src >= n_nodes || (size_t)dst >= n_nodes) {
        return false;
    }
    if (n_edges > 0u && (edge_src == NULL || edge_dst == NULL || edge_w == NULL)) {
        return false;
    }
    /* Validate topological & sorted-dst invariants before touching dirty buffer. */
    uint32_t prev_dst = 0u;
    for (size_t e = 0u; e < n_edges; ++e) {
        uint32_t u = edge_src[e];
        uint32_t v = edge_dst[e];
        if ((size_t)v >= n_nodes || u >= v || (e > 0u && v < prev_dst)) {
            return false;
        }
        prev_dst = v;
    }

    /* Pass 1: forward linear sweep T(d). */
    for (size_t e = 0u; e < n_edges; ++e) {
        uint8_t prod = zc_cat_gf256_mul(cat->buf[edge_src[e]], edge_w[e]);
        cat->buf[edge_dst[e]] = (uint8_t)(cat->buf[edge_dst[e]] ^ prod);
    }
    uint8_t s1 = cat->buf[dst];

    /* Uncompute 1: reverse sweep T^{-1}(T(d)) == d. */
    for (size_t e = n_edges; e > 0u; --e) {
        size_t idx = e - 1u;
        uint8_t prod = zc_cat_gf256_mul(cat->buf[edge_src[idx]], edge_w[idx]);
        cat->buf[edge_dst[idx]] = (uint8_t)(cat->buf[edge_dst[idx]] ^ prod);
    }

    /* Perturb single source register: d -> d ^ e_src. */
    cat->buf[src] = (uint8_t)(cat->buf[src] ^ 1u);

    /* Pass 2: forward sweep T(d ^ e_src) = T(d) ^ T(e_src). */
    for (size_t e = 0u; e < n_edges; ++e) {
        uint8_t prod = zc_cat_gf256_mul(cat->buf[edge_src[e]], edge_w[e]);
        cat->buf[edge_dst[e]] = (uint8_t)(cat->buf[edge_dst[e]] ^ prod);
    }
    uint8_t s2 = cat->buf[dst];

    /* Uncompute 2: reverse sweep T^{-1} -> d ^ e_src, then restore src -> exact d. */
    for (size_t e = n_edges; e > 0u; --e) {
        size_t idx = e - 1u;
        uint8_t prod = zc_cat_gf256_mul(cat->buf[edge_src[idx]], edge_w[idx]);
        cat->buf[edge_dst[idx]] = (uint8_t)(cat->buf[edge_dst[idx]] ^ prod);
    }
    cat->buf[src] = (uint8_t)(cat->buf[src] ^ 1u);

    *out_val = (uint8_t)(s1 ^ s2);
    return true;
}

/*
 * Catalytic Multi-Lane Striped Prefix-Sum Fold (`zc_cat_prefix_fold_dirty`).
 *
 * Uses `n_lanes` u64 slots inside already-full dirty memory `cat->buf[0 .. n_lanes*8)`
 * as working running accumulators (0 clean bytes allocated!).
 * Computes exact modular-2^64 sum of striped prefix sums:
 *   For each i in [0, len): lane = i % n_lanes; P[lane] += input[i]; total += P[lane].
 * Restores 100% of dirty bytes in `cat->buf` via exact reverse zc_cat_sub_u64
 * and cancels the dirty noise algebraically in Z / 2^64 Z.
 */
static inline bool zc_cat_prefix_fold_dirty(
    ZcCatalyticBorrow *cat,
    size_t n_lanes,
    const uint64_t *input,
    size_t len,
    uint64_t *out_fold)
{
    if (cat == NULL || cat->buf == NULL || out_fold == NULL || n_lanes == 0u) {
        return false;
    }
    if (n_lanes > (cat->cap / 8u)) {
        return false;
    }
    if (len > 0u && input == NULL) {
        return false;
    }

    uint64_t raw_sum = 0u;
    for (size_t i = 0u; i < len; ++i) {
        size_t lane = i % n_lanes;
        size_t off = lane * 8u;
        uint64_t v = zc_umem_load_le64(cat->buf + off) + input[i];
        zc_umem_store_le64(cat->buf + off, v);
        raw_sum += v;
    }

    /* Exact reverse uncompute: restores every byte of cat->buf[0..n_lanes*8) verbatim. */
    for (size_t i = len; i > 0u; --i) {
        size_t idx = i - 1u;
        size_t off = (idx % n_lanes) * 8u;
        uint64_t v = zc_umem_load_le64(cat->buf + off) - input[idx];
        zc_umem_store_le64(cat->buf + off, v);
    }

    /* Cancel exact dirty contribution: lane j was read cnt_j times. */
    uint64_t dirty_noise = 0u;
    for (size_t lane = 0u; lane < n_lanes; ++lane) {
        if (lane >= len) {
            break;
        }
        uint64_t cnt = (uint64_t)(((len - 1u - lane) / n_lanes) + 1u);
        uint64_t d = zc_umem_load_le64(cat->buf + lane * 8u);
        dirty_noise += cnt * d;
    }

    *out_fold = raw_sum - dirty_noise;
    return true;
}

/* ============================================================================
 * 2. PILLAR 2 — Execute-Without-Decompressing Succinct LOUDS Tree
 * ============================================================================ */

#define ZC_LOUDS_NONE     ((int32_t)-1)
#define ZC_LOUDS_POS_NONE ((size_t)-1)

typedef struct ZcLoudsTree {
    uint64_t *bits;        /* 2*n_nodes + 1 bits packed in uint64_t words */
    uint32_t *superblocks; /* cumulative 1-count before each 512-bit superblock */
    uint8_t  *blocks;      /* popcount (0..64) of each 64-bit word */
    size_t    n_nodes;
    size_t    n_bits;
    size_t    n_words;
    size_t    n_superblocks;
} ZcLoudsTree;

static inline ZcLoudsTree zc_louds_empty(void) {
    ZcLoudsTree t;
    memset(&t, 0, sizeof(t));
    return t;
}

static inline size_t zc_louds_bits_words(size_t n_nodes) {
    size_t n_bits = 2u * n_nodes + 1u;
    return (n_bits + 63u) / 64u;
}

static inline size_t zc_louds_superblock_count(size_t n_nodes) {
    size_t n_bits = 2u * n_nodes + 1u;
    return (n_bits + 511u) / 512u;
}

static inline size_t zc_louds_block_count(size_t n_nodes) {
    return zc_louds_bits_words(n_nodes);
}

static inline size_t zc_louds_bytes_used(const ZcLoudsTree *tree) {
    if (tree == NULL) {
        return 0u;
    }
    return tree->n_words * sizeof(uint64_t)
         + tree->n_superblocks * sizeof(uint32_t)
         + tree->n_words * sizeof(uint8_t);
}

static inline bool zc_louds_bit_get(const ZcLoudsTree *tree, size_t pos) {
    if (tree == NULL || pos >= tree->n_bits) {
        return false;
    }
    return ((tree->bits[pos >> 6u] >> (pos & 63u)) & 1ULL) != 0ULL;
}

/* Build succinct LOUDS tree in caller-provided flat buffers (0 malloc!).
 * `degrees[0..n_nodes-1]` are the BFS-order node degrees.
 * Validates tree invariants: n_nodes >= 1, sum(degrees) == n_nodes - 1, and
 * prefix frontier never drops to 0 before the final node. */
static inline bool zc_louds_build_from_degrees(
    ZcLoudsTree *tree,
    const uint32_t *degrees,
    size_t n_nodes,
    uint64_t *bits_buf,
    uint32_t *sb_buf,
    uint8_t *blk_buf)
{
    if (tree == NULL || degrees == NULL || bits_buf == NULL ||
        sb_buf == NULL || blk_buf == NULL || n_nodes == 0u) {
        return false;
    }
    /* Validate degree sequence represents a valid rooted ordered tree. */
    uint64_t total_edges = 0u;
    for (size_t i = 0u; i < n_nodes; ++i) {
        total_edges += (uint64_t)degrees[i];
        /* After processing nodes 0..i, discovered nodes = 1 + total_edges.
         * Must be >= i + 2 unless i == n_nodes - 1 (last node). */
        if (i + 1u < n_nodes && (1u + total_edges) < (uint64_t)(i + 2u)) {
            return false;
        }
    }
    if (total_edges != (uint64_t)(n_nodes - 1u)) {
        return false;
    }

    size_t n_bits = 2u * n_nodes + 1u;
    size_t n_words = zc_louds_bits_words(n_nodes);
    size_t n_sb = zc_louds_superblock_count(n_nodes);

    memset(bits_buf, 0, n_words * sizeof(uint64_t));

    /* Super-root: '1', '0' at positions 0, 1. */
    bits_buf[0] |= 1ULL;
    size_t bit_pos = 2u;

    for (size_t u = 0u; u < n_nodes; ++u) {
        uint32_t deg = degrees[u];
        for (uint32_t c = 0u; c < deg; ++c) {
            bits_buf[bit_pos >> 6u] |= (1ULL << (bit_pos & 63u));
            bit_pos += 1u;
        }
        /* Terminating '0' bit is already 0 from memset; advance past it. */
        bit_pos += 1u;
    }

    /* Build 2-level rank directory: 512-bit superblocks + 64-bit word popcounts. */
    uint32_t running_ones = 0u;
    for (size_t w = 0u; w < n_words; ++w) {
        if ((w & 7u) == 0u) {
            sb_buf[w >> 3u] = running_ones;
        }
        uint32_t pc = zc_umem_popcount64(bits_buf[w]);
        blk_buf[w] = (uint8_t)pc;
        running_ones += pc;
    }

    tree->bits = bits_buf;
    tree->superblocks = sb_buf;
    tree->blocks = blk_buf;
    tree->n_nodes = n_nodes;
    tree->n_bits = n_bits;
    tree->n_words = n_words;
    tree->n_superblocks = n_sb;
    return true;
}

/* O(1) rank1(pos): count of 1-bits in B[0 .. pos) (exclusive of pos). */
static inline size_t zc_louds_rank1(const ZcLoudsTree *tree, size_t pos) {
    if (tree == NULL || pos == 0u) {
        return 0u;
    }
    if (pos >= tree->n_bits) {
        return tree->n_nodes;
    }
    size_t w = pos >> 6u;
    size_t sb = w >> 3u;
    size_t r = (size_t)tree->superblocks[sb];
    for (size_t j = sb << 3u; j < w; ++j) {
        r += (size_t)tree->blocks[j];
    }
    uint32_t rem = (uint32_t)(pos & 63u);
    if (rem != 0u) {
        uint64_t mask = (1ULL << rem) - 1ULL;
        r += (size_t)zc_umem_popcount64(tree->bits[w] & mask);
    }
    return r;
}

/* Position of the k-th 1-bit (0-based, k in [0, n_nodes)). Returns ZC_LOUDS_POS_NONE if OOB. */
static inline size_t zc_louds_select1(const ZcLoudsTree *tree, size_t k) {
    if (tree == NULL || k >= tree->n_nodes) {
        return ZC_LOUDS_POS_NONE;
    }
    /* Binary search superblocks for the largest sb with superblocks[sb] <= k. */
    size_t lo = 0u;
    size_t hi = tree->n_superblocks;
    while (lo + 1u < hi) {
        size_t mid = lo + ((hi - lo) >> 1u);
        if ((size_t)tree->superblocks[mid] <= k) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    size_t rem = k - (size_t)tree->superblocks[lo];
    size_t w = lo << 3u;
    size_t w_end = w + 8u;
    if (w_end > tree->n_words) {
        w_end = tree->n_words;
    }
    while (w < w_end && rem >= (size_t)tree->blocks[w]) {
        rem -= (size_t)tree->blocks[w];
        w += 1u;
    }
    if (w >= tree->n_words) {
        return ZC_LOUDS_POS_NONE;
    }
    uint32_t bit = zc_umem_select1_u64(tree->bits[w], (uint32_t)rem);
    return (w << 6u) + (size_t)bit;
}

/* Position of the k-th 0-bit (0-based, k in [0, n_nodes]). Returns ZC_LOUDS_POS_NONE if OOB. */
static inline size_t zc_louds_select0(const ZcLoudsTree *tree, size_t k) {
    if (tree == NULL || k > tree->n_nodes) {
        return ZC_LOUDS_POS_NONE;
    }
    /* Zeros strictly before superblock sb == (sb * 512) - superblocks[sb]. */
    size_t lo = 0u;
    size_t hi = tree->n_superblocks;
    while (lo + 1u < hi) {
        size_t mid = lo + ((hi - lo) >> 1u);
        size_t z_before = (mid << 9u) - (size_t)tree->superblocks[mid];
        if (z_before <= k) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    size_t rem = k - ((lo << 9u) - (size_t)tree->superblocks[lo]);
    size_t w = lo << 3u;
    size_t w_end = w + 8u;
    if (w_end > tree->n_words) {
        w_end = tree->n_words;
    }
    while (w < w_end) {
        size_t z_word = 64u - (size_t)tree->blocks[w];
        if (rem < z_word) {
            break;
        }
        rem -= z_word;
        w += 1u;
    }
    if (w >= tree->n_words) {
        return ZC_LOUDS_POS_NONE;
    }
    uint32_t bit = zc_umem_select0_u64(tree->bits[w], (uint32_t)rem);
    return (w << 6u) + (size_t)bit;
}

/* Direct navigate: first child of node_id (BFS ID), or ZC_LOUDS_NONE (-1) if leaf. */
static inline int32_t zc_louds_first_child(const ZcLoudsTree *tree, uint32_t node_id) {
    if (tree == NULL || (size_t)node_id >= tree->n_nodes) {
        return ZC_LOUDS_NONE;
    }
    size_t start = zc_louds_select0(tree, (size_t)node_id) + 1u;
    if (start >= tree->n_bits || !zc_louds_bit_get(tree, start)) {
        return ZC_LOUDS_NONE;
    }
    return (int32_t)zc_louds_rank1(tree, start);
}

/* Direct navigate: degree (number of children) of node_id without decompressing. */
static inline uint32_t zc_louds_degree(const ZcLoudsTree *tree, uint32_t node_id) {
    if (tree == NULL || (size_t)node_id >= tree->n_nodes) {
        return 0u;
    }
    size_t z_prev = zc_louds_select0(tree, (size_t)node_id);
    size_t z_next = zc_louds_select0(tree, (size_t)node_id + 1u);
    return (uint32_t)(z_next - z_prev - 1u);
}

/* Direct navigate: parent of node_id, or ZC_LOUDS_NONE (-1) for root (0). */
static inline int32_t zc_louds_parent(const ZcLoudsTree *tree, uint32_t node_id) {
    if (tree == NULL || node_id == 0u || (size_t)node_id >= tree->n_nodes) {
        return ZC_LOUDS_NONE;
    }
    size_t pos = zc_louds_select1(tree, (size_t)node_id);
    /* rank0(pos) = pos - rank1(pos) = pos - node_id; subtract 1 for super-root zero. */
    return (int32_t)(pos - (size_t)node_id - 1u);
}

/* ============================================================================
 * 3. PILLAR 3 — Adaptive Block Frame-of-Reference 64-Element Array (`ZcFor64Array`)
 * ============================================================================ */

#define ZC_FOR64_BLOCK_LEN 64u

/* Compact 8-byte per-block header (1 bit/element metadata overhead):
 * - base_min: minimum u32 value in this 64-element block
 * - packed_off_width: bits [0..5] = bit_width (0..32),
 *                     bits [6..31] = starting uint64_t word index in bitstream
 *   (since every full 64-element block takes exactly `bit_width` uint64_t words,
 *    bit_offset == word_index * 64!). */
typedef struct ZcFor64BlockMeta {
    uint32_t base_min;
    uint32_t packed_off_width;
} ZcFor64BlockMeta;

typedef struct ZcFor64Array {
    ZcFor64BlockMeta *blocks;
    uint64_t         *bitstream;
    size_t            len;
    size_t            n_blocks;
    size_t            used_words;
    size_t            cap_words;
} ZcFor64Array;

static inline ZcFor64BlockMeta zc_for64_meta_zero(void) {
    ZcFor64BlockMeta m;
    m.base_min = 0u;
    m.packed_off_width = 0u;
    return m;
}

static inline ZcFor64Array zc_for64_empty(void) {
    ZcFor64Array a;
    memset(&a, 0, sizeof(a));
    return a;
}

static inline uint8_t zc_for64_meta_bit_width(ZcFor64BlockMeta m) {
    return (uint8_t)(m.packed_off_width & 0x3Fu);
}

static inline uint32_t zc_for64_meta_word_offset(ZcFor64BlockMeta m) {
    return m.packed_off_width >> 6u;
}

static inline uint32_t zc_for64_meta_bit_offset(ZcFor64BlockMeta m) {
    return (m.packed_off_width >> 6u) * 64u;
}

static inline size_t zc_for64_block_count(size_t len) {
    return (len + 63u) / 64u;
}

static inline size_t zc_for64_max_bitstream_words(size_t len) {
    /* Worst case: 32 bits/elem -> 32 words per 64-element block. */
    return zc_for64_block_count(len) * 32u;
}

static inline size_t zc_for64_bytes_used(const ZcFor64Array *arr) {
    if (arr == NULL) {
        return 0u;
    }
    return arr->n_blocks * sizeof(ZcFor64BlockMeta)
         + arr->used_words * sizeof(uint64_t);
}

/* Compress `src[0..len)` into caller-provided `blocks_buf` and `bitstream_buf` (0 malloc!). */
static inline bool zc_for64_build(
    ZcFor64Array *arr,
    const uint32_t *src,
    size_t len,
    ZcFor64BlockMeta *blocks_buf,
    uint64_t *bitstream_buf,
    size_t cap_words)
{
    if (arr == NULL || (len > 0u && (src == NULL || blocks_buf == NULL))) {
        return false;
    }
    size_t n_blocks = zc_for64_block_count(len);
    size_t word_cursor = 0u;

    for (size_t b = 0u; b < n_blocks; ++b) {
        size_t start = b * 64u;
        size_t count = (len - start < 64u) ? (len - start) : 64u;

        uint32_t lo = src[start];
        uint32_t hi = lo;
        for (size_t j = 1u; j < count; ++j) {
            uint32_t v = src[start + j];
            if (v < lo) { lo = v; }
            if (v > hi) { hi = v; }
        }

        uint8_t w = zc_umem_bit_width_u32(hi - lo);
        /* Words required for this block: ceil(count * w / 64).
         * For full block (count == 64), exactly `w` uint64_t words. */
        size_t block_words = (w == 0u) ? 0u : (((count * (size_t)w) + 63u) / 64u);
        if (word_cursor > 0x03FFFFFFu || word_cursor + block_words > cap_words) {
            return false;
        }
        if (block_words > 0u && bitstream_buf == NULL) {
            return false;
        }

        blocks_buf[b].base_min = lo;
        blocks_buf[b].packed_off_width = ((uint32_t)word_cursor << 6u) | (uint32_t)w;

        if (w > 0u) {
            memset(bitstream_buf + word_cursor, 0, block_words * sizeof(uint64_t));
            for (size_t j = 0u; j < count; ++j) {
                uint64_t delta = (uint64_t)(src[start + j] - lo);
                uint32_t rel_bit = (uint32_t)(j * (size_t)w);
                size_t wi = word_cursor + (size_t)(rel_bit >> 6u);
                uint32_t bo = rel_bit & 63u;
                bitstream_buf[wi] |= (delta << bo);
                if (bo + (uint32_t)w > 64u) {
                    bitstream_buf[wi + 1u] |= (delta >> (64u - bo));
                }
            }
            word_cursor += block_words;
        }
    }

    arr->blocks = blocks_buf;
    arr->bitstream = bitstream_buf;
    arr->len = len;
    arr->n_blocks = n_blocks;
    arr->used_words = word_cursor;
    arr->cap_words = cap_words;
    return true;
}

/* Direct O(1) random read without decompressing the array. */
static inline uint32_t zc_for64_get(const ZcFor64Array *arr, size_t idx) {
    if (arr == NULL || idx >= arr->len) {
        return 0u;
    }
    ZcFor64BlockMeta meta = arr->blocks[idx >> 6u];
    uint32_t w = meta.packed_off_width & 0x3Fu;
    if (w == 0u) {
        return meta.base_min;
    }
    size_t word_base = (size_t)(meta.packed_off_width >> 6u);
    uint32_t rel_bit = (uint32_t)(idx & 63u) * w;
    size_t wi = word_base + (size_t)(rel_bit >> 6u);
    uint32_t bo = rel_bit & 63u;
    uint64_t mask = (w == 32u) ? 0xFFFFFFFFULL : ((1ULL << w) - 1ULL);
    uint64_t lo = arr->bitstream[wi] >> bo;
    uint64_t delta;
    if (bo + w <= 64u) {
        delta = lo & mask;
    } else {
        uint64_t hi = arr->bitstream[wi + 1u] << (64u - bo);
        delta = (lo | hi) & mask;
    }
    return meta.base_min + (uint32_t)delta;
}

/* ============================================================================
 * 4A. PILLAR 4 — Arbitrary Bit-Width (1..63) Unaligned BitBuffer
 * ============================================================================ */

static inline uint64_t zc_bitbuf_get_u64(const uint8_t *buf, size_t buf_bytes,
                                         size_t bit_pos, uint32_t width) {
    if (buf == NULL || width == 0u || width > 63u) {
        return 0u;
    }
    if (bit_pos > (SIZE_MAX - (size_t)width)) {
        return 0u;
    }
    size_t end_bit = bit_pos + (size_t)width;
    if (((end_bit + 7u) >> 3u) > buf_bytes) {
        return 0u;
    }
    uint64_t out = 0u;
    uint32_t out_shift = 0u;
    uint32_t rem = width;
    size_t byte_idx = bit_pos >> 3u;
    uint32_t bit_off = (uint32_t)(bit_pos & 7u);
    while (rem > 0u) {
        uint32_t avail = 8u - bit_off;
        uint32_t take = (rem < avail) ? rem : avail;
        uint32_t mask = (1u << take) - 1u;
        uint64_t chunk = (uint64_t)(((uint32_t)buf[byte_idx] >> bit_off) & mask);
        out |= (chunk << out_shift);
        out_shift += take;
        rem -= take;
        byte_idx += 1u;
        bit_off = 0u;
    }
    return out;
}

static inline bool zc_bitbuf_set_u64(uint8_t *buf, size_t buf_bytes,
                                     size_t bit_pos, uint32_t width, uint64_t val) {
    if (buf == NULL || width == 0u || width > 63u) {
        return false;
    }
    if (bit_pos > (SIZE_MAX - (size_t)width)) {
        return false;
    }
    size_t end_bit = bit_pos + (size_t)width;
    if (((end_bit + 7u) >> 3u) > buf_bytes) {
        return false;
    }
    uint32_t in_shift = 0u;
    uint32_t rem = width;
    size_t byte_idx = bit_pos >> 3u;
    uint32_t bit_off = (uint32_t)(bit_pos & 7u);
    while (rem > 0u) {
        uint32_t avail = 8u - bit_off;
        uint32_t take = (rem < avail) ? rem : avail;
        uint32_t mask = (1u << take) - 1u;
        uint32_t chunk = (uint32_t)((val >> in_shift) & (uint64_t)mask);
        uint32_t clear_mask = ~(mask << bit_off);
        buf[byte_idx] = (uint8_t)(((uint32_t)buf[byte_idx] & clear_mask) | (chunk << bit_off));
        in_shift += take;
        rem -= take;
        byte_idx += 1u;
        bit_off = 0u;
    }
    return true;
}

/* ============================================================================
 * 4B. Fixed-Point `ZcQ8_4` / `ZcQ12_4` & 5-Byte Nintendo `ZcPackedEntity5`
 * ============================================================================ */

#define ZC_Q8_4_MAX  4095u
#define ZC_Q12_4_MAX 65535u

/* 12-bit unsigned fixed-point: 8 integer bits + 4 fractional bits (0..255.9375). */
typedef struct ZcQ8_4 {
    uint16_t raw;
} ZcQ8_4;

static inline ZcQ8_4 zc_q8_4_from_raw(uint16_t raw) {
    ZcQ8_4 q;
    q.raw = (uint16_t)(raw & 0x0FFFu);
    return q;
}

static inline ZcQ8_4 zc_q8_4_from_parts(uint8_t int_part, uint8_t frac_16ths) {
    ZcQ8_4 q;
    q.raw = (uint16_t)(((uint16_t)int_part << 4u) | ((uint16_t)frac_16ths & 0x0Fu));
    return q;
}

static inline uint8_t zc_q8_4_int_part(ZcQ8_4 q) {
    return (uint8_t)((q.raw >> 4u) & 0xFFu);
}

static inline uint8_t zc_q8_4_frac_part(ZcQ8_4 q) {
    return (uint8_t)(q.raw & 0x0Fu);
}

static inline ZcQ8_4 zc_q8_4_add(ZcQ8_4 a, ZcQ8_4 b) {
    uint32_t sum = (uint32_t)(a.raw & 0x0FFFu) + (uint32_t)(b.raw & 0x0FFFu);
    if (sum > ZC_Q8_4_MAX) {
        sum = ZC_Q8_4_MAX;
    }
    ZcQ8_4 q;
    q.raw = (uint16_t)sum;
    return q;
}

static inline ZcQ8_4 zc_q8_4_sub(ZcQ8_4 a, ZcQ8_4 b) {
    uint16_t av = (uint16_t)(a.raw & 0x0FFFu);
    uint16_t bv = (uint16_t)(b.raw & 0x0FFFu);
    ZcQ8_4 q;
    q.raw = (av > bv) ? (uint16_t)(av - bv) : 0u;
    return q;
}

static inline ZcQ8_4 zc_q8_4_mul(ZcQ8_4 a, ZcQ8_4 b) {
    uint32_t prod = ((uint32_t)(a.raw & 0x0FFFu) * (uint32_t)(b.raw & 0x0FFFu)) >> 4u;
    if (prod > ZC_Q8_4_MAX) {
        prod = ZC_Q8_4_MAX;
    }
    ZcQ8_4 q;
    q.raw = (uint16_t)prod;
    return q;
}

/* 16-bit unsigned fixed-point: 12 integer bits + 4 fractional bits (0..4095.9375). */
typedef struct ZcQ12_4 {
    uint16_t raw;
} ZcQ12_4;

static inline ZcQ12_4 zc_q12_4_from_parts(uint16_t int_part, uint8_t frac_16ths) {
    ZcQ12_4 q;
    q.raw = (uint16_t)(((int_part & 0x0FFFu) << 4u) | ((uint16_t)frac_16ths & 0x0Fu));
    return q;
}

static inline ZcQ12_4 zc_q12_4_add(ZcQ12_4 a, ZcQ12_4 b) {
    uint32_t sum = (uint32_t)a.raw + (uint32_t)b.raw;
    if (sum > ZC_Q12_4_MAX) {
        sum = ZC_Q12_4_MAX;
    }
    ZcQ12_4 q;
    q.raw = (uint16_t)sum;
    return q;
}

static inline ZcQ12_4 zc_q12_4_sub(ZcQ12_4 a, ZcQ12_4 b) {
    ZcQ12_4 q;
    q.raw = (a.raw > b.raw) ? (uint16_t)(a.raw - b.raw) : 0u;
    return q;
}

static inline ZcQ12_4 zc_q12_4_mul(ZcQ12_4 a, ZcQ12_4 b) {
    uint32_t prod = ((uint32_t)a.raw * (uint32_t)b.raw) >> 4u;
    if (prod > ZC_Q12_4_MAX) {
        prod = ZC_Q12_4_MAX;
    }
    ZcQ12_4 q;
    q.raw = (uint16_t)prod;
    return q;
}

/*
 * 5-Byte Nintendo-Style Packed Entity (`ZcPackedEntity5`):
 *   u1 alive  (bit  0)      | u2 team  (bits 1..2)
 *   u10 hp    (bits 3..12)  | u3 state (bits 13..15)
 *   q8.4 x    (bits 16..27) | q8.4 y   (bits 28..39)
 * Total = 1 + 2 + 10 + 3 + 12 + 12 = 40 bits = 5 bytes (vs 16B C struct = 3.2x smaller!).
 */
typedef struct ZcPackedEntity5 {
    uint8_t bytes[5];
} ZcPackedEntity5;

_Static_assert(sizeof(ZcPackedEntity5) == 5u, "ZcPackedEntity5 must be strictly 5 bytes");

typedef struct ZcEntityFields {
    uint8_t  alive; /* 0..1 */
    uint8_t  team;  /* 0..3 */
    uint16_t hp;    /* 0..1023 */
    uint8_t  state; /* 0..7 */
    ZcQ8_4   x;     /* 12-bit q8.4 */
    ZcQ8_4   y;     /* 12-bit q8.4 */
} ZcEntityFields;

static inline ZcPackedEntity5 zc_entity5_pack(ZcEntityFields f) {
    uint16_t lo16 = (uint16_t)(((uint16_t)(f.alive & 1u))
                             | ((uint16_t)(f.team & 3u) << 1u)
                             | ((uint16_t)(f.hp & 0x03FFu) << 3u)
                             | ((uint16_t)(f.state & 7u) << 13u));
    uint32_t xy24 = (uint32_t)(f.x.raw & 0x0FFFu)
                  | ((uint32_t)(f.y.raw & 0x0FFFu) << 12u);
    ZcPackedEntity5 e;
    e.bytes[0] = (uint8_t)(lo16 & 0xFFu);
    e.bytes[1] = (uint8_t)((lo16 >> 8u) & 0xFFu);
    e.bytes[2] = (uint8_t)(xy24 & 0xFFu);
    e.bytes[3] = (uint8_t)((xy24 >> 8u) & 0xFFu);
    e.bytes[4] = (uint8_t)((xy24 >> 16u) & 0xFFu);
    return e;
}

static inline ZcEntityFields zc_entity5_unpack(ZcPackedEntity5 e) {
    uint16_t lo16 = (uint16_t)((uint16_t)e.bytes[0] | ((uint16_t)e.bytes[1] << 8u));
    uint32_t xy24 = (uint32_t)e.bytes[2]
                  | ((uint32_t)e.bytes[3] << 8u)
                  | ((uint32_t)e.bytes[4] << 16u);
    ZcEntityFields f;
    f.alive = (uint8_t)(lo16 & 1u);
    f.team  = (uint8_t)((lo16 >> 1u) & 3u);
    f.hp    = (uint16_t)((lo16 >> 3u) & 0x03FFu);
    f.state = (uint8_t)((lo16 >> 13u) & 7u);
    f.x.raw = (uint16_t)(xy24 & 0x0FFFu);
    f.y.raw = (uint16_t)((xy24 >> 12u) & 0x0FFFu);
    return f;
}

/* ============================================================================
 * 4C. Bipolar Opposing Arena (`ZcBipolarArena`: [ left >>>   <<< right ])
 * ============================================================================ */

typedef struct ZcBipolarArena {
    uint8_t *buf;
    size_t   cap;
    size_t   left_used;
    size_t   right_used;
} ZcBipolarArena;

static inline ZcBipolarArena zc_bipolar_empty(void) {
    ZcBipolarArena a;
    memset(&a, 0, sizeof(a));
    return a;
}

static inline bool zc_bipolar_init(ZcBipolarArena *a, uint8_t *buf, size_t cap) {
    if (a == NULL || (cap > 0u && buf == NULL)) {
        return false;
    }
    a->buf = buf;
    a->cap = cap;
    a->left_used = 0u;
    a->right_used = 0u;
    return true;
}

static inline size_t zc_bipolar_free_bytes(const ZcBipolarArena *a) {
    if (a == NULL || a->left_used + a->right_used > a->cap) {
        return 0u;
    }
    return a->cap - a->left_used - a->right_used;
}

static inline uint8_t *zc_bipolar_alloc_left(ZcBipolarArena *a, size_t size, size_t align) {
    if (a == NULL || a->buf == NULL) {
        return NULL;
    }
    if (align == 0u) {
        align = 1u;
    }
    if ((align & (align - 1u)) != 0u) {
        return NULL;
    }
    size_t mask = align - 1u;
    if (a->left_used > SIZE_MAX - mask) {
        return NULL;
    }
    size_t off = (a->left_used + mask) & ~mask;
    size_t right_boundary = a->cap - a->right_used;
    if (off > right_boundary || size > right_boundary - off) {
        return NULL;
    }
    a->left_used = off + size;
    return a->buf + off;
}

static inline uint8_t *zc_bipolar_alloc_right(ZcBipolarArena *a, size_t size, size_t align) {
    if (a == NULL || a->buf == NULL) {
        return NULL;
    }
    if (align == 0u) {
        align = 1u;
    }
    if ((align & (align - 1u)) != 0u) {
        return NULL;
    }
    size_t right_boundary = a->cap - a->right_used;
    if (size > right_boundary) {
        return NULL;
    }
    size_t raw_start = right_boundary - size;
    size_t start = raw_start & ~(align - 1u);
    if (start < a->left_used) {
        return NULL;
    }
    a->right_used = a->cap - start;
    return a->buf + start;
}

static inline void zc_bipolar_reset_left(ZcBipolarArena *a) {
    if (a != NULL) {
        a->left_used = 0u;
    }
}

static inline void zc_bipolar_reset_right(ZcBipolarArena *a) {
    if (a != NULL) {
        a->right_used = 0u;
    }
}

static inline void zc_bipolar_reset_all(ZcBipolarArena *a) {
    if (a != NULL) {
        a->left_used = 0u;
        a->right_used = 0u;
    }
}

/* ============================================================================
 * 4D. Zero-Stack O(1) Schorr-Waite Binary Tree Traversal
 * ============================================================================ */

#define ZC_SW_NONE ((int32_t)-1)

/*
 * Traverses a binary tree of arbitrary depth (verified up to depth 100,000+)
 * using 0 bytes of recursion stack (pure iterative link reversal).
 *
 * Preconditions:
 *   - `left[0..n)`, `right[0..n)` represent a valid rooted binary tree (no cycles,
 *     no shared child pointers) with missing children encoded as ZC_SW_NONE (-1).
 *   - `tag[0..n)` is zero-initialized.
 *
 * Postconditions:
 *   - Returns exact sum of `val[u]` over all nodes reachable from `root`.
 *   - Restores 100% of `left[0..n)`, `right[0..n)`, and `tag[0..n)` verbatim!
 */
static inline int64_t zc_schorr_waite_tree_sum(
    int32_t *left,
    int32_t *right,
    const int64_t *val,
    uint8_t *tag,
    size_t n,
    int32_t root)
{
    if (left == NULL || right == NULL || val == NULL || tag == NULL ||
        root < 0 || (size_t)root >= n) {
        return 0;
    }
    uint64_t sum = 0u;
    int32_t cur = root;
    int32_t prev = ZC_SW_NONE;
    bool from_child = false;

    for (;;) {
        if (!from_child) {
            sum += (uint64_t)val[cur];
            int32_t l = left[cur];
            if (l != ZC_SW_NONE) {
                left[cur] = prev;
                tag[cur] = 0u;
                prev = cur;
                cur = l;
            } else {
                int32_t r = right[cur];
                if (r != ZC_SW_NONE) {
                    right[cur] = prev;
                    tag[cur] = 1u;
                    prev = cur;
                    cur = r;
                } else {
                    from_child = true;
                }
            }
        } else {
            if (prev == ZC_SW_NONE) {
                break;
            }
            if (tag[prev] == 0u) {
                /* Returning from left child `cur` to parent `prev`. */
                int32_t grand = left[prev];
                left[prev] = cur;
                int32_t r = right[prev];
                if (r != ZC_SW_NONE) {
                    /* Swing from left to right child. */
                    right[prev] = grand;
                    tag[prev] = 1u;
                    cur = r;
                    from_child = false;
                } else {
                    cur = prev;
                    prev = grand;
                }
            } else {
                /* Returning from right child `cur` to parent `prev`. */
                int32_t grand = right[prev];
                right[prev] = cur;
                tag[prev] = 0u;
                cur = prev;
                prev = grand;
            }
        }
    }

    return (int64_t)sum;
}

/* ============================================================================
 * 5. PILLAR 5 (Wave 2) — PGM-Index (PVLDB 2020) 1-Pass Optimal PLA Index
 *    (`ZcPgmIndex`, `zc_pgm_build`, `zc_pgm_query`, `zc_pgm_lower_bound`)
 *
 *   Zero heap, zero float, zero `__int128`! Uses exact Q32.32 integer fixed-point
 *   slopes maintained via exact shrinking-cone interval intersection during a
 *   single O(n) pass. Guarantees exact window containment `[pos - eps, pos + eps]`
 *   for every indexed key! Certified in `lean4/ZcvidAiUltraMemV2Cert.lean`.
 * ============================================================================ */

typedef struct ZcPgmSegment {
    uint64_t key0;      /* First key covered by this segment */
    uint64_t slope_fp;  /* Q32.32 unsigned fixed-point slope (scaled by 2^32) */
    uint32_t intercept; /* Position index at key0 */
    uint32_t _pad;
} ZcPgmSegment;

typedef struct ZcPgmIndex {
    ZcPgmSegment *segments;
    size_t        num_segments;
    size_t        cap_segments;
    size_t        num_keys;
    uint32_t      eps;
} ZcPgmIndex;

/* Exact overflow-safe `min(cap, floor((a * b) / 2^32))` without `__int128`. */
static inline uint64_t zc_pgm_mul_shr32_sat(uint64_t a, uint64_t b, uint64_t cap) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32u;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32u;

    uint64_t sum = (a_lo * b_lo) >> 32u;
    uint64_t t1  = a_lo * b_hi;
    uint64_t t2  = a_hi * b_lo;

    if (t1 > UINT64_MAX - sum) {
        return cap;
    }
    sum += t1;
    if (t2 > UINT64_MAX - sum) {
        return cap;
    }
    sum += t2;

    if (a_hi != 0ULL && b_hi != 0ULL) {
        if (a_hi > (UINT64_MAX / b_hi)) {
            return cap;
        }
        uint64_t p3 = a_hi * b_hi;
        if (p3 > (UINT64_MAX >> 32u)) {
            return cap;
        }
        p3 <<= 32u;
        if (p3 > UINT64_MAX - sum) {
            return cap;
        }
        sum += p3;
    }
    return (sum > cap) ? cap : sum;
}

static inline ZcPgmIndex zc_pgm_empty(void) {
    ZcPgmIndex idx;
    memset(&idx, 0, sizeof(idx));
    return idx;
}

/* 1-pass optimal shrinking-cone PLA builder in exact integer Q32.32 arithmetic (0 heap, 0 float). */
static inline bool zc_pgm_build(
    ZcPgmIndex     *idx,
    const uint64_t *sorted_keys,
    size_t          n,
    uint32_t        eps,
    ZcPgmSegment   *seg_buf,
    size_t          seg_cap
) {
    if (idx == NULL || seg_buf == NULL || n == 0u || sorted_keys == NULL || seg_cap == 0u) {
        return false;
    }
    if (n > 0x7FFFFFFFu) {
        return false;
    }
    /* Validate sorted non-decreasing precondition before building. */
    for (size_t i = 1u; i < n; ++i) {
        if (sorted_keys[i] < sorted_keys[i - 1u]) {
            return false;
        }
    }

    size_t   seg_cnt = 0u;
    uint64_t key0    = sorted_keys[0];
    uint64_t y0      = 0ULL;
    uint64_t lo_fp   = 0ULL;
    uint64_t hi_fp   = UINT64_MAX;
    bool     has_slope = false;

    for (size_t i = 1u; i < n; ++i) {
        uint64_t k  = sorted_keys[i];
        uint64_t y  = (uint64_t)i;
        uint64_t dk = k - key0;
        bool     fits = false;
        uint64_t next_lo = lo_fp;
        uint64_t next_hi = hi_fp;

        if (dk == 0ULL) {
            fits = ((y - y0) <= (uint64_t)eps);
        } else {
            uint64_t dy_lo = (y > (y0 + (uint64_t)eps)) ? (y - y0 - (uint64_t)eps) : 0ULL;
            uint64_t dy_hi = (y - y0) + (uint64_t)eps;
            uint64_t new_lo = 0ULL;
            if (dy_lo > 0ULL) {
                uint64_t num_lo = dy_lo << 32u;
                new_lo = (num_lo / dk) + (((num_lo % dk) != 0ULL) ? 1ULL : 0ULL);
            }
            uint64_t num_hi = ((dy_hi + 1ULL) << 32u) - 1ULL;
            uint64_t new_hi = num_hi / dk;

            if (new_lo > next_lo) { next_lo = new_lo; }
            if (new_hi < next_hi) { next_hi = new_hi; }
            fits = (next_lo <= next_hi);
        }

        if (fits) {
            lo_fp = next_lo;
            hi_fp = next_hi;
            if (dk > 0ULL) {
                has_slope = true;
            }
        } else {
            if (seg_cnt >= seg_cap) {
                return false;
            }
            seg_buf[seg_cnt].key0      = key0;
            seg_buf[seg_cnt].slope_fp  = has_slope ? (lo_fp + ((hi_fp - lo_fp) >> 1u)) : 0ULL;
            seg_buf[seg_cnt].intercept = (uint32_t)y0;
            seg_buf[seg_cnt]._pad      = 0u;
            seg_cnt += 1u;

            key0      = k;
            y0        = y;
            lo_fp     = 0ULL;
            hi_fp     = UINT64_MAX;
            has_slope = false;
        }
    }

    if (seg_cnt >= seg_cap) {
        return false;
    }
    seg_buf[seg_cnt].key0      = key0;
    seg_buf[seg_cnt].slope_fp  = has_slope ? (lo_fp + ((hi_fp - lo_fp) >> 1u)) : 0ULL;
    seg_buf[seg_cnt].intercept = (uint32_t)y0;
    seg_buf[seg_cnt]._pad      = 0u;
    seg_cnt += 1u;

    idx->segments     = seg_buf;
    idx->num_segments = seg_cnt;
    idx->cap_segments = seg_cap;
    idx->num_keys     = n;
    idx->eps          = eps;
    return true;
}

/*
 * Predicts key rank `out_pos` and exact guaranteed search window `[out_lo, out_hi]`
 * (inclusive) with ZERO float arithmetic and ZERO heap allocation.
 */
static inline bool zc_pgm_query(
    const ZcPgmIndex *idx,
    uint64_t          key,
    size_t           *out_lo,
    size_t           *out_hi,
    size_t           *out_pos
) {
    if (idx == NULL || idx->segments == NULL || idx->num_segments == 0u || idx->num_keys == 0u) {
        return false;
    }
    size_t last_idx = idx->num_keys - 1u;
    size_t pos;

    if (key <= idx->segments[0].key0) {
        pos = 0u;
    } else {
        /* Binary search for rightmost segment with segments[s].key0 <= key. */
        size_t lo = 0u;
        size_t hi = idx->num_segments;
        while (lo + 1u < hi) {
            size_t mid = lo + ((hi - lo) >> 1u);
            if (idx->segments[mid].key0 <= key) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        const ZcPgmSegment *seg = &idx->segments[lo];
        uint64_t dk   = key - seg->key0;
        uint64_t step = zc_pgm_mul_shr32_sat(dk, seg->slope_fp, (uint64_t)last_idx);
        uint64_t pred = (uint64_t)seg->intercept + step;
        pos = (pred > (uint64_t)last_idx) ? last_idx : (size_t)pred;
    }

    size_t eps_s = (size_t)idx->eps;
    size_t w_lo  = (pos > eps_s) ? (pos - eps_s) : 0u;
    size_t w_hi  = ((last_idx - pos) > eps_s) ? (pos + eps_s) : last_idx;

    if (out_lo  != NULL) { *out_lo  = w_lo; }
    if (out_hi  != NULL) { *out_hi  = w_hi; }
    if (out_pos != NULL) { *out_pos = pos;  }
    return true;
}

/* Exact lower_bound (first index i with sorted_keys[i] >= key, or n) using PGM window. */
static inline size_t zc_pgm_lower_bound(
    const ZcPgmIndex *idx,
    const uint64_t   *sorted_keys,
    uint64_t          key
) {
    size_t w_lo = 0u;
    size_t w_hi = 0u;
    if (idx == NULL || sorted_keys == NULL || idx->num_keys == 0u) {
        return 0u;
    }
    if (key > sorted_keys[idx->num_keys - 1u]) {
        return idx->num_keys;
    }
    if (!zc_pgm_query(idx, key, &w_lo, &w_hi, NULL)) {
        return idx->num_keys;
    }
    /* Expand by 1 on upper side for absent keys strictly between two adjacent keys. */
    size_t hi_excl = (w_hi + 2u <= idx->num_keys) ? (w_hi + 2u) : idx->num_keys;
    size_t lo = w_lo;
    /* Guard for duplicate-key runs crossing segment boundaries */
    while (lo > 0u && sorted_keys[lo] >= key) {
        lo -= 1u;
    }
    if (sorted_keys[lo] < key && lo < hi_excl) {
        lo += 1u;
    }
    while (lo < hi_excl) {
        size_t mid = lo + ((hi_excl - lo) >> 1u);
        if (sorted_keys[mid] < key) {
            lo = mid + 1u;
        } else {
            hi_excl = mid;
        }
    }
    return lo;
}

/* ============================================================================
 * 6. PILLAR 6 (Wave 2) — FlatTape Contiguous DOM-Free Structural Array
 *    (`ZcFlatTape`, `zc_flattape_open_container`, `zc_flattape_close_container`,
 *     `zc_flattape_skip_subtree`)
 *
 *   Contiguous array of 16-byte nodes with bidirectional O(1) open <-> close
 *   integer jump offsets (zero pointers, zero DOM nodes, zero heap!).
 *   Certified in `lean4/ZcvidAiUltraMemV2Cert.lean`.
 * ============================================================================ */

typedef enum ZcFlatTapeKind {
    ZC_TAPE_NULL      = 0u,
    ZC_TAPE_BOOL      = 1u,
    ZC_TAPE_INT64     = 2u,
    ZC_TAPE_STRING    = 3u,
    ZC_TAPE_OPEN_OBJ  = 4u,
    ZC_TAPE_CLOSE_OBJ = 5u,
    ZC_TAPE_OPEN_ARR  = 6u,
    ZC_TAPE_CLOSE_ARR = 7u
} ZcFlatTapeKind;

typedef struct ZcFlatTapeNode {
    uint32_t kind;    /* ZcFlatTapeKind */
    uint32_t aux;     /* OPEN -> close_idx; CLOSE -> open_idx; scalar -> aux len/tag */
    uint64_t payload; /* scalar value / string offset / child count */
} ZcFlatTapeNode;

_Static_assert(sizeof(ZcFlatTapeNode) == 16u, "ZcFlatTapeNode must be strictly 16 bytes");

typedef struct ZcFlatTape {
    ZcFlatTapeNode *nodes;
    uint32_t       *open_stack;
    uint32_t        len;
    uint32_t        cap;
    uint32_t        depth;
    uint32_t        max_depth;
} ZcFlatTape;

static inline bool zc_flattape_init(
    ZcFlatTape     *tape,
    ZcFlatTapeNode *nodes_buf,
    uint32_t        cap,
    uint32_t       *open_stack_buf,
    uint32_t        max_depth
) {
    if (tape == NULL || nodes_buf == NULL || open_stack_buf == NULL ||
        cap == 0u || max_depth == 0u) {
        return false;
    }
    tape->nodes      = nodes_buf;
    tape->open_stack = open_stack_buf;
    tape->len        = 0u;
    tape->cap        = cap;
    tape->depth      = 0u;
    tape->max_depth  = max_depth;
    return true;
}

static inline bool zc_flattape_push_scalar(
    ZcFlatTape    *tape,
    ZcFlatTapeKind kind,
    uint32_t       aux,
    uint64_t       payload,
    uint32_t      *out_idx
) {
    if (tape == NULL || tape->nodes == NULL || tape->len >= tape->cap) {
        return false;
    }
    if (kind == ZC_TAPE_OPEN_OBJ || kind == ZC_TAPE_CLOSE_OBJ ||
        kind == ZC_TAPE_OPEN_ARR || kind == ZC_TAPE_CLOSE_ARR) {
        return false;
    }
    uint32_t idx = tape->len;
    tape->nodes[idx].kind    = (uint32_t)kind;
    tape->nodes[idx].aux     = aux;
    tape->nodes[idx].payload = payload;
    tape->len += 1u;
    if (out_idx != NULL) {
        *out_idx = idx;
    }
    return true;
}

static inline bool zc_flattape_open_container(
    ZcFlatTape *tape,
    bool        is_object,
    uint32_t   *out_open_idx
) {
    if (tape == NULL || tape->nodes == NULL || tape->open_stack == NULL) {
        return false;
    }
    if (tape->len >= tape->cap || tape->depth >= tape->max_depth) {
        return false;
    }
    uint32_t open_idx = tape->len;
    tape->nodes[open_idx].kind    = (uint32_t)(is_object ? ZC_TAPE_OPEN_OBJ : ZC_TAPE_OPEN_ARR);
    tape->nodes[open_idx].aux     = open_idx; /* Patched on close */
    tape->nodes[open_idx].payload = 0ULL;
    tape->open_stack[tape->depth] = open_idx;
    tape->depth += 1u;
    tape->len   += 1u;
    if (out_open_idx != NULL) {
        *out_open_idx = open_idx;
    }
    return true;
}

static inline bool zc_flattape_close_container(
    ZcFlatTape *tape,
    bool        is_object,
    uint32_t   *out_close_idx
) {
    if (tape == NULL || tape->nodes == NULL || tape->open_stack == NULL) {
        return false;
    }
    if (tape->depth == 0u || tape->len >= tape->cap) {
        return false;
    }
    uint32_t open_idx = tape->open_stack[tape->depth - 1u];
    uint32_t expected_open = (uint32_t)(is_object ? ZC_TAPE_OPEN_OBJ : ZC_TAPE_OPEN_ARR);
    if (tape->nodes[open_idx].kind != expected_open) {
        return false;
    }
    uint32_t close_idx = tape->len;
    tape->nodes[close_idx].kind    = (uint32_t)(is_object ? ZC_TAPE_CLOSE_OBJ : ZC_TAPE_CLOSE_ARR);
    tape->nodes[close_idx].aux     = open_idx;  /* O(1) backward jump close -> open */
    tape->nodes[close_idx].payload = (uint64_t)(close_idx - open_idx - 1u);
    tape->nodes[open_idx].aux      = close_idx; /* O(1) forward jump open -> close */
    tape->nodes[open_idx].payload  = (uint64_t)(close_idx - open_idx - 1u);
    tape->depth -= 1u;
    tape->len   += 1u;
    if (out_close_idx != NULL) {
        *out_close_idx = close_idx;
    }
    return true;
}

/* O(1) subtree skip: jumps directly from OPEN container to `close_idx + 1`, or `idx + 1` for scalars. */
static inline bool zc_flattape_skip_subtree(
    const ZcFlatTape *tape,
    uint32_t          idx,
    uint32_t         *out_next_idx
) {
    if (tape == NULL || tape->nodes == NULL || out_next_idx == NULL || idx >= tape->len) {
        return false;
    }
    uint32_t k = tape->nodes[idx].kind;
    if (k == (uint32_t)ZC_TAPE_OPEN_OBJ || k == (uint32_t)ZC_TAPE_OPEN_ARR) {
        uint32_t close_idx = tape->nodes[idx].aux;
        if (close_idx <= idx || close_idx >= tape->len) {
            return false;
        }
        *out_next_idx = close_idx + 1u;
        return true;
    }
    *out_next_idx = idx + 1u;
    return true;
}

static inline bool zc_flattape_is_balanced(const ZcFlatTape *tape) {
    if (tape == NULL || tape->nodes == NULL || tape->depth != 0u) {
        return false;
    }
    uint32_t open_cnt = 0u;
    uint32_t close_cnt = 0u;
    for (uint32_t i = 0u; i < tape->len; ++i) {
        uint32_t k = tape->nodes[i].kind;
        if (k == (uint32_t)ZC_TAPE_OPEN_OBJ || k == (uint32_t)ZC_TAPE_OPEN_ARR) {
            uint32_t c = tape->nodes[i].aux;
            uint32_t exp_c = (k == (uint32_t)ZC_TAPE_OPEN_OBJ)
                ? (uint32_t)ZC_TAPE_CLOSE_OBJ : (uint32_t)ZC_TAPE_CLOSE_ARR;
            if (c <= i || c >= tape->len || tape->nodes[c].kind != exp_c || tape->nodes[c].aux != i) {
                return false;
            }
            open_cnt += 1u;
        } else if (k == (uint32_t)ZC_TAPE_CLOSE_OBJ || k == (uint32_t)ZC_TAPE_CLOSE_ARR) {
            uint32_t o = tape->nodes[i].aux;
            uint32_t exp_o = (k == (uint32_t)ZC_TAPE_CLOSE_OBJ)
                ? (uint32_t)ZC_TAPE_OPEN_OBJ : (uint32_t)ZC_TAPE_OPEN_ARR;
            if (o >= i || tape->nodes[o].kind != exp_o || tape->nodes[o].aux != i) {
                return false;
            }
            close_cnt += 1u;
        }
    }
    return open_cnt == close_cnt;
}

/* ============================================================================
 * 7. PILLAR 7 (Wave 2) — 1-Lipschitz Continuous Proxy SDF Node
 *    (Galin 2025: `zc_sdf_proxy_eval`)
 *
 *   Bounds an expensive CSG subtree SDF `f_sub(p)` inside a cheap 1-Lipschitz
 *   bounding volume `V` (signed distance `d_V(p)`), with transition shell
 *   thickness `delta > 0` and continuous Lipschitz-safe blend `alpha(p)`:
 *     - For `d_V(p) >= delta`: skips `f_sub(p)` completely (0 subtree evals!),
 *       returning `f_proxy(p)`.
 *     - For `0 < d_V(p) < delta`: continuous 1-Lipschitz blend using
 *       `alpha(p) = clamp(d_V(p) / delta, 0, 1)` ->
 *       `max(f_proxy(p), min(f_sub(p), d_V(p) + (1 - alpha(p)) * delta))`.
 *     - For `d_V(p) <= 0`: `min(f_sub(p), delta - d_V(p))` (exact on surface
 *       `f_sub <= 0`, C0 continuous across `d_V = 0` & `d_V = delta`, globally
 *       1-Lipschitz everywhere for safe sphere tracing!).
 * ============================================================================ */

static inline float zc_sdf_sqrtf(float x) {
    if (x <= 0.0f) {
        return 0.0f;
    }
    uint32_t bits = 0u;
    memcpy(&bits, &x, sizeof(bits));
    uint32_t guess = (bits >> 1u) + 0x1FC00000u;
    float y = 0.0f;
    memcpy(&y, &guess, sizeof(y));
    y = 0.5f * (y + (x / y));
    y = 0.5f * (y + (x / y));
    y = 0.5f * (y + (x / y));
    y = 0.5f * (y + (x / y));
    return y;
}

static inline float zc_sdf_sphere(float px, float py, float pz,
                                  float cx, float cy, float cz, float radius) {
    float dx = px - cx;
    float dy = py - cy;
    float dz = pz - cz;
    return zc_sdf_sqrtf((dx * dx) + (dy * dy) + (dz * dz)) - radius;
}

typedef float (*zc_sdf_eval_fn)(float x, float y, float z, void *ctx);

typedef struct ZcSdfProxyNode {
    zc_sdf_eval_fn bounds_fn;  /* Cheap 1-Lipschitz bounding volume SDF d_V(p) */
    zc_sdf_eval_fn proxy_fn;   /* Optional 1-Lipschitz outer proxy (NULL => d_V(p)) */
    zc_sdf_eval_fn subtree_fn; /* Expensive CSG subtree SDF f_sub(p) contained in V */
    float          delta;      /* Transition shell thickness > 0 */
    void          *ctx;
} ZcSdfProxyNode;

static inline float zc_sdf_proxy_eval(
    const ZcSdfProxyNode *node,
    float                 x,
    float                 y,
    float                 z,
    bool                 *out_subtree_evaluated
) {
    if (out_subtree_evaluated != NULL) {
        *out_subtree_evaluated = false;
    }
    if (node == NULL || node->bounds_fn == NULL || node->subtree_fn == NULL || node->delta <= 0.0f) {
        return 0.0f;
    }
    float d_v = node->bounds_fn(x, y, z, node->ctx);
    float d_p = (node->proxy_fn != NULL) ? node->proxy_fn(x, y, z, node->ctx) : d_v;
    float alpha = d_v / node->delta;
    if (alpha < 0.0f) { alpha = 0.0f; }
    if (alpha > 1.0f) { alpha = 1.0f; }

    /* Strictly outside bounding shell: skip expensive CSG subtree completely! */
    if (alpha >= 1.0f) {
        return d_p;
    }

    if (out_subtree_evaluated != NULL) {
        *out_subtree_evaluated = true;
    }
    float d_sub = node->subtree_fn(x, y, z, node->ctx);

    if (alpha <= 0.0f) {
        /* Inside bounding volume V: exact zero-isosurface, continuous at d_V == 0, 1-Lipschitz. */
        float cap = node->delta - d_v;
        return (d_sub < cap) ? d_sub : cap;
    }

    /* Transition shell 0 < d_V < delta: continuous 1-Lipschitz Lipschitz-safe blend. */
    float env   = d_v + ((1.0f - alpha) * node->delta);
    float inner = (d_sub < env) ? d_sub : env;
    return (inner > d_p) ? inner : d_p;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_ULTRA_MEM_H */
