/*
 * zc_col.h - i64 column that only pays for the bytes its values need.
 *
 * Rows are cut in blocks of one OS page of rows. Each block stores
 * `base + delta` with deltas of 0, 1, 2, 4 or 8 bytes (0: every row equals
 * base). Page k of every block lives in region k, so region 0 is one dense
 * u8 array and the pages of the other regions are only materialised for the
 * blocks that grew. A block is widened in place, from its last row to its
 * first, and never narrows on its own.
 *
 * Measured against plain u64 / u8 columns in benchmarks/colonnes_adaptatives.
 *
 * Not thread-safe: a widening write moves every row of its block.
 * No heap allocator: memory comes from mmap / VirtualAlloc.
 */
#ifndef ZC_COL_H
#define ZC_COL_H

#if !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__SSE2__) || defined(_M_X64)
#  include <emmintrin.h>
#elif defined(__aarch64__)
#  include <arm_neon.h>
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <sys/mman.h>
#  if !defined(MAP_ANONYMOUS) && defined(MAP_ANON)
#    define MAP_ANONYMOUS MAP_ANON
#  endif
#  ifndef MAP_NORESERVE
#    define MAP_NORESERVE 0
#  endif
#endif

/* Rows per block = bytes of one page: 4 KiB on x86-64, up to 16 KiB on arm64. */
#ifndef ZC_COL_BLOCK_LOG2
#  if defined(__aarch64__) || defined(_M_ARM64)
#    define ZC_COL_BLOCK_LOG2 14
#  else
#    define ZC_COL_BLOCK_LOG2 12
#  endif
#endif
#define ZC_COL_BLOCK ((size_t)1 << ZC_COL_BLOCK_LOG2)
#define ZC_COL_MAX_ROWS ((uint64_t)1 << 32)

#define ZC_COL_OK 0
#define ZC_COL_EINVAL (-22)
#define ZC_COL_ENOMEM (-12)
#define ZC_COL_EFULL (-28)
#define ZC_COL_EBOUNDS (-34)
#define ZC_COL_EOVERFLOW (-75)

#if defined(__GNUC__) || defined(__clang__)
typedef uint16_t __attribute__((may_alias)) zc_col_u16;
typedef uint32_t __attribute__((may_alias)) zc_col_u32;
typedef uint64_t __attribute__((may_alias)) zc_col_u64;
#  define ZC_COL_FN static inline __attribute__((unused))
#else
typedef uint16_t zc_col_u16;
typedef uint32_t zc_col_u32;
typedef uint64_t zc_col_u64;
#  define ZC_COL_FN static inline
#endif

typedef struct ZcColMeta {
    int64_t base;    /* lower bound of the block; 0 when width is 8 */
    uint8_t width;   /* delta bytes: 0, 1, 2, 4 or 8 */
    uint8_t rebased; /* re-bases since the width last changed */
    uint8_t pad[6];
} ZcColMeta;

typedef struct ZcCol {
    uint8_t *data;   /* 8 regions of `blocks` pages */
    ZcColMeta *meta;
    void *map;       /* what to release */
    size_t map_len;
    uint64_t len;
    uint64_t max_rows;
    size_t blocks;
} ZcCol;

ZC_COL_FN uint64_t zc_col_mask(unsigned width) {
    return width >= 8u ? ~(uint64_t)0 : ((uint64_t)1 << (8u * width)) - 1u;
}

/* Byte `off` of block `b`: off / page selects the region. */
ZC_COL_FN uint8_t *zc_col_at(const ZcCol *c, size_t b, size_t off) {
    return c->data + (off >> ZC_COL_BLOCK_LOG2) * (c->blocks << ZC_COL_BLOCK_LOG2)
           + (b << ZC_COL_BLOCK_LOG2) + (off & (ZC_COL_BLOCK - 1u));
}

ZC_COL_FN uint64_t zc_col_read(const uint8_t *p, unsigned width, size_t j) {
    switch (width) {
    case 1: return p[j];
    case 2: return ((const zc_col_u16 *)(const void *)p)[j];
    case 4: return ((const zc_col_u32 *)(const void *)p)[j];
    case 8: return ((const zc_col_u64 *)(const void *)p)[j];
    default: return 0u;
    }
}

ZC_COL_FN void zc_col_write(uint8_t *p, unsigned width, size_t j, uint64_t x) {
    switch (width) {
    case 1: p[j] = (uint8_t)x; break;
    case 2: ((zc_col_u16 *)(void *)p)[j] = (uint16_t)x; break;
    case 4: ((zc_col_u32 *)(void *)p)[j] = (uint32_t)x; break;
    case 8: ((zc_col_u64 *)(void *)p)[j] = x; break;
    default: break;
    }
}

ZC_COL_FN uint64_t zc_col_delta(const ZcCol *c, size_t b, unsigned width, size_t j) {
    return width == 0u ? 0u : zc_col_read(zc_col_at(c, b, j * width), width, 0u);
}

/* Rows of block `b` that exist. */
ZC_COL_FN size_t zc_col_rows_in(const ZcCol *c, size_t b) {
    uint64_t first = (uint64_t)b << ZC_COL_BLOCK_LOG2;
    if (c->len <= first) return 0u;
    return c->len - first < ZC_COL_BLOCK ? (size_t)(c->len - first) : ZC_COL_BLOCK;
}

ZC_COL_FN int zc_col_open(ZcCol *c, uint64_t max_rows) {
    memset(c, 0, sizeof(*c));
    if (max_rows == 0u || max_rows > ZC_COL_MAX_ROWS ||
        max_rows > (uint64_t)(SIZE_MAX / 32u)) {
        return ZC_COL_EINVAL;
    }
    size_t blocks = (size_t)((max_rows + ZC_COL_BLOCK - 1u) >> ZC_COL_BLOCK_LOG2);
    size_t data_len = (blocks << ZC_COL_BLOCK_LOG2) * 8u;
    size_t meta_len = (blocks * sizeof(ZcColMeta) + ZC_COL_BLOCK - 1u) & ~(ZC_COL_BLOCK - 1u);
    size_t huge = (size_t)2u << 20;
    size_t map_len = huge + data_len + meta_len;
#if defined(_WIN32)
    uint8_t *m = (uint8_t *)VirtualAlloc(NULL, map_len, MEM_RESERVE, PAGE_NOACCESS);
    if (m == NULL) return ZC_COL_ENOMEM;
#else
    void *raw = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (raw == MAP_FAILED) return ZC_COL_ENOMEM;
    uint8_t *m = (uint8_t *)raw;
#endif
    c->map = m;
    c->map_len = map_len;
    c->data = m + ((huge - ((uintptr_t)m & (huge - 1u))) & (huge - 1u));
    c->meta = (ZcColMeta *)(void *)(c->data + data_len);
    c->max_rows = max_rows;
    c->blocks = blocks;
#if defined(_WIN32)
    if (VirtualAlloc(c->meta, meta_len, MEM_COMMIT, PAGE_READWRITE) == NULL) {
        VirtualFree(m, 0, MEM_RELEASE);
        memset(c, 0, sizeof(*c));
        return ZC_COL_ENOMEM;
    }
#elif defined(MADV_HUGEPAGE) && defined(MADV_NOHUGEPAGE)
    /* One huge page in an upper region would materialise 2 MiB for one wide block. */
    (void)madvise(c->data, data_len, MADV_NOHUGEPAGE);
    if (data_len / 8u >= huge) (void)madvise(c->data, (data_len / 8u) & ~(huge - 1u), MADV_HUGEPAGE);
#endif
    return ZC_COL_OK;
}

ZC_COL_FN void zc_col_close(ZcCol *c) {
    if (c->map != NULL) {
#if defined(_WIN32)
        VirtualFree(c->map, 0, MEM_RELEASE);
#else
        (void)munmap(c->map, c->map_len);
#endif
    }
    memset(c, 0, sizeof(*c));
}

/* Make the pages of block `b` usable up to `width` bytes per row. */
ZC_COL_FN bool zc_col_commit(ZcCol *c, size_t b, unsigned width) {
#if defined(_WIN32)
    for (unsigned k = 0u; k < width; ++k) {
        if (VirtualAlloc(zc_col_at(c, b, (size_t)k << ZC_COL_BLOCK_LOG2), ZC_COL_BLOCK,
                         MEM_COMMIT, PAGE_READWRITE) == NULL) {
            return false;
        }
    }
#else
    (void)c;
    (void)b;
    (void)width;
#endif
    return true;
}

/* Rewrite block `b` with a new base and a width at least as large, in place:
 * row i moves from byte i*old to byte i*new >= i*old, so go backwards. */
ZC_COL_FN void zc_col_recode(ZcCol *c, size_t b, unsigned width, int64_t base) {
    ZcColMeta *m = &c->meta[b];
    unsigned old = m->width;
    uint64_t shift = (uint64_t)m->base - (uint64_t)base;
    if (width != 0u) {
        for (size_t i = zc_col_rows_in(c, b); i-- > 0u;) {
            uint64_t d = zc_col_delta(c, b, old, i) + shift;
            zc_col_write(zc_col_at(c, b, i * width), width, 0u, d);
        }
    }
    m->width = (uint8_t)width;
    m->base = base;
}

/* `v` does not fit block `b`: take the real bounds, then a new base and width. */
ZC_COL_FN int zc_col_refit(ZcCol *c, size_t b, int64_t v) {
    ZcColMeta *m = &c->meta[b];
    size_t n = zc_col_rows_in(c, b);
    if (n == 0u) { /* first row of the block: a constant */
        m->base = v;
        m->width = 0u;
        return ZC_COL_OK;
    }
    int64_t lo = v, hi = v;
    for (size_t i = 0u; i < n; ++i) {
        int64_t x = (int64_t)((uint64_t)m->base + zc_col_delta(c, b, m->width, i));
        if (x < lo) lo = x;
        if (x > hi) hi = x;
    }
    uint64_t span = (uint64_t)hi - (uint64_t)lo;
    unsigned old = m->width;
    unsigned w = old == 0u ? 1u : old;
    while (w < 8u && span > zc_col_mask(w)) w *= 2u;
    /* After 8 re-bases at one width, ask for 1/8 of slack: a window that
     * drifts would otherwise be rewritten at every step. */
    if (w == old && m->rebased >= 8u && w < 8u && span > zc_col_mask(w) - zc_col_mask(w) / 8u) {
        w *= 2u;
    }
    if (!zc_col_commit(c, b, w)) return ZC_COL_ENOMEM;
    if (w != old) {
        m->rebased = 0u;
    } else if (m->rebased < 255u) {
        m->rebased++;
    }
    int64_t base = 0;
    if (w < 8u) {
        /* Centre the values in the window so both directions have room. */
        int64_t slack = (int64_t)((zc_col_mask(w) - span) / 2u);
        int64_t top = INT64_MAX - (int64_t)zc_col_mask(w);
        base = lo < INT64_MIN + slack ? INT64_MIN : lo - slack;
        if (base > top) base = top;
    }
    zc_col_recode(c, b, w, base);
    return ZC_COL_OK;
}

/* Write row `i`, `i < len` or the row being appended. */
ZC_COL_FN int zc_col_store(ZcCol *c, uint64_t i, int64_t v) {
    size_t b = (size_t)(i >> ZC_COL_BLOCK_LOG2);
    size_t j = (size_t)i & (ZC_COL_BLOCK - 1u);
    ZcColMeta *m = &c->meta[b];
    if (zc_col_rows_in(c, b) == 0u || (uint64_t)v - (uint64_t)m->base > zc_col_mask(m->width)) {
        int rc = zc_col_refit(c, b, v);
        if (rc != ZC_COL_OK) return rc;
    }
    if (m->width != 0u) {
        zc_col_write(zc_col_at(c, b, j * m->width), m->width, 0u,
                     (uint64_t)v - (uint64_t)m->base);
    }
    return ZC_COL_OK;
}

/* Rows a compiled loop takes at a time: they share one block and one page. */
#define ZC_COL_CHUNK 512u

/* Rows [first, first + n) as plain i64; `first` a multiple of ZC_COL_CHUNK,
 * n <= ZC_COL_CHUNK, all rows existing. The width is looked at once. */
ZC_COL_FN void zc_col_load(const ZcCol *c, uint64_t first, uint32_t n, int64_t *out) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    size_t j = (size_t)first & (ZC_COL_BLOCK - 1u);
    const ZcColMeta *m = &c->meta[b];
    uint64_t base = (uint64_t)m->base;
    const uint8_t *p = m->width == 0u ? c->data : zc_col_at(c, b, j * m->width);
    switch (m->width) {
    case 0:
        for (uint32_t i = 0u; i < n; ++i) out[i] = (int64_t)base;
        break;
    case 1:
        for (uint32_t i = 0u; i < n; ++i) out[i] = (int64_t)(base + p[i]);
        break;
    case 2:
        for (uint32_t i = 0u; i < n; ++i) out[i] = (int64_t)(base + ((const zc_col_u16 *)(const void *)p)[i]);
        break;
    case 4:
        for (uint32_t i = 0u; i < n; ++i) out[i] = (int64_t)(base + ((const zc_col_u32 *)(const void *)p)[i]);
        break;
    default:
        for (uint32_t i = 0u; i < n; ++i) out[i] = (int64_t)(base + ((const zc_col_u64 *)(const void *)p)[i]);
        break;
    }
}

/* Write back rows taken by zc_col_load: one test for all, then one typed loop. */
ZC_COL_FN int zc_col_save(ZcCol *c, uint64_t first, uint32_t n, const int64_t *in) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    size_t j = (size_t)first & (ZC_COL_BLOCK - 1u);
    const ZcColMeta *m = &c->meta[b];
    uint64_t base = (uint64_t)m->base;
    uint64_t any = 0u;
    for (uint32_t i = 0u; i < n; ++i) any |= (uint64_t)in[i] - base;
    if (any > zc_col_mask(m->width)) {
        /* some value left the window: store one by one, widening as needed */
        for (uint32_t i = 0u; i < n; ++i) {
            int rc = zc_col_store(c, first + i, in[i]);
            if (rc != ZC_COL_OK) return rc;
        }
        return ZC_COL_OK;
    }
    if (m->width == 0u) return ZC_COL_OK;
    uint8_t *p = zc_col_at(c, b, j * m->width);
    switch (m->width) {
    case 1:
        for (uint32_t i = 0u; i < n; ++i) p[i] = (uint8_t)((uint64_t)in[i] - base);
        break;
    case 2:
        for (uint32_t i = 0u; i < n; ++i) ((zc_col_u16 *)(void *)p)[i] = (uint16_t)((uint64_t)in[i] - base);
        break;
    case 4:
        for (uint32_t i = 0u; i < n; ++i) ((zc_col_u32 *)(void *)p)[i] = (uint32_t)((uint64_t)in[i] - base);
        break;
    default:
        for (uint32_t i = 0u; i < n; ++i) ((zc_col_u64 *)(void *)p)[i] = (uint64_t)in[i] - base;
        break;
    }
    return ZC_COL_OK;
}

/* Row `i` of a table column: `i` is an existing row or the next one. */
ZC_COL_FN int zc_col_put(ZcCol *c, uint64_t i, int64_t v) {
    if (i > c->len || i >= c->max_rows) return ZC_COL_EBOUNDS;
    int rc = zc_col_store(c, i, v);
    if (rc == ZC_COL_OK && i == c->len) c->len++;
    return rc;
}

ZC_COL_FN int zc_col_push(ZcCol *c, int64_t v) {
    if (c->len >= c->max_rows) return ZC_COL_EFULL;
    int rc = zc_col_store(c, c->len, v);
    if (rc == ZC_COL_OK) c->len++;
    return rc;
}

ZC_COL_FN int zc_col_set(ZcCol *c, uint64_t i, int64_t v) {
    return i < c->len ? zc_col_store(c, i, v) : ZC_COL_EBOUNDS;
}

ZC_COL_FN int zc_col_get(const ZcCol *c, uint64_t i, int64_t *out) {
    if (i >= c->len) {
        *out = 0;
        return ZC_COL_EBOUNDS;
    }
    size_t b = (size_t)(i >> ZC_COL_BLOCK_LOG2);
    const ZcColMeta *m = &c->meta[b];
    *out = (int64_t)((uint64_t)m->base
                     + zc_col_delta(c, b, m->width, (size_t)i & (ZC_COL_BLOCK - 1u)));
    return ZC_COL_OK;
}

/* Sum of n bytes, n at most one page. Compilers do not find this one alone. */
ZC_COL_FN uint64_t zc_col_sum_bytes(const uint8_t *p, size_t n) {
    uint64_t s = 0u;
    size_t i = 0u;
#if defined(__SSE2__) || defined(_M_X64)
    __m128i acc = _mm_setzero_si128();
    for (; i + 16u <= n; i += 16u) {
        __m128i v = _mm_loadu_si128((const __m128i *)(const void *)(p + i));
        acc = _mm_add_epi64(acc, _mm_sad_epu8(v, _mm_setzero_si128()));
    }
    uint64_t lane[2];
    _mm_storeu_si128((__m128i *)(void *)lane, acc);
    s = lane[0] + lane[1];
#elif defined(__aarch64__)
    uint32x4_t acc = vdupq_n_u32(0u);
    for (; i + 16u <= n; i += 16u) acc = vpadalq_u16(acc, vpaddlq_u8(vld1q_u8(p + i)));
    s = vaddlvq_u32(acc);
#endif
    for (; i < n; ++i) s += p[i];
    return s;
}

/* How many of n bytes exceed x. */
ZC_COL_FN uint64_t zc_col_count_bytes_gt(const uint8_t *p, size_t n, uint8_t x) {
    uint64_t s = 0u;
    size_t i = 0u;
#if defined(__SSE2__) || defined(_M_X64)
    __m128i vx = _mm_set1_epi8((char)x), one = _mm_set1_epi8(1), below = _mm_setzero_si128();
    for (; i + 16u <= n; i += 16u) {
        __m128i v = _mm_loadu_si128((const __m128i *)(const void *)(p + i));
        /* max(v, x) == x exactly when v <= x */
        __m128i le = _mm_and_si128(_mm_cmpeq_epi8(_mm_max_epu8(v, vx), vx), one);
        below = _mm_add_epi64(below, _mm_sad_epu8(le, _mm_setzero_si128()));
    }
    uint64_t lane[2];
    _mm_storeu_si128((__m128i *)(void *)lane, below);
    s = i - (lane[0] + lane[1]);
#elif defined(__aarch64__)
    uint8x16_t vx = vdupq_n_u8(x), one = vdupq_n_u8(1u);
    uint32x4_t acc = vdupq_n_u32(0u);
    for (; i + 16u <= n; i += 16u) {
        uint8x16_t gt = vandq_u8(vcgtq_u8(vld1q_u8(p + i), vx), one);
        acc = vpadalq_u16(acc, vpaddlq_u8(gt));
    }
    s = vaddlvq_u32(acc);
#endif
    for (; i < n; ++i) s += p[i] > x;
    return s;
}

/* Sum of the n deltas of one page; cannot overflow for widths 1, 2 and 4. */
ZC_COL_FN uint64_t zc_col_sum_page(const uint8_t *p, unsigned width, size_t n) {
    uint64_t s = 0u;
    if (width == 1u) {
        s = zc_col_sum_bytes(p, n);
    } else if (width == 2u) {
        const zc_col_u16 *q = (const zc_col_u16 *)(const void *)p;
        uint32_t t = 0u;
        for (size_t i = 0u; i < n; ++i) t += q[i];
        s = t;
    } else {
        const zc_col_u32 *q = (const zc_col_u32 *)(const void *)p;
        for (size_t i = 0u; i < n; ++i) s += q[i];
    }
    return s;
}

ZC_COL_FN bool zc_col_add_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) return false;
    *out = a + b;
    return true;
}

/* ---- Deciding for a whole chunk from its block's window ---------------------
 * A compiled loop asks these before it looks at the rows. Values of a block
 * narrower than 8 bytes lie in [base, base + mask]; that window never wraps. */

/* 0: no row of the block is in [lo, hi]; 1: every row is; 2: look at the rows. */
ZC_COL_FN int zc_col_match(const ZcCol *c, uint64_t first, int64_t lo, int64_t hi) {
    const ZcColMeta *m = &c->meta[first >> ZC_COL_BLOCK_LOG2];
    if (lo > hi) return 0;
    if (m->width >= 8u) return 2;
    int64_t top = (int64_t)((uint64_t)m->base + zc_col_mask(m->width));
    if (top < lo || m->base > hi) return 0;
    return m->base >= lo && top <= hi ? 1 : 2;
}

/* How many of rows [first, first + n) are in [lo, hi]; n <= ZC_COL_CHUNK,
 * `first` a multiple of ZC_COL_CHUNK. */
ZC_COL_FN uint64_t zc_col_count_in(const ZcCol *c, uint64_t first, uint32_t n, int64_t lo, int64_t hi) {
    int all = zc_col_match(c, first, lo, hi);
    if (all != 2) return all == 1 ? n : 0u;
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    size_t j = (size_t)first & (ZC_COL_BLOCK - 1u);
    const ZcColMeta *m = &c->meta[b];
    const uint8_t *p = zc_col_at(c, b, j * m->width);
    uint32_t hits = 0u;
    if (m->width >= 8u) {
        /* base is 0: v in [lo, hi] exactly when v - lo <= hi - lo, unsigned */
        const zc_col_u64 *q = (const zc_col_u64 *)(const void *)p;
        uint64_t span = (uint64_t)hi - (uint64_t)lo;
        for (uint32_t i = 0u; i < n; ++i) hits += q[i] - (uint64_t)lo <= span;
        return hits;
    }
    /* the same test on the deltas, with the bounds clipped to the window */
    uint64_t dlo = lo > m->base ? (uint64_t)lo - (uint64_t)m->base : 0u;
    uint64_t dhi = (uint64_t)hi - (uint64_t)m->base;
    if (dhi > zc_col_mask(m->width)) dhi = zc_col_mask(m->width);
    if (m->width == 1u) {
        uint64_t above = dlo == 0u ? n : zc_col_count_bytes_gt(p, n, (uint8_t)(dlo - 1u));
        uint64_t past = dhi >= 0xFFu ? 0u : zc_col_count_bytes_gt(p, n, (uint8_t)dhi);
        return above - past;
    }
    if (m->width == 2u) {
        const zc_col_u16 *q = (const zc_col_u16 *)(const void *)p;
        uint16_t a = (uint16_t)dlo, span = (uint16_t)(dhi - dlo);
        for (uint32_t i = 0u; i < n; ++i) hits += (uint16_t)(q[i] - a) <= span;
    } else {
        const zc_col_u32 *q = (const zc_col_u32 *)(const void *)p;
        uint32_t a = (uint32_t)dlo, span = (uint32_t)(dhi - dlo);
        for (uint32_t i = 0u; i < n; ++i) hits += q[i] - a <= span;
    }
    return hits;
}

/* A comparison with a constant, as the values it keeps: those in [lo, hi], or,
 * with `outside`, the others. Never empty between lo and hi. */
typedef struct ZcColRange {
    int64_t lo, hi;
    bool outside;
} ZcColRange;

#define ZC_COL_EQ 0
#define ZC_COL_NE 1
#define ZC_COL_LT 2
#define ZC_COL_LE 3
#define ZC_COL_GT 4
#define ZC_COL_GE 5

ZC_COL_FN ZcColRange zc_col_range(int op, int64_t k) {
    ZcColRange r = {k, k, op == ZC_COL_NE || op == ZC_COL_LT || op == ZC_COL_GT};
    if (op == ZC_COL_LE || op == ZC_COL_GT) r.lo = INT64_MIN;
    if (op == ZC_COL_GE || op == ZC_COL_LT) r.hi = INT64_MAX;
    return r;
}

ZC_COL_FN bool zc_col_in(ZcColRange r, int64_t v) {
    return ((uint64_t)v - (uint64_t)r.lo <= (uint64_t)r.hi - (uint64_t)r.lo) != r.outside;
}

/* zc_col_match and zc_col_count_in for a ZcColRange. */
ZC_COL_FN int zc_col_match_range(const ZcCol *c, uint64_t first, ZcColRange r) {
    int how = zc_col_match(c, first, r.lo, r.hi);
    return r.outside && how != 2 ? 1 - how : how;
}

ZC_COL_FN uint64_t zc_col_count_range(const ZcCol *c, uint64_t first, uint32_t n, ZcColRange r) {
    uint64_t inside = zc_col_count_in(c, first, n, r.lo, r.hi);
    return r.outside ? n - inside : inside;
}

/* Bits for zc_rt_i64_sum_fits: no value of the rows has a magnitude above the
 * highest power of two set in the result. From the window, or, for a block of
 * width 8, from the rows. */
ZC_COL_FN uint64_t zc_col_bits(const ZcCol *c, uint64_t first, uint32_t n) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    const ZcColMeta *m = &c->meta[b];
    uint64_t bits = 0u;
    if (m->width < 8u) {
        uint64_t lo = (uint64_t)m->base, hi = lo + zc_col_mask(m->width);
        return (lo ^ (lo + lo)) | (hi ^ (hi + hi));
    }
    const zc_col_u64 *q = (const zc_col_u64 *)(const void *)zc_col_at(c, b, ((size_t)first & (ZC_COL_BLOCK - 1u)) * 8u);
    for (uint32_t i = 0u; i < n; ++i) bits |= q[i] ^ (q[i] + q[i]);
    return bits;
}

/* Sum of the rows modulo 2^64: exact once zc_rt_i64_sum_fits has said so. */
ZC_COL_FN uint64_t zc_col_sum_chunk(const ZcCol *c, uint64_t first, uint32_t n) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    size_t j = (size_t)first & (ZC_COL_BLOCK - 1u);
    const ZcColMeta *m = &c->meta[b];
    unsigned w = m->width;
    if (w == 0u) return (uint64_t)m->base * n;
    const uint8_t *p = zc_col_at(c, b, j * w);
    if (w == 8u) {
        const zc_col_u64 *q = (const zc_col_u64 *)(const void *)p;
        uint64_t s = 0u;
        for (uint32_t i = 0u; i < n; ++i) s += q[i];
        return s;
    }
    return (uint64_t)m->base * n + zc_col_sum_page(p, w, n);
}

/* zc_col_sum_chunk and zc_col_bits together: a block of width 8 is read once. */
ZC_COL_FN uint64_t zc_col_sum_bits(const ZcCol *c, uint64_t first, uint32_t n, uint64_t *bits) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    if (c->meta[b].width < 8u) {
        *bits = zc_col_bits(c, first, n);
        return zc_col_sum_chunk(c, first, n);
    }
    const zc_col_u64 *q = (const zc_col_u64 *)(const void *)zc_col_at(c, b, ((size_t)first & (ZC_COL_BLOCK - 1u)) * 8u);
    uint64_t s = 0u, mag = 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        s += q[i];
        mag |= q[i] ^ (q[i] + q[i]);
    }
    *bits = mag;
    return s;
}

/* Adding `d` to every row of the block that holds `first` is only a new base:
 * true when its window, shifted, stays in i64. */
ZC_COL_FN bool zc_col_can_shift(const ZcCol *c, uint64_t first, int64_t d) {
    const ZcColMeta *m = &c->meta[first >> ZC_COL_BLOCK_LOG2];
    int64_t low, high;
    return m->width < 8u && zc_col_add_i64(m->base, d, &low) &&
           zc_col_add_i64(low, (int64_t)zc_col_mask(m->width), &high);
}

ZC_COL_FN void zc_col_shift(ZcCol *c, uint64_t first, int64_t d) {
    ZcColMeta *m = &c->meta[first >> ZC_COL_BLOCK_LOG2];
    m->base = (int64_t)((uint64_t)m->base + (uint64_t)d);
}

/* ---- Loops over two columns ------------------------------------------------ */

/* Rows [first, first + n) as i64, as zc_col_load, but a block of width 8 already
 * holds them: then the block's own memory is returned and nothing is copied.
 * A result that is not `buf` is written in place: do not save it. */
ZC_COL_FN int64_t *zc_col_rows(ZcCol *c, uint64_t first, uint32_t n, int64_t *buf) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    if (c->meta[b].width == 8u) {
        return (int64_t *)(void *)zc_col_at(c, b, ((size_t)first & (ZC_COL_BLOCK - 1u)) * 8u);
    }
    zc_col_load(c, first, n, buf);
    return buf;
}

/* An interval of i64, for one overflow test before a loop without tests. */
typedef struct ZcIv {
    int64_t lo, hi;
} ZcIv;

#define ZC_IV_ADD 0
#define ZC_IV_SUB 1
#define ZC_IV_MUL 2

ZC_COL_FN bool zc_col_sub_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) return false;
    *out = a - b;
    return true;
}

ZC_COL_FN bool zc_col_mul_i64(int64_t a, int64_t b, int64_t *out) {
#if defined(__GNUC__) || defined(__clang__)
    long long r;
    if (__builtin_mul_overflow((long long)a, (long long)b, &r)) return false;
    *out = (int64_t)r;
    return true;
#else
    if (a == 0 || b == 0) { *out = 0; return true; }
    if ((a == -1 && b == INT64_MIN) || (b == -1 && a == INT64_MIN)) return false;
    int64_t r = (int64_t)((uint64_t)a * (uint64_t)b);
    if (r / b != a) return false;
    *out = r;
    return true;
#endif
}

/* `a op b` for every a and b of the intervals. True when a loop may skip its
 * tests: nothing can overflow, or `wrap` says overflow wraps anyway. */
ZC_COL_FN bool zc_iv_op(int op, bool wrap, ZcIv a, ZcIv b, ZcIv *out) {
    bool ok;
    if (op == ZC_IV_ADD) {
        ok = zc_col_add_i64(a.lo, b.lo, &out->lo) && zc_col_add_i64(a.hi, b.hi, &out->hi);
    } else if (op == ZC_IV_SUB) {
        ok = zc_col_sub_i64(a.lo, b.hi, &out->lo) && zc_col_sub_i64(a.hi, b.lo, &out->hi);
    } else {
        int64_t p[4];
        ok = zc_col_mul_i64(a.lo, b.lo, &p[0]) && zc_col_mul_i64(a.lo, b.hi, &p[1]) &&
             zc_col_mul_i64(a.hi, b.lo, &p[2]) && zc_col_mul_i64(a.hi, b.hi, &p[3]);
        if (ok) {
            out->lo = out->hi = p[0];
            for (int i = 1; i < 4; ++i) {
                if (p[i] < out->lo) out->lo = p[i];
                if (p[i] > out->hi) out->hi = p[i];
            }
        }
    }
    if (!ok) { out->lo = INT64_MIN; out->hi = INT64_MAX; }
    return ok || wrap;
}

/* Where the rows `p` (from zc_col_rows) can lie: the window of a block of width
 * 1 or 2, else the highest power of two any of them reaches. */
ZC_COL_FN ZcIv zc_col_bounds(const ZcCol *c, uint64_t first, uint32_t n, const int64_t *p) {
    const ZcColMeta *m = &c->meta[first >> ZC_COL_BLOCK_LOG2];
    ZcIv r = {INT64_MIN, INT64_MAX};
    if (m->width <= 2u) {
        r.lo = m->base;
        r.hi = (int64_t)((uint64_t)m->base + zc_col_mask(m->width));
        return r;
    }
    uint64_t bits = 0u;
    for (uint32_t i = 0u; i < n; ++i) bits |= (uint64_t)p[i] ^ ((uint64_t)p[i] + (uint64_t)p[i]);
    bits |= bits >> 1; bits |= bits >> 2; bits |= bits >> 4;
    bits |= bits >> 8; bits |= bits >> 16; bits |= bits >> 32;
    uint64_t top = bits - (bits >> 1);
    if (top == 0u) top = 1u;
    if (top <= (uint64_t)INT64_MAX) { r.lo = -(int64_t)top; r.hi = (int64_t)top; }
    return r;
}

/* Bits for zc_rt_i64_sum_fits from a base and the OR of the deltas read: for a
 * width of 8 the OR is already over `v ^ (v + v)`. */
ZC_COL_FN uint64_t zc_col_delta_bits(int64_t base, uint64_t any, unsigned w) {
    if (w == 8u) return any;
    int64_t top;
    if (!zc_col_add_i64(base, (int64_t)any, &top)) top = INT64_MAX;
    uint64_t lo = (uint64_t)base, hi = (uint64_t)top;
    return (lo ^ (lo + lo)) | (hi ^ (hi + hi));
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((unused))
#endif
static const uint64_t zc_col_zeros[ZC_COL_CHUNK / 8u];

/* The deltas of rows from `first`; a block of width 0 reads as bytes of zero. */
ZC_COL_FN const void *zc_col_deltas(const ZcCol *c, uint64_t first, unsigned *w, int64_t *base) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    const ZcColMeta *m = &c->meta[b];
    *base = m->base;
    *w = m->width;
    if (m->width == 0u) { *w = 1u; return zc_col_zeros; }
    return zc_col_at(c, b, ((size_t)first & (ZC_COL_BLOCK - 1u)) * m->width);
}

#define ZC_COL_OR_NARROW(v) (v)
#define ZC_COL_OR_WIDE(v) ((v) ^ ((v) + (v)))

/* One loop per pair of widths, over the deltas: sums, sum of products, and the
 * same for the rows another column picks. Vectorized by the C compiler. */
#define ZC_COL_PAIRS(X) \
    X(1, uint8_t, 1, uint8_t, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint32_t) \
    X(1, uint8_t, 2, zc_col_u16, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint64_t) \
    X(1, uint8_t, 4, zc_col_u32, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint64_t) \
    X(1, uint8_t, 8, zc_col_u64, ZC_COL_OR_NARROW, ZC_COL_OR_WIDE, uint64_t) \
    X(2, zc_col_u16, 1, uint8_t, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint64_t) \
    X(2, zc_col_u16, 2, zc_col_u16, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint64_t) \
    X(2, zc_col_u16, 4, zc_col_u32, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint64_t) \
    X(2, zc_col_u16, 8, zc_col_u64, ZC_COL_OR_NARROW, ZC_COL_OR_WIDE, uint64_t) \
    X(4, zc_col_u32, 1, uint8_t, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint64_t) \
    X(4, zc_col_u32, 2, zc_col_u16, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint64_t) \
    X(4, zc_col_u32, 4, zc_col_u32, ZC_COL_OR_NARROW, ZC_COL_OR_NARROW, uint64_t) \
    X(4, zc_col_u32, 8, zc_col_u64, ZC_COL_OR_NARROW, ZC_COL_OR_WIDE, uint64_t) \
    X(8, zc_col_u64, 1, uint8_t, ZC_COL_OR_WIDE, ZC_COL_OR_NARROW, uint64_t) \
    X(8, zc_col_u64, 2, zc_col_u16, ZC_COL_OR_WIDE, ZC_COL_OR_NARROW, uint64_t) \
    X(8, zc_col_u64, 4, zc_col_u32, ZC_COL_OR_WIDE, ZC_COL_OR_NARROW, uint64_t) \
    X(8, zc_col_u64, 8, zc_col_u64, ZC_COL_OR_WIDE, ZC_COL_OR_WIDE, uint64_t)

typedef struct ZcColPair {
    uint64_t a, b, ab;     /* sums of the deltas and of their products */
    uint64_t any_a, any_b; /* for zc_col_delta_bits */
    uint64_t hits;
} ZcColPair;

#define ZC_COL_DOT(WA, TA, WB, TB, ORA, ORB, ACC) \
    ZC_COL_FN void zc_col_dot_##WA##_##WB(const void *pa, const void *pb, uint32_t n, ZcColPair *out) { \
        const TA *a = (const TA *)pa; \
        const TB *b = (const TB *)pb; \
        ACC sa = 0u, sb = 0u, sab = 0u; \
        TA oa = 0u; \
        TB ob = 0u; \
        for (uint32_t i = 0u; i < n; ++i) { \
            TA x = a[i]; \
            TB y = b[i]; \
            sa = (ACC)(sa + x); \
            sb = (ACC)(sb + y); \
            sab = (ACC)(sab + (ACC)x * (ACC)y); \
            oa = (TA)(oa | (TA)ORA(x)); \
            ob = (TB)(ob | (TB)ORB(y)); \
        } \
        out->a = sa; out->b = sb; out->ab = sab; out->any_a = oa; out->any_b = ob; \
    }

#define ZC_COL_WHERE(WA, TA, WB, TB, ORA, ORB, ACC) \
    ZC_COL_FN void zc_col_where_##WA##_##WB(const void *pa, const void *pb, uint32_t n, uint64_t lo, \
                                            uint64_t span, unsigned flip, ZcColPair *out) { \
        const TA *a = (const TA *)pa; \
        const TB *b = (const TB *)pb; \
        uint64_t sum = 0u; \
        uint32_t hits = 0u; \
        TB ob = 0u; \
        for (uint32_t i = 0u; i < n; ++i) { \
            unsigned hit = (unsigned)((TA)(a[i] - (TA)lo) <= (TA)span) ^ flip; \
            TB y = b[i]; \
            hits += hit; \
            sum += (TB)(y & (TB)(0u - (uint64_t)hit)); \
            ob = (TB)(ob | (TB)ORB(y)); \
        } \
        out->b = sum; out->any_b = ob; out->hits = hits; \
    }

ZC_COL_PAIRS(ZC_COL_DOT)
ZC_COL_PAIRS(ZC_COL_WHERE)

/* Sum of x * y over the rows, modulo 2^64, with each column's bits. */
ZC_COL_FN uint64_t zc_col_dot(const ZcCol *x, const ZcCol *y, uint64_t first, uint32_t n,
                              uint64_t *bits_x, uint64_t *bits_y) {
    unsigned wx, wy;
    int64_t bx, by;
    const void *px = zc_col_deltas(x, first, &wx, &bx);
    const void *py = zc_col_deltas(y, first, &wy, &by);
    ZcColPair r = {0u, 0u, 0u, 0u, 0u, 0u};
    switch (wx * 16u + wy) {
#define ZC_COL_CASE(WA, TA, WB, TB, ORA, ORB, ACC) case (WA) * 16u + (WB): zc_col_dot_##WA##_##WB(px, py, n, &r); break;
    ZC_COL_PAIRS(ZC_COL_CASE)
#undef ZC_COL_CASE
    default: break;
    }
    *bits_x = zc_col_delta_bits(bx, r.any_a, wx);
    *bits_y = zc_col_delta_bits(by, r.any_b, wy);
    return (uint64_t)bx * (uint64_t)by * n + (uint64_t)bx * r.b + (uint64_t)by * r.a + r.ab;
}

/* Sum of `v` over the rows where `cond` is in `r`, modulo 2^64, how many those
 * are, and bits for all the rows of `v`. */
ZC_COL_FN uint64_t zc_col_sum_where(const ZcCol *cond, ZcColRange r, const ZcCol *v, uint64_t first, uint32_t n,
                                    uint64_t *hits, uint64_t *bits) {
    unsigned wc, wv;
    int64_t bc, bv;
    const void *pc = zc_col_deltas(cond, first, &wc, &bc);
    const void *pv = zc_col_deltas(v, first, &wv, &bv);
    /* the comparison on the deltas of `cond`: a[i] - lo <= span, then flipped */
    uint64_t lo = (uint64_t)r.lo, span = (uint64_t)r.hi - (uint64_t)r.lo;
    unsigned flip = r.outside;
    int how = zc_col_match(cond, first, r.lo, r.hi);
    if (how != 2) {
        lo = 0u;
        span = UINT64_MAX;
        flip = (unsigned)((how == 1) == r.outside);
    } else if (wc < 8u) {
        uint64_t top = zc_col_mask(cond->meta[first >> ZC_COL_BLOCK_LOG2].width);
        uint64_t dlo = r.lo > bc ? (uint64_t)r.lo - (uint64_t)bc : 0u;
        uint64_t dhi = (uint64_t)r.hi - (uint64_t)bc;
        if (dhi > top) dhi = top;
        lo = dlo;
        span = dhi - dlo;
    }
    ZcColPair out = {0u, 0u, 0u, 0u, 0u, 0u};
    switch (wc * 16u + wv) {
#define ZC_COL_CASE(WA, TA, WB, TB, ORA, ORB, ACC) case (WA) * 16u + (WB): zc_col_where_##WA##_##WB(pc, pv, n, lo, span, flip, &out); break;
    ZC_COL_PAIRS(ZC_COL_CASE)
#undef ZC_COL_CASE
    default: break;
    }
    *hits = out.hits;
    *bits = zc_col_delta_bits(bv, out.any_b, wv);
    return (uint64_t)bv * out.hits + out.b;
}

/* Signed sum with one check per block instead of one per row (widths below 8).
 * ZC_COL_EOVERFLOW when a partial total leaves i64. */
ZC_COL_FN int zc_col_sum(const ZcCol *c, int64_t *out) {
    int64_t s = 0;
    *out = 0;
    for (size_t b = 0u; b < c->blocks; ++b) {
        size_t n = zc_col_rows_in(c, b);
        if (n == 0u) break;
        const ZcColMeta *m = &c->meta[b];
        unsigned w = m->width;
        if (w == 8u) {
            for (size_t i = 0u; i < n; ++i) {
                if (!zc_col_add_i64(s, (int64_t)zc_col_delta(c, b, 8u, i), &s)) {
                    return ZC_COL_EOVERFLOW;
                }
            }
            continue;
        }
        uint64_t e = 0u;
        size_t per = w == 0u ? 0u : ZC_COL_BLOCK / w;
        for (unsigned k = 0u; k < w; ++k) {
            size_t first = (size_t)k * per;
            if (first >= n) break;
            e += zc_col_sum_page(zc_col_at(c, b, (size_t)k << ZC_COL_BLOCK_LOG2), w,
                                 n - first < per ? n - first : per);
        }
        if (m->base > INT64_MAX / (int64_t)n || m->base < INT64_MIN / (int64_t)n) {
            return ZC_COL_EOVERFLOW;
        }
        int64_t t = m->base * (int64_t)n;
        if (!zc_col_add_i64(t, (int64_t)e, &t) || !zc_col_add_i64(s, t, &s)) {
            return ZC_COL_EOVERFLOW;
        }
    }
    *out = s;
    return ZC_COL_OK;
}

/* Rows whose value is greater than `t`. Blocks entirely above or below the
 * threshold are decided from their base and width without being read. */
ZC_COL_FN uint64_t zc_col_count_gt(const ZcCol *c, int64_t t) {
    uint64_t total = 0u;
    for (size_t b = 0u; b < c->blocks; ++b) {
        size_t n = zc_col_rows_in(c, b);
        if (n == 0u) break;
        const ZcColMeta *m = &c->meta[b];
        unsigned w = m->width;
        if (w == 8u) {
            for (size_t i = 0u; i < n; ++i) total += (int64_t)zc_col_delta(c, b, 8u, i) > t;
            continue;
        }
        if (t < m->base) {
            total += n;
            continue;
        }
        uint64_t u = (uint64_t)t - (uint64_t)m->base;
        if (u >= zc_col_mask(w)) continue;
        size_t per = ZC_COL_BLOCK / w; /* w == 0 never gets here: mask 0 */
        for (unsigned k = 0u; k < w; ++k) {
            size_t first = (size_t)k * per;
            if (first >= n) break;
            size_t cnt = n - first < per ? n - first : per;
            const uint8_t *p = zc_col_at(c, b, (size_t)k << ZC_COL_BLOCK_LOG2);
            uint32_t hits = 0u;
            if (w == 1u) {
                uint8_t x = (uint8_t)u;
                hits = (uint32_t)zc_col_count_bytes_gt(p, cnt, x);
            } else if (w == 2u) {
                const zc_col_u16 *q = (const zc_col_u16 *)(const void *)p;
                uint16_t x = (uint16_t)u;
                for (size_t i = 0u; i < cnt; ++i) hits += q[i] > x;
            } else {
                const zc_col_u32 *q = (const zc_col_u32 *)(const void *)p;
                uint32_t x = (uint32_t)u;
                for (size_t i = 0u; i < cnt; ++i) hits += q[i] > x;
            }
            total += hits;
        }
    }
    return total;
}

/* Add `d` to every row, or to none (ZC_COL_EOVERFLOW). A block whose window
 * stays inside i64 only moves its base. */
ZC_COL_FN int zc_col_add_all(ZcCol *c, int64_t d) {
    /* Pass 1: nothing is written until every row is known to fit. */
    for (size_t b = 0u; b < c->blocks; ++b) {
        size_t n = zc_col_rows_in(c, b);
        if (n == 0u) break;
        const ZcColMeta *m = &c->meta[b];
        int64_t low, high;
        if (m->width < 8u && zc_col_add_i64(m->base, d, &low) &&
            zc_col_add_i64(low, (int64_t)zc_col_mask(m->width), &high)) {
            continue;
        }
        for (size_t i = 0u; i < n; ++i) {
            int64_t x = (int64_t)((uint64_t)m->base + zc_col_delta(c, b, m->width, i));
            if (!zc_col_add_i64(x, d, &x)) return ZC_COL_EOVERFLOW;
        }
    }
    /* Pass 2 */
    for (size_t b = 0u; b < c->blocks; ++b) {
        size_t n = zc_col_rows_in(c, b);
        if (n == 0u) break;
        ZcColMeta *m = &c->meta[b];
        int64_t low, high;
        if (m->width < 8u) {
            if (zc_col_add_i64(m->base, d, &low) &&
                zc_col_add_i64(low, (int64_t)zc_col_mask(m->width), &high)) {
                m->base = low;
                continue;
            }
            /* The window would leave i64: store this block as plain i64. */
            if (!zc_col_commit(c, b, 8u)) return ZC_COL_ENOMEM;
            zc_col_recode(c, b, 8u, 0);
        }
        for (size_t i = 0u; i < n; ++i) {
            uint8_t *p = zc_col_at(c, b, i * 8u);
            zc_col_write(p, 8u, 0u, zc_col_read(p, 8u, 0u) + (uint64_t)d);
        }
    }
    return ZC_COL_OK;
}

/* Bytes of value storage the blocks currently use. */
ZC_COL_FN uint64_t zc_col_bytes(const ZcCol *c) {
    uint64_t total = 0u;
    for (size_t b = 0u; b < c->blocks; ++b) {
        if (zc_col_rows_in(c, b) == 0u) break;
        total += (uint64_t)c->meta[b].width << ZC_COL_BLOCK_LOG2;
    }
    return total;
}

#endif /* ZC_COL_H */
