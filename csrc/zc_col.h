/*
 * zc_col.h - i64, i32 or u32 column that only pays for the bytes its values need.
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
    uint8_t bounded; /* `lo` and `hi` are right: no row was written since */
    uint32_t lo, hi; /* least and greatest delta, for a width below 8 */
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
    int64_t tmin, tmax; /* the limits of the column's type */
    unsigned widest;    /* bytes of that type: 4 or 8 */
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
    c->tmin = INT64_MIN;
    c->tmax = INT64_MAX;
    c->widest = 8u;
#if defined(_WIN32)
    if (VirtualAlloc(c->meta, meta_len, MEM_COMMIT, PAGE_READWRITE) == NULL) {
        VirtualFree(m, 0, MEM_RELEASE);
        memset(c, 0, sizeof(*c));
        return ZC_COL_ENOMEM;
    }
#elif defined(MADV_HUGEPAGE) && defined(MADV_NOHUGEPAGE)
    /* One huge page in an upper region would materialise 2 MiB for one wide block.
     * Region 0 asks for huge pages only once it has filled one: zc_col_grown. */
    (void)madvise(c->data, data_len, MADV_NOHUGEPAGE);
#endif
    return ZC_COL_OK;
}

/* The values are i32 or u32: no block ever takes more than 4 bytes a row. */
ZC_COL_FN void zc_col_limit(ZcCol *c, int64_t tmin, int64_t tmax) {
    c->tmin = tmin;
    c->tmax = tmax;
    c->widest = 4u;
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
    m->bounded = 0u;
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
    if (w == old && m->rebased >= 8u && w < c->widest && span > zc_col_mask(w) - zc_col_mask(w) / 8u) {
        w *= 2u;
    }
    if (!zc_col_commit(c, b, w)) return ZC_COL_ENOMEM;
    if (w != old) {
        m->rebased = 0u;
    } else if (m->rebased < 255u) {
        m->rebased++;
    }
    int64_t base = 0;
    if (w == 4u && c->widest == 4u) {
        base = c->tmin; /* the whole type: this block is never re-based again */
    } else if (w < 8u) {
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
    m->bounded = 0u;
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
    ZcColMeta *m = &c->meta[b];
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
    m->bounded = 0u;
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

/* One more row. Asking for huge pages at open would cost up to 2 MiB to every
 * large column that stays nearly empty; 2 Mi rows have touched that much. */
ZC_COL_FN void zc_col_grown(ZcCol *c) {
    c->len++;
#if !defined(_WIN32) && defined(MADV_HUGEPAGE) && defined(MADV_NOHUGEPAGE)
    if (c->len == ((uint64_t)2u << 20)) {
        size_t region = (c->blocks << ZC_COL_BLOCK_LOG2) & ~(((size_t)2u << 20) - 1u);
        if (region != 0u) (void)madvise(c->data, region, MADV_HUGEPAGE);
    }
#endif
}

/* Row `i` of a table column: `i` is an existing row or the next one. */
ZC_COL_FN int zc_col_put(ZcCol *c, uint64_t i, int64_t v) {
    if (i > c->len || i >= c->max_rows) return ZC_COL_EBOUNDS;
    int rc = zc_col_store(c, i, v);
    if (rc == ZC_COL_OK && i == c->len) zc_col_grown(c);
    return rc;
}

ZC_COL_FN int zc_col_push(ZcCol *c, int64_t v) {
    if (c->len >= c->max_rows) return ZC_COL_EFULL;
    int rc = zc_col_store(c, c->len, v);
    if (rc == ZC_COL_OK) zc_col_grown(c);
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

/* ---- `+= d` on a whole block --------------------------------------------- */

/* Least and greatest delta of the rows of a block narrower than 8 bytes, read
 * once after writes: a base that moves leaves them right. */
ZC_COL_FN void zc_col_bound(ZcCol *c, size_t b) {
    ZcColMeta *m = &c->meta[b];
    size_t n = zc_col_rows_in(c, b), w = m->width;
    uint32_t lo = UINT32_MAX, hi = 0u;
    if (w == 0u) lo = 0u;
    for (size_t at = 0u; at < n * w; at += ZC_COL_BLOCK) {
        size_t rows = (n * w - at < ZC_COL_BLOCK ? n * w - at : ZC_COL_BLOCK) / w;
        const uint8_t *p = zc_col_at(c, b, at);
        if (w == 1u) {
            for (size_t i = 0u; i < rows; ++i) {
                lo = p[i] < lo ? p[i] : lo;
                hi = p[i] > hi ? p[i] : hi;
            }
        } else if (w == 2u) {
            const zc_col_u16 *q = (const zc_col_u16 *)(const void *)p;
            for (size_t i = 0u; i < rows; ++i) {
                lo = q[i] < lo ? q[i] : lo;
                hi = q[i] > hi ? q[i] : hi;
            }
        } else {
            const zc_col_u32 *q = (const zc_col_u32 *)(const void *)p;
            for (size_t i = 0u; i < rows; ++i) {
                lo = q[i] < lo ? q[i] : lo;
                hi = q[i] > hi ? q[i] : hi;
            }
        }
    }
    m->lo = lo;
    m->hi = hi;
    m->bounded = 1u;
}

/* Add `d`, modulo the width, to every delta of a block of width 4 or 8, a page
 * at a time. For width 8 the result has its top bit set if a row overflowed
 * i64: base is 0 there, so the deltas are the values. */
ZC_COL_FN uint64_t zc_col_add_deltas(ZcCol *c, size_t b, uint64_t d) {
    ZcColMeta *m = &c->meta[b];
    size_t n = zc_col_rows_in(c, b), w = m->width;
    uint64_t out = 0u;
    m->bounded = 0u;
    for (size_t at = 0u; at < n * w; at += ZC_COL_BLOCK) {
        size_t rows = (n * w - at < ZC_COL_BLOCK ? n * w - at : ZC_COL_BLOCK) / w;
        uint8_t *p = zc_col_at(c, b, at);
        if (w == 8u) {
            zc_col_u64 *q = (zc_col_u64 *)(void *)p;
            for (size_t i = 0u; i < rows; ++i) {
                uint64_t a = q[i], r = a + d;
                out |= (r ^ a) & (r ^ d); /* the sign flipped away from both */
                q[i] = r;
            }
        } else {
            zc_col_u32 *q = (zc_col_u32 *)(void *)p;
            for (size_t i = 0u; i < rows; ++i) q[i] += (uint32_t)d;
        }
    }
    return out;
}

/* Every value of the block stays in the column's type once `d` is added. */
ZC_COL_FN bool zc_col_stays(ZcCol *c, size_t b, int64_t d) {
    ZcColMeta *m = &c->meta[b];
    if (m->width >= 8u) return false;
    if (c->widest == 8u) return zc_col_can_shift(c, (uint64_t)b << ZC_COL_BLOCK_LOG2, d);
    /* 32-bit values and steps: no sum here leaves i64 */
    if (!m->bounded) zc_col_bound(c, b);
    return m->base + (int64_t)m->lo + d >= c->tmin && m->base + (int64_t)m->hi + d <= c->tmax;
}

/* A checked `+= d` on the block that holds `first`, in two steps, so that a
 * loop over several columns changes all of them or none. The first answers 0: a
 * row may overflow and nothing changed; 1: no row does; 2: no row does and `d`
 * is already added (a block of i64 values on 8 bytes). */
ZC_COL_FN int zc_col_try_add(ZcCol *c, uint64_t first, int64_t d) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    if (c->meta[b].width == 8u) {
        if ((zc_col_add_deltas(c, b, (uint64_t)d) >> 63) == 0u) return 2;
        (void)zc_col_add_deltas(c, b, 0u - (uint64_t)d);
        return 0;
    }
    return zc_col_stays(c, b, d) ? 1 : 0;
}

ZC_COL_FN void zc_col_add_commit(ZcCol *c, uint64_t first, int64_t d, int how) {
    if (how == 1) zc_col_shift(c, first, d);
}

ZC_COL_FN void zc_col_add_undo(ZcCol *c, uint64_t first, int64_t d, int how) {
    if (how == 2) (void)zc_col_add_deltas(c, (size_t)(first >> ZC_COL_BLOCK_LOG2), 0u - (uint64_t)d);
}

/* `+= d` wrapping at the type. A block that already spans the whole type adds to
 * its deltas, which wraps as the values do; else a new base where no value
 * wraps, else the block is first re-coded over the whole type. False when the
 * pages cannot be committed. */
ZC_COL_FN bool zc_col_wrap_add(ZcCol *c, uint64_t first, int64_t d) {
    size_t b = (size_t)(first >> ZC_COL_BLOCK_LOG2);
    ZcColMeta *m = &c->meta[b];
    int64_t whole = c->widest == 8u ? 0 : c->tmin;
    if (m->width != c->widest || m->base != whole) {
        if (zc_col_stays(c, b, d)) {
            zc_col_shift(c, first, d);
            return true;
        }
        if (!zc_col_commit(c, b, c->widest)) return false;
        zc_col_recode(c, b, c->widest, whole);
        m->rebased = 0u;
    }
    (void)zc_col_add_deltas(c, b, (uint64_t)d);
    return true;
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

/* Bits for zc_rt_i64_sum_fits from a base and the OR of the deltas read, which
 * are below 2^32. */
ZC_COL_FN uint64_t zc_col_delta_bits(int64_t base, uint64_t any) {
    uint64_t lo = (uint64_t)base, hi = (uint64_t)base + any;
    /* the OR may pass the window: its top is then the end of i64 */
    if (base >= 0 && hi > (uint64_t)INT64_MAX) hi = (uint64_t)INT64_MAX;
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

/* Whether the rows from `first` take less than 8 bytes each. */
ZC_COL_FN bool zc_col_narrow(const ZcCol *c, uint64_t first) {
    return c->meta[first >> ZC_COL_BLOCK_LOG2].width < 8u;
}

/* One loop per pair of narrow widths, over the deltas, for the sum of one column
 * over the rows another one picks. Vectorized by the C compiler. There is no
 * pair with a width of 8: a plain loop that branches is faster there. */
#define ZC_COL_PAIRS(X) \
    X(1, uint8_t, 1, uint8_t) X(1, uint8_t, 2, zc_col_u16) X(1, uint8_t, 4, zc_col_u32) \
    X(2, zc_col_u16, 1, uint8_t) X(2, zc_col_u16, 2, zc_col_u16) X(2, zc_col_u16, 4, zc_col_u32) \
    X(4, zc_col_u32, 1, uint8_t) X(4, zc_col_u32, 2, zc_col_u16) X(4, zc_col_u32, 4, zc_col_u32)

#define ZC_COL_WHERE(WA, TA, WB, TB) \
    ZC_COL_FN void zc_col_where_##WA##_##WB(const void *pa, const void *pb, uint32_t n, uint64_t lo, \
                                            uint64_t span, unsigned flip, uint64_t *out) { \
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
            ob = (TB)(ob | y); \
        } \
        out[0] = sum; out[1] = ob; out[2] = hits; \
    }

ZC_COL_PAIRS(ZC_COL_WHERE)

/* Sum of `v` over the rows where `cond` is in `r`, modulo 2^64, how many those
 * are, and bits for all the rows of `v`. Both columns are zc_col_narrow. */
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
    } else {
        uint64_t top = zc_col_mask(cond->meta[first >> ZC_COL_BLOCK_LOG2].width);
        uint64_t dlo = r.lo > bc ? (uint64_t)r.lo - (uint64_t)bc : 0u;
        uint64_t dhi = (uint64_t)r.hi - (uint64_t)bc;
        if (dhi > top) dhi = top;
        lo = dlo;
        span = dhi - dlo;
    }
    uint64_t out[3] = {0u, 0u, 0u}; /* sum of deltas, OR, rows picked */
    switch (wc * 16u + wv) {
#define ZC_COL_CASE(WA, TA, WB, TB) case (WA) * 16u + (WB): zc_col_where_##WA##_##WB(pc, pv, n, lo, span, flip, out); break;
    ZC_COL_PAIRS(ZC_COL_CASE)
#undef ZC_COL_CASE
    default: break;
    }
    *hits = out[2];
    *bits = zc_col_delta_bits(bv, out[1]);
    return (uint64_t)bv * out[2] + out[0];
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
