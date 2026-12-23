/* zc_module_cjo.h — Zero-Copy Binary Module Interface Cache (`.zcm`, ISO C11)
 *
 * Inspired by Huawei Cangjie's FlatBuffers `.cjo` module interface cache:
 *   - Pure C11, zero heap allocation, zero raw pointers inside buffers.
 *   - Strict-aliasing safe: all reads/writes use `memcpy` + `_Alignas(8)`.
 *   - Relative `uint32_t` offsets validated in strict linear O(n) time by
 *     `zc_zcm_validate()`, with overflow-safe range checks matching the
 *     Lean 4.36.0 proof `ZcvidCangjieHarvestProof.lean`.
 *   - Stores SHA-256 source/dependency fingerprint, optional ZcCapsule v3
 *     digest, exported symbols, `#[repr(C)]` layout descriptors, escape
 *     analysis allocation-tier summaries, string table, and optional payload.
 *   - IEEE CRC-32 integrity check over header (excluding checksum field) and body.
 */
#ifndef ZC_MODULE_CJO_H
#define ZC_MODULE_CJO_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_ZCM_MAGIC          UINT32_C(0x004D435A) /* "ZCM\0" LE */
#define ZC_ZCM_VERSION        ((uint16_t)1u)
#define ZC_ZCM_HEADER_SIZE    128u
#define ZC_ZCM_SYMBOL_SIZE    24u
#define ZC_ZCM_LAYOUT_SIZE    24u
#define ZC_ZCM_ESCAPE_SIZE    16u
#define ZC_ZCM_CRC_OFFSET     124u

/* Module flags */
#define ZC_ZCM_FLAG_CLOSED_WORLD    ((uint16_t)(1u << 0))
#define ZC_ZCM_FLAG_HAS_CAPSULE     ((uint16_t)(1u << 1))
#define ZC_ZCM_HEADER_FLAGS_MASK    ((uint16_t)(ZC_ZCM_FLAG_CLOSED_WORLD | ZC_ZCM_FLAG_HAS_CAPSULE))

/* Symbol kinds */
#define ZC_ZCM_SYM_FN               UINT32_C(1)
#define ZC_ZCM_SYM_STRUCT           UINT32_C(2)
#define ZC_ZCM_SYM_CONST            UINT32_C(3)
#define ZC_ZCM_SYM_TRAIT_IMPL       UINT32_C(4)

/* Symbol flags */
#define ZC_ZCM_SYM_FLAG_EXPORTED    UINT32_C(1u << 0)
#define ZC_ZCM_SYM_FLAG_FINAL       UINT32_C(1u << 1)
#define ZC_ZCM_SYM_FLAG_PURE        UINT32_C(1u << 2)
#define ZC_ZCM_SYM_FLAG_INLINE_HINT UINT32_C(1u << 3)
#define ZC_ZCM_SYM_FLAG_SINGLE_IMPL UINT32_C(1u << 4)
#define ZC_ZCM_SYM_FLAGS_MASK \
    (ZC_ZCM_SYM_FLAG_EXPORTED | ZC_ZCM_SYM_FLAG_FINAL | ZC_ZCM_SYM_FLAG_PURE | \
     ZC_ZCM_SYM_FLAG_INLINE_HINT | ZC_ZCM_SYM_FLAG_SINGLE_IMPL)

/* Layout repr flags */
#define ZC_ZCM_LAYOUT_REPR_C        UINT32_C(1u << 0)
#define ZC_ZCM_LAYOUT_PACKED        UINT32_C(1u << 1)
#define ZC_ZCM_LAYOUT_TRIVIAL_COPY  UINT32_C(1u << 2)
#define ZC_ZCM_LAYOUT_NO_RAW_PTR    UINT32_C(1u << 3)
#define ZC_ZCM_LAYOUT_REPR_FLAGS_MASK \
    (ZC_ZCM_LAYOUT_REPR_C | ZC_ZCM_LAYOUT_PACKED | \
     ZC_ZCM_LAYOUT_TRIVIAL_COPY | ZC_ZCM_LAYOUT_NO_RAW_PTR)

/* Escape analysis allocation tiers (Zero-GC) */
#define ZC_ZCM_ESC_NO_ESCAPE        UINT32_C(0) /* Stack / SROA */
#define ZC_ZCM_ESC_ARG_ESCAPE       UINT32_C(1) /* Caller linear AARA arena */
#define ZC_ZCM_ESC_GLOBAL_ESCAPE    UINT32_C(2) /* Lock-free generational slab */

#define ZC_ZCM_ESC_FLAG_SROA_OK     UINT32_C(1u << 0)
#define ZC_ZCM_ESC_FLAG_ZERO_LEAK   UINT32_C(1u << 1)
#define ZC_ZCM_ESC_FLAGS_MASK       (ZC_ZCM_ESC_FLAG_SROA_OK | ZC_ZCM_ESC_FLAG_ZERO_LEAK)

/* Validation status codes */
typedef enum ZcZcmStatus {
    ZC_ZCM_OK                 = 0,
    ZC_ZCM_ERR_NULL           = 1,
    ZC_ZCM_ERR_TOO_SMALL      = 2,
    ZC_ZCM_ERR_BAD_MAGIC      = 3,
    ZC_ZCM_ERR_BAD_VERSION    = 4,
    ZC_ZCM_ERR_BAD_SIZE       = 5,
    ZC_ZCM_ERR_BAD_RESERVED   = 6,
    ZC_ZCM_ERR_BAD_ALIGN      = 7,
    ZC_ZCM_ERR_OOB_RANGE      = 8,
    ZC_ZCM_ERR_BAD_CRC        = 9,
    ZC_ZCM_ERR_BAD_SYMBOL     = 10,
    ZC_ZCM_ERR_BAD_LAYOUT     = 11,
    ZC_ZCM_ERR_BAD_ESCAPE     = 12,
    ZC_ZCM_ERR_BAD_STRING     = 13,
    ZC_ZCM_ERR_OVERLAP        = 14
} ZcZcmStatus;

/* On-disk / zero-copy layout structs (read via memcpy; never cast raw ptrs). */
typedef struct ZcZcmHeader {
    uint32_t magic;
    uint16_t version;
    uint16_t flags;
    uint32_t total_size;
    uint32_t section_align;
    uint8_t  source_sha256[32];
    uint8_t  capsule_sha256[32];
    uint32_t symbols_off;
    uint32_t symbols_count;
    uint32_t layouts_off;
    uint32_t layouts_count;
    uint32_t escapes_off;
    uint32_t escapes_count;
    uint32_t strtab_off;
    uint32_t strtab_size;
    uint32_t payload_off;
    uint32_t payload_size;
    uint32_t reserved;
    uint32_t crc32;
} ZcZcmHeader;

typedef struct ZcZcmSymbolEntry {
    uint32_t name_off;
    uint32_t name_len;
    uint32_t kind;
    uint32_t flags;
    uint32_t sig_hash;
    uint32_t target_id;
} ZcZcmSymbolEntry;

typedef struct ZcZcmLayoutEntry {
    uint32_t name_off;
    uint32_t name_len;
    uint32_t size_bytes;
    uint32_t align_bytes;
    uint32_t field_count;
    uint32_t repr_flags;
} ZcZcmLayoutEntry;

typedef struct ZcZcmEscapeEntry {
    uint32_t sym_index;
    uint32_t tier;
    uint32_t max_bytes;
    uint32_t flags;
} ZcZcmEscapeEntry;

/* Read-only view referencing an externally owned immutable buffer. */
typedef struct ZcZcmView {
    const uint8_t *buf;
    size_t         len;
    ZcZcmHeader    hdr;
} ZcZcmView;

#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
_Static_assert(sizeof(ZcZcmHeader) == ZC_ZCM_HEADER_SIZE, "ZcZcmHeader must be 128 bytes");
_Static_assert(sizeof(ZcZcmSymbolEntry) == ZC_ZCM_SYMBOL_SIZE, "ZcZcmSymbolEntry must be 24 bytes");
_Static_assert(sizeof(ZcZcmLayoutEntry) == ZC_ZCM_LAYOUT_SIZE, "ZcZcmLayoutEntry must be 24 bytes");
_Static_assert(sizeof(ZcZcmEscapeEntry) == ZC_ZCM_ESCAPE_SIZE, "ZcZcmEscapeEntry must be 16 bytes");
#endif

static inline uint16_t zc_zcm_read_u16_le(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8u));
}

static inline uint32_t zc_zcm_read_u32_le(const uint8_t *p) {
    return ((uint32_t)p[0])
         | ((uint32_t)p[1] << 8u)
         | ((uint32_t)p[2] << 16u)
         | ((uint32_t)p[3] << 24u);
}

static inline void zc_zcm_write_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8u) & 0xFFu);
}

static inline void zc_zcm_write_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8u) & 0xFFu);
    p[2] = (uint8_t)((v >> 16u) & 0xFFu);
    p[3] = (uint8_t)((v >> 24u) & 0xFFu);
}

/* Overflow-safe range check: empty section must have off == 0; non-empty must satisfy
 * off >= min_off and off + count * elem_size <= total_len. */
static inline int zc_zcm_range_ok(
    uint32_t off,
    uint32_t count,
    uint32_t elem_size,
    uint32_t min_off,
    size_t   total_len
) {
    if (count == 0u) {
        return off == 0u ? 1 : 0;
    }
    if (elem_size == 0u) {
        return 0;
    }
    if (off < min_off) {
        return 0;
    }
    if (count > UINT32_MAX / elem_size) {
        return 0;
    }
    uint32_t span = count * elem_size;
    if ((size_t)off > total_len) {
        return 0;
    }
    return (size_t)span <= (total_len - (size_t)off) ? 1 : 0;
}

static inline int zc_zcm_str_range_ok(uint32_t off, uint32_t len, uint32_t strtab_size) {
    if (off >= strtab_size) {
        return 0;
    }
    return len < (strtab_size - off) ? 1 : 0;
}

/* Verify [off, off + len) lies inside strtab, has NO interior NULs, and has a
 * terminating '\0' byte at strtab[off + len]. */
static inline int zc_zcm_str_valid_cstr(
    const uint8_t *buf,
    uint32_t strtab_off,
    uint32_t strtab_size,
    uint32_t off,
    uint32_t len
) {
    if (buf == NULL || !zc_zcm_str_range_ok(off, len, strtab_size)) {
        return 0;
    }
    const uint8_t *s = buf + (size_t)strtab_off + (size_t)off;
    if (s[len] != 0u) {
        return 0;
    }
    if (len > 0u && memchr(s, 0, (size_t)len) != NULL) {
        return 0;
    }
    return 1;
}

/* Standard IEEE 802.3 CRC-32 (bitwise, zero global mutable state). */
static inline uint32_t zc_zcm_crc32_update(uint32_t crc, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        crc ^= (uint32_t)data[i];
        for (int b = 0; b < 8; ++b) {
            uint32_t mask = (uint32_t)(-(int32_t)(crc & 1u));
            crc = (crc >> 1u) ^ (UINT32_C(0xEDB88320) & mask);
        }
    }
    return crc;
}

static inline uint32_t zc_zcm_compute_crc32(const uint8_t *buf, size_t buf_len) {
    uint32_t crc = UINT32_C(0xFFFFFFFF);
    crc = zc_zcm_crc32_update(crc, buf, ZC_ZCM_CRC_OFFSET);
    if (buf_len > ZC_ZCM_HEADER_SIZE) {
        crc = zc_zcm_crc32_update(crc, buf + ZC_ZCM_HEADER_SIZE, buf_len - ZC_ZCM_HEADER_SIZE);
    }
    return crc ^ UINT32_C(0xFFFFFFFF);
}

static inline void zc_zcm_read_header(const uint8_t *buf, ZcZcmHeader *out) {
    _Alignas(8) ZcZcmHeader h;
    memset(&h, 0, sizeof(h));
    h.magic          = zc_zcm_read_u32_le(buf + 0u);
    h.version        = zc_zcm_read_u16_le(buf + 4u);
    h.flags          = zc_zcm_read_u16_le(buf + 6u);
    h.total_size     = zc_zcm_read_u32_le(buf + 8u);
    h.section_align  = zc_zcm_read_u32_le(buf + 12u);
    memcpy(h.source_sha256,  buf + 16u, 32u);
    memcpy(h.capsule_sha256, buf + 48u, 32u);
    h.symbols_off    = zc_zcm_read_u32_le(buf + 80u);
    h.symbols_count  = zc_zcm_read_u32_le(buf + 84u);
    h.layouts_off    = zc_zcm_read_u32_le(buf + 88u);
    h.layouts_count  = zc_zcm_read_u32_le(buf + 92u);
    h.escapes_off    = zc_zcm_read_u32_le(buf + 96u);
    h.escapes_count  = zc_zcm_read_u32_le(buf + 100u);
    h.strtab_off     = zc_zcm_read_u32_le(buf + 104u);
    h.strtab_size    = zc_zcm_read_u32_le(buf + 108u);
    h.payload_off    = zc_zcm_read_u32_le(buf + 112u);
    h.payload_size   = zc_zcm_read_u32_le(buf + 116u);
    h.reserved       = zc_zcm_read_u32_le(buf + 120u);
    h.crc32          = zc_zcm_read_u32_le(buf + 124u);
    memcpy(out, &h, sizeof(h));
}

static inline void zc_zcm_read_symbol(const uint8_t *buf, uint32_t off, uint32_t idx, ZcZcmSymbolEntry *out) {
    const uint8_t *p = buf + (size_t)off + (size_t)idx * ZC_ZCM_SYMBOL_SIZE;
    _Alignas(8) ZcZcmSymbolEntry s;
    s.name_off  = zc_zcm_read_u32_le(p + 0u);
    s.name_len  = zc_zcm_read_u32_le(p + 4u);
    s.kind      = zc_zcm_read_u32_le(p + 8u);
    s.flags     = zc_zcm_read_u32_le(p + 12u);
    s.sig_hash  = zc_zcm_read_u32_le(p + 16u);
    s.target_id = zc_zcm_read_u32_le(p + 20u);
    memcpy(out, &s, sizeof(s));
}

static inline void zc_zcm_read_layout(const uint8_t *buf, uint32_t off, uint32_t idx, ZcZcmLayoutEntry *out) {
    const uint8_t *p = buf + (size_t)off + (size_t)idx * ZC_ZCM_LAYOUT_SIZE;
    _Alignas(8) ZcZcmLayoutEntry l;
    l.name_off    = zc_zcm_read_u32_le(p + 0u);
    l.name_len    = zc_zcm_read_u32_le(p + 4u);
    l.size_bytes  = zc_zcm_read_u32_le(p + 8u);
    l.align_bytes = zc_zcm_read_u32_le(p + 12u);
    l.field_count = zc_zcm_read_u32_le(p + 16u);
    l.repr_flags  = zc_zcm_read_u32_le(p + 20u);
    memcpy(out, &l, sizeof(l));
}

static inline void zc_zcm_read_escape(const uint8_t *buf, uint32_t off, uint32_t idx, ZcZcmEscapeEntry *out) {
    const uint8_t *p = buf + (size_t)off + (size_t)idx * ZC_ZCM_ESCAPE_SIZE;
    _Alignas(8) ZcZcmEscapeEntry e;
    e.sym_index = zc_zcm_read_u32_le(p + 0u);
    e.tier      = zc_zcm_read_u32_le(p + 4u);
    e.max_bytes = zc_zcm_read_u32_le(p + 8u);
    e.flags     = zc_zcm_read_u32_le(p + 12u);
    memcpy(out, &e, sizeof(e));
}

/* Linear O(n) zero-copy validator. On success, populates `*out_view`. */
static inline ZcZcmStatus zc_zcm_validate(const uint8_t *buf, size_t buf_len, ZcZcmView *out_view) {
    if (buf == NULL) {
        return ZC_ZCM_ERR_NULL;
    }
    if (buf_len < ZC_ZCM_HEADER_SIZE) {
        return ZC_ZCM_ERR_TOO_SMALL;
    }
    _Alignas(8) ZcZcmHeader h;
    zc_zcm_read_header(buf, &h);

    if (h.magic != ZC_ZCM_MAGIC) {
        return ZC_ZCM_ERR_BAD_MAGIC;
    }
    if (h.version != ZC_ZCM_VERSION) {
        return ZC_ZCM_ERR_BAD_VERSION;
    }
    if ((size_t)h.total_size != buf_len) {
        return ZC_ZCM_ERR_BAD_SIZE;
    }
    if (h.section_align != 8u || h.reserved != 0u ||
        (h.flags & (uint16_t)~ZC_ZCM_HEADER_FLAGS_MASK) != 0u) {
        return ZC_ZCM_ERR_BAD_RESERVED;
    }
    if ((h.symbols_count != 0u && (h.symbols_off & 7u) != 0u) ||
        (h.layouts_count != 0u && (h.layouts_off & 7u) != 0u) ||
        (h.escapes_count != 0u && (h.escapes_off & 7u) != 0u) ||
        (h.strtab_size   != 0u && (h.strtab_off  & 7u) != 0u) ||
        (h.payload_size  != 0u && (h.payload_off & 7u) != 0u)) {
        return ZC_ZCM_ERR_BAD_ALIGN;
    }

    if (!zc_zcm_range_ok(h.symbols_off, h.symbols_count, ZC_ZCM_SYMBOL_SIZE, ZC_ZCM_HEADER_SIZE, buf_len)) {
        return ZC_ZCM_ERR_OOB_RANGE;
    }
    if (!zc_zcm_range_ok(h.layouts_off, h.layouts_count, ZC_ZCM_LAYOUT_SIZE, ZC_ZCM_HEADER_SIZE, buf_len)) {
        return ZC_ZCM_ERR_OOB_RANGE;
    }
    if (!zc_zcm_range_ok(h.escapes_off, h.escapes_count, ZC_ZCM_ESCAPE_SIZE, ZC_ZCM_HEADER_SIZE, buf_len)) {
        return ZC_ZCM_ERR_OOB_RANGE;
    }
    if (!zc_zcm_range_ok(h.strtab_off, h.strtab_size, 1u, ZC_ZCM_HEADER_SIZE, buf_len)) {
        return ZC_ZCM_ERR_OOB_RANGE;
    }
    if (!zc_zcm_range_ok(h.payload_off, h.payload_size, 1u, ZC_ZCM_HEADER_SIZE, buf_len)) {
        return ZC_ZCM_ERR_OOB_RANGE;
    }

    /* Enforce pairwise disjointness across all non-empty sections. */
    struct { uint64_t start; uint64_t end; } spans[5];
    size_t nspans = 0u;
    if (h.symbols_count != 0u) {
        spans[nspans].start = (uint64_t)h.symbols_off;
        spans[nspans].end   = (uint64_t)h.symbols_off + (uint64_t)h.symbols_count * (uint64_t)ZC_ZCM_SYMBOL_SIZE;
        nspans++;
    }
    if (h.layouts_count != 0u) {
        spans[nspans].start = (uint64_t)h.layouts_off;
        spans[nspans].end   = (uint64_t)h.layouts_off + (uint64_t)h.layouts_count * (uint64_t)ZC_ZCM_LAYOUT_SIZE;
        nspans++;
    }
    if (h.escapes_count != 0u) {
        spans[nspans].start = (uint64_t)h.escapes_off;
        spans[nspans].end   = (uint64_t)h.escapes_off + (uint64_t)h.escapes_count * (uint64_t)ZC_ZCM_ESCAPE_SIZE;
        nspans++;
    }
    if (h.strtab_size != 0u) {
        spans[nspans].start = (uint64_t)h.strtab_off;
        spans[nspans].end   = (uint64_t)h.strtab_off + (uint64_t)h.strtab_size;
        nspans++;
    }
    if (h.payload_size != 0u) {
        spans[nspans].start = (uint64_t)h.payload_off;
        spans[nspans].end   = (uint64_t)h.payload_off + (uint64_t)h.payload_size;
        nspans++;
    }
    for (size_t i = 0u; i < nspans; ++i) {
        for (size_t j = i + 1u; j < nspans; ++j) {
            if (spans[i].start < spans[j].end && spans[j].start < spans[i].end) {
                return ZC_ZCM_ERR_OVERLAP;
            }
        }
    }

    uint32_t expected_crc = zc_zcm_compute_crc32(buf, buf_len);
    if (h.crc32 != expected_crc) {
        return ZC_ZCM_ERR_BAD_CRC;
    }

    for (uint32_t i = 0; i < h.symbols_count; ++i) {
        _Alignas(8) ZcZcmSymbolEntry s;
        zc_zcm_read_symbol(buf, h.symbols_off, i, &s);
        if (s.kind < ZC_ZCM_SYM_FN || s.kind > ZC_ZCM_SYM_TRAIT_IMPL) {
            return ZC_ZCM_ERR_BAD_SYMBOL;
        }
        if ((s.flags & ~ZC_ZCM_SYM_FLAGS_MASK) != 0u) {
            return ZC_ZCM_ERR_BAD_SYMBOL;
        }
        if (!zc_zcm_str_valid_cstr(buf, h.strtab_off, h.strtab_size, s.name_off, s.name_len)) {
            return ZC_ZCM_ERR_BAD_STRING;
        }
        const uint8_t *name_i = buf + (size_t)h.strtab_off + (size_t)s.name_off;
        for (uint32_t j = 0; j < i; ++j) {
            _Alignas(8) ZcZcmSymbolEntry prev;
            zc_zcm_read_symbol(buf, h.symbols_off, j, &prev);
            if (prev.name_len == s.name_len &&
                memcmp(buf + (size_t)h.strtab_off + (size_t)prev.name_off, name_i, (size_t)s.name_len) == 0) {
                return ZC_ZCM_ERR_BAD_SYMBOL;
            }
        }
    }

    for (uint32_t i = 0; i < h.layouts_count; ++i) {
        _Alignas(8) ZcZcmLayoutEntry l;
        zc_zcm_read_layout(buf, h.layouts_off, i, &l);
        if ((l.repr_flags & ~ZC_ZCM_LAYOUT_REPR_FLAGS_MASK) != 0u) {
            return ZC_ZCM_ERR_BAD_LAYOUT;
        }
        if (l.align_bytes == 0u || (l.align_bytes & (l.align_bytes - 1u)) != 0u) {
            return ZC_ZCM_ERR_BAD_LAYOUT;
        }
        if ((l.repr_flags & ZC_ZCM_LAYOUT_PACKED) == 0u &&
            (l.size_bytes % l.align_bytes) != 0u) {
            return ZC_ZCM_ERR_BAD_LAYOUT;
        }
        if (!zc_zcm_str_valid_cstr(buf, h.strtab_off, h.strtab_size, l.name_off, l.name_len)) {
            return ZC_ZCM_ERR_BAD_STRING;
        }
    }

    for (uint32_t i = 0; i < h.escapes_count; ++i) {
        _Alignas(8) ZcZcmEscapeEntry e;
        zc_zcm_read_escape(buf, h.escapes_off, i, &e);
        if (e.sym_index >= h.symbols_count || e.tier > ZC_ZCM_ESC_GLOBAL_ESCAPE ||
            (e.flags & ~ZC_ZCM_ESC_FLAGS_MASK) != 0u) {
            return ZC_ZCM_ERR_BAD_ESCAPE;
        }
        for (uint32_t j = 0; j < i; ++j) {
            _Alignas(8) ZcZcmEscapeEntry prev;
            zc_zcm_read_escape(buf, h.escapes_off, j, &prev);
            if (prev.sym_index == e.sym_index) {
                return ZC_ZCM_ERR_BAD_ESCAPE;
            }
        }
    }

    if (out_view != NULL) {
        out_view->buf = buf;
        out_view->len = buf_len;
        memcpy(&out_view->hdr, &h, sizeof(h));
    }
    return ZC_ZCM_OK;
}

static inline int zc_zcm_fingerprint_matches(
    const ZcZcmView *view,
    const uint8_t source_sha256[32],
    const uint8_t capsule_sha256[32]
) {
    if (view == NULL || source_sha256 == NULL || capsule_sha256 == NULL) {
        return 0;
    }
    return (memcmp(view->hdr.source_sha256, source_sha256, 32u) == 0 &&
            memcmp(view->hdr.capsule_sha256, capsule_sha256, 32u) == 0) ? 1 : 0;
}

static inline int zc_zcm_get_symbol(const ZcZcmView *view, uint32_t idx, ZcZcmSymbolEntry *out) {
    if (view == NULL || view->buf == NULL || out == NULL || idx >= view->hdr.symbols_count) {
        return 0;
    }
    zc_zcm_read_symbol(view->buf, view->hdr.symbols_off, idx, out);
    return 1;
}

static inline int zc_zcm_get_layout(const ZcZcmView *view, uint32_t idx, ZcZcmLayoutEntry *out) {
    if (view == NULL || view->buf == NULL || out == NULL || idx >= view->hdr.layouts_count) {
        return 0;
    }
    zc_zcm_read_layout(view->buf, view->hdr.layouts_off, idx, out);
    return 1;
}

static inline int zc_zcm_get_escape(const ZcZcmView *view, uint32_t idx, ZcZcmEscapeEntry *out) {
    if (view == NULL || view->buf == NULL || out == NULL || idx >= view->hdr.escapes_count) {
        return 0;
    }
    zc_zcm_read_escape(view->buf, view->hdr.escapes_off, idx, out);
    return 1;
}

static inline int zc_zcm_get_string_slice(
    const ZcZcmView *view,
    uint32_t name_off,
    uint32_t name_len,
    const char **out_ptr,
    uint32_t *out_len
) {
    if (view == NULL || view->buf == NULL || out_ptr == NULL || out_len == NULL) {
        return 0;
    }
    if (!zc_zcm_str_valid_cstr(view->buf, view->hdr.strtab_off, view->hdr.strtab_size, name_off, name_len)) {
        return 0;
    }
    *out_ptr = (const char *)(view->buf + (size_t)view->hdr.strtab_off + (size_t)name_off);
    *out_len = name_len;
    return 1;
}

static inline const char *zc_zcm_get_string(
    const ZcZcmView *view,
    uint32_t name_off,
    uint32_t name_len
) {
    const char *ptr = NULL;
    uint32_t len = 0u;
    if (!zc_zcm_get_string_slice(view, name_off, name_len, &ptr, &len)) {
        return NULL;
    }
    return ptr;
}

/* Single-pass O(1) sweep-line certificate: verifies that all non-empty sections
 * follow canonical order (symbols < layouts < escapes < strtab < payload), start
 * at exact 8-byte-aligned cursor boundaries (zero inter-section slack), and end
 * at exact `total_size` (zero trailing unauthenticated bytes). */
static inline int zc_zcm_is_canonical_layout(const ZcZcmView *view) {
    if (view == NULL || view->buf == NULL) {
        return 0;
    }
    const ZcZcmHeader *h = &view->hdr;
    const uint32_t offs[5] = {
        h->symbols_off, h->layouts_off, h->escapes_off, h->strtab_off, h->payload_off
    };
    const uint64_t sizes[5] = {
        (uint64_t)h->symbols_count * (uint64_t)ZC_ZCM_SYMBOL_SIZE,
        (uint64_t)h->layouts_count * (uint64_t)ZC_ZCM_LAYOUT_SIZE,
        (uint64_t)h->escapes_count * (uint64_t)ZC_ZCM_ESCAPE_SIZE,
        (uint64_t)h->strtab_size,
        (uint64_t)h->payload_size
    };
    uint64_t cursor = (uint64_t)ZC_ZCM_HEADER_SIZE;
    for (size_t i = 0u; i < 5u; ++i) {
        if (sizes[i] == 0u) {
            if (offs[i] != 0u) {
                return 0;
            }
            continue;
        }
        uint64_t aligned = (cursor + 7u) & ~(uint64_t)7u;
        if ((uint64_t)offs[i] != aligned) {
            return 0;
        }
        if (sizes[i] > UINT64_MAX - aligned) {
            return 0;
        }
        cursor = aligned + sizes[i];
    }
    return cursor == (uint64_t)h->total_size ? 1 : 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_MODULE_CJO_H */
