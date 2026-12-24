/* zc_zword_store.h — Zero-Copy Binary Provenance Store (ISO C11)
 *
 * Harvests `sai2fast/zword`'s zero-copy binary provenance store & one-call
 * query architecture into pure ISO C11:
 *   - 0 malloc, 0 float, 0 raw internal pointers in the binary format.
 *   - Strict-aliasing safe: all record reads/writes use `memcpy`.
 *   - Fixed-size layouts verified at compile time with `_Static_assert`.
 *   - Overflow-safe `uint64_t` range arithmetic & pairwise disjointness
 *     checks across all non-empty sections in `zc_zw_validate()`.
 *   - IEEE 802.3 CRC-32 integrity check over header (crc32=0) + body.
 *   - O(log N) binary search by virtual address (`zc_zw_find_by_vaddr`).
 *   - One-call function + caller/callee/provenance query (`zc_zw_query_onecall`).
 */
#ifndef ZC_ZWORD_STORE_H
#define ZC_ZWORD_STORE_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Format constants */
#define ZC_ZW_MAGIC         UINT32_C(0x4452575A) /* "ZWRD" LE */
#define ZC_ZW_VERSION       ((uint16_t)1u)
#define ZC_ZW_HEADER_SIZE   64u
#define ZC_ZW_FUNC_SIZE     32u
#define ZC_ZW_PROV_SIZE     24u
#define ZC_ZW_XREF_SIZE     24u
#define ZC_ZW_SECTION_ALIGN 8u

/* Target architecture */
#define ZC_ZW_ARCH_X86_64   ((uint16_t)1u)
#define ZC_ZW_ARCH_AARCH64  ((uint16_t)2u)

/* Header flags */
#define ZC_ZW_FLAG_STRIPPED     UINT32_C(1u << 0)
#define ZC_ZW_FLAG_PIE          UINT32_C(1u << 1)
#define ZC_ZW_HEADER_FLAGS_MASK (ZC_ZW_FLAG_STRIPPED | ZC_ZW_FLAG_PIE)

/* Function status */
#define ZC_ZW_FUNC_COMPLETE ((uint16_t)1u)
#define ZC_ZW_FUNC_PARTIAL  ((uint16_t)2u)

/* Function effect mask */
#define ZC_ZW_EFF_PURE       ((uint16_t)(1u << 0))
#define ZC_ZW_EFF_READS_MEM  ((uint16_t)(1u << 1))
#define ZC_ZW_EFF_WRITES_MEM ((uint16_t)(1u << 2))
#define ZC_ZW_EFF_VOID_RET   ((uint16_t)(1u << 3))
#define ZC_ZW_EFF_NORETURN   ((uint16_t)(1u << 4))
#define ZC_ZW_EFFECT_MASK_ALL \
    ((uint16_t)(ZC_ZW_EFF_PURE | ZC_ZW_EFF_READS_MEM | ZC_ZW_EFF_WRITES_MEM | \
                ZC_ZW_EFF_VOID_RET | ZC_ZW_EFF_NORETURN))

/* Provenance evidence */
#define ZC_ZW_EVID_DIRECT_READ ((uint16_t)1u)
#define ZC_ZW_EVID_INFERRED    ((uint16_t)2u)

/* Xref kind */
#define ZC_ZW_XREF_CALL       UINT32_C(1)
#define ZC_ZW_XREF_DATA_REF   UINT32_C(2)
#define ZC_ZW_XREF_STRING_REF UINT32_C(3)
#define ZC_ZW_XREF_JUMP_TABLE UINT32_C(4)

/* Validation status codes */
typedef enum ZcZwStatus {
    ZC_ZW_OK                    = 0,
    ZC_ZW_ERR_NULL              = 1,
    ZC_ZW_ERR_TOO_SMALL         = 2,
    ZC_ZW_ERR_BAD_MAGIC         = 3,
    ZC_ZW_ERR_BAD_VERSION       = 4,
    ZC_ZW_ERR_BAD_ARCH          = 5,
    ZC_ZW_ERR_BAD_FLAGS         = 6,
    ZC_ZW_ERR_BAD_RESERVED      = 7,
    ZC_ZW_ERR_BAD_SIZE          = 8,
    ZC_ZW_ERR_SECTION_EMPTY_OFF = 9,
    ZC_ZW_ERR_SECTION_ALIGN     = 10,
    ZC_ZW_ERR_SECTION_BOUNDS    = 11,
    ZC_ZW_ERR_SECTION_OVERLAP   = 12,
    ZC_ZW_ERR_BAD_CRC           = 13,
    ZC_ZW_ERR_UNSORTED_VADDR    = 14,
    ZC_ZW_ERR_BAD_FUNC_ENUM     = 15,
    ZC_ZW_ERR_BAD_NAME_RANGE    = 16,
    ZC_ZW_ERR_BAD_NAME_NUL      = 17,
    ZC_ZW_ERR_BAD_PROV_ENUM     = 18,
    ZC_ZW_ERR_BAD_XREF_ENUM     = 19,
    ZC_ZW_ERR_BAD_XREF_RESERVED = 20
} ZcZwStatus;

/* Fixed 64-byte header (zero implicit padding, zero raw pointers) */
typedef struct ZcZwHeader {
    uint32_t magic;       /*  0: ZC_ZW_MAGIC ("ZWRD" LE) */
    uint16_t version;     /*  4: ZC_ZW_VERSION (1u) */
    uint16_t arch;        /*  6: ZC_ZW_ARCH_X86_64 or ZC_ZW_ARCH_AARCH64 */
    uint32_t flags;       /*  8: bitmask of ZC_ZW_FLAG_* */
    uint32_t total_size;  /* 12: exact total buffer length in bytes */
    uint32_t func_count;  /* 16: number of ZcZwFuncRec records */
    uint32_t prov_count;  /* 20: number of ZcZwProvenance records */
    uint32_t xref_count;  /* 24: number of ZcZwXref records */
    uint32_t funcs_off;   /* 28: byte offset of funcs section (0 if empty) */
    uint32_t provs_off;   /* 32: byte offset of provs section (0 if empty) */
    uint32_t xrefs_off;   /* 36: byte offset of xrefs section (0 if empty) */
    uint32_t strtab_off;  /* 40: byte offset of strtab section (0 if empty) */
    uint32_t strtab_size; /* 44: byte size of strtab section */
    uint32_t reserved[3]; /* 48: must be zero */
    uint32_t crc32;       /* 60: IEEE 802.3 CRC-32 over header(crc32=0)+body */
} ZcZwHeader;

/* Fixed 32-byte function record */
typedef struct ZcZwFuncRec {
    uint64_t vaddr;       /*  0: virtual address (strictly increasing) */
    uint32_t size_bytes;  /*  8: function size in bytes */
    uint32_t name_off;    /* 12: byte offset into strtab */
    uint32_t name_len;    /* 16: byte length excluding trailing NUL */
    uint16_t status;      /* 20: ZC_ZW_FUNC_COMPLETE or ZC_ZW_FUNC_PARTIAL */
    uint16_t effect_mask; /* 22: bitmask of ZC_ZW_EFF_* */
    uint64_t sig_hash64;  /* 24: 64-bit signature hash */
} ZcZwFuncRec;

/* Fixed 24-byte provenance record */
typedef struct ZcZwProvenance {
    uint64_t vaddr;       /*  0: virtual address */
    uint64_t file_off;    /*  8: backing binary file offset */
    uint32_t byte_len;    /* 16: byte span length */
    uint16_t insn_count;  /* 20: instruction count in span */
    uint16_t evidence;    /* 22: ZC_ZW_EVID_DIRECT_READ or ZC_ZW_EVID_INFERRED */
} ZcZwProvenance;

/* Fixed 24-byte cross-reference record */
typedef struct ZcZwXref {
    uint64_t from_vaddr;  /*  0: source virtual address */
    uint64_t to_vaddr;    /*  8: target virtual address */
    uint32_t kind;        /* 16: ZC_ZW_XREF_* */
    uint32_t reserved;    /* 20: must be zero */
} ZcZwXref;

/* Compile-time layout assertions */
_Static_assert(sizeof(ZcZwHeader) == ZC_ZW_HEADER_SIZE,
               "ZcZwHeader must be exactly 64 bytes");
_Static_assert(offsetof(ZcZwHeader, crc32) == 60u,
               "ZcZwHeader.crc32 must be at offset 60");
_Static_assert(sizeof(ZcZwFuncRec) == ZC_ZW_FUNC_SIZE,
               "ZcZwFuncRec must be exactly 32 bytes");
_Static_assert(sizeof(ZcZwProvenance) == ZC_ZW_PROV_SIZE,
               "ZcZwProvenance must be exactly 24 bytes");
_Static_assert(sizeof(ZcZwXref) == ZC_ZW_XREF_SIZE,
               "ZcZwXref must be exactly 24 bytes");

/* Validated read-only view over a backing byte buffer */
typedef struct ZcZwView {
    const uint8_t *buf;
    size_t         len;
    ZcZwHeader     hdr;
} ZcZwView;

/* Result of a one-call function + callgraph + provenance query */
typedef struct ZcZwOneCallResult {
    ZcZwFuncRec func;
    uint32_t    caller_count;
    uint32_t    callee_count;
    uint32_t    direct_read_prov_count;
    uint32_t    inferred_prov_count;
} ZcZwOneCallResult;

/* Branchless-friendly bitwise IEEE 802.3 CRC-32 update (no global tables) */
static inline uint32_t zc_zw_crc32_update(uint32_t crc, const uint8_t *data, size_t len) {
    size_t i;
    uint32_t b;
    for (i = 0u; i < len; ++i) {
        crc ^= (uint32_t)data[i];
        for (b = 0u; b < 8u; ++b) {
            uint32_t mask = (uint32_t)0u - (crc & UINT32_C(1));
            crc = (crc >> 1u) ^ (UINT32_C(0xEDB88320) & mask);
        }
    }
    return crc;
}

/* Compute IEEE 802.3 CRC-32 over buffer with header.crc32 treated as zero */
static inline uint32_t zc_zw_compute_crc32(const uint8_t *buf, size_t len) {
    static const uint8_t zero4[4] = { 0u, 0u, 0u, 0u };
    const size_t crc_off = offsetof(ZcZwHeader, crc32);
    uint32_t crc = UINT32_C(0xFFFFFFFF);
    crc = zc_zw_crc32_update(crc, buf, crc_off);
    crc = zc_zw_crc32_update(crc, zero4, sizeof(zero4));
    if (len > crc_off + 4u) {
        crc = zc_zw_crc32_update(crc, buf + crc_off + 4u, len - (crc_off + 4u));
    }
    return ~crc;
}

/* Helper for builders: compute and write header.crc32 in place */
static inline int zc_zw_finalize_crc(uint8_t *buf, size_t len) {
    uint32_t crc;
    if (buf == NULL || len < ZC_ZW_HEADER_SIZE) {
        return 0;
    }
    crc = zc_zw_compute_crc32(buf, len);
    memcpy(buf + offsetof(ZcZwHeader, crc32), &crc, sizeof(crc));
    return 1;
}

static inline int zc_zw_range_contains(uint64_t base, uint32_t size_bytes, uint64_t addr) {
    if (addr == base) {
        return 1;
    }
    if (size_bytes == 0u || addr < base) {
        return 0;
    }
    return (addr - base) < (uint64_t)size_bytes;
}

static inline ZcZwStatus zc_zw_check_section(
    uint64_t total_len,
    uint32_t off,
    uint64_t size,
    uint64_t *out_begin,
    uint64_t *out_end
) {
    uint64_t begin;
    uint64_t end;
    if (size == UINT64_C(0)) {
        if (off != 0u) {
            return ZC_ZW_ERR_SECTION_EMPTY_OFF;
        }
        *out_begin = UINT64_C(0);
        *out_end = UINT64_C(0);
        return ZC_ZW_OK;
    }
    begin = (uint64_t)off;
    if (begin < (uint64_t)ZC_ZW_HEADER_SIZE) {
        return ZC_ZW_ERR_SECTION_BOUNDS;
    }
    if ((begin & (uint64_t)(ZC_ZW_SECTION_ALIGN - 1u)) != UINT64_C(0)) {
        return ZC_ZW_ERR_SECTION_ALIGN;
    }
    end = begin + size;
    if (end < begin || end > total_len) {
        return ZC_ZW_ERR_SECTION_BOUNDS;
    }
    *out_begin = begin;
    *out_end = end;
    return ZC_ZW_OK;
}

/* Strict O(n) zero-copy validator */
static inline ZcZwStatus zc_zw_validate(const uint8_t *buf, size_t len, ZcZwView *out) {
    ZcZwHeader hdr;
    uint64_t total_len;
    uint64_t sec_beg[4];
    uint64_t sec_end[4];
    uint64_t sec_size[4];
    uint32_t sec_off[4];
    uint32_t expected_crc;
    uint32_t i;
    uint32_t j;
    uint64_t prev_vaddr = UINT64_C(0);
    ZcZwStatus st;

    if (buf == NULL || out == NULL) {
        return ZC_ZW_ERR_NULL;
    }
    memset(out, 0, sizeof(*out));

    if (len < ZC_ZW_HEADER_SIZE) {
        return ZC_ZW_ERR_TOO_SMALL;
    }

    memcpy(&hdr, buf, sizeof(hdr));

    if (hdr.magic != ZC_ZW_MAGIC) {
        return ZC_ZW_ERR_BAD_MAGIC;
    }
    if (hdr.version != ZC_ZW_VERSION) {
        return ZC_ZW_ERR_BAD_VERSION;
    }
    if (hdr.arch != ZC_ZW_ARCH_X86_64 && hdr.arch != ZC_ZW_ARCH_AARCH64) {
        return ZC_ZW_ERR_BAD_ARCH;
    }
    if ((hdr.flags & ~ZC_ZW_HEADER_FLAGS_MASK) != 0u) {
        return ZC_ZW_ERR_BAD_FLAGS;
    }
    if (hdr.reserved[0] != 0u || hdr.reserved[1] != 0u || hdr.reserved[2] != 0u) {
        return ZC_ZW_ERR_BAD_RESERVED;
    }

    total_len = (uint64_t)len;
    if ((uint64_t)hdr.total_size != total_len) {
        return ZC_ZW_ERR_BAD_SIZE;
    }

    /* Section sizes computed in uint64_t (max uint32_t * 32 fits easily) */
    sec_off[0]  = hdr.funcs_off;
    sec_size[0] = (uint64_t)hdr.func_count * (uint64_t)ZC_ZW_FUNC_SIZE;
    sec_off[1]  = hdr.provs_off;
    sec_size[1] = (uint64_t)hdr.prov_count * (uint64_t)ZC_ZW_PROV_SIZE;
    sec_off[2]  = hdr.xrefs_off;
    sec_size[2] = (uint64_t)hdr.xref_count * (uint64_t)ZC_ZW_XREF_SIZE;
    sec_off[3]  = hdr.strtab_off;
    sec_size[3] = (uint64_t)hdr.strtab_size;

    for (i = 0u; i < 4u; ++i) {
        st = zc_zw_check_section(total_len, sec_off[i], sec_size[i], &sec_beg[i], &sec_end[i]);
        if (st != ZC_ZW_OK) {
            return st;
        }
    }

    /* Pairwise disjointness across all non-empty sections */
    for (i = 0u; i < 4u; ++i) {
        if (sec_size[i] == UINT64_C(0)) {
            continue;
        }
        for (j = i + 1u; j < 4u; ++j) {
            if (sec_size[j] == UINT64_C(0)) {
                continue;
            }
            if (!(sec_end[i] <= sec_beg[j] || sec_end[j] <= sec_beg[i])) {
                return ZC_ZW_ERR_SECTION_OVERLAP;
            }
        }
    }

    /* IEEE 802.3 CRC-32 verification */
    expected_crc = zc_zw_compute_crc32(buf, len);
    if (hdr.crc32 != expected_crc) {
        return ZC_ZW_ERR_BAD_CRC;
    }

    /* Validate functions: strictly increasing vaddr, valid enums, NUL-terminated names */
    for (i = 0u; i < hdr.func_count; ++i) {
        ZcZwFuncRec fn;
        uint64_t name_end;
        size_t off = (size_t)hdr.funcs_off + (size_t)i * ZC_ZW_FUNC_SIZE;
        memcpy(&fn, buf + off, sizeof(fn));

        if (i > 0u && fn.vaddr <= prev_vaddr) {
            return ZC_ZW_ERR_UNSORTED_VADDR;
        }
        prev_vaddr = fn.vaddr;

        if (fn.status != ZC_ZW_FUNC_COMPLETE && fn.status != ZC_ZW_FUNC_PARTIAL) {
            return ZC_ZW_ERR_BAD_FUNC_ENUM;
        }
        if ((fn.effect_mask & ~ZC_ZW_EFFECT_MASK_ALL) != 0u) {
            return ZC_ZW_ERR_BAD_FUNC_ENUM;
        }

        name_end = (uint64_t)fn.name_off + (uint64_t)fn.name_len;
        if (name_end < (uint64_t)fn.name_off ||
            name_end >= (uint64_t)hdr.strtab_size) {
            return ZC_ZW_ERR_BAD_NAME_RANGE;
        }
        if (buf[(size_t)hdr.strtab_off + (size_t)name_end] != 0u) {
            return ZC_ZW_ERR_BAD_NAME_NUL;
        }
    }

    /* Validate provenance records */
    for (i = 0u; i < hdr.prov_count; ++i) {
        ZcZwProvenance pr;
        size_t off = (size_t)hdr.provs_off + (size_t)i * ZC_ZW_PROV_SIZE;
        memcpy(&pr, buf + off, sizeof(pr));
        if (pr.evidence != ZC_ZW_EVID_DIRECT_READ &&
            pr.evidence != ZC_ZW_EVID_INFERRED) {
            return ZC_ZW_ERR_BAD_PROV_ENUM;
        }
    }

    /* Validate xref records */
    for (i = 0u; i < hdr.xref_count; ++i) {
        ZcZwXref xr;
        size_t off = (size_t)hdr.xrefs_off + (size_t)i * ZC_ZW_XREF_SIZE;
        memcpy(&xr, buf + off, sizeof(xr));
        if (xr.kind != ZC_ZW_XREF_CALL &&
            xr.kind != ZC_ZW_XREF_DATA_REF &&
            xr.kind != ZC_ZW_XREF_STRING_REF &&
            xr.kind != ZC_ZW_XREF_JUMP_TABLE) {
            return ZC_ZW_ERR_BAD_XREF_ENUM;
        }
        if (xr.reserved != 0u) {
            return ZC_ZW_ERR_BAD_XREF_RESERVED;
        }
    }

    out->buf = buf;
    out->len = len;
    out->hdr = hdr;
    return ZC_ZW_OK;
}

/* Safe zero-copy slice lookup into the validated string table */
static inline int zc_zw_get_name_slice(
    const ZcZwView *view,
    const ZcZwFuncRec *fn,
    const uint8_t **out_ptr,
    uint32_t *out_len
) {
    uint64_t name_end;
    const uint8_t *p;
    if (view == NULL || view->buf == NULL || fn == NULL ||
        out_ptr == NULL || out_len == NULL) {
        return 0;
    }
    name_end = (uint64_t)fn->name_off + (uint64_t)fn->name_len;
    if (name_end < (uint64_t)fn->name_off ||
        name_end >= (uint64_t)view->hdr.strtab_size) {
        return 0;
    }
    p = view->buf + (size_t)view->hdr.strtab_off + (size_t)fn->name_off;
    if (p[fn->name_len] != 0u) {
        return 0;
    }
    *out_ptr = p;
    *out_len = fn->name_len;
    return 1;
}

/* O(log N) binary search over strictly increasing funcs[].vaddr */
static inline int zc_zw_find_by_vaddr(
    const ZcZwView *view,
    uint64_t vaddr,
    ZcZwFuncRec *out
) {
    uint32_t lo;
    uint32_t hi;
    if (view == NULL || view->buf == NULL || out == NULL) {
        return 0;
    }
    lo = 0u;
    hi = view->hdr.func_count;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1u);
        ZcZwFuncRec rec;
        size_t off = (size_t)view->hdr.funcs_off + (size_t)mid * ZC_ZW_FUNC_SIZE;
        memcpy(&rec, view->buf + off, sizeof(rec));
        if (rec.vaddr < vaddr) {
            lo = mid + 1u;
        } else if (rec.vaddr > vaddr) {
            hi = mid;
        } else {
            *out = rec;
            return 1;
        }
    }
    return 0;
}

/* One-call query: function record + exact caller/callee counts + provenance counts */
static inline int zc_zw_query_onecall(
    const ZcZwView *view,
    uint64_t vaddr,
    ZcZwOneCallResult *out
) {
    ZcZwFuncRec fn;
    uint32_t i;
    uint32_t callers = 0u;
    uint32_t callees = 0u;
    uint32_t direct_cnt = 0u;
    uint32_t inferred_cnt = 0u;

    if (view == NULL || view->buf == NULL || out == NULL) {
        return 0;
    }
    if (!zc_zw_find_by_vaddr(view, vaddr, &fn)) {
        return 0;
    }

    for (i = 0u; i < view->hdr.xref_count; ++i) {
        ZcZwXref xr;
        size_t off = (size_t)view->hdr.xrefs_off + (size_t)i * ZC_ZW_XREF_SIZE;
        memcpy(&xr, view->buf + off, sizeof(xr));
        if (xr.kind == ZC_ZW_XREF_CALL) {
            if (xr.to_vaddr == fn.vaddr) {
                callers += 1u;
            }
            if (zc_zw_range_contains(fn.vaddr, fn.size_bytes, xr.from_vaddr)) {
                callees += 1u;
            }
        }
    }

    for (i = 0u; i < view->hdr.prov_count; ++i) {
        ZcZwProvenance pr;
        size_t off = (size_t)view->hdr.provs_off + (size_t)i * ZC_ZW_PROV_SIZE;
        memcpy(&pr, view->buf + off, sizeof(pr));
        if (zc_zw_range_contains(fn.vaddr, fn.size_bytes, pr.vaddr)) {
            if (pr.evidence == ZC_ZW_EVID_DIRECT_READ) {
                direct_cnt += 1u;
            } else if (pr.evidence == ZC_ZW_EVID_INFERRED) {
                inferred_cnt += 1u;
            }
        }
    }

    out->func = fn;
    out->caller_count = callers;
    out->callee_count = callees;
    out->direct_read_prov_count = direct_cnt;
    out->inferred_prov_count = inferred_cnt;
    return 1;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_ZWORD_STORE_H */
