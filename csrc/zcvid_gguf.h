/*
 * zcvid_gguf.h — ZC Wave 3 Flagship B: Real Zero-Malloc End-to-End LLM Inference Engine
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO <math.h> / -lm dependency, ZERO __int128
 *   - Strict-aliasing-safe memcpy / byte-level reads ONLY on heterogeneous GGUF uint8_t[] buffers
 *   - Portable across Linux GCC/Clang, macOS ARM64 Clang (_DARWIN_C_SOURCE),
 *     Windows MSVC (/W4), and Windows MinGW
 *   - Mechanically certified by `lean4/ZcvidGgufLlmCert.lean` (pure Lean 4.36.0 Core)
 *
 * Components:
 *   1. Zero-Copy GGUF v3 Binary Parser & Minimal Model Writer:
 *      - Validates magic 0x46554747 ("GGUF"), version == 3, KV/tensor caps,
 *        overflow-safe general.alignment (default 32B) and tensor extent bounds.
 *      - Supports F32, Q4_0, plus ZC native U4_BLK32, BITCOS, and TMAC_I2.
 *   2. Zero-Malloc Compact BPE Tokenizer (`ZcCompactBpe`):
 *      - Flat byte arena + uint32_t offset table + priority merge rules.
 *      - Guaranteed 0..255 byte fallback -> bit-exact encode->decode roundtrip.
 *   3. End-to-End `ZcLlmSession`:
 *      - Wires zero-copy GGUF v3 Transformer weights (u4 / BITCOS / T-MAC)
 *        + PolarQuant L=4 KV-cache (`ZcKvPolarPage`, 3.375 b/coord, 9.48x vs FP32)
 *        + Live 19 KB pre-`lm_head` grammar bitmask over `ZcBridgeChannel`
 *          (`ZC_BRIDGE_MODE_SHM_TRUSTED` & `ZC_BRIDGE_MODE_INPROC`)
 *        + `zc_ai_lm_head_sparse_masked` for zero-forbidden-token autoregressive decode.
 */

#ifndef ZCVID_GGUF_H
#define ZCVID_GGUF_H

/* Include zcvid_bridge_shm.h first so POSIX feature-test macros are active before system headers. */
#include "zcvid_bridge_shm.h"
#include "zcvid_ai_infer.h"
#include "zcvid_ai_fabric.h"
#include "zcvid_subbit_codec.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Constants, Magic, Alignment & Error Codes
 * ============================================================================ */

#define ZC_GGUF_MAGIC              0x46554747u /* "GGUF" little-endian */
#define ZC_GGUF_VERSION            3u
#define ZC_GGUF_DEFAULT_ALIGNMENT  32u
#define ZC_GGUF_MAX_ALIGNMENT      65536u

#define ZC_GGUF_MAX_TENSORS        128u
#define ZC_GGUF_MAX_KV             64u
#define ZC_GGUF_MAX_NAME_LEN       96u
#define ZC_GGUF_MAX_DIMS           4u
#define ZC_GGUF_MAX_ARRAY_DEPTH    4u
#define ZC_GGUF_MAX_STR_COPY       96u

#define ZC_LLM_GRAMMAR_MASK_BYTES  (19u * 1024u)                    /* 19,456 B */
#define ZC_LLM_GRAMMAR_MASK_WORDS  (ZC_LLM_GRAMMAR_MASK_BYTES / 8u) /* 2,432 u64s */
#define ZC_LLM_GRAMMAR_MAX_VOCAB   (ZC_LLM_GRAMMAR_MASK_BYTES * 8u) /* 155,648 tokens */
#define ZC_LLM_BRIDGE_MSG_MASK     0x47524D31u                      /* "GRM1" */
#define ZC_LLM_MAX_KV_PAGES        64u                              /* 64 * 16 = 1024 tokens */
#define ZC_LLM_MAX_ROW_COLS        1024u

#define ZC_GGUF_OK                 0
#define ZC_GGUF_ERR_ARG            (-1)
#define ZC_GGUF_ERR_MAGIC          (-2)
#define ZC_GGUF_ERR_VERSION        (-3)
#define ZC_GGUF_ERR_TRUNCATED      (-4)
#define ZC_GGUF_ERR_OVERFLOW       (-5)
#define ZC_GGUF_ERR_BOUNDS         (-6)
#define ZC_GGUF_ERR_LIMIT          (-7)
#define ZC_GGUF_ERR_TYPE           (-8)
#define ZC_GGUF_ERR_ALIGN          (-9)
#define ZC_GGUF_ERR_SCRATCH        (-10)
#define ZC_GGUF_ERR_NOT_FOUND      (-11)
#define ZC_GGUF_ERR_BRIDGE         (-12)
#define ZC_GGUF_ERR_EMPTY_MASK     (-13)
#define ZC_GGUF_ERR_FORMAT         (-14)

typedef enum ZcGgufMetaType {
    ZC_GGUF_META_UINT8   = 0u,
    ZC_GGUF_META_INT8    = 1u,
    ZC_GGUF_META_UINT16  = 2u,
    ZC_GGUF_META_INT16   = 3u,
    ZC_GGUF_META_UINT32  = 4u,
    ZC_GGUF_META_INT32   = 5u,
    ZC_GGUF_META_FLOAT32 = 6u,
    ZC_GGUF_META_BOOL    = 7u,
    ZC_GGUF_META_STRING  = 8u,
    ZC_GGUF_META_ARRAY   = 9u,
    ZC_GGUF_META_UINT64  = 10u,
    ZC_GGUF_META_INT64   = 11u,
    ZC_GGUF_META_FLOAT64 = 12u
} ZcGgufMetaType;

typedef enum ZcGgufTensorType {
    ZC_GGUF_TYPE_F32      = 0u,
    ZC_GGUF_TYPE_Q4_0     = 2u,
    ZC_GGUF_TYPE_U4_BLK32 = 128u, /* ZC native split-half u4 SoA [q4 | scales | zeros] */
    ZC_GGUF_TYPE_BITCOS   = 129u, /* ZC native BITCOS sparse ternary */
    ZC_GGUF_TYPE_TMAC_I2  = 130u  /* ZC native T-MAC K-major I2_S + row_scale */
} ZcGgufTensorType;

/* ============================================================================
 * Overflow-Safe Integer & Strict-Aliasing-Safe Byte-Buffer Helpers
 * ============================================================================ */

static inline bool zc_gguf_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (out == NULL || b > (UINT64_MAX - a)) {
        return false;
    }
    *out = a + b;
    return true;
}

static inline bool zc_gguf_mul_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (out == NULL) {
        return false;
    }
    if (a != 0u && b > (UINT64_MAX / a)) {
        return false;
    }
    *out = a * b;
    return true;
}

static inline bool zc_gguf_align_up_u64(uint64_t val, uint64_t align, uint64_t *out) {
    uint64_t rem;
    uint64_t add;
    if (out == NULL || align == 0u) {
        return false;
    }
    rem = val % align;
    if (rem == 0u) {
        *out = val;
        return true;
    }
    add = align - rem;
    return zc_gguf_add_u64(val, add, out);
}

static inline uint16_t zc_gguf_load_u16_le(const uint8_t *p) {
    uint8_t b[2];
    memcpy(b, p, 2u);
    return (uint16_t)((uint16_t)b[0] | ((uint16_t)b[1] << 8u));
}

static inline uint32_t zc_gguf_load_u32_le(const uint8_t *p) {
    uint8_t b[4];
    memcpy(b, p, 4u);
    return (uint32_t)b[0]
         | ((uint32_t)b[1] << 8u)
         | ((uint32_t)b[2] << 16u)
         | ((uint32_t)b[3] << 24u);
}

static inline uint64_t zc_gguf_load_u64_le(const uint8_t *p) {
    uint8_t b[8];
    memcpy(b, p, 8u);
    return (uint64_t)b[0]
         | ((uint64_t)b[1] << 8u)
         | ((uint64_t)b[2] << 16u)
         | ((uint64_t)b[3] << 24u)
         | ((uint64_t)b[4] << 32u)
         | ((uint64_t)b[5] << 40u)
         | ((uint64_t)b[6] << 48u)
         | ((uint64_t)b[7] << 56u);
}

static inline float zc_gguf_load_f32_le(const uint8_t *p) {
    uint32_t bits = zc_gguf_load_u32_le(p);
    float val = 0.0f;
    memcpy(&val, &bits, sizeof(val));
    return val;
}

static inline double zc_gguf_load_f64_le(const uint8_t *p) {
    uint64_t bits = zc_gguf_load_u64_le(p);
    double val = 0.0;
    memcpy(&val, &bits, sizeof(val));
    return val;
}

static inline void zc_gguf_store_u32_le(uint8_t *p, uint32_t v) {
    uint8_t b[4];
    b[0] = (uint8_t)(v & 0xFFu);
    b[1] = (uint8_t)((v >> 8u) & 0xFFu);
    b[2] = (uint8_t)((v >> 16u) & 0xFFu);
    b[3] = (uint8_t)((v >> 24u) & 0xFFu);
    memcpy(p, b, 4u);
}

static inline void zc_gguf_store_u64_le(uint8_t *p, uint64_t v) {
    uint8_t b[8];
    b[0] = (uint8_t)(v & 0xFFu);
    b[1] = (uint8_t)((v >> 8u) & 0xFFu);
    b[2] = (uint8_t)((v >> 16u) & 0xFFu);
    b[3] = (uint8_t)((v >> 24u) & 0xFFu);
    b[4] = (uint8_t)((v >> 32u) & 0xFFu);
    b[5] = (uint8_t)((v >> 40u) & 0xFFu);
    b[6] = (uint8_t)((v >> 48u) & 0xFFu);
    b[7] = (uint8_t)((v >> 56u) & 0xFFu);
    memcpy(p, b, 8u);
}

static inline void zc_gguf_store_f32_le(uint8_t *p, float v) {
    uint32_t bits = 0u;
    memcpy(&bits, &v, sizeof(bits));
    zc_gguf_store_u32_le(p, bits);
}

static inline bool zc_gguf_str_eq(const char *a, uint32_t a_len, const char *b) {
    size_t b_len;
    if (a == NULL || b == NULL) {
        return false;
    }
    b_len = strlen(b);
    if ((size_t)a_len != b_len) {
        return false;
    }
    return (b_len == 0u) || (memcmp(a, b, b_len) == 0);
}

/* ============================================================================
 * Component 1: Zero-Copy GGUF v3 Binary Parser & Writer
 * ============================================================================ */

typedef struct ZcGgufMeta {
    char           key[ZC_GGUF_MAX_NAME_LEN];
    uint32_t       key_len;
    ZcGgufMetaType type;
    uint64_t       u64_val;
    int64_t        i64_val;
    float          f32_val;
    double         f64_val;
    bool           bool_val;
    const uint8_t *str_ptr;   /* Zero-copy pointer into GGUF buffer for STRING values */
    uint64_t       str_len;
    uint32_t       arr_elem_type;
    uint64_t       arr_count;
} ZcGgufMeta;

typedef struct ZcGgufTensorInfo {
    char             name[ZC_GGUF_MAX_NAME_LEN];
    uint32_t         name_len;
    uint32_t         n_dims;
    uint64_t         dims[ZC_GGUF_MAX_DIMS];
    ZcGgufTensorType type;
    uint64_t         offset;     /* Relative byte offset from data_offset */
    uint64_t         byte_size;  /* Exact verified payload byte count */
    const uint8_t   *data;       /* Zero-copy pointer: buf + data_offset + offset */
} ZcGgufTensorInfo;

typedef struct ZcGgufFile {
    const uint8_t   *buf;
    size_t           buf_len;
    uint32_t         version;
    uint32_t         alignment;
    uint64_t         tensor_count;
    uint64_t         kv_count;
    size_t           data_offset;
    /* Convenience parsed hyperparameters (0 if absent) */
    uint32_t         dim;
    uint32_t         hidden_dim;
    uint32_t         num_q_heads;
    uint32_t         num_kv_heads;
    uint32_t         num_layers;
    uint32_t         vocab_size;
    uint32_t         quant_type;
    float            rms_eps;
    float            rope_theta;
    ZcGgufMeta       kv[ZC_GGUF_MAX_KV];
    ZcGgufTensorInfo tensors[ZC_GGUF_MAX_TENSORS];
} ZcGgufFile;

/* Exact overflow-safe byte size for a GGUF tensor of shape `dims[0..n_dims-1]`. */
static inline int32_t zc_gguf_tensor_bytes(
    ZcGgufTensorType type,
    uint32_t         n_dims,
    const uint64_t  *dims,
    uint64_t        *out_bytes
) {
    uint64_t cols;
    uint64_t rows = 1u;
    uint32_t d;

    if (dims == NULL || out_bytes == NULL || n_dims == 0u || n_dims > ZC_GGUF_MAX_DIMS) {
        return ZC_GGUF_ERR_ARG;
    }

    cols = dims[0];
    if (cols == 0u) {
        return ZC_GGUF_ERR_FORMAT;
    }

    if (type == ZC_GGUF_TYPE_BITCOS) {
        uint64_t pbytes;
        uint64_t t0 = 0u;
        uint64_t t1 = 0u;
        if (n_dims != 2u && n_dims != 3u) {
            return ZC_GGUF_ERR_FORMAT;
        }
        rows = dims[1];
        if (rows == 0u) {
            return ZC_GGUF_ERR_FORMAT;
        }
        if (!zc_gguf_add_u64(cols, 7u, &t0)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
        pbytes = t0 / 8u;
        if (n_dims == 2u) {
            /* Fixed worst-case stride per row: 4B nnz + 4B scale + pbytes + pbytes */
            uint64_t row_sz = 0u;
            if (!zc_gguf_mul_u64(pbytes, 2u, &t1) || !zc_gguf_add_u64(8u, t1, &row_sz)) {
                return ZC_GGUF_ERR_OVERFLOW;
            }
            if (!zc_gguf_mul_u64(rows, row_sz, out_bytes)) {
                return ZC_GGUF_ERR_OVERFLOW;
            }
            return ZC_GGUF_OK;
        } else {
            /* Compact exact sparse BITCOS: dims[2] = total sign bytes across all rows */
            uint64_t total_signs = dims[2];
            uint64_t max_signs = 0u;
            uint64_t row_hdr_p = 0u;
            uint64_t fixed_part = 0u;
            if (!zc_gguf_mul_u64(rows, pbytes, &max_signs)) {
                return ZC_GGUF_ERR_OVERFLOW;
            }
            if (total_signs > max_signs) {
                return ZC_GGUF_ERR_FORMAT;
            }
            if (!zc_gguf_add_u64(8u, pbytes, &row_hdr_p) ||
                !zc_gguf_mul_u64(rows, row_hdr_p, &fixed_part) ||
                !zc_gguf_add_u64(fixed_part, total_signs, out_bytes)) {
                return ZC_GGUF_ERR_OVERFLOW;
            }
            return ZC_GGUF_OK;
        }
    }

    for (d = 1u; d < n_dims; ++d) {
        if (dims[d] == 0u) {
            return ZC_GGUF_ERR_FORMAT;
        }
        if (!zc_gguf_mul_u64(rows, dims[d], &rows)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
    }

    switch (type) {
    case ZC_GGUF_TYPE_F32: {
        uint64_t nelem = 0u;
        if (!zc_gguf_mul_u64(rows, cols, &nelem) || !zc_gguf_mul_u64(nelem, 4u, out_bytes)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
        return ZC_GGUF_OK;
    }
    case ZC_GGUF_TYPE_Q4_0: {
        uint64_t c_plus = 0u;
        uint64_t ng;
        uint64_t row_bytes = 0u;
        if (!zc_gguf_add_u64(cols, 31u, &c_plus)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
        ng = c_plus / 32u;
        if (!zc_gguf_mul_u64(ng, 18u, &row_bytes) || !zc_gguf_mul_u64(rows, row_bytes, out_bytes)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
        return ZC_GGUF_OK;
    }
    case ZC_GGUF_TYPE_U4_BLK32: {
        uint64_t c_plus = 0u;
        uint64_t ng;
        uint64_t row_bytes = 0u;
        if (!zc_gguf_add_u64(cols, 31u, &c_plus)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
        ng = c_plus / 32u;
        if (!zc_gguf_mul_u64(ng, 24u, &row_bytes) || !zc_gguf_mul_u64(rows, row_bytes, out_bytes)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
        return ZC_GGUF_OK;
    }
    case ZC_GGUF_TYPE_TMAC_I2: {
        uint64_t c_plus = 0u;
        uint64_t kg;
        uint64_t packed_sz = 0u;
        uint64_t scale_sz = 0u;
        if (!zc_gguf_add_u64(cols, 3u, &c_plus)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
        kg = c_plus / 4u;
        if (!zc_gguf_mul_u64(rows, kg, &packed_sz) ||
            !zc_gguf_mul_u64(rows, 4u, &scale_sz) ||
            !zc_gguf_add_u64(packed_sz, scale_sz, out_bytes)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
        return ZC_GGUF_OK;
    }
    default:
        return ZC_GGUF_ERR_TYPE;
    }
}

typedef struct ZcGgufCursor {
    const uint8_t *buf;
    size_t         len;
    size_t         pos;
} ZcGgufCursor;

static inline bool zc_gguf_cur_has(const ZcGgufCursor *cur, size_t need) {
    return (cur->pos <= cur->len) && (need <= (cur->len - cur->pos));
}

static inline int32_t zc_gguf_cur_read_u32(ZcGgufCursor *cur, uint32_t *out) {
    if (!zc_gguf_cur_has(cur, 4u)) {
        return ZC_GGUF_ERR_TRUNCATED;
    }
    *out = zc_gguf_load_u32_le(cur->buf + cur->pos);
    cur->pos += 4u;
    return ZC_GGUF_OK;
}

static inline int32_t zc_gguf_cur_read_u64(ZcGgufCursor *cur, uint64_t *out) {
    if (!zc_gguf_cur_has(cur, 8u)) {
        return ZC_GGUF_ERR_TRUNCATED;
    }
    *out = zc_gguf_load_u64_le(cur->buf + cur->pos);
    cur->pos += 8u;
    return ZC_GGUF_OK;
}

static inline int32_t zc_gguf_cur_read_str_slice(
    ZcGgufCursor   *cur,
    const uint8_t **out_ptr,
    uint64_t       *out_len
) {
    uint64_t slen = 0u;
    int32_t rc = zc_gguf_cur_read_u64(cur, &slen);
    if (rc != ZC_GGUF_OK) {
        return rc;
    }
    if (slen > (uint64_t)(cur->len - cur->pos)) {
        return ZC_GGUF_ERR_TRUNCATED;
    }
    *out_ptr = cur->buf + cur->pos;
    *out_len = slen;
    cur->pos += (size_t)slen;
    return ZC_GGUF_OK;
}

static inline size_t zc_gguf_meta_scalar_size(uint32_t t) {
    switch (t) {
    case ZC_GGUF_META_UINT8:
    case ZC_GGUF_META_INT8:
    case ZC_GGUF_META_BOOL:
        return 1u;
    case ZC_GGUF_META_UINT16:
    case ZC_GGUF_META_INT16:
        return 2u;
    case ZC_GGUF_META_UINT32:
    case ZC_GGUF_META_INT32:
    case ZC_GGUF_META_FLOAT32:
        return 4u;
    case ZC_GGUF_META_UINT64:
    case ZC_GGUF_META_INT64:
    case ZC_GGUF_META_FLOAT64:
        return 8u;
    default:
        return 0u;
    }
}

static inline int32_t zc_gguf_skip_meta_value(ZcGgufCursor *cur, uint32_t vtype, uint32_t depth) {
    size_t sz;
    if (depth > ZC_GGUF_MAX_ARRAY_DEPTH) {
        return ZC_GGUF_ERR_LIMIT;
    }
    sz = zc_gguf_meta_scalar_size(vtype);
    if (sz > 0u) {
        if (!zc_gguf_cur_has(cur, sz)) {
            return ZC_GGUF_ERR_TRUNCATED;
        }
        cur->pos += sz;
        return ZC_GGUF_OK;
    }
    if (vtype == (uint32_t)ZC_GGUF_META_STRING) {
        const uint8_t *sp = NULL;
        uint64_t sl = 0u;
        return zc_gguf_cur_read_str_slice(cur, &sp, &sl);
    }
    if (vtype == (uint32_t)ZC_GGUF_META_ARRAY) {
        uint32_t etype = 0u;
        uint64_t cnt = 0u;
        int32_t rc = zc_gguf_cur_read_u32(cur, &etype);
        if (rc != ZC_GGUF_OK) {
            return rc;
        }
        rc = zc_gguf_cur_read_u64(cur, &cnt);
        if (rc != ZC_GGUF_OK) {
            return rc;
        }
        {
            size_t esz = zc_gguf_meta_scalar_size(etype);
            if (esz > 0u) {
                uint64_t rem = (uint64_t)(cur->len - cur->pos);
                if (cnt > (rem / (uint64_t)esz)) {
                    return ZC_GGUF_ERR_TRUNCATED;
                }
                cur->pos += (size_t)(cnt * (uint64_t)esz);
                return ZC_GGUF_OK;
            }
        }
        {
            uint64_t i;
            for (i = 0u; i < cnt; ++i) {
                rc = zc_gguf_skip_meta_value(cur, etype, depth + 1u);
                if (rc != ZC_GGUF_OK) {
                    return rc;
                }
            }
        }
        return ZC_GGUF_OK;
    }
    return ZC_GGUF_ERR_TYPE;
}

static inline int32_t zc_gguf_parse_meta_kv(ZcGgufCursor *cur, ZcGgufMeta *out) {
    const uint8_t *kptr = NULL;
    uint64_t klen = 0u;
    uint32_t vtype = 0u;
    int32_t rc;

    memset(out, 0, sizeof(*out));
    rc = zc_gguf_cur_read_str_slice(cur, &kptr, &klen);
    if (rc != ZC_GGUF_OK) {
        return rc;
    }
    if (klen == 0u || klen >= (uint64_t)ZC_GGUF_MAX_NAME_LEN) {
        return ZC_GGUF_ERR_LIMIT;
    }
    memcpy(out->key, kptr, (size_t)klen);
    out->key[klen] = '\0';
    out->key_len = (uint32_t)klen;

    rc = zc_gguf_cur_read_u32(cur, &vtype);
    if (rc != ZC_GGUF_OK) {
        return rc;
    }
    out->type = (ZcGgufMetaType)vtype;

    switch (vtype) {
    case ZC_GGUF_META_UINT8:
        if (!zc_gguf_cur_has(cur, 1u)) { return ZC_GGUF_ERR_TRUNCATED; }
        out->u64_val = (uint64_t)cur->buf[cur->pos];
        cur->pos += 1u;
        return ZC_GGUF_OK;
    case ZC_GGUF_META_INT8: {
        int8_t v = 0;
        if (!zc_gguf_cur_has(cur, 1u)) { return ZC_GGUF_ERR_TRUNCATED; }
        memcpy(&v, cur->buf + cur->pos, 1u);
        out->i64_val = (int64_t)v;
        cur->pos += 1u;
        return ZC_GGUF_OK;
    }
    case ZC_GGUF_META_BOOL:
        if (!zc_gguf_cur_has(cur, 1u)) { return ZC_GGUF_ERR_TRUNCATED; }
        out->bool_val = (cur->buf[cur->pos] != 0u);
        out->u64_val = out->bool_val ? 1u : 0u;
        cur->pos += 1u;
        return ZC_GGUF_OK;
    case ZC_GGUF_META_UINT16:
        if (!zc_gguf_cur_has(cur, 2u)) { return ZC_GGUF_ERR_TRUNCATED; }
        out->u64_val = (uint64_t)zc_gguf_load_u16_le(cur->buf + cur->pos);
        cur->pos += 2u;
        return ZC_GGUF_OK;
    case ZC_GGUF_META_INT16: {
        uint16_t raw = 0u;
        int16_t v = 0;
        if (!zc_gguf_cur_has(cur, 2u)) { return ZC_GGUF_ERR_TRUNCATED; }
        raw = zc_gguf_load_u16_le(cur->buf + cur->pos);
        memcpy(&v, &raw, 2u);
        out->i64_val = (int64_t)v;
        cur->pos += 2u;
        return ZC_GGUF_OK;
    }
    case ZC_GGUF_META_UINT32:
        if (!zc_gguf_cur_has(cur, 4u)) { return ZC_GGUF_ERR_TRUNCATED; }
        out->u64_val = (uint64_t)zc_gguf_load_u32_le(cur->buf + cur->pos);
        cur->pos += 4u;
        return ZC_GGUF_OK;
    case ZC_GGUF_META_INT32: {
        uint32_t raw = 0u;
        int32_t v = 0;
        if (!zc_gguf_cur_has(cur, 4u)) { return ZC_GGUF_ERR_TRUNCATED; }
        raw = zc_gguf_load_u32_le(cur->buf + cur->pos);
        memcpy(&v, &raw, 4u);
        out->i64_val = (int64_t)v;
        cur->pos += 4u;
        return ZC_GGUF_OK;
    }
    case ZC_GGUF_META_FLOAT32:
        if (!zc_gguf_cur_has(cur, 4u)) { return ZC_GGUF_ERR_TRUNCATED; }
        out->f32_val = zc_gguf_load_f32_le(cur->buf + cur->pos);
        cur->pos += 4u;
        return ZC_GGUF_OK;
    case ZC_GGUF_META_UINT64:
        if (!zc_gguf_cur_has(cur, 8u)) { return ZC_GGUF_ERR_TRUNCATED; }
        out->u64_val = zc_gguf_load_u64_le(cur->buf + cur->pos);
        cur->pos += 8u;
        return ZC_GGUF_OK;
    case ZC_GGUF_META_INT64: {
        uint64_t raw = 0u;
        int64_t v = 0;
        if (!zc_gguf_cur_has(cur, 8u)) { return ZC_GGUF_ERR_TRUNCATED; }
        raw = zc_gguf_load_u64_le(cur->buf + cur->pos);
        memcpy(&v, &raw, 8u);
        out->i64_val = v;
        cur->pos += 8u;
        return ZC_GGUF_OK;
    }
    case ZC_GGUF_META_FLOAT64:
        if (!zc_gguf_cur_has(cur, 8u)) { return ZC_GGUF_ERR_TRUNCATED; }
        out->f64_val = zc_gguf_load_f64_le(cur->buf + cur->pos);
        cur->pos += 8u;
        return ZC_GGUF_OK;
    case ZC_GGUF_META_STRING:
        return zc_gguf_cur_read_str_slice(cur, &out->str_ptr, &out->str_len);
    case ZC_GGUF_META_ARRAY: {
        uint32_t etype = 0u;
        uint64_t cnt = 0u;
        rc = zc_gguf_cur_read_u32(cur, &etype);
        if (rc != ZC_GGUF_OK) { return rc; }
        rc = zc_gguf_cur_read_u64(cur, &cnt);
        if (rc != ZC_GGUF_OK) { return rc; }
        out->arr_elem_type = etype;
        out->arr_count = cnt;
        {
            size_t esz = zc_gguf_meta_scalar_size(etype);
            if (esz > 0u) {
                uint64_t rem = (uint64_t)(cur->len - cur->pos);
                if (cnt > (rem / (uint64_t)esz)) {
                    return ZC_GGUF_ERR_TRUNCATED;
                }
                cur->pos += (size_t)(cnt * (uint64_t)esz);
                return ZC_GGUF_OK;
            }
        }
        {
            uint64_t i;
            for (i = 0u; i < cnt; ++i) {
                rc = zc_gguf_skip_meta_value(cur, etype, 1u);
                if (rc != ZC_GGUF_OK) {
                    return rc;
                }
            }
        }
        return ZC_GGUF_OK;
    }
    default:
        return ZC_GGUF_ERR_TYPE;
    }
}

/*
 * Zero-copy GGUF v3 binary buffer parser (0 malloc, strict-aliasing safe, overflow-proof).
 */
static inline int32_t zc_gguf_parse_buffer(
    const uint8_t *buf,
    size_t         buf_len,
    ZcGgufFile    *out_file
) {
    ZcGgufCursor cur;
    uint32_t magic = 0u;
    uint32_t version = 0u;
    uint64_t n_tensors = 0u;
    uint64_t n_kv = 0u;
    uint64_t aligned_data_off = 0u;
    uint64_t i;
    int32_t rc;

    if (buf == NULL || out_file == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    memset(out_file, 0, sizeof(*out_file));
    out_file->buf = buf;
    out_file->buf_len = buf_len;
    out_file->alignment = ZC_GGUF_DEFAULT_ALIGNMENT;
    out_file->rms_eps = 1e-5f;
    out_file->rope_theta = 10000.0f;

    if (buf_len < 24u) {
        return ZC_GGUF_ERR_TRUNCATED;
    }

    cur.buf = buf;
    cur.len = buf_len;
    cur.pos = 0u;

    rc = zc_gguf_cur_read_u32(&cur, &magic);
    if (rc != ZC_GGUF_OK) { return rc; }
    if (magic != ZC_GGUF_MAGIC) {
        return ZC_GGUF_ERR_MAGIC;
    }

    rc = zc_gguf_cur_read_u32(&cur, &version);
    if (rc != ZC_GGUF_OK) { return rc; }
    if (version != ZC_GGUF_VERSION) {
        return ZC_GGUF_ERR_VERSION;
    }
    out_file->version = version;

    rc = zc_gguf_cur_read_u64(&cur, &n_tensors);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_cur_read_u64(&cur, &n_kv);
    if (rc != ZC_GGUF_OK) { return rc; }

    if (n_tensors > (uint64_t)ZC_GGUF_MAX_TENSORS || n_kv > (uint64_t)ZC_GGUF_MAX_KV) {
        return ZC_GGUF_ERR_LIMIT;
    }
    out_file->tensor_count = n_tensors;
    out_file->kv_count = n_kv;

    /* Parse metadata KVs */
    for (i = 0u; i < n_kv; ++i) {
        ZcGgufMeta *m = &out_file->kv[i];
        rc = zc_gguf_parse_meta_kv(&cur, m);
        if (rc != ZC_GGUF_OK) {
            return rc;
        }
        if (zc_gguf_str_eq(m->key, m->key_len, "general.alignment")) {
            uint64_t a = m->u64_val;
            if ((m->type != ZC_GGUF_META_UINT32 && m->type != ZC_GGUF_META_UINT64) ||
                a == 0u || a > (uint64_t)ZC_GGUF_MAX_ALIGNMENT || ((a & (a - 1u)) != 0u)) {
                return ZC_GGUF_ERR_ALIGN;
            }
            out_file->alignment = (uint32_t)a;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "llama.embedding_length")) {
            if ((m->type != ZC_GGUF_META_UINT32 && m->type != ZC_GGUF_META_UINT64) ||
                m->u64_val > (uint64_t)UINT32_MAX) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->dim = (uint32_t)m->u64_val;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "llama.feed_forward_length")) {
            if ((m->type != ZC_GGUF_META_UINT32 && m->type != ZC_GGUF_META_UINT64) ||
                m->u64_val > (uint64_t)UINT32_MAX) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->hidden_dim = (uint32_t)m->u64_val;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "llama.attention.head_count")) {
            if ((m->type != ZC_GGUF_META_UINT32 && m->type != ZC_GGUF_META_UINT64) ||
                m->u64_val > (uint64_t)UINT32_MAX) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->num_q_heads = (uint32_t)m->u64_val;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "llama.attention.head_count_kv")) {
            if ((m->type != ZC_GGUF_META_UINT32 && m->type != ZC_GGUF_META_UINT64) ||
                m->u64_val > (uint64_t)UINT32_MAX) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->num_kv_heads = (uint32_t)m->u64_val;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "llama.block_count")) {
            if ((m->type != ZC_GGUF_META_UINT32 && m->type != ZC_GGUF_META_UINT64) ||
                m->u64_val > (uint64_t)UINT32_MAX) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->num_layers = (uint32_t)m->u64_val;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "llama.vocab_size")) {
            if ((m->type != ZC_GGUF_META_UINT32 && m->type != ZC_GGUF_META_UINT64) ||
                m->u64_val > (uint64_t)UINT32_MAX) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->vocab_size = (uint32_t)m->u64_val;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "zc.quant_type")) {
            if ((m->type != ZC_GGUF_META_UINT32 && m->type != ZC_GGUF_META_UINT64) ||
                m->u64_val > (uint64_t)UINT32_MAX) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->quant_type = (uint32_t)m->u64_val;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "llama.attention.layer_norm_rms_epsilon")) {
            if (m->type != ZC_GGUF_META_FLOAT32) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->rms_eps = m->f32_val;
        } else if (zc_gguf_str_eq(m->key, m->key_len, "llama.rope.freq_base")) {
            if (m->type != ZC_GGUF_META_FLOAT32) {
                return ZC_GGUF_ERR_FORMAT;
            }
            out_file->rope_theta = m->f32_val;
        }
    }

    /* Parse tensor headers */
    for (i = 0u; i < n_tensors; ++i) {
        ZcGgufTensorInfo *ti = &out_file->tensors[i];
        const uint8_t *nptr = NULL;
        uint64_t nlen = 0u;
        uint32_t nd = 0u;
        uint32_t ttype = 0u;
        uint64_t toff = 0u;
        uint32_t d;

        rc = zc_gguf_cur_read_str_slice(&cur, &nptr, &nlen);
        if (rc != ZC_GGUF_OK) { return rc; }
        if (nlen == 0u || nlen >= (uint64_t)ZC_GGUF_MAX_NAME_LEN) {
            return ZC_GGUF_ERR_LIMIT;
        }
        memcpy(ti->name, nptr, (size_t)nlen);
        ti->name[nlen] = '\0';
        ti->name_len = (uint32_t)nlen;

        rc = zc_gguf_cur_read_u32(&cur, &nd);
        if (rc != ZC_GGUF_OK) { return rc; }
        if (nd == 0u || nd > ZC_GGUF_MAX_DIMS) {
            return ZC_GGUF_ERR_FORMAT;
        }
        ti->n_dims = nd;

        for (d = 0u; d < nd; ++d) {
            rc = zc_gguf_cur_read_u64(&cur, &ti->dims[d]);
            if (rc != ZC_GGUF_OK) { return rc; }
        }

        rc = zc_gguf_cur_read_u32(&cur, &ttype);
        if (rc != ZC_GGUF_OK) { return rc; }
        ti->type = (ZcGgufTensorType)ttype;

        rc = zc_gguf_cur_read_u64(&cur, &toff);
        if (rc != ZC_GGUF_OK) { return rc; }
        ti->offset = toff;

        rc = zc_gguf_tensor_bytes(ti->type, ti->n_dims, ti->dims, &ti->byte_size);
        if (rc != ZC_GGUF_OK) { return rc; }
    }

    /* Compute aligned data_offset and verify overflow-safe bounds for EVERY tensor */
    if (!zc_gguf_align_up_u64((uint64_t)cur.pos, (uint64_t)out_file->alignment, &aligned_data_off)) {
        return ZC_GGUF_ERR_OVERFLOW;
    }
    if (aligned_data_off > (uint64_t)buf_len) {
        return ZC_GGUF_ERR_TRUNCATED;
    }
    out_file->data_offset = (size_t)aligned_data_off;

    for (i = 0u; i < n_tensors; ++i) {
        ZcGgufTensorInfo *ti = &out_file->tensors[i];
        uint64_t avail = (uint64_t)buf_len - aligned_data_off;
        if ((ti->offset % (uint64_t)out_file->alignment) != 0u) {
            return ZC_GGUF_ERR_ALIGN;
        }
        if (ti->offset > avail) {
            return ZC_GGUF_ERR_BOUNDS;
        }
        if (ti->byte_size > (avail - ti->offset)) {
            return ZC_GGUF_ERR_BOUNDS;
        }
        ti->data = buf + out_file->data_offset + (size_t)ti->offset;
    }

    return ZC_GGUF_OK;
}

static inline const ZcGgufMeta *zc_gguf_find_meta(const ZcGgufFile *gf, const char *key) {
    uint64_t i;
    if (gf == NULL || key == NULL) {
        return NULL;
    }
    for (i = 0u; i < gf->kv_count; ++i) {
        if (zc_gguf_str_eq(gf->kv[i].key, gf->kv[i].key_len, key)) {
            return &gf->kv[i];
        }
    }
    return NULL;
}

static inline const ZcGgufTensorInfo *zc_gguf_find_tensor(const ZcGgufFile *gf, const char *name) {
    uint64_t i;
    if (gf == NULL || name == NULL) {
        return NULL;
    }
    for (i = 0u; i < gf->tensor_count; ++i) {
        if (zc_gguf_str_eq(gf->tensors[i].name, gf->tensors[i].name_len, name)) {
            return &gf->tensors[i];
        }
    }
    return NULL;
}

/* ============================================================================
 * Zero-Malloc GGUF v3 Binary Model Writer (`zc_gguf_write_minimal_model`)
 * ============================================================================ */

typedef struct ZcGgufWriter {
    uint8_t *buf;
    size_t   cap;
    size_t   pos;
} ZcGgufWriter;

static inline int32_t zc_gguf_wr_bytes(ZcGgufWriter *w, const void *src, size_t n) {
    if (w == NULL || w->buf == NULL || (n > 0u && src == NULL)) {
        return ZC_GGUF_ERR_ARG;
    }
    if (w->pos > w->cap || n > (w->cap - w->pos)) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    if (n > 0u) {
        memcpy(w->buf + w->pos, src, n);
        w->pos += n;
    }
    return ZC_GGUF_OK;
}

static inline int32_t zc_gguf_wr_u32(ZcGgufWriter *w, uint32_t v) {
    if (w == NULL || w->buf == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (w->pos > w->cap || 4u > (w->cap - w->pos)) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    zc_gguf_store_u32_le(w->buf + w->pos, v);
    w->pos += 4u;
    return ZC_GGUF_OK;
}

static inline int32_t zc_gguf_wr_u64(ZcGgufWriter *w, uint64_t v) {
    if (w == NULL || w->buf == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (w->pos > w->cap || 8u > (w->cap - w->pos)) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    zc_gguf_store_u64_le(w->buf + w->pos, v);
    w->pos += 8u;
    return ZC_GGUF_OK;
}

static inline int32_t zc_gguf_wr_f32(ZcGgufWriter *w, float v) {
    if (w == NULL || w->buf == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (w->pos > w->cap || 4u > (w->cap - w->pos)) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    zc_gguf_store_f32_le(w->buf + w->pos, v);
    w->pos += 4u;
    return ZC_GGUF_OK;
}

static inline int32_t zc_gguf_wr_str(ZcGgufWriter *w, const char *s) {
    if (w == NULL || s == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    size_t slen = strlen(s);
    int32_t rc = zc_gguf_wr_u64(w, (uint64_t)slen);
    if (rc != ZC_GGUF_OK) { return rc; }
    return zc_gguf_wr_bytes(w, s, slen);
}

static inline int32_t zc_gguf_wr_kv_u32(ZcGgufWriter *w, const char *k, uint32_t v) {
    int32_t rc = zc_gguf_wr_str(w, k);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_u32(w, (uint32_t)ZC_GGUF_META_UINT32);
    if (rc != ZC_GGUF_OK) { return rc; }
    return zc_gguf_wr_u32(w, v);
}

static inline int32_t zc_gguf_wr_kv_f32(ZcGgufWriter *w, const char *k, float v) {
    int32_t rc = zc_gguf_wr_str(w, k);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_u32(w, (uint32_t)ZC_GGUF_META_FLOAT32);
    if (rc != ZC_GGUF_OK) { return rc; }
    return zc_gguf_wr_f32(w, v);
}

static inline int32_t zc_gguf_wr_kv_str(ZcGgufWriter *w, const char *k, const char *v) {
    int32_t rc = zc_gguf_wr_str(w, k);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_u32(w, (uint32_t)ZC_GGUF_META_STRING);
    if (rc != ZC_GGUF_OK) { return rc; }
    return zc_gguf_wr_str(w, v);
}

static inline int32_t zc_gguf_wr_pad_align(ZcGgufWriter *w, uint32_t align) {
    uint64_t target = 0u;
    size_t pad;
    if (!zc_gguf_align_up_u64((uint64_t)w->pos, (uint64_t)align, &target)) {
        return ZC_GGUF_ERR_OVERFLOW;
    }
    if (target > (uint64_t)w->cap) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    pad = (size_t)target - w->pos;
    if (pad > 0u) {
        memset(w->buf + w->pos, 0, pad);
        w->pos += pad;
    }
    return ZC_GGUF_OK;
}

static inline int32_t zc_gguf_wr_tensor_hdr(
    ZcGgufWriter    *w,
    const char      *name,
    uint32_t         n_dims,
    const uint64_t  *dims,
    ZcGgufTensorType type,
    uint64_t         rel_offset
) {
    uint32_t d;
    int32_t rc = zc_gguf_wr_str(w, name);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_u32(w, n_dims);
    if (rc != ZC_GGUF_OK) { return rc; }
    for (d = 0u; d < n_dims; ++d) {
        rc = zc_gguf_wr_u64(w, dims[d]);
        if (rc != ZC_GGUF_OK) { return rc; }
    }
    rc = zc_gguf_wr_u32(w, (uint32_t)type);
    if (rc != ZC_GGUF_OK) { return rc; }
    return zc_gguf_wr_u64(w, rel_offset);
}

/* Deterministic weight generator (zero malloc, bit-exact across all OSes/compilers). */
static inline float zc_gguf_synth_weight(uint32_t seed, uint32_t r, uint32_t c) {
    uint64_t x = ((uint64_t)seed * UINT64_C(0x9E3779B97F4A7C15))
               ^ ((uint64_t)(r + 1u) * UINT64_C(0xBF58476D1CE4E5B9))
               ^ ((uint64_t)(c + 1u) * UINT64_C(0x94D049BB133111EB));
    x ^= x >> 30u;
    x *= UINT64_C(0xBF58476D1CE4E5B9);
    x ^= x >> 27u;
    x *= UINT64_C(0x94D049BB133111EB);
    x ^= x >> 31u;
    {
        int32_t s = (int32_t)(x & 0xFFFFu) - 32768;
        return ((float)s) * (0.25f / 32768.0f);
    }
}

/* Deterministic sparse ternary weight in {-1, 0, +1} (~55% zeros for BITCOS/T-MAC). */
static inline int8_t zc_gguf_synth_ternary(uint32_t seed, uint32_t r, uint32_t c) {
    uint64_t x = ((uint64_t)seed * UINT64_C(0x9E3779B97F4A7C15))
               ^ ((uint64_t)(r + 1u) * UINT64_C(0xBF58476D1CE4E5B9))
               ^ ((uint64_t)(c + 1u) * UINT64_C(0x94D049BB133111EB));
    x ^= x >> 30u;
    x *= UINT64_C(0xBF58476D1CE4E5B9);
    x ^= x >> 27u;
    {
        uint32_t bucket = (uint32_t)(x % 20u);
        if (bucket < 11u) { return 0; }
        if (bucket < 16u) { return 1; }
        return -1;
    }
}

static inline uint64_t zc_gguf_synth_bitcos_sign_bytes(
    uint32_t seed,
    uint32_t rows,
    uint32_t cols
) {
    uint64_t total_sb = 0u;
    uint32_t r;
    for (r = 0u; r < rows; ++r) {
        uint32_t nnz = 0u;
        uint32_t c;
        for (c = 0u; c < cols; ++c) {
            if (zc_gguf_synth_ternary(seed, r, c) != 0) {
                nnz += 1u;
            }
        }
        total_sb += (uint64_t)zc_bitcos_sign_bytes(nnz);
    }
    return total_sb;
}

static inline int32_t zc_gguf_write_quant_matrix_payload(
    ZcGgufWriter    *w,
    ZcGgufTensorType qtype,
    uint32_t         rows,
    uint32_t         cols,
    uint32_t         seed
) {
    if (cols == 0u || rows == 0u || cols > ZC_LLM_MAX_ROW_COLS) {
        return ZC_GGUF_ERR_ARG;
    }
    if (qtype == ZC_GGUF_TYPE_U4_BLK32) {
        uint32_t ng = zc_ai_u4_num_groups(cols);
        size_t q4_row_b = (size_t)ng * (size_t)ZC_AI_U4_BYTES_PER_GROUP;
        size_t q4_total = (size_t)rows * q4_row_b;
        size_t sc_total = (size_t)rows * (size_t)ng * 4u;
        size_t total = q4_total + (sc_total * 2u);
        uint8_t *base;
        uint32_t r;
        if (total > (w->cap - w->pos)) {
            return ZC_GGUF_ERR_SCRATCH;
        }
        base = w->buf + w->pos;
        for (r = 0u; r < rows; ++r) {
            float row_f[ZC_LLM_MAX_ROW_COLS];
            float sc_f[ZC_LLM_MAX_ROW_COLS / ZC_AI_U4_GROUP_SIZE];
            float zp_f[ZC_LLM_MAX_ROW_COLS / ZC_AI_U4_GROUP_SIZE];
            uint32_t c;
            uint32_t g;
            for (c = 0u; c < cols; ++c) {
                row_f[c] = zc_gguf_synth_weight(seed, r, c);
            }
            zc_ai_u4_quantize_row(row_f, cols, base + ((size_t)r * q4_row_b), sc_f, zp_f);
            for (g = 0u; g < ng; ++g) {
                size_t idx = ((size_t)r * (size_t)ng) + (size_t)g;
                zc_gguf_store_f32_le(base + q4_total + (idx * 4u), sc_f[g]);
                zc_gguf_store_f32_le(base + q4_total + sc_total + (idx * 4u), zp_f[g]);
            }
        }
        w->pos += total;
        return ZC_GGUF_OK;
    }
    if (qtype == ZC_GGUF_TYPE_BITCOS) {
        uint32_t pbytes = zc_bitcos_presence_bytes(cols);
        uint32_t r;
        for (r = 0u; r < rows; ++r) {
            int8_t w_tern[ZC_LLM_MAX_ROW_COLS];
            uint8_t pres[ZC_LLM_MAX_ROW_COLS / 8u];
            uint8_t signs[ZC_LLM_MAX_ROW_COLS / 8u];
            ZcBitcosRow brow;
            uint32_t c;
            uint32_t sbytes;
            float scale = 0.08f + (0.002f * (float)(r & 15u));
            int32_t rc;
            for (c = 0u; c < cols; ++c) {
                w_tern[c] = zc_gguf_synth_ternary(seed, r, c);
            }
            memset(signs, 0, sizeof(signs));
            if (zc_bitcos_pack(w_tern, cols, scale, pres, signs, &brow) != ZC_SUBBIT_OK) {
                return ZC_GGUF_ERR_FORMAT;
            }
            sbytes = zc_bitcos_sign_bytes(brow.nnz);
            rc = zc_gguf_wr_u32(w, brow.nnz);
            if (rc != ZC_GGUF_OK) { return rc; }
            rc = zc_gguf_wr_f32(w, scale);
            if (rc != ZC_GGUF_OK) { return rc; }
            rc = zc_gguf_wr_bytes(w, pres, (size_t)pbytes);
            if (rc != ZC_GGUF_OK) { return rc; }
            if (sbytes > 0u) {
                rc = zc_gguf_wr_bytes(w, signs, (size_t)sbytes);
                if (rc != ZC_GGUF_OK) { return rc; }
            }
        }
        return ZC_GGUF_OK;
    }
    if (qtype == ZC_GGUF_TYPE_TMAC_I2) {
        uint32_t kg_cnt = zc_tmac_i2_k_groups(cols);
        size_t packed_sz = (size_t)kg_cnt * (size_t)rows;
        size_t scale_sz = (size_t)rows * 4u;
        uint8_t *base;
        uint32_t kg;
        uint32_t r;
        if ((packed_sz + scale_sz) > (w->cap - w->pos)) {
            return ZC_GGUF_ERR_SCRATCH;
        }
        base = w->buf + w->pos;
        for (kg = 0u; kg < kg_cnt; ++kg) {
            uint32_t kbase = kg * 4u;
            uint32_t lim = ((kbase + 4u) <= cols) ? 4u : (cols - kbase);
            uint8_t *dst = base + ((size_t)kg * (size_t)rows);
            for (r = 0u; r < rows; ++r) {
                uint8_t pos_nib = 0u;
                uint8_t neg_nib = 0u;
                uint32_t b;
                for (b = 0u; b < lim; ++b) {
                    int8_t tv = zc_gguf_synth_ternary(seed, r, kbase + b);
                    if (tv > 0) {
                        pos_nib = (uint8_t)(pos_nib | (uint8_t)(1u << b));
                    } else if (tv < 0) {
                        neg_nib = (uint8_t)(neg_nib | (uint8_t)(1u << b));
                    }
                }
                dst[r] = (uint8_t)(pos_nib | (uint8_t)(neg_nib << 4u));
            }
        }
        for (r = 0u; r < rows; ++r) {
            float scale = 0.08f + (0.002f * (float)(r & 15u));
            zc_gguf_store_f32_le(base + packed_sz + ((size_t)r * 4u), scale);
        }
        w->pos += packed_sz + scale_sz;
        return ZC_GGUF_OK;
    }
    return ZC_GGUF_ERR_TYPE;
}

typedef struct ZcGgufModelSpec {
    uint32_t         dim;
    uint32_t         hidden_dim;
    uint32_t         num_q_heads;
    uint32_t         num_kv_heads;
    uint32_t         vocab_size;
    uint32_t         alignment;
    ZcGgufTensorType quant_type; /* U4_BLK32, BITCOS, or TMAC_I2 */
    bool             include_q4_0_probe;
} ZcGgufModelSpec;

/*
 * Synthesizes a complete, spec-compliant binary GGUF v3 LLM model into caller RAM
 * (0 malloc!). Contains 10 metadata KVs and 12 (or 13 with optional Q4_0 probe) tensors.
 */
static inline int32_t zc_gguf_write_minimal_model(
    const ZcGgufModelSpec *spec,
    uint8_t               *out_buf,
    size_t                 out_cap,
    size_t                *out_size
) {
    ZcGgufWriter w;
    uint32_t align;
    uint32_t kv_dim;
    uint32_t head_dim;
    uint32_t n_tensors;
    uint64_t rel_off = 0u;
    uint64_t t_off[13];
    uint64_t t_bytes[13];
    uint32_t t_ndims[13];
    uint64_t t_dims[13][ZC_GGUF_MAX_DIMS];
    ZcGgufTensorType t_types[13];
    static const char *const k_names[13] = {
        "token_embd.weight",
        "blk.0.attn_norm.weight",
        "blk.0.attn_q.weight",
        "blk.0.attn_k.weight",
        "blk.0.attn_v.weight",
        "blk.0.attn_output.weight",
        "blk.0.ffn_norm.weight",
        "blk.0.ffn_gate.weight",
        "blk.0.ffn_up.weight",
        "blk.0.ffn_down.weight",
        "output_norm.weight",
        "output.weight",
        "probe.q4_0.weight"
    };
    uint32_t idx;
    int32_t rc;

    if (spec == NULL || out_buf == NULL || out_size == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (spec->dim == 0u || spec->hidden_dim == 0u || spec->vocab_size == 0u ||
        spec->num_q_heads == 0u || spec->num_kv_heads == 0u ||
        (spec->dim % spec->num_q_heads) != 0u ||
        (spec->num_q_heads % spec->num_kv_heads) != 0u ||
        spec->dim > ZC_LLM_MAX_ROW_COLS || spec->hidden_dim > ZC_LLM_MAX_ROW_COLS) {
        return ZC_GGUF_ERR_ARG;
    }
    if (spec->quant_type != ZC_GGUF_TYPE_U4_BLK32 &&
        spec->quant_type != ZC_GGUF_TYPE_BITCOS &&
        spec->quant_type != ZC_GGUF_TYPE_TMAC_I2) {
        return ZC_GGUF_ERR_TYPE;
    }

    align = (spec->alignment == 0u) ? ZC_GGUF_DEFAULT_ALIGNMENT : spec->alignment;
    if (align > ZC_GGUF_MAX_ALIGNMENT || ((align & (align - 1u)) != 0u)) {
        return ZC_GGUF_ERR_ALIGN;
    }

    head_dim = spec->dim / spec->num_q_heads;
    kv_dim = spec->num_kv_heads * head_dim;
    n_tensors = spec->include_q4_0_probe ? 13u : 12u;

    memset(t_dims, 0, sizeof(t_dims));

    /* 0: token_embd.weight [dim, vocab_size] F32 */
    t_ndims[0] = 2u; t_dims[0][0] = spec->dim; t_dims[0][1] = spec->vocab_size; t_types[0] = ZC_GGUF_TYPE_F32;
    /* 1: blk.0.attn_norm.weight [dim] F32 */
    t_ndims[1] = 1u; t_dims[1][0] = spec->dim; t_types[1] = ZC_GGUF_TYPE_F32;
    /* 2..5: Q, K, V, O */
    t_types[2] = spec->quant_type; t_dims[2][0] = spec->dim; t_dims[2][1] = spec->dim;
    t_types[3] = spec->quant_type; t_dims[3][0] = spec->dim; t_dims[3][1] = kv_dim;
    t_types[4] = spec->quant_type; t_dims[4][0] = spec->dim; t_dims[4][1] = kv_dim;
    t_types[5] = spec->quant_type; t_dims[5][0] = spec->dim; t_dims[5][1] = spec->dim;
    /* 6: blk.0.ffn_norm.weight [dim] F32 */
    t_ndims[6] = 1u; t_dims[6][0] = spec->dim; t_types[6] = ZC_GGUF_TYPE_F32;
    /* 7..9: gate, up, down */
    t_types[7] = spec->quant_type; t_dims[7][0] = spec->dim;        t_dims[7][1] = spec->hidden_dim;
    t_types[8] = spec->quant_type; t_dims[8][0] = spec->dim;        t_dims[8][1] = spec->hidden_dim;
    t_types[9] = spec->quant_type; t_dims[9][0] = spec->hidden_dim; t_dims[9][1] = spec->dim;
    /* 10: output_norm.weight [dim] F32 */
    t_ndims[10] = 1u; t_dims[10][0] = spec->dim; t_types[10] = ZC_GGUF_TYPE_F32;
    /* 11: output.weight (lm_head) [dim, vocab_size] F32 */
    t_ndims[11] = 2u; t_dims[11][0] = spec->dim; t_dims[11][1] = spec->vocab_size; t_types[11] = ZC_GGUF_TYPE_F32;
    /* 12: optional Q4_0 probe [64, 4] */
    t_ndims[12] = 2u; t_dims[12][0] = 64u; t_dims[12][1] = 4u; t_types[12] = ZC_GGUF_TYPE_Q4_0;

    for (idx = 2u; idx <= 9u; ++idx) {
        if (idx == 6u) { continue; }
        if (spec->quant_type == ZC_GGUF_TYPE_BITCOS) {
            t_ndims[idx] = 3u;
            t_dims[idx][2] = zc_gguf_synth_bitcos_sign_bytes(
                100u + idx, (uint32_t)t_dims[idx][1], (uint32_t)t_dims[idx][0]
            );
        } else {
            t_ndims[idx] = 2u;
        }
    }

    for (idx = 0u; idx < n_tensors; ++idx) {
        uint64_t next_off = 0u;
        t_off[idx] = rel_off;
        rc = zc_gguf_tensor_bytes(t_types[idx], t_ndims[idx], t_dims[idx], &t_bytes[idx]);
        if (rc != ZC_GGUF_OK) { return rc; }
        if (!zc_gguf_add_u64(rel_off, t_bytes[idx], &next_off) ||
            !zc_gguf_align_up_u64(next_off, (uint64_t)align, &rel_off)) {
            return ZC_GGUF_ERR_OVERFLOW;
        }
    }

    w.buf = out_buf;
    w.cap = out_cap;
    w.pos = 0u;

    /* GGUF v3 header (24 bytes) */
    rc = zc_gguf_wr_u32(&w, ZC_GGUF_MAGIC);           if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_u32(&w, ZC_GGUF_VERSION);         if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_u64(&w, (uint64_t)n_tensors);     if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_u64(&w, 11u);                     if (rc != ZC_GGUF_OK) { return rc; }

    /* 11 Metadata KV pairs */
    rc = zc_gguf_wr_kv_str(&w, "general.architecture", "llama");               if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_u32(&w, "general.alignment", align);                    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_u32(&w, "llama.embedding_length", spec->dim);           if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_u32(&w, "llama.feed_forward_length", spec->hidden_dim); if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_u32(&w, "llama.attention.head_count", spec->num_q_heads);  if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_u32(&w, "llama.attention.head_count_kv", spec->num_kv_heads); if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_u32(&w, "llama.block_count", 1u);                       if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_u32(&w, "llama.vocab_size", spec->vocab_size);          if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_f32(&w, "llama.attention.layer_norm_rms_epsilon", 1e-5f); if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_f32(&w, "llama.rope.freq_base", 10000.0f);              if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_wr_kv_u32(&w, "zc.quant_type", (uint32_t)spec->quant_type);   if (rc != ZC_GGUF_OK) { return rc; }

    /* Tensor info table */
    for (idx = 0u; idx < n_tensors; ++idx) {
        rc = zc_gguf_wr_tensor_hdr(&w, k_names[idx], t_ndims[idx], t_dims[idx], t_types[idx], t_off[idx]);
        if (rc != ZC_GGUF_OK) { return rc; }
    }

    /* Pad header to general.alignment */
    rc = zc_gguf_wr_pad_align(&w, align);
    if (rc != ZC_GGUF_OK) { return rc; }

    /* Emit tensor payloads aligned to general.alignment */
    for (idx = 0u; idx < n_tensors; ++idx) {
        size_t start_pos = w.pos;
        if (idx == 0u || idx == 11u) {
            uint32_t r;
            uint32_t c;
            uint32_t rows = (uint32_t)t_dims[idx][1];
            uint32_t cols = (uint32_t)t_dims[idx][0];
            for (r = 0u; r < rows; ++r) {
                for (c = 0u; c < cols; ++c) {
                    rc = zc_gguf_wr_f32(&w, zc_gguf_synth_weight(100u + idx, r, c));
                    if (rc != ZC_GGUF_OK) { return rc; }
                }
            }
        } else if (idx == 1u || idx == 6u || idx == 10u) {
            uint32_t c;
            for (c = 0u; c < spec->dim; ++c) {
                float nw = 0.9f + (0.2f * (float)(c & 7u) / 7.0f);
                rc = zc_gguf_wr_f32(&w, nw);
                if (rc != ZC_GGUF_OK) { return rc; }
            }
        } else if (idx == 12u) {
            /* Q4_0 probe payload: 4 rows * 2 blocks * 18 bytes = 144 bytes */
            uint8_t blk[18];
            uint32_t b;
            for (b = 0u; b < 8u; ++b) {
                uint32_t k;
                blk[0] = 0x00u;
                blk[1] = 0x3Cu; /* fp16 1.0 */
                for (k = 2u; k < 18u; ++k) {
                    blk[k] = (uint8_t)(((b + k) & 0x0Fu) | (((b + k + 3u) & 0x0Fu) << 4u));
                }
                rc = zc_gguf_wr_bytes(&w, blk, sizeof(blk));
                if (rc != ZC_GGUF_OK) { return rc; }
            }
        } else {
            rc = zc_gguf_write_quant_matrix_payload(
                &w, spec->quant_type,
                (uint32_t)t_dims[idx][1], (uint32_t)t_dims[idx][0],
                100u + idx
            );
            if (rc != ZC_GGUF_OK) { return rc; }
        }
        if ((uint64_t)(w.pos - start_pos) != t_bytes[idx]) {
            return ZC_GGUF_ERR_FORMAT;
        }
        rc = zc_gguf_wr_pad_align(&w, align);
        if (rc != ZC_GGUF_OK) { return rc; }
    }

    *out_size = w.pos;
    return ZC_GGUF_OK;
}

/* ============================================================================
 * Component 2: Zero-Malloc Compact BPE Tokenizer (`ZcCompactBpe`)
 * ============================================================================ */

typedef struct ZcBpeMergeRule {
    uint32_t left;
    uint32_t right;
    uint32_t merged;
} ZcBpeMergeRule;

typedef struct ZcCompactBpe {
    const uint8_t        *arena;      /* Flat byte arena holding all vocab token strings */
    uint32_t              arena_len;
    const uint32_t       *offsets;    /* [vocab_size + 1]: token t is arena[offsets[t]..offsets[t+1]] */
    uint32_t              vocab_size; /* Must be >= 256 (0..255 = raw byte fallback) */
    const ZcBpeMergeRule *merges;     /* Ordered priority merge rules [num_merges] */
    uint32_t              num_merges;
} ZcCompactBpe;

typedef struct ZcCompactBpeBuilder {
    uint8_t        *arena;
    uint32_t        arena_cap;
    uint32_t        arena_used;
    uint32_t       *offsets;      /* [max_vocab + 1] */
    uint32_t        vocab_cap;
    uint32_t        vocab_size;
    ZcBpeMergeRule *merges;
    uint32_t        merge_cap;
    uint32_t        num_merges;
} ZcCompactBpeBuilder;

/* Initialize zero-malloc BPE builder with canonical 0..255 single-byte fallback tokens. */
static inline int32_t zc_bpe_builder_init(
    ZcCompactBpeBuilder *b,
    uint8_t             *arena_buf,
    uint32_t             arena_cap,
    uint32_t            *offsets_buf,
    uint32_t             vocab_cap,
    ZcBpeMergeRule      *merges_buf,
    uint32_t             merge_cap
) {
    uint32_t c;
    if (b == NULL || arena_buf == NULL || offsets_buf == NULL ||
        vocab_cap < 256u || arena_cap < 256u) {
        return ZC_GGUF_ERR_ARG;
    }
    if (merge_cap > 0u && merges_buf == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    b->arena = arena_buf;
    b->arena_cap = arena_cap;
    b->arena_used = 256u;
    b->offsets = offsets_buf;
    b->vocab_cap = vocab_cap;
    b->vocab_size = 256u;
    b->merges = merges_buf;
    b->merge_cap = merge_cap;
    b->num_merges = 0u;

    for (c = 0u; c < 256u; ++c) {
        b->arena[c] = (uint8_t)c;
        b->offsets[c] = c;
    }
    b->offsets[256u] = 256u;
    return ZC_GGUF_OK;
}

/* Append a merge rule (left, right) -> new_token_id whose bytes equal token(left) || token(right). */
static inline int32_t zc_bpe_builder_add_merge(
    ZcCompactBpeBuilder *b,
    uint32_t             left,
    uint32_t             right,
    uint32_t            *out_merged_id
) {
    uint32_t l_off;
    uint32_t l_len;
    uint32_t r_off;
    uint32_t r_len;
    uint32_t new_id;
    uint32_t new_len;

    if (b == NULL || left >= b->vocab_size || right >= b->vocab_size) {
        return ZC_GGUF_ERR_BOUNDS;
    }
    if (b->vocab_size >= b->vocab_cap || b->num_merges >= b->merge_cap) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    l_off = b->offsets[left];
    l_len = b->offsets[left + 1u] - l_off;
    r_off = b->offsets[right];
    r_len = b->offsets[right + 1u] - r_off;
    if (l_len > (UINT32_MAX - r_len)) {
        return ZC_GGUF_ERR_OVERFLOW;
    }
    new_len = l_len + r_len;
    if (new_len > (b->arena_cap - b->arena_used)) {
        return ZC_GGUF_ERR_SCRATCH;
    }

    new_id = b->vocab_size;
    memcpy(b->arena + b->arena_used, b->arena + l_off, (size_t)l_len);
    memcpy(b->arena + b->arena_used + l_len, b->arena + r_off, (size_t)r_len);
    b->arena_used += new_len;
    b->vocab_size += 1u;
    b->offsets[b->vocab_size] = b->arena_used;

    b->merges[b->num_merges].left = left;
    b->merges[b->num_merges].right = right;
    b->merges[b->num_merges].merged = new_id;
    b->num_merges += 1u;

    if (out_merged_id != NULL) {
        *out_merged_id = new_id;
    }
    return ZC_GGUF_OK;
}

/* Validate and bind a `ZcCompactBpe` instance over caller-owned flat tables (0 malloc). */
static inline int32_t zc_bpe_init(
    ZcCompactBpe         *bpe,
    const uint8_t        *arena,
    uint32_t              arena_len,
    const uint32_t       *offsets,
    uint32_t              vocab_size,
    const ZcBpeMergeRule *merges,
    uint32_t              num_merges
) {
    uint32_t i;
    if (bpe == NULL || arena == NULL || offsets == NULL || vocab_size < 256u || arena_len < 256u) {
        return ZC_GGUF_ERR_ARG;
    }
    if (num_merges > 0u && merges == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (offsets[0] != 0u || offsets[vocab_size] > arena_len) {
        return ZC_GGUF_ERR_FORMAT;
    }
    for (i = 0u; i < vocab_size; ++i) {
        if (offsets[i] > offsets[i + 1u]) {
            return ZC_GGUF_ERR_FORMAT;
        }
    }
    for (i = 0u; i < 256u; ++i) {
        if ((offsets[i + 1u] - offsets[i]) != 1u || arena[offsets[i]] != (uint8_t)i) {
            return ZC_GGUF_ERR_FORMAT;
        }
    }
    for (i = 0u; i < num_merges; ++i) {
        uint32_t l = merges[i].left;
        uint32_t r = merges[i].right;
        uint32_t m = merges[i].merged;
        uint32_t ll;
        uint32_t rl;
        uint32_t ml;
        if (l >= vocab_size || r >= vocab_size || m >= vocab_size) {
            return ZC_GGUF_ERR_BOUNDS;
        }
        ll = offsets[l + 1u] - offsets[l];
        rl = offsets[r + 1u] - offsets[r];
        ml = offsets[m + 1u] - offsets[m];
        if (ml != (ll + rl) ||
            memcmp(arena + offsets[m], arena + offsets[l], (size_t)ll) != 0 ||
            memcmp(arena + offsets[m] + ll, arena + offsets[r], (size_t)rl) != 0) {
            return ZC_GGUF_ERR_FORMAT;
        }
    }
    bpe->arena = arena;
    bpe->arena_len = arena_len;
    bpe->offsets = offsets;
    bpe->vocab_size = vocab_size;
    bpe->merges = merges;
    bpe->num_merges = num_merges;
    return ZC_GGUF_OK;
}

static inline int32_t zc_bpe_builder_finish(const ZcCompactBpeBuilder *b, ZcCompactBpe *out_bpe) {
    if (b == NULL || out_bpe == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    return zc_bpe_init(
        out_bpe, b->arena, b->arena_used, b->offsets, b->vocab_size, b->merges, b->num_merges
    );
}

/*
 * Zero-malloc in-place BPE encoder with exact byte-level fallback:
 *   - Requires `out_cap >= input_len` (initial byte tokens are written in-place then merged).
 *   - Every emitted token ID is strictly `< bpe->vocab_size`.
 */
static inline int32_t zc_bpe_encode(
    const ZcCompactBpe *bpe,
    const uint8_t      *input,
    size_t              input_len,
    uint32_t           *out_tokens,
    size_t              out_cap,
    size_t             *out_len
) {
    size_t cur_len;
    size_t i;

    if (bpe == NULL || out_len == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (input_len == 0u) {
        *out_len = 0u;
        return ZC_GGUF_OK;
    }
    if (input == NULL || out_tokens == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (out_cap < input_len) {
        return ZC_GGUF_ERR_SCRATCH;
    }

    for (i = 0u; i < input_len; ++i) {
        out_tokens[i] = (uint32_t)input[i];
    }
    cur_len = input_len;

    while (cur_len >= 2u && bpe->num_merges > 0u) {
        uint32_t best_rule = bpe->num_merges;
        for (i = 0u; i + 1u < cur_len; ++i) {
            uint32_t a = out_tokens[i];
            uint32_t b_tok = out_tokens[i + 1u];
            uint32_t r;
            for (r = 0u; r < best_rule; ++r) {
                if (bpe->merges[r].left == a && bpe->merges[r].right == b_tok) {
                    best_rule = r;
                    break;
                }
            }
        }
        if (best_rule >= bpe->num_merges) {
            break;
        }
        {
            uint32_t target_l = bpe->merges[best_rule].left;
            uint32_t target_r = bpe->merges[best_rule].right;
            uint32_t merged = bpe->merges[best_rule].merged;
            size_t w = 0u;
            size_t idx = 0u;
            while (idx < cur_len) {
                if ((idx + 1u < cur_len) &&
                    out_tokens[idx] == target_l &&
                    out_tokens[idx + 1u] == target_r) {
                    out_tokens[w] = merged;
                    w += 1u;
                    idx += 2u;
                } else {
                    out_tokens[w] = out_tokens[idx];
                    w += 1u;
                    idx += 1u;
                }
            }
            cur_len = w;
        }
    }

    *out_len = cur_len;
    return ZC_GGUF_OK;
}

/* Zero-malloc BPE decoder: bit-exact inverse of `zc_bpe_encode`. */
static inline int32_t zc_bpe_decode(
    const ZcCompactBpe *bpe,
    const uint32_t     *tokens,
    size_t              num_tokens,
    uint8_t            *out_bytes,
    size_t              out_cap,
    size_t             *out_len
) {
    size_t written = 0u;
    size_t i;

    if (bpe == NULL || out_len == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (num_tokens == 0u) {
        *out_len = 0u;
        return ZC_GGUF_OK;
    }
    if (tokens == NULL || out_bytes == NULL) {
        return ZC_GGUF_ERR_ARG;
    }

    for (i = 0u; i < num_tokens; ++i) {
        uint32_t tid = tokens[i];
        uint32_t off;
        uint32_t tlen;
        if (tid >= bpe->vocab_size) {
            return ZC_GGUF_ERR_BOUNDS;
        }
        off = bpe->offsets[tid];
        tlen = bpe->offsets[tid + 1u] - off;
        if ((size_t)tlen > (out_cap - written)) {
            return ZC_GGUF_ERR_SCRATCH;
        }
        if (tlen > 0u) {
            memcpy(out_bytes + written, bpe->arena + off, (size_t)tlen);
            written += (size_t)tlen;
        }
    }

    *out_len = written;
    return ZC_GGUF_OK;
}

/* ============================================================================
 * Component 3: End-to-End Zero-Malloc `ZcLlmSession`
 *   - Polymorphic GGUF v3 weights (`u4` / `BITCOS` / `T-MAC`)
 *   - PolarQuant L=4 KV-Cache (`ZcKvPolarPage`)
 *   - Live 19 KB pre-`lm_head` grammar bitmask over `ZcBridgeChannel`
 *   - Sparse masked `lm_head` via `zc_ai_lm_head_sparse_masked`
 * ============================================================================ */

typedef struct ZcGgufLinear {
    ZcGgufTensorType type;
    uint32_t         rows;
    uint32_t         cols;
    /* U4_BLK32: q4 points ZERO-COPY into GGUF buf; scales/zeros live in typed float workspace */
    ZcAiU4Matrix     u4;
    /* BITCOS: each ZcBitcosRow.presence/signs points ZERO-COPY into GGUF buf */
    ZcBitcosRow     *bitcos_rows;
    /* TMAC_I2: packed_k_major points ZERO-COPY into GGUF buf; row_scale in typed float workspace */
    ZcTmacI2Matrix   tmac;
} ZcGgufLinear;

typedef struct ZcLlmWorkspace {
    float       *float_pool;
    size_t       float_pool_cap;
    ZcBitcosRow *bitcos_rows;
    size_t       bitcos_rows_cap;
    uint8_t     *polar_kv_backing;
    size_t       polar_kv_backing_cap;
    float       *v_cache;             /* [max_seq_len * kv_dim] */
    size_t       v_cache_cap;
    float       *logits_buf;          /* [vocab_size] */
    size_t       logits_buf_cap;
    uint64_t    *mask_words;          /* [>= ZC_LLM_GRAMMAR_MASK_WORDS] */
    size_t       mask_words_cap;
} ZcLlmWorkspace;

typedef struct ZcLlmSession {
    const ZcGgufFile *gguf;
    uint32_t          dim;
    uint32_t          hidden_dim;
    uint32_t          num_q_heads;
    uint32_t          num_kv_heads;
    uint32_t          head_dim;
    uint32_t          kv_dim;
    uint32_t          vocab_size;
    uint32_t          max_seq_len;
    uint32_t          seq_len;
    float             rms_eps;
    float             rope_theta;

    /* Zero-copy token embeddings view (read via memcpy per token) */
    const uint8_t    *tok_embd_raw;

    /* Typed float views unpacked via memcpy into caller's float_pool */
    const float      *attn_norm_w;
    const float      *ffn_norm_w;
    const float      *output_norm_w;
    const float      *lm_head_w;

    /* Quantized projection operators (bulk weights ZERO-COPY in GGUF buffer!) */
    ZcGgufLinear      w_q;
    ZcGgufLinear      w_k;
    ZcGgufLinear      w_v;
    ZcGgufLinear      w_o;
    ZcGgufLinear      w_gate;
    ZcGgufLinear      w_up;
    ZcGgufLinear      w_down;

    /* PolarQuant L=4 KV-Cache pages (K compressed to 54B/128-dim = 3.375 b/coord) */
    ZcKvPolarPage     kv_pages[ZC_LLM_MAX_KV_PAGES];
    uint32_t          max_kv_pages;
    float            *v_cache;

    /* Working buffers inside caller-owned workspace */
    float            *step_scratch;
    size_t            step_scratch_len;
    float            *logits_buf;
    uint64_t         *mask_words;

    /* Cumulative telemetry */
    uint64_t          steps_generated;
    uint64_t          total_dense_dram_bytes;
    uint64_t          total_sparse_dram_bytes;
    uint64_t          total_bytes_saved;
    uint64_t          mask_frames_received;
} ZcLlmSession;

static inline float *zc_llm_pool_alloc_f32(
    float  *pool,
    size_t  cap,
    size_t *used,
    size_t  count
) {
    float *p;
    if (pool == NULL || used == NULL || count > (cap - (*used))) {
        return NULL;
    }
    p = pool + (*used);
    *used += count;
    return p;
}

static inline int32_t zc_llm_unpack_f32_tensor(
    const ZcGgufTensorInfo *ti,
    float                  *dst,
    size_t                  count
) {
    size_t i;
    if (ti == NULL || dst == NULL || ti->type != ZC_GGUF_TYPE_F32 ||
        ti->byte_size != ((uint64_t)count * 4u)) {
        return ZC_GGUF_ERR_FORMAT;
    }
    for (i = 0u; i < count; ++i) {
        dst[i] = zc_gguf_load_f32_le(ti->data + (i * 4u));
    }
    return ZC_GGUF_OK;
}

static inline int32_t zc_llm_bind_linear(
    const ZcGgufTensorInfo *ti,
    uint32_t                expected_rows,
    uint32_t                expected_cols,
    float                  *float_pool,
    size_t                  float_pool_cap,
    size_t                 *float_used,
    ZcBitcosRow            *bitcos_pool,
    size_t                  bitcos_cap,
    size_t                 *bitcos_used,
    ZcGgufLinear           *out_lin
) {
    if (ti == NULL || out_lin == NULL) {
        return ZC_GGUF_ERR_NOT_FOUND;
    }
    if (ti->n_dims < 2u || ti->dims[0] != (uint64_t)expected_cols ||
        ti->dims[1] != (uint64_t)expected_rows) {
        return ZC_GGUF_ERR_FORMAT;
    }
    memset(out_lin, 0, sizeof(*out_lin));
    out_lin->type = ti->type;
    out_lin->rows = expected_rows;
    out_lin->cols = expected_cols;

    if (ti->type == ZC_GGUF_TYPE_U4_BLK32) {
        uint32_t ng = zc_ai_u4_num_groups(expected_cols);
        size_t q4_bytes = (size_t)expected_rows * (size_t)ng * (size_t)ZC_AI_U4_BYTES_PER_GROUP;
        size_t num_grp = (size_t)expected_rows * (size_t)ng;
        float *sc = zc_llm_pool_alloc_f32(float_pool, float_pool_cap, float_used, num_grp);
        float *zp = zc_llm_pool_alloc_f32(float_pool, float_pool_cap, float_used, num_grp);
        size_t i;
        if (sc == NULL || zp == NULL) {
            return ZC_GGUF_ERR_SCRATCH;
        }
        for (i = 0u; i < num_grp; ++i) {
            sc[i] = zc_gguf_load_f32_le(ti->data + q4_bytes + (i * 4u));
            zp[i] = zc_gguf_load_f32_le(ti->data + q4_bytes + (num_grp * 4u) + (i * 4u));
        }
        out_lin->u4.q4 = ti->data; /* ZERO-COPY pointer directly inside GGUF buffer! */
        out_lin->u4.scales = sc;
        out_lin->u4.zeros = zp;
        out_lin->u4.rows = expected_rows;
        out_lin->u4.cols = expected_cols;
        return ZC_GGUF_OK;
    }

    if (ti->type == ZC_GGUF_TYPE_TMAC_I2) {
        uint32_t kg = zc_tmac_i2_k_groups(expected_cols);
        size_t packed_sz = (size_t)kg * (size_t)expected_rows;
        float *rscale = zc_llm_pool_alloc_f32(float_pool, float_pool_cap, float_used, (size_t)expected_rows);
        uint32_t r;
        if (rscale == NULL) {
            return ZC_GGUF_ERR_SCRATCH;
        }
        for (r = 0u; r < expected_rows; ++r) {
            rscale[r] = zc_gguf_load_f32_le(ti->data + packed_sz + ((size_t)r * 4u));
        }
        out_lin->tmac.packed_k_major = ti->data; /* ZERO-COPY pointer directly inside GGUF buffer! */
        out_lin->tmac.row_scale = rscale;
        out_lin->tmac.rows = expected_rows;
        out_lin->tmac.cols = expected_cols;
        out_lin->tmac.k_groups = kg;
        return ZC_GGUF_OK;
    }

    if (ti->type == ZC_GGUF_TYPE_BITCOS) {
        uint32_t pbytes = zc_bitcos_presence_bytes(expected_cols);
        size_t off = 0u;
        uint32_t r;
        ZcBitcosRow *rows_arr;
        if (bitcos_pool == NULL || bitcos_used == NULL ||
            (size_t)expected_rows > (bitcos_cap - (*bitcos_used))) {
            return ZC_GGUF_ERR_SCRATCH;
        }
        rows_arr = bitcos_pool + (*bitcos_used);
        *bitcos_used += (size_t)expected_rows;
        for (r = 0u; r < expected_rows; ++r) {
            uint32_t nnz;
            float scale;
            uint32_t sbytes;
            if ((uint64_t)(8u + pbytes) > (ti->byte_size - (uint64_t)off)) {
                return ZC_GGUF_ERR_BOUNDS;
            }
            nnz = zc_gguf_load_u32_le(ti->data + off);
            scale = zc_gguf_load_f32_le(ti->data + off + 4u);
            if (nnz > expected_cols) {
                return ZC_GGUF_ERR_FORMAT;
            }
            sbytes = zc_bitcos_sign_bytes(nnz);
            off += 8u;
            rows_arr[r].presence = ti->data + off; /* ZERO-COPY! */
            off += (size_t)pbytes;
            if ((uint64_t)sbytes > (ti->byte_size - (uint64_t)off)) {
                return ZC_GGUF_ERR_BOUNDS;
            }
            rows_arr[r].signs = (sbytes > 0u) ? (ti->data + off) : NULL; /* ZERO-COPY! */
            off += (size_t)sbytes;
            rows_arr[r].cols = expected_cols;
            rows_arr[r].nnz = nnz;
            rows_arr[r].scale = scale;
        }
        out_lin->bitcos_rows = rows_arr;
        return ZC_GGUF_OK;
    }

    return ZC_GGUF_ERR_TYPE;
}

static inline int32_t zc_gguf_linear_gemv(
    const ZcGgufLinear *lin,
    const float        *x,
    float              *y
) {
    if (lin == NULL || x == NULL || y == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (lin->type == ZC_GGUF_TYPE_U4_BLK32) {
        zc_ai_u4_gemv(lin->u4.q4, lin->u4.scales, lin->u4.zeros, x, y, lin->rows, lin->cols);
        return ZC_GGUF_OK;
    }
    if (lin->type == ZC_GGUF_TYPE_TMAC_I2) {
        return (zc_tmac_gemv_i2_f32(&lin->tmac, x, y) == ZC_SUBBIT_OK)
            ? ZC_GGUF_OK : ZC_GGUF_ERR_ARG;
    }
    if (lin->type == ZC_GGUF_TYPE_BITCOS) {
        return (zc_bitcos_gemv_f32(lin->bitcos_rows, lin->rows, x, y) == ZC_SUBBIT_OK)
            ? ZC_GGUF_OK : ZC_GGUF_ERR_ARG;
    }
    return ZC_GGUF_ERR_TYPE;
}

/* Initialize a zero-malloc end-to-end `ZcLlmSession` from a parsed `ZcGgufFile`. */
static inline int32_t zc_llm_session_init(
    ZcLlmSession     *sess,
    const ZcGgufFile *gf,
    ZcLlmWorkspace   *ws,
    uint32_t          max_seq_len
) {
    size_t f_used = 0u;
    size_t b_used = 0u;
    uint32_t head_dim;
    uint32_t kv_dim;
    uint32_t max_pages;
    size_t page_bytes;
    uint32_t p;
    int32_t rc;
    const ZcGgufTensorInfo *ti;
    float *attn_nw;
    float *ffn_nw;
    float *out_nw;
    float *lm_w;
    size_t scratch_need;

    if (sess == NULL || gf == NULL || ws == NULL || max_seq_len == 0u) {
        return ZC_GGUF_ERR_ARG;
    }
    if (gf->dim == 0u || gf->hidden_dim == 0u || gf->num_q_heads == 0u ||
        gf->num_kv_heads == 0u || gf->vocab_size == 0u ||
        (gf->dim % gf->num_q_heads) != 0u ||
        (gf->num_q_heads % gf->num_kv_heads) != 0u) {
        return ZC_GGUF_ERR_FORMAT;
    }
    if (gf->vocab_size > ZC_LLM_GRAMMAR_MAX_VOCAB) {
        return ZC_GGUF_ERR_LIMIT;
    }

    head_dim = gf->dim / gf->num_q_heads;
    kv_dim = gf->num_kv_heads * head_dim;
    if (head_dim != ZC_KV_POLAR_VEC_DIM || (kv_dim % ZC_KV_POLAR_VEC_DIM) != 0u) {
        return ZC_GGUF_ERR_FORMAT;
    }

    max_pages = (max_seq_len + ZC_KV_PAGE_TOKENS - 1u) / ZC_KV_PAGE_TOKENS;
    if (max_pages > ZC_LLM_MAX_KV_PAGES) {
        return ZC_GGUF_ERR_LIMIT;
    }
    page_bytes = zc_kv_polar_page_data_bytes(kv_dim);
    if (ws->polar_kv_backing == NULL || ws->polar_kv_backing_cap < ((size_t)max_pages * page_bytes)) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    if (ws->v_cache == NULL || ws->v_cache_cap < ((size_t)max_seq_len * (size_t)kv_dim)) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    if (ws->logits_buf == NULL || ws->logits_buf_cap < (size_t)gf->vocab_size) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    if (ws->mask_words == NULL || ws->mask_words_cap < (size_t)ZC_LLM_GRAMMAR_MASK_WORDS) {
        return ZC_GGUF_ERR_SCRATCH;
    }

    memset(sess, 0, sizeof(*sess));
    sess->gguf = gf;
    sess->dim = gf->dim;
    sess->hidden_dim = gf->hidden_dim;
    sess->num_q_heads = gf->num_q_heads;
    sess->num_kv_heads = gf->num_kv_heads;
    sess->head_dim = head_dim;
    sess->kv_dim = kv_dim;
    sess->vocab_size = gf->vocab_size;
    sess->max_seq_len = max_seq_len;
    sess->rms_eps = (gf->rms_eps > 0.0f) ? gf->rms_eps : 1e-5f;
    sess->rope_theta = (gf->rope_theta > 0.0f) ? gf->rope_theta : 10000.0f;
    sess->max_kv_pages = max_pages;
    sess->v_cache = ws->v_cache;
    sess->logits_buf = ws->logits_buf;
    sess->mask_words = ws->mask_words;

    /* Initialize PolarQuant L=4 KV pages */
    for (p = 0u; p < max_pages; ++p) {
        if (zc_kv_polar_page_init(
                &sess->kv_pages[p],
                kv_dim,
                ws->polar_kv_backing + ((size_t)p * page_bytes),
                page_bytes) != ZC_FABRIC_OK) {
            return ZC_GGUF_ERR_SCRATCH;
        }
    }

    /* Bind zero-copy token embeddings */
    ti = zc_gguf_find_tensor(gf, "token_embd.weight");
    if (ti == NULL || ti->type != ZC_GGUF_TYPE_F32 || ti->n_dims != 2u ||
        ti->dims[0] != (uint64_t)gf->dim || ti->dims[1] != (uint64_t)gf->vocab_size) {
        return ZC_GGUF_ERR_NOT_FOUND;
    }
    sess->tok_embd_raw = ti->data;

    if (gf->dim == 0u || (uint64_t)gf->vocab_size > (uint64_t)SIZE_MAX / (uint64_t)gf->dim) {
        return ZC_GGUF_ERR_OVERFLOW;
    }
    size_t lm_elems = (size_t)gf->vocab_size * (size_t)gf->dim;
    /* Unpack RMSNorm weights & lm_head via memcpy into typed float_pool (strict-aliasing safe!) */
    attn_nw = zc_llm_pool_alloc_f32(ws->float_pool, ws->float_pool_cap, &f_used, (size_t)gf->dim);
    ffn_nw  = zc_llm_pool_alloc_f32(ws->float_pool, ws->float_pool_cap, &f_used, (size_t)gf->dim);
    out_nw  = zc_llm_pool_alloc_f32(ws->float_pool, ws->float_pool_cap, &f_used, (size_t)gf->dim);
    lm_w    = zc_llm_pool_alloc_f32(
        ws->float_pool, ws->float_pool_cap, &f_used, lm_elems
    );
    if (attn_nw == NULL || ffn_nw == NULL || out_nw == NULL || lm_w == NULL) {
        return ZC_GGUF_ERR_SCRATCH;
    }

    rc = zc_llm_unpack_f32_tensor(zc_gguf_find_tensor(gf, "blk.0.attn_norm.weight"), attn_nw, (size_t)gf->dim);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_unpack_f32_tensor(zc_gguf_find_tensor(gf, "blk.0.ffn_norm.weight"), ffn_nw, (size_t)gf->dim);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_unpack_f32_tensor(zc_gguf_find_tensor(gf, "output_norm.weight"), out_nw, (size_t)gf->dim);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_unpack_f32_tensor(
        zc_gguf_find_tensor(gf, "output.weight"), lm_w, (size_t)gf->vocab_size * (size_t)gf->dim
    );
    if (rc != ZC_GGUF_OK) { return rc; }
    sess->attn_norm_w = attn_nw;
    sess->ffn_norm_w = ffn_nw;
    sess->output_norm_w = out_nw;
    sess->lm_head_w = lm_w;

    /* Bind quantized Transformer weights (bulk weights ZERO-COPY in GGUF buffer) */
    rc = zc_llm_bind_linear(zc_gguf_find_tensor(gf, "blk.0.attn_q.weight"), gf->dim, gf->dim,
                            ws->float_pool, ws->float_pool_cap, &f_used,
                            ws->bitcos_rows, ws->bitcos_rows_cap, &b_used, &sess->w_q);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_bind_linear(zc_gguf_find_tensor(gf, "blk.0.attn_k.weight"), kv_dim, gf->dim,
                            ws->float_pool, ws->float_pool_cap, &f_used,
                            ws->bitcos_rows, ws->bitcos_rows_cap, &b_used, &sess->w_k);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_bind_linear(zc_gguf_find_tensor(gf, "blk.0.attn_v.weight"), kv_dim, gf->dim,
                            ws->float_pool, ws->float_pool_cap, &f_used,
                            ws->bitcos_rows, ws->bitcos_rows_cap, &b_used, &sess->w_v);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_bind_linear(zc_gguf_find_tensor(gf, "blk.0.attn_output.weight"), gf->dim, gf->dim,
                            ws->float_pool, ws->float_pool_cap, &f_used,
                            ws->bitcos_rows, ws->bitcos_rows_cap, &b_used, &sess->w_o);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_bind_linear(zc_gguf_find_tensor(gf, "blk.0.ffn_gate.weight"), gf->hidden_dim, gf->dim,
                            ws->float_pool, ws->float_pool_cap, &f_used,
                            ws->bitcos_rows, ws->bitcos_rows_cap, &b_used, &sess->w_gate);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_bind_linear(zc_gguf_find_tensor(gf, "blk.0.ffn_up.weight"), gf->hidden_dim, gf->dim,
                            ws->float_pool, ws->float_pool_cap, &f_used,
                            ws->bitcos_rows, ws->bitcos_rows_cap, &b_used, &sess->w_up);
    if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_llm_bind_linear(zc_gguf_find_tensor(gf, "blk.0.ffn_down.weight"), gf->dim, gf->hidden_dim,
                            ws->float_pool, ws->float_pool_cap, &f_used,
                            ws->bitcos_rows, ws->bitcos_rows_cap, &b_used, &sess->w_down);
    if (rc != ZC_GGUF_OK) { return rc; }

    /* Reserve step scratch buffers: x(dim) + norm(dim) + q(dim) + k(kv) + v(kv)
     * + attn_out(dim) + proj(dim) + resid1(dim) + gate(hid) + up(hid) + hidden_out(dim) */
    scratch_need = ((size_t)7u * (size_t)gf->dim)
                 + ((size_t)2u * (size_t)kv_dim)
                 + ((size_t)2u * (size_t)gf->hidden_dim);
    sess->step_scratch = zc_llm_pool_alloc_f32(ws->float_pool, ws->float_pool_cap, &f_used, scratch_need);
    if (sess->step_scratch == NULL) {
        return ZC_GGUF_ERR_SCRATCH;
    }
    sess->step_scratch_len = scratch_need;
    return ZC_GGUF_OK;
}

static inline void zc_llm_session_reset_kv(ZcLlmSession *sess) {
    uint32_t p;
    if (sess == NULL) {
        return;
    }
    sess->seq_len = 0u;
    for (p = 0u; p < sess->max_kv_pages; ++p) {
        sess->kv_pages[p].valid_tokens = 0u;
    }
}

/* Check whether `token_id` is legal in a packed 64-bit grammar bitmask. */
static inline bool zc_llm_mask_is_legal(const uint64_t *mask_words, uint32_t token_id) {
    if (mask_words == NULL || token_id >= ZC_LLM_GRAMMAR_MAX_VOCAB) {
        return false;
    }
    return ((mask_words[token_id >> 6u] >> (token_id & 63u)) & 1ULL) != 0ULL;
}

/* Set a token bit in a raw 19 KB little-endian byte bitmask buffer (producer side). */
static inline void zc_llm_mask_bytes_set(uint8_t *mask_bytes, uint32_t token_id) {
    if (mask_bytes != NULL && token_id < ZC_LLM_GRAMMAR_MAX_VOCAB) {
        mask_bytes[token_id >> 3u] =
            (uint8_t)(mask_bytes[token_id >> 3u] | (uint8_t)(1u << (token_id & 7u)));
    }
}

/* Unpack a received 19 KB byte bitmask into aligned `uint64_t` mask words (strict-aliasing safe). */
static inline int32_t zc_llm_unpack_mask_bytes(
    const uint8_t *mask_bytes,
    uint32_t       mask_byte_len,
    uint32_t       vocab_size,
    uint64_t      *out_words
) {
    uint32_t nwords;
    uint32_t w;
    if (mask_bytes == NULL || out_words == NULL || vocab_size == 0u ||
        vocab_size > ZC_LLM_GRAMMAR_MAX_VOCAB || mask_byte_len > ZC_LLM_GRAMMAR_MASK_BYTES) {
        return ZC_GGUF_ERR_ARG;
    }
    nwords = (vocab_size + 63u) / 64u;
    if (mask_byte_len < (nwords * 8u)) {
        return ZC_GGUF_ERR_TRUNCATED;
    }
    for (w = 0u; w < nwords; ++w) {
        out_words[w] = zc_gguf_load_u64_le(mask_bytes + ((size_t)w * 8u));
    }
    return ZC_GGUF_OK;
}

/* Receive live 19 KB grammar bitmask over `ZC_BRIDGE_MODE_SHM_TRUSTED` zero-copy channel. */
static inline int32_t zc_llm_recv_mask_shm(
    ZcLlmSession    *sess,
    ZcBridgeChannel *ch,
    uint32_t        *out_mask_bytes
) {
    const uint8_t *view = NULL;
    ZcBridgeMsgHdr hdr;
    int32_t rc;

    if (sess == NULL || ch == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    rc = zc_bridge_recv_trusted(ch, &view, &hdr);
    if (rc != ZC_BRIDGE_OK) {
        return ZC_GGUF_ERR_BRIDGE;
    }
    if (hdr.msg_type != ZC_LLM_BRIDGE_MSG_MASK || hdr.payload_len > ZC_LLM_GRAMMAR_MASK_BYTES) {
        (void)zc_bridge_recv_trusted_release(ch);
        return ZC_GGUF_ERR_FORMAT;
    }
    rc = zc_llm_unpack_mask_bytes(view, hdr.payload_len, sess->vocab_size, sess->mask_words);
    if (zc_bridge_recv_trusted_release(ch) != ZC_BRIDGE_OK) {
        return ZC_GGUF_ERR_BRIDGE;
    }
    if (rc != ZC_GGUF_OK) {
        return rc;
    }
    sess->mask_frames_received += 1u;
    if (out_mask_bytes != NULL) {
        *out_mask_bytes = hdr.payload_len;
    }
    return ZC_GGUF_OK;
}

/* Receive live 19 KB grammar bitmask over `ZC_BRIDGE_MODE_INPROC` direct channel. */
static inline int32_t zc_llm_recv_mask_inproc(
    ZcLlmSession          *sess,
    ZcBridgeInprocChannel *ch,
    uint32_t               step_idx,
    uint8_t                mask_buf_19k[ZC_LLM_GRAMMAR_MASK_BYTES],
    uint32_t              *out_mask_bytes
) {
    uint8_t req[4];
    uint32_t resp_len = 0u;
    int32_t rc;

    if (sess == NULL || ch == NULL || mask_buf_19k == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    zc_gguf_store_u32_le(req, step_idx);
    rc = zc_bridge_inproc_call(
        ch, ZC_LLM_BRIDGE_MSG_MASK, req, 4u, mask_buf_19k, ZC_LLM_GRAMMAR_MASK_BYTES, &resp_len
    );
    if (rc != ZC_BRIDGE_OK) {
        return ZC_GGUF_ERR_BRIDGE;
    }
    rc = zc_llm_unpack_mask_bytes(mask_buf_19k, resp_len, sess->vocab_size, sess->mask_words);
    if (rc != ZC_GGUF_OK) {
        return rc;
    }
    sess->mask_frames_received += 1u;
    if (out_mask_bytes != NULL) {
        *out_mask_bytes = resp_len;
    }
    return ZC_GGUF_OK;
}

/*
 * Single Transformer decoder step producing final normalized hidden state `out_hidden[dim]`,
 * appending K to PolarQuant L=4 `ZcKvPolarPage` and attending over all PolarQuant pages!
 */
static inline int32_t zc_llm_forward_hidden(
    ZcLlmSession *sess,
    uint32_t      input_token,
    float        *out_hidden
) {
    uint32_t dim;
    uint32_t kv_dim;
    uint32_t hidden_dim;
    uint32_t pos;
    uint32_t page_idx;
    uint32_t slot;
    uint32_t num_active_pages;
    uint32_t group_ratio;
    float    inv_sqrt_hd;
    float   *x_in;
    float   *x_norm;
    float   *q_buf;
    float   *k_buf;
    float   *v_buf;
    float   *attn_out;
    float   *proj_buf;
    float   *resid1;
    float   *gate_buf;
    float   *up_buf;
    uint32_t i;
    int32_t  rc;

    if (sess == NULL || out_hidden == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    if (input_token >= sess->vocab_size || sess->seq_len >= sess->max_seq_len) {
        return ZC_GGUF_ERR_BOUNDS;
    }

    dim = sess->dim;
    kv_dim = sess->kv_dim;
    hidden_dim = sess->hidden_dim;
    pos = sess->seq_len;

    x_in     = sess->step_scratch;
    x_norm   = x_in + dim;
    q_buf    = x_norm + dim;
    k_buf    = q_buf + dim;
    v_buf    = k_buf + kv_dim;
    attn_out = v_buf + kv_dim;
    proj_buf = attn_out + dim;
    resid1   = proj_buf + dim;
    gate_buf = resid1 + dim;
    up_buf   = gate_buf + hidden_dim;

    /* 1. Zero-copy token embedding row lookup via strict-aliasing-safe LE load */
    {
        const uint8_t *erow = sess->tok_embd_raw + ((size_t)input_token * (size_t)dim * 4u);
        for (i = 0u; i < dim; ++i) {
            x_in[i] = zc_gguf_load_f32_le(erow + ((size_t)i * 4u));
        }
    }

    /* 2. Pre-Attention RMSNorm + Quantized Q/K/V GEMV */
    zc_ai_rmsnorm(x_in, sess->attn_norm_w, x_norm, dim, sess->rms_eps);
    rc = zc_gguf_linear_gemv(&sess->w_q, x_norm, q_buf); if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_linear_gemv(&sess->w_k, x_norm, k_buf); if (rc != ZC_GGUF_OK) { return rc; }
    rc = zc_gguf_linear_gemv(&sess->w_v, x_norm, v_buf); if (rc != ZC_GGUF_OK) { return rc; }

    /* 3. RoPE */
    zc_ai_rope_apply(q_buf, sess->num_q_heads, sess->head_dim, pos, sess->rope_theta);
    zc_ai_rope_apply(k_buf, sess->num_kv_heads, sess->head_dim, pos, sess->rope_theta);

    /* 4. Pack K into PolarQuant L=4 KV-Cache (`ZcKvPolarPage`) + store V */
    page_idx = pos / ZC_KV_PAGE_TOKENS;
    slot = pos % ZC_KV_PAGE_TOKENS;
    uint32_t prev_valid_tokens = sess->kv_pages[page_idx].valid_tokens;
    {
        ZcKvPolarPage *pg = &sess->kv_pages[page_idx];
        uint32_t blk;
        for (blk = 0u; blk < pg->blocks_per_tok; ++blk) {
            if (zc_kv_polar_pack_128(
                    k_buf + ((size_t)blk * ZC_KV_POLAR_VEC_DIM),
                    &pg->k_blocks[((size_t)slot * (size_t)pg->blocks_per_tok) + (size_t)blk]
                ) != ZC_FABRIC_OK) {
                return ZC_GGUF_ERR_FORMAT;
            }
        }
        pg->valid_tokens = slot + 1u;
    }
    memcpy(sess->v_cache + ((size_t)pos * (size_t)kv_dim), v_buf, (size_t)kv_dim * sizeof(float));

    /* 5. PolarQuant Online Flash-Decoding GQA Attention */
    num_active_pages = page_idx + 1u;
    group_ratio = sess->num_q_heads / sess->num_kv_heads;
    inv_sqrt_hd = 1.0f / zc_ai_sqrtf((float)sess->head_dim);

    for (uint32_t qh = 0u; qh < sess->num_q_heads; ++qh) {
        uint32_t kvh = qh / group_ratio;
        const float *qh_ptr = q_buf + ((size_t)qh * (size_t)sess->head_dim);
        float *oh_ptr = attn_out + ((size_t)qh * (size_t)sess->head_dim);
        float m = -FLT_MAX;
        float l = 0.0f;
        uint32_t p;

        for (i = 0u; i < sess->head_dim; ++i) {
            oh_ptr[i] = 0.0f;
        }
        for (p = 0u; p < num_active_pages; ++p) {
            float page_scores[ZC_KV_PAGE_TOKENS];
            uint32_t ntok = sess->kv_pages[p].valid_tokens;
            uint32_t t;
            if (zc_kv_polar_page_attention_scores(
                    &sess->kv_pages[p], qh_ptr, kvh, inv_sqrt_hd, page_scores) != ZC_FABRIC_OK) {
                sess->kv_pages[page_idx].valid_tokens = prev_valid_tokens;
                return ZC_GGUF_ERR_FORMAT;
            }
            for (t = 0u; t < ntok; ++t) {
                uint32_t abs_pos = (p * ZC_KV_PAGE_TOKENS) + t;
                const float *vt = sess->v_cache
                                + ((size_t)abs_pos * (size_t)kv_dim)
                                + ((size_t)kvh * (size_t)sess->head_dim);
                float score = page_scores[t];
                if (p == 0u && t == 0u) {
                    m = score;
                    l = 1.0f;
                    memcpy(oh_ptr, vt, (size_t)sess->head_dim * sizeof(float));
                } else if (score > m) {
                    float alpha = zc_ai_expf(m - score);
                    l = (l * alpha) + 1.0f;
                    zc_ai_scale_add_f32(oh_ptr, alpha, vt, 1.0f, sess->head_dim);
                    m = score;
                } else {
                    float wt = zc_ai_expf(score - m);
                    l += wt;
                    zc_ai_scale_add_f32(oh_ptr, 1.0f, vt, wt, sess->head_dim);
                }
            }
        }
        {
            float inv_l = (l > 0.0f) ? (1.0f / l) : 0.0f;
            for (i = 0u; i < sess->head_dim; ++i) {
                oh_ptr[i] *= inv_l;
            }
        }
    }

    /* 6. Output projection + Residual 1 */
    rc = zc_gguf_linear_gemv(&sess->w_o, attn_out, proj_buf);
    if (rc != ZC_GGUF_OK) { sess->kv_pages[page_idx].valid_tokens = prev_valid_tokens; return rc; }
    for (i = 0u; i < dim; ++i) {
        resid1[i] = x_in[i] + proj_buf[i];
    }

    /* 7. Pre-FFN RMSNorm + Quantized SwiGLU FFN + Residual 2 */
    zc_ai_rmsnorm(resid1, sess->ffn_norm_w, x_norm, dim, sess->rms_eps);
    rc = zc_gguf_linear_gemv(&sess->w_gate, x_norm, gate_buf);
    if (rc != ZC_GGUF_OK) { sess->kv_pages[page_idx].valid_tokens = prev_valid_tokens; return rc; }
    rc = zc_gguf_linear_gemv(&sess->w_up, x_norm, up_buf);
    if (rc != ZC_GGUF_OK) { sess->kv_pages[page_idx].valid_tokens = prev_valid_tokens; return rc; }
    for (i = 0u; i < hidden_dim; ++i) {
        float g = gate_buf[i];
        float sig = 1.0f / (1.0f + zc_ai_expf(-g));
        gate_buf[i] = (g * sig) * up_buf[i];
    }
    rc = zc_gguf_linear_gemv(&sess->w_down, gate_buf, proj_buf);
    if (rc != ZC_GGUF_OK) { sess->kv_pages[page_idx].valid_tokens = prev_valid_tokens; return rc; }
    for (i = 0u; i < dim; ++i) {
        x_norm[i] = resid1[i] + proj_buf[i];
    }

    /* 8. Final RMSNorm & commit seq_len only after attention + FFN succeed */
    zc_ai_rmsnorm(x_norm, sess->output_norm_w, out_hidden, dim, sess->rms_eps);
    sess->seq_len += 1u;
    return ZC_GGUF_OK;
}

/* Dense reference `lm_head` + post-masking to `-inf` (for parity & benchmark baseline). */
static inline int32_t zc_llm_lm_head_dense_post_masked(
    const float    *w_lm_head,
    const float    *hidden,
    const uint64_t *legal_mask,
    uint32_t        vocab_size,
    uint32_t        dim,
    float          *out_logits
) {
    const float neg_inf = zc_ai_bits_to_f32(0xFF800000u);
    uint32_t v;
    if (w_lm_head == NULL || hidden == NULL || legal_mask == NULL ||
        out_logits == NULL || vocab_size == 0u || dim == 0u) {
        return ZC_GGUF_ERR_ARG;
    }
    for (v = 0u; v < vocab_size; ++v) {
        float logit = zc_ai_dot_f32(w_lm_head + ((size_t)v * (size_t)dim), hidden, dim);
        out_logits[v] = zc_llm_mask_is_legal(legal_mask, v) ? logit : neg_inf;
    }
    return ZC_GGUF_OK;
}

/*
 * Run one autoregressive decode step using the active grammar bitmask in `sess->mask_words`:
 * computes Transformer hidden state -> calls `zc_ai_lm_head_sparse_masked` -> argmax!
 * Guarantees ZERO forbidden tokens selected.
 */
static inline int32_t zc_llm_decode_step_masked(
    ZcLlmSession          *sess,
    uint32_t               input_token,
    float                 *out_hidden_opt,
    uint32_t              *out_next_token,
    ZcAiSparseLmHeadStats *out_stats
) {
    float *hidden_buf;
    ZcAiSparseLmHeadStats stats;
    uint32_t best_tok;
    int32_t rc;

    if (sess == NULL || out_next_token == NULL) {
        return ZC_GGUF_ERR_ARG;
    }
    hidden_buf = sess->step_scratch + (sess->step_scratch_len - sess->dim);
    rc = zc_llm_forward_hidden(sess, input_token, hidden_buf);
    if (rc != ZC_GGUF_OK) {
        return rc;
    }
    if (out_hidden_opt != NULL) {
        memcpy(out_hidden_opt, hidden_buf, (size_t)sess->dim * sizeof(float));
    }

    if (zc_ai_lm_head_sparse_masked(
            sess->lm_head_w,
            hidden_buf,
            sess->mask_words,
            sess->vocab_size,
            sess->dim,
            sess->logits_buf,
            &stats) != ZC_AI_OK) {
        return ZC_GGUF_ERR_ARG;
    }
    if (stats.legal_tokens == 0u) {
        return ZC_GGUF_ERR_EMPTY_MASK;
    }

    best_tok = zc_ai_argmax(sess->logits_buf, sess->vocab_size);
    if (!zc_llm_mask_is_legal(sess->mask_words, best_tok)) {
        return ZC_GGUF_ERR_FORMAT;
    }

    sess->steps_generated += 1u;
    sess->total_dense_dram_bytes += (uint64_t)stats.dense_dram_bytes;
    sess->total_sparse_dram_bytes += (uint64_t)stats.sparse_dram_bytes;
    sess->total_bytes_saved += (uint64_t)stats.bytes_saved;

    *out_next_token = best_tok;
    if (out_stats != NULL) {
        *out_stats = stats;
    }
    return ZC_GGUF_OK;
}

/* End-to-end step: receive 19 KB grammar bitmask over SHM_TRUSTED bridge -> decode token. */
static inline int32_t zc_llm_step_shm(
    ZcLlmSession          *sess,
    ZcBridgeChannel       *ch,
    uint32_t               input_token,
    float                 *out_hidden_opt,
    uint32_t              *out_next_token,
    ZcAiSparseLmHeadStats *out_stats
) {
    uint32_t mbytes = 0u;
    int32_t rc = zc_llm_recv_mask_shm(sess, ch, &mbytes);
    if (rc != ZC_GGUF_OK) {
        return rc;
    }
    return zc_llm_decode_step_masked(sess, input_token, out_hidden_opt, out_next_token, out_stats);
}

/* End-to-end step: receive 19 KB grammar bitmask over INPROC bridge -> decode token. */
static inline int32_t zc_llm_step_inproc(
    ZcLlmSession          *sess,
    ZcBridgeInprocChannel *ch,
    uint32_t               step_idx,
    uint8_t                mask_buf_19k[ZC_LLM_GRAMMAR_MASK_BYTES],
    uint32_t               input_token,
    float                 *out_hidden_opt,
    uint32_t              *out_next_token,
    ZcAiSparseLmHeadStats *out_stats
) {
    uint32_t mbytes = 0u;
    int32_t rc = zc_llm_recv_mask_inproc(sess, ch, step_idx, mask_buf_19k, &mbytes);
    if (rc != ZC_GGUF_OK) {
        return rc;
    }
    return zc_llm_decode_step_masked(sess, input_token, out_hidden_opt, out_next_token, out_stats);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_GGUF_H */
