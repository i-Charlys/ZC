/* zc_fiber_dyn.h — Fibered Sheaf + MMU-Addressed + Ringed-Space Dynamic Runtime (ISO C11)
 *
 * Implements the C11 runtime matching the 5 Pure Lean 4.36.0 Core theorems in
 * `zcmath/lean4/ZcvidFiberedDyn.lean`:
 *   1. Sheaf-Stratified `ZcDynSeq`: contiguous tag-free `i64`/`f64`/`bool` fibers
 *      (SIMD-vectorizable, 0 tags & 0 branches per element in reductions).
 *   2. Ringed-Space `TypeDescriptor` law bitmasks (`ZC_LAW_ASSOC`, `COMM`, `DISTRIB`,
 *      `PURE`, `POD`, `ABELIAN`) enabling O(N) -> O(log N) binary exponentiation
 *      even on dynamically-typed `INT`, `MODINT`, `MAT2`, and `STR` values.
 *   3. Zero-header generational handles `(tid, gen, slot)` inside `ZcDynArena`
 *      backed by dynamic OS page sizing (never hardcoding 4096).
 *   4. Dual representation profile:
 *        - Default `ZC_DYN_COMPACT64` (8-byte quiet-NaN boxed, memcpy-safe, 0 UB)
 *        - Optional `-DZC_DYN_TAGGED16` (16-byte struct, full i64 + f64, CompCert-safe)
 *   5. DBSP O(1) incremental fiber delta updates (`zc_dynseq_update_i64_delta`).
 *
 * Zero raw pointers stored inside arena slot structs. Zero __uint128_t required.
 */
#ifndef ZC_FIBER_DYN_H
#define ZC_FIBER_DYN_H

#if !defined(_WIN32)
#  if !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#    define _DEFAULT_SOURCE
#  endif
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <sys/mman.h>
#  include <unistd.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_DYN_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_DYN_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_DYN_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zc_fiber_dyn.h: MAP_ANONYMOUS / MAP_ANON unavailable; define _DEFAULT_SOURCE before system headers"
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* --------------------------------------------------------------------------
 * Dynamic OS page size query (16 KiB on Apple Silicon / Asahi, 4 KiB on x86-64)
 * -------------------------------------------------------------------------- */
static inline size_t zc_dyn_os_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return si.dwPageSize > 0 ? (size_t)si.dwPageSize : (size_t)4096;
#else
    long ps = sysconf(_SC_PAGESIZE);
    return (ps > 0) ? (size_t)ps : (size_t)4096;
#endif
}

static inline size_t zc_dyn_align_up_page(size_t bytes, size_t page_size) {
    if (page_size == 0u) return bytes;
    size_t rem = bytes % page_size;
    if (rem == 0u) return bytes;
    size_t add = page_size - rem;
    return (bytes > SIZE_MAX - add) ? 0u : (bytes + add);
}

static inline void *zc_dyn_vmem_alloc(size_t bytes) {
    if (bytes == 0u) return NULL;
#if defined(_WIN32)
    return VirtualAlloc(NULL, bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
#else
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | ZC_DYN_MAP_ANON, -1, 0);
    return (p == MAP_FAILED) ? NULL : p;
#endif
}

static inline void zc_dyn_vmem_free(void *ptr, size_t bytes) {
    if (!ptr) return;
#if defined(_WIN32)
    (void)bytes;
    VirtualFree(ptr, 0u, MEM_RELEASE);
#else
    if (bytes > 0u) {
        munmap(ptr, bytes);
    }
#endif
}

static inline void *zc_dyn_vmem_realloc(void *old_ptr, size_t old_bytes, size_t new_bytes) {
    if (new_bytes == 0u) {
        zc_dyn_vmem_free(old_ptr, old_bytes);
        return NULL;
    }
    if (old_ptr != NULL && new_bytes == old_bytes) {
        return old_ptr;
    }
    void *np = zc_dyn_vmem_alloc(new_bytes);
    if (!np) return NULL;
    if (old_ptr != NULL && old_bytes > 0u) {
        size_t copy_bytes = (old_bytes < new_bytes) ? old_bytes : new_bytes;
        memcpy(np, old_ptr, copy_bytes);
        zc_dyn_vmem_free(old_ptr, old_bytes);
    }
    return np;
}

/* --------------------------------------------------------------------------
 * Type IDs & Ringed-Space Certified Algebraic Law Bitmasks
 * -------------------------------------------------------------------------- */
enum {
    ZC_DYN_TID_NULL   = 0u,
    ZC_DYN_TID_BOOL   = 1u,
    ZC_DYN_TID_INT    = 2u,
    ZC_DYN_TID_F64    = 3u,
    ZC_DYN_TID_MODINT = 4u,
    ZC_DYN_TID_MAT2   = 5u,
    ZC_DYN_TID_STR    = 6u,
    ZC_DYN_TID_SHAPE  = 7u,
    ZC_DYN_TID_ERR    = 127u
};

enum {
    ZC_LAW_NONE    = 0u,
    ZC_LAW_ASSOC   = 1u << 0,
    ZC_LAW_COMM    = 1u << 1,
    ZC_LAW_DISTRIB = 1u << 2,
    ZC_LAW_PURE    = 1u << 3,
    ZC_LAW_POD     = 1u << 4,
    ZC_LAW_ABELIAN = 1u << 5
};

/* Honest law assignments: IEEE-754 f64 is NOT associative! MAT2 & STR are NOT commutative! */
static inline uint32_t zc_dyn_laws_for_tid(uint32_t tid) {
    switch (tid) {
        case ZC_DYN_TID_INT:
        case ZC_DYN_TID_MODINT:
            return ZC_LAW_ASSOC | ZC_LAW_COMM | ZC_LAW_DISTRIB | ZC_LAW_PURE | ZC_LAW_POD | ZC_LAW_ABELIAN;
        case ZC_DYN_TID_F64:
            return ZC_LAW_PURE | ZC_LAW_POD;
        case ZC_DYN_TID_MAT2:
            return ZC_LAW_ASSOC | ZC_LAW_PURE | ZC_LAW_POD;
        case ZC_DYN_TID_STR:
            return ZC_LAW_ASSOC | ZC_LAW_PURE;
        case ZC_DYN_TID_NULL:
        case ZC_DYN_TID_BOOL:
            return ZC_LAW_PURE | ZC_LAW_POD;
        default:
            return ZC_LAW_NONE;
    }
}

/* --------------------------------------------------------------------------
 * Dual-Profile ZcDynVal (COMPACT64 default vs TAGGED16 CompCert-safe)
 * -------------------------------------------------------------------------- */
#if defined(ZC_DYN_TAGGED16)

typedef struct ZcDynVal {
    uint32_t tid;
    uint32_t gen;
    uint64_t bits;
} ZcDynVal;

static inline uint32_t zc_dyn_tid(ZcDynVal v) { return v.tid; }
static inline uint32_t zc_dyn_gen(ZcDynVal v) { return v.gen; }
static inline uint32_t zc_dyn_slot(ZcDynVal v) { return (uint32_t)(v.bits & UINT64_C(0xFFFFFFFF)); }

static inline ZcDynVal zc_dyn_make_handle(uint32_t tid, uint32_t gen, uint32_t slot) {
    ZcDynVal v;
    v.tid = tid & 0x7Fu;
    v.gen = gen & 0xFFFu;
    v.bits = (uint64_t)slot;
    return v;
}

static inline ZcDynVal zc_dyn_null(void) {
    ZcDynVal v = { ZC_DYN_TID_NULL, 0u, 0u };
    return v;
}

static inline ZcDynVal zc_dyn_err(uint32_t err_code) {
    ZcDynVal v = { ZC_DYN_TID_ERR, 0u, (uint64_t)err_code };
    return v;
}

static inline ZcDynVal zc_dyn_from_bool(bool b) {
    ZcDynVal v = { ZC_DYN_TID_BOOL, 0u, b ? UINT64_C(1) : UINT64_C(0) };
    return v;
}

static inline ZcDynVal zc_dyn_from_i64(int64_t x) {
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    ZcDynVal v = { ZC_DYN_TID_INT, 0u, u };
    return v;
}

static inline ZcDynVal zc_dyn_from_f64(double x) {
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    if ((u & UINT64_C(0xFFF8000000000000)) == UINT64_C(0xFFF8000000000000)) {
        u = UINT64_C(0x7FF8000000000000);
    }
    ZcDynVal v = { ZC_DYN_TID_F64, 0u, u };
    return v;
}

static inline int64_t zc_dyn_as_i64(ZcDynVal v) {
    int64_t x = 0;
    if (v.tid == ZC_DYN_TID_INT) {
        memcpy(&x, &v.bits, sizeof(x));
    }
    return x;
}

static inline double zc_dyn_as_f64(ZcDynVal v) {
    double x = 0.0;
    if (v.tid == ZC_DYN_TID_F64) {
        memcpy(&x, &v.bits, sizeof(x));
    } else if (v.tid == ZC_DYN_TID_INT) {
        x = (double)zc_dyn_as_i64(v);
    }
    return x;
}

static inline bool zc_dyn_as_bool(ZcDynVal v) {
    return (v.tid == ZC_DYN_TID_BOOL) && (v.bits != 0u);
}

#else /* ZC_DYN_COMPACT64 (8-byte quiet-NaN boxed, 0 object headers) */

#define ZC_DYN_TAG_MASK    UINT64_C(0xFFF8000000000000)
#define ZC_DYN_TAG_PREFIX  UINT64_C(0xFFF8000000000000)
#define ZC_DYN_TID_SHIFT   44u
#define ZC_DYN_TID_MASK    UINT64_C(0x7F)
#define ZC_DYN_GEN_SHIFT   32u
#define ZC_DYN_GEN_MASK    UINT64_C(0xFFF)
#define ZC_DYN_SLOT_MASK   UINT64_C(0xFFFFFFFF)
#define ZC_DYN_I44_MASK    UINT64_C(0x00000FFFFFFFFFFF)
#define ZC_DYN_I44_SIGN    (UINT64_C(1) << 43)
#define ZC_DYN_I44_MIN     (INT64_C(-8796093022208))
#define ZC_DYN_I44_MAX     (INT64_C(8796093022207))

typedef struct ZcDynVal {
    uint64_t raw;
} ZcDynVal;

static inline bool zc_dyn_is_tagged(ZcDynVal v) {
    return (v.raw & ZC_DYN_TAG_MASK) == ZC_DYN_TAG_PREFIX;
}

static inline uint32_t zc_dyn_tid(ZcDynVal v) {
    if (!zc_dyn_is_tagged(v)) return ZC_DYN_TID_F64;
    return (uint32_t)((v.raw >> ZC_DYN_TID_SHIFT) & ZC_DYN_TID_MASK);
}

static inline uint32_t zc_dyn_gen(ZcDynVal v) {
    if (!zc_dyn_is_tagged(v)) return 0u;
    return (uint32_t)((v.raw >> ZC_DYN_GEN_SHIFT) & ZC_DYN_GEN_MASK);
}

static inline uint32_t zc_dyn_slot(ZcDynVal v) {
    if (!zc_dyn_is_tagged(v)) return 0u;
    return (uint32_t)(v.raw & ZC_DYN_SLOT_MASK);
}

static inline ZcDynVal zc_dyn_make_handle(uint32_t tid, uint32_t gen, uint32_t slot) {
    ZcDynVal v;
    v.raw = ZC_DYN_TAG_PREFIX
          | (((uint64_t)(tid & 0x7Fu)) << ZC_DYN_TID_SHIFT)
          | (((uint64_t)(gen & 0xFFFu)) << ZC_DYN_GEN_SHIFT)
          | ((uint64_t)slot & ZC_DYN_SLOT_MASK);
    return v;
}

static inline ZcDynVal zc_dyn_null(void) {
    ZcDynVal v;
    v.raw = ZC_DYN_TAG_PREFIX | ((uint64_t)ZC_DYN_TID_NULL << ZC_DYN_TID_SHIFT);
    return v;
}

static inline ZcDynVal zc_dyn_err(uint32_t err_code) {
    return zc_dyn_make_handle(ZC_DYN_TID_ERR, 0u, err_code);
}

static inline ZcDynVal zc_dyn_from_bool(bool b) {
    ZcDynVal v;
    v.raw = ZC_DYN_TAG_PREFIX
          | ((uint64_t)ZC_DYN_TID_BOOL << ZC_DYN_TID_SHIFT)
          | (b ? UINT64_C(1) : UINT64_C(0));
    return v;
}

static inline ZcDynVal zc_dyn_from_i64(int64_t x) {
    if (x < ZC_DYN_I44_MIN || x > ZC_DYN_I44_MAX) {
        return zc_dyn_err(1u); /* honest overflow error: i44 limit */
    }
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    ZcDynVal v;
    v.raw = ZC_DYN_TAG_PREFIX
          | ((uint64_t)ZC_DYN_TID_INT << ZC_DYN_TID_SHIFT)
          | (u & ZC_DYN_I44_MASK);
    return v;
}

static inline ZcDynVal zc_dyn_from_f64(double x) {
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    if ((u & ZC_DYN_TAG_MASK) == ZC_DYN_TAG_PREFIX) {
        /* Canonicalize negative quiet NaN to positive quiet NaN so tags remain disjoint. */
        u = UINT64_C(0x7FF8000000000000);
    }
    ZcDynVal v;
    v.raw = u;
    return v;
}

static inline int64_t zc_dyn_as_i64(ZcDynVal v) {
    if (zc_dyn_tid(v) != ZC_DYN_TID_INT) return 0;
    uint64_t u = v.raw & ZC_DYN_I44_MASK;
    if ((u & ZC_DYN_I44_SIGN) != 0u) {
        u |= UINT64_C(0xFFFFF00000000000);
    }
    int64_t x = 0;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static inline double zc_dyn_as_f64(ZcDynVal v) {
    if (!zc_dyn_is_tagged(v)) {
        double x = 0.0;
        memcpy(&x, &v.raw, sizeof(x));
        return x;
    }
    if (zc_dyn_tid(v) == ZC_DYN_TID_INT) {
        return (double)zc_dyn_as_i64(v);
    }
    return 0.0;
}

static inline bool zc_dyn_as_bool(ZcDynVal v) {
    return (zc_dyn_tid(v) == ZC_DYN_TID_BOOL) && ((v.raw & UINT64_C(1)) != 0u);
}

#endif /* ZC_DYN_TAGGED16 */

static inline uint32_t zc_dyn_laws(ZcDynVal v) { return zc_dyn_laws_for_tid(zc_dyn_tid(v)); }
static inline bool zc_dyn_is_null(ZcDynVal v)  { return zc_dyn_tid(v) == ZC_DYN_TID_NULL; }
static inline bool zc_dyn_is_bool(ZcDynVal v)  { return zc_dyn_tid(v) == ZC_DYN_TID_BOOL; }
static inline bool zc_dyn_is_int(ZcDynVal v)   { return zc_dyn_tid(v) == ZC_DYN_TID_INT; }
static inline bool zc_dyn_is_f64(ZcDynVal v)   { return zc_dyn_tid(v) == ZC_DYN_TID_F64; }
static inline bool zc_dyn_is_err(ZcDynVal v)   { return zc_dyn_tid(v) == ZC_DYN_TID_ERR; }

/* --------------------------------------------------------------------------
 * Portable 64-bit Modular Arithmetic (zero __uint128_t, zero UB)
 * -------------------------------------------------------------------------- */
static inline uint64_t zc_dyn_add_mod(uint64_t a, uint64_t b, uint64_t mod) {
    if (mod == 0u) return 0u;
    a %= mod;
    b %= mod;
    return (a >= mod - b) ? (a - (mod - b)) : (a + b);
}

static inline uint64_t zc_dyn_mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    if (mod == 0u) return 0u;
    a %= mod;
    b %= mod;
    if (mod <= UINT64_C(4294967295)) {
        return (a * b) % mod;
    }
    uint64_t res = 0u;
    while (b > 0u) {
        if ((b & 1u) != 0u) res = zc_dyn_add_mod(res, a, mod);
        a = zc_dyn_add_mod(a, a, mod);
        b >>= 1u;
    }
    return res;
}

/* --------------------------------------------------------------------------
 * Fast-path & Polymorphic Standalone Value Operations (used directly by zclang)
 * -------------------------------------------------------------------------- */
static inline ZcDynVal zc_dyn_add_int_fast(ZcDynVal a, ZcDynVal b) {
    return zc_dyn_from_i64(zc_dyn_as_i64(a) + zc_dyn_as_i64(b));
}

static inline ZcDynVal zc_dyn_sub_int_fast(ZcDynVal a, ZcDynVal b) {
    return zc_dyn_from_i64(zc_dyn_as_i64(a) - zc_dyn_as_i64(b));
}

static inline ZcDynVal zc_dyn_mul_int_fast(ZcDynVal a, ZcDynVal b) {
    return zc_dyn_from_i64(zc_dyn_as_i64(a) * zc_dyn_as_i64(b));
}

static inline ZcDynVal zc_dyn_add(ZcDynVal a, ZcDynVal b) {
    uint32_t ta = zc_dyn_tid(a);
    uint32_t tb = zc_dyn_tid(b);
    if (ta == ZC_DYN_TID_INT && tb == ZC_DYN_TID_INT) {
        return zc_dyn_from_i64(zc_dyn_as_i64(a) + zc_dyn_as_i64(b));
    }
    if ((ta == ZC_DYN_TID_F64 || ta == ZC_DYN_TID_INT) &&
        (tb == ZC_DYN_TID_F64 || tb == ZC_DYN_TID_INT)) {
        return zc_dyn_from_f64(zc_dyn_as_f64(a) + zc_dyn_as_f64(b));
    }
    return zc_dyn_err(2u);
}

static inline ZcDynVal zc_dyn_sub(ZcDynVal a, ZcDynVal b) {
    uint32_t ta = zc_dyn_tid(a);
    uint32_t tb = zc_dyn_tid(b);
    if (ta == ZC_DYN_TID_INT && tb == ZC_DYN_TID_INT) {
        return zc_dyn_from_i64(zc_dyn_as_i64(a) - zc_dyn_as_i64(b));
    }
    if ((ta == ZC_DYN_TID_F64 || ta == ZC_DYN_TID_INT) &&
        (tb == ZC_DYN_TID_F64 || tb == ZC_DYN_TID_INT)) {
        return zc_dyn_from_f64(zc_dyn_as_f64(a) - zc_dyn_as_f64(b));
    }
    return zc_dyn_err(2u);
}

static inline ZcDynVal zc_dyn_mul(ZcDynVal a, ZcDynVal b) {
    uint32_t ta = zc_dyn_tid(a);
    uint32_t tb = zc_dyn_tid(b);
    if (ta == ZC_DYN_TID_INT && tb == ZC_DYN_TID_INT) {
        return zc_dyn_from_i64(zc_dyn_as_i64(a) * zc_dyn_as_i64(b));
    }
    if ((ta == ZC_DYN_TID_F64 || ta == ZC_DYN_TID_INT) &&
        (tb == ZC_DYN_TID_F64 || tb == ZC_DYN_TID_INT)) {
        return zc_dyn_from_f64(zc_dyn_as_f64(a) * zc_dyn_as_f64(b));
    }
    return zc_dyn_err(2u);
}

static inline bool zc_dyn_eq(ZcDynVal a, ZcDynVal b) {
    uint32_t ta = zc_dyn_tid(a);
    uint32_t tb = zc_dyn_tid(b);
    if (ta != tb) return false;
    if (ta == ZC_DYN_TID_NULL) return true;
    if (ta == ZC_DYN_TID_BOOL) return zc_dyn_as_bool(a) == zc_dyn_as_bool(b);
    if (ta == ZC_DYN_TID_INT)  return zc_dyn_as_i64(a) == zc_dyn_as_i64(b);
    if (ta == ZC_DYN_TID_F64)  return zc_dyn_as_f64(a) == zc_dyn_as_f64(b);
    return zc_dyn_gen(a) == zc_dyn_gen(b) && zc_dyn_slot(a) == zc_dyn_slot(b);
}

/* Theorem 2 (Ringed-Space Dynamic Complexity Collapse) — standalone scalar variant */
static inline ZcDynVal zc_dyn_pow(ZcDynVal x, uint64_t n) {
    uint32_t tid = zc_dyn_tid(x);
    uint32_t laws = zc_dyn_laws_for_tid(tid);
    if (tid == ZC_DYN_TID_INT && (laws & ZC_LAW_ASSOC) != 0u) {
        /* O(log n) binary exponentiation guaranteed by ZC_LAW_ASSOC */
        int64_t base = zc_dyn_as_i64(x);
        int64_t acc = 1;
        uint64_t e = n;
        while (e > 0u) {
            if ((e & 1u) != 0u) acc *= base;
            e >>= 1u;
            if (e > 0u) base *= base;
        }
        return zc_dyn_from_i64(acc);
    }
    if (tid == ZC_DYN_TID_F64) {
        /* Honest: IEEE-754 f64 lacks ZC_LAW_ASSOC -> sequential loop */
        double acc = 1.0;
        double base = zc_dyn_as_f64(x);
        for (uint64_t i = 0u; i < n; ++i) {
            acc *= base;
        }
        return zc_dyn_from_f64(acc);
    }
    return zc_dyn_err(3u);
}

/* --------------------------------------------------------------------------
 * Generational MMU-Backed Arena (ZERO raw T* pointers inside slot structs)
 * -------------------------------------------------------------------------- */
typedef struct ZcDynModIntSlot {
    uint64_t val;
    uint64_t mod;
    uint16_t gen;
    uint8_t  alive;
    uint8_t  pad[5];
} ZcDynModIntSlot;

typedef struct ZcDynMat2Slot {
    uint64_t m[4]; /* row-major: [m00, m01, m10, m11] */
    uint64_t mod;
    uint16_t gen;
    uint8_t  alive;
    uint8_t  pad[5];
} ZcDynMat2Slot;

typedef struct ZcDynStrSlot {
    uint64_t off;  /* relative offset in arena->str_bytes (NO raw char*!) */
    uint64_t len;
    uint16_t gen;
    uint8_t  alive;
    uint8_t  pad[5];
} ZcDynStrSlot;

typedef struct ZcDynArena {
    size_t page_size;

    ZcDynModIntSlot *modints;
    size_t modint_len, modint_cap;

    ZcDynMat2Slot *mat2s;
    size_t mat2_len, mat2_cap;

    ZcDynStrSlot *strs;
    size_t str_len, str_cap;

    uint8_t *str_bytes;
    size_t str_bytes_len, str_bytes_cap;

    /* Shape SoA columns */
    double *shape_x;
    double *shape_y;
    double *shape_z;
    uint16_t *shape_gen;
    uint8_t *shape_alive;
    size_t shape_len, shape_cap;
} ZcDynArena;

static inline bool zc_dyn_arena_init(ZcDynArena *a) {
    memset(a, 0, sizeof(*a));
    a->page_size = zc_dyn_os_page_size();
    return a->page_size > 0u;
}

static inline void zc_dyn_arena_free(ZcDynArena *a) {
    size_t ps = a->page_size ? a->page_size : zc_dyn_os_page_size();
    if (a->modints)     zc_dyn_vmem_free(a->modints,     zc_dyn_align_up_page(a->modint_cap * sizeof(ZcDynModIntSlot), ps));
    if (a->mat2s)       zc_dyn_vmem_free(a->mat2s,       zc_dyn_align_up_page(a->mat2_cap * sizeof(ZcDynMat2Slot), ps));
    if (a->strs)        zc_dyn_vmem_free(a->strs,        zc_dyn_align_up_page(a->str_cap * sizeof(ZcDynStrSlot), ps));
    if (a->str_bytes)   zc_dyn_vmem_free(a->str_bytes,   zc_dyn_align_up_page(a->str_bytes_cap, ps));
    if (a->shape_x)     zc_dyn_vmem_free(a->shape_x,     zc_dyn_align_up_page(a->shape_cap * sizeof(double), ps));
    if (a->shape_y)     zc_dyn_vmem_free(a->shape_y,     zc_dyn_align_up_page(a->shape_cap * sizeof(double), ps));
    if (a->shape_z)     zc_dyn_vmem_free(a->shape_z,     zc_dyn_align_up_page(a->shape_cap * sizeof(double), ps));
    if (a->shape_gen)   zc_dyn_vmem_free(a->shape_gen,   zc_dyn_align_up_page(a->shape_cap * sizeof(uint16_t), ps));
    if (a->shape_alive) zc_dyn_vmem_free(a->shape_alive, zc_dyn_align_up_page(a->shape_cap * sizeof(uint8_t), ps));
    memset(a, 0, sizeof(*a));
}

static inline bool zc_dyn_arena_grow_modint(ZcDynArena *a) {
    if (a->modint_len < a->modint_cap) return true;
    size_t ps = a->page_size ? a->page_size : (a->page_size = zc_dyn_os_page_size());
    size_t req_cap = a->modint_cap ? a->modint_cap * 2u : 64u;
    if (req_cap < a->modint_cap || req_cap > SIZE_MAX / sizeof(ZcDynModIntSlot)) return false;
    size_t new_bytes = zc_dyn_align_up_page(req_cap * sizeof(ZcDynModIntSlot), ps);
    if (new_bytes == 0u) return false;
    size_t ncap = new_bytes / sizeof(ZcDynModIntSlot);
    size_t old_bytes = a->modint_cap ? zc_dyn_align_up_page(a->modint_cap * sizeof(ZcDynModIntSlot), ps) : 0u;
    size_t exact_new_bytes = zc_dyn_align_up_page(ncap * sizeof(ZcDynModIntSlot), ps);
    ZcDynModIntSlot *np = (ZcDynModIntSlot *)zc_dyn_vmem_realloc(a->modints, old_bytes, exact_new_bytes);
    if (!np) return false;
    memset(np + a->modint_cap, 0, (ncap - a->modint_cap) * sizeof(ZcDynModIntSlot));
    a->modints = np;
    a->modint_cap = ncap;
    return true;
}

static inline bool zc_dyn_arena_grow_mat2(ZcDynArena *a) {
    if (a->mat2_len < a->mat2_cap) return true;
    size_t ps = a->page_size ? a->page_size : (a->page_size = zc_dyn_os_page_size());
    size_t req_cap = a->mat2_cap ? a->mat2_cap * 2u : 64u;
    if (req_cap < a->mat2_cap || req_cap > SIZE_MAX / sizeof(ZcDynMat2Slot)) return false;
    size_t new_bytes = zc_dyn_align_up_page(req_cap * sizeof(ZcDynMat2Slot), ps);
    if (new_bytes == 0u) return false;
    size_t ncap = new_bytes / sizeof(ZcDynMat2Slot);
    size_t old_bytes = a->mat2_cap ? zc_dyn_align_up_page(a->mat2_cap * sizeof(ZcDynMat2Slot), ps) : 0u;
    size_t exact_new_bytes = zc_dyn_align_up_page(ncap * sizeof(ZcDynMat2Slot), ps);
    ZcDynMat2Slot *np = (ZcDynMat2Slot *)zc_dyn_vmem_realloc(a->mat2s, old_bytes, exact_new_bytes);
    if (!np) return false;
    memset(np + a->mat2_cap, 0, (ncap - a->mat2_cap) * sizeof(ZcDynMat2Slot));
    a->mat2s = np;
    a->mat2_cap = ncap;
    return true;
}

static inline bool zc_dyn_arena_grow_str_slots(ZcDynArena *a) {
    if (a->str_len < a->str_cap) return true;
    size_t ps = a->page_size ? a->page_size : (a->page_size = zc_dyn_os_page_size());
    size_t req_cap = a->str_cap ? a->str_cap * 2u : 64u;
    if (req_cap < a->str_cap || req_cap > SIZE_MAX / sizeof(ZcDynStrSlot)) return false;
    size_t new_bytes = zc_dyn_align_up_page(req_cap * sizeof(ZcDynStrSlot), ps);
    if (new_bytes == 0u) return false;
    size_t ncap = new_bytes / sizeof(ZcDynStrSlot);
    size_t old_bytes = a->str_cap ? zc_dyn_align_up_page(a->str_cap * sizeof(ZcDynStrSlot), ps) : 0u;
    size_t exact_new_bytes = zc_dyn_align_up_page(ncap * sizeof(ZcDynStrSlot), ps);
    ZcDynStrSlot *np = (ZcDynStrSlot *)zc_dyn_vmem_realloc(a->strs, old_bytes, exact_new_bytes);
    if (!np) return false;
    memset(np + a->str_cap, 0, (ncap - a->str_cap) * sizeof(ZcDynStrSlot));
    a->strs = np;
    a->str_cap = ncap;
    return true;
}

static inline bool zc_dyn_arena_reserve_str_bytes(ZcDynArena *a, size_t need) {
    if (need > SIZE_MAX - a->str_bytes_len) return false;
    if (a->str_bytes_len + need <= a->str_bytes_cap) return true;
    size_t ps = a->page_size ? a->page_size : (a->page_size = zc_dyn_os_page_size());
    size_t target = a->str_bytes_cap ? a->str_bytes_cap * 2u : ps;
    size_t req = a->str_bytes_len + need;
    while (target < req) {
        if (target > SIZE_MAX / 2u) {
            target = req;
            break;
        }
        target *= 2u;
    }
    target = zc_dyn_align_up_page(target, ps);
    if (target == 0u) return false;
    size_t old_bytes = a->str_bytes_cap ? zc_dyn_align_up_page(a->str_bytes_cap, ps) : 0u;
    uint8_t *np = (uint8_t *)zc_dyn_vmem_realloc(a->str_bytes, old_bytes, target);
    if (!np) return false;
    a->str_bytes = np;
    a->str_bytes_cap = target;
    return true;
}

static inline ZcDynVal zc_dyn_arena_new_modint(ZcDynArena *a, uint64_t val, uint64_t mod) {
    if (mod == 0u || !zc_dyn_arena_grow_modint(a)) return zc_dyn_err(10u);
    uint32_t slot = (uint32_t)(a->modint_len++);
    ZcDynModIntSlot *s = &a->modints[slot];
    s->val = val % mod;
    s->mod = mod;
    s->gen = (uint16_t)((s->gen + 1u) & 0xFFFu);
    s->alive = 1u;
    return zc_dyn_make_handle(ZC_DYN_TID_MODINT, s->gen, slot);
}

static inline bool zc_dyn_arena_get_modint(const ZcDynArena *a, ZcDynVal v, uint64_t *val, uint64_t *mod) {
    if (zc_dyn_tid(v) != ZC_DYN_TID_MODINT) return false;
    uint32_t slot = zc_dyn_slot(v);
    if ((size_t)slot >= a->modint_len) return false;
    const ZcDynModIntSlot *s = &a->modints[slot];
    if (!s->alive || (uint32_t)s->gen != zc_dyn_gen(v)) return false;
    if (val) *val = s->val;
    if (mod) *mod = s->mod;
    return true;
}

static inline bool zc_dyn_arena_free_modint(ZcDynArena *a, ZcDynVal v) {
    if (zc_dyn_tid(v) != ZC_DYN_TID_MODINT) return false;
    uint32_t slot = zc_dyn_slot(v);
    if ((size_t)slot >= a->modint_len) return false;
    ZcDynModIntSlot *s = &a->modints[slot];
    if (!s->alive || (uint32_t)s->gen != zc_dyn_gen(v)) return false;
    s->alive = 0u;
    s->gen = (uint16_t)((s->gen + 1u) & 0xFFFu); /* invalidate stale handles */
    return true;
}

static inline ZcDynVal zc_dyn_arena_new_mat2(ZcDynArena *a, uint64_t m00, uint64_t m01,
                                             uint64_t m10, uint64_t m11, uint64_t mod) {
    if (mod == 0u || !zc_dyn_arena_grow_mat2(a)) return zc_dyn_err(11u);
    uint32_t slot = (uint32_t)(a->mat2_len++);
    ZcDynMat2Slot *s = &a->mat2s[slot];
    s->m[0] = m00 % mod;
    s->m[1] = m01 % mod;
    s->m[2] = m10 % mod;
    s->m[3] = m11 % mod;
    s->mod = mod;
    s->gen = (uint16_t)((s->gen + 1u) & 0xFFFu);
    s->alive = 1u;
    return zc_dyn_make_handle(ZC_DYN_TID_MAT2, s->gen, slot);
}

static inline bool zc_dyn_arena_get_mat2(const ZcDynArena *a, ZcDynVal v, uint64_t out_m[4], uint64_t *mod) {
    if (zc_dyn_tid(v) != ZC_DYN_TID_MAT2) return false;
    uint32_t slot = zc_dyn_slot(v);
    if ((size_t)slot >= a->mat2_len) return false;
    const ZcDynMat2Slot *s = &a->mat2s[slot];
    if (!s->alive || (uint32_t)s->gen != zc_dyn_gen(v)) return false;
    memcpy(out_m, s->m, sizeof(s->m));
    if (mod) *mod = s->mod;
    return true;
}

static inline bool zc_dyn_arena_free_mat2(ZcDynArena *a, ZcDynVal v) {
    if (zc_dyn_tid(v) != ZC_DYN_TID_MAT2) return false;
    uint32_t slot = zc_dyn_slot(v);
    if ((size_t)slot >= a->mat2_len) return false;
    ZcDynMat2Slot *s = &a->mat2s[slot];
    if (!s->alive || (uint32_t)s->gen != zc_dyn_gen(v)) return false;
    s->alive = 0u;
    s->gen = (uint16_t)((s->gen + 1u) & 0xFFFu);
    return true;
}

static inline ZcDynVal zc_dyn_arena_new_str(ZcDynArena *a, const char *data, size_t len) {
    if (!zc_dyn_arena_grow_str_slots(a) || !zc_dyn_arena_reserve_str_bytes(a, len)) {
        return zc_dyn_err(12u);
    }
    uint64_t off = (uint64_t)a->str_bytes_len;
    if (len > 0u) {
        memcpy(a->str_bytes + a->str_bytes_len, data, len);
        a->str_bytes_len += len;
    }
    uint32_t slot = (uint32_t)(a->str_len++);
    ZcDynStrSlot *s = &a->strs[slot];
    s->off = off;
    s->len = (uint64_t)len;
    s->gen = (uint16_t)((s->gen + 1u) & 0xFFFu);
    s->alive = 1u;
    return zc_dyn_make_handle(ZC_DYN_TID_STR, s->gen, slot);
}

static inline bool zc_dyn_arena_get_str(const ZcDynArena *a, ZcDynVal v, const char **ptr_out, size_t *len_out) {
    if (zc_dyn_tid(v) != ZC_DYN_TID_STR) return false;
    uint32_t slot = zc_dyn_slot(v);
    if ((size_t)slot >= a->str_len) return false;
    const ZcDynStrSlot *s = &a->strs[slot];
    if (!s->alive || (uint32_t)s->gen != zc_dyn_gen(v)) return false;
    if (s->off + s->len > a->str_bytes_len) return false;
    if (ptr_out) *ptr_out = (const char *)(a->str_bytes + s->off);
    if (len_out) *len_out = (size_t)s->len;
    return true;
}

static inline bool zc_dyn_arena_free_str(ZcDynArena *a, ZcDynVal v) {
    if (zc_dyn_tid(v) != ZC_DYN_TID_STR) return false;
    uint32_t slot = zc_dyn_slot(v);
    if ((size_t)slot >= a->str_len) return false;
    ZcDynStrSlot *s = &a->strs[slot];
    if (!s->alive || (uint32_t)s->gen != zc_dyn_gen(v)) return false;
    s->alive = 0u;
    s->gen = (uint16_t)((s->gen + 1u) & 0xFFFu);
    return true;
}

static inline bool zc_dyn_arena_grow_shape(ZcDynArena *a) {
    if (a->shape_len < a->shape_cap) return true;
    size_t ps = a->page_size ? a->page_size : (a->page_size = zc_dyn_os_page_size());
    size_t ncap = a->shape_cap ? a->shape_cap * 2u : 64u;
    if (ncap < a->shape_cap || ncap > SIZE_MAX / sizeof(double)) return false;

    size_t new_dbl = zc_dyn_align_up_page(ncap * sizeof(double), ps);
    size_t new_u16 = zc_dyn_align_up_page(ncap * sizeof(uint16_t), ps);
    size_t new_u8  = zc_dyn_align_up_page(ncap * sizeof(uint8_t), ps);
    if (new_dbl == 0u || new_u16 == 0u || new_u8 == 0u) return false;

    double   *nx = (double *)zc_dyn_vmem_alloc(new_dbl);
    double   *ny = nx ? (double *)zc_dyn_vmem_alloc(new_dbl) : NULL;
    double   *nz = ny ? (double *)zc_dyn_vmem_alloc(new_dbl) : NULL;
    uint16_t *ng = nz ? (uint16_t *)zc_dyn_vmem_alloc(new_u16) : NULL;
    uint8_t  *na = ng ? (uint8_t *)zc_dyn_vmem_alloc(new_u8) : NULL;
    if (!nx || !ny || !nz || !ng || !na) {
        if (nx) zc_dyn_vmem_free(nx, new_dbl);
        if (ny) zc_dyn_vmem_free(ny, new_dbl);
        if (nz) zc_dyn_vmem_free(nz, new_dbl);
        if (ng) zc_dyn_vmem_free(ng, new_u16);
        if (na) zc_dyn_vmem_free(na, new_u8);
        return false;
    }

    if (a->shape_cap > 0u) {
        size_t old_dbl = zc_dyn_align_up_page(a->shape_cap * sizeof(double), ps);
        size_t old_u16 = zc_dyn_align_up_page(a->shape_cap * sizeof(uint16_t), ps);
        size_t old_u8  = zc_dyn_align_up_page(a->shape_cap * sizeof(uint8_t), ps);
        if (a->shape_x)     { memcpy(nx, a->shape_x,     a->shape_cap * sizeof(double));   zc_dyn_vmem_free(a->shape_x, old_dbl); }
        if (a->shape_y)     { memcpy(ny, a->shape_y,     a->shape_cap * sizeof(double));   zc_dyn_vmem_free(a->shape_y, old_dbl); }
        if (a->shape_z)     { memcpy(nz, a->shape_z,     a->shape_cap * sizeof(double));   zc_dyn_vmem_free(a->shape_z, old_dbl); }
        if (a->shape_gen)   { memcpy(ng, a->shape_gen,   a->shape_cap * sizeof(uint16_t)); zc_dyn_vmem_free(a->shape_gen, old_u16); }
        if (a->shape_alive) { memcpy(na, a->shape_alive, a->shape_cap * sizeof(uint8_t));  zc_dyn_vmem_free(a->shape_alive, old_u8); }
    }
    a->shape_x = nx; a->shape_y = ny; a->shape_z = nz;
    a->shape_gen = ng; a->shape_alive = na;
    a->shape_cap = ncap;
    return true;
}

static inline ZcDynVal zc_dyn_arena_new_shape(ZcDynArena *a, double x, double y, double z) {
    if (!zc_dyn_arena_grow_shape(a)) return zc_dyn_err(13u);
    uint32_t slot = (uint32_t)(a->shape_len++);
    a->shape_x[slot] = x;
    a->shape_y[slot] = y;
    a->shape_z[slot] = z;
    a->shape_gen[slot] = (uint16_t)((a->shape_gen[slot] + 1u) & 0xFFFu);
    a->shape_alive[slot] = 1u;
    return zc_dyn_make_handle(ZC_DYN_TID_SHAPE, a->shape_gen[slot], slot);
}

static inline bool zc_dyn_arena_get_shape_field(const ZcDynArena *a, uint32_t slot, uint32_t field_id, double *out) {
    if (!a || (size_t)slot >= a->shape_len || !a->shape_alive[slot] || field_id > 2u) return false;
    if (out) {
        *out = (field_id == 0u) ? a->shape_x[slot]
             : (field_id == 1u) ? a->shape_y[slot]
                                : a->shape_z[slot];
    }
    return true;
}

/* Ringed-Space Arena Multiply & O(log n) Repeat-Multiply Collapse */
static inline ZcDynVal zc_dyn_arena_mul(ZcDynArena *a, ZcDynVal lhs, ZcDynVal rhs) {
    uint32_t tl = zc_dyn_tid(lhs);
    uint32_t tr = zc_dyn_tid(rhs);
    if (tl == ZC_DYN_TID_INT && tr == ZC_DYN_TID_INT) {
        return zc_dyn_mul(lhs, rhs);
    }
    if (tl == ZC_DYN_TID_MODINT && tr == ZC_DYN_TID_MODINT) {
        uint64_t lv = 0u, lm = 0u, rv = 0u, rm = 0u;
        if (!zc_dyn_arena_get_modint(a, lhs, &lv, &lm) ||
            !zc_dyn_arena_get_modint(a, rhs, &rv, &rm) || lm != rm) {
            return zc_dyn_err(20u);
        }
        return zc_dyn_arena_new_modint(a, zc_dyn_mul_mod(lv, rv, lm), lm);
    }
    if (tl == ZC_DYN_TID_MAT2 && tr == ZC_DYN_TID_MAT2) {
        uint64_t lm[4], rm[4], lmod = 0u, rmod = 0u;
        if (!zc_dyn_arena_get_mat2(a, lhs, lm, &lmod) ||
            !zc_dyn_arena_get_mat2(a, rhs, rm, &rmod) || lmod != rmod) {
            return zc_dyn_err(21u);
        }
        uint64_t c00 = zc_dyn_add_mod(zc_dyn_mul_mod(lm[0], rm[0], lmod), zc_dyn_mul_mod(lm[1], rm[2], lmod), lmod);
        uint64_t c01 = zc_dyn_add_mod(zc_dyn_mul_mod(lm[0], rm[1], lmod), zc_dyn_mul_mod(lm[1], rm[3], lmod), lmod);
        uint64_t c10 = zc_dyn_add_mod(zc_dyn_mul_mod(lm[2], rm[0], lmod), zc_dyn_mul_mod(lm[3], rm[2], lmod), lmod);
        uint64_t c11 = zc_dyn_add_mod(zc_dyn_mul_mod(lm[2], rm[1], lmod), zc_dyn_mul_mod(lm[3], rm[3], lmod), lmod);
        return zc_dyn_arena_new_mat2(a, c00, c01, c10, c11, lmod);
    }
    if (tl == ZC_DYN_TID_STR && tr == ZC_DYN_TID_STR) {
        const char *lp = NULL, *rp = NULL;
        size_t ll = 0u, rl = 0u;
        if (!zc_dyn_arena_get_str(a, lhs, &lp, &ll) || !zc_dyn_arena_get_str(a, rhs, &rp, &rl)) {
            return zc_dyn_err(22u);
        }
        size_t total = ll + rl;
        if (!zc_dyn_arena_grow_str_slots(a) || !zc_dyn_arena_reserve_str_bytes(a, total)) {
            return zc_dyn_err(23u);
        }
        uint64_t off = (uint64_t)a->str_bytes_len;
        /* Re-fetch offsets safely after possible realloc in reserve_str_bytes */
        uint32_t lslot = zc_dyn_slot(lhs), rslot = zc_dyn_slot(rhs);
        uint64_t loff = a->strs[lslot].off, roff = a->strs[rslot].off;
        if (ll > 0u) memcpy(a->str_bytes + off, a->str_bytes + loff, ll);
        if (rl > 0u) memcpy(a->str_bytes + off + ll, a->str_bytes + roff, rl);
        a->str_bytes_len += total;
        uint32_t slot = (uint32_t)(a->str_len++);
        ZcDynStrSlot *s = &a->strs[slot];
        s->off = off;
        s->len = (uint64_t)total;
        s->gen = (uint16_t)((s->gen + 1u) & 0xFFFu);
        s->alive = 1u;
        return zc_dyn_make_handle(ZC_DYN_TID_STR, s->gen, slot);
    }
    return zc_dyn_mul(lhs, rhs);
}

static inline ZcDynVal zc_dyn_arena_repeat_mul(ZcDynArena *a, ZcDynVal x, uint64_t n) {
    uint32_t tid = zc_dyn_tid(x);
    uint32_t laws = zc_dyn_laws_for_tid(tid);
    if ((laws & ZC_LAW_ASSOC) == 0u) {
        return zc_dyn_pow(x, n); /* honest non-associative fallback */
    }
    if (tid == ZC_DYN_TID_INT) {
        return zc_dyn_pow(x, n);
    }
    if (tid == ZC_DYN_TID_MODINT) {
        uint64_t base = 0u, mod = 0u;
        if (!zc_dyn_arena_get_modint(a, x, &base, &mod)) return zc_dyn_err(30u);
        uint64_t acc = 1u % mod;
        uint64_t e = n;
        while (e > 0u) {
            if ((e & 1u) != 0u) acc = zc_dyn_mul_mod(acc, base, mod);
            base = zc_dyn_mul_mod(base, base, mod);
            e >>= 1u;
        }
        return zc_dyn_arena_new_modint(a, acc, mod);
    }
    if (tid == ZC_DYN_TID_MAT2) {
        uint64_t b[4], mod = 0u;
        if (!zc_dyn_arena_get_mat2(a, x, b, &mod)) return zc_dyn_err(31u);
        uint64_t r[4] = { 1u % mod, 0u, 0u, 1u % mod };
        uint64_t e = n;
        while (e > 0u) {
            if ((e & 1u) != 0u) {
                uint64_t t0 = zc_dyn_add_mod(zc_dyn_mul_mod(r[0], b[0], mod), zc_dyn_mul_mod(r[1], b[2], mod), mod);
                uint64_t t1 = zc_dyn_add_mod(zc_dyn_mul_mod(r[0], b[1], mod), zc_dyn_mul_mod(r[1], b[3], mod), mod);
                uint64_t t2 = zc_dyn_add_mod(zc_dyn_mul_mod(r[2], b[0], mod), zc_dyn_mul_mod(r[3], b[2], mod), mod);
                uint64_t t3 = zc_dyn_add_mod(zc_dyn_mul_mod(r[2], b[1], mod), zc_dyn_mul_mod(r[3], b[3], mod), mod);
                r[0] = t0; r[1] = t1; r[2] = t2; r[3] = t3;
            }
            e >>= 1u;
            if (e > 0u) {
                uint64_t t0 = zc_dyn_add_mod(zc_dyn_mul_mod(b[0], b[0], mod), zc_dyn_mul_mod(b[1], b[2], mod), mod);
                uint64_t t1 = zc_dyn_add_mod(zc_dyn_mul_mod(b[0], b[1], mod), zc_dyn_mul_mod(b[1], b[3], mod), mod);
                uint64_t t2 = zc_dyn_add_mod(zc_dyn_mul_mod(b[2], b[0], mod), zc_dyn_mul_mod(b[3], b[2], mod), mod);
                uint64_t t3 = zc_dyn_add_mod(zc_dyn_mul_mod(b[2], b[1], mod), zc_dyn_mul_mod(b[3], b[3], mod), mod);
                b[0] = t0; b[1] = t1; b[2] = t2; b[3] = t3;
            }
        }
        return zc_dyn_arena_new_mat2(a, r[0], r[1], r[2], r[3], mod);
    }
    if (tid == ZC_DYN_TID_STR) {
        /* Associative monoid string repetition via doubling O(log n) steps */
        const char *p = NULL;
        size_t len = 0u;
        if (!zc_dyn_arena_get_str(a, x, &p, &len)) return zc_dyn_err(32u);
        (void)p;
        if (n == 0u || len == 0u) return zc_dyn_arena_new_str(a, "", 0u);
        ZcDynVal acc = zc_dyn_arena_new_str(a, "", 0u);
        ZcDynVal cur = x;
        uint64_t e = n;
        while (e > 0u) {
            if ((e & 1u) != 0u) {
                acc = zc_dyn_arena_mul(a, acc, cur);
                if (zc_dyn_is_err(acc)) return acc;
            }
            e >>= 1u;
            if (e > 0u) {
                cur = zc_dyn_arena_mul(a, cur, cur);
                if (zc_dyn_is_err(cur)) return cur;
            }
        }
        return acc;
    }
    return zc_dyn_err(33u);
}

/* --------------------------------------------------------------------------
 * Sheaf-Stratified Fibered Sequence (`ZcDynSeq`) + DBSP O(1) Deltas
 *   Each stratum is a dense, contiguous, tag-free array -> pure SIMD loops!
 * -------------------------------------------------------------------------- */
typedef struct ZcDynRun {
    uint32_t tid;
    uint32_t count;
    uint64_t fiber_start;
} ZcDynRun;

typedef struct ZcDynSeq {
    size_t    page_size;

    int64_t  *fiber_i64;
    size_t    len_i64, cap_i64;

    double   *fiber_f64;
    size_t    len_f64, cap_f64;

    uint8_t  *fiber_bool;
    size_t    len_bool, cap_bool;

    ZcDynVal *fiber_other;
    size_t    len_other, cap_other;

    ZcDynRun *runs;
    size_t    len_runs, cap_runs;

    /* Theorem 5: DBSP O(1) incremental fiber accumulators */
    int64_t   inc_sum_i64;
    size_t    total_len;
} ZcDynSeq;

static inline void zc_dynseq_init(ZcDynSeq *s) {
    memset(s, 0, sizeof(*s));
    s->page_size = zc_dyn_os_page_size();
}

static inline void zc_dynseq_free(ZcDynSeq *s) {
    size_t ps = s->page_size ? s->page_size : zc_dyn_os_page_size();
    if (s->fiber_i64)   zc_dyn_vmem_free(s->fiber_i64,   zc_dyn_align_up_page(s->cap_i64 * sizeof(int64_t), ps));
    if (s->fiber_f64)   zc_dyn_vmem_free(s->fiber_f64,   zc_dyn_align_up_page(s->cap_f64 * sizeof(double), ps));
    if (s->fiber_bool)  zc_dyn_vmem_free(s->fiber_bool,  zc_dyn_align_up_page(s->cap_bool * sizeof(uint8_t), ps));
    if (s->fiber_other) zc_dyn_vmem_free(s->fiber_other, zc_dyn_align_up_page(s->cap_other * sizeof(ZcDynVal), ps));
    if (s->runs)        zc_dyn_vmem_free(s->runs,        zc_dyn_align_up_page(s->cap_runs * sizeof(ZcDynRun), ps));
    memset(s, 0, sizeof(*s));
}

static inline bool zc_dynseq_record_run(ZcDynSeq *s, uint32_t tid, uint64_t fiber_idx) {
    if (s->len_runs > 0u && s->runs[s->len_runs - 1u].tid == tid) {
        s->runs[s->len_runs - 1u].count += 1u;
        return true;
    }
    if (s->len_runs == s->cap_runs) {
        size_t ps = s->page_size ? s->page_size : (s->page_size = zc_dyn_os_page_size());
        size_t req_cap = s->cap_runs ? s->cap_runs * 2u : 16u;
        if (req_cap < s->cap_runs || req_cap > SIZE_MAX / sizeof(ZcDynRun)) return false;
        size_t min_bytes = zc_dyn_align_up_page(req_cap * sizeof(ZcDynRun), ps);
        if (min_bytes == 0u) return false;
        size_t ncap = min_bytes / sizeof(ZcDynRun);
        size_t old_bytes = s->cap_runs ? zc_dyn_align_up_page(s->cap_runs * sizeof(ZcDynRun), ps) : 0u;
        size_t new_bytes = zc_dyn_align_up_page(ncap * sizeof(ZcDynRun), ps);
        ZcDynRun *np = (ZcDynRun *)zc_dyn_vmem_realloc(s->runs, old_bytes, new_bytes);
        if (!np) return false;
        s->runs = np;
        s->cap_runs = ncap;
    }
    ZcDynRun r;
    r.tid = tid;
    r.count = 1u;
    r.fiber_start = fiber_idx;
    s->runs[s->len_runs++] = r;
    return true;
}

static inline bool zc_dynseq_push_i64(ZcDynSeq *s, int64_t v) {
    if (s->len_i64 == s->cap_i64) {
        size_t ps = s->page_size ? s->page_size : (s->page_size = zc_dyn_os_page_size());
        size_t req_cap = s->cap_i64 ? s->cap_i64 * 2u : 128u;
        if (req_cap < s->cap_i64 || req_cap > SIZE_MAX / sizeof(int64_t)) return false;
        size_t min_bytes = zc_dyn_align_up_page(req_cap * sizeof(int64_t), ps);
        if (min_bytes == 0u) return false;
        size_t ncap = min_bytes / sizeof(int64_t);
        size_t old_bytes = s->cap_i64 ? zc_dyn_align_up_page(s->cap_i64 * sizeof(int64_t), ps) : 0u;
        size_t new_bytes = zc_dyn_align_up_page(ncap * sizeof(int64_t), ps);
        int64_t *np = (int64_t *)zc_dyn_vmem_realloc(s->fiber_i64, old_bytes, new_bytes);
        if (!np) return false;
        s->fiber_i64 = np;
        s->cap_i64 = ncap;
    }
    uint64_t idx = (uint64_t)s->len_i64;
    s->fiber_i64[s->len_i64++] = v;
    s->inc_sum_i64 += v;
    s->total_len += 1u;
    return zc_dynseq_record_run(s, ZC_DYN_TID_INT, idx);
}

static inline bool zc_dynseq_push_f64(ZcDynSeq *s, double v) {
    if (s->len_f64 == s->cap_f64) {
        size_t ps = s->page_size ? s->page_size : (s->page_size = zc_dyn_os_page_size());
        size_t req_cap = s->cap_f64 ? s->cap_f64 * 2u : 128u;
        if (req_cap < s->cap_f64 || req_cap > SIZE_MAX / sizeof(double)) return false;
        size_t min_bytes = zc_dyn_align_up_page(req_cap * sizeof(double), ps);
        if (min_bytes == 0u) return false;
        size_t ncap = min_bytes / sizeof(double);
        size_t old_bytes = s->cap_f64 ? zc_dyn_align_up_page(s->cap_f64 * sizeof(double), ps) : 0u;
        size_t new_bytes = zc_dyn_align_up_page(ncap * sizeof(double), ps);
        double *np = (double *)zc_dyn_vmem_realloc(s->fiber_f64, old_bytes, new_bytes);
        if (!np) return false;
        s->fiber_f64 = np;
        s->cap_f64 = ncap;
    }
    uint64_t idx = (uint64_t)s->len_f64;
    s->fiber_f64[s->len_f64++] = v;
    s->total_len += 1u;
    return zc_dynseq_record_run(s, ZC_DYN_TID_F64, idx);
}

static inline bool zc_dynseq_push_bool(ZcDynSeq *s, bool v) {
    if (s->len_bool == s->cap_bool) {
        size_t ps = s->page_size ? s->page_size : (s->page_size = zc_dyn_os_page_size());
        size_t req_cap = s->cap_bool ? s->cap_bool * 2u : 64u;
        if (req_cap < s->cap_bool || req_cap > SIZE_MAX / sizeof(uint8_t)) return false;
        size_t min_bytes = zc_dyn_align_up_page(req_cap * sizeof(uint8_t), ps);
        if (min_bytes == 0u) return false;
        size_t ncap = min_bytes / sizeof(uint8_t);
        size_t old_bytes = s->cap_bool ? zc_dyn_align_up_page(s->cap_bool * sizeof(uint8_t), ps) : 0u;
        size_t new_bytes = zc_dyn_align_up_page(ncap * sizeof(uint8_t), ps);
        uint8_t *np = (uint8_t *)zc_dyn_vmem_realloc(s->fiber_bool, old_bytes, new_bytes);
        if (!np) return false;
        s->fiber_bool = np;
        s->cap_bool = ncap;
    }
    uint64_t idx = (uint64_t)s->len_bool;
    s->fiber_bool[s->len_bool++] = v ? 1u : 0u;
    s->total_len += 1u;
    return zc_dynseq_record_run(s, ZC_DYN_TID_BOOL, idx);
}

static inline bool zc_dynseq_push_val(ZcDynSeq *s, ZcDynVal v) {
    uint32_t tid = zc_dyn_tid(v);
    if (tid == ZC_DYN_TID_INT)  return zc_dynseq_push_i64(s, zc_dyn_as_i64(v));
    if (tid == ZC_DYN_TID_F64)  return zc_dynseq_push_f64(s, zc_dyn_as_f64(v));
    if (tid == ZC_DYN_TID_BOOL) return zc_dynseq_push_bool(s, zc_dyn_as_bool(v));
    if (s->len_other == s->cap_other) {
        size_t ps = s->page_size ? s->page_size : (s->page_size = zc_dyn_os_page_size());
        size_t req_cap = s->cap_other ? s->cap_other * 2u : 64u;
        if (req_cap < s->cap_other || req_cap > SIZE_MAX / sizeof(ZcDynVal)) return false;
        size_t min_bytes = zc_dyn_align_up_page(req_cap * sizeof(ZcDynVal), ps);
        if (min_bytes == 0u) return false;
        size_t ncap = min_bytes / sizeof(ZcDynVal);
        size_t old_bytes = s->cap_other ? zc_dyn_align_up_page(s->cap_other * sizeof(ZcDynVal), ps) : 0u;
        size_t new_bytes = zc_dyn_align_up_page(ncap * sizeof(ZcDynVal), ps);
        ZcDynVal *np = (ZcDynVal *)zc_dyn_vmem_realloc(s->fiber_other, old_bytes, new_bytes);
        if (!np) return false;
        s->fiber_other = np;
        s->cap_other = ncap;
    }
    uint64_t idx = (uint64_t)s->len_other;
    s->fiber_other[s->len_other++] = v;
    s->total_len += 1u;
    return zc_dynseq_record_run(s, tid, idx);
}

/* Theorem 5: O(1) DBSP delta update on the i64 stratum */
static inline bool zc_dynseq_update_i64_delta(ZcDynSeq *s, size_t fiber_idx, int64_t new_val) {
    if (fiber_idx >= s->len_i64) return false;
    int64_t old_val = s->fiber_i64[fiber_idx];
    s->fiber_i64[fiber_idx] = new_val;
    s->inc_sum_i64 += (new_val - old_val);
    return true;
}

static inline int64_t zc_dynseq_sum_i64_dbsp(const ZcDynSeq *s) {
    return s->inc_sum_i64;
}

/* Theorem 1: Pure contiguous SIMD-vectorizable fold over the i64 fiber (0 tags, 0 branches!) */
static inline int64_t zc_dynseq_sum_i64_fiber(const ZcDynSeq *s) {
    const int64_t *p = s->fiber_i64;
    size_t n = s->len_i64;
    int64_t acc = 0;
    for (size_t i = 0u; i < n; ++i) {
        acc += p[i];
    }
    return acc;
}

/* Theorem 1: Fiberwise numeric reduction (int64 stratum + double stratum, 0 per-element branches!) */
static inline double zc_dynseq_sum_numeric_fiber(const ZcDynSeq *s) {
    const int64_t *pi = s->fiber_i64;
    size_t ni = s->len_i64;
    int64_t acc_i = 0;
    for (size_t i = 0u; i < ni; ++i) {
        acc_i += pi[i];
    }
    const double *pf = s->fiber_f64;
    size_t nf = s->len_f64;
    double acc_f = 0.0;
    for (size_t i = 0u; i < nf; ++i) {
        acc_f += pf[i];
    }
    return (double)acc_i + acc_f;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_FIBER_DYN_H */
