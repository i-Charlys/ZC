#ifndef ZC_PLAT_STATE_H
#define ZC_PLAT_STATE_H

/*
 * zc_plat_state.h — Portable, zero-heap, zero-float platform state primitives.
 *
 * Designed as the lock-free foundation for a minimal OS-agnostic window/input/
 * overlay layer (pairing cleanly with zc_frame_sync_v1.h and zc_late_reproj_v2.h):
 *   1. Single-word atomic packed 2D anchor position (permille 0..1000, no torn reads,
 *      self-healing on corrupted/zero words).
 *   2. Single-word atomic lifecycle/overlay state machine (derived unavailability,
 *      irreversible terminal FAILED state, CAS transitions).
 *   3. Fixed-capacity epoch-based query cache with O(1) invalidation, small-input
 *      bypass (< 32 items), and 64-byte cache-line-aligned per-thread stats.
 *
 * Pure ISO C11 (<stdatomic.h>), zero OS/graphics API calls, zero malloc/float.
 */

#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Packed atomic 2D position (single uint32_t word: SET | fy<<16 | fx)
 * ========================================================================= */

#define ZC_PLAT_POS_SET        UINT32_C(0x80000000)
#define ZC_PLAT_POS_MAX        UINT32_C(1000)
#define ZC_PLAT_POS_PACK(x, y) (ZC_PLAT_POS_SET | (((uint32_t)(y) & UINT32_C(0x7FFF)) << 16) | ((uint32_t)(x) & UINT32_C(0xFFFF)))
#define ZC_PLAT_POS_X(w)       ((uint32_t)((w) & UINT32_C(0xFFFF)))
#define ZC_PLAT_POS_Y(w)       ((uint32_t)(((w) >> 16) & UINT32_C(0x7FFF)))
#define ZC_PLAT_POS_VALID(w)   ((((w) & ZC_PLAT_POS_SET) != 0u) && (ZC_PLAT_POS_X(w) <= ZC_PLAT_POS_MAX) && (ZC_PLAT_POS_Y(w) <= ZC_PLAT_POS_MAX))

static inline uint32_t zc_plat_clamp_pm(int32_t v) {
    if (v < 0) return 0u;
    if (v > (int32_t)ZC_PLAT_POS_MAX) return ZC_PLAT_POS_MAX;
    return (uint32_t)v;
}

/* =========================================================================
 * 2. Single-word atomic lifecycle / overlay status machine
 * ========================================================================= */

#define ZC_PLAT_ST_SUPPORTED   UINT32_C(0x100)
#define ZC_PLAT_ST_WAITING     UINT32_C(0) /* idle / off; will draw on next frame */
#define ZC_PLAT_ST_ACTIVE      UINT32_C(1) /* rendered since last enable */
#define ZC_PLAT_ST_NO_SURFACE  UINT32_C(2) /* backbuffer/surface temporarily incompatible */
#define ZC_PLAT_ST_DISABLED    UINT32_C(3) /* explicitly disabled by config */
#define ZC_PLAT_ST_FAILED      UINT32_C(4) /* terminal & irreversible fault */
#define ZC_PLAT_ST_NO_HOOK     UINT32_C(5) /* presentation hook unavailable */
#define ZC_PLAT_ST_CODE_MASK   UINT32_C(0xFF)

typedef struct ZcPlatState {
    _Atomic uint32_t mode;   /* 0 = off, non-zero = requested visible mode */
    _Atomic uint32_t status; /* ZC_PLAT_ST_SUPPORTED | code */
    _Atomic uint32_t pos;    /* packed permille position */
    uint32_t last_good_mode; /* restored after transient NO_SURFACE/NO_HOOK */
    uint32_t last_good_pos;  /* restored if atomic pos is corrupted */
} ZcPlatState;

static inline void zc_plat_state_init(ZcPlatState *st, uint32_t init_mode, int32_t fx, int32_t fy) {
    if (st == NULL) return;
    uint32_t packed = ZC_PLAT_POS_PACK(zc_plat_clamp_pm(fx), zc_plat_clamp_pm(fy));
    atomic_init(&st->mode, init_mode);
    atomic_init(&st->status, ZC_PLAT_ST_SUPPORTED | ZC_PLAT_ST_WAITING);
    atomic_init(&st->pos, packed);
    st->last_good_mode = (init_mode != 0u) ? init_mode : 1u;
    st->last_good_pos = packed;
}

static inline uint32_t zc_plat_status_code(const ZcPlatState *st) {
    if (st == NULL) return ZC_PLAT_ST_FAILED;
    return atomic_load_explicit(&st->status, memory_order_acquire) & ZC_PLAT_ST_CODE_MASK;
}

static inline uint32_t zc_plat_mode(const ZcPlatState *st) {
    if (st == NULL) return 0u;
    return atomic_load_explicit(&st->mode, memory_order_acquire);
}

static inline bool zc_plat_is_inert(const ZcPlatState *st) {
    uint32_t c = zc_plat_status_code(st);
    return c == ZC_PLAT_ST_NO_SURFACE || c == ZC_PLAT_ST_DISABLED || c == ZC_PLAT_ST_NO_HOOK;
}

static inline bool zc_plat_is_failed(const ZcPlatState *st) {
    return zc_plat_status_code(st) == ZC_PLAT_ST_FAILED;
}

/* Read packed position without torn reads; self-heals if corrupted. */
static inline void zc_plat_pos_get(ZcPlatState *st, uint32_t *out_x, uint32_t *out_y) {
    if (st == NULL) return;
    uint32_t w = atomic_load_explicit(&st->pos, memory_order_acquire);
    if (!ZC_PLAT_POS_VALID(w)) {
        w = st->last_good_pos;
        atomic_store_explicit(&st->pos, w, memory_order_release);
    } else {
        st->last_good_pos = w;
    }
    if (out_x != NULL) *out_x = ZC_PLAT_POS_X(w);
    if (out_y != NULL) *out_y = ZC_PLAT_POS_Y(w);
}

static inline void zc_plat_pos_set(ZcPlatState *st, int32_t fx, int32_t fy) {
    if (st == NULL) return;
    uint32_t packed = ZC_PLAT_POS_PACK(zc_plat_clamp_pm(fx), zc_plat_clamp_pm(fy));
    st->last_good_pos = packed;
    atomic_store_explicit(&st->pos, packed, memory_order_release);
}

/* WAITING -> ACTIVE on draw (never overrides FAILED/inert). */
static inline void zc_plat_mark_drawn(ZcPlatState *st) {
    if (st == NULL) return;
    uint32_t cur = atomic_load_explicit(&st->status, memory_order_relaxed);
    while ((cur & ZC_PLAT_ST_CODE_MASK) == ZC_PLAT_ST_WAITING) {
        if (atomic_compare_exchange_weak_explicit(
                &st->status, &cur, ZC_PLAT_ST_SUPPORTED | ZC_PLAT_ST_ACTIVE,
                memory_order_acq_rel, memory_order_relaxed)) {
            return;
        }
    }
}

/* Terminal irreversible fault: forces mode = 0 and status = FAILED. */
static inline void zc_plat_mark_failed(ZcPlatState *st) {
    if (st == NULL) return;
    atomic_store_explicit(&st->mode, 0u, memory_order_release);
    atomic_store_explicit(&st->status, ZC_PLAT_ST_SUPPORTED | ZC_PLAT_ST_FAILED, memory_order_release);
}

/* Transient unavailability (never overrides FAILED). */
static inline void zc_plat_mark_unavailable(ZcPlatState *st, uint32_t code) {
    if (st == NULL) return;
    if (code != ZC_PLAT_ST_NO_SURFACE && code != ZC_PLAT_ST_DISABLED && code != ZC_PLAT_ST_NO_HOOK) {
        return;
    }
    uint32_t cur = atomic_load_explicit(&st->status, memory_order_relaxed);
    while ((cur & ZC_PLAT_ST_CODE_MASK) != ZC_PLAT_ST_FAILED) {
        if (atomic_compare_exchange_weak_explicit(
                &st->status, &cur, ZC_PLAT_ST_SUPPORTED | code,
                memory_order_acq_rel, memory_order_relaxed)) {
            uint32_t m = atomic_load_explicit(&st->mode, memory_order_relaxed);
            if (m != 0u) st->last_good_mode = m;
            atomic_store_explicit(&st->mode, 0u, memory_order_release);
            return;
        }
    }
}

/* Recover from transient NO_SURFACE / NO_HOOK back to WAITING (never overrides FAILED). */
static inline void zc_plat_surface_ok(ZcPlatState *st) {
    if (st == NULL) return;
    uint32_t cur = atomic_load_explicit(&st->status, memory_order_relaxed);
    while ((cur & ZC_PLAT_ST_CODE_MASK) == ZC_PLAT_ST_NO_SURFACE ||
           (cur & ZC_PLAT_ST_CODE_MASK) == ZC_PLAT_ST_NO_HOOK) {
        if (atomic_compare_exchange_weak_explicit(
                &st->status, &cur, ZC_PLAT_ST_SUPPORTED | ZC_PLAT_ST_WAITING,
                memory_order_acq_rel, memory_order_relaxed)) {
            atomic_store_explicit(&st->mode, st->last_good_mode, memory_order_release);
            return;
        }
    }
}

/* Toggle on/off cleanly; refused when FAILED or inert. */
static inline bool zc_plat_toggle(ZcPlatState *st) {
    if (st == NULL || zc_plat_is_failed(st) || zc_plat_is_inert(st)) return false;
    uint32_t m = atomic_load_explicit(&st->mode, memory_order_acquire);
    if (m != 0u) {
        st->last_good_mode = m;
        atomic_store_explicit(&st->mode, 0u, memory_order_release);
    } else {
        uint32_t restore = (st->last_good_mode != 0u) ? st->last_good_mode : 1u;
        atomic_store_explicit(&st->mode, restore, memory_order_release);
    }
    return true;
}

/* Periodic reconciliation tick: returns true iff caller should render overlay. */
static inline bool zc_plat_tick(ZcPlatState *st) {
    if (st == NULL) return false;
    uint32_t code = zc_plat_status_code(st);
    if (code == ZC_PLAT_ST_FAILED || zc_plat_is_inert(st)) {
        atomic_store_explicit(&st->mode, 0u, memory_order_release);
        return false;
    }
    uint32_t w = atomic_load_explicit(&st->pos, memory_order_acquire);
    if (!ZC_PLAT_POS_VALID(w)) {
        atomic_store_explicit(&st->pos, st->last_good_pos, memory_order_release);
    }
    if (zc_plat_mode(st) == 0u) {
        uint32_t cur = ZC_PLAT_ST_SUPPORTED | ZC_PLAT_ST_ACTIVE;
        atomic_compare_exchange_strong_explicit(
            &st->status, &cur, ZC_PLAT_ST_SUPPORTED | ZC_PLAT_ST_WAITING,
            memory_order_acq_rel, memory_order_relaxed);
        return false;
    }
    return true;
}

/* =========================================================================
 * 3. Fixed-capacity epoch-based query cache (O(1) invalidation + bypass)
 * ========================================================================= */

#define ZC_QCACHE_CAP          64u /* power of 2 */
#define ZC_QCACHE_BYPASS_COUNT 32u /* tiny sets cost less to traverse directly */

#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#  define ZC_PLAT_ALIGN64 _Alignas(64)
#elif defined(_MSC_VER)
#  define ZC_PLAT_ALIGN64 __declspec(align(64))
#else
#  define ZC_PLAT_ALIGN64
#endif

typedef struct ZcQCacheStats {
    ZC_PLAT_ALIGN64 uint64_t hits;
    uint64_t misses;
    uint64_t bypass;
    uint64_t invalidations;
    uint8_t _pad[32];
} ZcQCacheStats;

typedef struct ZcQCacheEntry {
    uint64_t epoch;
    uint64_t key_lo;
    uint64_t key_hi;
    uint64_t value;
} ZcQCacheEntry;

typedef struct ZcQCache {
    _Atomic uint64_t epoch;
    ZcQCacheEntry slots[ZC_QCACHE_CAP];
} ZcQCache;

static inline uint32_t zc_qcache_hash(uint64_t k0, uint64_t k1) {
    uint64_t h = k0 ^ (k1 * UINT64_C(0x9E3779B97F4A7C15));
    h ^= h >> 30;
    h *= UINT64_C(0xBF58476D1CE4E5B9);
    h ^= h >> 27;
    h *= UINT64_C(0x94D049BB133111EB);
    h ^= h >> 31;
    return (uint32_t)h & (ZC_QCACHE_CAP - 1u);
}

static inline void zc_qcache_init(ZcQCache *c) {
    if (c == NULL) return;
    memset(c, 0, sizeof(*c));
    atomic_init(&c->epoch, 1u);
}

/* O(1) full invalidation — zero memory sweep. */
static inline void zc_qcache_invalidate(ZcQCache *c, ZcQCacheStats *st) {
    if (c == NULL) return;
    atomic_fetch_add_explicit(&c->epoch, 1u, memory_order_acq_rel);
    if (st != NULL) st->invalidations++;
}

/* Returns true on cache hit; false if bypassed (< 32 items) or missed. */
static inline bool zc_qcache_lookup(
    const ZcQCache *c,
    uint32_t item_count,
    uint64_t key_lo,
    uint64_t key_hi,
    uint64_t *out_value,
    ZcQCacheStats *st
) {
    if (c == NULL || out_value == NULL) return false;
    if (item_count < ZC_QCACHE_BYPASS_COUNT) {
        if (st != NULL) st->bypass++;
        return false;
    }
    uint64_t ep = atomic_load_explicit(&c->epoch, memory_order_acquire);
    uint32_t idx = zc_qcache_hash(key_lo, key_hi);
    const ZcQCacheEntry *e = &c->slots[idx];
    if (e->epoch == ep && e->key_lo == key_lo && e->key_hi == key_hi) {
        *out_value = e->value;
        if (st != NULL) st->hits++;
        return true;
    }
    if (st != NULL) st->misses++;
    return false;
}

static inline void zc_qcache_store(
    ZcQCache *c,
    uint32_t item_count,
    uint64_t key_lo,
    uint64_t key_hi,
    uint64_t value
) {
    if (c == NULL || item_count < ZC_QCACHE_BYPASS_COUNT) return;
    uint64_t ep = atomic_load_explicit(&c->epoch, memory_order_acquire);
    uint32_t idx = zc_qcache_hash(key_lo, key_hi);
    c->slots[idx].epoch = ep;
    c->slots[idx].key_lo = key_lo;
    c->slots[idx].key_hi = key_hi;
    c->slots[idx].value = value;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_PLAT_STATE_H */
