/* Freestanding bare-metal zclang_rt.h shim for ZC-OS 2.0 (x86-64 & ARM64).
 * Zero libc, zero malloc, zero OS syscalls. */
#ifndef ZCLANG_RT_FREESTANDING_H
#define ZCLANG_RT_FREESTANDING_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

extern void *memcpy(void *dst, const void *src, size_t n);
extern void *memset(void *dst, int c, size_t n);
extern void *memmove(void *dst, const void *src, size_t n);
extern void zcos_bm_halt(void);

typedef struct ZcRegionStack {
    uint8_t *base;
    size_t   cap;
    size_t   used;
} ZcRegionStack;

typedef struct ZcRtAnyArray {
    void  *data;
    size_t len;
    size_t cap;
} ZcRtAnyArray;

#ifndef ZC_RT_LIKELY
#  define ZC_RT_LIKELY(x) __builtin_expect(!!(x), 1)
#endif
#ifndef ZC_RT_UNLIKELY
#  define ZC_RT_UNLIKELY(x) __builtin_expect(!!(x), 0)
#endif

static inline void zc_rt_trap(void) {
    zcos_bm_halt();
    for (;;) {}
}

static inline uint64_t zc_rt_check_idx(uint64_t idx, uint64_t len, const char *msg) {
    (void)msg;
    if (ZC_RT_UNLIKELY(idx >= len)) zc_rt_trap();
    return idx;
}

static inline int32_t zc_rt_i32_add_chk(int32_t a, int32_t b) { return (int32_t)((uint32_t)a + (uint32_t)b); }
static inline int32_t zc_rt_i32_sub_chk(int32_t a, int32_t b) { return (int32_t)((uint32_t)a - (uint32_t)b); }
static inline int32_t zc_rt_i32_mul_chk(int32_t a, int32_t b) { return (int32_t)((uint32_t)a * (uint32_t)b); }
static inline int32_t zc_rt_i32_neg_chk(int32_t a)            { return (int32_t)(0u - (uint32_t)a); }
static inline int32_t zc_rt_i32_div_chk(int32_t a, int32_t b) { return (b == 0 || (a == INT32_MIN && b == -1)) ? 0 : (a / b); }
static inline int32_t zc_rt_i32_rem_chk(int32_t a, int32_t b) { return (b == 0 || (a == INT32_MIN && b == -1)) ? 0 : (a % b); }

static inline int64_t zc_rt_i64_add_chk(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }
static inline int64_t zc_rt_i64_sub_chk(int64_t a, int64_t b) { return (int64_t)((uint64_t)a - (uint64_t)b); }
static inline int64_t zc_rt_i64_mul_chk(int64_t a, int64_t b) { return (int64_t)((uint64_t)a * (uint64_t)b); }
static inline int64_t zc_rt_i64_neg_chk(int64_t a)            { return (int64_t)(UINT64_C(0) - (uint64_t)a); }
static inline int64_t zc_rt_i64_div_chk(int64_t a, int64_t b) { return (b == 0 || (a == INT64_MIN && b == -1)) ? 0 : (a / b); }
static inline int64_t zc_rt_i64_rem_chk(int64_t a, int64_t b) { return (b == 0 || (a == INT64_MIN && b == -1)) ? 0 : (a % b); }

static inline uint64_t zc_rt_mask_u64(uint64_t x, uint32_t bits) {
    if (bits >= 64u) return x;
    return x & ((UINT64_C(1) << bits) - UINT64_C(1));
}

static inline int64_t zc_rt_sext_i64(uint64_t x, uint32_t bits) {
    if (bits == 0u || bits >= 64u) {
        int64_t v = 0; memcpy(&v, &x, sizeof(v)); return v;
    }
    uint64_t m = zc_rt_mask_u64(x, bits);
    uint64_t sign = UINT64_C(1) << (bits - 1u);
    if ((m & sign) != 0u) m |= ~( (UINT64_C(1) << bits) - UINT64_C(1) );
    int64_t v = 0; memcpy(&v, &m, sizeof(v)); return v;
}

static inline int64_t zc_rt_iW_add_chk(int64_t a, int64_t b, uint32_t bits) {
    return zc_rt_sext_i64((uint64_t)a + (uint64_t)b, bits);
}
static inline int64_t zc_rt_iW_sub_chk(int64_t a, int64_t b, uint32_t bits) {
    return zc_rt_sext_i64((uint64_t)a - (uint64_t)b, bits);
}
static inline int64_t zc_rt_iW_mul_chk(int64_t a, int64_t b, uint32_t bits) {
    return zc_rt_sext_i64((uint64_t)a * (uint64_t)b, bits);
}
static inline int64_t zc_rt_iW_div_chk(int64_t a, int64_t b, uint32_t bits) {
    (void)bits; return zc_rt_i64_div_chk(a, b);
}
static inline int64_t zc_rt_iW_rem_chk(int64_t a, int64_t b, uint32_t bits) {
    (void)bits; return zc_rt_i64_rem_chk(a, b);
}
static inline int64_t zc_rt_iW_neg_chk(int64_t a, uint32_t bits) {
    return zc_rt_sext_i64(UINT64_C(0) - (uint64_t)a, bits);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCLANG_RT_FREESTANDING_H */
