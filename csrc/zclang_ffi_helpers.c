#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcrudp_fec_ge.h"
#include "zcvid_zerocopy_validator_gen.h"

int64_t zc_ffi_sum_i64(const int64_t *arr, int64_t len) {
    if (arr == NULL || len <= 0) {
        return 0;
    }
    int64_t acc = 0;
    for (int64_t i = 0; i < len; ++i) {
        acc += arr[i];
    }
    return acc;
}

void zc_ffi_scale_i64(int64_t *arr, int64_t len, int64_t k) {
    if (arr == NULL || len <= 0) {
        return;
    }
    for (int64_t i = 0; i < len; ++i) {
        arr[i] *= k;
    }
}

#if defined(_MSC_VER) && !defined(__clang__)
#  define ZC_FFI_RESTRICT __restrict
#else
#  define ZC_FFI_RESTRICT restrict
#endif

int64_t zc_ffi_dot_i32(const int32_t * ZC_FFI_RESTRICT a, const int32_t * ZC_FFI_RESTRICT b, int64_t len) {
    if (a == NULL || b == NULL || len <= 0) {
        return 0;
    }
    int64_t acc = 0;
    for (int64_t i = 0; i < len; ++i) {
        acc += (int64_t)a[i] * (int64_t)b[i];
    }
    return acc;
}

void zc_ffi_print_i64(const char *label, int64_t val) {
    printf("%s: %" PRId64 "\n", (label != NULL) ? label : "(null)", val);
}

/* =========================================================================
 * Certified zcrudp_fec_ge.h & zcvid_zerocopy_validator_gen.h Opaque C-FFI
 * (Zero dynamic allocation: fixed static slot pool)
 * ========================================================================= */

#define ZC_FFI_GE_MAX_SESSIONS 8u
static zcrudp_ge_estimator_s zc_ffi_ge_pool[ZC_FFI_GE_MAX_SESSIONS];
static uint8_t zc_ffi_ge_in_use[ZC_FFI_GE_MAX_SESSIONS];

static int zc_ffi_ge_slot_of(void *handle) {
    if (handle == NULL) {
        return -1;
    }
    uintptr_t h = (uintptr_t)handle;
    uintptr_t base = (uintptr_t)&zc_ffi_ge_pool[0];
    uintptr_t stride = (uintptr_t)sizeof(zc_ffi_ge_pool[0]);
    if (h < base || (h - base) >= stride * (uintptr_t)ZC_FFI_GE_MAX_SESSIONS) {
        return -1;
    }
    uintptr_t off = h - base;
    if ((off % stride) != 0u) {
        return -1;
    }
    unsigned idx = (unsigned)(off / stride);
    return zc_ffi_ge_in_use[idx] ? (int)idx : -1;
}

void *zc_ffi_ge_open(uint8_t decay_shift) {
    for (unsigned i = 0u; i < ZC_FFI_GE_MAX_SESSIONS; ++i) {
        if (!zc_ffi_ge_in_use[i]) {
            zc_ffi_ge_in_use[i] = 1u;
            (void)zcrudp_ge_init(&zc_ffi_ge_pool[i], decay_shift);
            return (void *)&zc_ffi_ge_pool[i];
        }
    }
    return NULL;
}

void zc_ffi_ge_close(void *handle) {
    int slot = zc_ffi_ge_slot_of(handle);
    if (slot >= 0) {
        zc_ffi_ge_in_use[(unsigned)slot] = 0u;
    }
}

int32_t zc_ffi_ge_ingest_ackvec_bytes(void *handle, const uint8_t *buf, int64_t len) {
    int slot = zc_ffi_ge_slot_of(handle);
    if (slot < 0 || buf == NULL || len < 8) {
        return -1;
    }
    zcrudp_ackvec_counts_s counts = {0};
    int rc = zcrudp_ge_decode_ackvec_record_bytes(&zc_ffi_ge_pool[(unsigned)slot], buf, &counts);
    if (rc != 0) {
        return -1;
    }
    return (int32_t)counts.acked_count * 1000 + (int32_t)counts.lost_count;
}

uint32_t zc_ffi_ge_loss_ppm(void *handle) {
    int slot = zc_ffi_ge_slot_of(handle);
    if (slot < 0) {
        return 0u;
    }
    return zc_ffi_ge_pool[(unsigned)slot].p_loss_ppm;
}

uint8_t zc_ffi_cauchy_coeff(uint16_t repair_seq, uint16_t src_seq) {
    return zcrudp_cauchy_coeff(repair_seq, src_seq);
}

void zc_ffi_gf256_nibble_luts(uint8_t coeff, uint8_t *lo_lut16, uint8_t *hi_lut16) {
    if (lo_lut16 == NULL || hi_lut16 == NULL) {
        return;
    }
    for (unsigned k = 0u; k < 16u; ++k) {
        lo_lut16[k] = zcrudp_gf256_mul((uint8_t)k, coeff);
        hi_lut16[k] = zcrudp_gf256_mul((uint8_t)(k << 4u), coeff);
    }
}

int32_t zc_ffi_zcv_validate_bytes(const uint8_t *buf, int64_t len) {
    if (buf == NULL || len < 0) {
        return -1;
    }
    ZcZcvView view;
    memset(&view, 0, sizeof(view));
    ZcZcvStatus st = zc_zcv_validate(buf, (size_t)len, &view);
    return (int32_t)st;
}

int64_t zc_ffi_ptr_mod32(const void *p) {
    return (int64_t)((uintptr_t)p & (uintptr_t)31u);
}
