/* Freestanding bare-metal zc_mmu_arena.h shim for ZC-OS 2.0 (x86-64 & ARM64).
 * Backed by a static 4 MiB BSS arena — ZERO mmap, ZERO malloc, ZERO libc! */
#ifndef ZC_MMU_ARENA_FREESTANDING_H
#define ZC_MMU_ARENA_FREESTANDING_H

#include <stddef.h>
#include <stdint.h>

extern void *memcpy(void *dst, const void *src, size_t n);
extern void *memset(void *dst, int c, size_t n);
extern void *memmove(void *dst, const void *src, size_t n);

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_BM_ARENA_BYTES ((size_t)(4u * 1024u * 1024u))

extern uint8_t *zc_mmu_arena_base_ptr;
extern uint32_t g_zc_mmu_heap_base;
extern void zcos_bm_halt(void);

static inline uint32_t zc_mmu_arena_init(size_t heap_base) {
    g_zc_mmu_heap_base = (uint32_t)heap_base;
    return 1u;
}

static inline void zc_mmu_arena_free(void) {}

static inline void zc_mmu_trap(void) {
    zcos_bm_halt();
    for (;;) {}
}

static inline uint8_t zc_mmu_ld_u8(const uint8_t *base, uint32_t addr) {
    return base[addr];
}
static inline uint8_t zc_mmu_ld_u8_off(const uint8_t *base, uint32_t addr, uint32_t off) {
    return base[addr + off];
}
static inline uint16_t zc_mmu_ld_u16(const uint8_t *base, uint32_t addr) {
    uint16_t v = 0u; memcpy(&v, base + addr, sizeof(v)); return v;
}
static inline uint16_t zc_mmu_ld_u16_off(const uint8_t *base, uint32_t addr, uint32_t off) {
    uint16_t v = 0u; memcpy(&v, base + addr + off, sizeof(v)); return v;
}
static inline uint32_t zc_mmu_ld_u32(const uint8_t *base, uint32_t addr) {
    uint32_t v = 0u; memcpy(&v, base + addr, sizeof(v)); return v;
}
static inline uint32_t zc_mmu_ld_u32_off(const uint8_t *base, uint32_t addr, uint32_t off) {
    uint32_t v = 0u; memcpy(&v, base + addr + off, sizeof(v)); return v;
}
static inline uint64_t zc_mmu_ld_u64(const uint8_t *base, uint32_t addr) {
    uint64_t v = 0u; memcpy(&v, base + addr, sizeof(v)); return v;
}
static inline uint64_t zc_mmu_ld_u64_off(const uint8_t *base, uint32_t addr, uint32_t off) {
    uint64_t v = 0u; memcpy(&v, base + addr + off, sizeof(v)); return v;
}
static inline float zc_mmu_ld_f32(const uint8_t *base, uint32_t addr) {
    float v = 0.0f; memcpy(&v, base + addr, sizeof(v)); return v;
}
static inline float zc_mmu_ld_f32_off(const uint8_t *base, uint32_t addr, uint32_t off) {
    float v = 0.0f; memcpy(&v, base + addr + off, sizeof(v)); return v;
}
static inline double zc_mmu_ld_f64(const uint8_t *base, uint32_t addr) {
    double v = 0.0; memcpy(&v, base + addr, sizeof(v)); return v;
}
static inline double zc_mmu_ld_f64_off(const uint8_t *base, uint32_t addr, uint32_t off) {
    double v = 0.0; memcpy(&v, base + addr + off, sizeof(v)); return v;
}

static inline void zc_mmu_st_u8(uint8_t *base, uint32_t addr, uint8_t v) {
    base[addr] = v;
}
static inline void zc_mmu_st_u8_off(uint8_t *base, uint32_t addr, uint32_t off, uint8_t v) {
    base[addr + off] = v;
}
static inline void zc_mmu_st_u16(uint8_t *base, uint32_t addr, uint16_t v) {
    memcpy(base + addr, &v, sizeof(v));
}
static inline void zc_mmu_st_u16_off(uint8_t *base, uint32_t addr, uint32_t off, uint16_t v) {
    memcpy(base + addr + off, &v, sizeof(v));
}
static inline void zc_mmu_st_u32(uint8_t *base, uint32_t addr, uint32_t v) {
    memcpy(base + addr, &v, sizeof(v));
}
static inline void zc_mmu_st_u32_off(uint8_t *base, uint32_t addr, uint32_t off, uint32_t v) {
    memcpy(base + addr + off, &v, sizeof(v));
}
static inline void zc_mmu_st_u64(uint8_t *base, uint32_t addr, uint64_t v) {
    memcpy(base + addr, &v, sizeof(v));
}
static inline void zc_mmu_st_u64_off(uint8_t *base, uint32_t addr, uint32_t off, uint64_t v) {
    memcpy(base + addr + off, &v, sizeof(v));
}
static inline void zc_mmu_st_f32(uint8_t *base, uint32_t addr, float v) {
    memcpy(base + addr, &v, sizeof(v));
}
static inline void zc_mmu_st_f32_off(uint8_t *base, uint32_t addr, uint32_t off, float v) {
    memcpy(base + addr + off, &v, sizeof(v));
}
static inline void zc_mmu_st_f64(uint8_t *base, uint32_t addr, double v) {
    memcpy(base + addr, &v, sizeof(v));
}
static inline void zc_mmu_st_f64_off(uint8_t *base, uint32_t addr, uint32_t off, double v) {
    memcpy(base + addr + off, &v, sizeof(v));
}

static inline void zc_mmu_memcpy(uint8_t *base, uint32_t dst, uint32_t src, uint64_t n) {
    if (n > 0u) memmove(base + dst, base + src, (size_t)n);
}
static inline void zc_mmu_memset(uint8_t *base, uint32_t dst, uint8_t val, uint64_t n) {
    if (n > 0u) memset(base + dst, (int)val, (size_t)n);
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_MMU_ARENA_FREESTANDING_H */
