#ifndef ZCOS_FFI_H
#define ZCOS_FFI_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Unified ZC-OS Kernel C ABI (shared by Rune Desktop UI & ARM64 bare-metal). */
void     zcos_boot(uint64_t page_size);
int      zcos_tick(void);
int      zcos_spawn_task(int prio, int work_units);
int      zcos_alloc_pages(int count);
int      zcos_free_pages(int idx, int count);
int      zcos_vfs_touch(int size_bytes);
uint32_t zcos_run_selftests(void);

uint64_t zcos_get_ticks(void);
int      zcos_get_task_count(void);
int      zcos_get_running_pid(void);
int      zcos_get_used_pages(void);
int      zcos_get_total_pages(void);
uint64_t zcos_get_page_size(void);
int      zcos_get_vfs_files(void);
int      zcos_get_vfs_bytes(void);
int      zcos_get_pipe_len(void);
uint32_t zcos_get_crypto_tag(void);
int      zcos_get_lz4_ratio_pct(void);
uint64_t zcos_get_fact_100k(void);
uint64_t zcos_get_fib_1m(void);
uint32_t zcos_get_selftest_mask(void);

/* 0.01% Sovereign Stack (Host mmap ZcLivingFiber + MMU Guard + DualMap + Lean Capsule) */
int      zcos_sovereign_delta_push(int64_t val);
uint64_t zcos_sovereign_get_fiber_len(void);
int64_t  zcos_sovereign_get_dbsp_sum(void);
uint64_t zcos_sovereign_get_dbsp_gen(void);
uint64_t zcos_sovereign_get_mmu_faults(void);
uint64_t zcos_sovereign_get_dualmap_emits(void);
int64_t  zcos_sovereign_get_capsule_val(void);
uint32_t zcos_sovereign_get_capsule_ok(void);

#ifdef __cplusplus
}
#endif

#endif /* ZCOS_FFI_H */
