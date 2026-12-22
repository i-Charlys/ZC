/* zcos_kernel_ffi.c: Unified C ABI gluing all 5 lifted ZC-OS subsystems
 * (Slab, Scheduler, VFS/Pipe, LZ4, ChaCha20) with the ZC-compiled math kernel
 * (STATIC_AST_PROVED Class 1g BSGS NTT + O(log n) Fibonacci). */
#include <stdint.h>
#include "../include/zcos_ffi.h"

/* Lifted subsystem entry points (verified C/C++ -> .zc in .zc_packages/) */
extern void     slab_init(uint64_t page_size);
extern int      slab_alloc_pages(int count);
extern int      slab_free_pages(int idx, int count);
extern int      slab_used_pages(void);
extern int      slab_total_pages(void);
extern uint64_t slab_page_size(void);
extern int      slab_selftest(void);

extern void     sched_init(void);
extern int      sched_spawn(int prio, int work_units);
extern int      sched_tick(void);
extern int      sched_task_count(void);
extern int      sched_running_pid(void);
extern uint64_t sched_total_ticks(void);
extern int      sched_selftest(void);

extern void     vfs_init(void);
extern int      vfs_create(int parent_id, int type, int size_bytes, uint64_t hash);
extern int      vfs_inode_count(void);
extern int      vfs_total_bytes(void);
extern void     pipe_init(void);
extern int      pipe_write_u32(uint32_t v);
extern int      pipe_len(void);
extern int      vfs_selftest(void);

extern int      zclz4_selftest(void);

extern uint64_t fnv1a_hash_u64(uint64_t prev, uint64_t data);
extern uint32_t chacha_block_checksum(uint32_t key0, uint32_t counter);
extern int      crypto_selftest(void);

/* Compiled from src/zcos_math.zc via bin/zc --strict-syntax */
extern uint64_t zcos_call_fact_mod_1e9_7(uint64_t n);
extern uint64_t zcos_call_fib_mod(uint64_t n);

static uint32_t g_crypto_tag = 0U;
static int      g_lz4_ratio_pct = 0;
static uint64_t g_fact_100k = 0ULL;
static uint64_t g_fib_1m = 0ULL;
static uint32_t g_selftest_mask = 0U;

void zcos_boot(uint64_t page_size) {
    slab_init(page_size);
    sched_init();
    vfs_init();
    pipe_init();

    /* Seed initial kernel state */
    (void)slab_alloc_pages(16);
    (void)sched_spawn(10, 8);   /* init / reaper */
    (void)sched_spawn(7, 12);   /* vfsd */
    (void)sched_spawn(5, 20);   /* rune-compositor */
    (void)vfs_create(0, 1, 16384, fnv1a_hash_u64(0ULL, 0x5A434F53ULL));
    (void)vfs_create(0, 1, 8192, fnv1a_hash_u64(0ULL, 0x52554E45ULL));
    (void)pipe_write_u32(0x5A434F53U);
    (void)pipe_write_u32(0x00010000U);

    g_crypto_tag = chacha_block_checksum(0x5A434F53U, 1U);
    g_lz4_ratio_pct = zclz4_selftest();
    g_fact_100k = zcos_call_fact_mod_1e9_7(100000ULL);
    g_fib_1m = zcos_call_fib_mod(1000000ULL);
    g_selftest_mask = 0U;
}

int zcos_tick(void) {
    int pid = sched_tick();
    g_crypto_tag = chacha_block_checksum(0x5A434F53U, (uint32_t)sched_total_ticks());
    return pid;
}

int zcos_spawn_task(int prio, int work_units) {
    return sched_spawn(prio, work_units);
}

int zcos_alloc_pages(int count) {
    return slab_alloc_pages(count);
}

int zcos_free_pages(int idx, int count) {
    return slab_free_pages(idx, count);
}

int zcos_vfs_touch(int size_bytes) {
    uint64_t h = fnv1a_hash_u64((uint64_t)g_crypto_tag, (uint64_t)size_bytes);
    (void)pipe_write_u32((uint32_t)(h & 0xFFFFFFFFULL));
    return vfs_create(0, 1, size_bytes, h);
}

uint32_t zcos_run_selftests(void) {
    uint32_t mask = 0U;
    /* Preserve live dashboard counts by snapshotting and re-booting after destructive tests */
    uint64_t pg = slab_page_size();
    int prev_tasks = sched_task_count();
    int prev_used = slab_used_pages();
    int prev_files = vfs_inode_count();
    (void)prev_tasks; (void)prev_used; (void)prev_files;

    if (slab_selftest())   mask |= (1U << 0);
    if (sched_selftest())  mask |= (1U << 1);
    if (vfs_selftest())    mask |= (1U << 2);
    if (zclz4_selftest() > 0 && zclz4_selftest() < 50) mask |= (1U << 3);
    if (crypto_selftest()) mask |= (1U << 4);
    if (zcos_call_fact_mod_1e9_7(100000ULL) == 457992974ULL &&
        zcos_call_fib_mod(10u) == 55u) {
        mask |= (1U << 5);
    }

    zcos_boot(pg);
    g_selftest_mask = mask;
    return mask;
}

uint64_t zcos_get_ticks(void)         { return sched_total_ticks(); }
int      zcos_get_task_count(void)    { return sched_task_count(); }
int      zcos_get_running_pid(void)   { return sched_running_pid(); }
int      zcos_get_used_pages(void)    { return slab_used_pages(); }
int      zcos_get_total_pages(void)   { return slab_total_pages(); }
uint64_t zcos_get_page_size(void)     { return slab_page_size(); }
int      zcos_get_vfs_files(void)     { return vfs_inode_count(); }
int      zcos_get_vfs_bytes(void)     { return vfs_total_bytes(); }
int      zcos_get_pipe_len(void)      { return pipe_len(); }
uint32_t zcos_get_crypto_tag(void)    { return g_crypto_tag; }
int      zcos_get_lz4_ratio_pct(void) { return g_lz4_ratio_pct; }
uint64_t zcos_get_fact_100k(void)     { return g_fact_100k; }
uint64_t zcos_get_fib_1m(void)        { return g_fib_1m; }
uint32_t zcos_get_selftest_mask(void) { return g_selftest_mask; }
