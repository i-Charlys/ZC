/* Portable unit + multithreaded stress tests for csrc/zc_plat_state.h */
#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>

#include "zc_plat_state.h"

static void test_packed_pos_and_self_heal(void) {
    ZcPlatState st;
    zc_plat_state_init(&st, 1u, 120, 340);

    uint32_t x = 0u, y = 0u;
    zc_plat_pos_get(&st, &x, &y);
    assert(x == 120u && y == 340u);

    /* Clamping out-of-range inputs */
    zc_plat_pos_set(&st, -50, 1500);
    zc_plat_pos_get(&st, &x, &y);
    assert(x == 0u && y == 1000u);

    /* Inject corrupted word (missing SET bit or > 1000) -> self-heals to last good */
    atomic_store_explicit(&st.pos, 0u, memory_order_release);
    zc_plat_pos_get(&st, &x, &y);
    assert(x == 0u && y == 1000u);
    assert(ZC_PLAT_POS_VALID(atomic_load_explicit(&st.pos, memory_order_acquire)));

    atomic_store_explicit(&st.pos, ZC_PLAT_POS_SET | (1234u << 16) | 55u, memory_order_release);
    assert(zc_plat_tick(&st) == true);
    assert(ZC_PLAT_POS_VALID(atomic_load_explicit(&st.pos, memory_order_acquire)));

    printf("[PASS] test_packed_pos_and_self_heal\n");
}

static void test_state_machine_transitions(void) {
    ZcPlatState st;
    zc_plat_state_init(&st, 2u, 10, 20);
    assert(zc_plat_status_code(&st) == ZC_PLAT_ST_WAITING);
    assert(zc_plat_tick(&st) == true);

    zc_plat_mark_drawn(&st);
    assert(zc_plat_status_code(&st) == ZC_PLAT_ST_ACTIVE);

    /* Toggle off -> tick drops ACTIVE back to WAITING */
    assert(zc_plat_toggle(&st) == true);
    assert(zc_plat_mode(&st) == 0u);
    assert(zc_plat_tick(&st) == false);
    assert(zc_plat_status_code(&st) == ZC_PLAT_ST_WAITING);

    /* Toggle back on restores mode=2 */
    assert(zc_plat_toggle(&st) == true);
    assert(zc_plat_mode(&st) == 2u);

    /* Transient NO_SURFACE -> disables mode, then recovers cleanly */
    zc_plat_mark_unavailable(&st, ZC_PLAT_ST_NO_SURFACE);
    assert(zc_plat_is_inert(&st));
    assert(zc_plat_mode(&st) == 0u);
    assert(zc_plat_toggle(&st) == false);
    assert(zc_plat_tick(&st) == false);

    zc_plat_surface_ok(&st);
    assert(!zc_plat_is_inert(&st));
    assert(zc_plat_status_code(&st) == ZC_PLAT_ST_WAITING);
    assert(zc_plat_mode(&st) == 2u);

    /* FAILED is irreversible */
    zc_plat_mark_failed(&st);
    assert(zc_plat_is_failed(&st));
    assert(zc_plat_mode(&st) == 0u);
    zc_plat_mark_unavailable(&st, ZC_PLAT_ST_NO_SURFACE);
    assert(zc_plat_is_failed(&st));
    zc_plat_surface_ok(&st);
    assert(zc_plat_is_failed(&st));
    assert(zc_plat_toggle(&st) == false);
    assert(zc_plat_tick(&st) == false);

    printf("[PASS] test_state_machine_transitions\n");
}

static void test_epoch_query_cache_and_bypass(void) {
    ZcQCache cache;
    ZcQCacheStats st = {0};
    zc_qcache_init(&cache);

    uint64_t val = 0u;
    /* Small count (< 32) always bypasses */
    assert(zc_qcache_lookup(&cache, 16u, 1u, 2u, &val, &st) == false);
    assert(st.bypass == 1u && st.hits == 0u && st.misses == 0u);
    zc_qcache_store(&cache, 16u, 1u, 2u, 42u);

    /* Large count (>= 32) caches & hits */
    assert(zc_qcache_lookup(&cache, 64u, 10u, 20u, &val, &st) == false);
    assert(st.misses == 1u);
    zc_qcache_store(&cache, 64u, 10u, 20u, 999u);
    assert(zc_qcache_lookup(&cache, 64u, 10u, 20u, &val, &st) == true);
    assert(val == 999u && st.hits == 1u);

    /* O(1) epoch invalidation turns next lookup into miss */
    zc_qcache_invalidate(&cache, &st);
    assert(st.invalidations == 1u);
    assert(zc_qcache_lookup(&cache, 64u, 10u, 20u, &val, &st) == false);
    assert(st.misses == 2u);

    printf("[PASS] test_epoch_query_cache_and_bypass\n");
}

static ZcPlatState g_stress_st;
static _Atomic int g_stress_stop = 0;

static void *writer_thread(void *arg) {
    int id = *(int *)arg;
    for (int i = 0; i < 50000; i++) {
        int32_t v = (int32_t)((i + id * 17) % 1001);
        /* Always write matching pair (x == y) so any torn read breaks x == y! */
        zc_plat_pos_set(&g_stress_st, v, v);
        if ((i & 15) == 0) {
            zc_plat_mark_drawn(&g_stress_st);
        }
    }
    return NULL;
}

static void *reader_thread(void *arg) {
    (void)arg;
    uint32_t reads = 0u;
    while (!atomic_load_explicit(&g_stress_stop, memory_order_acquire) || reads < 1000u) {
        uint32_t x = 0u, y = 0u;
        zc_plat_pos_get(&g_stress_st, &x, &y);
        assert(x == y && x <= ZC_PLAT_POS_MAX);
        (void)zc_plat_tick(&g_stress_st);
        reads++;
    }
    return NULL;
}

static void test_multithreaded_no_torn_reads(void) {
    zc_plat_state_init(&g_stress_st, 1u, 0, 0);
    atomic_store_explicit(&g_stress_stop, 0, memory_order_release);

    int id0 = 0, id1 = 1;
    pthread_t w0, w1, r0;
    assert(pthread_create(&r0, NULL, reader_thread, NULL) == 0);
    assert(pthread_create(&w0, NULL, writer_thread, &id0) == 0);
    assert(pthread_create(&w1, NULL, writer_thread, &id1) == 0);
    pthread_join(w0, NULL);
    pthread_join(w1, NULL);
    atomic_store_explicit(&g_stress_stop, 1, memory_order_release);
    pthread_join(r0, NULL);

    printf("[PASS] test_multithreaded_no_torn_reads (100000 concurrent packed writes, 0 torn reads)\n");
}

int main(void) {
    test_packed_pos_and_self_heal();
    test_state_machine_transitions();
    test_epoch_query_cache_and_bypass();
    test_multithreaded_no_torn_reads();
    printf("ALL 4/4 PASSED\n");
    return 0;
}
