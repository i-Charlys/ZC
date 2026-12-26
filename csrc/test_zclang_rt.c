#define ZCLANG_USE_PACKED_COMPACT 1
#define ZCLANG_USE_VM_GRAPH 1

#include "zclang_rt.h"

#include <inttypes.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#if !defined(_WIN32)
#include <pthread.h>
#include <sys/wait.h>
#include <unistd.h>
#endif
#include "zclang_std_shim_inline.h"

extern int64_t zc_ffi_sum_i64(const int64_t *arr, int64_t len);
extern void zc_ffi_scale_i64(int64_t *arr, int64_t len, int64_t k);
extern int64_t zc_ffi_dot_i32(const int32_t *a, const int32_t *b, int64_t len);
extern void *zc_ffi_ge_open(uint8_t decay_shift);
extern void zc_ffi_ge_close(void *handle);
extern int32_t zc_ffi_ge_ingest_ackvec_bytes(void *handle, const uint8_t *buf, int64_t len);
extern uint32_t zc_ffi_ge_loss_ppm(void *handle);
extern uint8_t zc_ffi_cauchy_coeff(uint16_t repair_seq, uint16_t src_seq);
extern void zc_ffi_gf256_nibble_luts(uint8_t coeff, uint8_t *lo_lut16, uint8_t *hi_lut16);
extern int32_t zc_ffi_zcv_validate_bytes(const uint8_t *buf, int64_t len);

/* Configurable runtime pool capacities (must match csrc/zclang_std_shim.c defaults) */
#ifndef ZC_STD_MAX_UDP_SOCKETS
#define ZC_STD_MAX_UDP_SOCKETS 256u
#endif
#ifndef ZC_STD_MAX_BOOT_ARENAS
#define ZC_STD_MAX_BOOT_ARENAS 64u
#endif
#ifndef ZC_STD_MAX_URINGS
#define ZC_STD_MAX_URINGS 64u
#endif
#ifndef ZC_STD_MAX_UMEMS
#define ZC_STD_MAX_UMEMS 64u
#endif
#ifndef ZC_STD_MAX_MMAPS
#define ZC_STD_MAX_MMAPS 64u
#endif
#ifndef ZC_STD_MAX_VMEM_SLOTS
#define ZC_STD_MAX_VMEM_SLOTS 64u
#endif
#ifndef ZC_STD_MAX_NVME_RINGS
#define ZC_STD_MAX_NVME_RINGS 32u
#endif
#ifndef ZC_STD_MAX_UMA_SLOTS
#define ZC_STD_MAX_UMA_SLOTS 32u
#endif

/* std/net, std/arena, std/io_uring shim externs */
extern void *zc_std_udp_bind_loopback(uint16_t port, int32_t *out_err);
extern bool zc_std_udp_is_valid(void *sock);
extern uint16_t zc_std_udp_local_port(void *sock);
extern int32_t zc_std_udp_set_recv_timeout_ms(void *sock, uint32_t timeout_ms);
extern void zc_std_udp_close(void *sock);

extern void *zc_std_arena_reserve(uint64_t bytes, int32_t *out_err);
extern bool zc_std_arena_is_valid(void *h);
extern int64_t zc_std_arena_carve_offset(void *h, uint64_t bytes, uint64_t align, int32_t *out_err);
extern uint8_t *zc_std_arena_carve_ptr(void *h, uint64_t bytes, uint64_t align, int32_t *out_err);
extern uint64_t zc_std_arena_used(void *h);
extern uint64_t zc_std_arena_remaining(void *h);
extern bool zc_std_arena_is_sealed(void *h);
extern int32_t zc_std_arena_seal(void *h);
extern void zc_std_arena_release(void *h);

extern void *zc_std_uring_open(uint32_t entries, bool try_sqpoll, int32_t *out_err);
extern bool zc_std_uring_is_valid(void *h);
extern bool zc_std_uring_is_native(void *h);
extern bool zc_std_uring_is_sqpoll(void *h);
extern uint32_t zc_std_uring_in_flight(void *h);
extern int64_t zc_std_uring_send_batch_loopback(void *uh, void *sock_h, uint16_t port,
                                                const uint8_t *flat_buf, int64_t flat_len,
                                                uint32_t pkt_len, uint32_t count);
extern int64_t zc_std_uring_recv_batch(void *uh, void *sock_h, uint8_t *flat_buf, int64_t flat_len,
                                       uint32_t pkt_stride, uint32_t max_count);
extern int32_t zc_std_uring_close(void *uh);

extern void *zc_std_umem_open(uint32_t frame_count, uint32_t frame_size, bool coprime_stride, int32_t *out_err);
extern bool zc_std_umem_is_valid(void *h);
extern uint32_t zc_std_umem_frame_stride(void *h);
extern uint32_t zc_std_umem_in_flight(void *h);
extern uint64_t zc_std_umem_hot_syscalls(void *h);
extern int64_t zc_std_umem_send_batch(void *h, const uint8_t *flat_buf, int64_t flat_len,
                                      uint32_t pkt_len, uint32_t count);
extern int64_t zc_std_umem_recv_batch(void *h, uint8_t *flat_buf, int64_t flat_len,
                                      uint32_t pkt_stride, uint32_t max_count);
extern int32_t zc_std_umem_close(void *h);
extern int32_t zc_std_af_xdp_probe_errno(void);
extern int32_t zc_std_pin_core(uint32_t core_id);

extern void *zc_std_mmap_open_ro(const uint8_t *path, int64_t path_len, int32_t *out_err);
extern void *zc_std_mmap_open_rw(const uint8_t *path, int64_t path_len, uint64_t size_bytes, int32_t *out_err);
extern bool zc_std_mmap_is_valid(void *h);
extern uint64_t zc_std_mmap_len(void *h);
extern int64_t zc_std_mmap_read(void *h, uint64_t offset, uint8_t *dst, int64_t dst_len);
extern int64_t zc_std_mmap_write(void *h, uint64_t offset, const uint8_t *src, int64_t src_len);
extern int32_t zc_std_mmap_sync(void *h);
extern void zc_std_mmap_close(void *h);

extern void *zc_std_vvec_open(uint64_t reserve_bytes, uint64_t commit_gran, int32_t *out_err);
extern bool zc_std_vvec_is_valid(void *h);
extern int32_t zc_std_vvec_push_u64(void *h, uint64_t v);
extern uint64_t zc_std_vvec_get_u64(void *h, uint64_t idx, int32_t *out_err);
extern uint64_t zc_std_vvec_len_u64(void *h);
extern uint64_t zc_std_vvec_base_addr(void *h);
extern uint64_t zc_std_vvec_committed(void *h);
extern int32_t zc_std_vvec_decommit(void *h, uint64_t keep_bytes);
extern void zc_std_vvec_close(void *h);

extern void *zc_std_tape_open(uint64_t max_nodes, uint64_t str_reserve, int32_t *out_err);
extern bool zc_std_tape_is_valid(void *h);
extern uint64_t zc_std_tape_begin_container(void *h, uint8_t kind, int32_t *out_err);
extern uint64_t zc_std_tape_push_i64(void *h, int64_t v, int32_t *out_err);
extern int32_t zc_std_tape_end_container(void *h, uint64_t open_idx);
extern uint64_t zc_std_tape_skip_subtree(void *h, uint64_t idx);
extern uint64_t zc_std_tape_count_containers_prefix(void *h, uint64_t idx);
extern uint64_t zc_std_tape_len(void *h);
extern void zc_std_tape_close(void *h);

extern void *zc_std_smap_open(uint64_t initial_cap, int32_t *out_err);
extern bool zc_std_smap_is_valid(void *h);
extern int32_t zc_std_smap_put(void *h, uint64_t key, uint64_t val);
extern uint64_t zc_std_smap_get(void *h, uint64_t key, bool *out_found);
extern bool zc_std_smap_del(void *h, uint64_t key);
extern uint64_t zc_std_smap_len(void *h);
extern void zc_std_smap_close(void *h);

extern void *zc_std_csr_open(uint32_t max_vertices, uint32_t max_edges, int32_t *out_err);
extern bool zc_std_csr_is_valid(void *h);
extern int32_t zc_std_csr_build(void *h, uint32_t num_v, const uint32_t *row_off, int64_t row_off_len,
                                const uint32_t *col_tgt, int64_t col_tgt_len,
                                const uint64_t *weights, int64_t weights_len);
extern int32_t zc_std_csr_tropical_sssp(void *h, uint32_t src, uint64_t *out_dist, int64_t out_dist_len);
extern void zc_std_csr_close(void *h);

extern void *zc_std_nvme_open_ring(uint32_t qd, uint32_t slot_bytes, int32_t *out_err);
extern bool zc_std_nvme_is_valid(void *h);
extern bool zc_std_nvme_is_native_uring(void *h);
extern uint32_t zc_std_nvme_in_flight(void *h);
extern int32_t zc_std_nvme_close_ring(void *h);
extern uint32_t zc_std_nvme_little_law_depth(uint64_t ssd_lat_ns, uint64_t calc_ns);
extern uint32_t zc_std_nvme_gpu_sram_stride(uint32_t cols);
extern int32_t zc_std_nvme_write_disk_soa(const uint8_t *path, int64_t path_len, uint32_t num_cols,
                                          uint32_t num_rows, const uint64_t *flat_cols,
                                          int64_t flat_cols_len);
extern uint64_t zc_std_nvme_read_disk_soa_sum(void *ring_h, const uint8_t *path, int64_t path_len,
                                              uint64_t col_mask, uint64_t *out_bytes_read,
                                              int32_t *out_err);
extern int32_t zc_std_nvme_write_u4_file(const uint8_t *path, int64_t path_len,
                                         const uint8_t *nibbles, int64_t num_weights);
extern uint64_t zc_std_nvme_stream_dot_u4(void *ring_h, const uint8_t *path, int64_t path_len,
                                          uint64_t num_weights, const uint32_t *acts,
                                          int64_t acts_len, uint64_t *out_disk_bytes,
                                          int32_t *out_err);

extern void *zc_std_uma_open(uint64_t bytes, uint32_t coherency_mode, int32_t *out_err);
extern bool zc_std_uma_is_valid(void *h);
extern bool zc_std_uma_is_sealed(void *h);
extern uint64_t zc_std_uma_len(void *h);
extern int32_t zc_std_uma_acquire_read(void *h, uint32_t engine_id);
extern int32_t zc_std_uma_release_read(void *h, uint32_t engine_id);
extern int32_t zc_std_uma_acquire_write(void *h, uint32_t engine_id);
extern int32_t zc_std_uma_release_write(void *h, uint32_t engine_id);
extern int64_t zc_std_uma_write_bytes(void *h, uint64_t off, const uint8_t *src, int64_t src_len);
extern int64_t zc_std_uma_read_bytes(void *h, uint64_t off, uint8_t *dst, int64_t dst_len);
extern uint32_t zc_std_uma_sgl_count(void *h, uint64_t off, uint64_t len, uint32_t page_gran,
                                     int32_t *out_err);
extern bool zc_std_uma_verify_disjoint_slices(void *h, const uint64_t *offs, int64_t offs_len,
                                              const uint64_t *lens, int64_t lens_len);
extern int32_t zc_std_uma_close(void *h);
extern void *zc_std_tbuf_open(uint64_t slot_bytes, int32_t *out_err);
extern bool zc_std_tbuf_is_valid(void *h);
extern int32_t zc_std_tbuf_publish(void *h, const uint8_t *src, int64_t src_len);
extern int64_t zc_std_tbuf_read_latest(void *h, uint8_t *dst, int64_t dst_len);
extern void zc_std_tbuf_close(void *h);
extern void *zc_std_seqlock_open(int32_t *out_err);
extern bool zc_std_seqlock_is_valid(void *h);
extern int32_t zc_std_seqlock_write_u64x4(void *h, uint64_t a, uint64_t b, uint64_t c, uint64_t d);
extern int32_t zc_std_seqlock_read_u64x4(void *h, uint64_t *out4, int64_t out4_len);
extern void zc_std_seqlock_close(void *h);

/* F27 + F23 everyday stdlib shim externs (IO, ENV, FS, TIME, NET IPv4/TCP) */
extern void zc_std_print_i64(const char *label, int64_t val);
extern int64_t zc_std_stdout_write(const uint8_t *data, int64_t len);
extern int64_t zc_std_stderr_write(const uint8_t *buf, int64_t len);
extern int64_t zc_std_stdin_read(uint8_t *buf, int64_t cap);
extern int64_t zc_std_stdin_read_line(uint8_t *buf, int64_t cap);
extern int64_t zc_std_env_get(const uint8_t *name, int64_t name_len, uint8_t *out, int64_t out_cap);
extern int64_t zc_std_cwd(uint8_t *out, int64_t out_cap);
extern void zc_std_exit(int32_t code);
extern int64_t zc_std_fs_write_file_bytes(const uint8_t *path, int64_t path_len,
                                          const uint8_t *data, int64_t data_len);
extern int64_t zc_std_fs_append_file_bytes(const uint8_t *path, int64_t path_len,
                                           const uint8_t *data, int64_t data_len);
extern int32_t zc_std_fs_remove(const uint8_t *path, int64_t path_len);
extern int32_t zc_std_fs_rename(const uint8_t *old_p, int64_t old_len,
                                const uint8_t *new_p, int64_t new_len);
extern int32_t zc_std_fs_mkdir(const uint8_t *path, int64_t path_len);
extern int32_t zc_std_fs_exists(const uint8_t *path, int64_t path_len);
extern int64_t zc_std_file_open(const uint8_t *path, int64_t path_len, int32_t mode);
extern int64_t zc_std_file_read(int64_t handle, uint8_t *buf, int64_t cap);
extern int64_t zc_std_file_write(int64_t handle, const uint8_t *buf, int64_t len);
extern int32_t zc_std_file_close(int64_t handle);
extern uint64_t zc_std_now_ns(void);
extern int32_t zc_std_sleep_ns(int64_t ns);
extern int64_t zc_std_wall_clock_ns(void);
extern int64_t zc_std_udp_bind_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port);
extern int64_t zc_std_udp_send_to_ipv4(int64_t sock, uint32_t ipv4_host_order, uint16_t port,
                                       const uint8_t *buf, int64_t len);
extern int64_t zc_std_udp_recv_from_ipv4(int64_t sock, uint8_t *buf, int64_t cap,
                                         uint32_t *out_ipv4, uint16_t *out_port);
extern int64_t zc_std_tcp_listen_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port);
extern int64_t zc_std_tcp_accept(int64_t listener_handle, int32_t timeout_ms);
extern int64_t zc_std_tcp_connect_ipv4(uint32_t ipv4_host_order, uint16_t port);
extern int64_t zc_std_tcp_read(int64_t stream_handle, uint8_t *buf, int64_t cap);
extern int64_t zc_std_tcp_write(int64_t stream_handle, const uint8_t *buf, int64_t len);
extern int32_t zc_std_tcp_close(int64_t handle);

#if ZC_RT_HAVE_STRUCTURED_CONCURRENCY
typedef struct {
    int64_t seq;
    int64_t a;
    int64_t b;
} TestMsg;

typedef struct {
    ZcSpscChan *ch;
    int64_t left_out;
    int64_t right_out;
} FjPairCtx;

static ZcConcStatus fj_left_worker(
    ZcParWriteView *write_view,
    const ZcParReadView *shared_read_view,
    ZcRegionStack *private_scratch_rs,
    void *user_ctx
) {
    FjPairCtx *ctx = (FjPairCtx *)user_ctx;
    int64_t v0 = zc_rt_par_read_i64(shared_read_view, 0u);
    int64_t v1 = zc_rt_par_read_i64(shared_read_view, 8u);
    int64_t v2 = zc_rt_par_read_i64(shared_read_view, 16u);
    int64_t sum = v0 + v1 + v2;

    uint32_t scratch_rid = 0u;
    zc_rt_assert(zc_rstack_push(private_scratch_rs, 128u, &scratch_rid) == ZC_RD_OK,
                 "fj_left scratch push");
    ZcRtLifoArray tmp;
    zc_rt_lifo_init(&tmp, private_scratch_rs, scratch_rid, 2u, (uint32_t)sizeof(int64_t));
    zc_rt_lifo_push(&tmp, &sum);
    int64_t doubled = sum * 2;
    zc_rt_lifo_push(&tmp, &doubled);
    int64_t got = 0;
    zc_rt_lifo_get(&tmp, 1u, &got);
    zc_rt_lifo_seal(&tmp, NULL);
    zc_rt_assert(zc_rstack_pop(private_scratch_rs, scratch_rid) == ZC_RD_OK,
                 "fj_left scratch pop");

    zc_rt_par_write_i64(write_view, got);
    zc_rt_spsc_send_u64(ctx->ch, (uint64_t)(sum + 7));
    ctx->left_out = got;
    return ZC_CONC_OK;
}

static ZcConcStatus fj_right_worker(
    ZcParWriteView *write_view,
    const ZcParReadView *shared_read_view,
    ZcRegionStack *private_scratch_rs,
    void *user_ctx
) {
    (void)private_scratch_rs;
    FjPairCtx *ctx = (FjPairCtx *)user_ctx;
    int64_t v0 = zc_rt_par_read_i64(shared_read_view, 0u);
    uint64_t msg = zc_rt_spsc_recv_u64(ctx->ch);
    int64_t res = v0 + (int64_t)msg;
    zc_rt_par_write_i64(write_view, res);
    ctx->right_out = res;
    return ZC_CONC_OK;
}
#endif /* ZC_RT_HAVE_STRUCTURED_CONCURRENCY */

static void test_lifo_array(void) {
    _Alignas(16) uint8_t buf[4096];
    ZcRegionStack rs;
    zc_rt_assert(zc_rstack_init(&rs, buf, (uint32_t)sizeof(buf)) == ZC_RD_OK, "rstack_init");
    uint32_t rid = 0u;
    zc_rt_assert(zc_rstack_push(&rs, 2048u, &rid) == ZC_RD_OK, "rstack_push");

    ZcRtLifoArray arr;
    zc_rt_lifo_init(&arr, &rs, rid, 8u, (uint32_t)sizeof(int64_t));
    zc_rt_assert(zc_rt_lifo_cap(&arr) == 8u, "lifo_cap");
    zc_rt_assert(zc_rt_lifo_len(&arr) == 0u, "lifo_len_0");

    const int64_t init_vals[5] = {10, 20, 30, 40, 50};
    for (uint32_t i = 0u; i < 5u; ++i) {
        zc_rt_lifo_push(&arr, &init_vals[i]);
    }
    zc_rt_assert(zc_rt_lifo_len(&arr) == 5u, "lifo_len_5");

    int64_t v = 300;
    zc_rt_lifo_set(&arr, 2u, &v);
    int64_t got = 0;
    zc_rt_lifo_get(&arr, 2u, &got);
    zc_rt_assert(got == 300, "lifo_get_set");

    int64_t *raw = (int64_t *)zc_rt_lifo_raw_ptr(&arr);
    zc_rt_assert(zc_ffi_sum_i64(raw, (int64_t)zc_rt_lifo_len(&arr)) == 420, "ffi_sum_before");
    zc_ffi_scale_i64(raw, (int64_t)zc_rt_lifo_len(&arr), 2);
    zc_rt_assert(zc_ffi_sum_i64(raw, (int64_t)zc_rt_lifo_len(&arr)) == 840, "ffi_sum_after");

    int64_t popped = 0;
    zc_rt_lifo_pop(&arr, &popped);
    zc_rt_assert(popped == 100 && zc_rt_lifo_len(&arr) == 4u, "lifo_pop");

    ZcPackedSlice sealed;
    zc_rt_lifo_seal(&arr, &sealed);
    zc_rt_assert(zc_rt_lifo_is_readable(&arr), "lifo_readable_after_seal");
    zc_rt_lifo_get(&arr, 2u, &got);
    zc_rt_assert(got == 600, "lifo_get_after_seal");

    zc_rt_assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK, "rstack_pop");
}

static void test_bipolar_array(void) {
    _Alignas(16) uint8_t buf[4096];
    ZcBipolarStack bs;
    zc_rt_assert(zc_bip_init(&bs, buf, (uint32_t)sizeof(buf)) == ZC_B6_OK, "bip_init");

    ZcRtBipolarArray left_arr;
    ZcRtBipolarArray right_arr;
    zc_rt_bip_init_left(&left_arr, &bs, 1u, 4u, (uint32_t)sizeof(int64_t), 1u, 3u);
    zc_rt_bip_init_right(&right_arr, &bs, 2u, 4u, (uint32_t)sizeof(int64_t), 2u, 4u);
    zc_rt_assert(zc_rt_bip_is_live(&left_arr) && zc_rt_bip_is_live(&right_arr), "bip_live");

    for (int64_t i = 0; i < 4; ++i) {
        int64_t lv = (i + 1) * 10;
        int64_t rv = (i + 1) * 100;
        zc_rt_bip_push(&left_arr, &lv);
        zc_rt_bip_push(&right_arr, &rv);
    }
    zc_rt_assert(zc_rt_bip_len(&left_arr) == 4u && zc_rt_bip_cap(&left_arr) == 4u, "bip_left_len");
    zc_rt_assert(zc_rt_bip_len(&right_arr) == 4u && zc_rt_bip_cap(&right_arr) == 4u, "bip_right_len");

    int64_t repl = 250;
    zc_rt_bip_set(&right_arr, 1u, &repl);
    int64_t got = 0;
    zc_rt_bip_get(&right_arr, 1u, &got);
    zc_rt_assert(got == 250, "bip_get_set");

    int64_t popped = 0;
    zc_rt_bip_pop(&left_arr, &popped);
    zc_rt_assert(popped == 40 && zc_rt_bip_len(&left_arr) == 3u, "bip_pop");

    zc_rt_bip_free_side(&left_arr);
    zc_rt_assert(!zc_rt_bip_is_live(&left_arr) && zc_rt_bip_is_live(&right_arr), "bip_free_left");

    zc_rt_bip_get(&right_arr, 3u, &got);
    zc_rt_assert(got == 400, "bip_right_survives");

    zc_rt_bip_free_side(&right_arr);
    zc_rt_assert(!zc_rt_bip_is_live(&right_arr) && zc_bip_live_bytes(&bs) == 0u, "bip_empty");
}

static void test_ring_array(void) {
    _Alignas(16) uint8_t buf[5u * sizeof(int64_t)];
    ZcRtRingArray ring;
    zc_rt_ring_init(&ring, buf, 5u, (uint32_t)sizeof(int64_t));
    zc_rt_assert(zc_rt_ring_cap(&ring) == 5u && zc_rt_ring_len(&ring) == 0u, "ring_init");

    for (int64_t i = 1; i <= 4; ++i) {
        zc_rt_ring_push_back(&ring, &i);
    }
    int64_t x = 0;
    zc_rt_ring_pop_front(&ring, &x);
    zc_rt_assert(x == 1, "ring_pop_1");
    zc_rt_ring_pop_front(&ring, &x);
    zc_rt_assert(x == 2, "ring_pop_2");

    for (int64_t i = 5; i <= 7; ++i) {
        zc_rt_ring_push_back(&ring, &i);
    }
    zc_rt_assert(zc_rt_ring_len(&ring) == 5u, "ring_wrap_len");

    int64_t repl = 60;
    zc_rt_ring_set_at(&ring, 3u, &repl);
    zc_rt_ring_peek_at(&ring, 3u, &x);
    zc_rt_assert(x == 60, "ring_set_peek");

    zc_rt_ring_pop_back(&ring, &x);
    zc_rt_assert(x == 7, "ring_pop_back");

    const int64_t expected[4] = {3, 4, 5, 60};
    for (uint32_t i = 0u; i < 4u; ++i) {
        zc_rt_ring_pop_front(&ring, &x);
        zc_rt_assert(x == expected[i], "ring_drain");
    }
    zc_rt_assert(zc_rt_ring_len(&ring) == 0u, "ring_empty");
}

static void test_pack_array(void) {
    _Alignas(16) uint8_t backing[16384];
    ZcPackConfig cfg = zc_pack_default_config();
    cfg.capacity_bytes = (uint32_t)sizeof(backing);
    cfg.max_slots = 64u;
    cfg.max_edges = 128u;
    cfg.window_bytes = 256u;

    ZcPackBuffer pb;
    zc_rt_assert(zc_pack_init(&pb, &cfg, backing), "pack_init");

    ZcRtPackArray a, b, c;
    zc_rt_pack_init(&a, &pb, 1u, 2u, (uint32_t)sizeof(int64_t));
    zc_rt_pack_init(&b, &pb, 2u, 2u, (uint32_t)sizeof(int64_t));
    zc_rt_pack_init(&c, &pb, 3u, 2u, (uint32_t)sizeof(int64_t));

    /* Auto-resize a from cap 2 -> 4 -> 8 while b and c are live (K_3 overlap) */
    for (int64_t i = 0; i < 6; ++i) {
        int64_t v = i * 10 + 1;
        zc_rt_pack_push(&a, &v);
    }
    zc_rt_assert(zc_rt_pack_len(&a) == 6u && zc_rt_pack_cap(&a) >= 6u, "pack_auto_resize");

    int64_t bv0 = 100, bv1 = 200, cv0 = 1000, cv1 = 2000;
    zc_rt_pack_push(&b, &bv0);
    zc_rt_pack_push(&b, &bv1);
    zc_rt_pack_push(&c, &cv0);
    zc_rt_pack_push(&c, &cv1);

    int64_t repl = 555;
    zc_rt_pack_set(&a, 3u, &repl);
    int64_t got = 0;
    zc_rt_pack_get(&a, 3u, &got);
    zc_rt_assert(got == 555, "pack_get_set");

    int64_t popped = 0;
    zc_rt_pack_pop(&a, &popped);
    zc_rt_assert(popped == 51 && zc_rt_pack_len(&a) == 5u, "pack_pop");

    /* Delete in non-LIFO FIFO/K_3 order: a, then b, then c */
    zc_rt_pack_delete(&a);
    zc_rt_pack_get(&b, 0u, &got);
    zc_rt_assert(got == 100, "pack_b_intact");
    zc_rt_pack_get(&c, 1u, &got);
    zc_rt_assert(got == 2000, "pack_c_intact");

    zc_rt_pack_delete(&b);
    zc_rt_pack_get(&c, 0u, &got);
    zc_rt_assert(got == 1000, "pack_c_still_intact");
    zc_rt_pack_delete(&c);

    zc_pack_destroy(&pb);
}

static void test_vm_array(void) {
    ZcVmGraphConfig cfg = zc_vm_graph_default_config();
    cfg.max_nodes = 16u;
    cfg.tier1_lane_va_bytes = 65536u;
    cfg.max_tier1_lanes = 4u;

    ZcVmGraph g;
    zc_rt_assert(zc_vm_graph_init(&g, &cfg), "vm_graph_init");

    ZcRtVmArray vm;
    zc_rt_vm_init(&vm, &g, 7u, 4u, (uint32_t)sizeof(int64_t));

    for (int64_t i = 0; i < 1024; ++i) {
        int64_t v = i * 3;
        zc_rt_vm_push(&vm, &v);
    }
    zc_rt_assert(zc_rt_vm_len(&vm) == 1024u && zc_rt_vm_cap(&vm) >= 1024u, "vm_grow");

    int64_t repl = 999999;
    zc_rt_vm_set(&vm, 500u, &repl);
    int64_t got = 0;
    zc_rt_vm_get(&vm, 500u, &got);
    zc_rt_assert(got == 999999, "vm_get_set");
    zc_rt_vm_get(&vm, 1023u, &got);
    zc_rt_assert(got == 1023 * 3, "vm_get_tail");

    int64_t popped = 0;
    zc_rt_vm_pop(&vm, &popped);
    zc_rt_assert(popped == 1023 * 3 && zc_rt_vm_len(&vm) == 1023u, "vm_pop");

    zc_vm_graph_destroy(&g);
}

static void test_fbip_and_aux_rstack(void) {
    _Alignas(16) uint8_t slab_buf[16u * ZC_IM_CELL_BYTES];
    ZcFbipSlab slab;
    zc_rt_assert(zc_fbip_slab_init(&slab, slab_buf, sizeof(slab_buf), 16u) == ZC_IM_OK,
                 "fbip_slab_init");

    /* 1. Linear own path: reuse_count > 0, alloc_count unchanged */
    uint32_t n1 = zc_rt_fbip_alloc(&slab, 1u, 100, ZC_IM_NONE, ZC_IM_NONE);
    uint64_t allocs_before = slab.alloc_count;
    ZcReuseTok tok;
    bool can_reuse = zc_rt_fbip_drop_or_reuse(&slab, n1, &tok);
    zc_rt_assert(can_reuse && tok.valid, "fbip_linear_tok");
    uint32_t n2 = zc_rt_fbip_reuse_write(&slab, &tok, 2u, 200, ZC_IM_NONE, ZC_IM_NONE);
    zc_rt_assert(n2 == n1 && slab.reuse_count == 1u && slab.alloc_count == allocs_before,
                 "fbip_reused_inplace");
    zc_rt_assert(zc_slab_val(&slab, n2) == 200 && zc_slab_tag(&slab, n2) == 2u,
                 "fbip_reused_values");

    /* 2. Shared path (rc > 1): non-reuse allocates new cell and preserves original */
    uint32_t s1 = zc_rt_fbip_alloc(&slab, 1u, 777, ZC_IM_NONE, ZC_IM_NONE);
    zc_rt_fbip_inc_rc(&slab, s1);
    ZcReuseTok tok_shared;
    bool reuse_shared = zc_rt_fbip_drop_or_reuse(&slab, s1, &tok_shared);
    zc_rt_assert(!reuse_shared && !tok_shared.valid && tok_shared.addr == ZC_IM_NONE,
                 "fbip_shared_no_reuse");
    uint32_t s2 = zc_rt_fbip_reuse_write(&slab, &tok_shared, 2u, 888, ZC_IM_NONE, ZC_IM_NONE);
    zc_rt_assert(s2 != s1 && zc_slab_val(&slab, s1) == 777 && zc_slab_val(&slab, s2) == 888,
                 "fbip_shared_preserved");

    zc_rt_fbip_drop(&slab, n2);
    zc_rt_fbip_drop(&slab, s1);
    zc_rt_fbip_drop(&slab, s2);
    zc_rt_assert(slab.live_count == 0u, "fbip_all_freed");

    /* 3. Aux scalar-tuple pool over ZcRegionStack */
    _Alignas(16) uint8_t rbuf[2048];
    ZcRegionStack rs;
    zc_rt_assert(zc_rstack_init(&rs, rbuf, (uint32_t)sizeof(rbuf)) == ZC_RD_OK, "aux_rstack_init");
    uint32_t rid = 0u;
    zc_rt_assert(zc_rstack_push(&rs, 1024u, &rid) == ZC_RD_OK, "aux_rstack_push");

    ZcRtAuxRstackPool aux;
    zc_rt_aux_rstack_init(&aux, &rs, rid, 8u, 2u);
    int64_t f0[2] = {11, 22};
    uint32_t slot = zc_rt_aux_rstack_alloc(&aux, f0, 2u);
    int64_t f1[2] = {33, 44};
    zc_rt_aux_rstack_write(&aux, slot, f1, 2u);
    int64_t out_f[2] = {0, 0};
    zc_rt_aux_rstack_read(&aux, slot, out_f, 2u);
    zc_rt_assert(out_f[0] == 33 && zc_rt_aux_rstack_get(&aux, slot, 1u) == 44, "aux_rstack_rw");
    zc_rt_aux_rstack_seal(&aux);
    zc_rt_assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK, "aux_rstack_pop");
}

#if ZC_RT_HAVE_STRUCTURED_CONCURRENCY
static void test_channels_and_fork_join(void) {
    /* 1. SPSC scalar u64 */
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t spsc_slots[ZC_CONC_LANE_STRIDE_BYTES(8)];
    ZcSpscChan ch_u64;
    zc_rt_assert(zc_spsc_init(&ch_u64, spsc_slots, 8u) == ZC_CONC_OK, "spsc_u64_init");
    uint64_t tmp_u64 = 0u;
    zc_rt_assert(!zc_rt_spsc_try_recv_u64(&ch_u64, &tmp_u64), "spsc_empty");
    zc_rt_assert(zc_rt_spsc_try_send_u64(&ch_u64, 42ULL), "spsc_try_send");
    zc_rt_spsc_send_u64(&ch_u64, 99ULL);
    zc_rt_assert(zc_rt_spsc_try_recv_u64(&ch_u64, &tmp_u64) && tmp_u64 == 42ULL, "spsc_try_recv");
    zc_rt_assert(zc_rt_spsc_recv_u64(&ch_u64) == 99ULL, "spsc_recv");

    /* 2. SPSC composite <= 4096 B via ZcPingPongPool */
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t spsc_ext_slots[ZC_CONC_LANE_STRIDE_BYTES(4)];
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t pp_pages[4u * ZCRUDP_PAGE_SIZE];
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t pp_ret[ZC_CONC_LANE_STRIDE_BYTES(4)];
    ZcSpscChan ch_msg;
    ZcPingPongPool pp;
    zc_rt_assert(zc_spsc_init(&ch_msg, spsc_ext_slots, 4u) == ZC_CONC_OK, "spsc_msg_init");
    zc_rt_assert(zc_pp_init(&pp, pp_pages, pp_ret, 1u, 4u, 4u) == ZC_CONC_OK, "pp_init_1");

    TestMsg m_in = {1, 123, 456};
    zc_rt_assert(zc_rt_spsc_try_send_bytes(&ch_msg, &pp, &m_in, (uint16_t)sizeof(m_in)),
                 "spsc_send_bytes");
    TestMsg m_out = {0, 0, 0};
    uint16_t m_len = 0u;
    zc_rt_assert(zc_rt_spsc_try_recv_bytes(&ch_msg, &pp, &m_out, (uint16_t)sizeof(m_out), &m_len),
                 "spsc_recv_bytes");
    zc_rt_assert(m_len == sizeof(TestMsg) && m_out.seq == 1 && m_out.a == 123 && m_out.b == 456,
                 "spsc_msg_match");

    /* 3. MPSC wait-free (2 producers, scalar + composite) */
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t mpsc_slots[2u * ZC_CONC_LANE_STRIDE_BYTES(8)];
    ZcMpscWfChan mpsc;
    zc_rt_assert(zc_mpsc_wf_init(&mpsc, 2u, mpsc_slots, 8u) == ZC_CONC_OK, "mpsc_init");
    zc_rt_assert(zc_rt_mpsc_try_send_u64(&mpsc, 0u, 111ULL), "mpsc_send_0");
    zc_rt_mpsc_send_u64(&mpsc, 1u, 222ULL);

    uint32_t out_pid = 99u;
    uint64_t out_val = 0u;
    zc_rt_assert(zc_rt_mpsc_try_recv_u64(&mpsc, &out_pid, &out_val), "mpsc_recv_0");
    zc_rt_assert((out_pid == 0u && out_val == 111ULL) || (out_pid == 1u && out_val == 222ULL),
                 "mpsc_val_0");
    uint64_t out_val2 = zc_rt_mpsc_recv_u64(&mpsc, &out_pid);
    zc_rt_assert(out_val + out_val2 == 333ULL, "mpsc_sum");

    _Alignas(ZC_CACHELINE_ALIGN) uint8_t mpsc_msg_slots[2u * ZC_CONC_LANE_STRIDE_BYTES(4)];
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t pp2_pages[2u * 2u * ZCRUDP_PAGE_SIZE];
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t pp2_ret[2u * ZC_CONC_LANE_STRIDE_BYTES(2)];
    ZcMpscWfChan mpsc_msg;
    ZcPingPongPool pp2;
    zc_rt_assert(zc_mpsc_wf_init(&mpsc_msg, 2u, mpsc_msg_slots, 4u) == ZC_CONC_OK, "mpsc_msg_init");
    zc_rt_assert(zc_pp_init(&pp2, pp2_pages, pp2_ret, 2u, 2u, 2u) == ZC_CONC_OK, "pp_init_2");

    TestMsg mp0 = {10, 100, 1000};
    TestMsg mp1 = {20, 200, 2000};
    zc_rt_mpsc_send_bytes(&mpsc_msg, &pp2, 0u, &mp0, (uint16_t)sizeof(mp0));
    zc_rt_mpsc_send_bytes(&mpsc_msg, &pp2, 1u, &mp1, (uint16_t)sizeof(mp1));

    TestMsg mout0 = {0, 0, 0}, mout1 = {0, 0, 0};
    uint32_t pid0 = 99u, pid1 = 99u;
    zc_rt_assert(zc_rt_mpsc_recv_bytes(&mpsc_msg, &pp2, &pid0, &mout0, (uint16_t)sizeof(mout0)) == sizeof(TestMsg),
                 "mpsc_recv_bytes_0");
    zc_rt_assert(zc_rt_mpsc_recv_bytes(&mpsc_msg, &pp2, &pid1, &mout1, (uint16_t)sizeof(mout1)) == sizeof(TestMsg),
                 "mpsc_recv_bytes_1");
    zc_rt_assert(pid0 != pid1 && mout0.a + mout1.a == 300, "mpsc_bytes_sum");

    /* 4. ZcFjPool + zc_rt_fj_run_pair (shared read view + disjoint write cursors + chan) */
    ZcFjPool fj;
    zc_rt_fj_pool_init(&fj, 2u);

    _Alignas(16) uint8_t rbuf[4096];
    ZcRegionStack rs;
    zc_rt_assert(zc_rstack_init(&rs, rbuf, (uint32_t)sizeof(rbuf)) == ZC_RD_OK, "fj_rstack_init");
    uint32_t rid = 0u;
    zc_rt_assert(zc_rstack_push(&rs, 2048u, &rid) == ZC_RD_OK, "fj_rstack_push");

    const int64_t shared_vals[3] = {10, 20, 30};
    ZcPackedSlice shared_sl = zc_rt_rstack_push_bytes_slice(&rs, rid, shared_vals, (uint32_t)sizeof(shared_vals));

    FjPairCtx ctx = { &ch_u64, 0, 0 };
    zc_rt_fj_run_pair(&fj, &rs, rid, 64u, 64u, true, shared_sl,
                      fj_left_worker, &ctx, fj_right_worker, &ctx);
    zc_rt_assert(ctx.left_out == 120 && ctx.right_out == 77, "fj_pair_results");

    zc_rt_assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK, "fj_rstack_pop");
    zc_rt_fj_pool_destroy(&fj);
}

typedef struct {
    ZcSpscChan *ch;
    ZcPingPongPool *pp;
    uint32_t count;
} SpscProdCtx;

static void *spsc_prod_thread(void *arg) {
    SpscProdCtx *ctx = (SpscProdCtx *)arg;
    for (uint32_t i = 0u; i < ctx->count; ++i) {
        TestMsg m = { (int64_t)i, (int64_t)i * 7, (int64_t)i * 13 };
        zc_rt_spsc_send_bytes(ctx->ch, ctx->pp, &m, (uint16_t)sizeof(m));
    }
    return NULL;
}

typedef struct {
    ZcMpscWfChan *ch;
    ZcPingPongPool *pp;
    uint32_t pid;
    uint32_t count;
} MpscProdCtx;

static void *mpsc_prod_thread(void *arg) {
    MpscProdCtx *ctx = (MpscProdCtx *)arg;
    for (uint32_t i = 0u; i < ctx->count; ++i) {
        TestMsg m = { (int64_t)i, (int64_t)ctx->pid * 1000 + (int64_t)i, (int64_t)i * 11 };
        zc_rt_mpsc_send_bytes(ctx->ch, ctx->pp, ctx->pid, &m, (uint16_t)sizeof(m));
    }
    return NULL;
}

static void test_pingpong_backpressure_race(void) {
    /* 1. SPSC concurrent backpressure: cap=4, 4 pages, 200 messages */
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t spsc_slots[ZC_CONC_LANE_STRIDE_BYTES(4)];
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t pp1_pages[4u * ZCRUDP_PAGE_SIZE];
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t pp1_ret[ZC_CONC_LANE_STRIDE_BYTES(4)];
    ZcSpscChan ch1;
    ZcPingPongPool pp1;
    zc_rt_assert(zc_spsc_init(&ch1, spsc_slots, 4u) == ZC_CONC_OK, "bp_spsc_init");
    zc_rt_assert(zc_pp_init(&pp1, pp1_pages, pp1_ret, 1u, 4u, 4u) == ZC_CONC_OK, "bp_pp1_init");

    SpscProdCtx sctx = { &ch1, &pp1, 200u };
    pthread_t th1;
    zc_rt_assert(pthread_create(&th1, NULL, spsc_prod_thread, &sctx) == 0, "bp_pthread_1");

    for (uint32_t i = 0u; i < 200u; ++i) {
        TestMsg out = {0, 0, 0};
        uint16_t n = zc_rt_spsc_recv_bytes(&ch1, &pp1, &out, (uint16_t)sizeof(out));
        zc_rt_assert(n == sizeof(TestMsg), "bp_spsc_size");
        zc_rt_assert(out.seq == (int64_t)i && out.a == (int64_t)i * 7 && out.b == (int64_t)i * 13,
                     "bp_spsc_payload");
    }
    zc_rt_assert(pthread_join(th1, NULL) == 0, "bp_join_1");

    /* Verify all 4 pages remain reusable (zero leaked pages) */
    for (uint32_t k = 0u; k < 4u; ++k) {
        TestMsg probe = { (int64_t)k, 1, 2 };
        zc_rt_assert(zc_rt_spsc_try_send_bytes(&ch1, &pp1, &probe, (uint16_t)sizeof(probe)),
                     "bp_spsc_no_leak_send");
    }
    for (uint32_t k = 0u; k < 4u; ++k) {
        TestMsg probe_out = {0, 0, 0};
        uint16_t plen = 0u;
        zc_rt_assert(zc_rt_spsc_try_recv_bytes(&ch1, &pp1, &probe_out, (uint16_t)sizeof(probe_out), &plen),
                     "bp_spsc_no_leak_recv");
        zc_rt_assert(probe_out.seq == (int64_t)k, "bp_spsc_no_leak_val");
    }

    /* 2. MPSC concurrent backpressure: 2 producers, lane_cap=4, 2 pages/producer, 100 msgs each */
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t mpsc_slots[2u * ZC_CONC_LANE_STRIDE_BYTES(4)];
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t pp2_pages[2u * 2u * ZCRUDP_PAGE_SIZE];
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t pp2_ret[2u * ZC_CONC_LANE_STRIDE_BYTES(2)];
    ZcMpscWfChan ch2;
    ZcPingPongPool pp2;
    zc_rt_assert(zc_mpsc_wf_init(&ch2, 2u, mpsc_slots, 4u) == ZC_CONC_OK, "bp_mpsc_init");
    zc_rt_assert(zc_pp_init(&pp2, pp2_pages, pp2_ret, 2u, 2u, 2u) == ZC_CONC_OK, "bp_pp2_init");

    MpscProdCtx mctx0 = { &ch2, &pp2, 0u, 100u };
    MpscProdCtx mctx1 = { &ch2, &pp2, 1u, 100u };
    pthread_t th_m0, th_m1;
    zc_rt_assert(pthread_create(&th_m0, NULL, mpsc_prod_thread, &mctx0) == 0, "bp_pthread_m0");
    zc_rt_assert(pthread_create(&th_m1, NULL, mpsc_prod_thread, &mctx1) == 0, "bp_pthread_m1");

    uint32_t seen[2] = {0u, 0u};
    for (uint32_t total = 0u; total < 200u; ++total) {
        uint32_t pid = 99u;
        TestMsg out = {0, 0, 0};
        uint16_t n = zc_rt_mpsc_recv_bytes(&ch2, &pp2, &pid, &out, (uint16_t)sizeof(out));
        zc_rt_assert(n == sizeof(TestMsg) && pid < 2u, "bp_mpsc_pid");
        uint32_t exp_seq = seen[pid]++;
        zc_rt_assert(out.seq == (int64_t)exp_seq &&
                     out.a == (int64_t)pid * 1000 + (int64_t)exp_seq &&
                     out.b == (int64_t)exp_seq * 11,
                     "bp_mpsc_payload");
    }
    zc_rt_assert(seen[0] == 100u && seen[1] == 100u, "bp_mpsc_counts");
    zc_rt_assert(pthread_join(th_m0, NULL) == 0, "bp_join_m0");
    zc_rt_assert(pthread_join(th_m1, NULL) == 0, "bp_join_m1");
}
#endif /* ZC_RT_HAVE_STRUCTURED_CONCURRENCY */

static void test_bipolar_alignment_16(void) {
    _Alignas(16) uint8_t buf[4096];
    ZcBipolarStack bs;
    zc_rt_assert(zc_bip_init(&bs, buf, (uint32_t)sizeof(buf)) == ZC_B6_OK, "bip16_init");

    ZcRtBipolarArray i32_l, i64_l, i32_r, i64_r;
    zc_rt_bip_init_left(&i32_l, &bs, 10u, 3u, (uint32_t)sizeof(int32_t), 1u, 10u);
    zc_rt_bip_init_left(&i64_l, &bs, 11u, 4u, (uint32_t)sizeof(int64_t), 2u, 9u);
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&i64_l) % 16u) == 0u, "bip_left_16_align");

    zc_rt_bip_init_right(&i32_r, &bs, 20u, 3u, (uint32_t)sizeof(int32_t), 3u, 12u);
    zc_rt_bip_init_right(&i64_r, &bs, 21u, 4u, (uint32_t)sizeof(int64_t), 4u, 11u);
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&i64_r) % 16u) == 0u, "bip_right_16_align");

    int32_t v32 = 42;
    int64_t v64 = 9001;
    zc_rt_bip_push(&i32_l, &v32);
    zc_rt_bip_push(&i64_l, &v64);
    zc_rt_bip_push(&i32_r, &v32);
    zc_rt_bip_push(&i64_r, &v64);

    int64_t got64 = 0;
    zc_rt_bip_get(&i64_l, 0u, &got64);
    zc_rt_assert(got64 == 9001, "bip16_left_val");
    zc_rt_bip_get(&i64_r, 0u, &got64);
    zc_rt_assert(got64 == 9001, "bip16_right_val");

    zc_rt_bip_free_side(&i64_l);
    zc_rt_bip_free_side(&i32_l);
    zc_rt_bip_free_side(&i64_r);
    zc_rt_bip_free_side(&i32_r);
    zc_rt_assert(zc_bip_live_bytes(&bs) == 0u, "bip16_empty");
}

static void test_any_array_and_vm_free(void) {
    /* 1. Exercise ZcRtAnyArray across all 5 storage classes */
    _Alignas(16) uint8_t rbuf[2048];
    ZcRegionStack rs;
    zc_rt_assert(zc_rstack_init(&rs, rbuf, (uint32_t)sizeof(rbuf)) == ZC_RD_OK, "any_rs_init");
    uint32_t rid = 0u;
    zc_rt_assert(zc_rstack_push(&rs, 1024u, &rid) == ZC_RD_OK, "any_rs_push");

    ZcRtLifoArray lifo;
    zc_rt_lifo_init(&lifo, &rs, rid, 4u, (uint32_t)sizeof(int64_t));
    ZcRtAnyArray any_lifo = zc_rt_any_from_lifo(lifo);

    _Alignas(16) uint8_t bbuf[1024];
    ZcBipolarStack bs;
    zc_rt_assert(zc_bip_init(&bs, bbuf, (uint32_t)sizeof(bbuf)) == ZC_B6_OK, "any_bip_init");
    ZcRtBipolarArray bip;
    zc_rt_bip_init_left(&bip, &bs, 1u, 4u, (uint32_t)sizeof(int64_t), 1u, 5u);
    ZcRtAnyArray any_bip = zc_rt_any_from_bip(bip);

    _Alignas(16) uint8_t ring_buf[4u * sizeof(int64_t)];
    ZcRtRingArray ring;
    zc_rt_ring_init(&ring, ring_buf, 4u, (uint32_t)sizeof(int64_t));
    ZcRtAnyArray any_ring = zc_rt_any_from_ring(ring);

    _Alignas(16) uint8_t pbuf[4096];
    ZcPackConfig pcfg = zc_pack_default_config();
    pcfg.capacity_bytes = (uint32_t)sizeof(pbuf);
    pcfg.max_slots = 16u;
    pcfg.max_edges = 32u;
    pcfg.window_bytes = 128u;
    ZcPackBuffer pb;
    zc_rt_assert(zc_pack_init(&pb, &pcfg, pbuf), "any_pack_init");
    ZcRtPackArray pack;
    zc_rt_pack_init(&pack, &pb, 1u, 4u, (uint32_t)sizeof(int64_t));
    ZcRtAnyArray any_pack = zc_rt_any_from_pack(pack);

    ZcVmGraphConfig vcfg = zc_vm_graph_default_config();
    vcfg.max_nodes = 128u;
    vcfg.tier1_lane_va_bytes = 32768u;
    vcfg.max_tier1_lanes = 64u;
    ZcVmGraph vg;
    zc_rt_assert(zc_vm_graph_init(&vg, &vcfg), "any_vm_init");
    ZcRtVmArray vm;
    zc_rt_vm_init(&vm, &vg, 1u, 4u, (uint32_t)sizeof(int64_t));
    ZcRtAnyArray any_vm = zc_rt_any_from_vm(vm);

    ZcRtAnyArray *all_any[5] = { &any_lifo, &any_bip, &any_ring, &any_pack, &any_vm };
    for (int k = 0; k < 5; ++k) {
        int64_t v0 = 10 + k;
        int64_t v1 = 20 + k;
        int64_t v2 = 99 + k;
        zc_rt_any_push(all_any[k], &v0);
        zc_rt_any_push(all_any[k], &v1);
        zc_rt_assert(zc_rt_any_len(all_any[k]) == 2u && zc_rt_any_cap(all_any[k]) >= 4u,
                     "any_len_cap");
        zc_rt_any_set(all_any[k], 1u, &v2);
        int64_t got = 0;
        zc_rt_any_get(all_any[k], 1u, &got);
        zc_rt_assert(got == v2, "any_get_set");
        if (all_any[k]->kind != ZC_RT_ARR_RING) {
            zc_rt_assert(zc_rt_any_raw_ptr(all_any[k]) != NULL, "any_raw_ptr");
        }
        int64_t popped = 0;
        zc_rt_any_pop(all_any[k], &popped);
        zc_rt_assert(zc_rt_any_len(all_any[k]) == 1u, "any_pop");
        zc_rt_any_cleanup(all_any[k]);
        zc_rt_assert(all_any[k]->kind == ZC_RT_ARR_NONE, "any_cleanup");
    }

    zc_pack_destroy(&pb);
    zc_rt_assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK, "any_rs_pop");

    /* 2. Loop 80 Tier-1 VM_LANE alloc + zc_rt_vm_free cycles (exceeding max_tier1_lanes = 64) */
    for (uint32_t iter = 0u; iter < 80u; ++iter) {
        ZcRtVmArray loop_vm;
        zc_rt_vm_init(&loop_vm, &vg, iter + 100u, 8u, (uint32_t)sizeof(int64_t));
        int64_t val = (int64_t)iter * 100 + 7;
        zc_rt_vm_push(&loop_vm, &val);
        int64_t got = 0;
        zc_rt_vm_get(&loop_vm, 0u, &got);
        zc_rt_assert(got == val, "vm_free_loop_val");
        zc_rt_vm_free(&loop_vm);
    }
    zc_rt_assert(vg.active_tier1_lanes == 0u, "vm_free_all_reclaimed");
    zc_vm_graph_destroy(&vg);
}

static void test_contig_views_and_disjoint(void) {
    /* 1. zc_rt_disjoint_ranges boundary cases */
    uint8_t buf[32] = {0};
    zc_rt_assert(zc_rt_disjoint_ranges(buf, 0u, buf, 16u), "disjoint_zero_a");
    zc_rt_assert(zc_rt_disjoint_ranges(buf, 16u, buf, 0u), "disjoint_zero_b");
    zc_rt_assert(zc_rt_disjoint_ranges(buf, 16u, buf + 16, 16u), "disjoint_adjacent");
    zc_rt_assert(zc_rt_disjoint_ranges(buf + 16, 16u, buf, 16u), "disjoint_adjacent_rev");
    zc_rt_assert(!zc_rt_disjoint_ranges(buf, 16u, buf + 15, 16u), "overlap_1byte");
    zc_rt_assert(!zc_rt_disjoint_ranges(buf + 4, 8u, buf, 16u), "overlap_nested");
    zc_rt_assert(!zc_rt_disjoint_ranges(buf, 8u, buf, 8u), "overlap_same");

    /* 2. zc_rt_check_idx valid bounds */
    zc_rt_check_idx(0u, 1u, "idx_0_1");
    zc_rt_check_idx(255u, 256u, "idx_255_256");

    /* 3. Contiguous views across LIFO, BIPOLAR, RING (contiguous + wrapped), PACK, VM, ANY */
    static _Alignas(16) uint8_t rbuf[2048];
    ZcRegionStack rs;
    zc_rt_assert(zc_rstack_init(&rs, rbuf, (uint32_t)sizeof(rbuf)) == ZC_RD_OK, "vw_rs_init");
    uint32_t rid = 0u;
    zc_rt_assert(zc_rstack_push(&rs, 1024u, &rid) == ZC_RD_OK, "vw_rs_push");

    ZcRtLifoArray lifo;
    zc_rt_lifo_init(&lifo, &rs, rid, 8u, (uint32_t)sizeof(uint8_t));
    for (uint8_t i = 0u; i < 4u; ++i) {
        uint8_t b = (uint8_t)(10u + i);
        zc_rt_lifo_push(&lifo, &b);
    }
    ZcRtConstContigView l_ro = zc_rt_lifo_view_ro(&lifo);
    zc_rt_assert(l_ro.valid && l_ro.len == 4u && l_ro.elem_size == 1u && l_ro.data[3] == 13u, "vw_lifo_ro");
    ZcRtContigView l_rw = zc_rt_lifo_view_rw(&lifo);
    zc_rt_assert(l_rw.valid && l_rw.len == 4u, "vw_lifo_rw");
    l_rw.data[2] = 77u;
    uint8_t got_b = 0u;
    zc_rt_lifo_get(&lifo, 2u, &got_b);
    zc_rt_assert(got_b == 77u, "vw_lifo_write_visible");

    static _Alignas(16) uint8_t bbuf[1024];
    ZcBipolarStack bs;
    zc_rt_assert(zc_bip_init(&bs, bbuf, (uint32_t)sizeof(bbuf)) == ZC_B6_OK, "vw_bip_init");
    ZcRtBipolarArray bip;
    zc_rt_bip_init_left(&bip, &bs, 1u, 4u, (uint32_t)sizeof(int32_t), 1u, 5u);
    int32_t iv0 = 100, iv1 = 200;
    zc_rt_bip_push(&bip, &iv0);
    zc_rt_bip_push(&bip, &iv1);
    ZcRtContigView b_rw = zc_rt_bip_view_rw(&bip);
    zc_rt_assert(b_rw.valid && b_rw.len == 2u && b_rw.elem_size == 4u, "vw_bip_rw");
    int32_t iv_check = 0;
    memcpy(&iv_check, b_rw.data + 4u, sizeof(int32_t));
    zc_rt_assert(iv_check == 200, "vw_bip_val");

    /* RING: contiguous before wrap, non-contiguous after wrap */
    _Alignas(16) uint8_t ring_buf[4u * sizeof(uint32_t)];
    ZcRtRingArray ring;
    zc_rt_ring_init(&ring, ring_buf, 4u, (uint32_t)sizeof(uint32_t));
    uint32_t r0 = 1u, r1 = 2u, r2 = 3u, r3 = 4u, r4 = 5u, popped = 0u;
    zc_rt_ring_push_back(&ring, &r0);
    zc_rt_ring_push_back(&ring, &r1);
    zc_rt_ring_push_back(&ring, &r2);
    ZcRtConstContigView rg_ro1 = zc_rt_ring_view_ro(&ring);
    zc_rt_assert(rg_ro1.valid && rg_ro1.len == 3u, "vw_ring_contig");
    /* Pop 2 from front, push 2 more => head=2, len=3, cap=4 => wraps around! */
    zc_rt_ring_pop_front(&ring, &popped);
    zc_rt_ring_pop_front(&ring, &popped);
    zc_rt_ring_push_back(&ring, &r3);
    zc_rt_ring_push_back(&ring, &r4);
    ZcRtConstContigView rg_ro2 = zc_rt_ring_view_ro(&ring);
    zc_rt_assert(!rg_ro2.valid, "vw_ring_wrapped_invalid");
    ZcRtContigView rg_rw2 = zc_rt_ring_view_rw(&ring);
    zc_rt_assert(!rg_rw2.valid, "vw_ring_rw_wrapped_invalid");

    /* PACK */
    static _Alignas(16) uint8_t pbuf[4096];
    ZcPackConfig pcfg = zc_pack_default_config();
    pcfg.capacity_bytes = (uint32_t)sizeof(pbuf);
    pcfg.max_slots = 16u;
    pcfg.max_edges = 32u;
    pcfg.window_bytes = 128u;
    ZcPackBuffer pb;
    zc_rt_assert(zc_pack_init(&pb, &pcfg, pbuf), "vw_pack_init");
    ZcRtPackArray pack;
    zc_rt_pack_init(&pack, &pb, 1u, 4u, (uint32_t)sizeof(uint16_t));
    uint16_t u16v = 0x1234u;
    zc_rt_pack_push(&pack, &u16v);
    ZcRtConstContigView p_ro = zc_rt_pack_view_ro(&pack);
    zc_rt_assert(p_ro.valid && p_ro.len == 1u && p_ro.elem_size == 2u, "vw_pack_ro");

    /* VM_LANE */
    ZcVmGraphConfig vcfg = zc_vm_graph_default_config();
    vcfg.max_nodes = 32u;
    vcfg.tier1_lane_va_bytes = 32768u;
    vcfg.max_tier1_lanes = 16u;
    ZcVmGraph vg;
    zc_rt_assert(zc_vm_graph_init(&vg, &vcfg), "vw_vm_init");
    ZcRtVmArray vm;
    zc_rt_vm_init(&vm, &vg, 1u, 4u, (uint32_t)sizeof(float));
    float fv = 2.5f;
    zc_rt_vm_push(&vm, &fv);
    ZcRtContigView v_rw = zc_rt_vm_view_rw(&vm);
    zc_rt_assert(v_rw.valid && v_rw.len == 1u && v_rw.elem_size == 4u, "vw_vm_rw");

    /* ANY wrapper */
    ZcRtAnyArray any_l = zc_rt_any_from_lifo(lifo);
    ZcRtConstContigView any_ro = zc_rt_any_view_ro(&any_l);
    zc_rt_assert(any_ro.valid && any_ro.len == 4u && any_ro.data[2] == 77u, "vw_any_lifo");
    ZcRtAnyArray any_rg = zc_rt_any_from_ring(ring);
    zc_rt_assert(!zc_rt_any_view_ro(&any_rg).valid, "vw_any_ring_wrapped");

    zc_rt_vm_free(&vm);
    zc_vm_graph_destroy(&vg);
    zc_pack_destroy(&pb);
    zc_rt_bip_free_side(&bip);
    zc_rt_lifo_seal(&lifo, NULL);
    zc_rt_assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK, "vw_rs_pop");
}

static void test_irange_overflow_safety(void) {
    ZcRtIdxRange r0 = zc_rt_irange_span(0, 3);
    ZcRtIdxRange rmax = zc_rt_irange_const(INT64_MAX);
    ZcRtIdxRange rmin = zc_rt_irange_const(INT64_MIN);
    zc_rt_assert(zc_rt_irange_in_bounds(r0, 4u), "ir_in_bounds");
    zc_rt_assert(!zc_rt_irange_in_bounds(r0, 3u), "ir_oob_hi");
    zc_rt_assert(!zc_rt_irange_in_bounds(zc_rt_irange_span(-1, 2), 10u), "ir_oob_lo");

    /* Overflowing add / sub / mul must fail cleanly without signed overflow UB */
    zc_rt_assert(!zc_rt_irange_add(r0, rmax).ok, "ir_add_ovf_pos");
    zc_rt_assert(!zc_rt_irange_add(zc_rt_irange_const(-1), rmin).ok, "ir_add_ovf_neg");
    zc_rt_assert(!zc_rt_irange_sub(rmin, zc_rt_irange_const(1)).ok, "ir_sub_ovf_neg");
    zc_rt_assert(!zc_rt_irange_sub(rmax, zc_rt_irange_const(-1)).ok, "ir_sub_ovf_pos");
    zc_rt_assert(!zc_rt_irange_mul_pos(rmax, 2).ok, "ir_mul_ovf_pos");
    zc_rt_assert(!zc_rt_irange_mul_pos(rmin, 2).ok, "ir_mul_ovf_neg");
    zc_rt_assert(!zc_rt_irange_mul_pos(r0, 0).ok, "ir_mul_nonpos");

    /* u64 span overflow guard */
    zc_rt_assert(zc_rt_irange_u64_span(0u, 8u).ok, "ir_u64_ok");
    zc_rt_assert(zc_rt_irange_in_bounds(zc_rt_irange_u64_span(0u, 8u), 8u), "ir_u64_bounds");
    zc_rt_assert(!zc_rt_irange_u64_span(8u, 8u).ok, "ir_u64_empty");
    zc_rt_assert(!zc_rt_irange_u64_span(0u, UINT64_MAX).ok, "ir_u64_too_big");

    /* General irange_mul (2D dynamic stride) & overflow safety */
    ZcRtIdxRange mr = zc_rt_irange_mul(zc_rt_irange_span(0, 7), zc_rt_irange_const(8));
    zc_rt_assert(mr.ok && mr.lo == 0 && mr.hi == 56, "ir_mul_2d");
    ZcRtIdxRange mneg = zc_rt_irange_mul(zc_rt_irange_span(-2, 3), zc_rt_irange_span(-4, 5));
    zc_rt_assert(mneg.ok && mneg.lo == -12 && mneg.hi == 15, "ir_mul_neg");
    zc_rt_assert(!zc_rt_irange_mul(rmax, zc_rt_irange_const(2)).ok, "ir_mul_ovf_hi");
    zc_rt_assert(!zc_rt_irange_mul(rmin, zc_rt_irange_const(-1)).ok, "ir_mul_ovf_min_neg1");
}

static void test_simd_and_wire_io(void) {
    /* 1. u8x16 operations + unaligned load/store + tbl (in-range & >=16 zeroing) */
    uint8_t buf_a[32];
    uint8_t buf_b[32];
    uint8_t out_b[32];
    for (unsigned i = 0u; i < 32u; ++i) {
        buf_a[i] = (uint8_t)(i * 11u + 3u);
        buf_b[i] = (uint8_t)(i * 7u + 1u);
        out_b[i] = 0u;
    }
    zc_u8x16 va = zc_rt_u8x16_load_u(buf_a + 1u);
    zc_u8x16 vb = zc_rt_u8x16_load_u(buf_b + 3u);
    zc_u8x16 vx = zc_rt_u8x16_xor(va, vb);
    zc_u8x16 vn = zc_rt_u8x16_and(va, zc_rt_u8x16_splat(0x0fu));
    zc_u8x16 vo = zc_rt_u8x16_or(vn, zc_rt_u8x16_shr4(va));
    zc_u8x16 vs = zc_rt_u8x16_add(vx, vo);
    zc_rt_u8x16_store_u(out_b + 2u, vs);
    for (unsigned k = 0u; k < 16u; ++k) {
        uint8_t a = buf_a[1u + k];
        uint8_t b = buf_b[3u + k];
        uint8_t exp = (uint8_t)((uint8_t)(a ^ b) + (uint8_t)((a & 0x0fu) | (a >> 4u)));
        zc_rt_assert(out_b[2u + k] == exp, "u8x16_arith");
    }

    /* u8x16_tbl exact cross-arch semantics (idx < 16 -> lut[idx], idx >= 16 -> 0) */
    uint8_t lut16[16];
    uint8_t idx16[16];
    uint8_t res16[16];
    for (unsigned k = 0u; k < 16u; ++k) {
        lut16[k] = (uint8_t)(0xA0u + k);
    }
    idx16[0] = 0u;   idx16[1] = 15u;  idx16[2] = 7u;   idx16[3] = 16u;
    idx16[4] = 17u;  idx16[5] = 127u; idx16[6] = 128u; idx16[7] = 255u;
    for (unsigned k = 8u; k < 16u; ++k) idx16[k] = (uint8_t)(15u - k);
    zc_u8x16 t_out = zc_rt_u8x16_tbl(zc_rt_u8x16_load_u(lut16), zc_rt_u8x16_load_u(idx16));
    zc_rt_u8x16_store_u(res16, t_out);
    for (unsigned k = 0u; k < 16u; ++k) {
        uint8_t exp = (idx16[k] < 16u) ? lut16[idx16[k]] : 0u;
        zc_rt_assert(res16[k] == exp, "u8x16_tbl");
    }

    /* 2. i32x4 operations (including wraparound-safe mul) */
    int32_t ia[4] = { 10, -20, 30, -40 };
    int32_t ib[4] = { 3, 5, -2, 4 };
    int32_t io[4] = { 0 };
    zc_i32x4 vi = zc_rt_i32x4_add(
        zc_rt_i32x4_mul(zc_rt_i32x4_load_u(ia), zc_rt_i32x4_load_u(ib)),
        zc_rt_i32x4_sub(zc_rt_i32x4_splat(100), zc_rt_i32x4_load_u(ib))
    );
    zc_rt_i32x4_store_u(io, vi);
    zc_rt_assert(io[0] == 127 && io[1] == -5 && io[2] == 42 && io[3] == -64, "i32x4_lanes");
    zc_rt_assert(zc_rt_i32x4_hsum(vi) == 100, "i32x4_hsum");

    /* 3. u32x4 operations */
    uint32_t ua[4] = { 0x11111111u, 0x22222222u, 0x33333333u, 0x44444444u };
    uint32_t ub[4] = { 1u, 2u, 3u, 4u };
    zc_u32x4 vu = zc_rt_u32x4_add(
        zc_rt_u32x4_and(zc_rt_u32x4_xor(zc_rt_u32x4_load_u(ua), zc_rt_u32x4_splat(0x0fu)), zc_rt_u32x4_splat(0xffu)),
        zc_rt_u32x4_load_u(ub)
    );
    uint32_t uo[4] = { 0 };
    zc_rt_u32x4_store_u(uo, vu);
    zc_rt_assert(uo[0] == 0x1fu && uo[1] == 0x2fu && uo[2] == 0x3fu && uo[3] == 0x4fu, "u32x4_lanes");
    zc_rt_assert(zc_rt_u32x4_hsum(vu) == (0x1fu + 0x2fu + 0x3fu + 0x4fu), "u32x4_hsum");

    /* 4. f32x4 operations including FMA & hsum */
    float fa[4] = { 1.5f, 2.5f, 3.5f, 4.5f };
    float fb[4] = { 2.0f, 4.0f, 2.0f, 4.0f };
    float fc[4] = { 0.5f, -0.5f, 1.0f, -1.0f };
    zc_f32x4 vf = zc_rt_f32x4_fma(zc_rt_f32x4_load_u(fa), zc_rt_f32x4_load_u(fb), zc_rt_f32x4_load_u(fc));
    vf = zc_rt_f32x4_sub(zc_rt_f32x4_add(vf, zc_rt_f32x4_splat(1.0f)), zc_rt_f32x4_mul(zc_rt_f32x4_splat(0.5f), zc_rt_f32x4_splat(2.0f)));
    float fo[4] = { 0 };
    zc_rt_f32x4_store_u(fo, vf);
    /* Expected: 1.5*2+0.5=3.5, 2.5*4-0.5=9.5, 3.5*2+1=8.0, 4.5*4-1=17.0 -> sum = 38.0 */
    zc_rt_assert(fo[0] == 3.5f && fo[1] == 9.5f && fo[2] == 8.0f && fo[3] == 17.0f, "f32x4_fma");
    zc_rt_assert(zc_rt_f32x4_hsum(vf) == 38.0f, "f32x4_hsum");

    /* 5. Wire I/O unaligned little-endian round-trip */
    uint8_t wire[32] = { 0 };
    zc_rt_write_u16_le_u(wire + 1u, 0xABCDu);
    zc_rt_write_u32_le_u(wire + 3u, 0x12345678u);
    zc_rt_write_i64_le_u(wire + 7u, INT64_C(-987654321012345));
    zc_rt_assert(wire[1] == 0xCDu && wire[2] == 0xABu, "wire_u16_le_bytes");
    zc_rt_assert(wire[3] == 0x78u && wire[6] == 0x12u, "wire_u32_le_bytes");
    zc_rt_assert(zc_rt_read_u16_le_u(wire + 1u) == 0xABCDu, "wire_u16_rt");
    zc_rt_assert(zc_rt_read_u32_le_u(wire + 3u) == 0x12345678u, "wire_u32_rt");
    zc_rt_assert(zc_rt_read_i64_le_u(wire + 7u) == INT64_C(-987654321012345), "wire_i64_rt");

    /* 6. Ring-buffer wrap-around multi-element read/write */
    uint8_t rbuf[32] = { 0 };
    ZcRtRingArray ring;
    zc_rt_ring_init(&ring, rbuf, 16u, 1u);
    for (uint8_t k = 0u; k < 12u; ++k) zc_rt_ring_push_back(&ring, &k);
    uint8_t dummy = 0u;
    for (unsigned k = 0u; k < 8u; ++k) zc_rt_ring_pop_front(&ring, &dummy);
    for (uint8_t k = 12u; k < 20u; ++k) zc_rt_ring_push_back(&ring, &k);
    /* Ring now has 12 bytes [8..19] wrapped across end of 16-byte backing buf */
    uint8_t slice_in[4] = { 0x44u, 0x33u, 0x22u, 0x11u };
    zc_rt_ring_write_elems(&ring, 6u, 4u, slice_in);
    uint8_t slice_out[4] = { 0 };
    zc_rt_ring_read_elems(&ring, 6u, 4u, slice_out);
    zc_rt_assert(zc_rt_read_u32_le_u(slice_out) == 0x11223344u, "ring_wrap_slice_rw");

    /* 7. Certified zcrudp_fec_ge.h & zc_zerocopy_validator_gen.h opaque C-FFI helpers */
    void *ge = zc_ffi_ge_open(4u);
    zc_rt_assert(ge != NULL, "ffi_ge_open");
    uint8_t ack_wire[8] = { 0x01u, 0x82u, 0x00u, 0x00u, 0x14u, 0x84u, 0x00u, 0x00u };
    int32_t cnt = zc_ffi_ge_ingest_ackvec_bytes(ge, ack_wire, 8);
    zc_rt_assert(cnt == 20004, "ffi_ge_ingest");
    zc_rt_assert(zc_ffi_ge_loss_ppm(ge) > 0u, "ffi_ge_loss_ppm");
    zc_ffi_ge_close(ge);
    uint8_t coeff = zc_ffi_cauchy_coeff(1u, 2u);
    zc_rt_assert(coeff != 0u, "ffi_cauchy_coeff");
    uint8_t lo_lut[16], hi_lut[16];
    zc_ffi_gf256_nibble_luts(coeff, lo_lut, hi_lut);
    zc_rt_assert(lo_lut[0] == 0u && lo_lut[1] == coeff, "ffi_nibble_luts");
    uint8_t bad_zcv[48] = { 0 };
    zc_rt_assert(zc_ffi_zcv_validate_bytes(bad_zcv, 48) == 4, "ffi_zcv_bad_magic");
}

static void test_alignment_32_lifo_and_bipolar(void) {
    /* LIFO: allocate u8 cap=1 and cap=132 (4 mod 8), then i64 and f32 */
    _Alignas(128) uint8_t rbuf[4096];
    ZcRegionStack rs;
    zc_rt_assert(zc_rstack_init(&rs, rbuf, (uint32_t)sizeof(rbuf)) == ZC_RD_OK, "align32_rs_init");
    uint32_t rid = 0u;
    zc_rt_assert(zc_rstack_push(&rs, 2048u, &rid) == ZC_RD_OK, "align32_rs_push");

    ZcRtLifoArray u1, u132, i64_a, f32_a;
    zc_rt_lifo_init(&u1, &rs, rid, 1u, (uint32_t)sizeof(uint8_t));
    zc_rt_lifo_init(&u132, &rs, rid, 132u, (uint32_t)sizeof(uint8_t));
    zc_rt_lifo_init(&i64_a, &rs, rid, 8u, (uint32_t)sizeof(int64_t));
    zc_rt_lifo_init(&f32_a, &rs, rid, 8u, (uint32_t)sizeof(float));

    uint8_t b = 42u;
    zc_rt_lifo_push(&u1, &b);
    for (uint32_t k = 0u; k < 132u; ++k) {
        uint8_t v = (uint8_t)(k & 0xffu);
        zc_rt_lifo_push(&u132, &v);
    }
    for (int64_t k = 1; k <= 8; ++k) {
        zc_rt_lifo_push(&i64_a, &k);
    }
    for (uint32_t k = 0u; k < 8u; ++k) {
        float fv = (float)(k + 1u);
        zc_rt_lifo_push(&f32_a, &fv);
    }

    void *p_u1   = zc_rt_lifo_raw_ptr(&u1);
    void *p_u132 = zc_rt_lifo_raw_ptr(&u132);
    void *p_i64  = zc_rt_lifo_raw_ptr(&i64_a);
    void *p_f32  = zc_rt_lifo_raw_ptr(&f32_a);
    zc_rt_assert(((uintptr_t)p_u1   & 31u) == 0u, "lifo u1 32B aligned");
    zc_rt_assert(((uintptr_t)p_u132 & 31u) == 0u, "lifo u132 32B aligned");
    zc_rt_assert(((uintptr_t)p_i64  & 31u) == 0u, "lifo i64 32B aligned");
    zc_rt_assert(((uintptr_t)p_f32  & 31u) == 0u, "lifo f32 32B aligned");
    zc_rt_assert(zc_ffi_sum_i64((const int64_t *)p_i64, 8) == 36, "lifo i64 ffi sum");

    zc_rt_lifo_seal(&f32_a, NULL);
    zc_rt_lifo_seal(&i64_a, NULL);
    zc_rt_lifo_seal(&u132, NULL);
    zc_rt_lifo_seal(&u1, NULL);
    zc_rt_assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK, "align32_rs_pop");

    /* Bipolar: left & right with cap=1, cap=132 u8 followed by i64 and f32 */
    _Alignas(128) uint8_t bbuf[4096];
    ZcBipolarStack bs;
    zc_rt_assert(zc_bip_init(&bs, bbuf, (uint32_t)sizeof(bbuf)) == ZC_B6_OK, "align32_bs_init");

    ZcRtBipolarArray bl1, bl132, bl64, blf;
    zc_rt_bip_init_left(&bl1,   &bs, 1u, 1u,   (uint32_t)sizeof(uint8_t), 1u, 10u);
    zc_rt_bip_init_left(&bl132, &bs, 2u, 132u, (uint32_t)sizeof(uint8_t), 2u, 9u);
    zc_rt_bip_init_left(&bl64,  &bs, 3u, 6u,   (uint32_t)sizeof(int64_t), 3u, 8u);
    zc_rt_bip_init_left(&blf,   &bs, 4u, 8u,   (uint32_t)sizeof(float),   4u, 7u);

    ZcRtBipolarArray br1, br132, br64, brf;
    zc_rt_bip_init_right(&br1,   &bs, 11u, 1u,   (uint32_t)sizeof(uint8_t), 1u, 12u);
    zc_rt_bip_init_right(&br132, &bs, 12u, 132u, (uint32_t)sizeof(uint8_t), 2u, 11u);
    zc_rt_bip_init_right(&br64,  &bs, 13u, 6u,   (uint32_t)sizeof(int64_t), 3u, 10u);
    zc_rt_bip_init_right(&brf,   &bs, 14u, 8u,   (uint32_t)sizeof(float),   4u, 9u);

    for (int64_t k = 1; k <= 6; ++k) {
        int64_t rv = k * 10;
        zc_rt_bip_push(&bl64, &k);
        zc_rt_bip_push(&br64, &rv);
    }

    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&bl1)   & 31u) == 0u, "bip left u1 32B");
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&bl132) & 31u) == 0u, "bip left u132 32B");
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&bl64)  & 31u) == 0u, "bip left i64 32B");
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&blf)   & 31u) == 0u, "bip left f32 32B");
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&br1)   & 31u) == 0u, "bip right u1 32B");
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&br132) & 31u) == 0u, "bip right u132 32B");
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&br64)  & 31u) == 0u, "bip right i64 32B");
    zc_rt_assert(((uintptr_t)zc_rt_bip_raw_ptr(&brf)   & 31u) == 0u, "bip right f32 32B");

    zc_rt_assert(zc_ffi_sum_i64((const int64_t *)zc_rt_bip_raw_ptr(&bl64), 6) == 21, "bip left ffi sum");
    zc_rt_assert(zc_ffi_sum_i64((const int64_t *)zc_rt_bip_raw_ptr(&br64), 6) == 210, "bip right ffi sum");

    zc_rt_bip_free_side(&blf);
    zc_rt_bip_free_side(&bl64);
    zc_rt_bip_free_side(&bl132);
    zc_rt_bip_free_side(&bl1);
    zc_rt_bip_free_side(&brf);
    zc_rt_bip_free_side(&br64);
    zc_rt_bip_free_side(&br132);
    zc_rt_bip_free_side(&br1);
}

static void test_simd256_and_wire_be(void) {
    /* 1. u8x32 arithmetic + tbl (broadcast 16B LUT) + tbl32 (per-128b-lane LUT) */
    uint8_t lut16[16];
    for (unsigned k = 0u; k < 16u; ++k) lut16[k] = (uint8_t)(0xA0u + k);
    uint8_t lut32[32];
    for (unsigned k = 0u; k < 16u; ++k) {
        lut32[k]       = (uint8_t)(0x10u + k);
        lut32[16u + k] = (uint8_t)(0x80u + k);
    }
    uint8_t idx_bytes[32];
    for (unsigned k = 0u; k < 32u; ++k) {
        idx_bytes[k] = (k == 3u || k == 19u) ? 20u : (uint8_t)((k * 5u + 1u) & 0x0Fu);
    }
    zc_u8x16 vlut16 = zc_rt_u8x16_load_u(lut16);
    zc_u8x32 vlut32 = zc_rt_u8x32_load_u(lut32);
    zc_u8x32 vidx   = zc_rt_u8x32_load_u(idx_bytes);
    zc_u8x32 vtbl   = zc_rt_u8x32_tbl(vlut16, vidx);
    zc_u8x32 vtbl32 = zc_rt_u8x32_tbl32(vlut32, vidx);

    uint8_t out_tbl[32], out_tbl32[32];
    zc_rt_u8x32_store_u(out_tbl, vtbl);
    zc_rt_u8x32_store_u(out_tbl32, vtbl32);
    for (unsigned k = 0u; k < 32u; ++k) {
        uint8_t exp1 = (idx_bytes[k] < 16u) ? lut16[idx_bytes[k]] : 0u;
        uint8_t exp2 = (idx_bytes[k] < 16u)
            ? ((k < 16u) ? lut32[idx_bytes[k]] : lut32[16u + idx_bytes[k]])
            : 0u;
        zc_rt_assert(out_tbl[k] == exp1, "u8x32_tbl parity");
        zc_rt_assert(out_tbl32[k] == exp2, "u8x32_tbl32 parity");
    }

    zc_u8x32 vsp = zc_rt_u8x32_splat(0x3Au);
    zc_u8x32 vsh = zc_rt_u8x32_shr4(vsp);
    zc_u8x32 vop = zc_rt_u8x32_xor(zc_rt_u8x32_add(vsh, zc_rt_u8x32_splat(1u)),
                                   zc_rt_u8x32_or(zc_rt_u8x32_and(vsp, zc_rt_u8x32_splat(0x0Fu)),
                                                  zc_rt_u8x32_splat(0x10u)));
    uint8_t out_u8[32];
    zc_rt_u8x32_store_u(out_u8, vop);
    for (unsigned k = 0u; k < 32u; ++k) {
        zc_rt_assert(out_u8[k] == (uint8_t)(((0x3Au >> 4u) + 1u) ^ ((0x3Au & 0x0Fu) | 0x10u)), "u8x32 ops");
    }

    /* 2. f32x8 */
    float fa[8] = {1.0f, 2.0f, 3.0f, 4.0f, 5.0f, 6.0f, 7.0f, 8.0f};
    float fb[8] = {2.0f, 2.0f, 2.0f, 2.0f, 3.0f, 3.0f, 3.0f, 3.0f};
    zc_f32x8 vfa = zc_rt_f32x8_load_u(fa);
    zc_f32x8 vfb = zc_rt_f32x8_load_u(fb);
    zc_f32x8 vfc = zc_rt_f32x8_fma(vfa, vfb, zc_rt_f32x8_splat(1.0f));
    float fsum = zc_rt_f32x8_hsum(vfc);
    /* (2+4+6+8) + (15+18+21+24) + 8*1 = 20 + 78 + 8 = 106.0f */
    zc_rt_assert(fsum == 106.0f, "f32x8_fma_hsum");
    float fdiff_sum = zc_rt_f32x8_hsum(zc_rt_f32x8_sub(zc_rt_f32x8_add(vfa, vfb), zc_rt_f32x8_mul(vfa, zc_rt_f32x8_splat(1.0f))));
    zc_rt_assert(fdiff_sum == 20.0f, "f32x8_add_sub_mul");

    /* 3. i32x8 */
    int32_t ia[8] = {-1, 2, -3, 4, -5, 6, -7, 8};
    int32_t ib[8] = {10, 10, 10, 10, 2, 2, 2, 2};
    zc_i32x8 via = zc_rt_i32x8_load_u(ia);
    zc_i32x8 vib = zc_rt_i32x8_load_u(ib);
    zc_i32x8 vic = zc_rt_i32x8_sub(zc_rt_i32x8_add(zc_rt_i32x8_mul(via, vib), zc_rt_i32x8_splat(1)), zc_rt_i32x8_splat(1));
    /* (-10+20-30+40) + (-10+12-14+16) = 20 + 4 = 24 */
    zc_rt_assert(zc_rt_i32x8_hsum(vic) == 24, "i32x8_ops_hsum");

    /* 4. u32x8 */
    uint32_t ua[8] = {1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u};
    zc_u32x8 vua = zc_rt_u32x8_load_u(ua);
    zc_u32x8 vub = zc_rt_u32x8_xor(
        zc_rt_u32x8_or(zc_rt_u32x8_and(vua, zc_rt_u32x8_splat(0xFu)), zc_rt_u32x8_splat(0x10u)),
        zc_rt_u32x8_add(zc_rt_u32x8_splat(0x10u), zc_rt_u32x8_splat(0u)));
    uint32_t uout[8];
    zc_rt_u32x8_store_u(uout, vub);
    for (unsigned k = 0u; k < 8u; ++k) {
        zc_rt_assert(uout[k] == ua[k], "u32x8_ops");
    }

    /* 5. Big-endian + u64_le wire I/O at unaligned offsets */
    uint8_t wbuf[64];
    memset(wbuf, 0, sizeof(wbuf));
    zc_rt_write_u16_be_u(wbuf + 1, 0x1234u);
    zc_rt_assert(wbuf[1] == 0x12u && wbuf[2] == 0x34u, "u16_be bytes");
    zc_rt_assert(zc_rt_read_u16_be_u(wbuf + 1) == 0x1234u, "u16_be roundtrip");

    zc_rt_write_u32_be_u(wbuf + 3, 0xDEADBEEFu);
    zc_rt_assert(wbuf[3] == 0xDEu && wbuf[4] == 0xADu && wbuf[5] == 0xBEu && wbuf[6] == 0xEFu, "u32_be bytes");
    zc_rt_assert(zc_rt_read_u32_be_u(wbuf + 3) == 0xDEADBEEFu, "u32_be roundtrip");

    zc_rt_write_u64_be_u(wbuf + 7, 0x0123456789ABCDEFULL);
    zc_rt_assert(wbuf[7] == 0x01u && wbuf[14] == 0xEFu, "u64_be bytes");
    zc_rt_assert(zc_rt_read_u64_be_u(wbuf + 7) == 0x0123456789ABCDEFULL, "u64_be roundtrip");

    int64_t neg_v = INT64_C(-1234567890123456789);
    zc_rt_write_i64_be_u(wbuf + 17, neg_v);
    zc_rt_assert(zc_rt_read_i64_be_u(wbuf + 17) == neg_v, "i64_be neg roundtrip");
    zc_rt_write_i64_be_u(wbuf + 25, INT64_MIN);
    zc_rt_assert(zc_rt_read_i64_be_u(wbuf + 25) == INT64_MIN, "i64_be INT64_MIN roundtrip");

    zc_rt_write_u64_le_u(wbuf + 35, 0xFEDCBA9876543210ULL);
    zc_rt_assert(wbuf[35] == 0x10u && wbuf[42] == 0xFEu, "u64_le bytes");
    zc_rt_assert(zc_rt_read_u64_le_u(wbuf + 35) == 0xFEDCBA9876543210ULL, "u64_le roundtrip");
}

static void test_std_arena_shim(void) {
    int32_t err = 0;

    /* 1. Reject 0-byte reservation */
    void *bad_a = zc_std_arena_reserve(0u, &err);
    zc_rt_assert(bad_a == NULL && err == -22, "arena_reserve_zero_inval");
    zc_rt_assert(!zc_std_arena_is_valid(NULL), "arena_null_invalid");
    zc_rt_assert(zc_std_arena_seal(NULL) == -9, "arena_seal_null_ebadf");

    /* 2. Reserve -> carve_offset -> carve_ptr -> seal -> reject -> release */
    void *a = zc_std_arena_reserve(65536u, &err);
    zc_rt_assert(a != NULL && err == 0, "arena_reserve_64k");
    zc_rt_assert(zc_std_arena_is_valid(a), "arena_is_valid");
    zc_rt_assert(!zc_std_arena_is_sealed(a), "arena_unsealed");
    zc_rt_assert(zc_std_arena_used(a) == 0u, "arena_used_0");
    uint64_t cap = zc_std_arena_remaining(a);
    zc_rt_assert(cap >= 65536u, "arena_cap_ge_64k");

    int64_t off0 = zc_std_arena_carve_offset(a, 100u, 0u, &err);
    zc_rt_assert(off0 == 0 && err == 0, "arena_carve_off0");
    zc_rt_assert(zc_std_arena_used(a) == 100u, "arena_used_100");
    zc_rt_assert(zc_std_arena_remaining(a) == cap - 100u, "arena_rem_after_off0");

    /* Next carve promotes alignment to >= 128B (256B requested) */
    uint8_t *p1 = zc_std_arena_carve_ptr(a, 512u, 256u, &err);
    zc_rt_assert(p1 != NULL && err == 0, "arena_carve_ptr_256");
    zc_rt_assert(((uintptr_t)p1 & 255u) == 0u, "arena_carve_ptr_aligned_256");
    for (uint32_t i = 0u; i < 512u; ++i) {
        zc_rt_assert(p1[i] == 0u, "arena_zero_filled");
        p1[i] = (uint8_t)(i & 0xFFu);
    }
    zc_rt_assert(p1[255] == 255u, "arena_ptr_writable");

    /* Non-power-of-two align rejected */
    int64_t bad_off = zc_std_arena_carve_offset(a, 64u, 3u, &err);
    zc_rt_assert(bad_off < 0 && err == -22, "arena_bad_align_inval");
    uint8_t *bad_p = zc_std_arena_carve_ptr(a, 64u, 3u, &err);
    zc_rt_assert(bad_p == NULL && err == -22, "arena_ptr_bad_align_inval");

    /* OOM carve rejected cleanly */
    uint64_t rem = zc_std_arena_remaining(a);
    bad_off = zc_std_arena_carve_offset(a, rem + 1u, 128u, &err);
    zc_rt_assert(bad_off < 0 && err == -12, "arena_oom_enomem");

    /* Seal freezes all further carves */
    zc_rt_assert(zc_std_arena_seal(a) == 0, "arena_seal_ok");
    zc_rt_assert(zc_std_arena_is_sealed(a), "arena_is_sealed_true");
    bad_off = zc_std_arena_carve_offset(a, 16u, 128u, &err);
    zc_rt_assert(bad_off < 0 && err == -1, "arena_sealed_carve_off_eperm");
    bad_p = zc_std_arena_carve_ptr(a, 16u, 128u, &err);
    zc_rt_assert(bad_p == NULL && err == -1, "arena_sealed_carve_ptr_eperm");

    /* Release invalidates handle and is idempotent */
    zc_std_arena_release(a);
    zc_rt_assert(!zc_std_arena_is_valid(a), "arena_invalid_after_release");
    zc_std_arena_release(a);

    /* 3. Static ZC_STD_MAX_BOOT_ARENAS-slot pool exhaustion & clean reclamation */
    void *pool[ZC_STD_MAX_BOOT_ARENAS];
    for (unsigned i = 0u; i < ZC_STD_MAX_BOOT_ARENAS; ++i) {
        pool[i] = zc_std_arena_reserve(4096u, &err);
        zc_rt_assert(pool[i] != NULL && err == 0, "arena_pool_fill");
    }
    void *overflow_a = zc_std_arena_reserve(4096u, &err);
    zc_rt_assert(overflow_a == NULL && err == -24, "arena_pool_exhausted");
    for (unsigned i = 0u; i < ZC_STD_MAX_BOOT_ARENAS; ++i) {
        zc_std_arena_release(pool[i]);
    }
    void *reused_a = zc_std_arena_reserve(4096u, &err);
    zc_rt_assert(reused_a != NULL && err == 0, "arena_pool_reclaimed");
    zc_std_arena_release(reused_a);
}

static void test_std_io_uring_shim(void) {
    int32_t err = 0;

    /* 1. Invalid args & handle checks */
    void *bad_u = zc_std_uring_open(0u, false, &err);
    zc_rt_assert(bad_u == NULL && err == -22, "uring_open_zero_inval");
    zc_rt_assert(!zc_std_uring_is_valid(NULL), "uring_null_invalid");
    zc_rt_assert(!zc_std_uring_is_native(NULL), "uring_null_not_native");
    zc_rt_assert(!zc_std_uring_is_sqpoll(NULL), "uring_null_not_sqpoll");
    zc_rt_assert(zc_std_uring_in_flight(NULL) == 0u, "uring_null_inflight_0");
    zc_rt_assert(zc_std_uring_close(NULL) == -9, "uring_close_null_ebadf");

    /* 2. Open ring + loopback UDP sockets & verify batch TX/RX */
    void *u = zc_std_uring_open(64u, false, &err);
    zc_rt_assert(u != NULL && err == 0, "uring_open_64");
    zc_rt_assert(zc_std_uring_is_valid(u), "uring_is_valid");
    zc_rt_assert(zc_std_uring_in_flight(u) == 0u, "uring_inflight_0");
    (void)zc_std_uring_is_native(u);
    (void)zc_std_uring_is_sqpoll(u);

    void *tx_sock = zc_std_udp_bind_loopback(0u, &err);
    zc_rt_assert(tx_sock != NULL && zc_std_udp_is_valid(tx_sock), "uring_tx_sock");
    void *rx_sock = zc_std_udp_bind_loopback(0u, &err);
    zc_rt_assert(rx_sock != NULL && zc_std_udp_is_valid(rx_sock), "uring_rx_sock");
    uint16_t rx_port = zc_std_udp_local_port(rx_sock);
    zc_rt_assert(rx_port > 0u, "uring_rx_port");
    zc_rt_assert(zc_std_udp_set_recv_timeout_ms(rx_sock, 100u) == 0, "uring_rx_timeout");

    /* Overflow-safe & bounds checks */
    uint8_t tiny[16] = { 0 };
    zc_rt_assert(zc_std_uring_send_batch_loopback(u, tx_sock, 0u, tiny, 16, 16u, 1u) == -22,
                 "uring_send_port0_inval");
    zc_rt_assert(zc_std_uring_send_batch_loopback(u, tx_sock, rx_port, tiny, 15, 16u, 1u) == -22,
                 "uring_send_short_buf_inval");
    zc_rt_assert(zc_std_uring_send_batch_loopback(u, tx_sock, rx_port, tiny, 16, 1000u, UINT32_MAX) == -22,
                 "uring_send_mul_overflow_inval");
    zc_rt_assert(zc_std_uring_recv_batch(u, rx_sock, tiny, 15, 16u, 1u) == -22,
                 "uring_recv_short_buf_inval");
    zc_rt_assert(zc_std_uring_recv_batch(u, rx_sock, tiny, 16, 1000u, UINT32_MAX) == -22,
                 "uring_recv_mul_overflow_inval");
    zc_rt_assert(zc_std_uring_send_batch_loopback(u, tx_sock, rx_port, tiny, 16, 16u, 0u) == 0,
                 "uring_send_zero_count");
    zc_rt_assert(zc_std_uring_recv_batch(u, rx_sock, tiny, 16, 16u, 0u) == 0,
                 "uring_recv_zero_count");

    /* Send 16 packets of 64 bytes each and receive them cleanly */
    enum { N_PKTS = 16, PKT_SZ = 64 };
    uint8_t tx_buf[N_PKTS * PKT_SZ];
    uint8_t rx_buf[N_PKTS * PKT_SZ];
    memset(rx_buf, 0, sizeof(rx_buf));
    for (uint32_t i = 0u; i < N_PKTS; ++i) {
        for (uint32_t j = 0u; j < PKT_SZ; ++j) {
            tx_buf[i * PKT_SZ + j] = (uint8_t)(((i * 37u) + j * 3u + 11u) & 0xFFu);
        }
    }

    int64_t sent = zc_std_uring_send_batch_loopback(
        u, tx_sock, rx_port, tx_buf, (int64_t)sizeof(tx_buf), PKT_SZ, N_PKTS
    );
    zc_rt_assert(sent == N_PKTS, "uring_send_16_pkts");
    zc_rt_assert(zc_std_uring_in_flight(u) == 0u, "uring_inflight_0_after_tx");

    uint32_t total_got = 0u;
    for (unsigned attempt = 0u; attempt < 10000u && total_got < N_PKTS; ++attempt) {
        int64_t got = zc_std_uring_recv_batch(
            u,
            rx_sock,
            rx_buf + (size_t)total_got * PKT_SZ,
            (int64_t)((N_PKTS - total_got) * PKT_SZ),
            PKT_SZ,
            N_PKTS - total_got
        );
        zc_rt_assert(got >= 0, "uring_recv_no_err");
        total_got += (uint32_t)got;
#if !defined(_WIN32)
        if (got == 0 && total_got < N_PKTS) {
            sched_yield();
        }
#endif
    }
    zc_rt_assert(total_got == N_PKTS, "uring_recv_all_16_pkts");
    zc_rt_assert(memcmp(tx_buf, rx_buf, sizeof(tx_buf)) == 0, "uring_payload_exact_match");
    zc_rt_assert(zc_std_uring_in_flight(u) == 0u, "uring_inflight_0_after_rx");

    zc_std_udp_close(tx_sock);
    zc_std_udp_close(rx_sock);

    /* Close & double-close safety */
    zc_rt_assert(zc_std_uring_close(u) == 0, "uring_close_ok");
    zc_rt_assert(!zc_std_uring_is_valid(u), "uring_invalid_after_close");
    zc_rt_assert(zc_std_uring_close(u) == -9, "uring_double_close_ebadf");

    /* 3. Static ZC_STD_MAX_URINGS-slot pool exhaustion & clean reclamation */
    void *upool[ZC_STD_MAX_URINGS];
    for (unsigned i = 0u; i < ZC_STD_MAX_URINGS; ++i) {
        upool[i] = zc_std_uring_open(32u, false, &err);
        zc_rt_assert(upool[i] != NULL && err == 0, "uring_pool_fill");
    }
    void *uover = zc_std_uring_open(32u, false, &err);
    zc_rt_assert(uover == NULL && err == -24, "uring_pool_exhausted");
    for (unsigned i = 0u; i < ZC_STD_MAX_URINGS; ++i) {
        zc_rt_assert(zc_std_uring_close(upool[i]) == 0, "uring_pool_close");
    }
    void *ureused = zc_std_uring_open(32u, false, &err);
    zc_rt_assert(ureused != NULL && err == 0, "uring_pool_reclaimed");
    zc_rt_assert(zc_std_uring_close(ureused) == 0, "uring_pool_reclaimed_close");
}

static void test_std_dataplane_shim(void) {
#if defined(__STDC_NO_ATOMICS__)
    int32_t err = 0;
    zc_rt_assert(zc_std_umem_open(64u, 2048u, true, &err) == NULL && err == -38, "umem_no_atomics_enosys");
    zc_rt_assert(zc_std_af_xdp_probe_errno() == -38, "af_xdp_no_atomics_enosys");
#else
    int32_t err = 0;

    /* 1. Invalid args & handle checks */
    zc_rt_assert(zc_std_umem_open(63u, 2048u, true, &err) == NULL && err < 0, "umem_bad_frames");
    zc_rt_assert(zc_std_umem_open(64u, 1500u, false, &err) == NULL && err < 0, "umem_bad_fsize");
    zc_rt_assert(!zc_std_umem_is_valid(NULL), "umem_null_invalid");
    zc_rt_assert(zc_std_umem_frame_stride(NULL) == 0u, "umem_null_stride_0");
    zc_rt_assert(zc_std_umem_in_flight(NULL) == 0u, "umem_null_inflight_0");
    zc_rt_assert(zc_std_umem_hot_syscalls(NULL) == 0u, "umem_null_syscalls_0");
    zc_rt_assert(zc_std_umem_close(NULL) == -9, "umem_close_null_ebadf");

    /* 2. Open coprime UMEM channel & verify Brique 8 stride > 2048 */
    void *ch = zc_std_umem_open(64u, 2048u, true, &err);
    zc_rt_assert(ch != NULL && err == 0, "umem_open_coprime");
    zc_rt_assert(zc_std_umem_is_valid(ch), "umem_is_valid");
    uint32_t stride = zc_std_umem_frame_stride(ch);
    zc_rt_assert(stride > 2048u && (stride % 64u) == 0u, "umem_coprime_stride_gt_2048");
    zc_rt_assert(zc_std_umem_in_flight(ch) == 0u, "umem_inflight_0");
    zc_rt_assert(zc_std_umem_hot_syscalls(ch) == 0u, "umem_hot_syscalls_0");

    /* Overflow-safe bounds checks */
    uint8_t tiny[16] = { 0 };
    zc_rt_assert(zc_std_umem_send_batch(ch, tiny, 15, 16u, 1u) == -22, "umem_send_short");
    zc_rt_assert(zc_std_umem_send_batch(ch, tiny, 16, 1000u, UINT32_MAX) == -22, "umem_send_ovf");
    zc_rt_assert(zc_std_umem_recv_batch(ch, tiny, 15, 16u, 1u) == -22, "umem_recv_short");
    zc_rt_assert(zc_std_umem_recv_batch(ch, tiny, 16, 1000u, UINT32_MAX) == -22, "umem_recv_ovf");
    zc_rt_assert(zc_std_umem_send_batch(ch, tiny, 16, 16u, 0u) == 0, "umem_send_zero");
    zc_rt_assert(zc_std_umem_recv_batch(ch, tiny, 16, 16u, 0u) == 0, "umem_recv_zero");

    /* Send 8 packets, verify -EBUSY close guard while in flight, then recv & close */
    enum { N_PKTS = 8, PKT_SZ = 64 };
    uint8_t tx_buf[N_PKTS * PKT_SZ];
    uint8_t rx_buf[N_PKTS * PKT_SZ];
    memset(rx_buf, 0, sizeof(rx_buf));
    for (uint32_t i = 0u; i < N_PKTS * PKT_SZ; ++i) {
        tx_buf[i] = (uint8_t)((i * 29u + 7u) & 0xFFu);
    }

    zc_rt_assert(zc_std_umem_send_batch(ch, tx_buf, (int64_t)sizeof(tx_buf), PKT_SZ, N_PKTS) == N_PKTS,
                 "umem_send_8");
    zc_rt_assert(zc_std_umem_in_flight(ch) == N_PKTS, "umem_inflight_8");
    zc_rt_assert(zc_std_umem_close(ch) == -16, "umem_close_ebusy_while_inflight");
    zc_rt_assert(zc_std_umem_is_valid(ch), "umem_still_valid_after_ebusy");

    zc_rt_assert(zc_std_umem_recv_batch(ch, rx_buf, (int64_t)sizeof(rx_buf), PKT_SZ, N_PKTS) == N_PKTS,
                 "umem_recv_8");
    zc_rt_assert(memcmp(tx_buf, rx_buf, sizeof(tx_buf)) == 0, "umem_payload_exact");
    zc_rt_assert(zc_std_umem_in_flight(ch) == 0u, "umem_inflight_0_after_recv");
    zc_rt_assert(zc_std_umem_hot_syscalls(ch) == 0u, "umem_0_hot_syscalls");

    /* Close & double-close safety */
    zc_rt_assert(zc_std_umem_close(ch) == 0, "umem_close_ok");
    zc_rt_assert(!zc_std_umem_is_valid(ch), "umem_invalid_after_close");
    zc_rt_assert(zc_std_umem_close(ch) == -9, "umem_double_close_ebadf");

    /* 3. Static ZC_STD_MAX_UMEMS-slot pool exhaustion & clean reclamation */
    void *upool[ZC_STD_MAX_UMEMS];
    for (unsigned i = 0u; i < ZC_STD_MAX_UMEMS; ++i) {
        upool[i] = zc_std_umem_open(16u, 512u, false, &err);
        zc_rt_assert(upool[i] != NULL && err == 0, "umem_pool_fill");
        zc_rt_assert(zc_std_umem_frame_stride(upool[i]) == 512u, "umem_pow2_stride_512");
    }
    zc_rt_assert(zc_std_umem_open(16u, 512u, false, &err) == NULL && err == -24, "umem_pool_exhausted");
    for (unsigned i = 0u; i < ZC_STD_MAX_UMEMS; ++i) {
        zc_rt_assert(zc_std_umem_close(upool[i]) == 0, "umem_pool_close");
    }
    void *ureused = zc_std_umem_open(16u, 512u, true, &err);
    zc_rt_assert(ureused != NULL && err == 0, "umem_pool_reclaimed");
    zc_rt_assert(zc_std_umem_close(ureused) == 0, "umem_pool_reclaimed_close");

    /* 4. AF_XDP probe & core pin helpers (best-effort) */
    int32_t xdp_rc = zc_std_af_xdp_probe_errno();
    zc_rt_assert(xdp_rc <= 0, "af_xdp_probe_nonpos");
    int32_t pin_rc = zc_std_pin_core(0u);
    zc_rt_assert(pin_rc <= 0, "pin_core_nonpos");
#endif
}

static void test_std_mmap_shim(void) {
#if defined(__STDC_NO_ATOMICS__)
    int32_t err = 0;
    const uint8_t p[] = "x";
    zc_rt_assert(zc_std_mmap_open_ro(p, 1, &err) == NULL && err == -38, "mmap_no_atomics_enosys");
#else
    int32_t err = 0;
    char path[128];
#if defined(_WIN32)
    int plen = snprintf(path, sizeof(path), "zc_rt_mmap_shim_test.bin");
#else
    int plen = snprintf(path, sizeof(path), "/tmp/zc_rt_mmap_shim_%ld.bin", (long)getpid());
#endif
    zc_rt_assert(plen > 0 && (size_t)plen < sizeof(path), "mmap_path_fmt");

    /* 1. Reject invalid paths (empty, too long, embedded NUL) */
    zc_rt_assert(zc_std_mmap_open_ro(NULL, 4, &err) == NULL && err == -22, "mmap_null_path");
    zc_rt_assert(zc_std_mmap_open_ro((const uint8_t *)path, 0, &err) == NULL && err == -22, "mmap_empty_path");
    zc_rt_assert(zc_std_mmap_open_ro((const uint8_t *)path, 1024, &err) == NULL && err == -22, "mmap_long_path");
    uint8_t nul_path[8] = { 'a', 'b', '\0', 'c', 'd', 0, 0, 0 };
    zc_rt_assert(zc_std_mmap_open_rw(nul_path, 5, 4096u, &err) == NULL && err == -22, "mmap_embedded_nul");
    zc_rt_assert(zc_std_mmap_open_rw((const uint8_t *)path, plen, 0u, &err) == NULL && err == -22, "mmap_zero_sz");
    zc_rt_assert(!zc_std_mmap_is_valid(NULL), "mmap_null_invalid");
    zc_rt_assert(zc_std_mmap_len(NULL) == 0u, "mmap_null_len_0");
    zc_rt_assert(zc_std_mmap_sync(NULL) == -9, "mmap_null_sync_ebadf");

    /* 2. Open RW, write, sync, close */
    void *rw = zc_std_mmap_open_rw((const uint8_t *)path, plen, 4096u, &err);
    zc_rt_assert(rw != NULL && err == 0, "mmap_open_rw");
    zc_rt_assert(zc_std_mmap_is_valid(rw), "mmap_rw_valid");
    zc_rt_assert(zc_std_mmap_len(rw) == 4096u, "mmap_rw_len_4096");

    uint8_t wbuf[64];
    for (unsigned i = 0u; i < 64u; ++i) {
        wbuf[i] = (uint8_t)(0xA0u ^ (uint8_t)i);
    }
    zc_rt_assert(zc_std_mmap_write(rw, 128u, wbuf, 64) == 64, "mmap_write_64");
    zc_rt_assert(zc_std_mmap_write(rw, 4090u, wbuf, 64) < 0, "mmap_write_oob");
    zc_rt_assert(zc_std_mmap_sync(rw) == 0, "mmap_sync_ok");
    zc_std_mmap_close(rw);
    zc_rt_assert(!zc_std_mmap_is_valid(rw), "mmap_rw_closed");
    zc_std_mmap_close(rw); /* Idempotent */

    /* 3. Re-open RO, read back byte-exact, reject write on RO */
    void *ro = zc_std_mmap_open_ro((const uint8_t *)path, plen, &err);
    zc_rt_assert(ro != NULL && err == 0, "mmap_open_ro");
    zc_rt_assert(zc_std_mmap_is_valid(ro), "mmap_ro_valid");
    zc_rt_assert(zc_std_mmap_len(ro) == 4096u, "mmap_ro_len_4096");

    uint8_t rbuf[64];
    memset(rbuf, 0, sizeof(rbuf));
    zc_rt_assert(zc_std_mmap_read(ro, 128u, rbuf, 64) == 64, "mmap_read_64");
    zc_rt_assert(memcmp(rbuf, wbuf, 64u) == 0, "mmap_ro_exact");
    zc_rt_assert(zc_std_mmap_read(ro, 4090u, rbuf, 64) < 0, "mmap_read_oob");
    zc_rt_assert(zc_std_mmap_write(ro, 0u, wbuf, 8) < 0, "mmap_ro_write_rejected");
    zc_std_mmap_close(ro);

    /* 4. Static ZC_STD_MAX_MMAPS-slot pool exhaustion & clean reclamation */
    void *mpool[ZC_STD_MAX_MMAPS];
    for (unsigned i = 0u; i < ZC_STD_MAX_MMAPS; ++i) {
        mpool[i] = zc_std_mmap_open_ro((const uint8_t *)path, plen, &err);
        zc_rt_assert(mpool[i] != NULL && err == 0, "mmap_pool_fill");
    }
    zc_rt_assert(zc_std_mmap_open_ro((const uint8_t *)path, plen, &err) == NULL && err == -24,
                 "mmap_pool_exhausted");
    for (unsigned i = 0u; i < ZC_STD_MAX_MMAPS; ++i) {
        zc_std_mmap_close(mpool[i]);
    }
    void *mreused = zc_std_mmap_open_ro((const uint8_t *)path, plen, &err);
    zc_rt_assert(mreused != NULL && err == 0, "mmap_pool_reclaimed");
    zc_std_mmap_close(mreused);

    (void)remove(path);
#endif
}

static void test_std_vmem_shim(void) {
    int32_t err = 0;

    /* 1. VmemVec: invalid args, virtual address stability, decommit + re-push, pool exhaustion */
    zc_rt_assert(zc_std_vvec_open(0u, 0u, &err) == NULL && err == -22, "vvec_open_zero");
    zc_rt_assert(!zc_std_vvec_is_valid(NULL), "vvec_null_invalid");
    zc_rt_assert(zc_std_vvec_len_u64(NULL) == 0u, "vvec_null_len");
    zc_rt_assert(zc_std_vvec_base_addr(NULL) == 0u, "vvec_null_base");
    zc_rt_assert(zc_std_vvec_committed(NULL) == 0u, "vvec_null_committed");
    zc_rt_assert(zc_std_vvec_push_u64(NULL, 1u) == -9, "vvec_null_push");
    zc_rt_assert(zc_std_vvec_decommit(NULL, 0u) == -9, "vvec_null_decommit");

    void *v = zc_std_vvec_open((uint64_t)16u * 1024u * 1024u, 65536u, &err);
    zc_rt_assert(v != NULL && err == 0 && zc_std_vvec_is_valid(v), "vvec_open_ok");
    uint64_t base0 = zc_std_vvec_base_addr(v);
    zc_rt_assert(base0 != 0u && zc_std_vvec_committed(v) == 0u, "vvec_base_nonzero_commit0");

    for (uint64_t i = 0u; i < 20000u; ++i) {
        zc_rt_assert(zc_std_vvec_push_u64(v, i * UINT64_C(13) + UINT64_C(7)) == 0, "vvec_push");
    }
    zc_rt_assert(zc_std_vvec_len_u64(v) == 20000u, "vvec_len_20000");
    zc_rt_assert(zc_std_vvec_base_addr(v) == base0, "vvec_base_stable");
    uint64_t comm_before = zc_std_vvec_committed(v);
    zc_rt_assert(comm_before >= 20000u * 8u, "vvec_committed_ge_160k");
    zc_rt_assert(zc_std_vvec_get_u64(v, 19999u, &err) == 19999u * UINT64_C(13) + UINT64_C(7) && err == 0,
                 "vvec_get_last");
    zc_rt_assert(zc_std_vvec_get_u64(v, 20000u, &err) == 0u && err == -34, "vvec_get_oob");

    /* Decommit to 8 KiB (1024 u64s), verify prefix intact & re-push works at same base_addr */
    zc_rt_assert(zc_std_vvec_decommit(v, 8192u) == 0, "vvec_decommit_8k");
    zc_rt_assert(zc_std_vvec_base_addr(v) == base0, "vvec_base_stable_after_decommit");
    zc_rt_assert(zc_std_vvec_committed(v) < comm_before, "vvec_committed_shrunk");
    zc_rt_assert(zc_std_vvec_len_u64(v) == 1024u, "vvec_len_clamped_1024");
    zc_rt_assert(zc_std_vvec_get_u64(v, 1023u, &err) == 1023u * UINT64_C(13) + UINT64_C(7) && err == 0,
                 "vvec_prefix_intact");
    zc_rt_assert(zc_std_vvec_push_u64(v, UINT64_C(0xDEADBEEFCAFEBABE)) == 0, "vvec_repush");
    zc_rt_assert(zc_std_vvec_len_u64(v) == 1025u, "vvec_len_1025");
    zc_rt_assert(zc_std_vvec_get_u64(v, 1024u, &err) == UINT64_C(0xDEADBEEFCAFEBABE) && err == 0,
                 "vvec_repush_val");
    zc_std_vvec_close(v);
    zc_rt_assert(!zc_std_vvec_is_valid(v), "vvec_closed");
    zc_std_vvec_close(v);

    /* Pool exhaustion check on VmemVec */
    void *vpool[ZC_STD_MAX_VMEM_SLOTS];
    for (unsigned i = 0u; i < ZC_STD_MAX_VMEM_SLOTS; ++i) {
        vpool[i] = zc_std_vvec_open(65536u, 0u, &err);
        zc_rt_assert(vpool[i] != NULL && err == 0, "vvec_pool_fill");
    }
    zc_rt_assert(zc_std_vvec_open(65536u, 0u, &err) == NULL && err == -24, "vvec_pool_full");
    for (unsigned i = 0u; i < ZC_STD_MAX_VMEM_SLOTS; ++i) {
        zc_std_vvec_close(vpool[i]);
    }

    /* 2. FlatTape: nested containers, O(1) skip_subtree, popcount prefix rank */
    zc_rt_assert(zc_std_tape_open(0u, 4096u, &err) == NULL && err == -22, "tape_open_zero");
    zc_rt_assert(!zc_std_tape_is_valid(NULL), "tape_null_invalid");
    void *t = zc_std_tape_open(1024u, 4096u, &err);
    zc_rt_assert(t != NULL && err == 0 && zc_std_tape_is_valid(t), "tape_open_ok");
    uint64_t root = zc_std_tape_begin_container(t, 1u, &err);
    zc_rt_assert(root == 0u && err == 0, "tape_root_open");
    uint64_t arr = zc_std_tape_begin_container(t, 3u, &err);
    zc_rt_assert(arr == 1u && err == 0, "tape_arr_open");
    zc_rt_assert(zc_std_tape_push_i64(t, 10, &err) == 2u && err == 0, "tape_push_10");
    zc_rt_assert(zc_std_tape_push_i64(t, 20, &err) == 3u && err == 0, "tape_push_20");
    zc_rt_assert(zc_std_tape_end_container(t, arr) == 0, "tape_arr_close");
    zc_rt_assert(zc_std_tape_push_i64(t, 99, &err) == 5u && err == 0, "tape_push_99");
    zc_rt_assert(zc_std_tape_end_container(t, root) == 0, "tape_root_close");
    zc_rt_assert(zc_std_tape_len(t) == 7u, "tape_len_7");
    zc_rt_assert(zc_std_tape_skip_subtree(t, arr) == 5u, "tape_skip_arr");
    zc_rt_assert(zc_std_tape_skip_subtree(t, root) == 7u, "tape_skip_root");
    zc_rt_assert(zc_std_tape_count_containers_prefix(t, 7u) == 2u, "tape_rank_2");
    zc_rt_assert(zc_std_tape_count_containers_prefix(t, 1u) == 1u, "tape_rank_1");
    zc_std_tape_close(t);
    zc_rt_assert(!zc_std_tape_is_valid(t), "tape_closed");

    /* 3. SwissMap: put/get/del/re-put across rehash */
    zc_rt_assert(!zc_std_smap_is_valid(NULL), "smap_null_invalid");
    void *m = zc_std_smap_open(32u, &err);
    zc_rt_assert(m != NULL && err == 0 && zc_std_smap_is_valid(m), "smap_open_ok");
    for (uint64_t k = 0u; k < 500u; ++k) {
        zc_rt_assert(zc_std_smap_put(m, k * UINT64_C(3) + UINT64_C(1), k * UINT64_C(100)) == 0,
                     "smap_put");
    }
    zc_rt_assert(zc_std_smap_len(m) == 500u, "smap_len_500");
    bool found = false;
    uint64_t got_v = zc_std_smap_get(m, 42u * UINT64_C(3) + UINT64_C(1), &found);
    zc_rt_assert(found && got_v == 4200u, "smap_get_42");
    zc_rt_assert(zc_std_smap_del(m, 42u * UINT64_C(3) + UINT64_C(1)), "smap_del_42");
    zc_rt_assert(!zc_std_smap_del(m, 42u * UINT64_C(3) + UINT64_C(1)), "smap_del_42_again");
    (void)zc_std_smap_get(m, 42u * UINT64_C(3) + UINT64_C(1), &found);
    zc_rt_assert(!found && zc_std_smap_len(m) == 499u, "smap_missing_42");
    zc_rt_assert(zc_std_smap_put(m, 42u * UINT64_C(3) + UINT64_C(1), UINT64_C(9999)) == 0,
                 "smap_reput_42");
    got_v = zc_std_smap_get(m, 42u * UINT64_C(3) + UINT64_C(1), &found);
    zc_rt_assert(found && got_v == UINT64_C(9999) && zc_std_smap_len(m) == 500u, "smap_reget_42");
    zc_std_smap_close(m);
    zc_rt_assert(!zc_std_smap_is_valid(m), "smap_closed");

    /* 4. CsrGraph: 6-vertex weighted directed graph + tropical (min, +) SSSP */
    zc_rt_assert(zc_std_csr_open(0u, 8u, &err) == NULL && err == -22, "csr_open_zero");
    zc_rt_assert(!zc_std_csr_is_valid(NULL), "csr_null_invalid");
    void *g = zc_std_csr_open(16u, 32u, &err);
    zc_rt_assert(g != NULL && err == 0 && zc_std_csr_is_valid(g), "csr_open_ok");
    /* 0->1(4), 0->2(2), 1->3(5), 2->1(1), 2->3(8), 2->4(10), 3->4(2), 3->5(6), 4->5(3) */
    const uint32_t row_off[7] = { 0u, 2u, 3u, 6u, 8u, 9u, 9u };
    const uint32_t col_tgt[9] = { 1u, 2u, 3u, 1u, 3u, 4u, 4u, 5u, 5u };
    const uint64_t weights[9] = { 4u, 2u, 5u, 1u, 8u, 10u, 2u, 6u, 3u };
    zc_rt_assert(zc_std_csr_build(g, 6u, row_off, 7, col_tgt, 9, weights, 9) == 0, "csr_build_ok");
    uint64_t dist[6] = { 0u, 0u, 0u, 0u, 0u, 0u };
    zc_rt_assert(zc_std_csr_tropical_sssp(g, 0u, dist, 6) == 0, "csr_sssp_ok");
    /* Expected: d[0]=0, d[1]=3 (0->2->1), d[2]=2, d[3]=8 (0->2->1->3), d[4]=10 (..->3->4), d[5]=13 (..->4->5) */
    zc_rt_assert(dist[0] == 0u && dist[1] == 3u && dist[2] == 2u &&
                 dist[3] == 8u && dist[4] == 10u && dist[5] == 13u,
                 "csr_sssp_exact");
    zc_rt_assert(zc_std_csr_tropical_sssp(g, 6u, dist, 6) == -34, "csr_sssp_bad_src");
    zc_std_csr_close(g);
    zc_rt_assert(!zc_std_csr_is_valid(g), "csr_closed");
}

static void test_std_nvme_shim(void) {
    int32_t err = 0;

    /* 1. Invalid args, NULL handle checks, Little's Law & GPU 32-bank SRAM helpers */
    zc_rt_assert(zc_std_nvme_open_ring(0u, 65536u, &err) == NULL && err == -22, "nvme_open_qd0");
    zc_rt_assert(zc_std_nvme_open_ring(65u, 65536u, &err) == NULL && err == -22, "nvme_open_qd65");
    zc_rt_assert(zc_std_nvme_open_ring(8u, 0u, &err) == NULL && err == -22, "nvme_open_sb0");
    zc_rt_assert(!zc_std_nvme_is_valid(NULL), "nvme_null_invalid");
    zc_rt_assert(!zc_std_nvme_is_native_uring(NULL), "nvme_null_native_false");
    zc_rt_assert(zc_std_nvme_in_flight(NULL) == 0u, "nvme_null_inflight_0");
    zc_rt_assert(zc_std_nvme_close_ring(NULL) == -9, "nvme_close_null_ebadf");

    zc_rt_assert(zc_std_nvme_little_law_depth(0u, 5000u) == 0u, "nvme_ll_0");
    zc_rt_assert(zc_std_nvme_little_law_depth(100000u, 5000u) == 20u, "nvme_ll_exact");
    zc_rt_assert(zc_std_nvme_little_law_depth(100001u, 5000u) == 21u, "nvme_ll_ceil");
    zc_rt_assert(zc_std_nvme_gpu_sram_stride(32u) == 33u, "nvme_sram_32_to_33");
    zc_rt_assert(zc_std_nvme_gpu_sram_stride(33u) == 33u, "nvme_sram_33_to_33");
    zc_rt_assert(zc_std_nvme_gpu_sram_stride(64u) == 65u, "nvme_sram_64_to_65");

    /* 2. Temp paths */
    char soa_path[128];
    char u4_path[128];
#if defined(_WIN32)
    int soa_plen = snprintf(soa_path, sizeof(soa_path), "zc_rt_nvme_soa_test.bin");
    int u4_plen  = snprintf(u4_path, sizeof(u4_path), "zc_rt_nvme_u4_test.bin");
#else
    int soa_plen = snprintf(soa_path, sizeof(soa_path), "/tmp/zc_rt_nvme_soa_%ld.bin", (long)getpid());
    int u4_plen  = snprintf(u4_path, sizeof(u4_path), "/tmp/zc_rt_nvme_u4_%ld.bin", (long)getpid());
#endif
    zc_rt_assert(soa_plen > 0 && (size_t)soa_plen < sizeof(soa_path), "nvme_soa_path_fmt");
    zc_rt_assert(u4_plen > 0 && (size_t)u4_plen < sizeof(u4_path), "nvme_u4_path_fmt");

    /* 3. Open ring + `disk soa` 8 cols x 1024 rows u64 (exact 8x I/O pruning) */
    void *ring = zc_std_nvme_open_ring(16u, 65536u, &err);
    zc_rt_assert(ring != NULL && err == 0 && zc_std_nvme_is_valid(ring), "nvme_open_ok");
    (void)zc_std_nvme_is_native_uring(ring);
    zc_rt_assert(zc_std_nvme_in_flight(ring) == 0u, "nvme_inflight_0");

    enum { SOA_COLS = 8, SOA_ROWS = 1024 };
    static uint64_t soa_flat[SOA_COLS * SOA_ROWS];
    uint64_t ref_col3 = 0u;
    uint64_t ref_all  = 0u;
    for (uint32_t c = 0u; c < SOA_COLS; ++c) {
        for (uint32_t r = 0u; r < SOA_ROWS; ++r) {
            uint64_t val = (uint64_t)(c + 1u) * UINT64_C(100000) + (uint64_t)r * UINT64_C(7) + UINT64_C(3);
            soa_flat[(size_t)c * SOA_ROWS + r] = val;
            ref_all += val;
            if (c == 3u) {
                ref_col3 += val;
            }
        }
    }

    /* Path & length validation */
    uint8_t bad_nul[6] = { 'a', 'b', '\0', 'c', 'd', 0 };
    zc_rt_assert(zc_std_nvme_write_disk_soa(bad_nul, 5, SOA_COLS, SOA_ROWS, soa_flat,
                                            SOA_COLS * SOA_ROWS) == -22, "nvme_soa_nul_path");
    zc_rt_assert(zc_std_nvme_write_disk_soa((const uint8_t *)soa_path, soa_plen, SOA_COLS, SOA_ROWS,
                                            soa_flat, SOA_COLS * SOA_ROWS - 1) == -22, "nvme_soa_short_flat");

    zc_rt_assert(zc_std_nvme_write_disk_soa((const uint8_t *)soa_path, soa_plen, SOA_COLS, SOA_ROWS,
                                            soa_flat, SOA_COLS * SOA_ROWS) == 0, "nvme_soa_write_ok");

    uint64_t bytes_1col = 0u;
    uint64_t sum_1col = zc_std_nvme_read_disk_soa_sum(
        ring, (const uint8_t *)soa_path, soa_plen, (UINT64_C(1) << 3u), &bytes_1col, &err
    );
    zc_rt_assert(err == 0 && sum_1col == ref_col3, "nvme_soa_sum_col3");
    zc_rt_assert(bytes_1col == (uint64_t)SOA_ROWS * sizeof(uint64_t), "nvme_soa_bytes_1col");

    uint64_t bytes_all = 0u;
    uint64_t sum_all = zc_std_nvme_read_disk_soa_sum(
        ring, (const uint8_t *)soa_path, soa_plen, UINT64_C(0xFF), &bytes_all, &err
    );
    zc_rt_assert(err == 0 && sum_all == ref_all, "nvme_soa_sum_all");
    zc_rt_assert(bytes_all == bytes_1col * UINT64_C(8), "nvme_soa_exact_8x_pruning");
    zc_rt_assert(zc_std_nvme_in_flight(ring) == 0u, "nvme_soa_inflight_0");

    /* 4. Zero-materialization `u4` bit-packed streaming (exact 8x smaller than u32) */
    enum { U4_WEIGHTS = 16384 };
    static uint8_t  u4_nibbles[U4_WEIGHTS];
    static uint32_t u4_acts[U4_WEIGHTS];
    uint64_t ref_dot = 0u;
    for (uint32_t i = 0u; i < U4_WEIGHTS; ++i) {
        uint8_t  w = (uint8_t)((i * 5u + 3u) & 0x0Fu);
        uint32_t a = (i * 11u + 17u) & 0xFFFFu;
        u4_nibbles[i] = w;
        u4_acts[i]    = a;
        ref_dot += (uint64_t)w * (uint64_t)a;
    }

    zc_rt_assert(zc_std_nvme_write_u4_file((const uint8_t *)u4_path, u4_plen,
                                           u4_nibbles, U4_WEIGHTS) == 0, "nvme_u4_write_ok");

    uint64_t u4_disk_bytes = 0u;
    uint64_t got_dot = zc_std_nvme_stream_dot_u4(
        ring, (const uint8_t *)u4_path, u4_plen, U4_WEIGHTS, u4_acts, U4_WEIGHTS,
        &u4_disk_bytes, &err
    );
    zc_rt_assert(err == 0 && got_dot == ref_dot, "nvme_u4_dot_exact");
    zc_rt_assert(u4_disk_bytes == (uint64_t)(U4_WEIGHTS / 2), "nvme_u4_disk_bytes_exact");
    zc_rt_assert(u4_disk_bytes * UINT64_C(8) == (uint64_t)U4_WEIGHTS * sizeof(uint32_t),
                 "nvme_u4_exact_8x_smaller");

    /* Odd-count sub-stream edge case */
    uint64_t odd_n = 1005u;
    uint64_t odd_ref = 0u;
    for (uint64_t i = 0u; i < odd_n; ++i) {
        odd_ref += (uint64_t)u4_nibbles[i] * (uint64_t)u4_acts[i];
    }
    uint64_t odd_bytes = 0u;
    uint64_t odd_dot = zc_std_nvme_stream_dot_u4(
        ring, (const uint8_t *)u4_path, u4_plen, odd_n, u4_acts, U4_WEIGHTS, &odd_bytes, &err
    );
    zc_rt_assert(err == 0 && odd_dot == odd_ref && odd_bytes == 503u, "nvme_u4_odd_exact");

    /* Reject acts_len < num_weights */
    (void)zc_std_nvme_stream_dot_u4(ring, (const uint8_t *)u4_path, u4_plen,
                                    100u, u4_acts, 99, &odd_bytes, &err);
    zc_rt_assert(err == -22, "nvme_u4_short_acts");

    /* Close & double-close safety */
    zc_rt_assert(zc_std_nvme_close_ring(ring) == 0, "nvme_close_ok");
    zc_rt_assert(!zc_std_nvme_is_valid(ring), "nvme_invalid_after_close");
    zc_rt_assert(zc_std_nvme_close_ring(ring) == -9, "nvme_double_close_ebadf");

    /* 5. Static ZC_STD_MAX_NVME_RINGS-slot pool exhaustion & clean reclamation */
    void *npool[ZC_STD_MAX_NVME_RINGS];
    for (unsigned i = 0u; i < ZC_STD_MAX_NVME_RINGS; ++i) {
        npool[i] = zc_std_nvme_open_ring(4u, 4096u, &err);
        zc_rt_assert(npool[i] != NULL && err == 0, "nvme_pool_fill");
    }
    zc_rt_assert(zc_std_nvme_open_ring(4u, 4096u, &err) == NULL && err == -24, "nvme_pool_full");
    for (unsigned i = 0u; i < ZC_STD_MAX_NVME_RINGS; ++i) {
        zc_rt_assert(zc_std_nvme_close_ring(npool[i]) == 0, "nvme_pool_close");
    }
    void *nreused = zc_std_nvme_open_ring(4u, 4096u, &err);
    zc_rt_assert(nreused != NULL && err == 0, "nvme_pool_reclaimed");
    zc_rt_assert(zc_std_nvme_close_ring(nreused) == 0, "nvme_pool_reclaimed_close");

    (void)remove(soa_path);
    (void)remove(u4_path);
}

static void test_std_uma_shim(void) {
    int32_t err = 0;

    /* 1. UmaBuffer: invalid args & NULL handle checks */
    zc_rt_assert(zc_std_uma_open(0u, 0u, &err) == NULL && err == -22, "uma_open_zero");
    zc_rt_assert(zc_std_uma_open(4096u, 99u, &err) == NULL && err == -22, "uma_open_bad_coh");
    zc_rt_assert(!zc_std_uma_is_valid(NULL), "uma_null_invalid");
    zc_rt_assert(!zc_std_uma_is_sealed(NULL), "uma_null_unsealed");
    zc_rt_assert(zc_std_uma_len(NULL) == 0u, "uma_null_len_0");
    zc_rt_assert(zc_std_uma_acquire_read(NULL, 1u) == -9, "uma_null_acq_read");
    zc_rt_assert(zc_std_uma_release_read(NULL, 1u) == -9, "uma_null_rel_read");
    zc_rt_assert(zc_std_uma_acquire_write(NULL, 1u) == -9, "uma_null_acq_write");
    zc_rt_assert(zc_std_uma_release_write(NULL, 1u) == -9, "uma_null_rel_write");
    zc_rt_assert(zc_std_uma_close(NULL) == -9, "uma_null_close");

    /* 2. UmaBuffer: open, multi-engine simultaneous read, exclusive write, -EBUSY close guard */
    void *u = zc_std_uma_open(16384u, 0u, &err);
    zc_rt_assert(u != NULL && err == 0 && zc_std_uma_is_valid(u), "uma_open_16k");
    uint64_t ulen = zc_std_uma_len(u);
    zc_rt_assert(ulen >= 16384u, "uma_len_ge_16k");
#if defined(__linux__)
    zc_rt_assert(zc_std_uma_is_sealed(u), "uma_linux_memfd_sealed");
#else
    (void)zc_std_uma_is_sealed(u);
#endif

    /* Simultaneous readers: CPU(1) + GPU(2) + NPU(3) */
    zc_rt_assert(zc_std_uma_acquire_read(u, 1u) == 0, "uma_rd_cpu");
    zc_rt_assert(zc_std_uma_acquire_read(u, 2u) == 0, "uma_rd_gpu");
    zc_rt_assert(zc_std_uma_acquire_read(u, 3u) == 0, "uma_rd_npu");
    zc_rt_assert(zc_std_uma_acquire_write(u, 4u) == -16, "uma_wr_rejected_while_readers");
    zc_rt_assert(zc_std_uma_close(u) == -16, "uma_close_ebusy_while_readers");
    zc_rt_assert(zc_std_uma_is_valid(u), "uma_still_valid_after_ebusy");
    zc_rt_assert(zc_std_uma_release_read(u, 3u) == 0, "uma_rel_npu");
    zc_rt_assert(zc_std_uma_release_read(u, 2u) == 0, "uma_rel_gpu");
    zc_rt_assert(zc_std_uma_release_read(u, 1u) == 0, "uma_rel_cpu");
    zc_rt_assert(zc_std_uma_release_read(u, 1u) == -22, "uma_rel_underflow");

    /* Exclusive write + read/write bytes + OOB bounds */
    zc_rt_assert(zc_std_uma_acquire_write(u, 2u) == 0, "uma_wr_gpu");
    zc_rt_assert(zc_std_uma_acquire_read(u, 1u) == -16, "uma_rd_rejected_while_writer");
    zc_rt_assert(zc_std_uma_acquire_write(u, 3u) == -16, "uma_wr2_rejected");
    zc_rt_assert(zc_std_uma_release_write(u, 1u) == -1, "uma_rel_wr_wrong_engine");
    zc_rt_assert(zc_std_uma_close(u) == -16, "uma_close_ebusy_while_writer");

    uint8_t wdata[64];
    uint8_t rdata[64];
    memset(rdata, 0, sizeof(rdata));
    for (unsigned i = 0u; i < 64u; ++i) {
        wdata[i] = (uint8_t)((i * 19u + 5u) & 0xFFu);
    }
    zc_rt_assert(zc_std_uma_write_bytes(u, 256u, wdata, 64) == 64, "uma_write_64");
    zc_rt_assert(zc_std_uma_write_bytes(u, ulen - 16u, wdata, 64) == -34, "uma_write_oob");
    zc_rt_assert(zc_std_uma_release_write(u, 2u) == 0, "uma_rel_wr_gpu");

    zc_rt_assert(zc_std_uma_acquire_read(u, 1u) == 0, "uma_rd_after_wr");
    zc_rt_assert(zc_std_uma_read_bytes(u, 256u, rdata, 64) == 64, "uma_read_64");
    zc_rt_assert(memcmp(wdata, rdata, 64u) == 0, "uma_rw_exact");
    zc_rt_assert(zc_std_uma_read_bytes(u, ulen - 16u, rdata, 64) == -34, "uma_read_oob");
    zc_rt_assert(zc_std_uma_release_read(u, 1u) == 0, "uma_rel_rd_after_wr");

    /* SGL count: [1000, 1000 + 8192) across 4 KiB pages -> 3 segments (3096 + 4096 + 1000) */
    uint32_t sgl_n = zc_std_uma_sgl_count(u, 1000u, 8192u, 4096u, &err);
    zc_rt_assert(err == 0 && sgl_n == 3u, "uma_sgl_3_segs");
    zc_rt_assert(zc_std_uma_sgl_count(u, 0u, 8192u, 4096u, &err) == 2u && err == 0, "uma_sgl_2_segs");
    zc_rt_assert(zc_std_uma_sgl_count(u, 0u, 4096u, 3000u, &err) == 0u && err == -22, "uma_sgl_bad_gran");

    /* Farkas disjoint slice plan verification */
    const uint64_t ok_offs[4] = { 0u, 4096u, 8192u, 12288u };
    const uint64_t ok_lens[4] = { 4096u, 4096u, 4096u, 4096u };
    zc_rt_assert(zc_std_uma_verify_disjoint_slices(u, ok_offs, 4, ok_lens, 4), "uma_farkas_disjoint_ok");
    const uint64_t bad_offs[2] = { 0u, 4095u };
    const uint64_t bad_lens[2] = { 4096u, 4096u };
    zc_rt_assert(!zc_std_uma_verify_disjoint_slices(u, bad_offs, 2, bad_lens, 2), "uma_farkas_overlap_reject");
    const uint64_t oob_offs[1] = { ulen };
    const uint64_t oob_lens[1] = { 64u };
    zc_rt_assert(!zc_std_uma_verify_disjoint_slices(u, oob_offs, 1, oob_lens, 1), "uma_farkas_oob_reject");

    /* Clean close & double-close safety */
    zc_rt_assert(zc_std_uma_close(u) == 0, "uma_close_ok");
    zc_rt_assert(!zc_std_uma_is_valid(u), "uma_invalid_after_close");
    zc_rt_assert(zc_std_uma_close(u) == -9, "uma_double_close_ebadf");

    /* Pool exhaustion & reclamation for UmaBuffer */
    void *upool[ZC_STD_MAX_UMA_SLOTS];
    for (unsigned i = 0u; i < ZC_STD_MAX_UMA_SLOTS; ++i) {
        upool[i] = zc_std_uma_open(4096u, 1u, &err);
        zc_rt_assert(upool[i] != NULL && err == 0, "uma_pool_fill");
    }
    zc_rt_assert(zc_std_uma_open(4096u, 0u, &err) == NULL && err == -24, "uma_pool_full");
    for (unsigned i = 0u; i < ZC_STD_MAX_UMA_SLOTS; ++i) {
        zc_rt_assert(zc_std_uma_close(upool[i]) == 0, "uma_pool_close");
    }

    /* 3. TripleBuf: open, wait-free publish, read_latest, pool exhaustion */
    zc_rt_assert(zc_std_tbuf_open(0u, &err) == NULL && err == -22, "tbuf_open_zero");
    zc_rt_assert(!zc_std_tbuf_is_valid(NULL), "tbuf_null_invalid");
    zc_rt_assert(zc_std_tbuf_publish(NULL, wdata, 64) == -9, "tbuf_null_pub");
    zc_rt_assert(zc_std_tbuf_read_latest(NULL, rdata, 64) == -9, "tbuf_null_read");

    void *tb = zc_std_tbuf_open(64u, &err);
    zc_rt_assert(tb != NULL && err == 0 && zc_std_tbuf_is_valid(tb), "tbuf_open_64");
    uint8_t frame1[64], frame2[64], out_f[64];
    for (unsigned i = 0u; i < 64u; ++i) {
        frame1[i] = (uint8_t)(0x10u + i);
        frame2[i] = (uint8_t)(0x80u + i);
    }
    zc_rt_assert(zc_std_tbuf_publish(tb, frame1, 64) == 0, "tbuf_pub_1");
    zc_rt_assert(zc_std_tbuf_publish(tb, frame2, 64) == 0, "tbuf_pub_2");
    zc_rt_assert(zc_std_tbuf_publish(tb, frame2, 65) == -34, "tbuf_pub_oob");
    memset(out_f, 0, sizeof(out_f));
    zc_rt_assert(zc_std_tbuf_read_latest(tb, out_f, 64) == 64, "tbuf_read_latest_64");
    zc_rt_assert(memcmp(out_f, frame2, 64u) == 0, "tbuf_latest_is_frame2");
    zc_std_tbuf_close(tb);
    zc_rt_assert(!zc_std_tbuf_is_valid(tb), "tbuf_closed");
    zc_std_tbuf_close(tb);

    /* 4. SeqLock: open, 0-atomic-store consistent u64x4 snapshot, close */
    zc_rt_assert(!zc_std_seqlock_is_valid(NULL), "sl_null_invalid");
    zc_rt_assert(zc_std_seqlock_write_u64x4(NULL, 1u, 2u, 3u, 4u) == -9, "sl_null_write");
    uint64_t q4[4] = { 0u, 0u, 0u, 0u };
    zc_rt_assert(zc_std_seqlock_read_u64x4(NULL, q4, 4) == -9, "sl_null_read");

    void *sl = zc_std_seqlock_open(&err);
    zc_rt_assert(sl != NULL && err == 0 && zc_std_seqlock_is_valid(sl), "sl_open_ok");
    zc_rt_assert(zc_std_seqlock_read_u64x4(sl, q4, 3) == -22, "sl_read_short_buf");
    zc_rt_assert(zc_std_seqlock_write_u64x4(sl, UINT64_C(111), UINT64_C(222),
                                            UINT64_C(333), UINT64_C(444)) == 0, "sl_write_1");
    zc_rt_assert(zc_std_seqlock_read_u64x4(sl, q4, 4) == 0, "sl_read_1");
    zc_rt_assert(q4[0] == 111u && q4[1] == 222u && q4[2] == 333u && q4[3] == 444u, "sl_read_1_exact");
    zc_rt_assert(zc_std_seqlock_write_u64x4(sl, UINT64_C(0xCAFEBABE), UINT64_C(0xDEADBEEF),
                                            UINT64_C(42), UINT64_C(999999999999)) == 0, "sl_write_2");
    zc_rt_assert(zc_std_seqlock_read_u64x4(sl, q4, 4) == 0, "sl_read_2");
    zc_rt_assert(q4[0] == UINT64_C(0xCAFEBABE) && q4[1] == UINT64_C(0xDEADBEEF) &&
                 q4[2] == 42u && q4[3] == UINT64_C(999999999999), "sl_read_2_exact");
    zc_std_seqlock_close(sl);
    zc_rt_assert(!zc_std_seqlock_is_valid(sl), "sl_closed");
    zc_std_seqlock_close(sl);
}

/* =========================================================================
 * F27 + F23: Everyday Zero-Malloc Stdlib Shim Tests (IO, ENV, FS, TIME, NET)
 * + F29: Inline Per-Slot RWLock SwissMap & Concurrent Reader Tests
 * ========================================================================= */

static void test_std_io_shim(void) {
    /* Invalid & 0-byte argument guards on all OSes */
    zc_rt_assert(zc_std_stdout_write(NULL, 0) == 0, "stdout_write_zero_null");
    zc_rt_assert(zc_std_stdout_write(NULL, 4) == -22, "stdout_write_null_pos");
    zc_rt_assert(zc_std_stdout_write((const uint8_t *)"x", -1) == -22, "stdout_write_neg");
    zc_rt_assert(zc_std_stderr_write(NULL, 0) == 0, "stderr_write_zero_null");
    zc_rt_assert(zc_std_stderr_write(NULL, 4) == -22, "stderr_write_null_pos");
    zc_rt_assert(zc_std_stderr_write((const uint8_t *)"x", -1) == -22, "stderr_write_neg");

    uint8_t dummy_buf[8];
    zc_rt_assert(zc_std_stdin_read(NULL, 0) == 0, "stdin_read_zero_null");
    zc_rt_assert(zc_std_stdin_read(NULL, 4) == -22, "stdin_read_null_pos");
    zc_rt_assert(zc_std_stdin_read(dummy_buf, -1) == -22, "stdin_read_neg");
    zc_rt_assert(zc_std_stdin_read_line(NULL, 8) == -22, "stdin_read_line_null");
    zc_rt_assert(zc_std_stdin_read_line(dummy_buf, 0) == -22, "stdin_read_line_zero");
    zc_rt_assert(zc_std_stdin_read_line(dummy_buf, -5) == -22, "stdin_read_line_neg");

#if !defined(_WIN32)
    /* 1. Capture stdout via pipe/dup2 to verify exact bytes from zc_std_print_i64 & stdout_write */
    {
        int pfd[2];
        zc_rt_assert(pipe(pfd) == 0, "io_stdout_pipe");
        (void)fflush(stdout);
        int saved_out = dup(STDOUT_FILENO);
        zc_rt_assert(saved_out >= 0, "io_stdout_dup");
        zc_rt_assert(dup2(pfd[1], STDOUT_FILENO) >= 0, "io_stdout_dup2");
        (void)close(pfd[1]);

        zc_std_print_i64(NULL, 0);
        zc_std_print_i64("", 42);
        zc_std_print_i64("neg", -1);
        zc_std_print_i64("max", INT64_MAX);
        zc_std_print_i64("min", INT64_MIN);

        /* > 256-byte long label exercises chunked fwrite path cleanly */
        char long_lbl[601];
        memset(long_lbl, 'A', 600u);
        long_lbl[600] = '\0';
        zc_std_print_i64(long_lbl, -123456);

        const uint8_t raw_msg[] = "raw_out!";
        zc_rt_assert(zc_std_stdout_write(raw_msg, 8) == 8, "stdout_write_raw");
        (void)fflush(stdout);

        zc_rt_assert(dup2(saved_out, STDOUT_FILENO) >= 0, "io_stdout_restore");
        (void)close(saved_out);

        char cap[1024];
        size_t total = 0u;
        for (;;) {
            ssize_t r = read(pfd[0], cap + total, sizeof(cap) - 1u - total);
            if (r <= 0) break;
            total += (size_t)r;
        }
        (void)close(pfd[0]);
        cap[total] = '\0';

        char expected[1024];
        size_t epos = 0u;
        const char *hdr =
            "(null): 0\n"
            ": 42\n"
            "neg: -1\n"
            "max: 9223372036854775807\n"
            "min: -9223372036854775808\n";
        size_t hlen = strlen(hdr);
        memcpy(expected + epos, hdr, hlen);
        epos += hlen;
        memset(expected + epos, 'A', 600u);
        epos += 600u;
        const char *tail = ": -123456\nraw_out!";
        size_t tlen = strlen(tail);
        memcpy(expected + epos, tail, tlen);
        epos += tlen;
        expected[epos] = '\0';

        zc_rt_assert(total == epos, "io_stdout_capture_len");
        zc_rt_assert(memcmp(cap, expected, epos) == 0, "io_stdout_capture_exact");
    }

    /* 2. Capture stderr via pipe/dup2 */
    {
        int pfd[2];
        zc_rt_assert(pipe(pfd) == 0, "io_stderr_pipe");
        (void)fflush(stderr);
        int saved_err = dup(STDERR_FILENO);
        zc_rt_assert(saved_err >= 0, "io_stderr_dup");
        zc_rt_assert(dup2(pfd[1], STDERR_FILENO) >= 0, "io_stderr_dup2");
        (void)close(pfd[1]);

        const uint8_t emsg[] = "err_line\n";
        zc_rt_assert(zc_std_stderr_write(emsg, 9) == 9, "stderr_write_ok");

        zc_rt_assert(dup2(saved_err, STDERR_FILENO) >= 0, "io_stderr_restore");
        (void)close(saved_err);

        char cap[64];
        ssize_t r = read(pfd[0], cap, sizeof(cap));
        (void)close(pfd[0]);
        zc_rt_assert(r == 9 && memcmp(cap, "err_line\n", 9u) == 0, "stderr_capture_exact");
    }

    /* 3. Pipe stdin to verify stdin_read_line (\n preserved, -2 full, 0 over-read) & stdin_read */
    {
        int pfd[2];
        zc_rt_assert(pipe(pfd) == 0, "io_stdin_pipe");
        const char *stream = "hello\n\nabcdXYeof";
        ssize_t sw = write(pfd[1], stream, strlen(stream));
        zc_rt_assert(sw == (ssize_t)strlen(stream), "io_stdin_pipe_write");
        (void)close(pfd[1]);

        int saved_in = dup(STDIN_FILENO);
        zc_rt_assert(saved_in >= 0, "io_stdin_dup");
        zc_rt_assert(dup2(pfd[0], STDIN_FILENO) >= 0, "io_stdin_dup2");
        (void)close(pfd[0]);

        uint8_t lb[64];
        zc_rt_assert(zc_std_stdin_read_line(lb, 64) == 6 && memcmp(lb, "hello\n", 6u) == 0,
                     "stdin_line_1_preserves_nl");
        zc_rt_assert(zc_std_stdin_read_line(lb, 64) == 1 && lb[0] == (uint8_t)'\n',
                     "stdin_line_2_empty_nl_is_1");
        zc_rt_assert(zc_std_stdin_read_line(lb, 4) == -2 && memcmp(lb, "abcd", 4u) == 0,
                     "stdin_line_3_full_minus2");
        zc_rt_assert(zc_std_stdin_read(lb, 2) == 2 && memcmp(lb, "XY", 2u) == 0,
                     "stdin_read_zero_overread");
        zc_rt_assert(zc_std_stdin_read_line(lb, 64) == 3 && memcmp(lb, "eof", 3u) == 0,
                     "stdin_line_4_trailing_no_nl");
        zc_rt_assert(zc_std_stdin_read_line(lb, 64) == 0, "stdin_line_5_eof_0");
        zc_rt_assert(zc_std_stdin_read(lb, 64) == 0, "stdin_read_eof_0");

        zc_rt_assert(dup2(saved_in, STDIN_FILENO) >= 0, "io_stdin_restore");
        (void)close(saved_in);
    }
#else
    zc_std_print_i64("win32_smoke_min", INT64_MIN);
#endif
}

static void test_std_env_shim(void) {
    uint8_t buf[256];
    /* Invalid arg guards */
    zc_rt_assert(zc_std_env_get(NULL, 4, buf, 256) == -22, "env_get_null_name");
    zc_rt_assert(zc_std_env_get((const uint8_t *)"A", 0, buf, 256) == -22, "env_get_empty_name");
    zc_rt_assert(zc_std_env_get((const uint8_t *)"A=B", 3, buf, 256) == -22, "env_get_eq_name");
    {
        const uint8_t bad_nul[3] = { 'A', '\0', 'B' };
        zc_rt_assert(zc_std_env_get(bad_nul, 3, buf, 256) == -22, "env_get_embedded_nul");
    }
    zc_rt_assert(zc_std_env_get((const uint8_t *)"PATH", 4, NULL, 16) == -22, "env_get_null_out");
    zc_rt_assert(zc_std_env_get((const uint8_t *)"PATH", 4, buf, -1) == -22, "env_get_neg_cap");
    {
        const uint8_t miss[] = "ZC_RT_DEFINITELY_MISSING_ENV_987654321";
        zc_rt_assert(zc_std_env_get(miss, (int64_t)(sizeof(miss) - 1u), buf, 256) == -1,
                     "env_get_missing");
    }

#if !defined(_WIN32)
    zc_rt_assert(setenv("ZC_RT_TEST_KEY", "hello_zc", 1) == 0, "setenv_key");
    zc_rt_assert(setenv("ZC_RT_TEST_EMPTY", "", 1) == 0, "setenv_empty");
    {
        const uint8_t k[] = "ZC_RT_TEST_KEY";
        const int64_t kl = (int64_t)(sizeof(k) - 1u);
        zc_rt_assert(zc_std_env_get(k, kl, buf, 256) == 8 && memcmp(buf, "hello_zc", 8u) == 0,
                     "env_get_found");
        memset(buf, 0, 16u);
        zc_rt_assert(zc_std_env_get(k, kl, buf, 8) == 8 && memcmp(buf, "hello_zc", 8u) == 0,
                     "env_get_exact_fit");
        zc_rt_assert(zc_std_env_get(k, kl, buf, 7) == -2, "env_get_too_small_7");
        zc_rt_assert(zc_std_env_get(k, kl, NULL, 0) == -2, "env_get_too_small_0");

        const uint8_t ek[] = "ZC_RT_TEST_EMPTY";
        zc_rt_assert(zc_std_env_get(ek, (int64_t)(sizeof(ek) - 1u), NULL, 0) == 0,
                     "env_get_empty_val_zero_cap");
    }
    (void)unsetenv("ZC_RT_TEST_KEY");
    (void)unsetenv("ZC_RT_TEST_EMPTY");
#else
    {
        const uint8_t pk[] = "PATH";
        zc_rt_assert(zc_std_env_get(pk, 4, buf, 1) == -2, "win32_env_get_path_small");
    }
#endif

    /* zc_std_cwd */
    zc_rt_assert(zc_std_cwd(NULL, 16) == -22, "cwd_null_out");
    zc_rt_assert(zc_std_cwd(buf, -1) == -22, "cwd_neg_cap");
    zc_rt_assert(zc_std_cwd(buf, 1) == -34, "cwd_too_small");
    uint8_t cwd1[4096];
    uint8_t cwd2[4096];
    int64_t clen = zc_std_cwd(cwd1, (int64_t)sizeof(cwd1));
    zc_rt_assert(clen > 0 && clen < (int64_t)sizeof(cwd1), "cwd_ok");
    int64_t clen2 = zc_std_cwd(cwd2, clen);
    zc_rt_assert(clen2 == clen && memcmp(cwd1, cwd2, (size_t)clen) == 0, "cwd_exact_fit");

    /* zc_std_exit */
    void (*exit_fn)(int32_t) = zc_std_exit;
    zc_rt_assert(exit_fn != NULL, "exit_fn_nonnull");
#if !defined(_WIN32)
    (void)fflush(NULL);
    pid_t pid = fork();
    zc_rt_assert(pid >= 0, "exit_fork");
    if (pid == 0) {
        zc_std_exit(42);
    }
    int wstatus = 0;
    pid_t wr = waitpid(pid, &wstatus, 0);
    zc_rt_assert(wr == pid && WIFEXITED(wstatus) && WEXITSTATUS(wstatus) == 42, "exit_code_42");
#endif
}

static void test_std_fs_shim(void) {
    char dir_s[256];
    char f1_s[300];
    char f2_s[300];
    char f3_s[300];
#if !defined(_WIN32)
    unsigned long pid_u = (unsigned long)getpid();
    (void)snprintf(dir_s, sizeof(dir_s), "/tmp/zc_rt_fs_%lu", pid_u);
#else
    (void)snprintf(dir_s, sizeof(dir_s), "zc_rt_fs_tmp");
#endif
    (void)snprintf(f1_s, sizeof(f1_s), "%s/f1.bin", dir_s);
    (void)snprintf(f2_s, sizeof(f2_s), "%s/f2.bin", dir_s);
    (void)snprintf(f3_s, sizeof(f3_s), "%s/f3.bin", dir_s);

    const uint8_t *dir = (const uint8_t *)dir_s;
    const int64_t dir_l = (int64_t)strlen(dir_s);
    const uint8_t *f1 = (const uint8_t *)f1_s;
    const int64_t f1_l = (int64_t)strlen(f1_s);
    const uint8_t *f2 = (const uint8_t *)f2_s;
    const int64_t f2_l = (int64_t)strlen(f2_s);
    const uint8_t *f3 = (const uint8_t *)f3_s;
    const int64_t f3_l = (int64_t)strlen(f3_s);

    /* Clean any stale leftovers */
    (void)zc_std_fs_remove(f1, f1_l);
    (void)zc_std_fs_remove(f2, f2_l);
    (void)zc_std_fs_remove(f3, f3_l);
    (void)zc_std_fs_remove(dir, dir_l);

    /* Embedded NUL and invalid paths */
    {
        const uint8_t bad_p[4] = { 'a', '\0', 'b', 'c' };
        zc_rt_assert(zc_std_fs_exists(bad_p, 4) == -22, "fs_exists_nul");
        zc_rt_assert(zc_std_fs_write_file_bytes(bad_p, 4, NULL, 0) == -22, "fs_write_nul");
        zc_rt_assert(zc_std_file_open(bad_p, 4, 0) == -22, "file_open_nul");
    }

    /* mkdir & exists */
    zc_rt_assert(zc_std_fs_exists(dir, dir_l) == 0, "fs_dir_absent");
    zc_rt_assert(zc_std_fs_mkdir(dir, dir_l) == 0, "fs_mkdir_ok");
    zc_rt_assert(zc_std_fs_exists(dir, dir_l) == 1, "fs_dir_exists");
    zc_rt_assert(zc_std_fs_mkdir(dir, dir_l) < 0, "fs_mkdir_dup_fails");

    /* 0-byte write (data == NULL, data_len == 0) creates empty file! */
    zc_rt_assert(zc_std_fs_write_file_bytes(f1, f1_l, NULL, 0) == 0, "fs_write_0bytes");
    zc_rt_assert(zc_std_fs_exists(f1, f1_l) == 1, "fs_exists_0byte_file");

    /* Write, truncate back to 0 bytes, then write + append + 0-byte append */
    zc_rt_assert(zc_std_fs_write_file_bytes(f1, f1_l, (const uint8_t *)"hello", 5) == 5,
                 "fs_write_hello");
    zc_rt_assert(zc_std_fs_write_file_bytes(f1, f1_l, NULL, 0) == 0, "fs_trunc_0bytes");
    {
        int64_t fh = zc_std_file_open(f1, f1_l, 0);
        zc_rt_assert(fh >= 0, "file_open_read_0byte");
        uint8_t rb[16];
        zc_rt_assert(zc_std_file_read(fh, rb, 16) == 0, "file_read_0byte_eof");
        zc_rt_assert(zc_std_file_close(fh) == 0, "file_close_0byte");
    }
    zc_rt_assert(zc_std_fs_write_file_bytes(f1, f1_l, (const uint8_t *)"abc", 3) == 3, "fs_write_abc");
    zc_rt_assert(zc_std_fs_append_file_bytes(f1, f1_l, (const uint8_t *)"def", 3) == 3, "fs_append_def");
    zc_rt_assert(zc_std_fs_append_file_bytes(f1, f1_l, NULL, 0) == 0, "fs_append_0bytes");

    /* rename (including overwrite of existing target) */
    zc_rt_assert(zc_std_fs_rename(f1, f1_l, f2, f2_l) == 0, "fs_rename_f1_f2");
    zc_rt_assert(zc_std_fs_exists(f1, f1_l) == 0, "fs_f1_gone");
    zc_rt_assert(zc_std_fs_exists(f2, f2_l) == 1, "fs_f2_exists");
    zc_rt_assert(zc_std_fs_write_file_bytes(f3, f3_l, (const uint8_t *)"old", 3) == 3, "fs_write_f3");
    zc_rt_assert(zc_std_fs_rename(f2, f2_l, f3, f3_l) == 0, "fs_rename_overwrite_f3");
    zc_rt_assert(zc_std_fs_exists(f2, f2_l) == 0 && zc_std_fs_exists(f3, f3_l) == 1, "fs_f3_replaced");

    /* file_open modes 0/1/2/3, invalid modes, read/write, double-close & ABA handle rejection */
    zc_rt_assert(zc_std_file_open(f3, f3_l, -1) == -22, "file_open_bad_mode_neg");
    zc_rt_assert(zc_std_file_open(f3, f3_l, 4) == -22, "file_open_bad_mode_4");
    zc_rt_assert(zc_std_file_close(-1) == -9, "file_close_neg");
    {
        int64_t h1 = zc_std_file_open(f3, f3_l, 0);
        zc_rt_assert(h1 >= 0, "file_open_mode0");
        uint8_t rb[32];
        zc_rt_assert(zc_std_file_read(h1, rb, 32) == 6 && memcmp(rb, "abcdef", 6u) == 0,
                     "file_read_abcdef");
        zc_rt_assert(zc_std_file_read(h1, rb, 32) == 0, "file_read_eof");
        zc_rt_assert(zc_std_file_close(h1) == 0, "file_close_h1");
        zc_rt_assert(zc_std_file_close(h1) == -9, "file_double_close_h1");

        /* ABA test: reopen immediately reuses slot 0 with gen+1; stale h1 MUST fail with -9 */
        int64_t h2 = zc_std_file_open(f3, f3_l, 2); /* mode 2 = append */
        zc_rt_assert(h2 >= 0 && h2 != h1, "file_aba_new_gen");
        zc_rt_assert(zc_std_file_read(h1, rb, 8) == -9, "file_aba_stale_read");
        zc_rt_assert(zc_std_file_write(h1, (const uint8_t *)"x", 1) == -9, "file_aba_stale_write");
        zc_rt_assert(zc_std_file_close(h1) == -9, "file_aba_stale_close");
        zc_rt_assert(zc_std_file_write(h2, (const uint8_t *)"!", 1) == 1, "file_mode2_append");
        zc_rt_assert(zc_std_file_close(h2) == 0, "file_close_h2");

        /* mode 3 = read_write */
        int64_t h3 = zc_std_file_open(f3, f3_l, 3);
        zc_rt_assert(h3 >= 0, "file_open_mode3");
        zc_rt_assert(zc_std_file_read(h3, rb, 32) == 7 && memcmp(rb, "abcdef!", 7u) == 0,
                     "file_mode3_read_7");
        zc_rt_assert(zc_std_file_close(h3) == 0, "file_close_h3");

        /* mode 1 = write_trunc */
        int64_t h4 = zc_std_file_open(f1, f1_l, 1);
        zc_rt_assert(h4 >= 0, "file_open_mode1");
        zc_rt_assert(zc_std_file_write(h4, NULL, 0) == 0, "file_write_0");
        zc_rt_assert(zc_std_file_write(h4, (const uint8_t *)"ZC", 2) == 2, "file_write_2");
        zc_rt_assert(zc_std_file_close(h4) == 0, "file_close_h4");
    }

    /* 64-slot pool exhaustion (-24 EMFILE) & full reclamation */
    {
        int64_t pool[64];
        for (int i = 0; i < 64; ++i) {
            pool[i] = zc_std_file_open(f1, f1_l, 0);
            zc_rt_assert(pool[i] >= 0, "file_pool_fill");
        }
        zc_rt_assert(zc_std_file_open(f1, f1_l, 0) == -24, "file_pool_exhausted_emfile");
        for (int i = 0; i < 64; ++i) {
            zc_rt_assert(zc_std_file_close(pool[i]) == 0, "file_pool_close");
        }
        int64_t after = zc_std_file_open(f1, f1_l, 0);
        zc_rt_assert(after >= 0 && zc_std_file_close(after) == 0, "file_pool_reclaimed");
    }

    /* Cleanup leaves 0 files behind */
    zc_rt_assert(zc_std_fs_remove(f1, f1_l) == 0, "fs_remove_f1");
    zc_rt_assert(zc_std_fs_remove(f3, f3_l) == 0, "fs_remove_f3");
    zc_rt_assert(zc_std_fs_remove(dir, dir_l) == 0, "fs_remove_dir");
    zc_rt_assert(zc_std_fs_exists(dir, dir_l) == 0, "fs_dir_removed");
}

static void test_std_time_shim(void) {
    int64_t w0 = zc_std_wall_clock_ns();
    zc_rt_assert(w0 > INT64_C(1700000000000000000), "wall_clock_ns_unix_epoch");
    zc_rt_assert(zc_std_sleep_ns(-1) == -22, "sleep_ns_neg");
    zc_rt_assert(zc_std_sleep_ns(0) == 0, "sleep_ns_zero");
    uint64_t m0 = zc_std_now_ns();
    zc_rt_assert(zc_std_sleep_ns(2000000) == 0, "sleep_ns_2ms");
    uint64_t m1 = zc_std_now_ns();
    zc_rt_assert(m1 > m0, "sleep_ns_advances_monotonic");
}

static void test_std_net_ipv4_tcp_shim(void) {
    const uint32_t loopback_ip = UINT32_C(0x7F000001);

    /* 1. IPv4 UDP bind / send_to / recv_from / 0-byte / wrong-kind / ABA close */
    uint16_t p1 = 0u, p2 = 0u;
    int64_t u1 = zc_std_udp_bind_ipv4(loopback_ip, 0u, &p1);
    int64_t u2 = zc_std_udp_bind_ipv4(loopback_ip, 0u, &p2);
    zc_rt_assert(u1 >= 0 && u2 >= 0 && p1 > 0u && p2 > 0u && p1 != p2, "udp_ipv4_bind_ok");

    const uint8_t umsg[] = "ping_v4";
    zc_rt_assert(zc_std_udp_send_to_ipv4(u1, loopback_ip, 0u, umsg, 7) == -22, "udp_v4_port0");
    zc_rt_assert(zc_std_udp_send_to_ipv4(u1, loopback_ip, p2, umsg, 7) == 7, "udp_v4_send");
    {
        uint8_t rbuf[64];
        uint32_t sip = 0u;
        uint16_t sport = 0u;
        int64_t got = zc_std_udp_recv_from_ipv4(u2, rbuf, 64, &sip, &sport);
        zc_rt_assert(got == 7 && memcmp(rbuf, "ping_v4", 7u) == 0, "udp_v4_recv_payload");
        zc_rt_assert(sip == loopback_ip && sport == p1, "udp_v4_recv_src_addr");

        /* 0-byte UDP datagram */
        zc_rt_assert(zc_std_udp_send_to_ipv4(u1, loopback_ip, p2, NULL, 0) == 0, "udp_v4_send_0");
        got = zc_std_udp_recv_from_ipv4(u2, rbuf, 64, &sip, &sport);
        zc_rt_assert(got == 0 && sip == loopback_ip && sport == p1, "udp_v4_recv_0");

        /* Wrong-kind rejection */
        zc_rt_assert(zc_std_tcp_read(u1, rbuf, 8) == -9, "udp_as_tcp_read_rejected");
        zc_rt_assert(zc_std_tcp_write(u1, umsg, 4) == -9, "udp_as_tcp_write_rejected");
        zc_rt_assert(zc_std_tcp_accept(u1, 0) == -9, "udp_as_tcp_accept_rejected");
    }

    /* Unified close + double-close + ABA handle rejection */
    zc_rt_assert(zc_std_tcp_close(u1) == 0, "udp_v4_close_u1");
    zc_rt_assert(zc_std_tcp_close(u1) == -9, "udp_v4_double_close_u1");
    uint16_t p3 = 0u;
    int64_t u3 = zc_std_udp_bind_ipv4(loopback_ip, 0u, &p3);
    zc_rt_assert(u3 >= 0 && u3 != u1, "udp_v4_aba_new_gen");
    zc_rt_assert(zc_std_udp_send_to_ipv4(u1, loopback_ip, p2, umsg, 7) == -9, "udp_v4_aba_stale");
    zc_rt_assert(zc_std_tcp_close(u3) == 0, "udp_v4_close_u3");
    zc_rt_assert(zc_std_tcp_close(u2) == 0, "udp_v4_close_u2");

    /* 2. IPv4 TCP listen / accept timeout / connect / bidirectional read+write / EOF / SIGPIPE */
    uint16_t tport = 0u;
    int64_t lst = zc_std_tcp_listen_ipv4(loopback_ip, 0u, &tport);
    zc_rt_assert(lst >= 0 && tport > 0u, "tcp_listen_ok");
    zc_rt_assert(zc_std_tcp_accept(lst, 0) == -11, "tcp_accept_timeout_0");
    zc_rt_assert(zc_std_tcp_accept(lst, 15) == -11, "tcp_accept_timeout_15");
    zc_rt_assert(zc_std_tcp_connect_ipv4(loopback_ip, 0u) == -22, "tcp_connect_port0");

    int64_t cli = zc_std_tcp_connect_ipv4(loopback_ip, tport);
    zc_rt_assert(cli >= 0, "tcp_connect_ok");
    int64_t srv = zc_std_tcp_accept(lst, 2000);
    zc_rt_assert(srv >= 0, "tcp_accept_ok");

    /* Wrong-kind checks on TCP handles */
    {
        uint8_t tb[32];
        zc_rt_assert(zc_std_tcp_read(lst, tb, 8) == -9, "tcp_listener_read_rejected");
        zc_rt_assert(zc_std_udp_send_to_ipv4(cli, loopback_ip, tport, (const uint8_t *)"x", 1) == -9,
                     "tcp_stream_udp_send_rejected");
    }

    /* Bidirectional exchange */
    {
        const uint8_t c2s[] = "hello_tcp";
        const uint8_t s2c[] = "world_tcp";
        uint8_t rbuf[32];
        zc_rt_assert(zc_std_tcp_write(cli, NULL, 0) == 0, "tcp_write_0");
        zc_rt_assert(zc_std_tcp_read(srv, NULL, 0) == 0, "tcp_read_0");
        zc_rt_assert(zc_std_tcp_write(cli, c2s, 9) == 9, "tcp_write_c2s");
        int64_t got = 0;
        while (got < 9) {
            int64_t r = zc_std_tcp_read(srv, rbuf + got, 9 - got);
            zc_rt_assert(r > 0, "tcp_read_c2s_chunk");
            got += r;
        }
        zc_rt_assert(memcmp(rbuf, "hello_tcp", 9u) == 0, "tcp_c2s_exact");

        zc_rt_assert(zc_std_tcp_write(srv, s2c, 9) == 9, "tcp_write_s2c");
        got = 0;
        while (got < 9) {
            int64_t r = zc_std_tcp_read(cli, rbuf + got, 9 - got);
            zc_rt_assert(r > 0, "tcp_read_s2c_chunk");
            got += r;
        }
        zc_rt_assert(memcmp(rbuf, "world_tcp", 9u) == 0, "tcp_s2c_exact");

        /* Peer close -> EOF (0) */
        zc_rt_assert(zc_std_tcp_close(cli) == 0, "tcp_close_cli");
        zc_rt_assert(zc_std_tcp_read(srv, rbuf, 16) == 0, "tcp_srv_eof");
        zc_rt_assert(zc_std_tcp_close(srv) == 0, "tcp_close_srv");
    }

    /* SIGPIPE safety check: write to closed peer must return < 0 without killing process */
    {
        int64_t c2 = zc_std_tcp_connect_ipv4(loopback_ip, tport);
        zc_rt_assert(c2 >= 0, "tcp_sigpipe_connect");
        int64_t s2 = zc_std_tcp_accept(lst, 2000);
        zc_rt_assert(s2 >= 0, "tcp_sigpipe_accept");
        zc_rt_assert(zc_std_tcp_close(s2) == 0, "tcp_sigpipe_close_peer");
        uint8_t blk[256];
        memset(blk, 0x42, sizeof(blk));
        int64_t last_w = 0;
        for (int tries = 0; tries < 200; ++tries) {
            last_w = zc_std_tcp_write(c2, blk, (int64_t)sizeof(blk));
            if (last_w < 0) break;
            (void)zc_std_sleep_ns(1000000);
        }
        zc_rt_assert(last_w < 0, "tcp_write_closed_peer_no_sigpipe");
        zc_rt_assert(zc_std_tcp_close(c2) == 0, "tcp_sigpipe_close_c2");
    }

    zc_rt_assert(zc_std_tcp_close(lst) == 0, "tcp_close_lst");
    zc_rt_assert(zc_std_tcp_close(lst) == -9, "tcp_double_close_lst");
}

#if !defined(_WIN32)
typedef struct {
    void    *map_h;
    uint32_t tid;
    uint32_t ok;
} SmapReaderCtx;

static void *smap_concurrent_reader_fn(void *arg) {
    SmapReaderCtx *ctx = (SmapReaderCtx *)arg;
    ctx->ok = 1u;
    for (uint32_t iter = 0u; iter < 500u; ++iter) {
        uint64_t k = (uint64_t)((iter + ctx->tid * 17u) % 64u);
        bool found = false;
        uint64_t v = zc_std_smap_get_inline(ctx->map_h, k, &found);
        if (!found || v != k * UINT64_C(7) + UINT64_C(3)) {
            ctx->ok = 0u;
            break;
        }
        if (zc_std_smap_len_inline(ctx->map_h) < 64u) {
            ctx->ok = 0u;
            break;
        }
    }
    return NULL;
}
#endif

static void test_std_smap_inline_and_concurrent(void) {
    int32_t err = 0;
    zc_rt_assert(!zc_std_smap_is_valid_inline(NULL), "smap_inl_null");
    zc_rt_assert(zc_std_smap_len_inline(NULL) == 0u, "smap_inl_null_len");
    zc_rt_assert(zc_std_smap_put_inline(NULL, 1u, 2u) == -9, "smap_inl_null_put");
    zc_rt_assert(!zc_std_smap_del_inline(NULL, 1u), "smap_inl_null_del");

    void *m1 = zc_std_smap_open(16u, &err);
    void *m2 = zc_std_smap_open(16u, &err);
    zc_rt_assert(m1 != NULL && m2 != NULL && m1 != m2, "smap_inl_two_handles");
    zc_rt_assert(zc_std_smap_is_valid_inline(m1) && zc_std_smap_is_valid_inline(m2), "smap_inl_valid");

    for (uint64_t k = 0u; k < 64u; ++k) {
        zc_rt_assert(zc_std_smap_put_inline(m1, k, k * UINT64_C(7) + UINT64_C(3)) == 0, "smap_inl_seed");
    }
    zc_rt_assert(zc_std_smap_put_inline(m2, 999u, 12345u) == 0, "smap_inl_m2_put");
    zc_rt_assert(zc_std_smap_get_inline(m2, 999u, NULL) == 12345u, "smap_inl_null_out_found");

#if !defined(_WIN32)
    /* Concurrent 4 shared readers + 1 writer triggering rehashes on m1! */
    pthread_t readers[4];
    SmapReaderCtx rctx[4];
    for (uint32_t t = 0u; t < 4u; ++t) {
        rctx[t].map_h = m1;
        rctx[t].tid = t;
        rctx[t].ok = 0u;
        zc_rt_assert(pthread_create(&readers[t], NULL, smap_concurrent_reader_fn, &rctx[t]) == 0,
                     "smap_reader_spawn");
    }
    for (uint64_t k = 64u; k < 600u; ++k) {
        zc_rt_assert(zc_std_smap_put_inline(m1, k, k * UINT64_C(7) + UINT64_C(3)) == 0,
                     "smap_conc_writer_put");
    }
    for (uint32_t t = 0u; t < 4u; ++t) {
        zc_rt_assert(pthread_join(readers[t], NULL) == 0, "smap_reader_join");
        zc_rt_assert(rctx[t].ok == 1u, "smap_reader_exact");
    }
    zc_rt_assert(zc_std_smap_len_inline(m1) == 600u, "smap_conc_len_600");
#endif

    zc_rt_assert(zc_std_smap_del_inline(m1, 10u), "smap_inl_del");
    bool fnd = true;
    (void)zc_std_smap_get_inline(m1, 10u, &fnd);
    zc_rt_assert(!fnd, "smap_inl_del_gone");

    zc_std_smap_close(m1);
    zc_std_smap_close(m2);
    zc_rt_assert(!zc_std_smap_is_valid_inline(m1), "smap_inl_closed");
    zc_rt_assert(zc_std_smap_put_inline(m1, 1u, 1u) == -9, "smap_inl_closed_put");
    zc_rt_assert(zc_std_smap_len_inline(m1) == 0u, "smap_inl_closed_len");
}

int main(void) {
    test_lifo_array();
    test_bipolar_array();
    test_ring_array();
    test_pack_array();
    test_vm_array();
    test_fbip_and_aux_rstack();
#if ZC_RT_HAVE_STRUCTURED_CONCURRENCY
    test_channels_and_fork_join();
    test_pingpong_backpressure_race();
#endif
    test_bipolar_alignment_16();
    test_alignment_32_lifo_and_bipolar();
    test_any_array_and_vm_free();
    test_contig_views_and_disjoint();
    test_irange_overflow_safety();
    test_simd_and_wire_io();
    test_simd256_and_wire_be();
    test_std_arena_shim();
    test_std_io_uring_shim();
    test_std_dataplane_shim();
    test_std_mmap_shim();
    test_std_vmem_shim();
    test_std_nvme_shim();
    test_std_uma_shim();
    test_std_io_shim();
    test_std_env_shim();
    test_std_fs_shim();
    test_std_time_shim();
    test_std_net_ipv4_tcp_shim();
    test_std_smap_inline_and_concurrent();

    /* Quick FFI dot_i32 sanity check */
    const int32_t a[4] = {1, 2, 3, 4};
    const int32_t b[4] = {10, 20, 30, 40};
    zc_rt_assert(zc_ffi_dot_i32(a, b, 4) == 300, "ffi_dot_i32");

    printf("test_zclang_rt: ALL PASSED\n");
    return 0;
}
