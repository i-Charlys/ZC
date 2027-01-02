/*
 * zclang_std_shim.c — Heapless ISO C11 Standard Library Shim for ZcLang v4.5
 *
 * ZERO dynamic heap allocation (zero malloc/calloc/realloc/free).
 * Fixed static slot pool for OS UDP sockets (thread-safe via C11 atomic_flag).
 * Cross-platform: POSIX (Linux/macOS) and Win32/Winsock2 (#ifdef _WIN32).
 */

#if defined(__linux__)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#elif defined(__APPLE__)
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE
#endif
#elif !defined(_WIN32)
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#endif

#include "zc_syscall_batch.h"
#include "zc_boot_arena.h"
#include "zc_vmem.h"
#include "zc_col.h"
#include "zc_ordered.h"
#include "zc_nvme_ring.h"
#include "zc_dma_uma.h"
#include "zc_parse_f64.h"
#ifndef ZC_SHIM_HAVE_URING_HEADER
#  if !defined(__STDC_NO_ATOMICS__) && !defined(ZC_SHIM_FORCE_NO_URING_HEADER)
#    define ZC_SHIM_HAVE_URING_HEADER 1
#  else
#    define ZC_SHIM_HAVE_URING_HEADER 0
#  endif
#endif
#ifndef ZC_SHIM_HAVE_DATAPLANE_HEADER
#  if !defined(__STDC_NO_ATOMICS__) && !defined(ZC_SHIM_FORCE_NO_DATAPLANE_HEADER)
#    define ZC_SHIM_HAVE_DATAPLANE_HEADER 1
#  else
#    define ZC_SHIM_HAVE_DATAPLANE_HEADER 0
#  endif
#endif
#if ZC_SHIM_HAVE_URING_HEADER
#include "zc_io_uring.h"
#endif
#if ZC_SHIM_HAVE_DATAPLANE_HEADER
#include "zc_dataplane.h"
#endif

#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
typedef SOCKET zc_os_sock_t;
#define ZC_OS_INVALID_SOCK INVALID_SOCKET
#else
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <poll.h>
#include <sched.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>
typedef int zc_os_sock_t;
#define ZC_OS_INVALID_SOCK (-1)
#endif

#define ZC_SHIM_IMPL_TU 1
#include "zclang_std_shim_inline.h"

/* -------------------------------------------------------------------------
 * Forward prototypes matching ZcLang `extern "C"` signatures
 * ------------------------------------------------------------------------- */
uint64_t zc_std_now_ns(void);
void zc_std_print_i64(const char *label, int64_t val);
int64_t zc_std_stdout_write(uint8_t *data, int64_t len);
void zc_std_env_init(int argc, char **argv);
int32_t zc_std_env_args_count(void);
int64_t zc_std_env_arg_copy(int32_t idx, uint8_t *dst, int64_t dst_cap);
void *zc_std_udp_bind_loopback(uint16_t port, int32_t *out_err);
bool zc_std_udp_is_valid(void *sock);
uint16_t zc_std_udp_local_port(void *sock);
int32_t zc_std_udp_set_recv_timeout_ms(void *sock, uint32_t timeout_ms);
int64_t zc_std_udp_send_loopback(void *sock, uint16_t port, uint8_t *data, int64_t len);
int64_t zc_std_udp_recv(void *sock, uint8_t *buf, int64_t cap);
int64_t zc_std_udp_send_batch_loopback(void *sock, uint16_t port, uint8_t *flat_buf,
                                       int64_t flat_len, uint32_t pkt_len, uint32_t count);
int64_t zc_std_udp_recv_batch(void *sock, uint8_t *flat_buf, int64_t flat_len,
                              uint32_t pkt_stride, uint32_t max_count);
void zc_std_udp_close(void *sock);
void *zc_std_arena_reserve(uint64_t bytes, int32_t *out_err);
bool zc_std_arena_is_valid(void *h);
int64_t zc_std_arena_carve_offset(void *h, uint64_t bytes, uint64_t align, int32_t *out_err);
uint8_t *zc_std_arena_carve_ptr(void *h, uint64_t bytes, uint64_t align, int32_t *out_err);
uint64_t zc_std_arena_used(void *h);
uint64_t zc_std_arena_remaining(void *h);
bool zc_std_arena_is_sealed(void *h);
int32_t zc_std_arena_seal(void *h);
void zc_std_arena_release(void *h);
void *zc_std_uring_open(uint32_t entries, bool try_sqpoll, int32_t *out_err);
bool zc_std_uring_is_valid(void *h);
bool zc_std_uring_is_native(void *h);
bool zc_std_uring_is_sqpoll(void *h);
uint32_t zc_std_uring_in_flight(void *h);
int64_t zc_std_uring_send_batch_loopback(void *uh, void *sock_h, uint16_t port,
                                         const uint8_t *flat_buf, int64_t flat_len,
                                         uint32_t pkt_len, uint32_t count);
int64_t zc_std_uring_recv_batch(void *uh, void *sock_h, uint8_t *flat_buf, int64_t flat_len,
                                uint32_t pkt_stride, uint32_t max_count);
int32_t zc_std_uring_close(void *uh);
void *zc_std_umem_open(uint32_t frame_count, uint32_t frame_size, bool coprime_stride, int32_t *out_err);
bool zc_std_umem_is_valid(void *h);
uint32_t zc_std_umem_frame_stride(void *h);
uint32_t zc_std_umem_in_flight(void *h);
uint64_t zc_std_umem_hot_syscalls(void *h);
int64_t zc_std_umem_send_batch(void *h, const uint8_t *flat_buf, int64_t flat_len,
                               uint32_t pkt_len, uint32_t count);
int64_t zc_std_umem_recv_batch(void *h, uint8_t *flat_buf, int64_t flat_len,
                               uint32_t pkt_stride, uint32_t max_count);
int32_t zc_std_umem_close(void *h);
int32_t zc_std_af_xdp_probe_errno(void);
int32_t zc_std_pin_core(uint32_t core_id);
void *zc_std_mmap_open_ro(const uint8_t *path, int64_t path_len, int32_t *out_err);
void *zc_std_mmap_open_rw(const uint8_t *path, int64_t path_len, uint64_t size_bytes, int32_t *out_err);
bool zc_std_mmap_is_valid(void *h);
uint64_t zc_std_mmap_len(void *h);
int64_t zc_std_mmap_read(void *h, uint64_t offset, uint8_t *dst, int64_t dst_len);
int64_t zc_std_mmap_write(void *h, uint64_t offset, const uint8_t *src, int64_t src_len);
int32_t zc_std_mmap_sync(void *h);
void zc_std_mmap_close(void *h);
const uint8_t *zc_std_mmap_static(const uint8_t *path, int64_t path_len, int64_t *out_len, int32_t *out_err);
int64_t zc_std_read_file_into(const uint8_t *path, int64_t path_len, uint8_t *dst, int64_t cap);
void *zc_std_vvec_open(uint64_t reserve_bytes, uint64_t commit_gran, int32_t *out_err);
bool zc_std_vvec_is_valid(void *h);
int32_t zc_std_vvec_push_u64(void *h, uint64_t v);
uint64_t zc_std_vvec_get_u64(void *h, uint64_t idx, int32_t *out_err);
uint64_t zc_std_vvec_len_u64(void *h);
uint64_t zc_std_vvec_base_addr(void *h);
uint64_t zc_std_vvec_committed(void *h);
int32_t zc_std_vvec_decommit(void *h, uint64_t keep_bytes);
void zc_std_vvec_close(void *h);
void *zc_std_tape_open(uint64_t max_nodes, uint64_t str_reserve, int32_t *out_err);
bool zc_std_tape_is_valid(void *h);
uint64_t zc_std_tape_begin_container(void *h, uint8_t kind, int32_t *out_err);
uint64_t zc_std_tape_push_i64(void *h, int64_t v, int32_t *out_err);
int32_t zc_std_tape_end_container(void *h, uint64_t open_idx);
uint64_t zc_std_tape_skip_subtree(void *h, uint64_t idx);
uint64_t zc_std_tape_count_containers_prefix(void *h, uint64_t idx);
uint64_t zc_std_tape_len(void *h);
void zc_std_tape_close(void *h);
void *zc_std_smap_open(uint64_t initial_cap, int32_t *out_err);
bool zc_std_smap_is_valid(void *h);
int32_t zc_std_smap_put(void *h, uint64_t key, uint64_t val);
uint64_t zc_std_smap_get(void *h, uint64_t key, bool *out_found);
bool zc_std_smap_del(void *h, uint64_t key);
uint64_t zc_std_smap_len(void *h);
void zc_std_smap_close(void *h);
void *zc_std_csr_open(uint32_t max_vertices, uint32_t max_edges, int32_t *out_err);
bool zc_std_csr_is_valid(void *h);
int32_t zc_std_csr_build(void *h, uint32_t num_v, const uint32_t *row_off, int64_t row_off_len,
                         const uint32_t *col_tgt, int64_t col_tgt_len,
                         const uint64_t *weights, int64_t weights_len);
int32_t zc_std_csr_tropical_sssp(void *h, uint32_t src, uint64_t *out_dist, int64_t out_dist_len);
void zc_std_csr_close(void *h);
void *zc_std_col_open(uint64_t max_rows, int32_t *out_err);
bool zc_std_col_is_valid(void *h);
int32_t zc_std_col_push(void *h, int64_t v);
int32_t zc_std_col_set(void *h, uint64_t row, int64_t v);
int64_t zc_std_col_get(void *h, uint64_t row, int32_t *out_err);
uint64_t zc_std_col_len(void *h);
int64_t zc_std_col_sum(void *h, int32_t *out_err);
uint64_t zc_std_col_count_gt(void *h, int64_t t);
int32_t zc_std_col_add_all(void *h, int64_t d);
uint64_t zc_std_col_bytes(void *h);
void zc_std_col_close(void *h);
void *zc_std_ordset_open(uint64_t max_keys, int32_t *out_err);
bool zc_std_ordset_is_valid(void *h);
int32_t zc_std_ordset_insert(void *h, int64_t key);
int32_t zc_std_ordset_remove(void *h, int64_t key);
bool zc_std_ordset_contains(void *h, int64_t key);
uint64_t zc_std_ordset_len(void *h);
int64_t zc_std_ordset_ceil(void *h, int64_t key, int32_t *out_err);
int64_t zc_std_ordset_floor(void *h, int64_t key, int32_t *out_err);
uint64_t zc_std_ordset_range(void *h, int64_t lo, int64_t hi, int64_t *out, int64_t room);
uint64_t zc_std_ordset_bytes(void *h);
void zc_std_ordset_close(void *h);
void *zc_std_ordmap_open(uint64_t max_keys, int32_t *out_err);
bool zc_std_ordmap_is_valid(void *h);
int32_t zc_std_ordmap_insert(void *h, int64_t key, int64_t value);
int32_t zc_std_ordmap_remove(void *h, int64_t key);
int32_t zc_std_ordmap_add(void *h, int64_t key, int64_t delta, int64_t *out_sum);
int64_t zc_std_ordmap_get(void *h, int64_t key, int32_t *out_err);
uint64_t zc_std_ordmap_len(void *h);
int64_t zc_std_ordmap_ceil(void *h, int64_t key, int32_t *out_err);
int64_t zc_std_ordmap_floor(void *h, int64_t key, int32_t *out_err);
uint64_t zc_std_ordmap_range(void *h, int64_t lo, int64_t hi, int64_t *keys, int64_t *values,
                             int64_t room);
uint64_t zc_std_ordmap_bytes(void *h);
void zc_std_ordmap_close(void *h);
void *zc_std_nvme_open_ring(uint32_t qd, uint32_t slot_bytes, int32_t *out_err);
bool zc_std_nvme_is_valid(void *h);
bool zc_std_nvme_is_native_uring(void *h);
uint32_t zc_std_nvme_in_flight(void *h);
int32_t zc_std_nvme_close_ring(void *h);
uint32_t zc_std_nvme_little_law_depth(uint64_t ssd_lat_ns, uint64_t calc_ns);
uint32_t zc_std_nvme_gpu_sram_stride(uint32_t cols);
int32_t zc_std_nvme_write_disk_soa(const uint8_t *path, int64_t path_len, uint32_t num_cols,
                                   uint32_t num_rows, const uint64_t *flat_cols,
                                   int64_t flat_cols_len);
uint64_t zc_std_nvme_read_disk_soa_sum(void *ring_h, const uint8_t *path, int64_t path_len,
                                       uint64_t col_mask, uint64_t *out_bytes_read,
                                       int32_t *out_err);
int32_t zc_std_nvme_write_u4_file(const uint8_t *path, int64_t path_len, const uint8_t *nibbles,
                                  int64_t num_weights);
uint64_t zc_std_nvme_stream_dot_u4(void *ring_h, const uint8_t *path, int64_t path_len,
                                   uint64_t num_weights, const uint32_t *acts, int64_t acts_len,
                                   uint64_t *out_disk_bytes, int32_t *out_err);
void *zc_std_uma_open(uint64_t bytes, uint32_t coherency_mode, int32_t *out_err);
bool zc_std_uma_is_valid(void *h);
bool zc_std_uma_is_sealed(void *h);
uint64_t zc_std_uma_len(void *h);
int32_t zc_std_uma_acquire_read(void *h, uint32_t engine_id);
int32_t zc_std_uma_release_read(void *h, uint32_t engine_id);
int32_t zc_std_uma_acquire_write(void *h, uint32_t engine_id);
int32_t zc_std_uma_release_write(void *h, uint32_t engine_id);
int64_t zc_std_uma_write_bytes(void *h, uint64_t off, const uint8_t *src, int64_t src_len);
int64_t zc_std_uma_read_bytes(void *h, uint64_t off, uint8_t *dst, int64_t dst_len);
uint32_t zc_std_uma_sgl_count(void *h, uint64_t off, uint64_t len, uint32_t page_gran,
                              int32_t *out_err);
bool zc_std_uma_verify_disjoint_slices(void *h, const uint64_t *offs, int64_t offs_len,
                                       const uint64_t *lens, int64_t lens_len);
int32_t zc_std_uma_close(void *h);
void *zc_std_tbuf_open(uint64_t slot_bytes, int32_t *out_err);
bool zc_std_tbuf_is_valid(void *h);
int32_t zc_std_tbuf_publish(void *h, const uint8_t *src, int64_t src_len);
int64_t zc_std_tbuf_read_latest(void *h, uint8_t *dst, int64_t dst_len);
void zc_std_tbuf_close(void *h);
void *zc_std_seqlock_open(int32_t *out_err);
bool zc_std_seqlock_is_valid(void *h);
int32_t zc_std_seqlock_write_u64x4(void *h, uint64_t a, uint64_t b, uint64_t c, uint64_t d);
int32_t zc_std_seqlock_read_u64x4(void *h, uint64_t *out4, int64_t out4_len);
void zc_std_seqlock_close(void *h);

static int32_t zc_std_copy_cpath(const uint8_t *path, int64_t path_len, char out_buf[1024]) {
    if (path == NULL || path_len <= 0 || path_len >= 1024) {
        return -22; /* -EINVAL */
    }
    for (int64_t i = 0; i < path_len; ++i) {
        if (path[i] == 0u) {
            return -22; /* -EINVAL: reject embedded NUL */
        }
        out_buf[i] = (char)path[i];
    }
    out_buf[path_len] = '\0';
    return 0;
}

/* =========================================================================
 * std/time.zc — Monotonic nanosecond clock
 * ========================================================================= */

uint64_t zc_std_now_ns(void) {
    return zc_std_now_ns_inline();
}

/* =========================================================================
 * std/io.zc — Heapless stdout I/O
 * ========================================================================= */

void zc_std_print_i64(const char *label, int64_t val) {
    printf("%s: %" PRId64 "\n", (label != NULL) ? label : "(null)", val);
}

int64_t zc_std_stdout_write(uint8_t *data, int64_t len) {
    if (len < 0) {
        return -22; /* -EINVAL */
    }
    if (len == 0) {
        return 0;
    }
    if (data == NULL) {
        return -22;
    }
    size_t n = (size_t)len;
    size_t written = fwrite(data, 1u, n, stdout);
    if (fflush(stdout) != 0) {
        return -5; /* -EIO */
    }
    if (written != n) {
        return -5;
    }
    return (int64_t)written;
}

int64_t zc_std_stderr_write(uint8_t *data, int64_t len) {
    if (len < 0) {
        return -22; /* -EINVAL */
    }
    if (len == 0) {
        return 0;
    }
    if (data == NULL) {
        return -22;
    }
    size_t n = (size_t)len;
    size_t written = fwrite(data, 1u, n, stderr);
    if (fflush(stderr) != 0) {
        return -5; /* -EIO */
    }
    if (written != n) {
        return -5;
    }
    return (int64_t)written;
}

#ifndef _WIN32
/* Both stdin calls go through this buffer, so a program may use them in turn. */
static uint8_t zc_stdin_held[65536];
static size_t zc_stdin_at, zc_stdin_end;
static bool zc_stdin_over; /* the end was seen: do not wait on a terminal again */

/* What is held, or else what one read(2) brings. The caller holds the stdin lock. */
static int64_t zc_stdin_take(uint8_t *buf, size_t cap) {
    if (zc_stdin_at == zc_stdin_end) {
        if (zc_stdin_over) {
            return 0;
        }
        /* a large request is read in place, a small one through the buffer */
        bool direct = cap >= sizeof zc_stdin_held;
        ssize_t got;
        do {
            got = read(STDIN_FILENO, direct ? buf : zc_stdin_held,
                       direct ? cap : sizeof zc_stdin_held);
        } while (got < 0 && errno == EINTR);
        if (got < 0) {
            return -5; /* -EIO */
        }
        if (got == 0) {
            zc_stdin_over = true;
            return 0;
        }
        if (direct) {
            return (int64_t)got;
        }
        zc_stdin_at = 0;
        zc_stdin_end = (size_t)got;
    }
    size_t n = zc_stdin_end - zc_stdin_at;
    if (n > cap) {
        n = cap;
    }
    memcpy(buf, zc_stdin_held + zc_stdin_at, n);
    zc_stdin_at += n;
    return (int64_t)n;
}
#endif

static int64_t zc_stdin_checked(const uint8_t *buf, int64_t cap) {
    if (cap < 0 || (cap > 0 && buf == NULL)) {
        return -22; /* -EINVAL */
    }
    return cap;
}

/* Fills `buf`, short only at the end of the input. */
int64_t zc_std_stdin_read(uint8_t *buf, int64_t cap) {
    if (zc_stdin_checked(buf, cap) <= 0) {
        return zc_stdin_checked(buf, cap);
    }
#ifdef _WIN32
    size_t n = fread(buf, 1u, (size_t)cap, stdin);
    if (n == 0u && ferror(stdin)) {
        return -5; /* -EIO */
    }
    return (int64_t)n;
#else
    int64_t done = 0;
    flockfile(stdin);
    while (done < cap) {
        int64_t got = zc_stdin_take(buf + done, (size_t)(cap - done));
        if (got <= 0) {
            if (done == 0) {
                done = got;
            }
            break;
        }
        done += got;
    }
    funlockfile(stdin);
    return done;
#endif
}

/* Returns what has arrived without waiting to fill `buf`. Windows waits, as above. */
int64_t zc_std_stdin_read_some(uint8_t *buf, int64_t cap) {
#ifdef _WIN32
    return zc_std_stdin_read(buf, cap);
#else
    if (zc_stdin_checked(buf, cap) <= 0) {
        return zc_stdin_checked(buf, cap);
    }
    flockfile(stdin);
    int64_t got = zc_stdin_take(buf, (size_t)cap);
    funlockfile(stdin);
    return got;
#endif
}

/* =========================================================================
 * std/env.zc — Heapless Command-Line Arguments (Zero Allocation)
 * ========================================================================= */

static int g_zc_env_argc = 0;
static char **g_zc_env_argv = NULL;

void zc_std_env_init(int argc, char **argv) {
    if (argc > 0 && argv != NULL) {
        g_zc_env_argc = argc;
        g_zc_env_argv = argv;
    } else {
        g_zc_env_argc = 0;
        g_zc_env_argv = NULL;
    }
}

int32_t zc_std_env_args_count(void) {
    return (int32_t)g_zc_env_argc;
}

int64_t zc_std_env_arg_copy(int32_t idx, uint8_t *dst, int64_t dst_cap) {
    if (idx < 0 || idx >= g_zc_env_argc || g_zc_env_argv == NULL || g_zc_env_argv[idx] == NULL) {
        return -2; /* -ENOENT */
    }
    if (dst_cap < 0 || (dst_cap > 0 && dst == NULL)) {
        return -22; /* -EINVAL */
    }
    const char *s = g_zc_env_argv[idx];
    size_t n = strlen(s);
    if ((uint64_t)n > (uint64_t)dst_cap || (uint64_t)n > (uint64_t)UINT32_MAX) {
        return -34; /* -ERANGE: destination buffer too small */
    }
    if (n > 0u) {
        memcpy(dst, s, n);
    }
    return (int64_t)n;
}

/* =========================================================================
 * std/net.zc — Heapless Loopback UDP Sockets (Static Slot Pool)
 * ========================================================================= */

#ifndef ZC_STD_MAX_UDP_SOCKETS
#define ZC_STD_MAX_UDP_SOCKETS   256u
#endif
#define ZC_STD_IO_RING_POOL_SIZE 8u

typedef struct {
    uint8_t      in_use;
    uint8_t      closing;
    uint16_t     local_port;
    uint32_t     refcnt;
    uint32_t     recv_timeout_ms;
    zc_os_sock_t fd;
#ifndef _WIN32
    int          wake_r;
    int          wake_w;
#endif
} ZcStdUdpSlot;

static ZcStdUdpSlot g_zc_udp_pool[ZC_STD_MAX_UDP_SOCKETS];
static zc_spinlock_t g_zc_udp_lock = ZC_SPINLOCK_INIT;

static ZcIoBatchRing g_zc_io_ring_pool[ZC_STD_IO_RING_POOL_SIZE];
static zc_spinlock_t g_zc_io_ring_locks[ZC_STD_IO_RING_POOL_SIZE] = {
    ZC_SPINLOCK_INIT, ZC_SPINLOCK_INIT, ZC_SPINLOCK_INIT, ZC_SPINLOCK_INIT,
    ZC_SPINLOCK_INIT, ZC_SPINLOCK_INIT, ZC_SPINLOCK_INIT, ZC_SPINLOCK_INIT
};

static unsigned zc_io_ring_pool_acquire(void) {
    for (;;) {
        for (unsigned i = 0u; i < ZC_STD_IO_RING_POOL_SIZE; ++i) {
            if (zc_spinlock_try_lock(&g_zc_io_ring_locks[i])) {
                return i;
            }
        }
#ifdef _WIN32
        SwitchToThread();
#else
        (void)sched_yield();
#endif
    }
}

static void zc_io_ring_pool_release(unsigned idx) {
    zc_spinlock_unlock(&g_zc_io_ring_locks[idx]);
}

static void zc_udp_lock(void) {
    zc_spinlock_lock(&g_zc_udp_lock);
}

static void zc_udp_unlock(void) {
    zc_spinlock_unlock(&g_zc_udp_lock);
}

#ifdef _WIN32
static int g_zc_wsa_ready = 0;

static int zc_wsa_ensure_init(void) {
    if (g_zc_wsa_ready) {
        return 0;
    }
    WSADATA wsa;
    memset(&wsa, 0, sizeof(wsa));
    int rc = WSAStartup(MAKEWORD(2, 2), &wsa);
    if (rc != 0) {
        return -rc;
    }
    g_zc_wsa_ready = 1;
    return 0;
}

static int32_t zc_last_net_err(void) {
    int e = WSAGetLastError();
    return (e > 0) ? (int32_t)(-e) : (int32_t)(-1);
}

static void zc_os_close_sock(zc_os_sock_t fd) {
    if (fd != ZC_OS_INVALID_SOCK) {
        (void)closesocket(fd);
    }
}
#else
static int32_t zc_last_net_err(void) {
    int e = errno;
    return (e > 0) ? (int32_t)(-e) : (int32_t)(-1);
}

static void zc_os_close_sock(zc_os_sock_t fd) {
    if (fd != ZC_OS_INVALID_SOCK) {
        (void)close(fd);
    }
}

static int zc_set_nonblock_cloexec(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) {
        return -1;
    }
    int fdfl = fcntl(fd, F_GETFD, 0);
    if (fdfl >= 0) {
        (void)fcntl(fd, F_SETFD, fdfl | FD_CLOEXEC);
    }
    return 0;
}
#endif

static int zc_udp_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_udp_pool, sizeof(g_zc_udp_pool[0]), ZC_STD_MAX_UDP_SOCKETS);
    if (idx < 0) {
        return -1;
    }
    if (g_zc_udp_pool[(unsigned)idx].in_use && !g_zc_udp_pool[(unsigned)idx].closing) {
        return idx;
    }
    return -1;
}

static int zc_udp_acquire_fd(const void *handle, zc_os_sock_t *out_fd) {
    zc_udp_lock();
    int idx = zc_udp_slot_index_locked(handle);
    if (idx >= 0 && g_zc_udp_pool[(unsigned)idx].fd != ZC_OS_INVALID_SOCK) {
        g_zc_udp_pool[(unsigned)idx].refcnt++;
        *out_fd = g_zc_udp_pool[(unsigned)idx].fd;
    } else {
        idx = -1;
        *out_fd = ZC_OS_INVALID_SOCK;
    }
    zc_udp_unlock();
    return idx;
}

#ifndef _WIN32
static int zc_udp_acquire_recv(const void *handle, zc_os_sock_t *out_fd,
                               int *out_wake_r, uint32_t *out_timeout_ms) {
    zc_udp_lock();
    int idx = zc_udp_slot_index_locked(handle);
    if (idx >= 0 && g_zc_udp_pool[(unsigned)idx].fd != ZC_OS_INVALID_SOCK) {
        ZcStdUdpSlot *slot = &g_zc_udp_pool[(unsigned)idx];
        slot->refcnt++;
        *out_fd = slot->fd;
        *out_wake_r = slot->wake_r;
        *out_timeout_ms = slot->recv_timeout_ms;
    } else {
        idx = -1;
        *out_fd = ZC_OS_INVALID_SOCK;
        *out_wake_r = -1;
        *out_timeout_ms = 0u;
    }
    zc_udp_unlock();
    return idx;
}

static bool zc_udp_is_closing_idx(int idx) {
    zc_udp_lock();
    bool c = (g_zc_udp_pool[(unsigned)idx].closing != 0u);
    zc_udp_unlock();
    return c;
}
#endif

static void zc_udp_release_fd(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_UDP_SOCKETS) {
        return;
    }
    zc_os_sock_t close_fd = ZC_OS_INVALID_SOCK;
#ifndef _WIN32
    int close_wake_r = -1;
    int close_wake_w = -1;
#endif
    zc_udp_lock();
    ZcStdUdpSlot *slot = &g_zc_udp_pool[(unsigned)idx];
    if (slot->refcnt > 0u) {
        slot->refcnt--;
    }
    if (slot->closing && slot->refcnt == 0u) {
        close_fd = slot->fd;
        slot->fd = ZC_OS_INVALID_SOCK;
#ifndef _WIN32
        close_wake_r = slot->wake_r;
        close_wake_w = slot->wake_w;
        slot->wake_r = -1;
        slot->wake_w = -1;
#endif
        slot->local_port = 0u;
        slot->recv_timeout_ms = 0u;
        slot->closing = 0u;
        slot->in_use = 0u;
    }
    zc_udp_unlock();
#ifndef _WIN32
    if (close_wake_w >= 0) {
        (void)close(close_wake_w);
    }
    if (close_wake_r >= 0) {
        (void)close(close_wake_r);
    }
#endif
    if (close_fd != ZC_OS_INVALID_SOCK) {
        zc_os_close_sock(close_fd);
    }
}

void *zc_std_udp_bind_loopback(uint16_t port, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }

#ifdef _WIN32
    zc_udp_lock();
    int wsa_rc = zc_wsa_ensure_init();
    zc_udp_unlock();
    if (wsa_rc != 0) {
        if (out_err != NULL) {
            *out_err = (int32_t)wsa_rc;
        }
        return NULL;
    }
#endif

    zc_os_sock_t fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd == ZC_OS_INVALID_SOCK) {
        if (out_err != NULL) {
            *out_err = zc_last_net_err();
        }
        return NULL;
    }

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons(port);
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    if (bind(fd, (const struct sockaddr *)&addr, (socklen_t)sizeof(addr)) != 0) {
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        if (out_err != NULL) {
            *out_err = err;
        }
        return NULL;
    }

    struct sockaddr_in bound;
    memset(&bound, 0, sizeof(bound));
    socklen_t blen = (socklen_t)sizeof(bound);
    if (getsockname(fd, (struct sockaddr *)&bound, &blen) != 0) {
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        if (out_err != NULL) {
            *out_err = err;
        }
        return NULL;
    }

    uint16_t local_port = ntohs(bound.sin_port);

#ifndef _WIN32
    int wake_pipe[2] = { -1, -1 };
    if (pipe(wake_pipe) != 0) {
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        if (out_err != NULL) {
            *out_err = err;
        }
        return NULL;
    }
    if (zc_set_nonblock_cloexec(wake_pipe[0]) != 0 ||
        zc_set_nonblock_cloexec(wake_pipe[1]) != 0) {
        int32_t err = zc_last_net_err();
        (void)close(wake_pipe[0]);
        (void)close(wake_pipe[1]);
        zc_os_close_sock(fd);
        if (out_err != NULL) {
            *out_err = err;
        }
        return NULL;
    }
#endif

    zc_udp_lock();
    int slot = -1;
    for (unsigned i = 0u; i < ZC_STD_MAX_UDP_SOCKETS; ++i) {
        if (!g_zc_udp_pool[i].in_use) {
            g_zc_udp_pool[i].in_use = 1u;
            g_zc_udp_pool[i].closing = 0u;
            g_zc_udp_pool[i].refcnt = 0u;
            g_zc_udp_pool[i].recv_timeout_ms = 0u;
            g_zc_udp_pool[i].fd = fd;
            g_zc_udp_pool[i].local_port = local_port;
#ifndef _WIN32
            g_zc_udp_pool[i].wake_r = wake_pipe[0];
            g_zc_udp_pool[i].wake_w = wake_pipe[1];
#endif
            slot = (int)i;
            break;
        }
    }
    zc_udp_unlock();

    if (slot < 0) {
#ifndef _WIN32
        (void)close(wake_pipe[0]);
        (void)close(wake_pipe[1]);
#endif
        zc_os_close_sock(fd);
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static socket pool exhausted */
        }
        return NULL;
    }

    return (void *)&g_zc_udp_pool[(unsigned)slot];
}

bool zc_std_udp_is_valid(void *sock) {
    zc_udp_lock();
    int idx = zc_udp_slot_index_locked(sock);
    zc_udp_unlock();
    return idx >= 0;
}

uint16_t zc_std_udp_local_port(void *sock) {
    zc_udp_lock();
    int idx = zc_udp_slot_index_locked(sock);
    uint16_t p = (idx >= 0) ? g_zc_udp_pool[(unsigned)idx].local_port : 0u;
    zc_udp_unlock();
    return p;
}

int32_t zc_std_udp_set_recv_timeout_ms(void *sock, uint32_t timeout_ms) {
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_udp_acquire_fd(sock, &fd);
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }
    int32_t rc = 0;
#ifdef _WIN32
    DWORD tv_ms = (DWORD)timeout_ms;
    if (setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, (const char *)&tv_ms, (int)sizeof(tv_ms)) != 0) {
        rc = zc_last_net_err();
    }
#else
    struct timeval tv;
    memset(&tv, 0, sizeof(tv));
    tv.tv_sec = (time_t)(timeout_ms / 1000u);
    tv.tv_usec = (suseconds_t)((timeout_ms % 1000u) * 1000u);
    if (setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, (socklen_t)sizeof(tv)) != 0) {
        rc = zc_last_net_err();
    }
#endif
    if (rc == 0) {
        zc_udp_lock();
        g_zc_udp_pool[(unsigned)idx].recv_timeout_ms = timeout_ms;
        zc_udp_unlock();
    }
    zc_udp_release_fd(idx);
    return rc;
}

int64_t zc_std_udp_send_loopback(void *sock, uint16_t port, uint8_t *data, int64_t len) {
    if (port == 0u || len < 0 || len > 65507 || (len > 0 && data == NULL)) {
        return -22; /* -EINVAL */
    }
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_udp_acquire_fd(sock, &fd);
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }

    struct sockaddr_in dst;
    memset(&dst, 0, sizeof(dst));
    dst.sin_family = AF_INET;
    dst.sin_port = htons(port);
    dst.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    uint8_t dummy = 0u;
    const void *send_ptr = (len > 0) ? (const void *)data : (const void *)&dummy;
    int64_t result = 0;
#ifdef _WIN32
    int sent = sendto(fd, (const char *)send_ptr, (int)len, 0,
                      (const struct sockaddr *)&dst, (int)sizeof(dst));
    if (sent == SOCKET_ERROR) {
        result = (int64_t)zc_last_net_err();
    } else {
        result = (int64_t)sent;
    }
#else
    ssize_t sent = sendto(fd, send_ptr, (size_t)len, 0,
                          (const struct sockaddr *)&dst, (socklen_t)sizeof(dst));
    if (sent < 0) {
        result = (int64_t)zc_last_net_err();
    } else {
        result = (int64_t)sent;
    }
#endif
    zc_udp_release_fd(idx);
    return result;
}

int64_t zc_std_udp_recv(void *sock, uint8_t *buf, int64_t cap) {
    if (cap <= 0 || buf == NULL) {
        return -22; /* -EINVAL */
    }
    int64_t eff_cap = (cap > 65535) ? 65535 : cap;
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
#ifdef _WIN32
    int idx = zc_udp_acquire_fd(sock, &fd);
#else
    int wake_r = -1;
    uint32_t timeout_ms = 0u;
    int idx = zc_udp_acquire_recv(sock, &fd, &wake_r, &timeout_ms);
#endif
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }

    struct sockaddr_in src;
    memset(&src, 0, sizeof(src));
    socklen_t slen = (socklen_t)sizeof(src);
    int64_t result = 0;
#ifdef _WIN32
    int got = recvfrom(fd, (char *)buf, (int)eff_cap, 0,
                       (struct sockaddr *)&src, &slen);
    if (got == SOCKET_ERROR) {
        result = (int64_t)zc_last_net_err();
    } else {
        result = (int64_t)got;
    }
#else
    /* Hot-path: try non-blocking recvfrom() first (1 syscall, 0 poll/clock_gettime)
     * before falling back to poll(fd + wake_pipe) for blocking/timeout/close-safety. */
    if (!zc_udp_is_closing_idx(idx)) {
        slen = (socklen_t)sizeof(src);
        ssize_t fast_got = recvfrom(fd, (void *)buf, (size_t)eff_cap, MSG_DONTWAIT,
                                    (struct sockaddr *)&src, &slen);
        if (fast_got >= 0) {
            zc_udp_release_fd(idx);
            return (int64_t)fast_got;
        }
        int fe = errno;
        if (fe != EAGAIN && fe != EWOULDBLOCK && fe != EINTR) {
            zc_udp_release_fd(idx);
            return (fe > 0) ? (int64_t)(-fe) : (int64_t)(-1);
        }
    }

    uint64_t deadline_ns = 0u;
    if (timeout_ms > 0u) {
        uint64_t now_ns = zc_std_now_ns();
        uint64_t add_ns = (uint64_t)timeout_ms * UINT64_C(1000000);
        deadline_ns = (now_ns <= UINT64_MAX - add_ns) ? (now_ns + add_ns) : UINT64_MAX;
    }

    for (;;) {
        if (zc_udp_is_closing_idx(idx)) {
            result = -9; /* -EBADF */
            break;
        }

        int poll_ms = -1;
        if (timeout_ms > 0u) {
            uint64_t now_ns = zc_std_now_ns();
            if (now_ns >= deadline_ns) {
                result = -11; /* -EAGAIN */
                break;
            }
            uint64_t rem_ns = deadline_ns - now_ns;
            uint64_t rem_ms = (rem_ns + UINT64_C(999999)) / UINT64_C(1000000);
            poll_ms = (rem_ms > (uint64_t)INT_MAX) ? INT_MAX : (int)rem_ms;
        }

        struct pollfd pfds[2];
        pfds[0].fd = fd;
        pfds[0].events = POLLIN;
        pfds[0].revents = 0;
        pfds[1].fd = wake_r;
        pfds[1].events = POLLIN;
        pfds[1].revents = 0;

        int prc = poll(pfds, (nfds_t)((wake_r >= 0) ? 2u : 1u), poll_ms);
        if (prc < 0) {
            if (errno == EINTR) {
                continue;
            }
            result = (int64_t)zc_last_net_err();
            break;
        }
        if (prc == 0) {
            result = -11; /* -EAGAIN (timeout) */
            break;
        }
        if (wake_r >= 0 && (pfds[1].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) != 0) {
            result = -9; /* -EBADF (closed concurrently) */
            break;
        }
        if ((pfds[0].revents & POLLNVAL) != 0) {
            result = -9; /* -EBADF */
            break;
        }
        if ((pfds[0].revents & (POLLIN | POLLERR | POLLHUP)) != 0) {
            slen = (socklen_t)sizeof(src);
            ssize_t got = recvfrom(fd, (void *)buf, (size_t)eff_cap, MSG_DONTWAIT,
                                   (struct sockaddr *)&src, &slen);
            if (got < 0) {
                int e = errno;
                if (e == EINTR || e == EAGAIN || e == EWOULDBLOCK) {
                    continue;
                }
                result = (e > 0) ? (int64_t)(-e) : (int64_t)(-1);
                break;
            }
            result = (int64_t)got;
            break;
        }
    }
#endif
    zc_udp_release_fd(idx);
    return result;
}

int64_t zc_std_udp_send_batch_loopback(void *sock, uint16_t port, uint8_t *flat_buf,
                                       int64_t flat_len, uint32_t pkt_len, uint32_t count) {
    if (port == 0u || flat_len < 0 || pkt_len > ZC_IO_MAX_PKT_BYTES) {
        return -22; /* -EINVAL */
    }
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_udp_acquire_fd(sock, &fd);
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }
    if (count == 0u) {
        zc_udp_release_fd(idx);
        return 0;
    }
    uint64_t total_bytes = (uint64_t)pkt_len * (uint64_t)count;
    if (total_bytes > (uint64_t)flat_len) {
        zc_udp_release_fd(idx);
        return -22; /* -EINVAL */
    }
    if (pkt_len > 0u && flat_buf == NULL) {
        zc_udp_release_fd(idx);
        return -22; /* -EINVAL */
    }

    struct sockaddr_in dst;
    memset(&dst, 0, sizeof(dst));
    dst.sin_family = AF_INET;
    dst.sin_port = htons(port);
    dst.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    uint32_t sent_total = 0u;
    ZcIoStatus last_st = ZC_IO_OK;
    int32_t saved_err = -1;

    unsigned ring_idx = zc_io_ring_pool_acquire();
    ZcIoBatchRing *ring = &g_zc_io_ring_pool[ring_idx];
    while (sent_total < count) {
        uint32_t rem = count - sent_total;
        uint32_t chunk = (rem > ZC_IO_MAX_BATCH) ? ZC_IO_MAX_BATCH : rem;

        last_st = zc_io_ring_init(ring);
        if (last_st != ZC_IO_OK) {
            saved_err = zc_last_net_err();
            break;
        }
        for (uint32_t i = 0u; i < chunk; ++i) {
            const uint8_t *pkt_ptr =
                (pkt_len > 0u) ? (flat_buf + (size_t)(sent_total + i) * (size_t)pkt_len) : NULL;
            last_st = zc_io_ring_stage_tx(ring, i, pkt_ptr, (size_t)pkt_len);
            if (last_st != ZC_IO_OK) {
                saved_err = -22;
                break;
            }
        }
        if (last_st != ZC_IO_OK) {
            (void)zc_io_ring_close(ring);
            break;
        }

        uint32_t chunk_sent = 0u;
        uint32_t chunk_syscalls = 0u;
        last_st = zc_io_ring_submit_tx_batch(
            ring,
            fd,
            (const struct sockaddr *)&dst,
            (socklen_t)sizeof(dst),
            &chunk_sent,
            &chunk_syscalls
        );
        if (last_st != ZC_IO_OK) {
            saved_err = zc_last_net_err();
        }
        (void)chunk_syscalls;
        (void)zc_io_ring_close(ring);
        sent_total += chunk_sent;
        if (last_st != ZC_IO_OK || chunk_sent < chunk) {
            break;
        }
    }
    zc_io_ring_pool_release(ring_idx);
    zc_udp_release_fd(idx);

    if (sent_total == 0u && last_st != ZC_IO_OK) {
        return (int64_t)saved_err;
    }
    return (int64_t)sent_total;
}

int64_t zc_std_udp_recv_batch(void *sock, uint8_t *flat_buf, int64_t flat_len,
                              uint32_t pkt_stride, uint32_t max_count) {
    if (flat_len < 0) {
        return -22; /* -EINVAL */
    }
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_udp_acquire_fd(sock, &fd);
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }
    if (max_count == 0u) {
        zc_udp_release_fd(idx);
        return 0;
    }
    if (pkt_stride == 0u || flat_buf == NULL) {
        zc_udp_release_fd(idx);
        return -22; /* -EINVAL */
    }
    uint64_t total_cap = (uint64_t)pkt_stride * (uint64_t)max_count;
    if (total_cap > (uint64_t)flat_len) {
        zc_udp_release_fd(idx);
        return -22; /* -EINVAL */
    }

    uint32_t recvd_total = 0u;
    ZcIoStatus last_st = ZC_IO_OK;
    int32_t saved_err = -1;

    unsigned ring_idx = zc_io_ring_pool_acquire();
    ZcIoBatchRing *ring = &g_zc_io_ring_pool[ring_idx];
    while (recvd_total < max_count) {
        uint32_t rem = max_count - recvd_total;
        uint32_t chunk = (rem > ZC_IO_MAX_BATCH) ? ZC_IO_MAX_BATCH : rem;

        last_st = zc_io_ring_init(ring);
        if (last_st != ZC_IO_OK) {
            saved_err = zc_last_net_err();
            break;
        }
        uint16_t lens[ZC_IO_MAX_BATCH];
        uint32_t got = 0u;
        uint32_t syscalls = 0u;
        last_st = zc_io_ring_recv_batch(ring, fd, chunk, lens, &got, &syscalls);
        if (last_st != ZC_IO_OK) {
            saved_err = zc_last_net_err();
        }
        (void)syscalls;
        for (uint32_t i = 0u; i < got; ++i) {
            size_t plen = (size_t)lens[i];
            size_t copy_len = (plen < (size_t)pkt_stride) ? plen : (size_t)pkt_stride;
            uint8_t *slot_dst = flat_buf + (size_t)(recvd_total + i) * (size_t)pkt_stride;
            if (copy_len > 0u) {
                memcpy(slot_dst, ring->pkts[i], copy_len);
            }
            if (copy_len < (size_t)pkt_stride) {
                memset(slot_dst + copy_len, 0, (size_t)pkt_stride - copy_len);
            }
        }
        (void)zc_io_ring_close(ring);
        recvd_total += got;
        if (last_st != ZC_IO_OK || got < chunk) {
            break;
        }
    }
    zc_io_ring_pool_release(ring_idx);
    zc_udp_release_fd(idx);

    if (recvd_total == 0u && last_st != ZC_IO_OK) {
        return (int64_t)saved_err;
    }
    return (int64_t)recvd_total;
}

void zc_std_udp_close(void *sock) {
    zc_udp_lock();
    int idx = zc_udp_slot_index_locked(sock);
    zc_os_sock_t close_fd = ZC_OS_INVALID_SOCK;
    zc_os_sock_t shutdown_fd = ZC_OS_INVALID_SOCK;
    int shutdown_idx = -1;
#ifndef _WIN32
    int close_wake_r = -1;
    int close_wake_w = -1;
    int signal_wake_w = -1;
#endif
    if (idx >= 0) {
        ZcStdUdpSlot *slot = &g_zc_udp_pool[(unsigned)idx];
        slot->closing = 1u;
        if (slot->refcnt == 0u) {
            close_fd = slot->fd;
            slot->fd = ZC_OS_INVALID_SOCK;
#ifndef _WIN32
            close_wake_r = slot->wake_r;
            close_wake_w = slot->wake_w;
            slot->wake_r = -1;
            slot->wake_w = -1;
#endif
            slot->local_port = 0u;
            slot->recv_timeout_ms = 0u;
            slot->closing = 0u;
            slot->in_use = 0u;
        } else {
            /* Hold a temporary ref while signaling wake pipe & calling shutdown so fds cannot be closed/reused mid-op */
            slot->refcnt++;
            shutdown_fd = slot->fd;
            shutdown_idx = idx;
#ifndef _WIN32
            signal_wake_w = slot->wake_w;
            slot->wake_w = -1;
#endif
        }
    }
    zc_udp_unlock();
#ifndef _WIN32
    if (signal_wake_w >= 0) {
        uint8_t wake_byte = 1u;
        ssize_t wr = write(signal_wake_w, &wake_byte, 1u);
        (void)wr;
        (void)close(signal_wake_w);
    }
#endif
    if (shutdown_fd != ZC_OS_INVALID_SOCK) {
#ifdef _WIN32
        (void)shutdown(shutdown_fd, SD_BOTH);
#else
        (void)shutdown(shutdown_fd, SHUT_RDWR);
#endif
        zc_udp_release_fd(shutdown_idx);
    }
#ifndef _WIN32
    if (close_wake_w >= 0) {
        (void)close(close_wake_w);
    }
    if (close_wake_r >= 0) {
        (void)close(close_wake_r);
    }
#endif
    if (close_fd != ZC_OS_INVALID_SOCK) {
        zc_os_close_sock(close_fd);
    }
}

/* =========================================================================
 * std/arena.zc — Single-Boot OS-Reserved Static Arena (Fixed Slot Pool)
 * ========================================================================= */

#ifndef ZC_STD_MAX_BOOT_ARENAS
#define ZC_STD_MAX_BOOT_ARENAS 64u
#endif

typedef struct {
    uint8_t     in_use;
    ZcBootArena arena;
} ZcStdArenaSlot;

static ZcStdArenaSlot g_zc_arena_pool[ZC_STD_MAX_BOOT_ARENAS];
static zc_spinlock_t g_zc_arena_lock = ZC_SPINLOCK_INIT;

static int32_t zc_arena_status_to_errno(ZcBootArenaStatus st) {
    switch (st) {
        case ZC_BOOT_ARENA_OK:              return 0;
        case ZC_BOOT_ARENA_ERR_INVALID_ARG: return -22; /* -EINVAL */
        case ZC_BOOT_ARENA_ERR_OVERFLOW:    return -75; /* -EOVERFLOW */
        case ZC_BOOT_ARENA_ERR_OS_ALLOC:    return -12; /* -ENOMEM */
        case ZC_BOOT_ARENA_ERR_OS_FREE:     return -5;  /* -EIO */
        case ZC_BOOT_ARENA_ERR_SEALED:      return -1;  /* -EPERM */
        case ZC_BOOT_ARENA_ERR_OOM:         return -12; /* -ENOMEM */
        default:                            return -22;
    }
}

static int zc_arena_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_arena_pool, sizeof(g_zc_arena_pool[0]), ZC_STD_MAX_BOOT_ARENAS);
    if (idx >= 0 && g_zc_arena_pool[(unsigned)idx].in_use) {
        return idx;
    }
    return -1;
}

void *zc_std_arena_reserve(uint64_t bytes, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (bytes == 0u || bytes > (uint64_t)SIZE_MAX) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    ZcBootArena tmp;
    ZcBootArenaStatus st = zc_boot_arena_reserve(&tmp, (size_t)bytes);
    if (st != ZC_BOOT_ARENA_OK) {
        if (out_err != NULL) {
            *out_err = zc_arena_status_to_errno(st);
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_arena_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_BOOT_ARENAS; ++i) {
        if (!g_zc_arena_pool[i].in_use) {
            g_zc_arena_pool[i].in_use = 1u;
            g_zc_arena_pool[i].arena = tmp;
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_arena_lock);

    if (slot < 0) {
        (void)zc_boot_arena_release(&tmp);
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static arena pool exhausted */
        }
        return NULL;
    }
    return (void *)&g_zc_arena_pool[(unsigned)slot];
}

bool zc_std_arena_is_valid(void *h) {
    zc_spinlock_lock(&g_zc_arena_lock);
    int idx = zc_arena_slot_index_locked(h);
    bool ok = (idx >= 0) && zc_boot_arena_is_reserved(&g_zc_arena_pool[(unsigned)idx].arena);
    zc_spinlock_unlock(&g_zc_arena_lock);
    return ok;
}

int64_t zc_std_arena_carve_offset(void *h, uint64_t bytes, uint64_t align, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (bytes == 0u || bytes > (uint64_t)SIZE_MAX || align > (uint64_t)SIZE_MAX) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return -1;
    }

    int32_t err = 0;
    int64_t off_out = -1;

    zc_spinlock_lock(&g_zc_arena_lock);
    int idx = zc_arena_slot_index_locked(h);
    if (idx < 0 || !zc_boot_arena_is_reserved(&g_zc_arena_pool[(unsigned)idx].arena)) {
        err = -9; /* -EBADF */
    } else {
        ZcBootArena *a = &g_zc_arena_pool[(unsigned)idx].arena;
        if (a->sealed) {
            err = -1; /* -EPERM */
        } else if (align != 0u && !zc_boot_arena_is_pow2((size_t)align)) {
            err = -22; /* -EINVAL */
        } else {
            void *p = zc_boot_arena_carve(a, (size_t)bytes, (size_t)align);
            if (p == NULL) {
                err = -12; /* -ENOMEM */
            } else {
                size_t off = (size_t)((const uint8_t *)p - a->base);
                if ((uint64_t)off > (uint64_t)INT64_MAX) {
                    err = -75; /* -EOVERFLOW */
                } else {
                    off_out = (int64_t)off;
                }
            }
        }
    }
    zc_spinlock_unlock(&g_zc_arena_lock);

    if (out_err != NULL) {
        *out_err = err;
    }
    return off_out;
}

uint8_t *zc_std_arena_carve_ptr(void *h, uint64_t bytes, uint64_t align, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (bytes == 0u || bytes > (uint64_t)SIZE_MAX || align > (uint64_t)SIZE_MAX) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    int32_t err = 0;
    uint8_t *ptr_out = NULL;

    zc_spinlock_lock(&g_zc_arena_lock);
    int idx = zc_arena_slot_index_locked(h);
    if (idx < 0 || !zc_boot_arena_is_reserved(&g_zc_arena_pool[(unsigned)idx].arena)) {
        err = -9; /* -EBADF */
    } else {
        ZcBootArena *a = &g_zc_arena_pool[(unsigned)idx].arena;
        if (a->sealed) {
            err = -1; /* -EPERM */
        } else if (align != 0u && !zc_boot_arena_is_pow2((size_t)align)) {
            err = -22; /* -EINVAL */
        } else {
            void *p = zc_boot_arena_carve(a, (size_t)bytes, (size_t)align);
            if (p == NULL) {
                err = -12; /* -ENOMEM */
            } else {
                ptr_out = (uint8_t *)p;
            }
        }
    }
    zc_spinlock_unlock(&g_zc_arena_lock);

    if (out_err != NULL) {
        *out_err = err;
    }
    return ptr_out;
}

uint64_t zc_std_arena_used(void *h) {
    zc_spinlock_lock(&g_zc_arena_lock);
    int idx = zc_arena_slot_index_locked(h);
    uint64_t used = (idx >= 0) ? (uint64_t)zc_boot_arena_used(&g_zc_arena_pool[(unsigned)idx].arena) : 0u;
    zc_spinlock_unlock(&g_zc_arena_lock);
    return used;
}

uint64_t zc_std_arena_remaining(void *h) {
    zc_spinlock_lock(&g_zc_arena_lock);
    int idx = zc_arena_slot_index_locked(h);
    uint64_t rem = (idx >= 0) ? (uint64_t)zc_boot_arena_remaining(&g_zc_arena_pool[(unsigned)idx].arena) : 0u;
    zc_spinlock_unlock(&g_zc_arena_lock);
    return rem;
}

bool zc_std_arena_is_sealed(void *h) {
    zc_spinlock_lock(&g_zc_arena_lock);
    int idx = zc_arena_slot_index_locked(h);
    bool sealed = (idx >= 0) && zc_boot_arena_is_sealed(&g_zc_arena_pool[(unsigned)idx].arena);
    zc_spinlock_unlock(&g_zc_arena_lock);
    return sealed;
}

int32_t zc_std_arena_seal(void *h) {
    zc_spinlock_lock(&g_zc_arena_lock);
    int idx = zc_arena_slot_index_locked(h);
    int32_t rc = -9; /* -EBADF */
    if (idx >= 0) {
        rc = zc_arena_status_to_errno(zc_boot_arena_seal(&g_zc_arena_pool[(unsigned)idx].arena));
    }
    zc_spinlock_unlock(&g_zc_arena_lock);
    return rc;
}

void zc_std_arena_release(void *h) {
    ZcBootArena tmp;
    memset(&tmp, 0, sizeof(tmp));
    bool had_slot = false;

    zc_spinlock_lock(&g_zc_arena_lock);
    int idx = zc_arena_slot_index_locked(h);
    if (idx >= 0) {
        tmp = g_zc_arena_pool[(unsigned)idx].arena;
        memset(&g_zc_arena_pool[(unsigned)idx], 0, sizeof(ZcStdArenaSlot));
        had_slot = true;
    }
    zc_spinlock_unlock(&g_zc_arena_lock);

    if (had_slot) {
        (void)zc_boot_arena_release(&tmp);
    }
}

/* =========================================================================
 * std/io_uring.zc — Zero-Malloc io_uring Batched UDP Shim (Fixed Slot Pool)
 * ========================================================================= */

#ifndef ZC_STD_MAX_URINGS
#define ZC_STD_MAX_URINGS 64u
#endif

typedef struct {
    uint8_t       in_use;
    uint8_t       ready;
    uint32_t      refcnt;
    zc_spinlock_t op_lock;
#if ZC_SHIM_HAVE_URING_HEADER
    ZcIoUring     ring;
#else
    ZcIoBatchRing ring;
#endif
} ZcStdUringSlot;

static ZcStdUringSlot g_zc_uring_pool[ZC_STD_MAX_URINGS];
static zc_spinlock_t g_zc_uring_pool_lock = ZC_SPINLOCK_INIT;

#if ZC_SHIM_HAVE_URING_HEADER
static int32_t zc_uring_status_to_errno(ZcUringStatus st) {
    switch (st) {
        case ZC_URING_OK:                 return 0;
        case ZC_URING_ERR_INVALID_ARG:    return -22; /* -EINVAL */
        case ZC_URING_ERR_CLOSED:         return -9;  /* -EBADF */
        case ZC_URING_ERR_OOB_SLOT:       return -22; /* -EINVAL */
        case ZC_URING_ERR_PKT_TOO_LARGE:  return -90; /* -EMSGSIZE */
        case ZC_URING_ERR_SLOT_IN_FLIGHT: return -16; /* -EBUSY */
        case ZC_URING_ERR_SLOT_STAGED:    return -16; /* -EBUSY */
        case ZC_URING_ERR_IN_FLIGHT:      return -16; /* -EBUSY */
        case ZC_URING_ERR_SYSCALL:        return -5;  /* -EIO */
        case ZC_URING_ERR_MMAP:           return -12; /* -ENOMEM */
        default:                          return -22;
    }
}
#else
static void zc_shim_io_ring_reclaim_all_completed(ZcIoBatchRing *ring) {
    if (ring == NULL || !ring->region_open) {
        return;
    }
    for (uint32_t s = 0u; s < ZC_IO_MAX_BATCH; ++s) {
        if (ring->slot_state[s] == ZC_IO_COMPLETED) {
            (void)zc_io_ring_reclaim_slot(ring, s);
        }
    }
}
#endif

static int zc_uring_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_uring_pool, sizeof(g_zc_uring_pool[0]), ZC_STD_MAX_URINGS);
    if (idx >= 0 && g_zc_uring_pool[(unsigned)idx].in_use && g_zc_uring_pool[(unsigned)idx].ready) {
        return idx;
    }
    return -1;
}

static int zc_uring_acquire_slot(const void *handle) {
    zc_spinlock_lock(&g_zc_uring_pool_lock);
    int idx = zc_uring_slot_index_locked(handle);
    if (idx >= 0) {
        g_zc_uring_pool[(unsigned)idx].refcnt++;
    }
    zc_spinlock_unlock(&g_zc_uring_pool_lock);
    return idx;
}

static void zc_uring_release_slot(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_URINGS) {
        return;
    }
    zc_spinlock_lock(&g_zc_uring_pool_lock);
    if (g_zc_uring_pool[(unsigned)idx].refcnt > 0u) {
        g_zc_uring_pool[(unsigned)idx].refcnt--;
    }
    zc_spinlock_unlock(&g_zc_uring_pool_lock);
}

void *zc_std_uring_open(uint32_t entries, bool try_sqpoll, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (entries == 0u) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_uring_pool_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_URINGS; ++i) {
        if (!g_zc_uring_pool[i].in_use) {
            g_zc_uring_pool[i].in_use = 1u;
            g_zc_uring_pool[i].ready = 0u;
            g_zc_uring_pool[i].refcnt = 0u;
            zc_spinlock_unlock(&g_zc_uring_pool[i].op_lock);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_uring_pool_lock);

    if (slot < 0) {
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static io_uring slot pool exhausted */
        }
        return NULL;
    }

#if ZC_SHIM_HAVE_URING_HEADER
    ZcUringStatus st = zc_uring_init(&g_zc_uring_pool[(unsigned)slot].ring, entries, try_sqpoll);
    if (st != ZC_URING_OK) {
        int32_t err = (g_zc_uring_pool[(unsigned)slot].ring.last_setup_errno > 0)
                          ? (int32_t)(-g_zc_uring_pool[(unsigned)slot].ring.last_setup_errno)
                          : zc_uring_status_to_errno(st);
        zc_spinlock_lock(&g_zc_uring_pool_lock);
        g_zc_uring_pool[(unsigned)slot].in_use = 0u;
        g_zc_uring_pool[(unsigned)slot].ready = 0u;
        zc_spinlock_unlock(&g_zc_uring_pool_lock);
        if (out_err != NULL) {
            *out_err = err;
        }
        return NULL;
    }
#else
    (void)try_sqpoll;
    ZcIoStatus st = zc_io_ring_init(&g_zc_uring_pool[(unsigned)slot].ring);
    if (st != ZC_IO_OK) {
        zc_spinlock_lock(&g_zc_uring_pool_lock);
        g_zc_uring_pool[(unsigned)slot].in_use = 0u;
        g_zc_uring_pool[(unsigned)slot].ready = 0u;
        zc_spinlock_unlock(&g_zc_uring_pool_lock);
        if (out_err != NULL) {
            *out_err = -22;
        }
        return NULL;
    }
#endif

    zc_spinlock_lock(&g_zc_uring_pool_lock);
    g_zc_uring_pool[(unsigned)slot].ready = 1u;
    zc_spinlock_unlock(&g_zc_uring_pool_lock);

    return (void *)&g_zc_uring_pool[(unsigned)slot];
}

bool zc_std_uring_is_valid(void *h) {
    zc_spinlock_lock(&g_zc_uring_pool_lock);
    int idx = zc_uring_slot_index_locked(h);
#if ZC_SHIM_HAVE_URING_HEADER
    bool ok = (idx >= 0) && g_zc_uring_pool[(unsigned)idx].ring.open;
#else
    bool ok = (idx >= 0) && g_zc_uring_pool[(unsigned)idx].ring.region_open;
#endif
    zc_spinlock_unlock(&g_zc_uring_pool_lock);
    return ok;
}

bool zc_std_uring_is_native(void *h) {
    int idx = zc_uring_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    ZcStdUringSlot *slot = &g_zc_uring_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->op_lock);
#if ZC_SHIM_HAVE_URING_HEADER
    bool is_nat = slot->ring.open && slot->ring.using_io_uring;
#else
    bool is_nat = false;
#endif
    zc_spinlock_unlock(&slot->op_lock);
    zc_uring_release_slot(idx);
    return is_nat;
}

bool zc_std_uring_is_sqpoll(void *h) {
    int idx = zc_uring_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    ZcStdUringSlot *slot = &g_zc_uring_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->op_lock);
#if ZC_SHIM_HAVE_URING_HEADER
    bool is_sq = slot->ring.open && slot->ring.sqpoll_active;
#else
    bool is_sq = false;
#endif
    zc_spinlock_unlock(&slot->op_lock);
    zc_uring_release_slot(idx);
    return is_sq;
}

uint32_t zc_std_uring_in_flight(void *h) {
    int idx = zc_uring_acquire_slot(h);
    if (idx < 0) {
        return 0u;
    }
    ZcStdUringSlot *slot = &g_zc_uring_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->op_lock);
#if ZC_SHIM_HAVE_URING_HEADER
    uint32_t inflight = slot->ring.open ? slot->ring.in_flight : 0u;
#else
    uint32_t inflight = slot->ring.region_open ? slot->ring.in_flight : 0u;
#endif
    zc_spinlock_unlock(&slot->op_lock);
    zc_uring_release_slot(idx);
    return inflight;
}

int64_t zc_std_uring_send_batch_loopback(void *uh, void *sock_h, uint16_t port,
                                         const uint8_t *flat_buf, int64_t flat_len,
                                         uint32_t pkt_len, uint32_t count) {
#if ZC_SHIM_HAVE_URING_HEADER
    const uint32_t max_pkt = ZC_URING_MAX_PKT_BYTES;
#else
    const uint32_t max_pkt = ZC_IO_MAX_PKT_BYTES;
#endif
    if (port == 0u || flat_len < 0 || pkt_len > max_pkt) {
        return -22; /* -EINVAL */
    }
    uint64_t total_bytes = (uint64_t)pkt_len * (uint64_t)count;
    if (total_bytes > (uint64_t)flat_len) {
        return -22; /* -EINVAL */
    }
    if (count > 0u && pkt_len > 0u && flat_buf == NULL) {
        return -22; /* -EINVAL */
    }

    int uidx = zc_uring_acquire_slot(uh);
    if (uidx < 0) {
        return -9; /* -EBADF */
    }
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int sidx = zc_udp_acquire_fd(sock_h, &fd);
    if (sidx < 0 || fd == ZC_OS_INVALID_SOCK) {
        zc_uring_release_slot(uidx);
        return -9; /* -EBADF */
    }
    if (count == 0u) {
        zc_udp_release_fd(sidx);
        zc_uring_release_slot(uidx);
        return 0;
    }

    struct sockaddr_in dst;
    memset(&dst, 0, sizeof(dst));
    dst.sin_family = AF_INET;
    dst.sin_port = htons(port);
    dst.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    ZcStdUringSlot *uslot = &g_zc_uring_pool[(unsigned)uidx];
    uint32_t sent_total = 0u;
    int32_t saved_err = 0;

    zc_spinlock_lock(&uslot->op_lock);
#if ZC_SHIM_HAVE_URING_HEADER
    ZcIoUring *u = &uslot->ring;
    while (sent_total < count) {
        (void)zc_uring_reclaim_all_completed(u);
        uint32_t rem = count - sent_total;
        uint32_t chunk = (rem > ZC_URING_MAX_BATCH) ? ZC_URING_MAX_BATCH : rem;

        uint32_t staged = 0u;
        ZcUringStatus st = ZC_URING_OK;
        for (uint32_t s = 0u; s < ZC_URING_MAX_BATCH && staged < chunk; ++s) {
            if (zc_uring_slot_userspace_writable(u->states[s])) {
                const uint8_t *pkt_ptr =
                    (pkt_len > 0u) ? (flat_buf + (size_t)(sent_total + staged) * (size_t)pkt_len) : NULL;
                st = zc_uring_stage_tx(
                    u,
                    s,
                    pkt_ptr,
                    pkt_len,
                    (const struct sockaddr *)&dst,
                    (socklen_t)sizeof(dst)
                );
                if (st != ZC_URING_OK) {
                    saved_err = zc_uring_status_to_errno(st);
                    break;
                }
                staged++;
            }
        }
        if (staged == 0u) {
            if (saved_err == 0) {
                saved_err = -16; /* -EBUSY */
            }
            break;
        }

        uint32_t chunk_sent = 0u;
        uint64_t chunk_syscalls = 0u;
        st = zc_uring_submit_tx_batch(u, (int)fd, &chunk_sent, &chunk_syscalls);
        (void)chunk_syscalls;
        (void)zc_uring_reclaim_all_completed(u);
        sent_total += chunk_sent;
        if (st != ZC_URING_OK) {
            int32_t net_err = zc_last_net_err();
            saved_err = (net_err < 0) ? net_err : zc_uring_status_to_errno(st);
            break;
        }
        if (chunk_sent < staged) {
            break;
        }
    }
#else
    ZcIoBatchRing *ring = &uslot->ring;
    while (sent_total < count) {
        zc_shim_io_ring_reclaim_all_completed(ring);
        uint32_t rem = count - sent_total;
        uint32_t chunk = (rem > ZC_IO_MAX_BATCH) ? ZC_IO_MAX_BATCH : rem;

        uint32_t staged = 0u;
        ZcIoStatus st = ZC_IO_OK;
        for (uint32_t s = 0u; s < ZC_IO_MAX_BATCH && staged < chunk; ++s) {
            if (zc_io_slot_userspace_writable(ring->slot_state[s])) {
                const uint8_t *pkt_ptr =
                    (pkt_len > 0u) ? (flat_buf + (size_t)(sent_total + staged) * (size_t)pkt_len) : NULL;
                st = zc_io_ring_stage_tx(ring, s, pkt_ptr, (size_t)pkt_len);
                if (st != ZC_IO_OK) {
                    saved_err = -22;
                    break;
                }
                staged++;
            }
        }
        if (staged == 0u) {
            if (saved_err == 0) {
                saved_err = -16;
            }
            break;
        }

        uint32_t chunk_sent = 0u;
        uint32_t chunk_syscalls = 0u;
        st = zc_io_ring_submit_tx_batch(
            ring,
            fd,
            (const struct sockaddr *)&dst,
            (socklen_t)sizeof(dst),
            &chunk_sent,
            &chunk_syscalls
        );
        (void)chunk_syscalls;
        zc_shim_io_ring_reclaim_all_completed(ring);
        sent_total += chunk_sent;
        if (st != ZC_IO_OK) {
            int32_t net_err = zc_last_net_err();
            saved_err = (net_err < 0) ? net_err : -22;
            break;
        }
        if (chunk_sent < staged) {
            break;
        }
    }
#endif
    zc_spinlock_unlock(&uslot->op_lock);

    zc_udp_release_fd(sidx);
    zc_uring_release_slot(uidx);

    if (sent_total == 0u && saved_err < 0) {
        return (int64_t)saved_err;
    }
    return (int64_t)sent_total;
}

int64_t zc_std_uring_recv_batch(void *uh, void *sock_h, uint8_t *flat_buf, int64_t flat_len,
                                uint32_t pkt_stride, uint32_t max_count) {
    if (flat_len < 0) {
        return -22; /* -EINVAL */
    }
    if (max_count > 0u) {
        if (pkt_stride == 0u || flat_buf == NULL) {
            return -22; /* -EINVAL */
        }
        uint64_t total_cap = (uint64_t)pkt_stride * (uint64_t)max_count;
        if (total_cap > (uint64_t)flat_len) {
            return -22; /* -EINVAL */
        }
    }

    int uidx = zc_uring_acquire_slot(uh);
    if (uidx < 0) {
        return -9; /* -EBADF */
    }
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int sidx = zc_udp_acquire_fd(sock_h, &fd);
    if (sidx < 0 || fd == ZC_OS_INVALID_SOCK) {
        zc_uring_release_slot(uidx);
        return -9; /* -EBADF */
    }
    if (max_count == 0u) {
        zc_udp_release_fd(sidx);
        zc_uring_release_slot(uidx);
        return 0;
    }

    ZcStdUringSlot *uslot = &g_zc_uring_pool[(unsigned)uidx];
    uint32_t recvd_total = 0u;
    int32_t saved_err = 0;

    zc_spinlock_lock(&uslot->op_lock);
#if ZC_SHIM_HAVE_URING_HEADER
    ZcIoUring *u = &uslot->ring;
    while (recvd_total < max_count) {
        (void)zc_uring_reclaim_all_completed(u);
        uint32_t rem = max_count - recvd_total;
        uint32_t chunk = (rem > ZC_URING_MAX_BATCH) ? ZC_URING_MAX_BATCH : rem;

        uint32_t out_slots[ZC_URING_MAX_BATCH];
        uint32_t out_lens[ZC_URING_MAX_BATCH];
        uint32_t got = 0u;
        uint64_t syscalls = 0u;

        ZcUringStatus st = zc_uring_recv_batch(u, (int)fd, chunk, out_slots, out_lens, &got, &syscalls);
        (void)syscalls;
        for (uint32_t i = 0u; i < got; ++i) {
            uint32_t slot = out_slots[i];
            size_t plen = (size_t)out_lens[i];
            size_t copy_len = (plen < (size_t)pkt_stride) ? plen : (size_t)pkt_stride;
            uint8_t *slot_dst = flat_buf + (size_t)(recvd_total + i) * (size_t)pkt_stride;
            if (copy_len > 0u) {
                memcpy(slot_dst, u->pkts[slot], copy_len);
            }
            if (copy_len < (size_t)pkt_stride) {
                memset(slot_dst + copy_len, 0, (size_t)pkt_stride - copy_len);
            }
        }
        (void)zc_uring_reclaim_all_completed(u);
        recvd_total += got;
        if (st != ZC_URING_OK) {
            int32_t net_err = zc_last_net_err();
            saved_err = (net_err < 0) ? net_err : zc_uring_status_to_errno(st);
            break;
        }
        if (got < chunk) {
            break;
        }
    }
#else
    ZcIoBatchRing *ring = &uslot->ring;
    while (recvd_total < max_count) {
        zc_shim_io_ring_reclaim_all_completed(ring);
        uint32_t rem = max_count - recvd_total;
        uint32_t chunk = (rem > ZC_IO_MAX_BATCH) ? ZC_IO_MAX_BATCH : rem;

        uint32_t out_slots[ZC_IO_MAX_BATCH];
        uint16_t lens[ZC_IO_MAX_BATCH];
        uint32_t got = 0u;
        uint32_t syscalls = 0u;
        ZcIoStatus st = zc_io_ring_recv_batch_ex(ring, fd, chunk, out_slots, lens, &got, &syscalls);
        (void)syscalls;
        for (uint32_t i = 0u; i < got; ++i) {
            uint32_t rslot = out_slots[i];
            size_t plen = (size_t)lens[i];
            size_t copy_len = (plen < (size_t)pkt_stride) ? plen : (size_t)pkt_stride;
            uint8_t *slot_dst = flat_buf + (size_t)(recvd_total + i) * (size_t)pkt_stride;
            if (copy_len > 0u) {
                memcpy(slot_dst, ring->pkts[rslot], copy_len);
            }
            if (copy_len < (size_t)pkt_stride) {
                memset(slot_dst + copy_len, 0, (size_t)pkt_stride - copy_len);
            }
        }
        zc_shim_io_ring_reclaim_all_completed(ring);
        recvd_total += got;
        if (st != ZC_IO_OK) {
            int32_t net_err = zc_last_net_err();
            saved_err = (net_err < 0) ? net_err : -22;
            break;
        }
        if (got < chunk) {
            break;
        }
    }
#endif
    zc_spinlock_unlock(&uslot->op_lock);

    zc_udp_release_fd(sidx);
    zc_uring_release_slot(uidx);

    if (recvd_total == 0u && saved_err < 0) {
        return (int64_t)saved_err;
    }
    return (int64_t)recvd_total;
}

int32_t zc_std_uring_close(void *uh) {
    zc_spinlock_lock(&g_zc_uring_pool_lock);
    int idx = zc_uring_slot_index_locked(uh);
    if (idx < 0) {
        zc_spinlock_unlock(&g_zc_uring_pool_lock);
        return -9; /* -EBADF */
    }
    ZcStdUringSlot *slot = &g_zc_uring_pool[(unsigned)idx];
    if (slot->refcnt > 0u) {
        zc_spinlock_unlock(&g_zc_uring_pool_lock);
        return -16; /* -EBUSY: operation in progress */
    }

    int32_t rc = 0;
    zc_spinlock_lock(&slot->op_lock);
#if ZC_SHIM_HAVE_URING_HEADER
    ZcUringStatus st = zc_uring_close(&slot->ring);
    rc = zc_uring_status_to_errno(st);
#else
    ZcIoStatus st = zc_io_ring_close(&slot->ring);
    rc = (st == ZC_IO_OK) ? 0 : ((st == ZC_IO_ERR_IN_FLIGHT_OPEN) ? -16 : -22);
#endif
    zc_spinlock_unlock(&slot->op_lock);

    if (rc == 0) {
        slot->ready = 0u;
        slot->in_use = 0u;
    }
    zc_spinlock_unlock(&g_zc_uring_pool_lock);
    return rc;
}

/* =========================================================================
 * std/dataplane.zc — Zero-Syscall Shared-Memory UMEM 4-Ring Pool (0 malloc)
 * ========================================================================= */

#ifndef ZC_STD_MAX_UMEMS
#define ZC_STD_MAX_UMEMS 64u
#endif

#if ZC_SHIM_HAVE_DATAPLANE_HEADER

typedef struct {
    uint8_t         in_use;
    zc_slot_state_t state;
    zc_spinlock_t   tx_lock;
    zc_spinlock_t   rx_lock;
    ZcUmemChannel   ch;
} ZcStdUmemSlot;

static ZcStdUmemSlot g_zc_umem_pool[ZC_STD_MAX_UMEMS];
static zc_spinlock_t g_zc_umem_pool_lock = ZC_SPINLOCK_INIT;

static int zc_umem_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_umem_pool, sizeof(g_zc_umem_pool[0]), ZC_STD_MAX_UMEMS);
    if (idx >= 0 && g_zc_umem_pool[(unsigned)idx].in_use &&
        zc_slot_state_is_ready(&g_zc_umem_pool[(unsigned)idx].state)) {
        return idx;
    }
    return -1;
}

static inline int zc_umem_acquire_slot(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_umem_pool, sizeof(g_zc_umem_pool[0]), ZC_STD_MAX_UMEMS);
    if (idx < 0) {
        return -1;
    }
    if (!zc_slot_state_acquire(&g_zc_umem_pool[(unsigned)idx].state)) {
        return -1;
    }
    return idx;
}

static inline void zc_umem_release_slot(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_UMEMS) {
        return;
    }
    zc_slot_state_release(&g_zc_umem_pool[(unsigned)idx].state);
}

void *zc_std_umem_open(uint32_t frame_count, uint32_t frame_size, bool coprime_stride, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_umem_pool_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_UMEMS; ++i) {
        if (!g_zc_umem_pool[i].in_use) {
            g_zc_umem_pool[i].in_use = 1u;
            zc_slot_state_init(&g_zc_umem_pool[i].state, 0u);
            zc_spinlock_unlock(&g_zc_umem_pool[i].tx_lock);
            zc_spinlock_unlock(&g_zc_umem_pool[i].rx_lock);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_umem_pool_lock);

    if (slot < 0) {
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static UMEM slot pool exhausted */
        }
        return NULL;
    }

    int rc = coprime_stride
                 ? zc_umem_channel_init_coprime(&g_zc_umem_pool[(unsigned)slot].ch, frame_count, frame_size)
                 : zc_umem_channel_open(&g_zc_umem_pool[(unsigned)slot].ch, frame_count, frame_size);
    if (rc != 0) {
        zc_spinlock_lock(&g_zc_umem_pool_lock);
        zc_slot_state_init(&g_zc_umem_pool[(unsigned)slot].state, 0u);
        g_zc_umem_pool[(unsigned)slot].in_use = 0u;
        zc_spinlock_unlock(&g_zc_umem_pool_lock);
        if (out_err != NULL) {
            *out_err = (int32_t)rc;
        }
        return NULL;
    }

    zc_slot_state_init(&g_zc_umem_pool[(unsigned)slot].state, ZC_SLOT_READY_BIT);
    return (void *)&g_zc_umem_pool[(unsigned)slot];
}

bool zc_std_umem_is_valid(void *h) {
    int idx = zc_umem_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    bool ok = (g_zc_umem_pool[(unsigned)idx].ch.shm != NULL);
    zc_umem_release_slot(idx);
    return ok;
}

uint32_t zc_std_umem_frame_stride(void *h) {
    int idx = zc_umem_acquire_slot(h);
    if (idx < 0) {
        return 0u;
    }
    ZcStdUmemSlot *slot = &g_zc_umem_pool[(unsigned)idx];
    uint32_t stride = (slot->ch.shm != NULL) ? slot->ch.frame_stride : 0u;
    zc_umem_release_slot(idx);
    return stride;
}

uint32_t zc_std_umem_in_flight(void *h) {
    int idx = zc_umem_acquire_slot(h);
    if (idx < 0) {
        return 0u;
    }
    ZcStdUmemSlot *slot = &g_zc_umem_pool[(unsigned)idx];
    uint32_t inflight = zc_umem_total_in_flight(&slot->ch);
    zc_umem_release_slot(idx);
    return inflight;
}

uint64_t zc_std_umem_hot_syscalls(void *h) {
    int idx = zc_umem_acquire_slot(h);
    if (idx < 0) {
        return 0u;
    }
    ZcStdUmemSlot *slot = &g_zc_umem_pool[(unsigned)idx];
    uint64_t sys = (slot->ch.shm != NULL) ? slot->ch.hot_path_syscalls : 0u;
    zc_umem_release_slot(idx);
    return sys;
}

int64_t zc_std_umem_send_batch(void *h, const uint8_t *flat_buf, int64_t flat_len,
                               uint32_t pkt_len, uint32_t count) {
    if (flat_len < 0) {
        return -22; /* -EINVAL */
    }
    uint64_t total_bytes = (uint64_t)pkt_len * (uint64_t)count;
    if (total_bytes > (uint64_t)flat_len) {
        return -22; /* -EINVAL */
    }
    if (count > 0u && pkt_len > 0u && flat_buf == NULL) {
        return -22; /* -EINVAL */
    }

    int idx = zc_umem_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    if (count == 0u) {
        zc_umem_release_slot(idx);
        return 0;
    }

    ZcStdUmemSlot *slot = &g_zc_umem_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->tx_lock);
    int rc = zc_umem_send_batch(&slot->ch, flat_buf, pkt_len, count);
    zc_spinlock_unlock(&slot->tx_lock);
    zc_umem_release_slot(idx);
    return (int64_t)rc;
}

int64_t zc_std_umem_recv_batch(void *h, uint8_t *flat_buf, int64_t flat_len,
                               uint32_t pkt_stride, uint32_t max_count) {
    if (flat_len < 0) {
        return -22; /* -EINVAL */
    }
    if (max_count > 0u) {
        if (pkt_stride == 0u || flat_buf == NULL) {
            return -22; /* -EINVAL */
        }
        uint64_t total_cap = (uint64_t)pkt_stride * (uint64_t)max_count;
        if (total_cap > (uint64_t)flat_len) {
            return -22; /* -EINVAL */
        }
    }

    int idx = zc_umem_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    if (max_count == 0u) {
        zc_umem_release_slot(idx);
        return 0;
    }

    ZcStdUmemSlot *slot = &g_zc_umem_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->rx_lock);
    int rc = zc_umem_recv_batch(&slot->ch, flat_buf, pkt_stride, max_count);
    zc_spinlock_unlock(&slot->rx_lock);
    if (rc > 0) {
        zc_spinlock_lock(&slot->tx_lock);
        (void)zc_umem_tx_reclaim(&slot->ch);
        zc_spinlock_unlock(&slot->tx_lock);
    }
    zc_umem_release_slot(idx);
    return (int64_t)rc;
}

int32_t zc_std_umem_close(void *h) {
    zc_spinlock_lock(&g_zc_umem_pool_lock);
    int idx = zc_umem_slot_index_locked(h);
    if (idx < 0) {
        zc_spinlock_unlock(&g_zc_umem_pool_lock);
        return -9; /* -EBADF */
    }
    ZcStdUmemSlot *slot = &g_zc_umem_pool[(unsigned)idx];
    if (!zc_slot_state_try_close_idle(&slot->state)) {
        zc_spinlock_unlock(&g_zc_umem_pool_lock);
        return -16; /* -EBUSY */
    }

    zc_spinlock_lock(&slot->tx_lock);
    zc_spinlock_lock(&slot->rx_lock);
    int rc = zc_umem_channel_close(&slot->ch);
    zc_spinlock_unlock(&slot->rx_lock);
    zc_spinlock_unlock(&slot->tx_lock);

    if (rc == 0) {
        slot->in_use = 0u;
    } else {
        zc_slot_state_init(&slot->state, ZC_SLOT_READY_BIT);
    }
    zc_spinlock_unlock(&g_zc_umem_pool_lock);
    if (rc == -EBUSY) {
        return -16;
    }
    return (int32_t)rc;
}

int32_t zc_std_af_xdp_probe_errno(void) {
    int err = 0;
    if (zc_af_xdp_probe(&err)) {
        return 0;
    }
    return (err > 0) ? (int32_t)(-err) : (int32_t)(-1);
}

int32_t zc_std_pin_core(uint32_t core_id) {
    return (int32_t)zc_dp_pin_current_thread(core_id);
}

/* =========================================================================
 * std/mmap.zc — Persistent Zero-Syscall Memory-Mapped File Pool (0 malloc)
 * ========================================================================= */

#ifndef ZC_STD_MAX_MMAPS
#define ZC_STD_MAX_MMAPS 64u
#endif

typedef struct {
    uint8_t       in_use;
    uint8_t       ready;
    uint8_t       closing;
    uint32_t      refcnt;
    zc_spinlock_t op_lock;
    ZcMappedFile  mf;
} ZcStdMmapSlot;

static ZcStdMmapSlot g_zc_mmap_pool[ZC_STD_MAX_MMAPS];
static zc_spinlock_t g_zc_mmap_pool_lock = ZC_SPINLOCK_INIT;

static int zc_mmap_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_mmap_pool, sizeof(g_zc_mmap_pool[0]), ZC_STD_MAX_MMAPS);
    if (idx >= 0 && g_zc_mmap_pool[(unsigned)idx].in_use &&
        g_zc_mmap_pool[(unsigned)idx].ready && !g_zc_mmap_pool[(unsigned)idx].closing) {
        return idx;
    }
    return -1;
}

static int zc_mmap_acquire_slot(const void *handle) {
    zc_spinlock_lock(&g_zc_mmap_pool_lock);
    int idx = zc_mmap_slot_index_locked(handle);
    if (idx >= 0) {
        g_zc_mmap_pool[(unsigned)idx].refcnt++;
    }
    zc_spinlock_unlock(&g_zc_mmap_pool_lock);
    return idx;
}

static void zc_mmap_release_slot(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_MMAPS) {
        return;
    }
    ZcMappedFile to_close;
    memset(&to_close, 0, sizeof(to_close));
    bool do_close = false;

    zc_spinlock_lock(&g_zc_mmap_pool_lock);
    ZcStdMmapSlot *slot = &g_zc_mmap_pool[(unsigned)idx];
    if (slot->refcnt > 0u) {
        slot->refcnt--;
    }
    if (slot->closing && slot->refcnt == 0u) {
        to_close = slot->mf;
        zc_mmap_reset_fields(&slot->mf);
        slot->ready = 0u;
        slot->closing = 0u;
        slot->in_use = 0u;
        do_close = true;
    }
    zc_spinlock_unlock(&g_zc_mmap_pool_lock);

    if (do_close) {
        (void)zc_mmap_close(&to_close);
    }
}

/* The whole of a regular, non-empty file into `dst`: its length, or -errno (-ERANGE when it
 * does not fit). read() rather than a mapping: for small files the mapping costs more. */
int64_t zc_std_read_file_into(const uint8_t *path, int64_t path_len, uint8_t *dst, int64_t cap) {
    char path_buf[1024];
    int32_t rc = zc_std_copy_cpath(path, path_len, path_buf);
    if (rc != 0) {
        return rc;
    }
#ifdef _WIN32
    /* CreateFile refuses a folder with "access denied"; say what the other systems say. */
    const DWORD attrs = GetFileAttributesA(path_buf);
    if (attrs != INVALID_FILE_ATTRIBUTES && (attrs & FILE_ATTRIBUTE_DIRECTORY) != 0) {
        return -EINVAL;
    }
    ZcMappedFile mf;
    rc = (int32_t)zc_mmap_open_ro(&mf, path_buf);
    if (rc != 0) {
        return rc;
    }
    int64_t len = (int64_t)mf.len <= cap ? (int64_t)mf.len : -ERANGE;
    if (len > 0) {
        memcpy(dst, mf.base, (size_t)len);
    }
    (void)zc_mmap_close(&mf);
    return len;
#else
    int fd;
    do {
        fd = open(path_buf, O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        return zc_dp_neg_errno(ENOENT);
    }
    struct stat st;
    int64_t got = 0;
    if (fstat(fd, &st) != 0) {
        got = zc_dp_neg_errno(EIO);
    } else if (!S_ISREG(st.st_mode) || st.st_size <= 0) {
        got = -EINVAL;
    } else if ((int64_t)st.st_size > cap) {
        got = -ERANGE;
    } else {
        while (got < (int64_t)st.st_size) {
            ssize_t n = read(fd, dst + got, (size_t)((int64_t)st.st_size - got));
            if (n < 0 && errno == EINTR) {
                continue;
            }
            if (n < 0) {
                got = zc_dp_neg_errno(EIO);
            }
            if (n <= 0) {
                break; /* shrunk since fstat: what is there */
            }
            got += n;
        }
    }
    (void)close(fd);
    return got;
#endif
}

/* The number that starts at p[at]: its bytes, or 0 if there is none there. */
int64_t zc_std_scan_f64(const uint8_t *p, int64_t len, int64_t at, double *out) {
    uint64_t bits = 0u;
    if (at < 0 || at >= len) {
        return 0;
    }
    const int64_t used = zc_parse_f64(p + at, len - at, &bits);
    if (used > 0) {
        memcpy(out, &bits, sizeof bits);
    }
    return used;
}

/* Maps `path` read-only until the process ends, so a view of it never dangles. */
const uint8_t *zc_std_mmap_static(const uint8_t *path, int64_t path_len, int64_t *out_len, int32_t *out_err) {
    char path_buf[1024];
    ZcMappedFile mf;
    int32_t rc = zc_std_copy_cpath(path, path_len, path_buf);
    *out_len = 0;
    if (rc == 0) {
        rc = (int32_t)zc_mmap_open_ro(&mf, path_buf);
    }
    *out_err = rc;
    if (rc != 0) {
        return NULL;
    }
    if ((uint64_t)mf.len > (uint64_t)UINT32_MAX) { /* slice lengths are 32-bit */
        (void)zc_mmap_close(&mf);
        *out_err = -27; /* -EFBIG */
        return NULL;
    }
    *out_len = (int64_t)mf.len;
    return (const uint8_t *)mf.base;
}

void *zc_std_mmap_open_ro(const uint8_t *path, int64_t path_len, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    char path_buf[1024];
    int32_t prc = zc_std_copy_cpath(path, path_len, path_buf);
    if (prc != 0) {
        if (out_err != NULL) {
            *out_err = prc;
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_mmap_pool_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_MMAPS; ++i) {
        if (!g_zc_mmap_pool[i].in_use) {
            g_zc_mmap_pool[i].in_use = 1u;
            g_zc_mmap_pool[i].ready = 0u;
            g_zc_mmap_pool[i].closing = 0u;
            g_zc_mmap_pool[i].refcnt = 0u;
            zc_spinlock_unlock(&g_zc_mmap_pool[i].op_lock);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_mmap_pool_lock);

    if (slot < 0) {
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE */
        }
        return NULL;
    }

    int rc = zc_mmap_open_ro(&g_zc_mmap_pool[(unsigned)slot].mf, path_buf);
    if (rc != 0) {
        zc_spinlock_lock(&g_zc_mmap_pool_lock);
        g_zc_mmap_pool[(unsigned)slot].in_use = 0u;
        g_zc_mmap_pool[(unsigned)slot].ready = 0u;
        g_zc_mmap_pool[(unsigned)slot].closing = 0u;
        zc_spinlock_unlock(&g_zc_mmap_pool_lock);
        if (out_err != NULL) {
            *out_err = (int32_t)rc;
        }
        return NULL;
    }

    zc_spinlock_lock(&g_zc_mmap_pool_lock);
    g_zc_mmap_pool[(unsigned)slot].ready = 1u;
    zc_spinlock_unlock(&g_zc_mmap_pool_lock);
    return (void *)&g_zc_mmap_pool[(unsigned)slot];
}

void *zc_std_mmap_open_rw(const uint8_t *path, int64_t path_len, uint64_t size_bytes, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (size_bytes == 0u || size_bytes > (uint64_t)SIZE_MAX) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }
    char path_buf[1024];
    int32_t prc = zc_std_copy_cpath(path, path_len, path_buf);
    if (prc != 0) {
        if (out_err != NULL) {
            *out_err = prc;
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_mmap_pool_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_MMAPS; ++i) {
        if (!g_zc_mmap_pool[i].in_use) {
            g_zc_mmap_pool[i].in_use = 1u;
            g_zc_mmap_pool[i].ready = 0u;
            g_zc_mmap_pool[i].closing = 0u;
            g_zc_mmap_pool[i].refcnt = 0u;
            zc_spinlock_unlock(&g_zc_mmap_pool[i].op_lock);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_mmap_pool_lock);

    if (slot < 0) {
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE */
        }
        return NULL;
    }

    int rc = zc_mmap_open_rw(&g_zc_mmap_pool[(unsigned)slot].mf, path_buf, (size_t)size_bytes);
    if (rc != 0) {
        zc_spinlock_lock(&g_zc_mmap_pool_lock);
        g_zc_mmap_pool[(unsigned)slot].in_use = 0u;
        g_zc_mmap_pool[(unsigned)slot].ready = 0u;
        g_zc_mmap_pool[(unsigned)slot].closing = 0u;
        zc_spinlock_unlock(&g_zc_mmap_pool_lock);
        if (out_err != NULL) {
            *out_err = (int32_t)rc;
        }
        return NULL;
    }

    zc_spinlock_lock(&g_zc_mmap_pool_lock);
    g_zc_mmap_pool[(unsigned)slot].ready = 1u;
    zc_spinlock_unlock(&g_zc_mmap_pool_lock);
    return (void *)&g_zc_mmap_pool[(unsigned)slot];
}

bool zc_std_mmap_is_valid(void *h) {
    zc_spinlock_lock(&g_zc_mmap_pool_lock);
    int idx = zc_mmap_slot_index_locked(h);
    bool ok = (idx >= 0) && (g_zc_mmap_pool[(unsigned)idx].mf.base != NULL);
    zc_spinlock_unlock(&g_zc_mmap_pool_lock);
    return ok;
}

uint64_t zc_std_mmap_len(void *h) {
    int idx = zc_mmap_acquire_slot(h);
    if (idx < 0) {
        return 0u;
    }
    ZcStdMmapSlot *slot = &g_zc_mmap_pool[(unsigned)idx];
    uint64_t len = (uint64_t)zc_mmap_len(&slot->mf);
    zc_mmap_release_slot(idx);
    return len;
}

int64_t zc_std_mmap_read(void *h, uint64_t offset, uint8_t *dst, int64_t dst_len) {
    if (dst_len < 0 || (dst_len > 0 && dst == NULL) ||
        offset > (uint64_t)SIZE_MAX || (uint64_t)dst_len > (uint64_t)SIZE_MAX) {
        return -22; /* -EINVAL */
    }
    int idx = zc_mmap_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    ZcStdMmapSlot *slot = &g_zc_mmap_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->op_lock);
    int rc = zc_mmap_read_slice(&slot->mf, (size_t)offset, dst, (size_t)dst_len);
    zc_spinlock_unlock(&slot->op_lock);
    zc_mmap_release_slot(idx);
    return (rc < 0) ? (int64_t)rc : dst_len;
}

int64_t zc_std_mmap_write(void *h, uint64_t offset, const uint8_t *src, int64_t src_len) {
    if (src_len < 0 || (src_len > 0 && src == NULL) ||
        offset > (uint64_t)SIZE_MAX || (uint64_t)src_len > (uint64_t)SIZE_MAX) {
        return -22; /* -EINVAL */
    }
    int idx = zc_mmap_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    ZcStdMmapSlot *slot = &g_zc_mmap_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->op_lock);
    int rc = zc_mmap_write_slice(&slot->mf, (size_t)offset, src, (size_t)src_len);
    zc_spinlock_unlock(&slot->op_lock);
    zc_mmap_release_slot(idx);
    return (rc < 0) ? (int64_t)rc : src_len;
}

int32_t zc_std_mmap_sync(void *h) {
    int idx = zc_mmap_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    ZcStdMmapSlot *slot = &g_zc_mmap_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->op_lock);
    int rc = zc_mmap_sync(&slot->mf);
    zc_spinlock_unlock(&slot->op_lock);
    zc_mmap_release_slot(idx);
    return (int32_t)rc;
}

void zc_std_mmap_close(void *h) {
    ZcMappedFile to_close;
    memset(&to_close, 0, sizeof(to_close));
    bool do_close = false;

    zc_spinlock_lock(&g_zc_mmap_pool_lock);
    int idx = zc_mmap_slot_index_locked(h);
    if (idx >= 0) {
        ZcStdMmapSlot *slot = &g_zc_mmap_pool[(unsigned)idx];
        slot->closing = 1u;
        if (slot->refcnt == 0u) {
            to_close = slot->mf;
            zc_mmap_reset_fields(&slot->mf);
            slot->ready = 0u;
            slot->closing = 0u;
            slot->in_use = 0u;
            do_close = true;
        }
    }
    zc_spinlock_unlock(&g_zc_mmap_pool_lock);

    if (do_close) {
        (void)zc_mmap_close(&to_close);
    }
}

#else /* __STDC_NO_ATOMICS__ fallback (e.g. MSVC without C11 atomics) */

void *zc_std_umem_open(uint32_t frame_count, uint32_t frame_size, bool coprime_stride, int32_t *out_err) {
    (void)frame_count; (void)frame_size; (void)coprime_stride;
    if (out_err != NULL) { *out_err = -38; /* -ENOSYS */ }
    return NULL;
}
bool zc_std_umem_is_valid(void *h) { (void)h; return false; }
uint32_t zc_std_umem_frame_stride(void *h) { (void)h; return 0u; }
uint32_t zc_std_umem_in_flight(void *h) { (void)h; return 0u; }
uint64_t zc_std_umem_hot_syscalls(void *h) { (void)h; return 0u; }
int64_t zc_std_umem_send_batch(void *h, const uint8_t *flat_buf, int64_t flat_len,
                               uint32_t pkt_len, uint32_t count) {
    (void)h; (void)flat_buf; (void)flat_len; (void)pkt_len; (void)count;
    return -38;
}
int64_t zc_std_umem_recv_batch(void *h, uint8_t *flat_buf, int64_t flat_len,
                               uint32_t pkt_stride, uint32_t max_count) {
    (void)h; (void)flat_buf; (void)flat_len; (void)pkt_stride; (void)max_count;
    return -38;
}
int32_t zc_std_umem_close(void *h) { (void)h; return -38; }
int32_t zc_std_af_xdp_probe_errno(void) { return -38; }
int32_t zc_std_pin_core(uint32_t core_id) {
#ifdef _WIN32
    if (core_id >= (uint32_t)(sizeof(DWORD_PTR) * 8u)) { return -22; }
    DWORD_PTR mask = ((DWORD_PTR)1u) << core_id;
    return (SetThreadAffinityMask(GetCurrentThread(), mask) != 0) ? 0 : -1;
#else
    (void)core_id;
    return -38;
#endif
}
void *zc_std_mmap_open_ro(const uint8_t *path, int64_t path_len, int32_t *out_err) {
    (void)path; (void)path_len;
    if (out_err != NULL) { *out_err = -38; }
    return NULL;
}
void *zc_std_mmap_open_rw(const uint8_t *path, int64_t path_len, uint64_t size_bytes, int32_t *out_err) {
    (void)path; (void)path_len; (void)size_bytes;
    if (out_err != NULL) { *out_err = -38; }
    return NULL;
}
const uint8_t *zc_std_mmap_static(const uint8_t *path, int64_t path_len, int64_t *out_len, int32_t *out_err) {
    (void)path; (void)path_len;
    *out_len = 0;
    *out_err = -38;
    return NULL;
}
bool zc_std_mmap_is_valid(void *h) { (void)h; return false; }
uint64_t zc_std_mmap_len(void *h) { (void)h; return 0u; }
int64_t zc_std_mmap_read(void *h, uint64_t offset, uint8_t *dst, int64_t dst_len) {
    (void)h; (void)offset; (void)dst; (void)dst_len;
    return -38;
}
int64_t zc_std_mmap_write(void *h, uint64_t offset, const uint8_t *src, int64_t src_len) {
    (void)h; (void)offset; (void)src; (void)src_len;
    return -38;
}
int32_t zc_std_mmap_sync(void *h) { (void)h; return -38; }
void zc_std_mmap_close(void *h) { (void)h; }

#endif /* ZC_SHIM_HAVE_DATAPLANE_HEADER */

/* =========================================================================
 * std/col.zc — i64 columns stored at the width their values need (zc_col.h)
 * ========================================================================= */

#ifndef ZC_STD_MAX_COL_SLOTS
#define ZC_STD_MAX_COL_SLOTS 64u
#endif

typedef struct {
    uint8_t         in_use;
    zc_slot_state_t state;
    ZcCol           col;
} ZcStdColSlot;

static ZcStdColSlot g_zc_col_pool[ZC_STD_MAX_COL_SLOTS];
static zc_spinlock_t g_zc_col_lock = ZC_SPINLOCK_INIT;

/* Every call holds the slot: a write may move all the rows of its block. */
static ZcStdColSlot *zc_col_lock_slot(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_col_pool, sizeof(g_zc_col_pool[0]), ZC_STD_MAX_COL_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_col_pool[(unsigned)idx].state)) {
        return NULL;
    }
    return &g_zc_col_pool[(unsigned)idx];
}

void *zc_std_col_open(uint64_t max_rows, int32_t *out_err) {
    ZcCol tmp;
    int rc = zc_col_open(&tmp, max_rows);
    void *handle = NULL;
    if (rc == ZC_COL_OK) {
        zc_spinlock_lock(&g_zc_col_lock);
        for (unsigned i = 0u; i < ZC_STD_MAX_COL_SLOTS; ++i) {
            if (!g_zc_col_pool[i].in_use) {
                g_zc_col_pool[i].in_use = 1u;
                g_zc_col_pool[i].col = tmp;
                zc_slot_state_init(&g_zc_col_pool[i].state, ZC_SLOT_READY_BIT);
                handle = &g_zc_col_pool[i];
                break;
            }
        }
        zc_spinlock_unlock(&g_zc_col_lock);
        if (handle == NULL) {
            zc_col_close(&tmp);
            rc = -24; /* -EMFILE */
        }
    }
    if (out_err != NULL) {
        *out_err = rc;
    }
    return handle;
}

bool zc_std_col_is_valid(void *h) {
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s == NULL) {
        return false;
    }
    zc_slot_state_unlock_excl(&s->state);
    return true;
}

int32_t zc_std_col_push(void *h, int64_t v) {
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s == NULL) {
        return -9; /* -EBADF */
    }
    int rc = zc_col_push(&s->col, v);
    zc_slot_state_unlock_excl(&s->state);
    return rc;
}

int32_t zc_std_col_set(void *h, uint64_t row, int64_t v) {
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s == NULL) {
        return -9;
    }
    int rc = zc_col_set(&s->col, row, v);
    zc_slot_state_unlock_excl(&s->state);
    return rc;
}

int64_t zc_std_col_get(void *h, uint64_t row, int32_t *out_err) {
    int64_t v = 0;
    int rc = -9;
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s != NULL) {
        rc = zc_col_get(&s->col, row, &v);
        zc_slot_state_unlock_excl(&s->state);
    }
    if (out_err != NULL) {
        *out_err = rc;
    }
    return v;
}

uint64_t zc_std_col_len(void *h) {
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s == NULL) {
        return 0u;
    }
    uint64_t n = s->col.len;
    zc_slot_state_unlock_excl(&s->state);
    return n;
}

int64_t zc_std_col_sum(void *h, int32_t *out_err) {
    int64_t v = 0;
    int rc = -9;
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s != NULL) {
        rc = zc_col_sum(&s->col, &v);
        zc_slot_state_unlock_excl(&s->state);
    }
    if (out_err != NULL) {
        *out_err = rc;
    }
    return v;
}

uint64_t zc_std_col_count_gt(void *h, int64_t t) {
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s == NULL) {
        return 0u;
    }
    uint64_t n = zc_col_count_gt(&s->col, t);
    zc_slot_state_unlock_excl(&s->state);
    return n;
}

int32_t zc_std_col_add_all(void *h, int64_t d) {
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s == NULL) {
        return -9;
    }
    int rc = zc_col_add_all(&s->col, d);
    zc_slot_state_unlock_excl(&s->state);
    return rc;
}

uint64_t zc_std_col_bytes(void *h) {
    ZcStdColSlot *s = zc_col_lock_slot(h);
    if (s == NULL) {
        return 0u;
    }
    uint64_t n = zc_col_bytes(&s->col);
    zc_slot_state_unlock_excl(&s->state);
    return n;
}

void zc_std_col_close(void *h) {
    ZcCol tmp;
    memset(&tmp, 0, sizeof(tmp));
    zc_spinlock_lock(&g_zc_col_lock);
    int idx = zc_shim_ptr_to_slot_idx(h, g_zc_col_pool, sizeof(g_zc_col_pool[0]), ZC_STD_MAX_COL_SLOTS);
    if (idx >= 0 && g_zc_col_pool[(unsigned)idx].in_use) {
        ZcStdColSlot *slot = &g_zc_col_pool[(unsigned)idx];
        zc_slot_state_close_drain(&slot->state);
        tmp = slot->col;
        memset(&slot->col, 0, sizeof(slot->col));
        slot->in_use = 0u;
    }
    zc_spinlock_unlock(&g_zc_col_lock);
    zc_col_close(&tmp);
}

/* =========================================================================
 * std/ordered.zc — ordered set and map of i64 keys (zc_ordered.h)
 * ========================================================================= */

#ifndef ZC_STD_MAX_ORD_SLOTS
#define ZC_STD_MAX_ORD_SLOTS 64u
#endif

typedef struct {
    uint8_t         in_use;
    zc_slot_state_t state;
    ZcOrd           tree;
} ZcStdOrdSlot;

static ZcStdOrdSlot g_zc_ord_pool[ZC_STD_MAX_ORD_SLOTS];
static zc_spinlock_t g_zc_ord_lock = ZC_SPINLOCK_INIT;

/* The slot of `handle` if it is a live tree with `cap` keys a leaf, held. */
static ZcStdOrdSlot *zc_ord_lock_slot(const void *handle, uint32_t cap) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_ord_pool, sizeof(g_zc_ord_pool[0]), ZC_STD_MAX_ORD_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_ord_pool[(unsigned)idx].state)) {
        return NULL;
    }
    ZcStdOrdSlot *s = &g_zc_ord_pool[(unsigned)idx];
    if (s->tree.cap != cap) {
        zc_slot_state_unlock_excl(&s->state);
        return NULL;
    }
    return s;
}

static void *zc_std_ord_open(uint64_t max_keys, bool with_values, int32_t *out_err) {
    ZcOrd tmp;
    int rc = zc_ord_open(&tmp, max_keys, with_values);
    void *handle = NULL;
    if (rc == ZC_ORD_OK) {
        zc_spinlock_lock(&g_zc_ord_lock);
        for (unsigned i = 0u; i < ZC_STD_MAX_ORD_SLOTS; ++i) {
            if (!g_zc_ord_pool[i].in_use) {
                g_zc_ord_pool[i].in_use = 1u;
                g_zc_ord_pool[i].tree = tmp;
                zc_slot_state_init(&g_zc_ord_pool[i].state, ZC_SLOT_READY_BIT);
                handle = &g_zc_ord_pool[i];
                break;
            }
        }
        zc_spinlock_unlock(&g_zc_ord_lock);
        if (handle == NULL) {
            zc_ord_close(&tmp);
            rc = -24; /* -EMFILE */
        }
    }
    if (out_err != NULL) {
        *out_err = rc;
    }
    return handle;
}

static bool zc_std_ord_is_valid(const void *h, uint32_t cap) {
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, cap);
    if (s == NULL) {
        return false;
    }
    zc_slot_state_unlock_excl(&s->state);
    return true;
}

static uint64_t zc_std_ord_len(const void *h, uint32_t cap) {
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, cap);
    if (s == NULL) {
        return 0u;
    }
    uint64_t n = s->tree.len;
    zc_slot_state_unlock_excl(&s->state);
    return n;
}

static uint64_t zc_std_ord_bytes(const void *h, uint32_t cap) {
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, cap);
    if (s == NULL) {
        return 0u;
    }
    uint64_t n = zc_ord_bytes(&s->tree);
    zc_slot_state_unlock_excl(&s->state);
    return n;
}

static void zc_std_ord_close(const void *h, uint32_t cap) {
    ZcOrd tmp;
    memset(&tmp, 0, sizeof(tmp));
    zc_spinlock_lock(&g_zc_ord_lock);
    int idx = zc_shim_ptr_to_slot_idx(h, g_zc_ord_pool, sizeof(g_zc_ord_pool[0]), ZC_STD_MAX_ORD_SLOTS);
    if (idx >= 0 && g_zc_ord_pool[(unsigned)idx].in_use &&
        g_zc_ord_pool[(unsigned)idx].tree.cap == cap) {
        ZcStdOrdSlot *slot = &g_zc_ord_pool[(unsigned)idx];
        zc_slot_state_close_drain(&slot->state);
        tmp = slot->tree;
        memset(&slot->tree, 0, sizeof(slot->tree));
        slot->in_use = 0u;
    }
    zc_spinlock_unlock(&g_zc_ord_lock);
    zc_ord_close(&tmp);
}

ZC_ORD_INLINE int32_t zc_std_ord_insert(void *h, int64_t key, int64_t value, uint32_t cap) {
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, cap);
    if (s == NULL) {
        return -9; /* -EBADF */
    }
    int rc = zc_ord_insert_cap(&s->tree, key, value, cap);
    zc_slot_state_unlock_excl(&s->state);
    return rc;
}

ZC_ORD_INLINE int32_t zc_std_ord_remove(void *h, int64_t key, uint32_t cap) {
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, cap);
    if (s == NULL) {
        return -9;
    }
    int rc = zc_ord_remove_cap(&s->tree, key, cap);
    zc_slot_state_unlock_excl(&s->state);
    return rc;
}

/* The key at or above `key`, or at or below it with `down`. */
ZC_ORD_INLINE int64_t zc_std_ord_near(void *h, int64_t key, bool down, uint32_t cap,
                                      int32_t *out_err) {
    int64_t found = 0;
    int rc = -9;
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, cap);
    if (s != NULL) {
        uint32_t leaf = 0u, pos = 0u;
        bool got = down ? zc_ord_floor_cap(&s->tree, key, cap, &leaf, &pos)
                        : zc_ord_ceil_cap(&s->tree, key, cap, &leaf, &pos);
        rc = got ? ZC_ORD_OK : ZC_ORD_ENOENT;
        if (got) {
            found = zc_ord_keys(&s->tree, leaf)[pos];
        }
        zc_slot_state_unlock_excl(&s->state);
    }
    if (out_err != NULL) {
        *out_err = rc;
    }
    return found;
}

ZC_ORD_INLINE uint64_t zc_std_ord_range(void *h, int64_t lo, int64_t hi, int64_t *keys,
                                        int64_t *values, int64_t room, uint32_t cap) {
    if (keys == NULL || room <= 0) {
        return 0u;
    }
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, cap);
    if (s == NULL) {
        return 0u;
    }
    uint64_t n = zc_ord_range_cap(&s->tree, lo, hi, cap, keys, values, (uint64_t)room);
    zc_slot_state_unlock_excl(&s->state);
    return n;
}

void *zc_std_ordset_open(uint64_t max_keys, int32_t *out_err) {
    return zc_std_ord_open(max_keys, false, out_err);
}
bool zc_std_ordset_is_valid(void *h) { return zc_std_ord_is_valid(h, ZC_ORD_SET_CAP); }
int32_t zc_std_ordset_insert(void *h, int64_t key) {
    return zc_std_ord_insert(h, key, 0, ZC_ORD_SET_CAP);
}
int32_t zc_std_ordset_remove(void *h, int64_t key) {
    return zc_std_ord_remove(h, key, ZC_ORD_SET_CAP);
}
bool zc_std_ordset_contains(void *h, int64_t key) {
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, ZC_ORD_SET_CAP);
    if (s == NULL) {
        return false;
    }
    uint32_t leaf, pos;
    bool found = zc_ord_find(&s->tree, key, ZC_ORD_SET_CAP, &leaf, &pos);
    zc_slot_state_unlock_excl(&s->state);
    return found;
}
uint64_t zc_std_ordset_len(void *h) { return zc_std_ord_len(h, ZC_ORD_SET_CAP); }
int64_t zc_std_ordset_ceil(void *h, int64_t key, int32_t *out_err) {
    return zc_std_ord_near(h, key, false, ZC_ORD_SET_CAP, out_err);
}
int64_t zc_std_ordset_floor(void *h, int64_t key, int32_t *out_err) {
    return zc_std_ord_near(h, key, true, ZC_ORD_SET_CAP, out_err);
}
uint64_t zc_std_ordset_range(void *h, int64_t lo, int64_t hi, int64_t *out, int64_t room) {
    return zc_std_ord_range(h, lo, hi, out, NULL, room, ZC_ORD_SET_CAP);
}
uint64_t zc_std_ordset_bytes(void *h) { return zc_std_ord_bytes(h, ZC_ORD_SET_CAP); }
void zc_std_ordset_close(void *h) { zc_std_ord_close(h, ZC_ORD_SET_CAP); }

void *zc_std_ordmap_open(uint64_t max_keys, int32_t *out_err) {
    return zc_std_ord_open(max_keys, true, out_err);
}
bool zc_std_ordmap_is_valid(void *h) { return zc_std_ord_is_valid(h, ZC_ORD_MAP_CAP); }
int32_t zc_std_ordmap_insert(void *h, int64_t key, int64_t value) {
    return zc_std_ord_insert(h, key, value, ZC_ORD_MAP_CAP);
}
int32_t zc_std_ordmap_remove(void *h, int64_t key) {
    return zc_std_ord_remove(h, key, ZC_ORD_MAP_CAP);
}
/* One search when the key is there. `*out_sum` is the new value. */
int32_t zc_std_ordmap_add(void *h, int64_t key, int64_t delta, int64_t *out_sum) {
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, ZC_ORD_MAP_CAP);
    if (s == NULL) {
        return -9;
    }
    uint32_t leaf, pos;
    int rc = ZC_ORD_OK;
    int64_t sum = delta;
    if (zc_ord_find(&s->tree, key, ZC_ORD_MAP_CAP, &leaf, &pos)) {
        int64_t *value = &zc_ord_vals(&s->tree, leaf)[pos];
        if ((delta > 0 && *value > INT64_MAX - delta) ||
            (delta < 0 && *value < INT64_MIN - delta)) {
            rc = -75; /* -EOVERFLOW */
        } else {
            *value += delta;
            sum = *value;
        }
    } else {
        int added = zc_ord_insert_cap(&s->tree, key, delta, ZC_ORD_MAP_CAP);
        rc = added < 0 ? added : ZC_ORD_OK;
    }
    zc_slot_state_unlock_excl(&s->state);
    if (rc == ZC_ORD_OK && out_sum != NULL) {
        *out_sum = sum;
    }
    return rc;
}
int64_t zc_std_ordmap_get(void *h, int64_t key, int32_t *out_err) {
    int64_t value = 0;
    int rc = -9;
    ZcStdOrdSlot *s = zc_ord_lock_slot(h, ZC_ORD_MAP_CAP);
    if (s != NULL) {
        uint32_t leaf, pos;
        bool found = zc_ord_find(&s->tree, key, ZC_ORD_MAP_CAP, &leaf, &pos);
        rc = found ? ZC_ORD_OK : ZC_ORD_ENOENT;
        if (found) {
            value = zc_ord_vals(&s->tree, leaf)[pos];
        }
        zc_slot_state_unlock_excl(&s->state);
    }
    if (out_err != NULL) {
        *out_err = rc;
    }
    return value;
}
uint64_t zc_std_ordmap_len(void *h) { return zc_std_ord_len(h, ZC_ORD_MAP_CAP); }
int64_t zc_std_ordmap_ceil(void *h, int64_t key, int32_t *out_err) {
    return zc_std_ord_near(h, key, false, ZC_ORD_MAP_CAP, out_err);
}
int64_t zc_std_ordmap_floor(void *h, int64_t key, int32_t *out_err) {
    return zc_std_ord_near(h, key, true, ZC_ORD_MAP_CAP, out_err);
}
uint64_t zc_std_ordmap_range(void *h, int64_t lo, int64_t hi, int64_t *keys, int64_t *values,
                             int64_t room) {
    return zc_std_ord_range(h, lo, hi, keys, values, room, ZC_ORD_MAP_CAP);
}
uint64_t zc_std_ordmap_bytes(void *h) { return zc_std_ord_bytes(h, ZC_ORD_MAP_CAP); }
void zc_std_ordmap_close(void *h) { zc_std_ord_close(h, ZC_ORD_MAP_CAP); }

/* =========================================================================
 * std/vmem.zc — MMU 64-bit Virtual-Reservation Memory & Pointerless Pools
 *               (Portable POSIX + Win32, ZERO dynamic heap allocation)
 * ========================================================================= */

#ifndef ZC_STD_MAX_VMEM_SLOTS
#define ZC_STD_MAX_VMEM_SLOTS 64u
#endif

static int32_t zc_vmem_status_to_errno(ZcVmemStatus st) {
    switch (st) {
        case ZC_VMEM_OK:              return 0;
        case ZC_VMEM_ERR_INVALID_ARG: return -22; /* -EINVAL */
        case ZC_VMEM_ERR_OVERFLOW:    return -75; /* -EOVERFLOW */
        case ZC_VMEM_ERR_OS_RESERVE:  return -12; /* -ENOMEM */
        case ZC_VMEM_ERR_OS_COMMIT:   return -12; /* -ENOMEM */
        case ZC_VMEM_ERR_OS_RELEASE:  return -5;  /* -EIO */
        case ZC_VMEM_ERR_OOM:         return -12; /* -ENOMEM */
        case ZC_VMEM_ERR_BOUNDS:      return -34; /* -ERANGE */
        case ZC_VMEM_ERR_NOT_FOUND:   return -2;  /* -ENOENT */
        case ZC_VMEM_ERR_STATE:       return -22; /* -EINVAL */
    }
    return -5; /* -EIO */
}

/* -------------------------------------------------------------------------
 * 1. VmemVec (`ZcVmemVec`) — shared pool exported for `zclang_std_shim_inline.h`
 * ------------------------------------------------------------------------- */

ZcStdVvecSlot g_zc_vvec_pool[ZC_STD_MAX_VMEM_SLOTS];
static zc_spinlock_t g_zc_vvec_lock = ZC_SPINLOCK_INIT;

static int zc_vvec_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_vvec_pool, sizeof(g_zc_vvec_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx >= 0 && g_zc_vvec_pool[(unsigned)idx].in_use) {
        return idx;
    }
    return -1;
}

static inline int zc_vvec_lock_slot(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_vvec_pool, sizeof(g_zc_vvec_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0) {
        return -1;
    }
    if (!zc_slot_state_lock_excl(&g_zc_vvec_pool[(unsigned)idx].state)) {
        return -1;
    }
    return idx;
}

static inline void zc_vvec_unlock_slot(int idx) {
    zc_slot_state_unlock_excl(&g_zc_vvec_pool[(unsigned)idx].state);
}

void *zc_std_vvec_open(uint64_t reserve_bytes, uint64_t commit_gran, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (reserve_bytes == 0u || reserve_bytes > (uint64_t)SIZE_MAX ||
        commit_gran > (uint64_t)SIZE_MAX) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    ZcVmemVec tmp;
    memset(&tmp, 0, sizeof(tmp));
    ZcVmemStatus st = zc_vvec_init(&tmp, (size_t)reserve_bytes, (size_t)commit_gran);
    if (st != ZC_VMEM_OK) {
        if (out_err != NULL) {
            *out_err = zc_vmem_status_to_errno(st);
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_vvec_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_VMEM_SLOTS; ++i) {
        if (!g_zc_vvec_pool[i].in_use) {
            g_zc_vvec_pool[i].in_use = 1u;
            g_zc_vvec_pool[i].vec = tmp;
            zc_slot_state_init(&g_zc_vvec_pool[i].state, ZC_SLOT_READY_BIT);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_vvec_lock);

    if (slot < 0) {
        (void)zc_vvec_destroy(&tmp);
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static vvec pool exhausted */
        }
        return NULL;
    }
    return (void *)&g_zc_vvec_pool[(unsigned)slot];
}

bool zc_std_vvec_is_valid(void *h) {
    int idx = zc_vvec_lock_slot(h);
    if (idx < 0) {
        return false;
    }
    bool ok = (g_zc_vvec_pool[(unsigned)idx].vec.region.base != NULL);
    zc_vvec_unlock_slot(idx);
    return ok;
}

int32_t zc_std_vvec_push_u64(void *h, uint64_t v) {
    return zc_std_vvec_push_u64_inline(h, v);
}

uint64_t zc_std_vvec_get_u64(void *h, uint64_t idx, int32_t *out_err) {
    return zc_std_vvec_get_u64_inline(h, idx, out_err);
}

uint64_t zc_std_vvec_len_u64(void *h) {
    return zc_std_vvec_len_inline(h);
}

uint64_t zc_std_vvec_base_addr(void *h) {
    int idx = zc_vvec_lock_slot(h);
    if (idx < 0) {
        return 0u;
    }
    uint64_t addr = (uint64_t)(uintptr_t)g_zc_vvec_pool[(unsigned)idx].vec.region.base;
    zc_vvec_unlock_slot(idx);
    return addr;
}

uint64_t zc_std_vvec_committed(void *h) {
    int idx = zc_vvec_lock_slot(h);
    if (idx < 0) {
        return 0u;
    }
    uint64_t cb = (uint64_t)g_zc_vvec_pool[(unsigned)idx].vec.region.committed_bytes;
    zc_vvec_unlock_slot(idx);
    return cb;
}

int32_t zc_std_vvec_decommit(void *h, uint64_t keep_bytes) {
    if (keep_bytes > (uint64_t)SIZE_MAX) {
        return -22; /* -EINVAL */
    }
    int idx = zc_vvec_lock_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    ZcVmemVec *v = &g_zc_vvec_pool[(unsigned)idx].vec;
    ZcVmemStatus st = zc_vmem_decommit(&v->region, (size_t)keep_bytes);
    if (st == ZC_VMEM_OK && v->len_bytes > (size_t)keep_bytes) {
        v->len_bytes = (size_t)keep_bytes;
        v->region.used_bytes = v->len_bytes;
    }
    zc_vvec_unlock_slot(idx);
    return zc_vmem_status_to_errno(st);
}

void zc_std_vvec_close(void *h) {
    ZcVmemVec tmp;
    memset(&tmp, 0, sizeof(tmp));
    bool had_slot = false;

    zc_spinlock_lock(&g_zc_vvec_lock);
    int idx = zc_vvec_slot_index_locked(h);
    if (idx >= 0) {
        ZcStdVvecSlot *slot = &g_zc_vvec_pool[(unsigned)idx];
        zc_slot_state_close_drain(&slot->state);
        tmp = slot->vec;
        memset(&slot->vec, 0, sizeof(slot->vec));
        slot->in_use = 0u;
        had_slot = true;
    }
    zc_spinlock_unlock(&g_zc_vvec_lock);

    if (had_slot) {
        (void)zc_vvec_destroy(&tmp);
    }
}

/* -------------------------------------------------------------------------
 * 2. FlatTape (`ZcFlatTape`)
 * ------------------------------------------------------------------------- */

typedef struct {
    uint8_t    in_use;
    ZcFlatTape tape;
} ZcStdTapeSlot;

static ZcStdTapeSlot g_zc_tape_pool[ZC_STD_MAX_VMEM_SLOTS];
static zc_spinlock_t g_zc_tape_lock = ZC_SPINLOCK_INIT;

static int zc_tape_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_tape_pool, sizeof(g_zc_tape_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx >= 0 && g_zc_tape_pool[(unsigned)idx].in_use) {
        return idx;
    }
    return -1;
}

void *zc_std_tape_open(uint64_t max_nodes, uint64_t str_reserve, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (max_nodes == 0u || max_nodes > (uint64_t)SIZE_MAX ||
        str_reserve == 0u || str_reserve > (uint64_t)SIZE_MAX) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    ZcFlatTape tmp;
    memset(&tmp, 0, sizeof(tmp));
    ZcVmemStatus st = zc_tape_init(&tmp, (size_t)max_nodes, (size_t)str_reserve, 0u);
    if (st != ZC_VMEM_OK) {
        if (out_err != NULL) {
            *out_err = zc_vmem_status_to_errno(st);
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_tape_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_VMEM_SLOTS; ++i) {
        if (!g_zc_tape_pool[i].in_use) {
            g_zc_tape_pool[i].in_use = 1u;
            g_zc_tape_pool[i].tape = tmp;
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_tape_lock);

    if (slot < 0) {
        (void)zc_tape_destroy(&tmp);
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static tape pool exhausted */
        }
        return NULL;
    }
    return (void *)&g_zc_tape_pool[(unsigned)slot];
}

bool zc_std_tape_is_valid(void *h) {
    zc_spinlock_lock(&g_zc_tape_lock);
    int idx = zc_tape_slot_index_locked(h);
    bool ok = (idx >= 0) && (g_zc_tape_pool[(unsigned)idx].tape.nodes.base != NULL);
    zc_spinlock_unlock(&g_zc_tape_lock);
    return ok;
}

uint64_t zc_std_tape_begin_container(void *h, uint8_t kind, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    uint32_t open_idx = 0u;
    int32_t err = 0;

    zc_spinlock_lock(&g_zc_tape_lock);
    int idx = zc_tape_slot_index_locked(h);
    if (idx < 0) {
        err = -9; /* -EBADF */
    } else {
        ZcVmemStatus st = zc_tape_begin_container(&g_zc_tape_pool[(unsigned)idx].tape, kind, &open_idx);
        err = zc_vmem_status_to_errno(st);
    }
    zc_spinlock_unlock(&g_zc_tape_lock);

    if (out_err != NULL) {
        *out_err = err;
    }
    return (err == 0) ? (uint64_t)open_idx : 0u;
}

uint64_t zc_std_tape_push_i64(void *h, int64_t v, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    uint32_t node_idx = 0u;
    int32_t err = 0;

    zc_spinlock_lock(&g_zc_tape_lock);
    int idx = zc_tape_slot_index_locked(h);
    if (idx < 0) {
        err = -9; /* -EBADF */
    } else {
        ZcVmemStatus st = zc_tape_push_i64(&g_zc_tape_pool[(unsigned)idx].tape, v, &node_idx);
        err = zc_vmem_status_to_errno(st);
    }
    zc_spinlock_unlock(&g_zc_tape_lock);

    if (out_err != NULL) {
        *out_err = err;
    }
    return (err == 0) ? (uint64_t)node_idx : 0u;
}

int32_t zc_std_tape_end_container(void *h, uint64_t open_idx) {
    if (open_idx > (uint64_t)UINT32_MAX) {
        return -34; /* -ERANGE */
    }
    zc_spinlock_lock(&g_zc_tape_lock);
    int idx = zc_tape_slot_index_locked(h);
    int32_t rc = -9; /* -EBADF */
    if (idx >= 0) {
        ZcVmemStatus st = zc_tape_end_container(
            &g_zc_tape_pool[(unsigned)idx].tape, (uint32_t)open_idx, NULL);
        rc = zc_vmem_status_to_errno(st);
    }
    zc_spinlock_unlock(&g_zc_tape_lock);
    return rc;
}

uint64_t zc_std_tape_skip_subtree(void *h, uint64_t idx) {
    zc_spinlock_lock(&g_zc_tape_lock);
    int sidx = zc_tape_slot_index_locked(h);
    uint64_t res = 0u;
    if (sidx >= 0) {
        const ZcFlatTape *t = &g_zc_tape_pool[(unsigned)sidx].tape;
        uint32_t q = (idx > (uint64_t)UINT32_MAX) ? t->node_count : (uint32_t)idx;
        res = (uint64_t)zc_tape_skip_subtree(t, q);
    }
    zc_spinlock_unlock(&g_zc_tape_lock);
    return res;
}

uint64_t zc_std_tape_count_containers_prefix(void *h, uint64_t idx) {
    zc_spinlock_lock(&g_zc_tape_lock);
    int sidx = zc_tape_slot_index_locked(h);
    uint64_t res = 0u;
    if (sidx >= 0) {
        const ZcFlatTape *t = &g_zc_tape_pool[(unsigned)sidx].tape;
        uint32_t q = (idx > (uint64_t)UINT32_MAX) ? t->node_count : (uint32_t)idx;
        res = (uint64_t)zc_tape_count_containers_prefix(t, q);
    }
    zc_spinlock_unlock(&g_zc_tape_lock);
    return res;
}

uint64_t zc_std_tape_len(void *h) {
    zc_spinlock_lock(&g_zc_tape_lock);
    int sidx = zc_tape_slot_index_locked(h);
    uint64_t len = (sidx >= 0) ? (uint64_t)g_zc_tape_pool[(unsigned)sidx].tape.node_count : 0u;
    zc_spinlock_unlock(&g_zc_tape_lock);
    return len;
}

void zc_std_tape_close(void *h) {
    ZcFlatTape tmp;
    memset(&tmp, 0, sizeof(tmp));
    bool had_slot = false;

    zc_spinlock_lock(&g_zc_tape_lock);
    int idx = zc_tape_slot_index_locked(h);
    if (idx >= 0) {
        tmp = g_zc_tape_pool[(unsigned)idx].tape;
        memset(&g_zc_tape_pool[(unsigned)idx], 0, sizeof(ZcStdTapeSlot));
        had_slot = true;
    }
    zc_spinlock_unlock(&g_zc_tape_lock);

    if (had_slot) {
        (void)zc_tape_destroy(&tmp);
    }
}

/* -------------------------------------------------------------------------
 * 3. SwissMap (`ZcSwissMap`)
 * ------------------------------------------------------------------------- */

typedef struct {
    uint8_t    in_use;
    ZcSwissMap map;
} ZcStdSmapSlot;

static ZcStdSmapSlot g_zc_smap_pool[ZC_STD_MAX_VMEM_SLOTS];
static zc_spinlock_t g_zc_smap_lock = ZC_SPINLOCK_INIT;

static int zc_smap_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx >= 0 && g_zc_smap_pool[(unsigned)idx].in_use) {
        return idx;
    }
    return -1;
}

void *zc_std_smap_open(uint64_t initial_cap, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (initial_cap > (uint64_t)SIZE_MAX) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    ZcSwissMap tmp;
    memset(&tmp, 0, sizeof(tmp));
    ZcVmemStatus st = zc_smap_init(&tmp, (size_t)initial_cap);
    if (st != ZC_VMEM_OK) {
        if (out_err != NULL) {
            *out_err = zc_vmem_status_to_errno(st);
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_smap_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_VMEM_SLOTS; ++i) {
        if (!g_zc_smap_pool[i].in_use) {
            g_zc_smap_pool[i].in_use = 1u;
            g_zc_smap_pool[i].map = tmp;
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_smap_lock);

    if (slot < 0) {
        (void)zc_smap_destroy(&tmp);
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static smap pool exhausted */
        }
        return NULL;
    }
    return (void *)&g_zc_smap_pool[(unsigned)slot];
}

bool zc_std_smap_is_valid(void *h) {
    zc_spinlock_lock(&g_zc_smap_lock);
    int idx = zc_smap_slot_index_locked(h);
    bool ok = (idx >= 0) &&
              (g_zc_smap_pool[(unsigned)idx].map.ctrl.base != NULL) &&
              (g_zc_smap_pool[(unsigned)idx].map.slots.base != NULL);
    zc_spinlock_unlock(&g_zc_smap_lock);
    return ok;
}

int32_t zc_std_smap_put(void *h, uint64_t key, uint64_t val) {
    zc_spinlock_lock(&g_zc_smap_lock);
    int idx = zc_smap_slot_index_locked(h);
    int32_t rc = -9; /* -EBADF */
    if (idx >= 0) {
        ZcVmemStatus st = zc_smap_put(&g_zc_smap_pool[(unsigned)idx].map, key, val);
        rc = zc_vmem_status_to_errno(st);
    }
    zc_spinlock_unlock(&g_zc_smap_lock);
    return rc;
}

uint64_t zc_std_smap_get(void *h, uint64_t key, bool *out_found) {
    if (out_found != NULL) {
        *out_found = false;
    }
    uint64_t val = 0u;
    bool found = false;

    zc_spinlock_lock(&g_zc_smap_lock);
    int idx = zc_smap_slot_index_locked(h);
    if (idx >= 0) {
        ZcVmemStatus st = zc_smap_get(&g_zc_smap_pool[(unsigned)idx].map, key, &val);
        if (st == ZC_VMEM_OK) {
            found = true;
        }
    }
    zc_spinlock_unlock(&g_zc_smap_lock);

    if (out_found != NULL) {
        *out_found = found;
    }
    return found ? val : 0u;
}

bool zc_std_smap_del(void *h, uint64_t key) {
    zc_spinlock_lock(&g_zc_smap_lock);
    int idx = zc_smap_slot_index_locked(h);
    bool removed = false;
    if (idx >= 0) {
        removed = (zc_smap_del(&g_zc_smap_pool[(unsigned)idx].map, key) == ZC_VMEM_OK);
    }
    zc_spinlock_unlock(&g_zc_smap_lock);
    return removed;
}

uint64_t zc_std_smap_len(void *h) {
    zc_spinlock_lock(&g_zc_smap_lock);
    int idx = zc_smap_slot_index_locked(h);
    uint64_t len = (idx >= 0) ? (uint64_t)zc_smap_len(&g_zc_smap_pool[(unsigned)idx].map) : 0u;
    zc_spinlock_unlock(&g_zc_smap_lock);
    return len;
}

void zc_std_smap_close(void *h) {
    ZcSwissMap tmp;
    memset(&tmp, 0, sizeof(tmp));
    bool had_slot = false;

    zc_spinlock_lock(&g_zc_smap_lock);
    int idx = zc_smap_slot_index_locked(h);
    if (idx >= 0) {
        tmp = g_zc_smap_pool[(unsigned)idx].map;
        memset(&g_zc_smap_pool[(unsigned)idx], 0, sizeof(ZcStdSmapSlot));
        had_slot = true;
    }
    zc_spinlock_unlock(&g_zc_smap_lock);

    if (had_slot) {
        (void)zc_smap_destroy(&tmp);
    }
}

/* -------------------------------------------------------------------------
 * 4. CsrGraph (`ZcCsrGraph`)
 * ------------------------------------------------------------------------- */

typedef struct {
    uint8_t         in_use;
    zc_slot_state_t state;
    uint32_t        max_verts;
    uint32_t        max_edges;
    ZcCsrGraph      graph;
} ZcStdCsrSlot;

static ZcStdCsrSlot  g_zc_csr_pool[ZC_STD_MAX_VMEM_SLOTS];
static zc_spinlock_t g_zc_csr_lock = ZC_SPINLOCK_INIT;

static int zc_csr_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_csr_pool, sizeof(g_zc_csr_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx >= 0 && g_zc_csr_pool[(unsigned)idx].in_use &&
        zc_slot_state_is_ready(&g_zc_csr_pool[(unsigned)idx].state)) {
        return idx;
    }
    return -1;
}

static inline int zc_csr_acquire_slot(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_csr_pool, sizeof(g_zc_csr_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_csr_pool[(unsigned)idx].state)) {
        return -1;
    }
    return idx;
}

static inline int zc_csr_lock_excl_slot(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_csr_pool, sizeof(g_zc_csr_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_csr_pool[(unsigned)idx].state)) {
        return -1;
    }
    return idx;
}

void *zc_std_csr_open(uint32_t max_vertices, uint32_t max_edges, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (max_vertices == 0u || max_edges == 0u) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    ZcCsrGraph tmp;
    memset(&tmp, 0, sizeof(tmp));
    ZcVmemStatus st = zc_csr_init(&tmp, max_vertices, (size_t)max_edges, 0u);
    if (st != ZC_VMEM_OK) {
        if (out_err != NULL) {
            *out_err = zc_vmem_status_to_errno(st);
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_csr_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_VMEM_SLOTS; ++i) {
        if (!g_zc_csr_pool[i].in_use) {
            g_zc_csr_pool[i].in_use    = 1u;
            g_zc_csr_pool[i].max_verts = max_vertices;
            g_zc_csr_pool[i].max_edges = max_edges;
            g_zc_csr_pool[i].graph     = tmp;
            zc_slot_state_init(&g_zc_csr_pool[i].state, ZC_SLOT_READY_BIT);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_csr_lock);

    if (slot < 0) {
        (void)zc_csr_destroy(&tmp);
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static csr pool exhausted */
        }
        return NULL;
    }
    return (void *)&g_zc_csr_pool[(unsigned)slot];
}

bool zc_std_csr_is_valid(void *h) {
    int idx = zc_csr_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    bool ok = (g_zc_csr_pool[(unsigned)idx].graph.row_offsets.base != NULL);
    zc_slot_state_release(&g_zc_csr_pool[(unsigned)idx].state);
    return ok;
}

int32_t zc_std_csr_build(void *h, uint32_t num_v, const uint32_t *row_off, int64_t row_off_len,
                         const uint32_t *col_tgt, int64_t col_tgt_len,
                         const uint64_t *weights, int64_t weights_len) {
    if (num_v == 0u || row_off == NULL || row_off_len < 0 ||
        (uint64_t)row_off_len < (uint64_t)num_v + UINT64_C(1) ||
        col_tgt_len < 0 || weights_len < 0) {
        return -22; /* -EINVAL */
    }
    if (row_off[0] != 0u) {
        return -22; /* -EINVAL: row_off[0] must be 0 */
    }
    for (uint32_t u = 0u; u < num_v; ++u) {
        if (row_off[u] > row_off[u + 1u]) {
            return -22; /* -EINVAL: row_off must be monotone */
        }
    }
    uint32_t total_edges = row_off[num_v];
    if ((uint64_t)total_edges > (uint64_t)col_tgt_len ||
        (uint64_t)total_edges > (uint64_t)weights_len) {
        return -22; /* -EINVAL */
    }
    if (total_edges > 0u && (col_tgt == NULL || weights == NULL)) {
        return -22; /* -EINVAL */
    }
    for (uint32_t e = 0u; e < total_edges; ++e) {
        if (col_tgt[e] >= num_v) {
            return -34; /* -ERANGE: edge target out of range */
        }
        if (weights[e] >= (uint64_t)ZC_CSR_INF) {
            return -34; /* -ERANGE: weight exceeds tropical finite bound */
        }
    }

    int idx = zc_csr_lock_excl_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    ZcStdCsrSlot *slot = &g_zc_csr_pool[(unsigned)idx];
    if (num_v > slot->max_verts || total_edges > slot->max_edges) {
        zc_slot_state_unlock_excl(&slot->state);
        return -12; /* -ENOMEM: exceeds reserved CSR capacity */
    }

    ZcCsrGraph *g = &slot->graph;
    g->num_verts   = num_v;
    g->num_edges   = 0u;
    g->built_verts = 0u;
    uint32_t zero  = 0u;
    memcpy(g->row_offsets.base, &zero, sizeof(uint32_t));
    g->row_offsets.used_bytes  = sizeof(uint32_t);
    g->col_targets.used_bytes  = 0u;
    g->edge_weights.used_bytes = 0u;

    int32_t rc = 0;
    for (uint32_t u = 0u; u < num_v && rc == 0; ++u) {
        uint32_t beg = row_off[u];
        uint32_t end = row_off[u + 1u];
        for (uint32_t e = beg; e < end; ++e) {
            ZcVmemStatus st = zc_csr_push_edge(g, col_tgt[e], (int64_t)weights[e]);
            if (st != ZC_VMEM_OK) {
                rc = zc_vmem_status_to_errno(st);
                break;
            }
        }
        if (rc == 0) {
            ZcVmemStatus st = zc_csr_finish_vertex(g);
            if (st != ZC_VMEM_OK) {
                rc = zc_vmem_status_to_errno(st);
            }
        }
    }
    zc_slot_state_unlock_excl(&slot->state);
    return rc;
}

int32_t zc_std_csr_tropical_sssp(void *h, uint32_t src, uint64_t *out_dist, int64_t out_dist_len) {
    if (out_dist == NULL || out_dist_len <= 0) {
        return -22; /* -EINVAL */
    }

    int idx = zc_csr_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    ZcStdCsrSlot *slot = &g_zc_csr_pool[(unsigned)idx];
    const ZcCsrGraph *g = &slot->graph;
    if (g->num_verts == 0u || g->built_verts != g->num_verts) {
        zc_slot_state_release(&slot->state);
        return -22; /* -EINVAL: graph not yet built */
    }
    if (src >= g->num_verts) {
        zc_slot_state_release(&slot->state);
        return -34; /* -ERANGE */
    }
    if ((uint64_t)out_dist_len < (uint64_t)g->num_verts) {
        zc_slot_state_release(&slot->state);
        return -22; /* -EINVAL */
    }

    int32_t rc = 0;
    const uint32_t n = g->num_verts;
    if (n <= 256u) {
        int64_t dist[256];
        for (uint32_t i = 0u; i < n; ++i) {
            dist[i] = ZC_CSR_INF;
        }
        dist[src] = 0;

        for (uint32_t pass = 0u; pass + 1u < n; ++pass) {
            bool changed = false;
            ZcVmemStatus st = zc_csr_tropical_relax_step(g, dist, dist, &changed);
            if (st != ZC_VMEM_OK) {
                rc = zc_vmem_status_to_errno(st);
                break;
            }
            if (!changed) {
                break;
            }
        }
        if (rc == 0) {
            for (uint32_t i = 0u; i < n; ++i) {
                out_dist[i] = (uint64_t)dist[i];
            }
        }
    } else {
        /* Large-graph zero-malloc, O(1)-stack branchless tropical (min, +) relaxation directly in out_dist */
        for (uint32_t i = 0u; i < n; ++i) {
            out_dist[i] = (uint64_t)ZC_CSR_INF;
        }
        out_dist[src] = 0u;

        for (uint32_t pass = 0u; pass + 1u < n; ++pass) {
            uint64_t changed_acc = 0u;
            for (uint32_t u = 0u; u < n; ++u) {
                int64_t  du   = (int64_t)out_dist[u];
                uint32_t rbeg = zc_csr_row_begin(g, u);
                uint32_t rend = zc_csr_row_end(g, u);
                if (rend > g->num_edges) {
                    rc = -34; /* -ERANGE */
                    break;
                }
                uint64_t u_du       = (uint64_t)du;
                uint64_t reach_mask = (uint64_t)0u - (uint64_t)(du < ZC_CSR_INF);
                for (uint32_t e = rbeg; e < rend; ++e) {
                    uint32_t v = 0u;
                    int64_t  w = 0;
                    memcpy(&v, g->col_targets.base + (size_t)e * sizeof(uint32_t), sizeof(uint32_t));
                    memcpy(&w, g->edge_weights.base + (size_t)e * sizeof(int64_t), sizeof(int64_t));

                    uint64_t u_sum       = u_du + (uint64_t)w;
                    uint64_t u_cand      = (reach_mask & u_sum) | (~reach_mask & (uint64_t)ZC_CSR_INF);
                    int64_t  cand        = (int64_t)u_cand;
                    int64_t  cur         = (int64_t)out_dist[v];
                    uint64_t better      = (uint64_t)(cand < cur);
                    uint64_t better_mask = (uint64_t)0u - better;
                    out_dist[v]          = (better_mask & (uint64_t)cand) | (~better_mask & (uint64_t)cur);
                    changed_acc         |= better;
                }
            }
            if (rc != 0 || changed_acc == 0u) {
                break;
            }
        }
    }

    zc_slot_state_release(&slot->state);
    return rc;
}

void zc_std_csr_close(void *h) {
    ZcCsrGraph tmp;
    memset(&tmp, 0, sizeof(tmp));
    bool had_slot = false;

    zc_spinlock_lock(&g_zc_csr_lock);
    int idx = zc_csr_slot_index_locked(h);
    if (idx >= 0) {
        ZcStdCsrSlot *slot = &g_zc_csr_pool[(unsigned)idx];
        zc_slot_state_close_drain(&slot->state);
        tmp = slot->graph;
        memset(&slot->graph, 0, sizeof(slot->graph));
        slot->max_verts = 0u;
        slot->max_edges = 0u;
        slot->in_use    = 0u;
        had_slot = true;
    }
    zc_spinlock_unlock(&g_zc_csr_lock);

    if (had_slot) {
        (void)zc_csr_destroy(&tmp);
    }
}

/* =========================================================================
 * std/nvme.zc — ZC 4.5 Amdahl NVMe/SSD Ring, `disk soa` & `u4` Streaming
 *               (Portable Linux io_uring/O_DIRECT + POSIX pread + Win32 ReadFile,
 *                ZERO dynamic heap allocation, fixed static .bss slot pool)
 * ========================================================================= */

#ifndef ZC_STD_MAX_NVME_RINGS
#define ZC_STD_MAX_NVME_RINGS 32u
#endif

typedef struct {
    uint8_t       in_use;
    uint8_t       ready;
    uint32_t      refcnt;
    zc_spinlock_t op_lock;
    ZcNvmeRing    ring;
} ZcStdNvmeSlot;

static ZcStdNvmeSlot g_zc_nvme_pool[ZC_STD_MAX_NVME_RINGS];
static zc_spinlock_t g_zc_nvme_pool_lock = ZC_SPINLOCK_INIT;

static int zc_nvme_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_nvme_pool, sizeof(g_zc_nvme_pool[0]), ZC_STD_MAX_NVME_RINGS);
    if (idx >= 0 && g_zc_nvme_pool[(unsigned)idx].in_use && g_zc_nvme_pool[(unsigned)idx].ready) {
        return idx;
    }
    return -1;
}

static int zc_nvme_acquire_slot(const void *handle) {
    zc_spinlock_lock(&g_zc_nvme_pool_lock);
    int idx = zc_nvme_slot_index_locked(handle);
    if (idx >= 0) {
        g_zc_nvme_pool[(unsigned)idx].refcnt++;
    }
    zc_spinlock_unlock(&g_zc_nvme_pool_lock);
    return idx;
}

static void zc_nvme_release_slot(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_NVME_RINGS) {
        return;
    }
    zc_spinlock_lock(&g_zc_nvme_pool_lock);
    ZcStdNvmeSlot *slot = &g_zc_nvme_pool[(unsigned)idx];
    if (slot->refcnt > 0u) {
        slot->refcnt--;
    }
    zc_spinlock_unlock(&g_zc_nvme_pool_lock);
}

void *zc_std_nvme_open_ring(uint32_t qd, uint32_t slot_bytes, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (qd == 0u || qd > ZC_NVME_MAX_QD || slot_bytes == 0u) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_nvme_pool_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_NVME_RINGS; ++i) {
        if (!g_zc_nvme_pool[i].in_use) {
            g_zc_nvme_pool[i].in_use = 1u;
            g_zc_nvme_pool[i].ready  = 0u;
            g_zc_nvme_pool[i].refcnt = 0u;
            zc_spinlock_unlock(&g_zc_nvme_pool[i].op_lock);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_nvme_pool_lock);

    if (slot < 0) {
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static NVMe ring pool exhausted */
        }
        return NULL;
    }

    int rc = zc_nvme_ring_init(&g_zc_nvme_pool[(unsigned)slot].ring, qd, slot_bytes);
    if (rc != 0) {
        zc_spinlock_lock(&g_zc_nvme_pool_lock);
        g_zc_nvme_pool[(unsigned)slot].in_use = 0u;
        g_zc_nvme_pool[(unsigned)slot].ready  = 0u;
        zc_spinlock_unlock(&g_zc_nvme_pool_lock);
        if (out_err != NULL) {
            *out_err = (int32_t)rc;
        }
        return NULL;
    }

    zc_spinlock_lock(&g_zc_nvme_pool_lock);
    g_zc_nvme_pool[(unsigned)slot].ready = 1u;
    zc_spinlock_unlock(&g_zc_nvme_pool_lock);
    return (void *)&g_zc_nvme_pool[(unsigned)slot];
}

bool zc_std_nvme_is_valid(void *h) {
    zc_spinlock_lock(&g_zc_nvme_pool_lock);
    int idx = zc_nvme_slot_index_locked(h);
    bool ok = (idx >= 0) && g_zc_nvme_pool[(unsigned)idx].ring.open;
    zc_spinlock_unlock(&g_zc_nvme_pool_lock);
    return ok;
}

bool zc_std_nvme_is_native_uring(void *h) {
    int idx = zc_nvme_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    ZcStdNvmeSlot *slot = &g_zc_nvme_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->op_lock);
    bool is_nat = slot->ring.open && slot->ring.using_io_uring;
    zc_spinlock_unlock(&slot->op_lock);
    zc_nvme_release_slot(idx);
    return is_nat;
}

uint32_t zc_std_nvme_in_flight(void *h) {
    int idx = zc_nvme_acquire_slot(h);
    if (idx < 0) {
        return 0u;
    }
    ZcStdNvmeSlot *slot = &g_zc_nvme_pool[(unsigned)idx];
    zc_spinlock_lock(&slot->op_lock);
    uint32_t inflight = slot->ring.open ? slot->ring.in_flight : 0u;
    zc_spinlock_unlock(&slot->op_lock);
    zc_nvme_release_slot(idx);
    return inflight;
}

int32_t zc_std_nvme_close_ring(void *h) {
    zc_spinlock_lock(&g_zc_nvme_pool_lock);
    int idx = zc_nvme_slot_index_locked(h);
    if (idx < 0) {
        zc_spinlock_unlock(&g_zc_nvme_pool_lock);
        return -9; /* -EBADF */
    }
    ZcStdNvmeSlot *slot = &g_zc_nvme_pool[(unsigned)idx];
    if (slot->refcnt > 0u) {
        zc_spinlock_unlock(&g_zc_nvme_pool_lock);
        return -EBUSY;
    }

    zc_spinlock_lock(&slot->op_lock);
    int rc = zc_nvme_ring_close(&slot->ring);
    zc_spinlock_unlock(&slot->op_lock);

    if (rc == 0) {
        slot->ready  = 0u;
        slot->in_use = 0u;
    }
    zc_spinlock_unlock(&g_zc_nvme_pool_lock);
    return (int32_t)rc;
}

uint32_t zc_std_nvme_little_law_depth(uint64_t ssd_lat_ns, uint64_t calc_ns) {
    uint64_t d = zc_little_law_min_depth(ssd_lat_ns, calc_ns);
    return (d > (uint64_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)d;
}

uint32_t zc_std_nvme_gpu_sram_stride(uint32_t cols) {
    return zc_gpu_sram_coprime_stride(cols);
}

int32_t zc_std_nvme_write_disk_soa(const uint8_t *path, int64_t path_len, uint32_t num_cols,
                                   uint32_t num_rows, const uint64_t *flat_cols,
                                   int64_t flat_cols_len) {
    char path_buf[1024];
    int32_t prc = zc_std_copy_cpath(path, path_len, path_buf);
    if (prc != 0) {
        return prc;
    }
    if (num_cols == 0u || num_cols > ZC_DISK_SOA_MAX_COLS || num_rows == 0u ||
        flat_cols == NULL || flat_cols_len < 0) {
        return -22; /* -EINVAL */
    }
    uint64_t need_elems = (uint64_t)num_cols * (uint64_t)num_rows;
    if (need_elems > (uint64_t)flat_cols_len) {
        return -22; /* -EINVAL */
    }

    const void *col_ptrs[ZC_DISK_SOA_MAX_COLS];
    for (uint32_t c = 0u; c < num_cols; ++c) {
        col_ptrs[c] = (const void *)(flat_cols + (size_t)c * (size_t)num_rows);
    }

    int rc = zc_disk_soa_write_file(
        path_buf,
        num_cols,
        (uint64_t)num_rows,
        (uint32_t)sizeof(uint64_t),
        col_ptrs,
        NULL
    );
    return (int32_t)rc;
}

uint64_t zc_std_nvme_read_disk_soa_sum(void *ring_h, const uint8_t *path, int64_t path_len,
                                       uint64_t col_mask, uint64_t *out_bytes_read,
                                       int32_t *out_err) {
    if (out_bytes_read != NULL) {
        *out_bytes_read = 0u;
    }
    if (out_err != NULL) {
        *out_err = 0;
    }

    char path_buf[1024];
    int32_t prc = zc_std_copy_cpath(path, path_len, path_buf);
    if (prc != 0) {
        if (out_err != NULL) {
            *out_err = prc;
        }
        return 0u;
    }

    int idx = zc_nvme_acquire_slot(ring_h);
    if (idx < 0) {
        if (out_err != NULL) {
            *out_err = -9; /* -EBADF */
        }
        return 0u;
    }

    int fd = -1;
    bool is_direct = false;
    int open_rc = zc_nvme_open_file(path_buf, true, &fd, &is_direct);
    (void)is_direct;
    if (open_rc != 0 || fd < 0) {
        zc_nvme_release_slot(idx);
        if (out_err != NULL) {
            *out_err = (open_rc < 0) ? (int32_t)open_rc : -5;
        }
        return 0u;
    }

    ZcStdNvmeSlot *slot = &g_zc_nvme_pool[(unsigned)idx];
    uint64_t sum_acc     = 0u;
    uint64_t bytes_total = 0u;
    int      err_rc      = 0;

    zc_spinlock_lock(&slot->op_lock);
    ZcNvmeRing *ring = &slot->ring;

    ZcDiskSoaHeader hdr;
    memset(&hdr, 0, sizeof(hdr));
    err_rc = zc_disk_soa_read_header(ring, fd, &hdr);
    if (err_rc == 0) {
        if (hdr.elem_bytes != (uint32_t)sizeof(uint64_t) ||
            hdr.num_cols == 0u || hdr.num_cols > ZC_DISK_SOA_MAX_COLS ||
            hdr.num_rows > UINT64_MAX / (uint64_t)sizeof(uint64_t)) {
            err_rc = -22; /* -EINVAL */
        }
    }

    if (err_rc == 0) {
        uint32_t sel_cols[ZC_DISK_SOA_MAX_COLS];
        uint32_t n_sel = 0u;
        for (uint32_t c = 0u; c < hdr.num_cols; ++c) {
            if ((col_mask & (UINT64_C(1) << c)) != 0u) {
                sel_cols[n_sel++] = c;
            }
        }

        if (n_sel > 0u) {
            uint64_t col_raw_bytes  = hdr.num_rows * (uint64_t)sizeof(uint64_t);
            uint64_t chunk_sz       = (uint64_t)ring->slot_stride;
            uint64_t chunks_per_col = (col_raw_bytes + chunk_sz - UINT64_C(1)) / chunk_sz;
            uint64_t total_tasks    = (uint64_t)n_sel * chunks_per_col;

            uint32_t slot_valid_len[ZC_NVME_MAX_QD];
            uint32_t free_slots[ZC_NVME_MAX_QD];
            uint32_t n_free = ring->qd;
            for (uint32_t i = 0u; i < ring->qd; ++i) {
                free_slots[i]     = i;
                slot_valid_len[i] = 0u;
            }

            uint64_t next_task = 0u;
            while (next_task < total_tasks || ring->in_flight > 0u) {
                uint32_t staged_now = 0u;
                while (err_rc == 0 && next_task < total_tasks && n_free > 0u) {
                    uint32_t s   = free_slots[--n_free];
                    uint32_t ci  = (uint32_t)(next_task / chunks_per_col);
                    uint64_t chi = next_task % chunks_per_col;
                    uint32_t col = sel_cols[ci];

                    uint64_t col_off = chi * chunk_sz;
                    uint64_t rem     = col_raw_bytes - col_off;
                    uint32_t valid   = (rem < chunk_sz) ? (uint32_t)rem : (uint32_t)chunk_sz;
                    size_t   read_len = 0u;
                    if (col_off > UINT64_MAX - hdr.col_offsets[col] ||
                        !zc_nvme_ceil_align_size((size_t)valid, ring->page_size, &read_len) ||
                        read_len > ring->slot_stride) {
                        free_slots[n_free++] = s;
                        err_rc = -ERANGE;
                        break;
                    }

                    int rc = zc_nvme_ring_submit_read(
                        ring, fd, s, hdr.col_offsets[col] + col_off, (uint32_t)read_len
                    );
                    if (rc != 0) {
                        free_slots[n_free++] = s;
                        err_rc = rc;
                        break;
                    }
                    slot_valid_len[s] = valid;
                    next_task++;
                    staged_now++;
                }

                if (staged_now > 0u) {
                    int flushed = zc_nvme_ring_flush(ring);
                    if (flushed < 0) {
                        err_rc = flushed;
                        for (uint32_t i = 0u; i < ring->qd; ++i) {
                            if (ring->states[i] == ZC_NVME_STAGED) {
                                ring->states[i] = ZC_NVME_IDLE;
                                ring->staged_count--;
                                free_slots[n_free++] = i;
                            }
                        }
                    }
                }

                if (ring->in_flight > 0u) {
                    uint32_t reaped_slots[ZC_NVME_MAX_QD];
                    int32_t  reaped_res[ZC_NVME_MAX_QD];
                    uint32_t got = 0u;
                    uint32_t half = (ring->in_flight >= 4u) ? (ring->in_flight / 2u) : 1u;
                    uint32_t min_wait = (next_task >= total_tasks || err_rc != 0)
                                            ? ring->in_flight
                                            : half;
                    int rc = zc_nvme_ring_reap(
                        ring, min_wait, reaped_slots, reaped_res, ring->qd, &got
                    );
                    if (rc != 0) {
                        if (err_rc == 0) {
                            err_rc = rc;
                        }
                        break;
                    }
                    for (uint32_t k = 0u; k < got; ++k) {
                        uint32_t s     = reaped_slots[k];
                        int32_t  res   = reaped_res[k];
                        uint32_t valid = slot_valid_len[s];
                        if (res < (int32_t)valid || (valid % (uint32_t)sizeof(uint64_t)) != 0u) {
                            if (err_rc == 0) {
                                err_rc = (res < 0) ? (int)res : -EIO;
                            }
                        } else if (err_rc == 0) {
                            const uint8_t *buf = zc_nvme_slot_buf(ring, s);
                            uint32_t n_u64 = valid / (uint32_t)sizeof(uint64_t);
                            for (uint32_t j = 0u; j < n_u64; ++j) {
                                uint64_t val = 0u;
                                memcpy(&val, buf + (size_t)j * sizeof(uint64_t), sizeof(val));
                                sum_acc += val;
                            }
                            bytes_total += (uint64_t)valid;
                        }
                        free_slots[n_free++] = s;
                    }
                } else if (err_rc != 0) {
                    break;
                }
            }
        }
    }

    zc_spinlock_unlock(&slot->op_lock);
    (void)zc_nvme_close_file(fd);
    zc_nvme_release_slot(idx);

    if (out_bytes_read != NULL) {
        *out_bytes_read = (err_rc == 0) ? bytes_total : 0u;
    }
    if (out_err != NULL) {
        *out_err = (int32_t)err_rc;
    }
    return (err_rc == 0) ? sum_acc : 0u;
}

int32_t zc_std_nvme_write_u4_file(const uint8_t *path, int64_t path_len, const uint8_t *nibbles,
                                  int64_t num_weights) {
    char path_buf[1024];
    int32_t prc = zc_std_copy_cpath(path, path_len, path_buf);
    if (prc != 0) {
        return prc;
    }
    if (num_weights < 0 || (num_weights > 0 && nibbles == NULL)) {
        return -22; /* -EINVAL */
    }

#if defined(_WIN32)
    int fd = _open(path_buf, _O_WRONLY | _O_CREAT | _O_TRUNC | _O_BINARY, _S_IREAD | _S_IWRITE);
    if (fd < 0) {
        return (int32_t)(-errno);
    }
#else
    int fd = open(path_buf, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        return (int32_t)(-errno);
    }
#endif

    uint8_t  packed_buf[4096];
    uint64_t total_w  = (uint64_t)num_weights;
    uint64_t done_w   = 0u;
    uint64_t byte_off = 0u;
    int      rc       = 0;

    while (done_w < total_w && rc == 0) {
        uint64_t rem     = total_w - done_w;
        uint64_t chunk_w = (rem > UINT64_C(8192)) ? UINT64_C(8192) : rem;
        rc = zc_u4_pack_bytes(nibbles + (size_t)done_w, chunk_w, packed_buf);
        if (rc != 0) {
            break;
        }
        uint64_t chunk_bytes = zc_u4_packed_size(chunk_w);
        rc = zc_nvme_portable_pwrite_all(fd, packed_buf, (size_t)chunk_bytes, byte_off);
        done_w   += chunk_w;
        byte_off += chunk_bytes;
    }

    (void)zc_nvme_close_file(fd);
    return (int32_t)rc;
}

uint64_t zc_std_nvme_stream_dot_u4(void *ring_h, const uint8_t *path, int64_t path_len,
                                   uint64_t num_weights, const uint32_t *acts, int64_t acts_len,
                                   uint64_t *out_disk_bytes, int32_t *out_err) {
    if (out_disk_bytes != NULL) {
        *out_disk_bytes = 0u;
    }
    if (out_err != NULL) {
        *out_err = 0;
    }

    char path_buf[1024];
    int32_t prc = zc_std_copy_cpath(path, path_len, path_buf);
    if (prc != 0) {
        if (out_err != NULL) {
            *out_err = prc;
        }
        return 0u;
    }
    if (acts_len < 0 || (uint64_t)acts_len < num_weights ||
        (num_weights > 0u && acts == NULL)) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return 0u;
    }

    int idx = zc_nvme_acquire_slot(ring_h);
    if (idx < 0) {
        if (out_err != NULL) {
            *out_err = -9; /* -EBADF */
        }
        return 0u;
    }

    int fd = -1;
    bool is_direct = false;
    int open_rc = zc_nvme_open_file(path_buf, true, &fd, &is_direct);
    (void)is_direct;
    if (open_rc != 0 || fd < 0) {
        zc_nvme_release_slot(idx);
        if (out_err != NULL) {
            *out_err = (open_rc < 0) ? (int32_t)open_rc : -5;
        }
        return 0u;
    }

    ZcStdNvmeSlot *slot = &g_zc_nvme_pool[(unsigned)idx];
    uint64_t dot        = 0u;
    uint64_t disk_bytes = 0u;

    zc_spinlock_lock(&slot->op_lock);
    int rc = zc_nvme_stream_dot_u4(&slot->ring, fd, 0u, num_weights, acts, &dot, &disk_bytes);
    zc_spinlock_unlock(&slot->op_lock);

    (void)zc_nvme_close_file(fd);
    zc_nvme_release_slot(idx);

    if (out_disk_bytes != NULL) {
        *out_disk_bytes = (rc == 0) ? disk_bytes : 0u;
    }
    if (out_err != NULL) {
        *out_err = (int32_t)rc;
    }
    return (rc == 0) ? dot : 0u;
}

/* =========================================================================
 * std/uma.zc — ZC 4.5 SoC DMA/UMA & Lock-Free Simultaneous Sharing Engine
 *              (UmaBuffer, TripleBuf, SeqLock — ZERO dynamic allocation,
 *               fixed static .bss slot pools, portable Linux/POSIX/Win32)
 * ========================================================================= */

#ifndef ZC_STD_MAX_UMA_SLOTS
#define ZC_STD_MAX_UMA_SLOTS 32u
#endif

/* -------------------------------------------------------------------------
 * 1. UmaBuffer (`ZcUmaBuffer`)
 * ------------------------------------------------------------------------- */

typedef struct {
    uint8_t         in_use;
    zc_slot_state_t state;
    zc_spinlock_t   io_lock;
    ZcUmaBuffer     buf;
} ZcStdUmaSlot;

static ZcStdUmaSlot  g_zc_uma_pool[ZC_STD_MAX_UMA_SLOTS];
static zc_spinlock_t g_zc_uma_pool_lock = ZC_SPINLOCK_INIT;

static int zc_uma_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_uma_pool, sizeof(g_zc_uma_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx >= 0 && g_zc_uma_pool[(unsigned)idx].in_use &&
        zc_slot_state_is_ready(&g_zc_uma_pool[(unsigned)idx].state)) {
        return idx;
    }
    return -1;
}

static inline int zc_uma_acquire_slot(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_uma_pool, sizeof(g_zc_uma_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx < 0) {
        return -1;
    }
    if (!zc_slot_state_acquire(&g_zc_uma_pool[(unsigned)idx].state)) {
        return -1;
    }
    return idx;
}

static inline void zc_uma_release_slot(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_UMA_SLOTS) {
        return;
    }
    zc_slot_state_release(&g_zc_uma_pool[(unsigned)idx].state);
}

void *zc_std_uma_open(uint64_t bytes, uint32_t coherency_mode, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    if (bytes == 0u || bytes > (uint64_t)SIZE_MAX ||
        (coherency_mode != (uint32_t)ZC_DMA_COHERENT_HARDWARE &&
         coherency_mode != (uint32_t)ZC_DMA_NONCOHERENT_EXPLICIT)) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_uma_pool_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_UMA_SLOTS; ++i) {
        if (!g_zc_uma_pool[i].in_use) {
            g_zc_uma_pool[i].in_use = 1u;
            zc_slot_state_init(&g_zc_uma_pool[i].state, 0u);
            zc_spinlock_unlock(&g_zc_uma_pool[i].io_lock);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_uma_pool_lock);

    if (slot < 0) {
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static UMA pool exhausted */
        }
        return NULL;
    }

    int rc = zc_uma_open(&g_zc_uma_pool[(unsigned)slot].buf,
                         (size_t)bytes,
                         (ZcDmaCoherency)coherency_mode);
    if (rc != 0) {
        zc_spinlock_lock(&g_zc_uma_pool_lock);
        zc_slot_state_init(&g_zc_uma_pool[(unsigned)slot].state, 0u);
        g_zc_uma_pool[(unsigned)slot].in_use = 0u;
        zc_spinlock_unlock(&g_zc_uma_pool_lock);
        if (out_err != NULL) {
            *out_err = (int32_t)rc;
        }
        return NULL;
    }

    zc_slot_state_init(&g_zc_uma_pool[(unsigned)slot].state, ZC_SLOT_READY_BIT);
    return (void *)&g_zc_uma_pool[(unsigned)slot];
}

bool zc_std_uma_is_valid(void *h) {
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    bool ok = (g_zc_uma_pool[(unsigned)idx].buf.base != NULL);
    zc_uma_release_slot(idx);
    return ok;
}

bool zc_std_uma_is_sealed(void *h) {
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    bool sealed = g_zc_uma_pool[(unsigned)idx].buf.sealed;
    zc_uma_release_slot(idx);
    return sealed;
}

uint64_t zc_std_uma_len(void *h) {
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return 0u;
    }
    uint64_t n = (uint64_t)g_zc_uma_pool[(unsigned)idx].buf.mapped_bytes;
    zc_uma_release_slot(idx);
    return n;
}

int32_t zc_std_uma_acquire_read(void *h, uint32_t engine_id) {
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    int rc = zc_uma_acquire_read(&g_zc_uma_pool[(unsigned)idx].buf, engine_id);
    zc_uma_release_slot(idx);
    return (int32_t)rc;
}

int32_t zc_std_uma_release_read(void *h, uint32_t engine_id) {
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    int rc = zc_uma_release_read(&g_zc_uma_pool[(unsigned)idx].buf, engine_id);
    zc_uma_release_slot(idx);
    return (int32_t)rc;
}

int32_t zc_std_uma_acquire_write(void *h, uint32_t engine_id) {
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    int rc = zc_uma_acquire_write(&g_zc_uma_pool[(unsigned)idx].buf, engine_id);
    zc_uma_release_slot(idx);
    return (int32_t)rc;
}

int32_t zc_std_uma_release_write(void *h, uint32_t engine_id) {
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    int rc = zc_uma_release_write(&g_zc_uma_pool[(unsigned)idx].buf, engine_id);
    zc_uma_release_slot(idx);
    return (int32_t)rc;
}

int64_t zc_std_uma_write_bytes(void *h, uint64_t off, const uint8_t *src, int64_t src_len) {
    if (src_len < 0 || (src_len > 0 && src == NULL)) {
        return -22; /* -EINVAL */
    }
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    ZcStdUmaSlot *slot = &g_zc_uma_pool[(unsigned)idx];
    ZcUmaBuffer *buf = &slot->buf;
    zc_spinlock_lock(&slot->io_lock);
    /* Reject writes if kernel write-seal (F_SEAL_WRITE = 0x0008) is active;
     * note that buf->sealed on Linux denotes size-sealing (SHRINK|GROW|SEAL). */
    if ((buf->seals_mask & 0x0008u) != 0u) {
        zc_spinlock_unlock(&slot->io_lock);
        zc_uma_release_slot(idx);
        return -13; /* -EACCES */
    }
    if (zc_uma_active_readers(buf) != 0u ||
        zc_dma_atomic_load_u64_acq(&buf->xfer_state) == (uint64_t)ZC_DMA_XFER_IN_FLIGHT) {
        zc_spinlock_unlock(&slot->io_lock);
        zc_uma_release_slot(idx);
        return -16; /* -EBUSY */
    }
    uint64_t cap = (uint64_t)buf->mapped_bytes;
    uint64_t n = (uint64_t)src_len;
    if (buf->base == NULL || off > cap || n > cap - off) {
        zc_spinlock_unlock(&slot->io_lock);
        zc_uma_release_slot(idx);
        return -34; /* -ERANGE */
    }
    if (n > 0u) {
        memcpy(buf->base + (size_t)off, src, (size_t)n);
    }
    zc_spinlock_unlock(&slot->io_lock);
    zc_uma_release_slot(idx);
    return src_len;
}

int64_t zc_std_uma_read_bytes(void *h, uint64_t off, uint8_t *dst, int64_t dst_len) {
    if (dst_len < 0 || (dst_len > 0 && dst == NULL)) {
        return -22; /* -EINVAL */
    }
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return -9; /* -EBADF */
    }
    ZcStdUmaSlot *slot = &g_zc_uma_pool[(unsigned)idx];
    ZcUmaBuffer *buf = &slot->buf;
    zc_spinlock_lock(&slot->io_lock);
    uint64_t cap = (uint64_t)buf->mapped_bytes;
    uint64_t n = (uint64_t)dst_len;
    if (buf->base == NULL || off > cap || n > cap - off) {
        zc_spinlock_unlock(&slot->io_lock);
        zc_uma_release_slot(idx);
        return -34; /* -ERANGE */
    }
    if (n > 0u) {
        memcpy(dst, buf->base + (size_t)off, (size_t)n);
    }
    zc_spinlock_unlock(&slot->io_lock);
    zc_uma_release_slot(idx);
    return dst_len;
}

uint32_t zc_std_uma_sgl_count(void *h, uint64_t off, uint64_t len, uint32_t page_gran,
                              int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        if (out_err != NULL) {
            *out_err = -9; /* -EBADF */
        }
        return 0u;
    }
    ZcDmaSgl sgl;
    int rc = zc_dma_build_sgl(&g_zc_uma_pool[(unsigned)idx].buf, off, len, page_gran, &sgl);
    zc_uma_release_slot(idx);
    if (rc != 0) {
        if (out_err != NULL) {
            *out_err = (int32_t)rc;
        }
        return 0u;
    }
    if (sgl.total_bytes != len) {
        if (out_err != NULL) {
            *out_err = -5; /* -EIO */
        }
        return 0u;
    }
    return sgl.count;
}

bool zc_std_uma_verify_disjoint_slices(void *h, const uint64_t *offs, int64_t offs_len,
                                       const uint64_t *lens, int64_t lens_len) {
    if (offs == NULL || lens == NULL || offs_len <= 0 || offs_len != lens_len ||
        offs_len > (int64_t)ZC_UMA_MAX_PARTITIONS) {
        return false;
    }
    int idx = zc_uma_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    ZcSimultaneousSlicePlan plan;
    zc_uma_plan_init(&plan);
    for (int64_t i = 0; i < offs_len; ++i) {
        int arc = zc_uma_plan_add(&plan, offs[i], lens[i], ZC_ENGINE_CPU + (uint32_t)i, 0u);
        if (arc != 0) {
            zc_uma_release_slot(idx);
            return false;
        }
    }
    int vrc = zc_uma_verify_disjoint_plan(&g_zc_uma_pool[(unsigned)idx].buf, &plan);
    zc_uma_release_slot(idx);
    return (vrc == 0) && (plan.certified == 1u);
}

int32_t zc_std_uma_close(void *h) {
    zc_spinlock_lock(&g_zc_uma_pool_lock);
    int idx = zc_uma_slot_index_locked(h);
    if (idx < 0) {
        zc_spinlock_unlock(&g_zc_uma_pool_lock);
        return -9; /* -EBADF */
    }
    ZcStdUmaSlot *slot = &g_zc_uma_pool[(unsigned)idx];
    if (!zc_slot_state_try_close_idle(&slot->state)) {
        zc_spinlock_unlock(&g_zc_uma_pool_lock);
        return -EBUSY;
    }
    int rc = zc_uma_close(&slot->buf);
    if (rc == 0) {
        slot->in_use = 0u;
    } else {
        zc_slot_state_init(&slot->state, ZC_SLOT_READY_BIT);
    }
    zc_spinlock_unlock(&g_zc_uma_pool_lock);
    return (int32_t)rc;
}

/* -------------------------------------------------------------------------
 * 2. TripleBuf (`ZcTripleBuf` backed by an owned `ZcUmaBuffer`)
 *    Shared pool exported for `zclang_std_shim_inline.h`
 * ------------------------------------------------------------------------- */

ZcStdTbufSlot g_zc_tbuf_pool[ZC_STD_MAX_UMA_SLOTS];
static zc_spinlock_t g_zc_tbuf_pool_lock = ZC_SPINLOCK_INIT;

static int zc_tbuf_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_tbuf_pool, sizeof(g_zc_tbuf_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx >= 0 && g_zc_tbuf_pool[(unsigned)idx].in_use &&
        zc_slot_state_is_ready(&g_zc_tbuf_pool[(unsigned)idx].state)) {
        return idx;
    }
    return -1;
}

static inline int zc_tbuf_acquire_slot(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_tbuf_pool, sizeof(g_zc_tbuf_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx < 0) {
        return -1;
    }
    if (!zc_slot_state_acquire(&g_zc_tbuf_pool[(unsigned)idx].state)) {
        return -1;
    }
    return idx;
}

static inline void zc_tbuf_release_slot(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_UMA_SLOTS) {
        return;
    }
    zc_slot_state_release(&g_zc_tbuf_pool[(unsigned)idx].state);
}

void *zc_std_tbuf_open(uint64_t slot_bytes, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    size_t pg = zc_dma_os_page_size();
    size_t stride = 0u;
    if (slot_bytes == 0u || slot_bytes > (uint64_t)SIZE_MAX ||
        !zc_dma_align_up((size_t)slot_bytes, pg, &stride) ||
        stride > SIZE_MAX / 3u) {
        if (out_err != NULL) {
            *out_err = -22; /* -EINVAL */
        }
        return NULL;
    }

    int slot = -1;
    zc_spinlock_lock(&g_zc_tbuf_pool_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_UMA_SLOTS; ++i) {
        if (!g_zc_tbuf_pool[i].in_use) {
            g_zc_tbuf_pool[i].in_use = 1u;
            zc_slot_state_init(&g_zc_tbuf_pool[i].state, 0u);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_tbuf_pool_lock);

    if (slot < 0) {
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static TripleBuf pool exhausted */
        }
        return NULL;
    }

    ZcStdTbufSlot *s = &g_zc_tbuf_pool[(unsigned)slot];
    int rc = zc_uma_open(&s->uma, stride * 3u, ZC_DMA_COHERENT_HARDWARE);
    if (rc == 0) {
        rc = zc_tbuf_init(&s->tb, &s->uma, (size_t)slot_bytes);
        if (rc != 0) {
            (void)zc_uma_close(&s->uma);
        }
    }
    if (rc != 0) {
        zc_spinlock_lock(&g_zc_tbuf_pool_lock);
        zc_slot_state_init(&s->state, 0u);
        s->in_use = 0u;
        zc_spinlock_unlock(&g_zc_tbuf_pool_lock);
        if (out_err != NULL) {
            *out_err = (int32_t)rc;
        }
        return NULL;
    }

    zc_slot_state_init(&s->state, ZC_SLOT_READY_BIT);
    return (void *)s;
}

bool zc_std_tbuf_is_valid(void *h) {
    int idx = zc_tbuf_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    bool ok = (g_zc_tbuf_pool[(unsigned)idx].uma.base != NULL);
    zc_tbuf_release_slot(idx);
    return ok;
}

int32_t zc_std_tbuf_publish(void *h, const uint8_t *src, int64_t src_len) {
    return zc_std_tbuf_publish_inline(h, src, src_len);
}

int64_t zc_std_tbuf_read_latest(void *h, uint8_t *dst, int64_t dst_len) {
    return zc_std_tbuf_read_inline(h, dst, dst_len);
}

void zc_std_tbuf_close(void *h) {
    zc_spinlock_lock(&g_zc_tbuf_pool_lock);
    int idx = zc_tbuf_slot_index_locked(h);
    if (idx < 0) {
        zc_spinlock_unlock(&g_zc_tbuf_pool_lock);
        return;
    }
    ZcStdTbufSlot *slot = &g_zc_tbuf_pool[(unsigned)idx];
    zc_slot_state_close_drain(&slot->state);
    (void)zc_uma_close(&slot->uma);
    slot->tb.uma = NULL;
    slot->in_use = 0u;
    zc_spinlock_unlock(&g_zc_tbuf_pool_lock);
}

/* -------------------------------------------------------------------------
 * 3. SeqLock (`ZcSeqLock` 64-byte cache-line payload, lock-free hot path)
 *    Shared pool exported for `zclang_std_shim_inline.h`
 * ------------------------------------------------------------------------- */

ZcStdSeqLockSlot g_zc_seqlock_pool[ZC_STD_MAX_UMA_SLOTS];
static zc_spinlock_t    g_zc_seqlock_pool_lock = ZC_SPINLOCK_INIT;

static int zc_seqlock_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_seqlock_pool, sizeof(g_zc_seqlock_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx >= 0 && g_zc_seqlock_pool[(unsigned)idx].in_use &&
        zc_slot_state_is_ready(&g_zc_seqlock_pool[(unsigned)idx].state)) {
        return idx;
    }
    return -1;
}

static inline int zc_seqlock_acquire_slot(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_seqlock_pool, sizeof(g_zc_seqlock_pool[0]), ZC_STD_MAX_UMA_SLOTS);
    if (idx < 0) {
        return -1;
    }
    if (!zc_slot_state_acquire(&g_zc_seqlock_pool[(unsigned)idx].state)) {
        return -1;
    }
    return idx;
}

static inline void zc_seqlock_release_slot(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_UMA_SLOTS) {
        return;
    }
    zc_slot_state_release(&g_zc_seqlock_pool[(unsigned)idx].state);
}

void *zc_std_seqlock_open(int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    int slot = -1;
    zc_spinlock_lock(&g_zc_seqlock_pool_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_UMA_SLOTS; ++i) {
        if (!g_zc_seqlock_pool[i].in_use) {
            g_zc_seqlock_pool[i].in_use = 1u;
            zc_slot_state_init(&g_zc_seqlock_pool[i].state, 0u);
            zc_spinlock_unlock(&g_zc_seqlock_pool[i].write_lock);
            slot = (int)i;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_seqlock_pool_lock);

    if (slot < 0) {
        if (out_err != NULL) {
            *out_err = -24; /* -EMFILE: static SeqLock pool exhausted */
        }
        return NULL;
    }

    ZcStdSeqLockSlot *s = &g_zc_seqlock_pool[(unsigned)slot];
    int rc = zc_seqlock_init(&s->sl, 64u);
    if (rc != 0) {
        zc_spinlock_lock(&g_zc_seqlock_pool_lock);
        zc_slot_state_init(&s->state, 0u);
        s->in_use = 0u;
        zc_spinlock_unlock(&g_zc_seqlock_pool_lock);
        if (out_err != NULL) {
            *out_err = (int32_t)rc;
        }
        return NULL;
    }

    zc_slot_state_init(&s->state, ZC_SLOT_READY_BIT);
    return (void *)s;
}

bool zc_std_seqlock_is_valid(void *h) {
    int idx = zc_seqlock_acquire_slot(h);
    if (idx < 0) {
        return false;
    }
    bool ok = (g_zc_seqlock_pool[(unsigned)idx].sl.payload_size == 64u);
    zc_seqlock_release_slot(idx);
    return ok;
}

int32_t zc_std_seqlock_write_u64x4(void *h, uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
    return zc_std_seqlock_write_u64x4_inline(h, a, b, c, d);
}

int32_t zc_std_seqlock_read_u64x4(void *h, uint64_t *out4, int64_t out4_len) {
    return zc_std_seqlock_read_u64x4_inline(h, out4, out4_len);
}

void zc_std_seqlock_close(void *h) {
    zc_spinlock_lock(&g_zc_seqlock_pool_lock);
    int idx = zc_seqlock_slot_index_locked(h);
    if (idx < 0) {
        zc_spinlock_unlock(&g_zc_seqlock_pool_lock);
        return;
    }
    ZcStdSeqLockSlot *slot = &g_zc_seqlock_pool[(unsigned)idx];
    zc_slot_state_close_drain(&slot->state);
    slot->sl.payload_size = 0u;
    slot->sl.word_count   = 0u;
    slot->in_use          = 0u;
    zc_spinlock_unlock(&g_zc_seqlock_pool_lock);
}
