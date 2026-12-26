/*
 * zclang_std_shim.c — Heapless ISO C11 Standard Library Shim for ZcLang v4.5
 *
 * ZERO dynamic heap allocation (zero malloc/calloc/realloc/free).
 * Fixed static slot pools for OS files, sockets, arenas, rings & regions.
 * Cross-platform: POSIX (Linux/macOS) and Win32/Winsock2 (#ifdef _WIN32).
 *
 * =========================================================================
 * Selective Compilation Contract (`-DZC_STD_SELECTIVE` + `-DZC_STD_NEED_*`)
 *
 * Default (no `-DZC_STD_SELECTIVE`): compiles ALL subsystems identically.
 * Selective (`-DZC_STD_SELECTIVE`):  compiles ONLY requested subsystems.
 *
 * Exact `zc_std_<prefix>*` -> `ZC_STD_NEED_<SUBSYS>` mapping for `driver.py`:
 *   zc_std_print_*, zc_std_stdout_*,
 *   zc_std_stderr_*, zc_std_stdin_*       -> ZC_STD_NEED_IO        (0 B .bss)
 *   zc_std_env_*, zc_std_cwd, zc_std_exit -> ZC_STD_NEED_ENV       (12-16 B .bss)
 *   zc_std_fs_*, zc_std_file_*            -> ZC_STD_NEED_FS        (~1 KiB .bss)
 *   zc_std_now_*, zc_std_sleep_*,
 *   zc_std_wall_clock_*, zc_std_time_*    -> ZC_STD_NEED_TIME      (0 B POSIX .bss)
 *   zc_std_udp_*, zc_std_tcp_*,
 *   zc_std_net_*                          -> ZC_STD_NEED_NET       (~802 KiB .bss)
 *   zc_std_mmap_*                         -> ZC_STD_NEED_MMAP      (~3 KiB .bss)
 *   zc_std_arena_*                        -> ZC_STD_NEED_ARENA     (~3.5 KiB .bss)
 *   zc_std_vvec_*, zc_std_tape_*,
 *   zc_std_smap_*, zc_std_csr_*           -> ZC_STD_NEED_VMEM      (~45 KiB .bss)
 *   zc_std_uring_*                        -> ZC_STD_NEED_URING     (~7.74 MiB .bss; implies NET)
 *   zc_std_nvme_*                         -> ZC_STD_NEED_NVME      (~54.5 KiB .bss)
 *   zc_std_uma_*, zc_std_tbuf_*,
 *   zc_std_seqlock_*                      -> ZC_STD_NEED_UMA       (~40 KiB .bss)
 *   zc_std_umem_*, zc_std_af_xdp_*,
 *   zc_std_pin_core                       -> ZC_STD_NEED_DATAPLANE (~16 KiB .bss)
 *
 * Header-only / reserved macros accepted cleanly as 0-byte no-ops under
 * `-DZC_STD_SELECTIVE` (backed by `cimport` headers in `stdlib/std/` modules):
 *   ZC_STD_NEED_GPU, ZC_STD_NEED_BRIDGE, ZC_STD_NEED_DBSP, ZC_STD_NEED_CLDMS,
 *   ZC_STD_NEED_AI, ZC_STD_NEED_ULTRA, ZC_STD_NEED_SIM, ZC_STD_NEED_ZCRUDP,
 *   ZC_STD_NEED_QUORUM, ZC_STD_NEED_INTERCONNECT, ZC_STD_NEED_CPU,
 *   ZC_STD_NEED_CODEC, ZC_STD_NEED_CORE.
 *
 * Everyday IPv4 socket handle lifecycle note (for `stdlib/std/net.zc`):
 *   `zc_std_udp_bind_ipv4`, `zc_std_tcp_listen_ipv4`, `zc_std_tcp_accept`, and
 *   `zc_std_tcp_connect_ipv4` all return generational `int64_t` handles from a
 *   unified kind-tagged static socket table; call `zc_std_tcp_close(handle)`
 *   to cleanly close ANY of these `int64_t` UDP or TCP handles.
 * =========================================================================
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

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif
#endif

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
#ifndef ZC_SHIM_HAVE_NUMA_HEADER
#  if !defined(__STDC_NO_ATOMICS__) && !defined(__COMPCERT__) && !defined(ZC_SHIM_FORCE_NO_NUMA_HEADER)
#    define ZC_SHIM_HAVE_NUMA_HEADER 1
#  else
#    define ZC_SHIM_HAVE_NUMA_HEADER 0
#  endif
#endif

#if !defined(ZC_STD_SELECTIVE)
#  define ZC_SHIM_WANT_IO        1
#  define ZC_SHIM_WANT_ENV       1
#  define ZC_SHIM_WANT_FS        1
#  define ZC_SHIM_WANT_TIME      1
#  define ZC_SHIM_WANT_NET       1
#  define ZC_SHIM_WANT_MMAP      1
#  define ZC_SHIM_WANT_ARENA     1
#  define ZC_SHIM_WANT_VMEM      1
#  define ZC_SHIM_WANT_URING     1
#  define ZC_SHIM_WANT_NVME      1
#  define ZC_SHIM_WANT_UMA       1
#  define ZC_SHIM_WANT_DATAPLANE 1
#  define ZC_SHIM_WANT_CPU       1
#else
#  if defined(ZC_STD_NEED_IO)
#    define ZC_SHIM_WANT_IO 1
#  else
#    define ZC_SHIM_WANT_IO 0
#  endif
#  if defined(ZC_STD_NEED_ENV)
#    define ZC_SHIM_WANT_ENV 1
#  else
#    define ZC_SHIM_WANT_ENV 0
#  endif
#  if defined(ZC_STD_NEED_FS)
#    define ZC_SHIM_WANT_FS 1
#  else
#    define ZC_SHIM_WANT_FS 0
#  endif
#  if defined(ZC_STD_NEED_TIME)
#    define ZC_SHIM_WANT_TIME 1
#  else
#    define ZC_SHIM_WANT_TIME 0
#  endif
#  if defined(ZC_STD_NEED_URING)
#    define ZC_SHIM_WANT_URING 1
#  else
#    define ZC_SHIM_WANT_URING 0
#  endif
   /* Cross-dependency: URING calls zc_udp_acquire_fd/release_fd & zc_last_net_err */
#  if defined(ZC_STD_NEED_NET) || ZC_SHIM_WANT_URING
#    define ZC_SHIM_WANT_NET 1
#  else
#    define ZC_SHIM_WANT_NET 0
#  endif
#  if defined(ZC_STD_NEED_MMAP)
#    define ZC_SHIM_WANT_MMAP 1
#  else
#    define ZC_SHIM_WANT_MMAP 0
#  endif
#  if defined(ZC_STD_NEED_ARENA)
#    define ZC_SHIM_WANT_ARENA 1
#  else
#    define ZC_SHIM_WANT_ARENA 0
#  endif
#  if defined(ZC_STD_NEED_VMEM)
#    define ZC_SHIM_WANT_VMEM 1
#  else
#    define ZC_SHIM_WANT_VMEM 0
#  endif
#  if defined(ZC_STD_NEED_NVME)
#    define ZC_SHIM_WANT_NVME 1
#  else
#    define ZC_SHIM_WANT_NVME 0
#  endif
#  if defined(ZC_STD_NEED_UMA)
#    define ZC_SHIM_WANT_UMA 1
#  else
#    define ZC_SHIM_WANT_UMA 0
#  endif
#  if defined(ZC_STD_NEED_DATAPLANE)
#    define ZC_SHIM_WANT_DATAPLANE 1
#  else
#    define ZC_SHIM_WANT_DATAPLANE 0
#  endif
#  if defined(ZC_STD_NEED_CPU)
#    define ZC_SHIM_WANT_CPU 1
#  else
#    define ZC_SHIM_WANT_CPU 0
#  endif
#endif

#define ZC_SHIM_WANT_CORE_PRIMS \
    (ZC_SHIM_WANT_FS || ZC_SHIM_WANT_NET || ZC_SHIM_WANT_ARENA || ZC_SHIM_WANT_URING || \
     ZC_SHIM_WANT_VMEM || ZC_SHIM_WANT_NVME || ZC_SHIM_WANT_UMA || \
     (ZC_SHIM_WANT_DATAPLANE && ZC_SHIM_HAVE_DATAPLANE_HEADER) || \
     (ZC_SHIM_WANT_MMAP && ZC_SHIM_HAVE_DATAPLANE_HEADER))

#define ZC_SHIM_WANT_CSTR_HELPER \
    (ZC_SHIM_WANT_ENV || ZC_SHIM_WANT_FS || ZC_SHIM_WANT_NVME || \
     (ZC_SHIM_WANT_MMAP && ZC_SHIM_HAVE_DATAPLANE_HEADER))

#define ZC_SHIM_WANT_INLINE_HDR \
    (ZC_SHIM_WANT_CORE_PRIMS || ZC_SHIM_WANT_TIME || ZC_SHIM_WANT_VMEM || ZC_SHIM_WANT_UMA)

/* On Win32, <winsock2.h> MUST precede <windows.h> and any zc_*.h that includes <windows.h>. */
#if defined(_WIN32) && ZC_SHIM_WANT_NET
#  include <winsock2.h>
#  include <ws2tcpip.h>
#  include <windows.h>
#endif

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if ZC_SHIM_WANT_NET
#  include "zc_syscall_batch.h"
#endif
#if ZC_SHIM_WANT_ARENA
#  include "zc_boot_arena.h"
#endif
#if ZC_SHIM_WANT_VMEM
#  include "zc_vmem.h"
#endif
#if ZC_SHIM_WANT_NVME
#  include "zc_nvme_ring.h"
#endif
#if ZC_SHIM_WANT_UMA
#  include "zc_dma_uma.h"
#endif
#if ZC_SHIM_WANT_URING && ZC_SHIM_HAVE_URING_HEADER
#  include "zc_io_uring.h"
#endif
#if (ZC_SHIM_WANT_DATAPLANE || ZC_SHIM_WANT_MMAP) && ZC_SHIM_HAVE_DATAPLANE_HEADER
#  include "zc_dataplane.h"
#endif

#if ZC_SHIM_WANT_CPU && ZC_SHIM_HAVE_NUMA_HEADER
#  include "zc_numa_pool.h"
#endif

#if ZC_SHIM_WANT_IO
#  include <errno.h>
#  include <stdio.h>
#  ifdef _WIN32
#    include <io.h>
#  else
#    include <unistd.h>
#  endif
#endif

#if ZC_SHIM_WANT_ENV
#  include <stdio.h>
#  include <stdlib.h>
#  ifdef _WIN32
#    include <windows.h>
#  else
#    include <errno.h>
#    include <unistd.h>
#  endif
#endif

#if ZC_SHIM_WANT_FS
#  include <errno.h>
#  include <stdio.h>
#  ifdef _WIN32
#    include <direct.h>
#    include <fcntl.h>
#    include <io.h>
#    include <sys/stat.h>
#    include <windows.h>
#  else
#    include <fcntl.h>
#    include <sys/stat.h>
#    include <sys/types.h>
#    include <unistd.h>
#  endif
#endif

#if ZC_SHIM_WANT_TIME
#  ifdef _WIN32
#    include <windows.h>
#  else
#    include <errno.h>
#    include <time.h>
#  endif
#endif

#if ZC_SHIM_WANT_DATAPLANE
#  include <errno.h>
#  if defined(_WIN32) && !ZC_SHIM_HAVE_DATAPLANE_HEADER
#    include <windows.h>
#  endif
#endif

#if ZC_SHIM_WANT_NET
#  ifdef _WIN32
typedef SOCKET zc_os_sock_t;
#    define ZC_OS_INVALID_SOCK INVALID_SOCKET
#  else
#    include <arpa/inet.h>
#    include <errno.h>
#    include <fcntl.h>
#    include <netinet/in.h>
#    include <poll.h>
#    include <sched.h>
#    include <sys/socket.h>
#    include <sys/time.h>
#    include <sys/types.h>
#    include <time.h>
#    include <unistd.h>
typedef int zc_os_sock_t;
#    define ZC_OS_INVALID_SOCK (-1)
#  endif
#endif

#if ZC_SHIM_WANT_INLINE_HDR
#  define ZC_SHIM_IMPL_TU 1
#  include "zclang_std_shim_inline.h"
#endif

/* -------------------------------------------------------------------------
 * Forward prototypes matching ZcLang `extern "C"` signatures (gated per subsys)
 * ------------------------------------------------------------------------- */
#if ZC_SHIM_WANT_TIME
uint64_t zc_std_now_ns(void);
int32_t zc_std_sleep_ns(int64_t ns);
int64_t zc_std_wall_clock_ns(void);
#endif
#if ZC_SHIM_WANT_IO
void zc_std_print_i64(const char *label, int64_t val);
int64_t zc_std_stdout_write(const uint8_t *data, int64_t len);
int64_t zc_std_stderr_write(const uint8_t *buf, int64_t len);
int64_t zc_std_stdin_read(uint8_t *buf, int64_t cap);
int64_t zc_std_stdin_read_line(uint8_t *buf, int64_t cap);
#endif
#if ZC_SHIM_WANT_ENV
void zc_std_env_init(int argc, char **argv);
int32_t zc_std_env_args_count(void);
int64_t zc_std_env_arg_copy(int32_t idx, uint8_t *dst, int64_t dst_cap);
int64_t zc_std_env_get(const uint8_t *name, int64_t name_len, uint8_t *out, int64_t out_cap);
int64_t zc_std_cwd(uint8_t *out, int64_t out_cap);
void zc_std_exit(int32_t code);
#endif
#if ZC_SHIM_WANT_FS
int64_t zc_std_fs_write_file_bytes(const uint8_t *path, int64_t path_len, const uint8_t *data, int64_t data_len);
int64_t zc_std_fs_append_file_bytes(const uint8_t *path, int64_t path_len, const uint8_t *data, int64_t data_len);
int32_t zc_std_fs_remove(const uint8_t *path, int64_t path_len);
int32_t zc_std_fs_rename(const uint8_t *old_p, int64_t old_len, const uint8_t *new_p, int64_t new_len);
int32_t zc_std_fs_mkdir(const uint8_t *path, int64_t path_len);
int32_t zc_std_fs_exists(const uint8_t *path, int64_t path_len);
int64_t zc_std_fs_size(const uint8_t *path, int64_t path_len);
int64_t zc_std_fs_read_file_into(const uint8_t *path, int64_t path_len, uint8_t *dst, int64_t dst_cap);
int64_t zc_std_file_open(const uint8_t *path, int64_t path_len, int32_t mode);
int64_t zc_std_file_read(int64_t handle, uint8_t *buf, int64_t cap);
int64_t zc_std_file_write(int64_t handle, const uint8_t *buf, int64_t len);
int32_t zc_std_file_close(int64_t handle);
#endif
#if ZC_SHIM_WANT_NET
void *zc_std_udp_bind_loopback(uint16_t port, int32_t *out_err);
bool zc_std_udp_is_valid(void *sock);
uint16_t zc_std_udp_local_port(void *sock);
int32_t zc_std_udp_set_recv_timeout_ms(void *sock, uint32_t timeout_ms);
int64_t zc_std_udp_send_loopback(void *sock, uint16_t port, const uint8_t *data, int64_t len);
int64_t zc_std_udp_recv(void *sock, uint8_t *buf, int64_t cap);
int64_t zc_std_udp_send_batch_loopback(void *sock, uint16_t port, const uint8_t *flat_buf,
                                       int64_t flat_len, uint32_t pkt_len, uint32_t count);
int64_t zc_std_udp_recv_batch(void *sock, uint8_t *flat_buf, int64_t flat_len,
                              uint32_t pkt_stride, uint32_t max_count);
void zc_std_udp_close(void *sock);
int64_t zc_std_udp_bind_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port);
int64_t zc_std_udp_send_to_ipv4(int64_t sock, uint32_t ipv4_host_order, uint16_t port,
                                const uint8_t *buf, int64_t len);
int64_t zc_std_udp_recv_from_ipv4(int64_t sock, uint8_t *buf, int64_t cap,
                                  uint32_t *out_ipv4, uint16_t *out_port);
int64_t zc_std_tcp_listen_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port);
int64_t zc_std_tcp_accept(int64_t listener_handle, int32_t timeout_ms);
int64_t zc_std_tcp_connect_ipv4(uint32_t ipv4_host_order, uint16_t port);
int64_t zc_std_tcp_read(int64_t stream_handle, uint8_t *buf, int64_t cap);
int64_t zc_std_tcp_write(int64_t stream_handle, const uint8_t *buf, int64_t len);
int32_t zc_std_tcp_close(int64_t handle);
#endif
#if ZC_SHIM_WANT_ARENA
void *zc_std_arena_reserve(uint64_t bytes, int32_t *out_err);
bool zc_std_arena_is_valid(void *h);
int64_t zc_std_arena_carve_offset(void *h, uint64_t bytes, uint64_t align, int32_t *out_err);
uint8_t *zc_std_arena_carve_ptr(void *h, uint64_t bytes, uint64_t align, int32_t *out_err);
uint64_t zc_std_arena_used(void *h);
uint64_t zc_std_arena_remaining(void *h);
bool zc_std_arena_is_sealed(void *h);
int32_t zc_std_arena_seal(void *h);
void zc_std_arena_release(void *h);
#endif
#if ZC_SHIM_WANT_URING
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
#endif
#if ZC_SHIM_WANT_DATAPLANE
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
#endif
#if ZC_SHIM_WANT_CPU
uint32_t zc_std_cpu_logical_cpus(void);
uint32_t zc_std_cpu_p_cores(void);
uint32_t zc_std_cpu_e_cores(void);
uint32_t zc_std_cpu_cgroup_quota_cpus(void);
uint32_t zc_std_cpu_effective_cpus(void);
uint32_t zc_std_cpu_numa_nodes(void);
uint32_t zc_std_cpu_cacheline_bytes(void);
uint32_t zc_std_cpu_page_size_bytes(void);
int32_t zc_std_cpu_pin_thread(uint32_t cpu_id);
int32_t zc_std_cpu_first_touch_numa(uint8_t *base, uint64_t len_bytes, uint32_t max_threads);
#endif
#if ZC_SHIM_WANT_MMAP
void *zc_std_mmap_open_ro(const uint8_t *path, int64_t path_len, int32_t *out_err);
void *zc_std_mmap_open_rw(const uint8_t *path, int64_t path_len, uint64_t size_bytes, int32_t *out_err);
bool zc_std_mmap_is_valid(void *h);
uint64_t zc_std_mmap_len(void *h);
int64_t zc_std_mmap_read(void *h, uint64_t offset, uint8_t *dst, int64_t dst_len);
int64_t zc_std_mmap_write(void *h, uint64_t offset, const uint8_t *src, int64_t src_len);
int32_t zc_std_mmap_sync(void *h);
void zc_std_mmap_close(void *h);
#endif
#if ZC_SHIM_WANT_VMEM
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
#endif
#if ZC_SHIM_WANT_NVME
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
#endif
#if ZC_SHIM_WANT_UMA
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
#endif

#if ZC_SHIM_WANT_IO || ZC_SHIM_WANT_FS || ZC_SHIM_WANT_NET
#  define ZC_STD_IO_MAX_CHUNK ((size_t)0x7ffff000u)
#endif

#if ZC_SHIM_WANT_ENV || ZC_SHIM_WANT_FS
#  define ZC_STD_PATH_MAX 4096u
#endif

#if ZC_SHIM_WANT_CSTR_HELPER
static int32_t zc_std_copy_cstr(const uint8_t *src, int64_t len, char *out_buf, size_t out_cap) {
    if (src == NULL || out_buf == NULL || len <= 0 || out_cap < 2u ||
        (uint64_t)len >= (uint64_t)out_cap) {
        return -22; /* -EINVAL */
    }
    for (int64_t i = 0; i < len; ++i) {
        if (src[i] == 0u) {
            return -22; /* -EINVAL: reject embedded NUL */
        }
        out_buf[i] = (char)src[i];
    }
    out_buf[len] = '\0';
    return 0;
}
#endif

/* =========================================================================
 * std/time.zc — Monotonic clock, wall clock & interrupt-safe sleep
 * ========================================================================= */
#if ZC_SHIM_WANT_TIME

uint64_t zc_std_now_ns(void) {
    return zc_std_now_ns_inline();
}

int32_t zc_std_sleep_ns(int64_t ns) {
    if (ns < 0) {
        return -22; /* -EINVAL */
    }
    if (ns == 0) {
        return 0;
    }
#ifdef _WIN32
    uint64_t uns = (uint64_t)ns;
    uint64_t ms = (uns / UINT64_C(1000000)) +
                  (((uns % UINT64_C(1000000)) != UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0));
    while (ms > UINT64_C(0)) {
        DWORD chunk = (ms > (uint64_t)0x7FFFFFFFu) ? (DWORD)0x7FFFFFFFu : (DWORD)ms;
        Sleep(chunk);
        ms -= (uint64_t)chunk;
    }
    return 0;
#else
    uint64_t uns = (uint64_t)ns;
    uint64_t secs = uns / UINT64_C(1000000000);
    long rem_ns = (long)(uns % UINT64_C(1000000000));
    while (secs > (uint64_t)INT32_MAX) {
        struct timespec req;
        struct timespec rem;
        req.tv_sec = (time_t)INT32_MAX;
        req.tv_nsec = 0;
        while (nanosleep(&req, &rem) != 0) {
            if (errno == EINTR) {
                req = rem;
                continue;
            }
            return (errno > 0) ? (int32_t)(-errno) : (int32_t)(-5);
        }
        secs -= (uint64_t)INT32_MAX;
    }
    struct timespec req;
    struct timespec rem;
    req.tv_sec = (time_t)secs;
    req.tv_nsec = rem_ns;
    while (nanosleep(&req, &rem) != 0) {
        if (errno == EINTR) {
            req = rem;
            continue;
        }
        return (errno > 0) ? (int32_t)(-errno) : (int32_t)(-5);
    }
    return 0;
#endif
}

int64_t zc_std_wall_clock_ns(void) {
#ifdef _WIN32
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    uint64_t ticks100 = (((uint64_t)ft.dwHighDateTime) << 32u) | (uint64_t)ft.dwLowDateTime;
    const uint64_t epoch_diff = UINT64_C(116444736000000000);
    if (ticks100 <= epoch_diff) {
        return 0;
    }
    uint64_t since_unix = ticks100 - epoch_diff;
    const uint64_t max_ticks = (uint64_t)INT64_MAX / UINT64_C(100);
    if (since_unix > max_ticks) {
        return INT64_MAX;
    }
    return (int64_t)(since_unix * UINT64_C(100));
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        return -1;
    }
    if (ts.tv_sec < 0) {
        return 0;
    }
    uint64_t sec = (uint64_t)ts.tv_sec;
    uint64_t nsec = (ts.tv_nsec > 0) ? (uint64_t)ts.tv_nsec : UINT64_C(0);
    const uint64_t max_sec = (uint64_t)INT64_MAX / UINT64_C(1000000000);
    if (sec > max_sec) {
        return INT64_MAX;
    }
    uint64_t total = sec * UINT64_C(1000000000);
    if (nsec > (uint64_t)INT64_MAX - total) {
        return INT64_MAX;
    }
    return (int64_t)(total + nsec);
#endif
}

#endif /* ZC_SHIM_WANT_TIME */

/* =========================================================================
 * std/io.zc — Heapless stdout/stderr/stdin I/O (0 B .bss, zero printf)
 * ========================================================================= */
#if ZC_SHIM_WANT_IO

void zc_std_print_i64(const char *label, int64_t val) {
    const char *s = (label != NULL) ? label : "(null)";
    size_t slen = strlen(s);

    /* Worst-case suffix: ": -9223372036854775808\n" = 23 bytes. */
    char suffix[32];
    size_t pos = sizeof(suffix);
    suffix[--pos] = '\n';

    /* Avoid signed negation UB on INT64_MIN (-(INT64_MIN) is UB in C11 & UBSan). */
    uint64_t mag = (val < 0)
                       ? ((uint64_t)(-(val + INT64_C(1))) + UINT64_C(1))
                       : (uint64_t)val;
    do {
        suffix[--pos] = (char)('0' + (char)(mag % UINT64_C(10)));
        mag /= UINT64_C(10);
    } while (mag != UINT64_C(0));
    if (val < 0) {
        suffix[--pos] = '-';
    }
    suffix[--pos] = ' ';
    suffix[--pos] = ':';

    size_t suffix_len = sizeof(suffix) - pos;
    if (slen <= 256u) {
        char line[288];
        if (slen > 0u) {
            memcpy(line, s, slen);
        }
        memcpy(line + slen, suffix + pos, suffix_len);
        (void)fwrite(line, 1u, slen + suffix_len, stdout);
    } else {
        size_t off = 0u;
        while (off < slen) {
            size_t rem = slen - off;
            size_t chunk = (rem > 4096u) ? 4096u : rem;
            size_t w = fwrite(s + off, 1u, chunk, stdout);
            if (w == 0u) {
                return;
            }
            off += w;
        }
        (void)fwrite(suffix + pos, 1u, suffix_len, stdout);
    }
}

int64_t zc_std_stdout_write(const uint8_t *data, int64_t len) {
    if (len < 0 || (uint64_t)len > (uint64_t)SIZE_MAX) {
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

int64_t zc_std_stderr_write(const uint8_t *buf, int64_t len) {
    if (len < 0 || (uint64_t)len > (uint64_t)SIZE_MAX) {
        return -22; /* -EINVAL */
    }
    if (len == 0) {
        return 0;
    }
    if (buf == NULL) {
        return -22;
    }
    size_t n = (size_t)len;
    size_t written = fwrite(buf, 1u, n, stderr);
    if (fflush(stderr) != 0) {
        return -5; /* -EIO */
    }
    if (written != n) {
        return -5;
    }
    return (int64_t)written;
}

int64_t zc_std_stdin_read(uint8_t *buf, int64_t cap) {
    if (cap < 0 || (cap > 0 && buf == NULL)) {
        return -22; /* -EINVAL */
    }
    if (cap == 0) {
        return 0;
    }
    size_t chunk = ((uint64_t)cap > (uint64_t)ZC_STD_IO_MAX_CHUNK)
                       ? ZC_STD_IO_MAX_CHUNK
                       : (size_t)cap;
#ifdef _WIN32
    int r = _read(0, buf, (unsigned int)chunk);
    if (r < 0) {
        int e = errno;
        return (e > 0) ? (int64_t)(-e) : (int64_t)(-5);
    }
    return (int64_t)r;
#else
    for (;;) {
        ssize_t r = read(STDIN_FILENO, buf, chunk);
        if (r < 0) {
            if (errno == EINTR) {
                continue;
            }
            int e = errno;
            return (e > 0) ? (int64_t)(-e) : (int64_t)(-5);
        }
        return (int64_t)r;
    }
#endif
}

/* Reads one line up to '\n' (inclusive) or `cap` bytes from unbuffered fd 0
 * (0 malloc, 0 .bss, 0 over-read so safe to interleave with `zc_std_stdin_read`).
 * Preserves '\n' (and preceding '\r' if present) so empty line "\n" returns 1
 * and never collides with immediate EOF (0). Returns -2 when `cap` fills with no '\n'. */
int64_t zc_std_stdin_read_line(uint8_t *buf, int64_t cap) {
    if (cap <= 0 || buf == NULL) {
        return -22; /* -EINVAL */
    }
    int64_t n = 0;
    while (n < cap) {
        uint8_t ch = 0u;
#ifdef _WIN32
        int r = _read(0, &ch, 1u);
        if (r < 0) {
            int e = errno;
            return (e > 0 && e != 2) ? (int64_t)(-e) : (int64_t)(-5);
        }
        if (r == 0) {
            return n;
        }
#else
        ssize_t r = read(STDIN_FILENO, &ch, 1u);
        if (r < 0) {
            if (errno == EINTR) {
                continue;
            }
            int e = errno;
            return (e > 0 && e != 2) ? (int64_t)(-e) : (int64_t)(-5);
        }
        if (r == 0) {
            return n;
        }
#endif
        buf[n++] = ch;
        if (ch == (uint8_t)'\n') {
            return n;
        }
    }
    return -2; /* Buffer full without seeing '\n' */
}

#endif /* ZC_SHIM_WANT_IO */
/* =========================================================================
 * std/env.zc — Heapless Command-Line Arguments, Env Vars, CWD & Exit
 * ========================================================================= */
#if ZC_SHIM_WANT_ENV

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

#ifdef _WIN32
#  if defined(_MSC_VER)
__declspec(noinline)
#  elif defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#  endif
static int64_t zc_env_get_win32_exact(const char *name_buf, uint8_t *out, uint64_t vlen) {
    char tmp[32768];
    if (vlen >= (uint64_t)sizeof(tmp)) {
        return -2;
    }
    DWORD got = GetEnvironmentVariableA(name_buf, tmp, (DWORD)sizeof(tmp));
    if (got == 0u) {
        return (GetLastError() == ERROR_ENVVAR_NOT_FOUND) ? -1 : -5;
    }
    if ((uint64_t)got > vlen) {
        return -2;
    }
    memcpy(out, tmp, (size_t)got);
    return (int64_t)got;
}
#endif

int64_t zc_std_env_get(const uint8_t *name, int64_t name_len, uint8_t *out, int64_t out_cap) {
    if (out_cap < 0 || (out_cap > 0 && out == NULL)) {
        return -22; /* -EINVAL */
    }
    char name_buf[1024];
    int32_t prc = zc_std_copy_cstr(name, name_len, name_buf, sizeof(name_buf));
    if (prc != 0) {
        return (int64_t)prc;
    }
    for (int64_t i = 0; i < name_len; ++i) {
        if (name_buf[i] == '=') {
            return -22; /* -EINVAL: env var names cannot contain '=' */
        }
    }
#ifdef _WIN32
    SetLastError(0u);
    DWORD need = GetEnvironmentVariableA(name_buf, NULL, 0u);
    if (need == 0u) {
        DWORD err = GetLastError();
        if (err == ERROR_ENVVAR_NOT_FOUND) {
            return -1;
        }
        return (err == 0u) ? 0 : -5;
    }
    uint64_t vlen = (uint64_t)(need - 1u);
    if (vlen > (uint64_t)out_cap) {
        return -2;
    }
    if (vlen == UINT64_C(0)) {
        return 0;
    }
    if ((uint64_t)out_cap >= (uint64_t)need) {
        DWORD got = GetEnvironmentVariableA(name_buf, (LPSTR)out, need);
        if (got == 0u) {
            return (GetLastError() == ERROR_ENVVAR_NOT_FOUND) ? -1 : -5;
        }
        if ((uint64_t)got > (uint64_t)out_cap) {
            return -2;
        }
        return (int64_t)got;
    }
    return zc_env_get_win32_exact(name_buf, out, vlen);
#else
    const char *val = getenv(name_buf);
    if (val == NULL) {
        return -1; /* Not found */
    }
    size_t n = strlen(val);
    if ((uint64_t)n > (uint64_t)out_cap) {
        return -2; /* Buffer too small */
    }
    if (n > 0u) {
        memcpy(out, val, n);
    }
    return (int64_t)n;
#endif
}

int64_t zc_std_cwd(uint8_t *out, int64_t out_cap) {
    if (out_cap < 0 || (out_cap > 0 && out == NULL)) {
        return -22; /* -EINVAL */
    }
    char tmp[ZC_STD_PATH_MAX];
#ifdef _WIN32
    DWORD len = GetCurrentDirectoryA((DWORD)sizeof(tmp), tmp);
    if (len == 0u) {
        return -5; /* -EIO */
    }
    if ((size_t)len >= sizeof(tmp)) {
        return -34; /* -ERANGE */
    }
    size_t n = (size_t)len;
#else
    if (getcwd(tmp, sizeof(tmp)) == NULL) {
        int e = errno;
        return (e > 0) ? (int64_t)(-e) : (int64_t)(-5);
    }
    size_t n = strlen(tmp);
#endif
    if ((uint64_t)n > (uint64_t)out_cap) {
        return -34; /* -ERANGE */
    }
    if (n > 0u) {
        memcpy(out, tmp, n);
    }
    return (int64_t)n;
}

void zc_std_exit(int32_t code) {
    (void)fflush(stdout);
    (void)fflush(stderr);
    exit((int)code);
}

#endif /* ZC_SHIM_WANT_ENV */

/* =========================================================================
 * std/fs.zc — Heapless Everyday Filesystem & Generational File Handles
 * ========================================================================= */
#if ZC_SHIM_WANT_FS

#ifndef ZC_STD_MAX_OPEN_FILES
#define ZC_STD_MAX_OPEN_FILES 64u
#endif

typedef struct {
    uint8_t  in_use;
    uint8_t  closing;
    uint32_t gen;
    uint32_t refcnt;
    int      fd;
} ZcStdFileSlot;

static ZcStdFileSlot g_zc_file_pool[ZC_STD_MAX_OPEN_FILES];
static zc_spinlock_t g_zc_file_lock = ZC_SPINLOCK_INIT;

static int32_t zc_last_fs_err(void) {
    int e = errno;
    return (e > 0) ? (int32_t)(-e) : (int32_t)(-5);
}

static int zc_fs_open_raw(const char *path_buf, int32_t mode) {
#ifdef _WIN32
    int flags = _O_BINARY;
    int pmode = _S_IREAD | _S_IWRITE;
    if (mode == 0) {
        flags |= _O_RDONLY;
        return _open(path_buf, flags);
    } else if (mode == 1) {
        flags |= _O_WRONLY | _O_CREAT | _O_TRUNC;
    } else if (mode == 2) {
        flags |= _O_WRONLY | _O_CREAT | _O_APPEND;
    } else if (mode == 3) {
        flags |= _O_RDWR | _O_CREAT;
    } else {
        errno = EINVAL;
        return -1;
    }
    return _open(path_buf, flags, pmode);
#else
#  ifdef O_CLOEXEC
    const int clo = O_CLOEXEC;
#  else
    const int clo = 0;
#  endif
    int flags = clo;
    if (mode == 0) {
        flags |= O_RDONLY;
    } else if (mode == 1) {
        flags |= O_WRONLY | O_CREAT | O_TRUNC;
    } else if (mode == 2) {
        flags |= O_WRONLY | O_CREAT | O_APPEND;
    } else if (mode == 3) {
        flags |= O_RDWR | O_CREAT;
    } else {
        errno = EINVAL;
        return -1;
    }
    for (;;) {
        int fd = (mode == 0) ? open(path_buf, flags) : open(path_buf, flags, 0644);
        if (fd < 0 && errno == EINTR) {
            continue;
        }
        return fd;
    }
#endif
}

static int zc_fs_close_raw(int fd) {
    if (fd < 0) {
        return 0;
    }
#ifdef _WIN32
    return _close(fd);
#else
    return close(fd);
#endif
}

static int64_t zc_fs_write_all_fd(int fd, const uint8_t *data, int64_t len) {
    int64_t written = 0;
    while (written < len) {
        uint64_t rem = (uint64_t)(len - written);
        size_t chunk = (rem > (uint64_t)ZC_STD_IO_MAX_CHUNK) ? ZC_STD_IO_MAX_CHUNK : (size_t)rem;
#ifdef _WIN32
        int w = _write(fd, data + written, (unsigned int)chunk);
        if (w < 0) {
            return (int64_t)zc_last_fs_err();
        }
        if (w == 0) {
            return -5; /* -EIO */
        }
        written += (int64_t)w;
#else
        ssize_t w = write(fd, data + written, chunk);
        if (w < 0) {
            if (errno == EINTR) {
                continue;
            }
            return (int64_t)zc_last_fs_err();
        }
        if (w == 0) {
            return -5; /* -EIO */
        }
        written += (int64_t)w;
#endif
    }
    return written;
}

static int64_t zc_file_make_handle(uint32_t gen, unsigned idx) {
    return (int64_t)((((uint64_t)gen) << 16u) | (uint64_t)idx);
}

static int zc_file_decode_locked(int64_t handle) {
    if (handle < 0) {
        return -1;
    }
    uint64_t u = (uint64_t)handle;
    if ((u >> 48u) != UINT64_C(0)) {
        return -1;
    }
    unsigned idx = (unsigned)(u & UINT64_C(0xFFFF));
    uint32_t gen = (uint32_t)((u >> 16u) & UINT64_C(0xFFFFFFFF));
    if (gen == 0u || idx >= ZC_STD_MAX_OPEN_FILES) {
        return -1;
    }
    const ZcStdFileSlot *slot = &g_zc_file_pool[idx];
    if (!slot->in_use || slot->closing || slot->gen != gen || slot->fd < 0) {
        return -1;
    }
    return (int)idx;
}

static int zc_file_acquire_fd(int64_t handle, int *out_fd) {
    zc_spinlock_lock(&g_zc_file_lock);
    int idx = zc_file_decode_locked(handle);
    if (idx >= 0) {
        g_zc_file_pool[(unsigned)idx].refcnt++;
        *out_fd = g_zc_file_pool[(unsigned)idx].fd;
    } else {
        *out_fd = -1;
    }
    zc_spinlock_unlock(&g_zc_file_lock);
    return idx;
}

static void zc_file_release_fd(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_OPEN_FILES) {
        return;
    }
    int close_fd = -1;
    zc_spinlock_lock(&g_zc_file_lock);
    ZcStdFileSlot *slot = &g_zc_file_pool[(unsigned)idx];
    if (slot->refcnt > 0u) {
        slot->refcnt--;
    }
    if (slot->closing && slot->refcnt == 0u) {
        close_fd = slot->fd;
        slot->fd = -1;
        slot->closing = 0u;
        slot->in_use = 0u;
    }
    zc_spinlock_unlock(&g_zc_file_lock);
    if (close_fd >= 0) {
        (void)zc_fs_close_raw(close_fd);
    }
}

int64_t zc_std_fs_write_file_bytes(const uint8_t *path, int64_t path_len,
                                   const uint8_t *data, int64_t data_len) {
    if (data_len < 0 || (data_len > 0 && data == NULL)) {
        return -22; /* -EINVAL */
    }
    char path_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
    if (prc != 0) {
        return (int64_t)prc;
    }
    int fd = zc_fs_open_raw(path_buf, 1);
    if (fd < 0) {
        return (int64_t)zc_last_fs_err();
    }
    int64_t res = 0;
    if (data_len > 0) {
        res = zc_fs_write_all_fd(fd, data, data_len);
    }
    int crc = zc_fs_close_raw(fd);
    if (res < 0) {
        return res;
    }
    if (crc != 0) {
        return (int64_t)zc_last_fs_err();
    }
    return data_len;
}

int64_t zc_std_fs_append_file_bytes(const uint8_t *path, int64_t path_len,
                                    const uint8_t *data, int64_t data_len) {
    if (data_len < 0 || (data_len > 0 && data == NULL)) {
        return -22; /* -EINVAL */
    }
    char path_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
    if (prc != 0) {
        return (int64_t)prc;
    }
    int fd = zc_fs_open_raw(path_buf, 2);
    if (fd < 0) {
        return (int64_t)zc_last_fs_err();
    }
    int64_t res = 0;
    if (data_len > 0) {
        res = zc_fs_write_all_fd(fd, data, data_len);
    }
    int crc = zc_fs_close_raw(fd);
    if (res < 0) {
        return res;
    }
    if (crc != 0) {
        return (int64_t)zc_last_fs_err();
    }
    return data_len;
}

int32_t zc_std_fs_remove(const uint8_t *path, int64_t path_len) {
    char path_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
    if (prc != 0) {
        return prc;
    }
    if (remove(path_buf) == 0) {
        return 0;
    }
#ifdef _WIN32
    if (errno == EACCES && _rmdir(path_buf) == 0) {
        return 0;
    }
#endif
    return zc_last_fs_err();
}

int32_t zc_std_fs_rename(const uint8_t *old_p, int64_t old_len,
                         const uint8_t *new_p, int64_t new_len) {
    char old_buf[ZC_STD_PATH_MAX];
    char new_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(old_p, old_len, old_buf, sizeof(old_buf));
    if (prc != 0) {
        return prc;
    }
    prc = zc_std_copy_cstr(new_p, new_len, new_buf, sizeof(new_buf));
    if (prc != 0) {
        return prc;
    }
#ifdef _WIN32
    if (MoveFileExA(old_buf, new_buf, MOVEFILE_REPLACE_EXISTING) != 0) {
        return 0;
    }
    DWORD err = GetLastError();
    if (err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND) {
        return -2; /* -ENOENT */
    }
    if (err == ERROR_ACCESS_DENIED) {
        return -13; /* -EACCES */
    }
    if (err == ERROR_ALREADY_EXISTS || err == ERROR_FILE_EXISTS) {
        return -17; /* -EEXIST */
    }
    return -5; /* -EIO */
#else
    if (rename(old_buf, new_buf) != 0) {
        return zc_last_fs_err();
    }
    return 0;
#endif
}

int32_t zc_std_fs_mkdir(const uint8_t *path, int64_t path_len) {
    char path_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
    if (prc != 0) {
        return prc;
    }
#ifdef _WIN32
    if (_mkdir(path_buf) != 0) {
        return zc_last_fs_err();
    }
#else
    if (mkdir(path_buf, 0755) != 0) {
        return zc_last_fs_err();
    }
#endif
    return 0;
}

int32_t zc_std_fs_exists(const uint8_t *path, int64_t path_len) {
    char path_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
    if (prc != 0) {
        return prc;
    }
#ifdef _WIN32
    DWORD attr = GetFileAttributesA(path_buf);
    if (attr != INVALID_FILE_ATTRIBUTES) {
        return 1;
    }
    DWORD err = GetLastError();
    if (err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND ||
        err == ERROR_INVALID_NAME) {
        return 0;
    }
    return -5; /* -EIO */
#else
    struct stat st;
    if (stat(path_buf, &st) == 0) {
        return 1;
    }
    if (errno == ENOENT || errno == ENOTDIR) {
        return 0;
    }
    return zc_last_fs_err();
#endif
}

int64_t zc_std_fs_size(const uint8_t *path, int64_t path_len) {
    char path_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
    if (prc != 0) {
        return (int64_t)prc;
    }
#ifdef _WIN32
    WIN32_FILE_ATTRIBUTE_DATA fad;
    if (!GetFileAttributesExA(path_buf, GetFileExInfoStandard, &fad)) {
        DWORD err = GetLastError();
        if (err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND) {
            return -2; /* -ENOENT */
        }
        if (err == ERROR_ACCESS_DENIED) {
            return -13; /* -EACCES */
        }
        return -5; /* -EIO */
    }
    uint64_t sz = (((uint64_t)fad.nFileSizeHigh) << 32u) | (uint64_t)fad.nFileSizeLow;
    if (sz > (uint64_t)INT64_MAX) {
        return -34; /* -ERANGE */
    }
    return (int64_t)sz;
#else
    struct stat st;
    if (stat(path_buf, &st) != 0) {
        return (int64_t)zc_last_fs_err();
    }
    if (st.st_size < 0) {
        return -22; /* -EINVAL */
    }
    return (int64_t)st.st_size;
#endif
}

int64_t zc_std_fs_read_file_into(const uint8_t *path, int64_t path_len,
                                 uint8_t *dst, int64_t dst_cap) {
    if (dst_cap < 0 || (dst_cap > 0 && dst == NULL)) {
        return -22; /* -EINVAL */
    }
    char path_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
    if (prc != 0) {
        return (int64_t)prc;
    }
    int fd = zc_fs_open_raw(path_buf, 0);
    if (fd < 0) {
        return (int64_t)zc_last_fs_err();
    }
    int64_t flen = 0;
#ifdef _WIN32
    struct __stat64 st;
    if (_fstat64(fd, &st) != 0) {
        int32_t err = zc_last_fs_err();
        (void)zc_fs_close_raw(fd);
        return (int64_t)err;
    }
    flen = (int64_t)st.st_size;
#else
    struct stat st;
    if (fstat(fd, &st) != 0) {
        int32_t err = zc_last_fs_err();
        (void)zc_fs_close_raw(fd);
        return (int64_t)err;
    }
    flen = (int64_t)st.st_size;
#endif
    if (flen < 0 || flen > dst_cap) {
        (void)zc_fs_close_raw(fd);
        return -34; /* -ERANGE */
    }
    int64_t total = 0;
    while (total < flen) {
        uint64_t rem = (uint64_t)(flen - total);
        size_t chunk = (rem > (uint64_t)ZC_STD_IO_MAX_CHUNK) ? ZC_STD_IO_MAX_CHUNK : (size_t)rem;
#ifdef _WIN32
        int r = _read(fd, dst + total, (unsigned int)chunk);
        if (r < 0) {
            int32_t err = zc_last_fs_err();
            (void)zc_fs_close_raw(fd);
            return (int64_t)err;
        }
        if (r == 0) {
            break;
        }
        total += (int64_t)r;
#else
        ssize_t r = read(fd, dst + total, chunk);
        if (r < 0) {
            if (errno == EINTR) {
                continue;
            }
            int32_t err = zc_last_fs_err();
            (void)zc_fs_close_raw(fd);
            return (int64_t)err;
        }
        if (r == 0) {
            break;
        }
        total += (int64_t)r;
#endif
    }
    (void)zc_fs_close_raw(fd);
    return total;
}

int64_t zc_std_file_open(const uint8_t *path, int64_t path_len, int32_t mode) {
    if (mode < 0 || mode > 3) {
        return -22; /* -EINVAL */
    }
    char path_buf[ZC_STD_PATH_MAX];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
    if (prc != 0) {
        return (int64_t)prc;
    }
    int fd = zc_fs_open_raw(path_buf, mode);
    if (fd < 0) {
        return (int64_t)zc_last_fs_err();
    }

    int slot_idx = -1;
    uint32_t gen = 0u;
    zc_spinlock_lock(&g_zc_file_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_OPEN_FILES; ++i) {
        if (!g_zc_file_pool[i].in_use) {
            uint32_t next_gen = (g_zc_file_pool[i].gen >= UINT32_C(0x7FFFFFFF))
                                    ? UINT32_C(1)
                                    : (g_zc_file_pool[i].gen + UINT32_C(1));
            g_zc_file_pool[i].in_use = 1u;
            g_zc_file_pool[i].closing = 0u;
            g_zc_file_pool[i].gen = next_gen;
            g_zc_file_pool[i].refcnt = 0u;
            g_zc_file_pool[i].fd = fd;
            slot_idx = (int)i;
            gen = next_gen;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_file_lock);

    if (slot_idx < 0) {
        (void)zc_fs_close_raw(fd);
        return -24; /* -EMFILE: static open-file table full */
    }
    return zc_file_make_handle(gen, (unsigned)slot_idx);
}

int64_t zc_std_file_read(int64_t handle, uint8_t *buf, int64_t cap) {
    if (cap < 0 || (cap > 0 && buf == NULL)) {
        return -22; /* -EINVAL */
    }
    int fd = -1;
    int idx = zc_file_acquire_fd(handle, &fd);
    if (idx < 0 || fd < 0) {
        return -9; /* -EBADF */
    }
    if (cap == 0) {
        zc_file_release_fd(idx);
        return 0;
    }
    size_t chunk = ((uint64_t)cap > (uint64_t)ZC_STD_IO_MAX_CHUNK)
                       ? ZC_STD_IO_MAX_CHUNK
                       : (size_t)cap;
    int64_t result = 0;
#ifdef _WIN32
    int r = _read(fd, buf, (unsigned int)chunk);
    result = (r < 0) ? (int64_t)zc_last_fs_err() : (int64_t)r;
#else
    for (;;) {
        ssize_t r = read(fd, buf, chunk);
        if (r < 0) {
            if (errno == EINTR) {
                continue;
            }
            result = (int64_t)zc_last_fs_err();
            break;
        }
        result = (int64_t)r;
        break;
    }
#endif
    zc_file_release_fd(idx);
    return result;
}

int64_t zc_std_file_write(int64_t handle, const uint8_t *buf, int64_t len) {
    if (len < 0 || (len > 0 && buf == NULL)) {
        return -22; /* -EINVAL */
    }
    int fd = -1;
    int idx = zc_file_acquire_fd(handle, &fd);
    if (idx < 0 || fd < 0) {
        return -9; /* -EBADF */
    }
    if (len == 0) {
        zc_file_release_fd(idx);
        return 0;
    }
    int64_t result = zc_fs_write_all_fd(fd, buf, len);
    zc_file_release_fd(idx);
    return result;
}

int32_t zc_std_file_close(int64_t handle) {
    int close_fd = -1;
    int valid = 0;
    zc_spinlock_lock(&g_zc_file_lock);
    int idx = zc_file_decode_locked(handle);
    if (idx >= 0) {
        ZcStdFileSlot *slot = &g_zc_file_pool[(unsigned)idx];
        valid = 1;
        slot->closing = 1u;
        if (slot->refcnt == 0u) {
            close_fd = slot->fd;
            slot->fd = -1;
            slot->closing = 0u;
            slot->in_use = 0u;
        }
    }
    zc_spinlock_unlock(&g_zc_file_lock);
    if (!valid) {
        return -9; /* -EBADF */
    }
    if (close_fd >= 0 && zc_fs_close_raw(close_fd) != 0) {
        return zc_last_fs_err();
    }
    return 0;
}

#endif /* ZC_SHIM_WANT_FS */

/* =========================================================================
 * std/net.zc — Heapless Loopback UDP + Everyday IPv4 UDP/TCP Sockets
 * ========================================================================= */
#if ZC_SHIM_WANT_NET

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

int64_t zc_std_udp_send_loopback(void *sock, uint16_t port, const uint8_t *data, int64_t len) {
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
        uint64_t now_ns = zc_std_now_ns_inline();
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
            uint64_t now_ns = zc_std_now_ns_inline();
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

int64_t zc_std_udp_send_batch_loopback(void *sock, uint16_t port, const uint8_t *flat_buf,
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

/* -------------------------------------------------------------------------
 * Everyday IPv4 UDP & TCP Sockets (Unified Generational int64_t Handle Table)
 * ------------------------------------------------------------------------- */

#ifndef ZC_STD_MAX_NET_SOCKETS
#define ZC_STD_MAX_NET_SOCKETS 128u
#endif

#define ZC_SOCK_KIND_NONE         0u
#define ZC_SOCK_KIND_UDP_IPV4     1u
#define ZC_SOCK_KIND_TCP_LISTENER 2u
#define ZC_SOCK_KIND_TCP_STREAM   3u

#if !defined(_WIN32) && defined(MSG_NOSIGNAL)
#  define ZC_NET_SEND_FLAGS MSG_NOSIGNAL
#else
#  define ZC_NET_SEND_FLAGS 0
#endif

typedef struct {
    uint8_t      in_use;
    uint8_t      closing;
    uint8_t      kind;
    uint8_t      pad0;
    uint32_t     gen;
    uint32_t     refcnt;
    zc_os_sock_t fd;
} ZcStdNetSockSlot;

static ZcStdNetSockSlot g_zc_sock_pool[ZC_STD_MAX_NET_SOCKETS];
static zc_spinlock_t    g_zc_sock_lock = ZC_SPINLOCK_INIT;

static void zc_net_prep_sock_opts(zc_os_sock_t fd, bool is_tcp) {
#ifndef _WIN32
    int fdfl = fcntl(fd, F_GETFD, 0);
    if (fdfl >= 0) {
        (void)fcntl(fd, F_SETFD, fdfl | FD_CLOEXEC);
    }
#  ifdef SO_NOSIGPIPE
    if (is_tcp) {
        int one = 1;
        (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, (socklen_t)sizeof(one));
    }
#  else
    (void)is_tcp;
#  endif
#else
    (void)fd;
    (void)is_tcp;
#endif
}

static int64_t zc_sock_make_handle(uint32_t gen, unsigned idx) {
    return (int64_t)((((uint64_t)gen) << 16u) | (uint64_t)idx);
}

static int zc_sock_decode_locked(int64_t handle, uint8_t req_kind) {
    if (handle < 0) {
        return -1;
    }
    uint64_t u = (uint64_t)handle;
    if ((u >> 48u) != UINT64_C(0)) {
        return -1;
    }
    unsigned idx = (unsigned)(u & UINT64_C(0xFFFF));
    uint32_t gen = (uint32_t)((u >> 16u) & UINT64_C(0xFFFFFFFF));
    if (gen == 0u || idx >= ZC_STD_MAX_NET_SOCKETS) {
        return -1;
    }
    const ZcStdNetSockSlot *slot = &g_zc_sock_pool[idx];
    if (!slot->in_use || slot->closing || slot->gen != gen ||
        slot->fd == ZC_OS_INVALID_SOCK || slot->kind == ZC_SOCK_KIND_NONE) {
        return -1;
    }
    if (req_kind != ZC_SOCK_KIND_NONE && slot->kind != req_kind) {
        return -1;
    }
    return (int)idx;
}

static int64_t zc_sock_alloc_slot(zc_os_sock_t fd, uint8_t kind) {
    int slot_idx = -1;
    uint32_t gen = 0u;
    zc_spinlock_lock(&g_zc_sock_lock);
    for (unsigned i = 0u; i < ZC_STD_MAX_NET_SOCKETS; ++i) {
        if (!g_zc_sock_pool[i].in_use) {
            uint32_t next_gen = (g_zc_sock_pool[i].gen >= UINT32_C(0x7FFFFFFF))
                                    ? UINT32_C(1)
                                    : (g_zc_sock_pool[i].gen + UINT32_C(1));
            g_zc_sock_pool[i].in_use  = 1u;
            g_zc_sock_pool[i].closing = 0u;
            g_zc_sock_pool[i].kind    = kind;
            g_zc_sock_pool[i].gen     = next_gen;
            g_zc_sock_pool[i].refcnt  = 0u;
            g_zc_sock_pool[i].fd      = fd;
            slot_idx = (int)i;
            gen = next_gen;
            break;
        }
    }
    zc_spinlock_unlock(&g_zc_sock_lock);
    if (slot_idx < 0) {
        zc_os_close_sock(fd);
        return -24; /* -EMFILE: static socket table full */
    }
    return zc_sock_make_handle(gen, (unsigned)slot_idx);
}

static int zc_sock_acquire_fd(int64_t handle, uint8_t req_kind, zc_os_sock_t *out_fd) {
    zc_spinlock_lock(&g_zc_sock_lock);
    int idx = zc_sock_decode_locked(handle, req_kind);
    if (idx >= 0) {
        g_zc_sock_pool[(unsigned)idx].refcnt++;
        *out_fd = g_zc_sock_pool[(unsigned)idx].fd;
    } else {
        *out_fd = ZC_OS_INVALID_SOCK;
    }
    zc_spinlock_unlock(&g_zc_sock_lock);
    return idx;
}

#ifndef _WIN32
static bool zc_sock_is_closing_idx(int idx) {
    zc_spinlock_lock(&g_zc_sock_lock);
    bool c = (g_zc_sock_pool[(unsigned)idx].closing != 0u);
    zc_spinlock_unlock(&g_zc_sock_lock);
    return c;
}
#endif

static void zc_sock_release_fd(int idx) {
    if (idx < 0 || (unsigned)idx >= ZC_STD_MAX_NET_SOCKETS) {
        return;
    }
    zc_os_sock_t close_fd = ZC_OS_INVALID_SOCK;
    zc_spinlock_lock(&g_zc_sock_lock);
    ZcStdNetSockSlot *slot = &g_zc_sock_pool[(unsigned)idx];
    if (slot->refcnt > 0u) {
        slot->refcnt--;
    }
    if (slot->closing && slot->refcnt == 0u) {
        close_fd = slot->fd;
        slot->fd = ZC_OS_INVALID_SOCK;
        slot->kind = ZC_SOCK_KIND_NONE;
        slot->closing = 0u;
        slot->in_use = 0u;
    }
    zc_spinlock_unlock(&g_zc_sock_lock);
    if (close_fd != ZC_OS_INVALID_SOCK) {
        zc_os_close_sock(close_fd);
    }
}

int64_t zc_std_udp_bind_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port) {
    if (out_port != NULL) {
        *out_port = 0u;
    }
#ifdef _WIN32
    zc_udp_lock();
    int wsa_rc = zc_wsa_ensure_init();
    zc_udp_unlock();
    if (wsa_rc != 0) {
        return (int64_t)wsa_rc;
    }
#endif
    zc_os_sock_t fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd == ZC_OS_INVALID_SOCK) {
        return (int64_t)zc_last_net_err();
    }
    zc_net_prep_sock_opts(fd, false);

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons(port);
    addr.sin_addr.s_addr = htonl(ipv4_host_order);

    if (bind(fd, (const struct sockaddr *)&addr, (socklen_t)sizeof(addr)) != 0) {
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        return (int64_t)err;
    }

    struct sockaddr_in bound;
    memset(&bound, 0, sizeof(bound));
    socklen_t blen = (socklen_t)sizeof(bound);
    if (getsockname(fd, (struct sockaddr *)&bound, &blen) != 0) {
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        return (int64_t)err;
    }

    int64_t handle = zc_sock_alloc_slot(fd, ZC_SOCK_KIND_UDP_IPV4);
    if (handle < 0) {
        return handle;
    }
    if (out_port != NULL) {
        *out_port = ntohs(bound.sin_port);
    }
    return handle;
}

int64_t zc_std_udp_send_to_ipv4(int64_t sock, uint32_t ipv4_host_order, uint16_t port,
                                const uint8_t *buf, int64_t len) {
    if (port == 0u || len < 0 || len > 65507 || (len > 0 && buf == NULL)) {
        return -22; /* -EINVAL */
    }
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_sock_acquire_fd(sock, ZC_SOCK_KIND_UDP_IPV4, &fd);
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }

    struct sockaddr_in dst;
    memset(&dst, 0, sizeof(dst));
    dst.sin_family = AF_INET;
    dst.sin_port = htons(port);
    dst.sin_addr.s_addr = htonl(ipv4_host_order);

    uint8_t dummy = 0u;
    const void *send_ptr = (len > 0) ? (const void *)buf : (const void *)&dummy;
    int64_t result = 0;
#ifdef _WIN32
    int sent = sendto(fd, (const char *)send_ptr, (int)len, 0,
                      (const struct sockaddr *)&dst, (int)sizeof(dst));
    result = (sent == SOCKET_ERROR) ? (int64_t)zc_last_net_err() : (int64_t)sent;
#else
    for (;;) {
        ssize_t sent = sendto(fd, send_ptr, (size_t)len, ZC_NET_SEND_FLAGS,
                              (const struct sockaddr *)&dst, (socklen_t)sizeof(dst));
        if (sent < 0) {
            if (errno == EINTR) {
                continue;
            }
            result = (int64_t)zc_last_net_err();
            break;
        }
        result = (int64_t)sent;
        break;
    }
#endif
    zc_sock_release_fd(idx);
    return result;
}

int64_t zc_std_udp_recv_from_ipv4(int64_t sock, uint8_t *buf, int64_t cap,
                                  uint32_t *out_ipv4, uint16_t *out_port) {
    if (out_ipv4 != NULL) {
        *out_ipv4 = 0u;
    }
    if (out_port != NULL) {
        *out_port = 0u;
    }
    if (cap <= 0 || buf == NULL) {
        return -22; /* -EINVAL */
    }
    int64_t eff_cap = (cap > 65535) ? 65535 : cap;
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_sock_acquire_fd(sock, ZC_SOCK_KIND_UDP_IPV4, &fd);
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
        if (out_ipv4 != NULL) {
            *out_ipv4 = ntohl(src.sin_addr.s_addr);
        }
        if (out_port != NULL) {
            *out_port = ntohs(src.sin_port);
        }
    }
#else
    for (;;) {
        slen = (socklen_t)sizeof(src);
        ssize_t got = recvfrom(fd, (void *)buf, (size_t)eff_cap, 0,
                               (struct sockaddr *)&src, &slen);
        if (got < 0) {
            if (errno == EINTR) {
                if (zc_sock_is_closing_idx(idx)) {
                    result = -9;
                    break;
                }
                continue;
            }
            result = (int64_t)zc_last_net_err();
            break;
        }
        result = (int64_t)got;
        if (out_ipv4 != NULL) {
            *out_ipv4 = ntohl(src.sin_addr.s_addr);
        }
        if (out_port != NULL) {
            *out_port = ntohs(src.sin_port);
        }
        break;
    }
#endif
    zc_sock_release_fd(idx);
    return result;
}

int64_t zc_std_tcp_listen_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port) {
    if (out_port != NULL) {
        *out_port = 0u;
    }
#ifdef _WIN32
    zc_udp_lock();
    int wsa_rc = zc_wsa_ensure_init();
    zc_udp_unlock();
    if (wsa_rc != 0) {
        return (int64_t)wsa_rc;
    }
#endif
    zc_os_sock_t fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd == ZC_OS_INVALID_SOCK) {
        return (int64_t)zc_last_net_err();
    }
    zc_net_prep_sock_opts(fd, true);

    int reuse = 1;
#ifdef _WIN32
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, (const char *)&reuse, (int)sizeof(reuse));
#else
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &reuse, (socklen_t)sizeof(reuse));
#endif

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons(port);
    addr.sin_addr.s_addr = htonl(ipv4_host_order);

    if (bind(fd, (const struct sockaddr *)&addr, (socklen_t)sizeof(addr)) != 0) {
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        return (int64_t)err;
    }
    if (listen(fd, 128) != 0) {
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        return (int64_t)err;
    }

    struct sockaddr_in bound;
    memset(&bound, 0, sizeof(bound));
    socklen_t blen = (socklen_t)sizeof(bound);
    if (getsockname(fd, (struct sockaddr *)&bound, &blen) != 0) {
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        return (int64_t)err;
    }

    int64_t handle = zc_sock_alloc_slot(fd, ZC_SOCK_KIND_TCP_LISTENER);
    if (handle < 0) {
        return handle;
    }
    if (out_port != NULL) {
        *out_port = ntohs(bound.sin_port);
    }
    return handle;
}

int64_t zc_std_tcp_accept(int64_t listener_handle, int32_t timeout_ms) {
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_sock_acquire_fd(listener_handle, ZC_SOCK_KIND_TCP_LISTENER, &fd);
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }

    int64_t result = -11;
    if (timeout_ms >= 0) {
#ifdef _WIN32
        fd_set rfds;
        FD_ZERO(&rfds);
        FD_SET(fd, &rfds);
        struct timeval tv;
        tv.tv_sec = (long)(timeout_ms / 1000);
        tv.tv_usec = (long)((timeout_ms % 1000) * 1000);
        int prc = select(0, &rfds, NULL, NULL, &tv);
        if (prc == SOCKET_ERROR) {
            result = (int64_t)zc_last_net_err();
            zc_sock_release_fd(idx);
            return result;
        }
        if (prc == 0) {
            zc_sock_release_fd(idx);
            return -11; /* -EAGAIN: timeout */
        }
#else
        uint64_t deadline_ns = 0u;
        if (timeout_ms > 0) {
            uint64_t now_ns = zc_std_now_ns_inline();
            uint64_t add_ns = (uint64_t)timeout_ms * UINT64_C(1000000);
            deadline_ns = (now_ns <= UINT64_MAX - add_ns) ? (now_ns + add_ns) : UINT64_MAX;
        }
        for (;;) {
            if (zc_sock_is_closing_idx(idx)) {
                zc_sock_release_fd(idx);
                return -9; /* -EBADF */
            }
            int poll_ms = 0;
            if (timeout_ms > 0) {
                uint64_t now_ns = zc_std_now_ns_inline();
                if (now_ns >= deadline_ns) {
                    zc_sock_release_fd(idx);
                    return -11; /* -EAGAIN: timeout */
                }
                uint64_t rem_ns = deadline_ns - now_ns;
                uint64_t rem_ms = (rem_ns + UINT64_C(999999)) / UINT64_C(1000000);
                poll_ms = (rem_ms > (uint64_t)INT_MAX) ? INT_MAX : (int)rem_ms;
            }
            struct pollfd pfd;
            pfd.fd = fd;
            pfd.events = POLLIN;
            pfd.revents = 0;
            int prc = poll(&pfd, (nfds_t)1u, poll_ms);
            if (prc < 0) {
                if (errno == EINTR) {
                    continue;
                }
                result = (int64_t)zc_last_net_err();
                zc_sock_release_fd(idx);
                return result;
            }
            if (prc == 0) {
                zc_sock_release_fd(idx);
                return -11; /* -EAGAIN: timeout */
            }
            if ((pfd.revents & POLLNVAL) != 0) {
                zc_sock_release_fd(idx);
                return -9; /* -EBADF */
            }
            break;
        }
#endif
    }

    zc_os_sock_t cfd = ZC_OS_INVALID_SOCK;
#ifdef _WIN32
    cfd = accept(fd, NULL, NULL);
    if (cfd == ZC_OS_INVALID_SOCK) {
        result = (int64_t)zc_last_net_err();
        zc_sock_release_fd(idx);
        return result;
    }
#else
    for (;;) {
        if (zc_sock_is_closing_idx(idx)) {
            zc_sock_release_fd(idx);
            return -9; /* -EBADF */
        }
        cfd = accept(fd, NULL, NULL);
        if (cfd < 0) {
            int e = errno;
            if (e == EINTR || e == ECONNABORTED) {
                continue;
            }
            if (e == EAGAIN || e == EWOULDBLOCK) {
                zc_sock_release_fd(idx);
                return -11;
            }
            result = (e > 0) ? (int64_t)(-e) : (int64_t)(-1);
            zc_sock_release_fd(idx);
            return result;
        }
        break;
    }
#endif
    zc_net_prep_sock_opts(cfd, true);
    result = zc_sock_alloc_slot(cfd, ZC_SOCK_KIND_TCP_STREAM);
    zc_sock_release_fd(idx);
    return result;
}

int64_t zc_std_tcp_connect_ipv4(uint32_t ipv4_host_order, uint16_t port) {
    if (port == 0u) {
        return -22; /* -EINVAL */
    }
#ifdef _WIN32
    zc_udp_lock();
    int wsa_rc = zc_wsa_ensure_init();
    zc_udp_unlock();
    if (wsa_rc != 0) {
        return (int64_t)wsa_rc;
    }
#endif
    zc_os_sock_t fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd == ZC_OS_INVALID_SOCK) {
        return (int64_t)zc_last_net_err();
    }
    zc_net_prep_sock_opts(fd, true);

    struct sockaddr_in dst;
    memset(&dst, 0, sizeof(dst));
    dst.sin_family = AF_INET;
    dst.sin_port = htons(port);
    dst.sin_addr.s_addr = htonl(ipv4_host_order);

    if (connect(fd, (const struct sockaddr *)&dst, (socklen_t)sizeof(dst)) != 0) {
#ifdef _WIN32
        int32_t err = zc_last_net_err();
        zc_os_close_sock(fd);
        return (int64_t)err;
#else
        int e = errno;
        if (e != EINTR) {
            zc_os_close_sock(fd);
            return (e > 0) ? (int64_t)(-e) : (int64_t)(-1);
        }
        /* POSIX EINTR on connect(): connection continues asynchronously; wait POLLOUT + SO_ERROR. */
        for (;;) {
            struct pollfd pfd;
            pfd.fd = fd;
            pfd.events = POLLOUT;
            pfd.revents = 0;
            int prc = poll(&pfd, (nfds_t)1u, -1);
            if (prc < 0) {
                if (errno == EINTR) {
                    continue;
                }
                int32_t pe = zc_last_net_err();
                zc_os_close_sock(fd);
                return (int64_t)pe;
            }
            break;
        }
        int so_err = 0;
        socklen_t slen = (socklen_t)sizeof(so_err);
        if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &slen) != 0) {
            int32_t ge = zc_last_net_err();
            zc_os_close_sock(fd);
            return (int64_t)ge;
        }
        if (so_err != 0) {
            zc_os_close_sock(fd);
            return (so_err > 0) ? (int64_t)(-so_err) : (int64_t)(-1);
        }
#endif
    }

    return zc_sock_alloc_slot(fd, ZC_SOCK_KIND_TCP_STREAM);
}

int64_t zc_std_tcp_read(int64_t stream_handle, uint8_t *buf, int64_t cap) {
    if (cap < 0 || (cap > 0 && buf == NULL)) {
        return -22; /* -EINVAL */
    }
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_sock_acquire_fd(stream_handle, ZC_SOCK_KIND_TCP_STREAM, &fd);
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }
    if (cap == 0) {
        zc_sock_release_fd(idx);
        return 0;
    }
    size_t chunk = ((uint64_t)cap > (uint64_t)ZC_STD_IO_MAX_CHUNK)
                       ? ZC_STD_IO_MAX_CHUNK
                       : (size_t)cap;
    int64_t result = 0;
#ifdef _WIN32
    int got = recv(fd, (char *)buf, (int)chunk, 0);
    result = (got == SOCKET_ERROR) ? (int64_t)zc_last_net_err() : (int64_t)got;
#else
    for (;;) {
        ssize_t got = recv(fd, (void *)buf, chunk, 0);
        if (got < 0) {
            if (errno == EINTR) {
                if (zc_sock_is_closing_idx(idx)) {
                    result = -9;
                    break;
                }
                continue;
            }
            result = (int64_t)zc_last_net_err();
            break;
        }
        result = (int64_t)got;
        break;
    }
#endif
    zc_sock_release_fd(idx);
    return result;
}

int64_t zc_std_tcp_write(int64_t stream_handle, const uint8_t *buf, int64_t len) {
    if (len < 0 || (len > 0 && buf == NULL)) {
        return -22; /* -EINVAL */
    }
    zc_os_sock_t fd = ZC_OS_INVALID_SOCK;
    int idx = zc_sock_acquire_fd(stream_handle, ZC_SOCK_KIND_TCP_STREAM, &fd);
    if (idx < 0 || fd == ZC_OS_INVALID_SOCK) {
        return -9; /* -EBADF */
    }
    if (len == 0) {
        zc_sock_release_fd(idx);
        return 0;
    }

    int64_t sent_total = 0;
    int64_t result = len;
    while (sent_total < len) {
        uint64_t rem = (uint64_t)(len - sent_total);
        size_t chunk = (rem > (uint64_t)ZC_STD_IO_MAX_CHUNK) ? ZC_STD_IO_MAX_CHUNK : (size_t)rem;
#ifdef _WIN32
        int w = send(fd, (const char *)(buf + sent_total), (int)chunk, 0);
        if (w == SOCKET_ERROR) {
            result = (int64_t)zc_last_net_err();
            break;
        }
        if (w == 0) {
            result = -32; /* -EPIPE */
            break;
        }
        sent_total += (int64_t)w;
#else
        ssize_t w = send(fd, (const void *)(buf + sent_total), chunk, ZC_NET_SEND_FLAGS);
        if (w < 0) {
            if (errno == EINTR) {
                if (zc_sock_is_closing_idx(idx)) {
                    result = -9;
                    break;
                }
                continue;
            }
            result = (int64_t)zc_last_net_err();
            break;
        }
        if (w == 0) {
            result = -32; /* -EPIPE */
            break;
        }
        sent_total += (int64_t)w;
#endif
    }
    zc_sock_release_fd(idx);
    return result;
}

int32_t zc_std_tcp_close(int64_t handle) {
    zc_os_sock_t close_fd = ZC_OS_INVALID_SOCK;
    zc_os_sock_t shutdown_fd = ZC_OS_INVALID_SOCK;
    int shutdown_idx = -1;
    int valid = 0;

    zc_spinlock_lock(&g_zc_sock_lock);
    int idx = zc_sock_decode_locked(handle, ZC_SOCK_KIND_NONE);
    if (idx >= 0) {
        ZcStdNetSockSlot *slot = &g_zc_sock_pool[(unsigned)idx];
        valid = 1;
        slot->closing = 1u;
        if (slot->refcnt == 0u) {
            close_fd = slot->fd;
            slot->fd = ZC_OS_INVALID_SOCK;
            slot->kind = ZC_SOCK_KIND_NONE;
            slot->closing = 0u;
            slot->in_use = 0u;
        } else {
            slot->refcnt++;
            shutdown_fd = slot->fd;
            shutdown_idx = idx;
        }
    }
    zc_spinlock_unlock(&g_zc_sock_lock);

    if (!valid) {
        return -9; /* -EBADF */
    }
    if (shutdown_fd != ZC_OS_INVALID_SOCK) {
#ifdef _WIN32
        (void)shutdown(shutdown_fd, SD_BOTH);
#else
        (void)shutdown(shutdown_fd, SHUT_RDWR);
#endif
        zc_sock_release_fd(shutdown_idx);
    }
    if (close_fd != ZC_OS_INVALID_SOCK) {
        zc_os_close_sock(close_fd);
    }
    return 0;
}

#endif /* ZC_SHIM_WANT_NET */

/* =========================================================================
 * std/arena.zc — Single-Boot OS-Reserved Static Arena (Fixed Slot Pool)
 * ========================================================================= */
#if ZC_SHIM_WANT_ARENA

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

#endif /* ZC_SHIM_WANT_ARENA */

/* =========================================================================
 * std/io_uring.zc — Zero-Malloc io_uring Batched UDP Shim (Fixed Slot Pool)
 * ========================================================================= */
#if ZC_SHIM_WANT_URING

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

        ZcUringStatus st = zc_uring_recv_batch_plain(u, (int)fd, chunk, out_slots, out_lens, &got, &syscalls);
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

#endif /* ZC_SHIM_WANT_URING */

/* =========================================================================
 * std/dataplane.zc — Zero-Syscall Shared-Memory UMEM 4-Ring Pool (0 malloc)
 * ========================================================================= */
#if ZC_SHIM_WANT_DATAPLANE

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

#else /* !ZC_SHIM_HAVE_DATAPLANE_HEADER (e.g. MSVC without C11 atomics) */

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

#endif /* ZC_SHIM_HAVE_DATAPLANE_HEADER */
#endif /* ZC_SHIM_WANT_DATAPLANE */

/* =========================================================================
 * std/mmap.zc — Persistent Zero-Syscall Memory-Mapped File Pool (0 malloc)
 * ========================================================================= */
#if ZC_SHIM_WANT_MMAP

#ifndef ZC_STD_MAX_MMAPS
#define ZC_STD_MAX_MMAPS 64u
#endif

#if ZC_SHIM_HAVE_DATAPLANE_HEADER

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

void *zc_std_mmap_open_ro(const uint8_t *path, int64_t path_len, int32_t *out_err) {
    if (out_err != NULL) {
        *out_err = 0;
    }
    char path_buf[1024];
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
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
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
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

#else /* !ZC_SHIM_HAVE_DATAPLANE_HEADER */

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
#endif /* ZC_SHIM_WANT_MMAP */

/* =========================================================================
 * std/vmem.zc — MMU 64-bit Virtual-Reservation Memory & Pointerless Pools
 *               (Portable POSIX + Win32, ZERO dynamic heap allocation)
 * ========================================================================= */
#if ZC_SHIM_WANT_VMEM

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
 * 3. SwissMap (`ZcSwissMap`) — Per-Slot 1-Word RWLock + Inline Fast-Path
 * ------------------------------------------------------------------------- */

/* `ZcStdSmapSlot` typedef and `extern g_zc_smap_pool` live in zclang_std_shim_inline.h. */
ZcStdSmapSlot g_zc_smap_pool[ZC_STD_MAX_VMEM_SLOTS];
static zc_spinlock_t g_zc_smap_lock = ZC_SPINLOCK_INIT;

static int zc_smap_slot_index_locked(const void *handle) {
    int idx = zc_shim_ptr_to_slot_idx(handle, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx >= 0 && g_zc_smap_pool[(unsigned)idx].in_use &&
        zc_slot_state_is_ready(&g_zc_smap_pool[(unsigned)idx].state)) {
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
            zc_slot_state_init(&g_zc_smap_pool[i].state, ZC_SLOT_READY_BIT);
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
    return zc_std_smap_is_valid_inline(h);
}

int32_t zc_std_smap_put(void *h, uint64_t key, uint64_t val) {
    return zc_std_smap_put_inline(h, key, val);
}

uint64_t zc_std_smap_get(void *h, uint64_t key, bool *out_found) {
    return zc_std_smap_get_inline(h, key, out_found);
}

bool zc_std_smap_del(void *h, uint64_t key) {
    return zc_std_smap_del_inline(h, key);
}

uint64_t zc_std_smap_len(void *h) {
    return zc_std_smap_len_inline(h);
}

void zc_std_smap_close(void *h) {
    ZcSwissMap tmp;
    memset(&tmp, 0, sizeof(tmp));
    bool had_slot = false;

    zc_spinlock_lock(&g_zc_smap_lock);
    int idx = zc_smap_slot_index_locked(h);
    if (idx >= 0) {
        ZcStdSmapSlot *slot = &g_zc_smap_pool[(unsigned)idx];
        zc_slot_state_close_drain(&slot->state);
        tmp = slot->map;
        memset(&slot->map, 0, sizeof(slot->map));
        slot->in_use = 0u;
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

#endif /* ZC_SHIM_WANT_VMEM */

/* =========================================================================
 * std/nvme.zc — ZC 4.5 Amdahl NVMe/SSD Ring, `disk soa` & `u4` Streaming
 *               (Portable Linux io_uring/O_DIRECT + POSIX pread + Win32 ReadFile,
 *                ZERO dynamic heap allocation, fixed static .bss slot pool)
 * ========================================================================= */
#if ZC_SHIM_WANT_NVME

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
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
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
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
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
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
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
    int32_t prc = zc_std_copy_cstr(path, path_len, path_buf, sizeof(path_buf));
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

#endif /* ZC_SHIM_WANT_NVME */

/* =========================================================================
 * std/uma.zc — ZC 4.5 SoC DMA/UMA & Lock-Free Simultaneous Sharing Engine
 *              (UmaBuffer, TripleBuf, SeqLock — ZERO dynamic allocation,
 *               fixed static .bss slot pools, portable Linux/POSIX/Win32)
 * ========================================================================= */
#if ZC_SHIM_WANT_UMA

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

#endif /* ZC_SHIM_WANT_UMA */

/* -------------------------------------------------------------------------
 * std/cpu.zc — Multi-CPU NUMA topology & first-touch wrappers (`zc_numa_pool.h`)
 * ------------------------------------------------------------------------- */
#if ZC_SHIM_WANT_CPU
#if ZC_SHIM_HAVE_NUMA_HEADER
uint32_t zc_std_cpu_logical_cpus(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    return topo.logical_cpus;
}

uint32_t zc_std_cpu_p_cores(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    return topo.physical_p_cores;
}

uint32_t zc_std_cpu_e_cores(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    return topo.physical_e_cores;
}

uint32_t zc_std_cpu_cgroup_quota_cpus(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    return topo.cgroup_quota_cpus;
}

uint32_t zc_std_cpu_effective_cpus(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    return topo.effective_cpus;
}

uint32_t zc_std_cpu_numa_nodes(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    return topo.numa_nodes;
}

uint32_t zc_std_cpu_cacheline_bytes(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    return topo.cacheline_bytes;
}

uint32_t zc_std_cpu_page_size_bytes(void) {
    ZcCpuTopology topo;
    zc_numa_discover_topology(&topo);
    return topo.page_size_bytes;
}

int32_t zc_std_cpu_pin_thread(uint32_t cpu_id) {
    return zc_numa_pin_current_thread(cpu_id) ? 0 : -1;
}

int32_t zc_std_cpu_first_touch_numa(uint8_t *base, uint64_t len_bytes, uint32_t max_threads) {
    if (base == NULL || len_bytes == 0u || len_bytes > (uint64_t)SIZE_MAX) {
        return -22; /* -EINVAL */
    }
    zc_numa_first_touch_par((void *)base, (size_t)len_bytes, max_threads);
    return 0;
}
#else
uint32_t zc_std_cpu_logical_cpus(void) { return 1u; }
uint32_t zc_std_cpu_p_cores(void) { return 1u; }
uint32_t zc_std_cpu_e_cores(void) { return 0u; }
uint32_t zc_std_cpu_cgroup_quota_cpus(void) { return 0u; }
uint32_t zc_std_cpu_effective_cpus(void) { return 1u; }
uint32_t zc_std_cpu_numa_nodes(void) { return 1u; }
uint32_t zc_std_cpu_cacheline_bytes(void) { return 64u; }
uint32_t zc_std_cpu_page_size_bytes(void) {
#  ifdef _WIN32
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return (si.dwPageSize > 0u) ? (uint32_t)si.dwPageSize : 4096u;
#  else
    long ps = sysconf(_SC_PAGESIZE);
    return (ps > 0) ? (uint32_t)ps : 4096u;
#  endif
}
int32_t zc_std_cpu_pin_thread(uint32_t cpu_id) { (void)cpu_id; return -38; /* -ENOSYS */ }
int32_t zc_std_cpu_first_touch_numa(uint8_t *base, uint64_t len_bytes, uint32_t max_threads) {
    (void)max_threads;
    if (base == NULL || len_bytes == 0u) {
        return -22; /* -EINVAL */
    }
    return 0;
}
#endif
#endif /* ZC_SHIM_WANT_CPU */

/* ISO C11 §6.9 requires every translation unit to contain at least one external declaration
 * (keeps `-DZC_STD_SELECTIVE` alone or header-only `ZC_STD_NEED_*` flags `-Wpedantic -Werror` clean). */
typedef int zc_std_shim_iso_c_nonempty_tu_t;
