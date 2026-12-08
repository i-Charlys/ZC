/*
 * zcvid_bridge_shm.h — ZC Milestone 2 Hardened Cross-Process Polyglot Bridge Runtime
 *                      (C <-> Rust <-> ZC: In-Process, Split-Page SHM Trusted,
 *                       Anti-TOCTOU SHM Untrusted + Sealed memfd Zero-Copy)
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (NO malloc/calloc/realloc/free, NO <stdlib.h>)
 *   - ZERO binary floating-point types or arithmetic (exact integer math only)
 *   - ZERO __int128 / __uint128_t extensions
 *   - Strict-aliasing safe under -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *     and UBSan+ASan (-fsanitize=undefined,address -fno-sanitize-recover=all -Wpedantic)
 *   - Dynamic OS page size via sysconf(_SC_PAGESIZE) / GetSystemInfo (NEVER hardcodes 4096)
 *   - Portable atomics: C11 <stdatomic.h> (with non-const _Atomic* cast for Clang),
 *     Win32/MSVC Interlocked64, and GCC/Clang __atomic_* fallbacks
 *   - Formally verified in lean4/ZcvidBridgeAntiToctou.lean (Lean 4.36.0 pure Core)
 *
 * Three explicit security/latency modes (ZcBridgeMode):
 *   0. ZC_BRIDGE_MODE_INPROC        : Direct in-process handoff (0 syscalls, 0 SHM)
 *   1. ZC_BRIDGE_MODE_SHM_TRUSTED   : Split-page MMU RO/RW SPSC ring (zero-copy)
 *   2. ZC_BRIDGE_MODE_SHM_UNTRUSTED : Copy-once into private non-shared slab +
 *                                     local index clamping + 64-bit FNV-1a integrity +
 *                                     optional Linux sealed memfd zero-copy large payloads
 *
 * NOTE on POSIX under strict -std=c11: include this header before system headers
 * (or define _GNU_SOURCE / _DEFAULT_SOURCE before the first #include).
 */

#ifndef ZCVID_BRIDGE_SHM_H
#define ZCVID_BRIDGE_SHM_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#  define _DARWIN_C_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include <errno.h>
#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifndef EPERM
#  define EPERM 1
#endif
#ifndef EIO
#  define EIO 5
#endif
#ifndef ENOMEM
#  define ENOMEM 12
#endif
#ifndef EINVAL
#  define EINVAL 22
#endif
#ifndef ENOSYS
#  define ENOSYS 38
#endif
#ifndef EINTR
#  define EINTR 4
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  ifndef _WIN32_WINNT
#    define _WIN32_WINNT 0x0601
#  endif
#  include <windows.h>
#  if defined(_MSC_VER)
#    include <intrin.h>
#  endif
#else
#  include <fcntl.h>
#  include <sys/mman.h>
#  include <sys/stat.h>
#  include <sys/types.h>
#  include <unistd.h>
#  if defined(__linux__)
#    include <sys/syscall.h>
#    if defined(__has_include)
#      if __has_include(<linux/memfd.h>)
#        include <linux/memfd.h>
#      endif
#    endif
#    ifndef MFD_CLOEXEC
#      define MFD_CLOEXEC 0x0001U
#    endif
#    ifndef MFD_ALLOW_SEALING
#      define MFD_ALLOW_SEALING 0x0002U
#    endif
#    ifndef F_ADD_SEALS
#      define F_ADD_SEALS 1033
#    endif
#    ifndef F_GET_SEALS
#      define F_GET_SEALS 1034
#    endif
#    ifndef F_SEAL_SEAL
#      define F_SEAL_SEAL 0x0001
#    endif
#    ifndef F_SEAL_SHRINK
#      define F_SEAL_SHRINK 0x0002
#    endif
#    ifndef F_SEAL_GROW
#      define F_SEAL_GROW 0x0004
#    endif
#    ifndef F_SEAL_WRITE
#      define F_SEAL_WRITE 0x0008
#    endif
#  endif
#  if defined(MAP_ANONYMOUS)
#    define ZC_BRIDGE_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_BRIDGE_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_BRIDGE_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zcvid_bridge_shm.h: MAP_ANONYMOUS / MAP_ANON unavailable"
#  endif
#endif

/* =========================================================================
 * 0. Platform Alignment, Unused Macro & Portable Atomic Layer
 * ========================================================================= */

#ifndef ZC_BRIDGE_CACHELINE
#  if defined(__aarch64__) || defined(_M_ARM64) || defined(__APPLE__)
#    define ZC_BRIDGE_CACHELINE 128
#  else
#    define ZC_BRIDGE_CACHELINE 64
#  endif
#endif

#if defined(_MSC_VER) && !defined(__clang__)
#  define ZC_BRIDGE_ALIGNAS(n) __declspec(align(n))
#  define ZC_BRIDGE_UNUSED
#else
#  define ZC_BRIDGE_ALIGNAS(n) _Alignas(n)
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_BRIDGE_UNUSED __attribute__((unused))
#  else
#    define ZC_BRIDGE_UNUSED
#  endif
#endif

#if !defined(ZC_BRIDGE_FORCE_NO_ATOMICS) && !defined(_MSC_VER) && !defined(__STDC_NO_ATOMICS__)
#  include <stdatomic.h>
#  define ZC_BRIDGE_ATOMIC_BACKEND_C11 1

typedef _Atomic uint64_t zc_bridge_au64;

static inline void zc_bridge_u64_init(zc_bridge_au64 *a, uint64_t v) {
    atomic_init(a, v);
}

static inline uint64_t zc_bridge_u64_load_rlx(const zc_bridge_au64 *a) {
    return atomic_load_explicit((zc_bridge_au64 *)(uintptr_t)a, memory_order_relaxed);
}

static inline uint64_t zc_bridge_u64_load_acq(const zc_bridge_au64 *a) {
    return atomic_load_explicit((zc_bridge_au64 *)(uintptr_t)a, memory_order_acquire);
}

static inline void zc_bridge_u64_store_rlx(zc_bridge_au64 *a, uint64_t v) {
    atomic_store_explicit(a, v, memory_order_relaxed);
}

static inline void zc_bridge_u64_store_rel(zc_bridge_au64 *a, uint64_t v) {
    atomic_store_explicit(a, v, memory_order_release);
}

static inline void zc_bridge_fence_acq(void) {
    atomic_thread_fence(memory_order_acquire);
}

static inline void zc_bridge_fence_rel(void) {
    atomic_thread_fence(memory_order_release);
}

#elif defined(_WIN32)
#  define ZC_BRIDGE_ATOMIC_BACKEND_WIN32 1

typedef struct zc_bridge_au64_s {
    volatile LONG64 v;
} zc_bridge_au64;

static inline void zc_bridge_u64_init(zc_bridge_au64 *a, uint64_t v) {
    a->v = (LONG64)v;
}

static inline uint64_t zc_bridge_u64_load_rlx(const zc_bridge_au64 *a) {
#  if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_AMD64) || defined(_M_ARM64))
    return (uint64_t)ReadNoFence64((volatile LONG64 *)(uintptr_t)&a->v);
#  else
    return (uint64_t)InterlockedCompareExchange64((volatile LONG64 *)(uintptr_t)&a->v, 0, 0);
#  endif
}

static inline uint64_t zc_bridge_u64_load_acq(const zc_bridge_au64 *a) {
#  if defined(_MSC_VER) && defined(_M_ARM64)
    return (uint64_t)ReadAcquire64((volatile LONG64 *)(uintptr_t)&a->v);
#  elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_AMD64))
    LONG64 res = ReadNoFence64((volatile LONG64 *)(uintptr_t)&a->v);
    _ReadWriteBarrier();
    return (uint64_t)res;
#  else
    LONG64 res = InterlockedCompareExchange64((volatile LONG64 *)(uintptr_t)&a->v, 0, 0);
    MemoryBarrier();
    return (uint64_t)res;
#  endif
}

static inline void zc_bridge_u64_store_rlx(zc_bridge_au64 *a, uint64_t v) {
#  if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_AMD64) || defined(_M_ARM64))
    WriteNoFence64(&a->v, (LONG64)v);
#  else
    (void)InterlockedExchange64(&a->v, (LONG64)v);
#  endif
}

static inline void zc_bridge_u64_store_rel(zc_bridge_au64 *a, uint64_t v) {
#  if defined(_MSC_VER) && defined(_M_ARM64)
    WriteRelease64(&a->v, (LONG64)v);
#  elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_AMD64))
    _ReadWriteBarrier();
    WriteNoFence64(&a->v, (LONG64)v);
#  else
    MemoryBarrier();
    (void)InterlockedExchange64(&a->v, (LONG64)v);
#  endif
}

static inline void zc_bridge_fence_acq(void) {
    MemoryBarrier();
}

static inline void zc_bridge_fence_rel(void) {
    MemoryBarrier();
}

#elif defined(__GNUC__) || defined(__clang__)
#  define ZC_BRIDGE_ATOMIC_BACKEND_BUILTIN 1

typedef struct zc_bridge_au64_s {
    uint64_t v;
} zc_bridge_au64;

static inline void zc_bridge_u64_init(zc_bridge_au64 *a, uint64_t v) {
    __atomic_store_n(&a->v, v, __ATOMIC_RELAXED);
}

static inline uint64_t zc_bridge_u64_load_rlx(const zc_bridge_au64 *a) {
    return __atomic_load_n(&a->v, __ATOMIC_RELAXED);
}

static inline uint64_t zc_bridge_u64_load_acq(const zc_bridge_au64 *a) {
    return __atomic_load_n(&a->v, __ATOMIC_ACQUIRE);
}

static inline void zc_bridge_u64_store_rlx(zc_bridge_au64 *a, uint64_t v) {
    __atomic_store_n(&a->v, v, __ATOMIC_RELAXED);
}

static inline void zc_bridge_u64_store_rel(zc_bridge_au64 *a, uint64_t v) {
    __atomic_store_n(&a->v, v, __ATOMIC_RELEASE);
}

static inline void zc_bridge_fence_acq(void) {
    __atomic_thread_fence(__ATOMIC_ACQUIRE);
}

static inline void zc_bridge_fence_rel(void) {
    __atomic_thread_fence(__ATOMIC_RELEASE);
}

#else
#  error "zcvid_bridge_shm.h requires C11 <stdatomic.h>, Win32 Interlocked64, or GCC/Clang __atomic builtins"
#endif

static inline void zc_bridge_cpu_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    YieldProcessor();
#elif (defined(__GNUC__) || defined(__clang__)) && (defined(__aarch64__) || defined(__arm__))
    __asm__ __volatile__("yield" ::: "memory");
#elif (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(__i386__))
    __asm__ __volatile__("pause" ::: "memory");
#else
    zc_bridge_fence_acq();
#endif
}

/* =========================================================================
 * 1. Wire Constants, Modes, Error Codes & 32-Byte C-ABI Header
 * ========================================================================= */

#define ZC_BRIDGE_HDR_MAGIC          0x5A434252u /* "ZCBR" */
#define ZC_BRIDGE_CTRL_MAGIC         0x5A43534Du /* "ZCSM" */
#define ZC_BRIDGE_SCHEMA_V1          1u

#define ZC_BRIDGE_FLAG_NONE          0u
#define ZC_BRIDGE_FLAG_SEALED_FD     1u /* (1u << 0): payload backed by sealed memfd */
#define ZC_BRIDGE_FLAG_FNV1A_TAG     2u /* (1u << 1): payload_tag holds 64-bit FNV-1a */

#define ZC_BRIDGE_FNV1A_OFFSET       0xCBF29CE484222325ULL
#define ZC_BRIDGE_FNV1A_PRIME        0x00000100000001B3ULL

#define ZC_BRIDGE_MAX_PAYLOAD_LIMIT  (64u * 1024u * 1024u)
#define ZC_BRIDGE_DATA_OFFSET        (ZC_BRIDGE_CACHELINE * 2u)

#define ZC_BRIDGE_OK                 0
#define ZC_BRIDGE_ERR_ARG            (-1)
#define ZC_BRIDGE_ERR_FULL           (-2)
#define ZC_BRIDGE_ERR_EMPTY          (-3)
#define ZC_BRIDGE_ERR_TOO_LARGE      (-4)
#define ZC_BRIDGE_ERR_MAGIC          (-5)
#define ZC_BRIDGE_ERR_SCHEMA         (-6)
#define ZC_BRIDGE_ERR_TAG            (-7)
#define ZC_BRIDGE_ERR_LEN            (-8)
#define ZC_BRIDGE_ERR_SYS            (-9)
#define ZC_BRIDGE_ERR_UNSEALED       (-10)

typedef enum ZcBridgeMode {
    ZC_BRIDGE_MODE_INPROC        = 0, /* Direct in-process handoff (0 syscalls, 0 SHM) */
    ZC_BRIDGE_MODE_SHM_TRUSTED   = 1, /* Split-page MMU RO/RW SPSC ring (zero-copy) */
    ZC_BRIDGE_MODE_SHM_UNTRUSTED = 2  /* Anti-TOCTOU copy-once + FNV-1a + sealed memfd */
} ZcBridgeMode;

typedef enum ZcBridgeBackendKind {
    ZC_BRIDGE_BACKEND_NONE            = 0,
    ZC_BRIDGE_BACKEND_LINUX_MEMFD     = 1,
    ZC_BRIDGE_BACKEND_POSIX_ANON_MMAP = 2,
    ZC_BRIDGE_BACKEND_WIN32_FILEMAP   = 3
} ZcBridgeBackendKind;

/* Exact 32-byte wire frame header shared by C, Rust (#[repr(C)]), and ZC. */
typedef struct ZcBridgeMsgHdr {
    uint32_t magic;          /* offset  0: ZC_BRIDGE_HDR_MAGIC (0x5A434252u) */
    uint16_t schema_version; /* offset  4: schema version (default ZC_BRIDGE_SCHEMA_V1) */
    uint16_t flags;          /* offset  6: ZC_BRIDGE_FLAG_* bitmask */
    uint32_t msg_type;       /* offset  8: user-defined message / RPC opcode */
    uint32_t payload_len;    /* offset 12: exact payload byte length */
    uint64_t seq;            /* offset 16: monotonic sequence number */
    uint64_t payload_tag;    /* offset 24: 64-bit FNV-1a over 24B LE prefix || payload */
} ZcBridgeMsgHdr;

_Static_assert(sizeof(ZcBridgeMsgHdr) == 32u, "ZcBridgeMsgHdr must be exactly 32 bytes");
_Static_assert(offsetof(ZcBridgeMsgHdr, magic) == 0u, "magic offset must be 0");
_Static_assert(offsetof(ZcBridgeMsgHdr, schema_version) == 4u, "schema_version offset must be 4");
_Static_assert(offsetof(ZcBridgeMsgHdr, flags) == 6u, "flags offset must be 6");
_Static_assert(offsetof(ZcBridgeMsgHdr, msg_type) == 8u, "msg_type offset must be 8");
_Static_assert(offsetof(ZcBridgeMsgHdr, payload_len) == 12u, "payload_len offset must be 12");
_Static_assert(offsetof(ZcBridgeMsgHdr, seq) == 16u, "seq offset must be 16");
_Static_assert(offsetof(ZcBridgeMsgHdr, payload_tag) == 24u, "payload_tag offset must be 24");

/* Producer-owned page control header (mapped RW by producer, RO by consumer). */
typedef struct ZcBridgeProdCtrl {
    ZC_BRIDGE_ALIGNAS(ZC_BRIDGE_CACHELINE) zc_bridge_au64 prod_head;
    uint32_t magic;
    uint32_t version;
    uint32_t mode;
    uint32_t slot_count;
    uint32_t slot_stride;
    uint32_t max_payload;
    uint32_t data_offset;
    uint32_t reserved;
} ZcBridgeProdCtrl;

_Static_assert(sizeof(ZcBridgeProdCtrl) <= ZC_BRIDGE_DATA_OFFSET,
               "ZcBridgeProdCtrl must fit before ZC_BRIDGE_DATA_OFFSET");

/* Consumer-owned page control header (mapped RW by consumer, RO by producer). */
typedef struct ZcBridgeConsCtrl {
    ZC_BRIDGE_ALIGNAS(ZC_BRIDGE_CACHELINE) zc_bridge_au64 cons_tail;
    uint64_t rejected_frames;
    uint64_t accepted_frames;
} ZcBridgeConsCtrl;

/* =========================================================================
 * 2. Dynamic OS Page Size, Safe Alignment & FNV-1a Integrity Helpers
 * ========================================================================= */

static inline size_t zc_bridge_page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    if (si.dwPageSize != 0u) {
        return (size_t)si.dwPageSize;
    }
    return 4096u;
#else
    long ps = sysconf(_SC_PAGESIZE);
    if (ps > 0) {
        return (size_t)ps;
    }
    return 4096u;
#endif
}

static inline bool zc_bridge_is_pow2_u32(uint32_t v) {
    return v >= 2u && ((v & (v - 1u)) == 0u);
}

static inline bool zc_bridge_align_up(size_t val, size_t align, size_t *out) {
    if (align == 0u || out == NULL) {
        return false;
    }
    size_t rem = val % align;
    if (rem == 0u) {
        *out = val;
        return true;
    }
    size_t add = align - rem;
    if (val > SIZE_MAX - add) {
        return false;
    }
    *out = val + add;
    return true;
}

static inline uint64_t zc_bridge_fnv1a_update(uint64_t h, const uint8_t *data, size_t len) {
    size_t i;
    for (i = 0u; i < len; ++i) {
        h ^= (uint64_t)data[i];
        h *= ZC_BRIDGE_FNV1A_PRIME;
    }
    return h;
}

static inline uint64_t zc_bridge_compute_tag(
    const ZcBridgeMsgHdr *hdr,
    const uint8_t *payload,
    uint32_t payload_len
) {
    uint8_t prefix[24];
    uint64_t h = ZC_BRIDGE_FNV1A_OFFSET;
    if (hdr == NULL) {
        return 0u;
    }
    prefix[0]  = (uint8_t)(hdr->magic & 0xFFu);
    prefix[1]  = (uint8_t)((hdr->magic >> 8) & 0xFFu);
    prefix[2]  = (uint8_t)((hdr->magic >> 16) & 0xFFu);
    prefix[3]  = (uint8_t)((hdr->magic >> 24) & 0xFFu);
    prefix[4]  = (uint8_t)(hdr->schema_version & 0xFFu);
    prefix[5]  = (uint8_t)((hdr->schema_version >> 8) & 0xFFu);
    prefix[6]  = (uint8_t)(hdr->flags & 0xFFu);
    prefix[7]  = (uint8_t)((hdr->flags >> 8) & 0xFFu);
    prefix[8]  = (uint8_t)(hdr->msg_type & 0xFFu);
    prefix[9]  = (uint8_t)((hdr->msg_type >> 8) & 0xFFu);
    prefix[10] = (uint8_t)((hdr->msg_type >> 16) & 0xFFu);
    prefix[11] = (uint8_t)((hdr->msg_type >> 24) & 0xFFu);
    prefix[12] = (uint8_t)(payload_len & 0xFFu);
    prefix[13] = (uint8_t)((payload_len >> 8) & 0xFFu);
    prefix[14] = (uint8_t)((payload_len >> 16) & 0xFFu);
    prefix[15] = (uint8_t)((payload_len >> 24) & 0xFFu);
    prefix[16] = (uint8_t)(hdr->seq & 0xFFu);
    prefix[17] = (uint8_t)((hdr->seq >> 8) & 0xFFu);
    prefix[18] = (uint8_t)((hdr->seq >> 16) & 0xFFu);
    prefix[19] = (uint8_t)((hdr->seq >> 24) & 0xFFu);
    prefix[20] = (uint8_t)((hdr->seq >> 32) & 0xFFu);
    prefix[21] = (uint8_t)((hdr->seq >> 40) & 0xFFu);
    prefix[22] = (uint8_t)((hdr->seq >> 48) & 0xFFu);
    prefix[23] = (uint8_t)((hdr->seq >> 56) & 0xFFu);

    h = zc_bridge_fnv1a_update(h, prefix, sizeof(prefix));
    if (payload != NULL && payload_len > 0u) {
        h = zc_bridge_fnv1a_update(h, payload, (size_t)payload_len);
    }
    return h;
}

static inline int32_t zc_bridge_hdr_validate(
    const ZcBridgeMsgHdr *hdr,
    uint16_t expected_schema,
    uint32_t max_payload,
    const uint8_t *payload
) {
    if (hdr == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (hdr->magic != ZC_BRIDGE_HDR_MAGIC) {
        return ZC_BRIDGE_ERR_MAGIC;
    }
    if (hdr->schema_version != expected_schema) {
        return ZC_BRIDGE_ERR_SCHEMA;
    }
    if (hdr->payload_len > max_payload) {
        return ZC_BRIDGE_ERR_LEN;
    }
    if (hdr->payload_len > 0u && payload == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if ((hdr->flags & ZC_BRIDGE_FLAG_FNV1A_TAG) != 0u) {
        uint64_t expected_tag = zc_bridge_compute_tag(hdr, payload, hdr->payload_len);
        if (expected_tag != hdr->payload_tag) {
            return ZC_BRIDGE_ERR_TAG;
        }
    }
    return ZC_BRIDGE_OK;
}

/*
 * Read-once byte copy from shared memory into private non-shared destination.
 * Using `volatile const uint8_t *` guarantees under ISO C11 that the compiler
 * issues at most ONE fetch per shared-memory byte and can NEVER elide the copy
 * to perform a second TOCTOU fetch during subsequent validation.
 */
static inline void zc_bridge_read_once_bytes(
    uint8_t *dst,
    const uint8_t *shm_src,
    size_t len
) {
    volatile const uint8_t *vsrc = (volatile const uint8_t *)shm_src;
    size_t i = 0u;
    while (i + 8u <= len) {
        dst[i + 0u] = vsrc[i + 0u];
        dst[i + 1u] = vsrc[i + 1u];
        dst[i + 2u] = vsrc[i + 2u];
        dst[i + 3u] = vsrc[i + 3u];
        dst[i + 4u] = vsrc[i + 4u];
        dst[i + 5u] = vsrc[i + 5u];
        dst[i + 6u] = vsrc[i + 6u];
        dst[i + 7u] = vsrc[i + 7u];
        i += 8u;
    }
    while (i < len) {
        dst[i] = vsrc[i];
        ++i;
    }
}

/* =========================================================================
 * 3. Mode 0: Direct In-Process Channel (ZC_BRIDGE_MODE_INPROC)
 * ========================================================================= */

typedef int32_t (*ZcBridgeInprocFn)(
    void *ctx,
    const ZcBridgeMsgHdr *hdr,
    const uint8_t *payload,
    uint8_t *resp_buf,
    uint32_t resp_cap,
    uint32_t *out_resp_len
);

typedef struct ZcBridgeInprocChannel {
    ZcBridgeInprocFn handler;
    void *ctx;
    uint16_t schema_version;
    uint16_t reserved;
    uint32_t reserved2;
    uint64_t next_seq;
} ZcBridgeInprocChannel;

static inline int32_t zc_bridge_inproc_init(
    ZcBridgeInprocChannel *ch,
    ZcBridgeInprocFn handler,
    void *ctx,
    uint16_t schema_version
) {
    if (ch == NULL || handler == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    ch->handler = handler;
    ch->ctx = ctx;
    ch->schema_version = (schema_version == 0u) ? (uint16_t)ZC_BRIDGE_SCHEMA_V1 : schema_version;
    ch->reserved = 0u;
    ch->reserved2 = 0u;
    ch->next_seq = 1u;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_inproc_call(
    ZcBridgeInprocChannel *ch,
    uint32_t msg_type,
    const uint8_t *payload,
    uint32_t payload_len,
    uint8_t *resp_buf,
    uint32_t resp_cap,
    uint32_t *out_resp_len
) {
    ZcBridgeMsgHdr hdr;
    if (ch == NULL || ch->handler == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (payload_len > 0u && payload == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    hdr.magic = ZC_BRIDGE_HDR_MAGIC;
    hdr.schema_version = ch->schema_version;
    hdr.flags = ZC_BRIDGE_FLAG_NONE;
    hdr.msg_type = msg_type;
    hdr.payload_len = payload_len;
    hdr.seq = ch->next_seq++;
    hdr.payload_tag = 0u;
    return ch->handler(ch->ctx, &hdr, payload, resp_buf, resp_cap, out_resp_len);
}

/* =========================================================================
 * 4. Modes 1 & 2: Split-Page MMU RO/RW Shared Memory Channel
 * ========================================================================= */

typedef struct ZcBridgeChannel {
    uint8_t *prod_rw;       /* Producer-page RW mapping (producer writes ctrl + slots) */
    const uint8_t *prod_ro; /* Producer-page RO mapping (consumer reads ONLY) */
    uint8_t *cons_rw;       /* Consumer-page RW mapping (consumer writes tail + stats) */
    const uint8_t *cons_ro; /* Consumer-page RO mapping (producer reads ONLY) */

    void *win_prod_map;     /* Win32 HANDLE (NULL on POSIX) */
    void *win_cons_map;     /* Win32 HANDLE (NULL on POSIX) */

    size_t prod_bytes;      /* OS-page-aligned byte size of producer region */
    size_t cons_bytes;      /* OS-page-aligned byte size of consumer region */
    size_t page_size;       /* Dynamic OS page size (4 KiB / 16 KiB / etc.) */

    int32_t prod_fd;        /* Anonymous memfd (-1 if not fd-backed) */
    int32_t cons_fd;        /* Anonymous memfd (-1 if not fd-backed) */

    uint32_t mode;          /* ZcBridgeMode (SHM_TRUSTED or SHM_UNTRUSTED) */
    uint32_t backend;       /* ZcBridgeBackendKind */
    uint32_t slot_count;    /* Power of 2, >= 2 */
    uint32_t slot_mask;     /* slot_count - 1 */
    uint32_t slot_stride;   /* 8B-aligned stride >= 32 + max_payload */
    uint32_t max_payload;   /* Max payload bytes per slot */
    uint32_t data_offset;   /* Byte offset of slot 0 inside prod region */
    uint16_t expected_schema;
    bool mmu_split_active;  /* True when prod_ro / cons_ro are hardware-enforced RO */
    bool trusted_view_held; /* True between recv_trusted and recv_trusted_release */

    /* Producer-private cached indices (never shared) */
    uint64_t local_prod_head;
    uint64_t cached_cons_tail;
    uint64_t next_seq;

    /* Consumer-private cached indices (never shared) */
    uint64_t local_cons_tail;
    uint64_t cached_prod_head;
} ZcBridgeChannel;

static inline void zc_bridge_channel_close(ZcBridgeChannel *ch) {
    if (ch == NULL) {
        return;
    }
#if defined(_WIN32)
    if (ch->prod_ro != NULL && ch->prod_ro != ch->prod_rw) {
        (void)UnmapViewOfFile((LPCVOID)ch->prod_ro);
    }
    if (ch->prod_rw != NULL) {
        (void)UnmapViewOfFile((LPCVOID)ch->prod_rw);
    }
    if (ch->cons_ro != NULL && ch->cons_ro != ch->cons_rw) {
        (void)UnmapViewOfFile((LPCVOID)ch->cons_ro);
    }
    if (ch->cons_rw != NULL) {
        (void)UnmapViewOfFile((LPCVOID)ch->cons_rw);
    }
    if (ch->win_prod_map != NULL) {
        (void)CloseHandle((HANDLE)ch->win_prod_map);
    }
    if (ch->win_cons_map != NULL) {
        (void)CloseHandle((HANDLE)ch->win_cons_map);
    }
#else
    if (ch->prod_ro != NULL && ch->prod_ro != ch->prod_rw && ch->prod_bytes > 0u) {
        (void)munmap((void *)(uintptr_t)ch->prod_ro, ch->prod_bytes);
    }
    if (ch->prod_rw != NULL && ch->prod_bytes > 0u) {
        (void)munmap((void *)ch->prod_rw, ch->prod_bytes);
    }
    if (ch->cons_ro != NULL && ch->cons_ro != ch->cons_rw && ch->cons_bytes > 0u) {
        (void)munmap((void *)(uintptr_t)ch->cons_ro, ch->cons_bytes);
    }
    if (ch->cons_rw != NULL && ch->cons_bytes > 0u) {
        (void)munmap((void *)ch->cons_rw, ch->cons_bytes);
    }
    if (ch->prod_fd >= 0) {
        (void)close(ch->prod_fd);
    }
    if (ch->cons_fd >= 0) {
        (void)close(ch->cons_fd);
    }
#endif
    memset(ch, 0, sizeof(*ch));
    ch->prod_fd = -1;
    ch->cons_fd = -1;
}

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
static inline int32_t zc_bridge_open_memfd_region(
    const char *name,
    size_t bytes,
    int32_t *out_fd,
    uint8_t **out_rw,
    const uint8_t **out_ro
) {
    long raw_fd = syscall(SYS_memfd_create, name, (unsigned int)MFD_CLOEXEC);
    if (raw_fd < 0) {
        return ZC_BRIDGE_ERR_SYS;
    }
    int fd = (int)raw_fd;
    if (ftruncate(fd, (off_t)bytes) != 0) {
        (void)close(fd);
        return ZC_BRIDGE_ERR_SYS;
    }
    void *rw = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (rw == MAP_FAILED) {
        (void)close(fd);
        return ZC_BRIDGE_ERR_SYS;
    }
    void *ro = mmap(NULL, bytes, PROT_READ, MAP_SHARED, fd, 0);
    if (ro == MAP_FAILED) {
        (void)munmap(rw, bytes);
        (void)close(fd);
        return ZC_BRIDGE_ERR_SYS;
    }
    *out_fd = (int32_t)fd;
    *out_rw = (uint8_t *)rw;
    *out_ro = (const uint8_t *)ro;
    return ZC_BRIDGE_OK;
}
#endif

static inline int32_t zc_bridge_channel_open(
    ZcBridgeChannel *ch,
    ZcBridgeMode mode,
    uint32_t slot_count,
    uint32_t max_payload,
    uint16_t schema_version
) {
    if (ch == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (mode != ZC_BRIDGE_MODE_SHM_TRUSTED && mode != ZC_BRIDGE_MODE_SHM_UNTRUSTED) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (!zc_bridge_is_pow2_u32(slot_count) || max_payload == 0u ||
        max_payload > ZC_BRIDGE_MAX_PAYLOAD_LIMIT) {
        return ZC_BRIDGE_ERR_ARG;
    }

    memset(ch, 0, sizeof(*ch));
    ch->prod_fd = -1;
    ch->cons_fd = -1;

    size_t pg = zc_bridge_page_size();
    size_t raw_slot = sizeof(ZcBridgeMsgHdr) + (size_t)max_payload;
    size_t slot_stride = 0u;
    if (!zc_bridge_align_up(raw_slot, 8u, &slot_stride) || slot_stride > (size_t)UINT32_MAX) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if ((size_t)slot_count > (SIZE_MAX - (size_t)ZC_BRIDGE_DATA_OFFSET) / slot_stride) {
        return ZC_BRIDGE_ERR_ARG;
    }
    size_t prod_raw = (size_t)ZC_BRIDGE_DATA_OFFSET + (size_t)slot_count * slot_stride;
    size_t prod_bytes = 0u;
    size_t cons_bytes = 0u;
    if (!zc_bridge_align_up(prod_raw, pg, &prod_bytes) ||
        !zc_bridge_align_up(sizeof(ZcBridgeConsCtrl), pg, &cons_bytes) ||
        prod_bytes == 0u || cons_bytes == 0u) {
        return ZC_BRIDGE_ERR_ARG;
    }

    ch->prod_bytes = prod_bytes;
    ch->cons_bytes = cons_bytes;
    ch->page_size = pg;
    ch->mode = (uint32_t)mode;
    ch->slot_count = slot_count;
    ch->slot_mask = slot_count - 1u;
    ch->slot_stride = (uint32_t)slot_stride;
    ch->max_payload = max_payload;
    ch->data_offset = (uint32_t)ZC_BRIDGE_DATA_OFFSET;
    ch->expected_schema =
        (schema_version == 0u) ? (uint16_t)ZC_BRIDGE_SCHEMA_V1 : schema_version;
    ch->next_seq = 1u;

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    if (zc_bridge_open_memfd_region(
            "zc_bridge_prod", prod_bytes, &ch->prod_fd, &ch->prod_rw, &ch->prod_ro) ==
        ZC_BRIDGE_OK) {
        if (zc_bridge_open_memfd_region(
                "zc_bridge_cons", cons_bytes, &ch->cons_fd, &ch->cons_rw, &ch->cons_ro) ==
            ZC_BRIDGE_OK) {
            ch->backend = (uint32_t)ZC_BRIDGE_BACKEND_LINUX_MEMFD;
            ch->mmu_split_active = true;
        } else {
            zc_bridge_channel_close(ch);
            return ZC_BRIDGE_ERR_SYS;
        }
    }
#endif

#if defined(_WIN32)
    if (ch->prod_rw == NULL) {
        DWORD p_hi = (DWORD)(((uint64_t)prod_bytes) >> 32);
        DWORD p_lo = (DWORD)(((uint64_t)prod_bytes) & 0xFFFFFFFFULL);
        DWORD c_hi = (DWORD)(((uint64_t)cons_bytes) >> 32);
        DWORD c_lo = (DWORD)(((uint64_t)cons_bytes) & 0xFFFFFFFFULL);
        HANDLE hp = CreateFileMappingA(INVALID_HANDLE_VALUE, NULL, PAGE_READWRITE, p_hi, p_lo, NULL);
        HANDLE hc = CreateFileMappingA(INVALID_HANDLE_VALUE, NULL, PAGE_READWRITE, c_hi, c_lo, NULL);
        if (hp == NULL || hc == NULL) {
            if (hp != NULL) {
                (void)CloseHandle(hp);
            }
            if (hc != NULL) {
                (void)CloseHandle(hc);
            }
            return ZC_BRIDGE_ERR_SYS;
        }
        ch->win_prod_map = (void *)hp;
        ch->win_cons_map = (void *)hc;
        ch->prod_rw = (uint8_t *)MapViewOfFile(hp, FILE_MAP_ALL_ACCESS, 0u, 0u, prod_bytes);
        ch->prod_ro = (const uint8_t *)MapViewOfFile(hp, FILE_MAP_READ, 0u, 0u, prod_bytes);
        ch->cons_rw = (uint8_t *)MapViewOfFile(hc, FILE_MAP_ALL_ACCESS, 0u, 0u, cons_bytes);
        ch->cons_ro = (const uint8_t *)MapViewOfFile(hc, FILE_MAP_READ, 0u, 0u, cons_bytes);
        if (ch->prod_rw == NULL || ch->prod_ro == NULL ||
            ch->cons_rw == NULL || ch->cons_ro == NULL) {
            zc_bridge_channel_close(ch);
            return ZC_BRIDGE_ERR_SYS;
        }
        ch->backend = (uint32_t)ZC_BRIDGE_BACKEND_WIN32_FILEMAP;
        ch->mmu_split_active = true;
    }
#else
    if (ch->prod_rw == NULL) {
        void *prw = mmap(NULL, prod_bytes, PROT_READ | PROT_WRITE,
                         MAP_SHARED | ZC_BRIDGE_MAP_ANON, -1, 0);
        if (prw == MAP_FAILED) {
            zc_bridge_channel_close(ch);
            return ZC_BRIDGE_ERR_SYS;
        }
        void *crw = mmap(NULL, cons_bytes, PROT_READ | PROT_WRITE,
                         MAP_SHARED | ZC_BRIDGE_MAP_ANON, -1, 0);
        if (crw == MAP_FAILED) {
            (void)munmap(prw, prod_bytes);
            zc_bridge_channel_close(ch);
            return ZC_BRIDGE_ERR_SYS;
        }
        ch->prod_rw = (uint8_t *)prw;
        ch->prod_ro = (const uint8_t *)prw;
        ch->cons_rw = (uint8_t *)crw;
        ch->cons_ro = (const uint8_t *)crw;
        ch->backend = (uint32_t)ZC_BRIDGE_BACKEND_POSIX_ANON_MMAP;
        ch->mmu_split_active = false;
    }
#endif

    {
        ZcBridgeProdCtrl *pctrl = (ZcBridgeProdCtrl *)(void *)ch->prod_rw;
        ZcBridgeConsCtrl *cctrl = (ZcBridgeConsCtrl *)(void *)ch->cons_rw;
        zc_bridge_u64_init(&pctrl->prod_head, 0u);
        pctrl->magic = ZC_BRIDGE_CTRL_MAGIC;
        pctrl->version = (uint32_t)ch->expected_schema;
        pctrl->mode = ch->mode;
        pctrl->slot_count = ch->slot_count;
        pctrl->slot_stride = ch->slot_stride;
        pctrl->max_payload = ch->max_payload;
        pctrl->data_offset = ch->data_offset;
        pctrl->reserved = 0u;

        zc_bridge_u64_init(&cctrl->cons_tail, 0u);
        cctrl->rejected_frames = 0u;
        cctrl->accepted_frames = 0u;
        zc_bridge_fence_rel();
    }

    return ZC_BRIDGE_OK;
}

/*
 * Optional post-fork() hardware MMU lockdown on POSIX platforms (especially macOS/BSD
 * or ZC_BRIDGE_DISABLE_MEMFD where anon MAP_SHARED starts as a single RW view):
 *   - Producer process calls zc_bridge_lockdown_producer_view(ch) -> Consumer page becomes PROT_READ.
 *   - Consumer process calls zc_bridge_lockdown_consumer_view(ch) -> Producer page becomes PROT_READ.
 */
static inline int32_t zc_bridge_lockdown_producer_view(ZcBridgeChannel *ch) {
    if (ch == NULL || ch->cons_ro == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
#if defined(_WIN32)
    if (ch->cons_rw != NULL && ch->cons_rw != ch->cons_ro) {
        (void)UnmapViewOfFile((LPCVOID)ch->cons_rw);
    }
    ch->cons_rw = NULL;
    ch->mmu_split_active = true;
    return ZC_BRIDGE_OK;
#else
    if (ch->cons_ro != ch->cons_rw) {
        /* Distinct memfd mappings already have cons_ro mapped PROT_READ.
         * Unmap cons_rw so this producer process retains zero write capability. */
        if (ch->cons_rw != NULL) {
            (void)munmap((void *)ch->cons_rw, ch->cons_bytes);
            ch->cons_rw = NULL;
        }
        ch->mmu_split_active = true;
        return ZC_BRIDGE_OK;
    }
    if (mprotect((void *)(uintptr_t)ch->cons_ro, ch->cons_bytes, PROT_READ) != 0) {
        return ZC_BRIDGE_ERR_SYS;
    }
    ch->cons_rw = NULL;
    ch->mmu_split_active = true;
    return ZC_BRIDGE_OK;
#endif
}

static inline int32_t zc_bridge_lockdown_consumer_view(ZcBridgeChannel *ch) {
    if (ch == NULL || ch->prod_ro == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
#if defined(_WIN32)
    if (ch->prod_rw != NULL && ch->prod_rw != ch->prod_ro) {
        (void)UnmapViewOfFile((LPCVOID)ch->prod_rw);
    }
    ch->prod_rw = NULL;
    ch->mmu_split_active = true;
    return ZC_BRIDGE_OK;
#else
    if (ch->prod_ro != ch->prod_rw) {
        if (ch->prod_rw != NULL) {
            (void)munmap((void *)ch->prod_rw, ch->prod_bytes);
            ch->prod_rw = NULL;
        }
        ch->mmu_split_active = true;
        return ZC_BRIDGE_OK;
    }
    if (mprotect((void *)(uintptr_t)ch->prod_ro, ch->prod_bytes, PROT_READ) != 0) {
        return ZC_BRIDGE_ERR_SYS;
    }
    ch->prod_rw = NULL;
    ch->mmu_split_active = true;
    return ZC_BRIDGE_OK;
#endif
}

/* =========================================================================
 * 5. Producer Send & Consumer Receive (Trusted Zero-Copy & Untrusted Anti-TOCTOU)
 * ========================================================================= */

static inline int32_t zc_bridge_send(
    ZcBridgeChannel *ch,
    uint32_t msg_type,
    uint16_t flags,
    const uint8_t *payload,
    uint32_t payload_len
) {
    if (ch == NULL || ch->prod_rw == NULL || ch->cons_ro == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (payload_len > ch->max_payload) {
        return ZC_BRIDGE_ERR_TOO_LARGE;
    }
    if (payload_len > 0u && payload == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }

    uint64_t head = ch->local_prod_head;
    if ((head - ch->cached_cons_tail) >= (uint64_t)ch->slot_count) {
        const ZcBridgeConsCtrl *cctrl = (const ZcBridgeConsCtrl *)(const void *)ch->cons_ro;
        ch->cached_cons_tail = zc_bridge_u64_load_acq(&cctrl->cons_tail);
        if ((head - ch->cached_cons_tail) >= (uint64_t)ch->slot_count) {
            return ZC_BRIDGE_ERR_FULL;
        }
    }

    uint32_t slot_idx = (uint32_t)(head & (uint64_t)ch->slot_mask);
    uint8_t *slot_ptr =
        ch->prod_rw + (size_t)ch->data_offset + (size_t)slot_idx * (size_t)ch->slot_stride;

    uint16_t eff_flags = flags;
    if (ch->mode == (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED) {
        eff_flags = (uint16_t)(eff_flags | ZC_BRIDGE_FLAG_FNV1A_TAG);
    }

    ZcBridgeMsgHdr hdr;
    hdr.magic = ZC_BRIDGE_HDR_MAGIC;
    hdr.schema_version = ch->expected_schema;
    hdr.flags = eff_flags;
    hdr.msg_type = msg_type;
    hdr.payload_len = payload_len;
    hdr.seq = ch->next_seq++;
    if ((eff_flags & ZC_BRIDGE_FLAG_FNV1A_TAG) != 0u) {
        hdr.payload_tag = zc_bridge_compute_tag(&hdr, payload, payload_len);
    } else {
        hdr.payload_tag = 0u;
    }

    memcpy(slot_ptr, &hdr, sizeof(ZcBridgeMsgHdr));
    if (payload_len > 0u) {
        memcpy(slot_ptr + sizeof(ZcBridgeMsgHdr), payload, (size_t)payload_len);
    }

    ch->local_prod_head = head + 1u;
    {
        ZcBridgeProdCtrl *pctrl = (ZcBridgeProdCtrl *)(void *)ch->prod_rw;
        zc_bridge_u64_store_rel(&pctrl->prod_head, head + 1u);
    }
    return ZC_BRIDGE_OK;
}

/*
 * Mode 1: Split-Page Zero-Copy Trusted Receive.
 * Returns a direct read-only pointer into `prod_ro` (0 payload copies).
 * Caller MUST call `zc_bridge_recv_trusted_release(ch)` after consuming payload.
 */
static inline int32_t zc_bridge_recv_trusted(
    ZcBridgeChannel *ch,
    const uint8_t **out_payload_ptr,
    ZcBridgeMsgHdr *out_hdr
) {
    if (ch == NULL || ch->prod_ro == NULL || ch->cons_rw == NULL ||
        out_payload_ptr == NULL || out_hdr == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (ch->trusted_view_held) {
        return ZC_BRIDGE_ERR_ARG;
    }

    uint64_t tail = ch->local_cons_tail;
    if (tail == ch->cached_prod_head) {
        const ZcBridgeProdCtrl *pctrl = (const ZcBridgeProdCtrl *)(const void *)ch->prod_ro;
        uint64_t raw_head = zc_bridge_u64_load_acq(&pctrl->prod_head);
        uint64_t diff = raw_head - tail;
        if (diff == 0u) {
            return ZC_BRIDGE_ERR_EMPTY;
        }
        uint64_t avail = (diff > (uint64_t)ch->slot_count) ? (uint64_t)ch->slot_count : diff;
        ch->cached_prod_head = tail + avail;
    }

    uint32_t slot_idx = (uint32_t)(tail & (uint64_t)ch->slot_mask);
    const uint8_t *slot_ptr =
        ch->prod_ro + (size_t)ch->data_offset + (size_t)slot_idx * (size_t)ch->slot_stride;

    ZcBridgeMsgHdr hdr;
    memcpy(&hdr, slot_ptr, sizeof(ZcBridgeMsgHdr));
    if (hdr.magic != ZC_BRIDGE_HDR_MAGIC) {
        return ZC_BRIDGE_ERR_MAGIC;
    }
    if (hdr.schema_version != ch->expected_schema) {
        return ZC_BRIDGE_ERR_SCHEMA;
    }
    if (hdr.payload_len > ch->max_payload) {
        return ZC_BRIDGE_ERR_LEN;
    }

    *out_hdr = hdr;
    *out_payload_ptr = slot_ptr + sizeof(ZcBridgeMsgHdr);
    ch->trusted_view_held = true;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_recv_trusted_release(ZcBridgeChannel *ch) {
    if (ch == NULL || ch->cons_rw == NULL || !ch->trusted_view_held) {
        return ZC_BRIDGE_ERR_ARG;
    }
    ZcBridgeConsCtrl *cctrl = (ZcBridgeConsCtrl *)(void *)ch->cons_rw;
    uint64_t next_tail = ch->local_cons_tail + 1u;
    ch->local_cons_tail = next_tail;
    ch->trusted_view_held = false;
    cctrl->accepted_frames += 1u;
    zc_bridge_u64_store_rel(&cctrl->cons_tail, next_tail);
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_recv_trusted_copy(
    ZcBridgeChannel *ch,
    uint8_t *dst_buf,
    uint32_t dst_cap,
    ZcBridgeMsgHdr *out_hdr
) {
    const uint8_t *view = NULL;
    int32_t rc = zc_bridge_recv_trusted(ch, &view, out_hdr);
    if (rc != ZC_BRIDGE_OK) {
        return rc;
    }
    if (out_hdr->payload_len > dst_cap) {
        ch->trusted_view_held = false;
        return ZC_BRIDGE_ERR_TOO_LARGE;
    }
    if (out_hdr->payload_len > 0u) {
        if (dst_buf == NULL) {
            ch->trusted_view_held = false;
            return ZC_BRIDGE_ERR_ARG;
        }
        memcpy(dst_buf, view, (size_t)out_hdr->payload_len);
    }
    return zc_bridge_recv_trusted_release(ch);
}

/*
 * Mode 2: Anti-TOCTOU Hardened Untrusted Receive.
 *   1. Loads untrusted `prod_head` with acquire semantics and locally clamps
 *      `avail = min(raw_head - cons_tail, slot_count)` in registers.
 *   2. Computes `slot_idx = cons_tail & (slot_count - 1)` — guaranteed `< slot_count`.
 *   3. Copies 32B header ONCE via volatile read-once into private stack buffer.
 *   4. Sanitizes magic, schema_version, and `payload_len <= max_payload` on private copy
 *      BEFORE touching any payload bytes.
 *   5. Copies `safe_len` payload bytes ONCE via volatile read-once into caller's
 *      private non-shared `private_buf`.
 *   6. Validates 64-bit FNV-1a integrity tag strictly on `(priv_hdr, private_buf)`.
 *      On mismatch, zeroes `private_buf` and rejects with `ZC_BRIDGE_ERR_TAG`.
 */
static inline int32_t zc_bridge_recv_untrusted(
    ZcBridgeChannel *ch,
    uint8_t *private_buf,
    uint32_t private_cap,
    ZcBridgeMsgHdr *out_hdr
) {
    if (ch == NULL || ch->prod_ro == NULL || ch->cons_rw == NULL || out_hdr == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (private_cap > 0u && private_buf == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }

    uint64_t tail = ch->local_cons_tail;
    {
        const ZcBridgeProdCtrl *pctrl = (const ZcBridgeProdCtrl *)(const void *)ch->prod_ro;
        uint64_t raw_head = zc_bridge_u64_load_acq(&pctrl->prod_head);
        uint64_t diff = raw_head - tail;
        if (diff == 0u) {
            return ZC_BRIDGE_ERR_EMPTY;
        }
        uint64_t avail = (diff > (uint64_t)ch->slot_count) ? (uint64_t)ch->slot_count : diff;
        ch->cached_prod_head = tail + avail;
    }

    uint32_t slot_idx = (uint32_t)(tail & (uint64_t)ch->slot_mask);
    const uint8_t *slot_ptr =
        ch->prod_ro + (size_t)ch->data_offset + (size_t)slot_idx * (size_t)ch->slot_stride;

    ZcBridgeConsCtrl *cctrl = (ZcBridgeConsCtrl *)(void *)ch->cons_rw;

    /* Read-once copy of 32-byte header into private stack memory. */
    uint8_t priv_hdr_raw[32];
    zc_bridge_read_once_bytes(priv_hdr_raw, slot_ptr, sizeof(priv_hdr_raw));

    ZcBridgeMsgHdr priv_hdr;
    memcpy(&priv_hdr, priv_hdr_raw, sizeof(ZcBridgeMsgHdr));

    /* Validate header fields strictly on private copy BEFORE reading payload. */
    if (priv_hdr.magic != ZC_BRIDGE_HDR_MAGIC) {
        ch->local_cons_tail = tail + 1u;
        cctrl->rejected_frames += 1u;
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_MAGIC;
    }
    if (priv_hdr.schema_version != ch->expected_schema) {
        ch->local_cons_tail = tail + 1u;
        cctrl->rejected_frames += 1u;
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_SCHEMA;
    }
    if (priv_hdr.payload_len > ch->max_payload) {
        ch->local_cons_tail = tail + 1u;
        cctrl->rejected_frames += 1u;
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_LEN;
    }
    if (priv_hdr.payload_len > private_cap) {
        return ZC_BRIDGE_ERR_TOO_LARGE;
    }

    uint32_t safe_len = priv_hdr.payload_len;
    if (safe_len > 0u) {
        zc_bridge_read_once_bytes(private_buf, slot_ptr + sizeof(ZcBridgeMsgHdr), (size_t)safe_len);
    }

    /* Compute & verify 64-bit FNV-1a integrity tag strictly on private copy. */
    uint64_t expected_tag = zc_bridge_compute_tag(&priv_hdr, private_buf, safe_len);
    if (expected_tag != priv_hdr.payload_tag) {
        if (safe_len > 0u) {
            memset(private_buf, 0, (size_t)safe_len);
        }
        ch->local_cons_tail = tail + 1u;
        cctrl->rejected_frames += 1u;
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_TAG;
    }

    ch->local_cons_tail = tail + 1u;
    cctrl->accepted_frames += 1u;
    zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
    *out_hdr = priv_hdr;
    return ZC_BRIDGE_OK;
}

static inline uint64_t zc_bridge_channel_accepted_count(const ZcBridgeChannel *ch) {
    if (ch == NULL || ch->cons_ro == NULL) {
        return 0u;
    }
    const ZcBridgeConsCtrl *cctrl = (const ZcBridgeConsCtrl *)(const void *)ch->cons_ro;
    return cctrl->accepted_frames;
}

static inline uint64_t zc_bridge_channel_rejected_count(const ZcBridgeChannel *ch) {
    if (ch == NULL || ch->cons_ro == NULL) {
        return 0u;
    }
    const ZcBridgeConsCtrl *cctrl = (const ZcBridgeConsCtrl *)(const void *)ch->cons_ro;
    return cctrl->rejected_frames;
}

/* =========================================================================
 * 6. Zero-Copy Sealed memfd Large-Payload Transfer (Linux)
 * ========================================================================= */

static inline int32_t zc_bridge_seal_payload_fd(
    const uint8_t *payload,
    size_t payload_len,
    int32_t *out_fd
) {
    if (out_fd == NULL) {
        return -EINVAL;
    }
    *out_fd = -1;
    if (payload_len > 0u && payload == NULL) {
        return -EINVAL;
    }

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    {
        long raw_fd = syscall(SYS_memfd_create,
                              "zc_bridge",
                              (unsigned int)(MFD_CLOEXEC | MFD_ALLOW_SEALING));
        if (raw_fd < 0) {
            int err = errno;
            return (err > 0) ? -err : -ENOSYS;
        }
        int fd = (int)raw_fd;

        size_t written = 0u;
        while (written < payload_len) {
            ssize_t n = write(fd, payload + written, payload_len - written);
            if (n < 0) {
                if (errno == EINTR) {
                    continue;
                }
                int err = errno;
                (void)close(fd);
                return (err > 0) ? -err : -EIO;
            }
            if (n == 0) {
                (void)close(fd);
                return -EIO;
            }
            written += (size_t)n;
        }

        const int req_seals = F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL;
        if (fcntl(fd, F_ADD_SEALS, req_seals) != 0) {
            int err = errno;
            (void)close(fd);
            return (err > 0) ? -err : -EPERM;
        }

        int got = fcntl(fd, F_GET_SEALS);
        if (got < 0 || (got & req_seals) != req_seals) {
            (void)close(fd);
            return -EPERM;
        }

        *out_fd = (int32_t)fd;
        return ZC_BRIDGE_OK;
    }
#else
    (void)payload;
    (void)payload_len;
    return -ENOSYS;
#endif
}

static inline int32_t zc_bridge_verify_sealed_fd(
    int32_t fd,
    size_t expected_len,
    const uint8_t **out_ro_ptr,
    size_t *out_mapped_len
) {
    if (out_ro_ptr == NULL || out_mapped_len == NULL) {
        return -EINVAL;
    }
    *out_ro_ptr = NULL;
    *out_mapped_len = 0u;

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    if (fd < 0) {
        return -EINVAL;
    }
    {
        const int req_seals = F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL;
        int got = fcntl((int)fd, F_GET_SEALS);
        if (got < 0) {
            return ZC_BRIDGE_ERR_UNSEALED;
        }
        if ((got & req_seals) != req_seals) {
            return ZC_BRIDGE_ERR_UNSEALED;
        }

        struct stat st;
        if (fstat((int)fd, &st) != 0) {
            int err = errno;
            return (err > 0) ? -err : -EIO;
        }
        if (st.st_size < 0 || (size_t)st.st_size < expected_len) {
            return ZC_BRIDGE_ERR_LEN;
        }

        size_t fsize = (size_t)st.st_size;
        if (fsize == 0u) {
            *out_ro_ptr = NULL;
            *out_mapped_len = 0u;
            return ZC_BRIDGE_OK;
        }

        void *ro = mmap(NULL, fsize, PROT_READ, MAP_SHARED, (int)fd, 0);
        if (ro == MAP_FAILED) {
            int err = errno;
            return (err > 0) ? -err : -ENOMEM;
        }
        *out_ro_ptr = (const uint8_t *)ro;
        *out_mapped_len = fsize;
        return ZC_BRIDGE_OK;
    }
#else
    (void)fd;
    (void)expected_len;
    return -ENOSYS;
#endif
}

static inline int32_t zc_bridge_unmap_sealed_fd(
    const uint8_t *ro_ptr,
    size_t mapped_len
) {
#if defined(_WIN32)
    (void)ro_ptr;
    (void)mapped_len;
    return -ENOSYS;
#else
    if (ro_ptr == NULL || mapped_len == 0u) {
        return ZC_BRIDGE_OK;
    }
    if (munmap((void *)(uintptr_t)ro_ptr, mapped_len) != 0) {
        int err = errno;
        return (err > 0) ? -err : -EIO;
    }
    return ZC_BRIDGE_OK;
#endif
}

#endif /* ZCVID_BRIDGE_SHM_H */
