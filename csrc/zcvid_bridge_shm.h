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

#include "zcvid_crypto.h"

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
#  include <sys/socket.h>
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
#    ifndef MFD_NOEXEC_SEAL
#      define MFD_NOEXEC_SEAL 0x0008U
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
#    ifndef F_SEAL_FUTURE_WRITE
#      define F_SEAL_FUTURE_WRITE 0x0010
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
    /* Never issue InterlockedCompareExchange64 (write-RMW) on FILE_MAP_READ views. */
    return *(const volatile uint64_t *)(const void *)&a->v;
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
    /* Never issue InterlockedCompareExchange64 (write-RMW) on FILE_MAP_READ views. */
    uint64_t res = *(const volatile uint64_t *)(const void *)&a->v;
    MemoryBarrier();
    return res;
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
#define ZC_BRIDGE_FLAG_POLYMAC_TAG   4u /* (1u << 2): LEGACY internal Dual-RNS PolyMAC fingerprint */
#define ZC_BRIDGE_FLAG_HALT_AEAD     8u /* (1u << 3): ZC-HALT Tower-Field + ChaCha20 OTP AEAD tag */

#define ZC_BRIDGE_FNV1A_OFFSET       0xCBF29CE484222325ULL
#define ZC_BRIDGE_FNV1A_PRIME        0x00000100000001B3ULL

/* Dual-RNS 31-bit prime moduli (BabyBear & KoalaBear): (P-1)^2 + 2048*(P-1) + (2^32-1)*P < 2^64 */
#define ZC_BRIDGE_PMAC_P1            2013265921u /* BabyBear: 15 * 2^27 + 1 */
#define ZC_BRIDGE_PMAC_P2            2130706433u /* KoalaBear: 127 * 2^24 + 1 */
/* 2-adic Hensel odd inverses (-P^{-1} mod 2^32) & R mod P, R^2 mod P (R = 2^32) for Zero-DIV REDC */
#define ZC_BRIDGE_PMAC_P1_NEG_INV    0x77FFFFFFu /* (P1 * 0x77FFFFFF) mod 2^32 == 2^32 - 1 */
#define ZC_BRIDGE_PMAC_P2_NEG_INV    0x7EFFFFFFu /* (P2 * 0x7EFFFFFF) mod 2^32 == 2^32 - 1 */
#define ZC_BRIDGE_PMAC_P1_R          268435454u  /* 2^32 mod P1 */
#define ZC_BRIDGE_PMAC_P2_R          33554430u   /* 2^32 mod P2 */
#define ZC_BRIDGE_PMAC_P1_R2         1172168163u /* 2^64 mod P1 */
#define ZC_BRIDGE_PMAC_P2_R2         402124772u  /* 2^64 mod P2 */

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
#define ZC_BRIDGE_ERR_REPLAY         (-11)
#define ZC_BRIDGE_ERR_AUTH           (-12)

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

typedef enum ZcBridgeRole {
    ZC_BRIDGE_ROLE_PRODUCER = 1,
    ZC_BRIDGE_ROLE_CONSUMER = 2
} ZcBridgeRole;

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
    zc_bridge_au64 rejected_frames;
    zc_bridge_au64 accepted_frames;
} ZcBridgeConsCtrl;

static inline void zc_bridge_u64_add_rel(zc_bridge_au64 *a, uint64_t delta) {
    uint64_t cur = zc_bridge_u64_load_rlx(a);
    zc_bridge_u64_store_rel(a, cur + delta);
}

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

static inline bool zc_bridge_ct_eq_u64(uint64_t a, uint64_t b) {
    uint64_t diff = a ^ b;
    uint64_t nz = (diff | (0ULL - diff)) >> 63;
    return (nz ^ 1ULL) != 0ULL;
}

static inline void zc_bridge_secure_zero(void *ptr, size_t len) {
    if (ptr == NULL || len == 0u) {
        return;
    }
    volatile uint8_t *vp = (volatile uint8_t *)ptr;
    size_t i;
    for (i = 0u; i < len; ++i) {
        vp[i] = 0u;
    }
}

static inline void zc_bridge_encode_hdr_prefix(
    const ZcBridgeMsgHdr *hdr,
    uint32_t payload_len,
    uint8_t prefix[24]
) {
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
    zc_bridge_encode_hdr_prefix(hdr, payload_len, prefix);
    h = zc_bridge_fnv1a_update(h, prefix, sizeof(prefix));
    if (payload != NULL && payload_len > 0u) {
        h = zc_bridge_fnv1a_update(h, payload, (size_t)payload_len);
    }
    return h;
}

static inline void zc_bridge_polymac_derive_keys(
    uint64_t raw_key1,
    uint64_t raw_key2,
    uint32_t *out_k1,
    uint32_t *out_k2,
    uint32_t *out_nonce1,
    uint32_t *out_nonce2
) {
    *out_k1 = (uint32_t)((raw_key1 % (uint64_t)(ZC_BRIDGE_PMAC_P1 - 2u)) + 2u);
    *out_k2 = (uint32_t)((raw_key2 % (uint64_t)(ZC_BRIDGE_PMAC_P2 - 2u)) + 2u);
    *out_nonce1 = (uint32_t)(((raw_key1 ^ 0x9E3779B97F4A7C15ULL) %
                              (uint64_t)(ZC_BRIDGE_PMAC_P1 - 1u)) + 1u);
    *out_nonce2 = (uint32_t)(((raw_key2 ^ 0xBF58476D1CE4E5B9ULL) %
                              (uint64_t)(ZC_BRIDGE_PMAC_P2 - 1u)) + 1u);
}

typedef struct ZcBridgePolyMacKey {
    uint32_t k1_pow[8];       /* k1^1 .. k1^8 mod P1 */
    uint32_t k2_pow[8];       /* k2^1 .. k2^8 mod P2 */
    uint32_t k1_mont_pow[9];  /* (k1^0 * R) .. (k1^8 * R) mod P1 (zero-conversion REDC!) */
    uint32_t k2_mont_pow[9];  /* (k2^0 * R) .. (k2^8 * R) mod P2 (zero-conversion REDC!) */
    uint32_t nonce1;
    uint32_t nonce2;
} ZcBridgePolyMacKey;

/* Zero-DIV 2-adic Montgomery reduction (R = 2^32) for BabyBear & KoalaBear.
 * Precondition: x < 2^31 * P (guaranteed: max 8B Horner sum < (P + 2048) * P < 2^31 * P,
 * and x + (2^32 - 1) * P < 1.37e19 < UINT64_MAX; zero __int128, zero hardware / or %). */
static inline uint32_t zc_bridge_mont_redc_p1(uint64_t x) {
    uint32_t q = (uint32_t)x * ZC_BRIDGE_PMAC_P1_NEG_INV;
    uint32_t t = (uint32_t)((x + (uint64_t)q * (uint64_t)ZC_BRIDGE_PMAC_P1) >> 32u);
    return (t >= ZC_BRIDGE_PMAC_P1) ? (t - ZC_BRIDGE_PMAC_P1) : t;
}

static inline uint32_t zc_bridge_mont_redc_p2(uint64_t x) {
    uint32_t q = (uint32_t)x * ZC_BRIDGE_PMAC_P2_NEG_INV;
    uint32_t t = (uint32_t)((x + (uint64_t)q * (uint64_t)ZC_BRIDGE_PMAC_P2) >> 32u);
    return (t >= ZC_BRIDGE_PMAC_P2) ? (t - ZC_BRIDGE_PMAC_P2) : t;
}

static inline void zc_bridge_polymac_prepare_from_derived(
    uint32_t k1,
    uint32_t k2,
    uint32_t nonce1,
    uint32_t nonce2,
    ZcBridgePolyMacKey *out
) {
    out->nonce1 = nonce1;
    out->nonce2 = nonce2;
    out->k1_mont_pow[0] = ZC_BRIDGE_PMAC_P1_R;
    out->k2_mont_pow[0] = ZC_BRIDGE_PMAC_P2_R;
    uint32_t m1 = zc_bridge_mont_redc_p1((uint64_t)k1 * (uint64_t)ZC_BRIDGE_PMAC_P1_R2);
    uint32_t m2 = zc_bridge_mont_redc_p2((uint64_t)k2 * (uint64_t)ZC_BRIDGE_PMAC_P2_R2);
    out->k1_mont_pow[1] = m1;
    out->k2_mont_pow[1] = m2;
    out->k1_pow[0] = k1;
    out->k2_pow[0] = k2;
    uint32_t cur1 = m1;
    uint32_t cur2 = m2;
    uint32_t i;
    for (i = 2u; i <= 8u; ++i) {
        cur1 = zc_bridge_mont_redc_p1((uint64_t)cur1 * (uint64_t)m1);
        cur2 = zc_bridge_mont_redc_p2((uint64_t)cur2 * (uint64_t)m2);
        out->k1_mont_pow[i] = cur1;
        out->k2_mont_pow[i] = cur2;
        out->k1_pow[i - 1u] = zc_bridge_mont_redc_p1((uint64_t)cur1);
        out->k2_pow[i - 1u] = zc_bridge_mont_redc_p2((uint64_t)cur2);
    }
}

static inline void zc_bridge_polymac_prepare_key(
    uint64_t raw_key1,
    uint64_t raw_key2,
    ZcBridgePolyMacKey *out
) {
    uint32_t k1 = 0u;
    uint32_t k2 = 0u;
    uint32_t nonce1 = 0u;
    uint32_t nonce2 = 0u;
    zc_bridge_polymac_derive_keys(raw_key1, raw_key2, &k1, &k2, &nonce1, &nonce2);
    zc_bridge_polymac_prepare_from_derived(k1, k2, nonce1, nonce2, out);
}

/*
 * Zero-DIV 2-adic Montgomery PolyMAC Update (8-Byte Horner Blocked):
 * Because `k_mont_pow[j] = (k^j * R) mod P`, every 8-byte step computes:
 *   REDC(h * (k^8 * R) + sum_{j=0..7} (b_j + 1) * (k^{7-j} * R))
 *   == (h * k^8 + sum_{j=0..7} (b_j + 1) * k^{7-j}) mod P
 * directly in canonical [0, P-1] form with ZERO entry/exit conversions and ZERO / or %.
 */
static inline void zc_bridge_polymac_update_prepared(
    const uint8_t *data,
    size_t len,
    const ZcBridgePolyMacKey *pmk,
    uint32_t *io_h1,
    uint32_t *io_h2
) {
    uint64_t h1 = (uint64_t)(*io_h1);
    uint64_t h2 = (uint64_t)(*io_h2);
    const uint32_t *m1 = pmk->k1_mont_pow;
    const uint32_t *m2 = pmk->k2_mont_pow;
    size_t i = 0u;
    while (i + 8u <= len) {
        uint64_t x0 = (uint64_t)data[i + 0u] + 1ULL;
        uint64_t x1 = (uint64_t)data[i + 1u] + 1ULL;
        uint64_t x2 = (uint64_t)data[i + 2u] + 1ULL;
        uint64_t x3 = (uint64_t)data[i + 3u] + 1ULL;
        uint64_t x4 = (uint64_t)data[i + 4u] + 1ULL;
        uint64_t x5 = (uint64_t)data[i + 5u] + 1ULL;
        uint64_t x6 = (uint64_t)data[i + 6u] + 1ULL;
        uint64_t x7 = (uint64_t)data[i + 7u] + 1ULL;
        uint64_t t1 = x0 * (uint64_t)m1[7] + x1 * (uint64_t)m1[6] +
                      x2 * (uint64_t)m1[5] + x3 * (uint64_t)m1[4] +
                      x4 * (uint64_t)m1[3] + x5 * (uint64_t)m1[2] +
                      x6 * (uint64_t)m1[1] + x7 * (uint64_t)m1[0];
        uint64_t t2 = x0 * (uint64_t)m2[7] + x1 * (uint64_t)m2[6] +
                      x2 * (uint64_t)m2[5] + x3 * (uint64_t)m2[4] +
                      x4 * (uint64_t)m2[3] + x5 * (uint64_t)m2[2] +
                      x6 * (uint64_t)m2[1] + x7 * (uint64_t)m2[0];
        h1 = (uint64_t)zc_bridge_mont_redc_p1(h1 * (uint64_t)m1[8] + t1);
        h2 = (uint64_t)zc_bridge_mont_redc_p2(h2 * (uint64_t)m2[8] + t2);
        i += 8u;
    }
    while (i < len) {
        uint64_t b1 = (uint64_t)data[i] + 1ULL;
        h1 = (uint64_t)zc_bridge_mont_redc_p1(h1 * (uint64_t)m1[1] + b1 * (uint64_t)m1[0]);
        h2 = (uint64_t)zc_bridge_mont_redc_p2(h2 * (uint64_t)m2[1] + b1 * (uint64_t)m2[0]);
        ++i;
    }
    *io_h1 = (uint32_t)h1;
    *io_h2 = (uint32_t)h2;
}

static inline void zc_bridge_polymac_update_bytes(
    const uint8_t *data,
    size_t len,
    uint32_t k1,
    uint32_t k2,
    uint32_t *io_h1,
    uint32_t *io_h2
) {
    uint64_t h1 = (uint64_t)(*io_h1);
    uint64_t h2 = (uint64_t)(*io_h2);
    const uint64_t mk1 = (uint64_t)k1;
    const uint64_t mk2 = (uint64_t)k2;
    size_t i;
    for (i = 0u; i < len; ++i) {
        uint64_t b1 = (uint64_t)data[i] + 1ULL;
        h1 = (h1 * mk1 + b1) % (uint64_t)ZC_BRIDGE_PMAC_P1;
        h2 = (h2 * mk2 + b1) % (uint64_t)ZC_BRIDGE_PMAC_P2;
    }
    *io_h1 = (uint32_t)h1;
    *io_h2 = (uint32_t)h2;
}

static inline uint64_t zc_bridge_compute_polymac_prepared(
    const ZcBridgeMsgHdr *hdr,
    const uint8_t *payload,
    uint32_t payload_len,
    const ZcBridgePolyMacKey *pmk
) {
    uint8_t prefix[24];
    uint32_t h1;
    uint32_t h2;
    if (hdr == NULL || pmk == NULL) {
        return 0u;
    }
    h1 = pmk->nonce1;
    h2 = pmk->nonce2;
    zc_bridge_encode_hdr_prefix(hdr, payload_len, prefix);
    zc_bridge_polymac_update_prepared(prefix, sizeof(prefix), pmk, &h1, &h2);
    if (payload != NULL && payload_len > 0u) {
        zc_bridge_polymac_update_prepared(payload, (size_t)payload_len, pmk, &h1, &h2);
    }
    return (((uint64_t)h1) << 31) | ((uint64_t)h2);
}

/*
 * LEGACY / INTERNAL ALGEBRAIC FINGERPRINT ONLY:
 * Dual-RNS PolyMAC without per-frame OTP masking is kept strictly for backward
 * compatibility with existing vector tests (0x281777f12acfe74e). For adversarial
 * untrusted IPC, ALWAYS use ZC-HALT (`zc_bridge_channel_set_halt_key` /
 * `ZC_BRIDGE_FLAG_HALT_AEAD`) which adds a fresh per-frame ChaCha20 OTP mask.
 */
static inline uint64_t zc_bridge_compute_polymac(
    const ZcBridgeMsgHdr *hdr,
    const uint8_t *payload,
    uint32_t payload_len,
    uint64_t raw_key1,
    uint64_t raw_key2
) {
    ZcBridgePolyMacKey pmk;
    if (hdr == NULL) {
        return 0u;
    }
    zc_bridge_polymac_prepare_key(raw_key1, raw_key2, &pmk);
    return zc_bridge_compute_polymac_prepared(hdr, payload, payload_len, &pmk);
}

/* Canonical 27-element U_8 Sperner, 3-sunflower-free 8-bit capability codebook
 * (matches csrc/zcvid_quorum_spectral.h ZC_CODEBOOK_U8_MASKS). */
static inline bool zc_bridge_u8_cap_valid(uint8_t cap_domain) {
    static const uint8_t u8_masks[27] = {
         31u,  47u,  55u,  59u,  61u,  62u,  77u,  78u,  83u,
         85u,  90u,  99u, 102u, 105u, 116u, 120u, 135u, 139u,
        150u, 153u, 156u, 165u, 170u, 172u, 177u, 178u, 192u
    };
    uint8_t hit = 0u;
    uint32_t i;
    for (i = 0u; i < 27u; ++i) {
        uint8_t eq = (uint8_t)(u8_masks[i] ^ cap_domain);
        uint32_t z = (((uint32_t)eq - 1u) >> 31u) & 1u;
        hit = (uint8_t)(hit | (uint8_t)z);
    }
    return hit != 0u;
}

static inline void zc_bridge_make_halt_nonce(
    uint8_t u8_cap_domain,
    uint16_t schema_version,
    uint64_t seq,
    uint8_t out_nonce12[12]
) {
    out_nonce12[0] = (uint8_t)'Z';
    out_nonce12[1] = (uint8_t)'C';
    out_nonce12[2] = (uint8_t)'B';
    out_nonce12[3] = (uint8_t)'H';
    out_nonce12[4] = u8_cap_domain;
    out_nonce12[5] = (uint8_t)(schema_version & 0xFFu);
    out_nonce12[6] = (uint8_t)((schema_version >> 8u) & 0xFFu);
    out_nonce12[7] = 0u;
    zc_crypto_store_le32(out_nonce12 + 8u, (uint32_t)(seq >> 32u));
}

/* Compute full 128-bit ZC-HALT cryptographic MAC tag (Tower-Field F_{2^128} +
 * fresh per-frame ChaCha20 OTP S_{seq} bound to U_8 Sperner capability domain). */
static inline int32_t zc_bridge_compute_halt_tag128(
    const ZcBridgeMsgHdr *hdr,
    const uint8_t *payload,
    uint32_t payload_len,
    const uint8_t key32[32],
    uint8_t u8_cap_domain,
    uint8_t out_tag16[16]
) {
    uint8_t prefix[24];
    uint8_t nonce12[12];
    if (hdr == NULL || key32 == NULL || out_tag16 == NULL || !zc_bridge_u8_cap_valid(u8_cap_domain)) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (payload_len > 0u && payload == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    zc_bridge_encode_hdr_prefix(hdr, payload_len, prefix);
    zc_bridge_make_halt_nonce(u8_cap_domain, hdr->schema_version, hdr->seq, nonce12);
    if (zc_halt_mac(key32, nonce12, (uint32_t)(hdr->seq & 0xFFFFFFFFULL),
                    prefix, sizeof(prefix), payload, (size_t)payload_len,
                    out_tag16) != ZC_CRYPTO_OK) {
        return ZC_BRIDGE_ERR_AUTH;
    }
    return ZC_BRIDGE_OK;
}

static inline uint64_t zc_bridge_compute_halt_tag64(
    const ZcBridgeMsgHdr *hdr,
    const uint8_t *payload,
    uint32_t payload_len,
    const uint8_t key32[32],
    uint8_t u8_cap_domain
) {
    uint8_t tag16[16];
    uint64_t tag64;
    if (zc_bridge_compute_halt_tag128(hdr, payload, payload_len, key32, u8_cap_domain, tag16) !=
        ZC_BRIDGE_OK) {
        return 0u;
    }
    tag64 = zc_crypto_load_le64(tag16);
    zc_crypto_secure_zero(tag16, sizeof(tag16));
    return tag64;
}

static inline int32_t zc_bridge_hdr_validate_auth(
    const ZcBridgeMsgHdr *hdr,
    uint16_t expected_schema,
    uint32_t max_payload,
    const uint8_t *payload,
    bool auth_enabled,
    uint64_t key1,
    uint64_t key2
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
    if (auth_enabled) {
        if ((hdr->flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) == 0u) {
            return ZC_BRIDGE_ERR_AUTH;
        }
        uint64_t expected_mac = zc_bridge_compute_polymac(
            hdr, payload, hdr->payload_len, key1, key2);
        if (!zc_bridge_ct_eq_u64(expected_mac, hdr->payload_tag)) {
            return ZC_BRIDGE_ERR_AUTH;
        }
    } else if ((hdr->flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) != 0u) {
        return ZC_BRIDGE_ERR_AUTH;
    } else if ((hdr->flags & ZC_BRIDGE_FLAG_FNV1A_TAG) != 0u) {
        uint64_t expected_tag = zc_bridge_compute_tag(hdr, payload, hdr->payload_len);
        if (!zc_bridge_ct_eq_u64(expected_tag, hdr->payload_tag)) {
            return ZC_BRIDGE_ERR_TAG;
        }
    }
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_hdr_validate(
    const ZcBridgeMsgHdr *hdr,
    uint16_t expected_schema,
    uint32_t max_payload,
    const uint8_t *payload
) {
    return zc_bridge_hdr_validate_auth(
        hdr, expected_schema, max_payload, payload, false, 0u, 0u);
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

/*
 * Fused Single-Pass Read-Once + FNV-1a-64:
 * Fetches EVERY byte from shared memory EXACTLY ONCE via `volatile`, stores it
 * into `dst`, and updates the FNV-1a accumulator in registers (eliminating the
 * second memory pass over `dst`).
 */
static inline uint64_t zc_bridge_read_once_and_fnv1a(
    uint8_t *dst,
    const uint8_t *shm_src,
    size_t len,
    uint64_t h
) {
    volatile const uint8_t *vsrc = (volatile const uint8_t *)shm_src;
    size_t i = 0u;
    while (i + 4u <= len) {
        uint8_t b0 = vsrc[i + 0u];
        uint8_t b1 = vsrc[i + 1u];
        uint8_t b2 = vsrc[i + 2u];
        uint8_t b3 = vsrc[i + 3u];
        dst[i + 0u] = b0;
        dst[i + 1u] = b1;
        dst[i + 2u] = b2;
        dst[i + 3u] = b3;
        h = (h ^ (uint64_t)b0) * ZC_BRIDGE_FNV1A_PRIME;
        h = (h ^ (uint64_t)b1) * ZC_BRIDGE_FNV1A_PRIME;
        h = (h ^ (uint64_t)b2) * ZC_BRIDGE_FNV1A_PRIME;
        h = (h ^ (uint64_t)b3) * ZC_BRIDGE_FNV1A_PRIME;
        i += 4u;
    }
    while (i < len) {
        uint8_t b = vsrc[i];
        dst[i] = b;
        h = (h ^ (uint64_t)b) * ZC_BRIDGE_FNV1A_PRIME;
        ++i;
    }
    return h;
}

/*
 * Fused Single-Pass Read-Once + Keyed Dual-RNS PolyMAC (8-Byte Zero-DIV Montgomery):
 * Fetches EVERY byte from shared memory EXACTLY ONCE via `volatile`, stores it
 * into `dst`, and reduces both BabyBear/KoalaBear lanes directly in canonical
 * [0, P-1] form via 2-adic Montgomery REDC (ZERO entry/exit conversions, ZERO / or %,
 * bit-for-bit identical to naive byte-by-byte PolyMAC).
 */
static inline uint64_t zc_bridge_read_once_and_polymac_prepared(
    uint8_t *dst,
    const uint8_t *shm_src,
    size_t len,
    uint32_t init_h1,
    uint32_t init_h2,
    const ZcBridgePolyMacKey *pmk
) {
    volatile const uint8_t *vsrc = (volatile const uint8_t *)shm_src;
    uint64_t h1 = (uint64_t)init_h1;
    uint64_t h2 = (uint64_t)init_h2;
    const uint32_t *m1 = pmk->k1_mont_pow;
    const uint32_t *m2 = pmk->k2_mont_pow;
    size_t i = 0u;
    while (i + 8u <= len) {
        uint8_t b0 = vsrc[i + 0u];
        uint8_t b1 = vsrc[i + 1u];
        uint8_t b2 = vsrc[i + 2u];
        uint8_t b3 = vsrc[i + 3u];
        uint8_t b4 = vsrc[i + 4u];
        uint8_t b5 = vsrc[i + 5u];
        uint8_t b6 = vsrc[i + 6u];
        uint8_t b7 = vsrc[i + 7u];
        dst[i + 0u] = b0;
        dst[i + 1u] = b1;
        dst[i + 2u] = b2;
        dst[i + 3u] = b3;
        dst[i + 4u] = b4;
        dst[i + 5u] = b5;
        dst[i + 6u] = b6;
        dst[i + 7u] = b7;
        uint64_t x0 = (uint64_t)b0 + 1ULL;
        uint64_t x1 = (uint64_t)b1 + 1ULL;
        uint64_t x2 = (uint64_t)b2 + 1ULL;
        uint64_t x3 = (uint64_t)b3 + 1ULL;
        uint64_t x4 = (uint64_t)b4 + 1ULL;
        uint64_t x5 = (uint64_t)b5 + 1ULL;
        uint64_t x6 = (uint64_t)b6 + 1ULL;
        uint64_t x7 = (uint64_t)b7 + 1ULL;
        uint64_t t1 = x0 * (uint64_t)m1[7] + x1 * (uint64_t)m1[6] +
                      x2 * (uint64_t)m1[5] + x3 * (uint64_t)m1[4] +
                      x4 * (uint64_t)m1[3] + x5 * (uint64_t)m1[2] +
                      x6 * (uint64_t)m1[1] + x7 * (uint64_t)m1[0];
        uint64_t t2 = x0 * (uint64_t)m2[7] + x1 * (uint64_t)m2[6] +
                      x2 * (uint64_t)m2[5] + x3 * (uint64_t)m2[4] +
                      x4 * (uint64_t)m2[3] + x5 * (uint64_t)m2[2] +
                      x6 * (uint64_t)m2[1] + x7 * (uint64_t)m2[0];
        h1 = (uint64_t)zc_bridge_mont_redc_p1(h1 * (uint64_t)m1[8] + t1);
        h2 = (uint64_t)zc_bridge_mont_redc_p2(h2 * (uint64_t)m2[8] + t2);
        i += 8u;
    }
    while (i < len) {
        uint8_t b = vsrc[i];
        dst[i] = b;
        uint64_t b1 = (uint64_t)b + 1ULL;
        h1 = (uint64_t)zc_bridge_mont_redc_p1(h1 * (uint64_t)m1[1] + b1 * (uint64_t)m1[0]);
        h2 = (uint64_t)zc_bridge_mont_redc_p2(h2 * (uint64_t)m2[1] + b1 * (uint64_t)m2[0]);
        ++i;
    }
    return (h1 << 31) | h2;
}

static inline uint64_t zc_bridge_read_once_and_polymac(
    uint8_t *dst,
    const uint8_t *shm_src,
    size_t len,
    uint32_t init_h1,
    uint32_t init_h2,
    uint32_t k1,
    uint32_t k2
) {
    ZcBridgePolyMacKey pmk;
    zc_bridge_polymac_prepare_from_derived(k1, k2, init_h1, init_h2, &pmk);
    return zc_bridge_read_once_and_polymac_prepared(dst, shm_src, len, init_h1, init_h2, &pmk);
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
    bool trusted_view_held; /* True between recv_trusted(_batch) and release */
    uint32_t trusted_batch_held; /* Number of held zero-copy trusted frames (0, 1, or batch K) */

    /* Authentication & Anti-Replay state (zero-initialized by zc_bridge_channel_open) */
    bool auth_enabled;
    bool halt_aead_enabled;
    bool anti_replay_enabled;
    uint8_t halt_u8_cap;
    uint8_t halt_key[32];
    uint64_t auth_key1;
    uint64_t auth_key2;
    uint64_t last_accepted_seq;
    ZcBridgePolyMacKey auth_pmk;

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
    zc_bridge_secure_zero(ch, sizeof(*ch));
    ch->prod_fd = -1;
    ch->cons_fd = -1;
}

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
/* Linux 6.3+ MFD_NOEXEC_SEAL helper with graceful EINVAL fallback on older kernels. */
static inline long zc_bridge_memfd_create_hardened(
    const char *name,
    unsigned int base_flags,
    bool *out_noexec_used
) {
    errno = 0;
    long raw_fd = syscall(SYS_memfd_create, name, base_flags | (unsigned int)MFD_NOEXEC_SEAL);
    if (raw_fd >= 0) {
        if (out_noexec_used != NULL) {
            *out_noexec_used = true;
        }
        return raw_fd;
    }
    if (errno == EINVAL) {
        errno = 0;
        raw_fd = syscall(SYS_memfd_create, name, base_flags);
    }
    if (out_noexec_used != NULL) {
        *out_noexec_used = false;
    }
    return raw_fd;
}

static inline int32_t zc_bridge_open_memfd_region(
    const char *name,
    size_t bytes,
    int32_t *out_fd,
    uint8_t **out_rw,
    const uint8_t **out_ro
) {
    long raw_fd = zc_bridge_memfd_create_hardened(name, (unsigned int)MFD_CLOEXEC, NULL);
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
    ch->anti_replay_enabled = (mode == ZC_BRIDGE_MODE_SHM_UNTRUSTED);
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
        zc_bridge_u64_init(&cctrl->rejected_frames, 0u);
        zc_bridge_u64_init(&cctrl->accepted_frames, 0u);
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

static inline int32_t zc_bridge_channel_set_auth_key(
    ZcBridgeChannel *ch,
    uint64_t key1,
    uint64_t key2
) {
    if (ch == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    zc_crypto_secure_zero(ch->halt_key, sizeof(ch->halt_key));
    ch->halt_aead_enabled = false;
    ch->halt_u8_cap = 0u;
    ch->auth_key1 = key1;
    ch->auth_key2 = key2;
    zc_bridge_polymac_prepare_key(key1, key2, &ch->auth_pmk);
    ch->auth_enabled = true;
    return ZC_BRIDGE_OK;
}

/* Enable real ZC-HALT cryptographic authentication (Tower-Field F_{2^128} +
 * per-frame ChaCha20 OTP S_{seq} + U_8 Sperner capability domain + mandatory anti-replay). */
static inline int32_t zc_bridge_channel_set_halt_key(
    ZcBridgeChannel *ch,
    const uint8_t key32[32],
    uint8_t u8_cap_domain
) {
    if (ch == NULL || key32 == NULL || !zc_bridge_u8_cap_valid(u8_cap_domain)) {
        return ZC_BRIDGE_ERR_ARG;
    }
    ch->auth_enabled = false;
    ch->auth_key1 = 0u;
    ch->auth_key2 = 0u;
    zc_crypto_secure_zero(&ch->auth_pmk, sizeof(ch->auth_pmk));
    memcpy(ch->halt_key, key32, 32u);
    ch->halt_u8_cap = u8_cap_domain;
    ch->halt_aead_enabled = true;
    ch->anti_replay_enabled = true;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_channel_set_anti_replay(
    ZcBridgeChannel *ch,
    bool enabled
) {
    if (ch == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    ch->anti_replay_enabled = enabled;
    return ZC_BRIDGE_OK;
}

/* =========================================================================
 * 5. Producer Send & Consumer Receive (Trusted Zero-Copy & Untrusted Anti-TOCTOU)
 * ========================================================================= */

static inline int32_t zc_bridge_send_with_seq(
    ZcBridgeChannel *ch,
    uint64_t seq,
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
    if ((flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) != 0u && !ch->auth_enabled) {
        return ZC_BRIDGE_ERR_AUTH;
    }
    if ((flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u && !ch->halt_aead_enabled) {
        return ZC_BRIDGE_ERR_AUTH;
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
    if (ch->halt_aead_enabled) {
        eff_flags = (uint16_t)((eff_flags & (uint16_t)(~(ZC_BRIDGE_FLAG_FNV1A_TAG |
                                                         ZC_BRIDGE_FLAG_POLYMAC_TAG))) |
                               ZC_BRIDGE_FLAG_HALT_AEAD);
    } else if (ch->auth_enabled) {
        eff_flags = (uint16_t)((eff_flags & (uint16_t)(~ZC_BRIDGE_FLAG_FNV1A_TAG)) |
                               ZC_BRIDGE_FLAG_POLYMAC_TAG);
    } else if (ch->mode == (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED) {
        /* Fail closed: untrusted mode requires keyed PolyMAC or ZC-HALT AEAD. */
        return ZC_BRIDGE_ERR_AUTH;
    }

    ZcBridgeMsgHdr hdr;
    hdr.magic = ZC_BRIDGE_HDR_MAGIC;
    hdr.schema_version = ch->expected_schema;
    hdr.flags = eff_flags;
    hdr.msg_type = msg_type;
    hdr.payload_len = payload_len;
    hdr.seq = seq;
    if ((eff_flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u) {
        hdr.payload_tag = zc_bridge_compute_halt_tag64(
            &hdr, payload, payload_len, ch->halt_key, ch->halt_u8_cap);
    } else if ((eff_flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) != 0u) {
        hdr.payload_tag = zc_bridge_compute_polymac_prepared(
            &hdr, payload, payload_len, &ch->auth_pmk);
    } else if ((eff_flags & ZC_BRIDGE_FLAG_FNV1A_TAG) != 0u) {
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

static inline int32_t zc_bridge_send(
    ZcBridgeChannel *ch,
    uint32_t msg_type,
    uint16_t flags,
    const uint8_t *payload,
    uint32_t payload_len
) {
    if (ch == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    int32_t rc = zc_bridge_send_with_seq(ch, ch->next_seq, msg_type, flags, payload, payload_len);
    if (rc == ZC_BRIDGE_OK) {
        ch->next_seq += 1u;
    }
    return rc;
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
    ch->trusted_batch_held = 1u;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_recv_trusted_release(ZcBridgeChannel *ch) {
    if (ch == NULL || ch->cons_rw == NULL || !ch->trusted_view_held ||
        ch->trusted_batch_held == 0u) {
        return ZC_BRIDGE_ERR_ARG;
    }
    ZcBridgeConsCtrl *cctrl = (ZcBridgeConsCtrl *)(void *)ch->cons_rw;
    uint64_t count = (uint64_t)ch->trusted_batch_held;
    uint64_t next_tail = ch->local_cons_tail + count;
    ch->local_cons_tail = next_tail;
    ch->trusted_view_held = false;
    ch->trusted_batch_held = 0u;
    zc_bridge_u64_add_rel(&cctrl->accepted_frames, count);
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
        ch->trusted_batch_held = 0u;
        return ZC_BRIDGE_ERR_TOO_LARGE;
    }
    if (out_hdr->payload_len > 0u) {
        if (dst_buf == NULL) {
            ch->trusted_view_held = false;
            ch->trusted_batch_held = 0u;
            return ZC_BRIDGE_ERR_ARG;
        }
        memcpy(dst_buf, view, (size_t)out_hdr->payload_len);
    }
    return zc_bridge_recv_trusted_release(ch);
}

/*
 * Mode 2: Anti-TOCTOU Hardened Untrusted Receive (v2: Fused Single-Pass +
 *         Keyed Dual-RNS PolyMAC + Strict Anti-Replay + Secure Volatile Scrub).
 *   1. Loads untrusted `prod_head` with acquire semantics and locally clamps
 *      `avail = min(raw_head - cons_tail, slot_count)` in registers.
 *   2. Computes `slot_idx = cons_tail & (slot_count - 1)` — guaranteed `< slot_count`.
 *   3. Copies 32B header ONCE via volatile read-once into private stack buffer.
 *   4. Sanitizes magic, schema_version, `payload_len <= max_payload`, strict monotonic
 *      anti-replay (`seq > 0 && seq > last_accepted_seq`), and auth flag on private copy
 *      BEFORE touching any payload bytes.
 *   5. If `payload_len > private_cap`, populates `*out_hdr = priv_hdr` and returns
 *      `ZC_BRIDGE_ERR_TOO_LARGE` without advancing `cons_tail` so caller can retry.
 *   6. Fused single-pass read-once payload copy + FNV-1a/PolyMAC computation in registers.
 *      On tag/auth mismatch, scrubs `private_buf` via `zc_bridge_secure_zero` and rejects.
 *   7. Updates `last_accepted_seq` ONLY after full authentication succeeds.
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
    /* Fail closed: untrusted mode MUST have a keyed authenticator (PolyMAC or ZC-HALT). */
    if (!ch->halt_aead_enabled && !ch->auth_enabled) {
        return ZC_BRIDGE_ERR_AUTH;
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

    ZcBridgeConsCtrl *cctrl = (ZcBridgeConsCtrl *)(void *)ch->cons_rw;

    /* Read-once copy of 32-byte header into private stack memory. */
    uint8_t priv_hdr_raw[32];
    zc_bridge_read_once_bytes(priv_hdr_raw, slot_ptr, sizeof(priv_hdr_raw));

    ZcBridgeMsgHdr priv_hdr;
    memcpy(&priv_hdr, priv_hdr_raw, sizeof(ZcBridgeMsgHdr));

    /* Validate header fields strictly on private copy BEFORE reading payload. */
    if (priv_hdr.magic != ZC_BRIDGE_HDR_MAGIC) {
        ch->local_cons_tail = tail + 1u;
        zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_MAGIC;
    }
    if (priv_hdr.schema_version != ch->expected_schema) {
        ch->local_cons_tail = tail + 1u;
        zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_SCHEMA;
    }
    if (priv_hdr.payload_len > ch->max_payload) {
        ch->local_cons_tail = tail + 1u;
        zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_LEN;
    }
    if (ch->anti_replay_enabled &&
        (priv_hdr.seq == 0u || priv_hdr.seq <= ch->last_accepted_seq)) {
        ch->local_cons_tail = tail + 1u;
        zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_REPLAY;
    }
    if (ch->halt_aead_enabled) {
        if ((priv_hdr.flags & ZC_BRIDGE_FLAG_HALT_AEAD) == 0u) {
            ch->local_cons_tail = tail + 1u;
            zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
            zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
            return ZC_BRIDGE_ERR_AUTH;
        }
    } else if ((priv_hdr.flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u) {
        ch->local_cons_tail = tail + 1u;
        zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_AUTH;
    } else if (ch->auth_enabled) {
        if ((priv_hdr.flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) == 0u) {
            ch->local_cons_tail = tail + 1u;
            zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
            zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
            return ZC_BRIDGE_ERR_AUTH;
        }
    } else {
        ch->local_cons_tail = tail + 1u;
        zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
        zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
        return ZC_BRIDGE_ERR_AUTH;
    }
    if (priv_hdr.payload_len > private_cap) {
        *out_hdr = priv_hdr;
        return ZC_BRIDGE_ERR_TOO_LARGE;
    }

    uint32_t safe_len = priv_hdr.payload_len;
    uint8_t prefix[24];
    zc_bridge_encode_hdr_prefix(&priv_hdr, safe_len, prefix);

    if (ch->halt_aead_enabled) {
        if (safe_len > 0u) {
            zc_bridge_read_once_bytes(private_buf, slot_ptr + sizeof(ZcBridgeMsgHdr),
                                      (size_t)safe_len);
        }
        uint64_t expected_halt = zc_bridge_compute_halt_tag64(
            &priv_hdr, private_buf, safe_len, ch->halt_key, ch->halt_u8_cap);
        if (!zc_bridge_ct_eq_u64(expected_halt, priv_hdr.payload_tag)) {
            if (safe_len > 0u) {
                zc_crypto_secure_zero(private_buf, (size_t)safe_len);
            }
            ch->local_cons_tail = tail + 1u;
            zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
            zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
            return ZC_BRIDGE_ERR_AUTH;
        }
    } else if (ch->auth_enabled) {
        uint32_t h1 = ch->auth_pmk.nonce1;
        uint32_t h2 = ch->auth_pmk.nonce2;
        zc_bridge_polymac_update_prepared(prefix, sizeof(prefix), &ch->auth_pmk, &h1, &h2);
        uint64_t expected_mac = zc_bridge_read_once_and_polymac_prepared(
            private_buf, slot_ptr + sizeof(ZcBridgeMsgHdr), (size_t)safe_len, h1, h2,
            &ch->auth_pmk);
        if (!zc_bridge_ct_eq_u64(expected_mac, priv_hdr.payload_tag)) {
            if (safe_len > 0u) {
                zc_bridge_secure_zero(private_buf, (size_t)safe_len);
            }
            ch->local_cons_tail = tail + 1u;
            zc_bridge_u64_add_rel(&cctrl->rejected_frames, 1u);
            zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
            return ZC_BRIDGE_ERR_AUTH;
        }
    } else {
        return ZC_BRIDGE_ERR_AUTH;
    }

    if (ch->anti_replay_enabled) {
        ch->last_accepted_seq = priv_hdr.seq;
    }
    ch->local_cons_tail = tail + 1u;
    zc_bridge_u64_add_rel(&cctrl->accepted_frames, 1u);
    zc_bridge_u64_store_rel(&cctrl->cons_tail, tail + 1u);
    *out_hdr = priv_hdr;
    return ZC_BRIDGE_OK;
}

/* =========================================================================
 * 5b. Batched SPSC Send & Zero-Copy Trusted Batch Receive
 * ========================================================================= */

typedef struct ZcBridgeBatchSendItem {
    uint32_t msg_type;
    uint16_t flags;
    uint16_t reserved;
    const uint8_t *payload;
    uint32_t payload_len;
} ZcBridgeBatchSendItem;

typedef struct ZcBridgeBatchRecvItem {
    ZcBridgeMsgHdr hdr;
    const uint8_t *payload;
} ZcBridgeBatchRecvItem;

static inline int32_t zc_bridge_send_batch(
    ZcBridgeChannel *ch,
    const ZcBridgeBatchSendItem *items,
    uint32_t count,
    uint32_t *out_sent
) {
    if (ch == NULL || ch->prod_rw == NULL || ch->cons_ro == NULL || out_sent == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    *out_sent = 0u;
    if (count == 0u) {
        return ZC_BRIDGE_OK;
    }
    if (items == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }

    uint64_t head = ch->local_prod_head;
    uint64_t used = head - ch->cached_cons_tail;
    uint64_t free_slots =
        (used < (uint64_t)ch->slot_count) ? ((uint64_t)ch->slot_count - used) : 0u;
    if (free_slots < (uint64_t)count) {
        const ZcBridgeConsCtrl *cctrl = (const ZcBridgeConsCtrl *)(const void *)ch->cons_ro;
        ch->cached_cons_tail = zc_bridge_u64_load_acq(&cctrl->cons_tail);
        used = head - ch->cached_cons_tail;
        free_slots =
            (used < (uint64_t)ch->slot_count) ? ((uint64_t)ch->slot_count - used) : 0u;
        if (free_slots == 0u) {
            return ZC_BRIDGE_ERR_FULL;
        }
    }

    uint32_t to_send = ((uint64_t)count < free_slots) ? count : (uint32_t)free_slots;
    uint32_t i;
    for (i = 0u; i < to_send; ++i) {
        if (items[i].payload_len > ch->max_payload) {
            return ZC_BRIDGE_ERR_TOO_LARGE;
        }
        if (items[i].payload_len > 0u && items[i].payload == NULL) {
            return ZC_BRIDGE_ERR_ARG;
        }
        if ((items[i].flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) != 0u && !ch->auth_enabled) {
            return ZC_BRIDGE_ERR_AUTH;
        }
        if ((items[i].flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u && !ch->halt_aead_enabled) {
            return ZC_BRIDGE_ERR_AUTH;
        }
    }

    for (i = 0u; i < to_send; ++i) {
        uint32_t slot_idx = (uint32_t)((head + (uint64_t)i) & (uint64_t)ch->slot_mask);
        uint8_t *slot_ptr =
            ch->prod_rw + (size_t)ch->data_offset + (size_t)slot_idx * (size_t)ch->slot_stride;

        uint16_t eff_flags = items[i].flags;
        if (ch->halt_aead_enabled) {
            eff_flags = (uint16_t)((eff_flags & (uint16_t)(~(ZC_BRIDGE_FLAG_FNV1A_TAG |
                                                             ZC_BRIDGE_FLAG_POLYMAC_TAG))) |
                                   ZC_BRIDGE_FLAG_HALT_AEAD);
        } else if (ch->auth_enabled) {
            eff_flags = (uint16_t)((eff_flags & (uint16_t)(~ZC_BRIDGE_FLAG_FNV1A_TAG)) |
                                   ZC_BRIDGE_FLAG_POLYMAC_TAG);
        } else if (ch->mode == (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED) {
            return ZC_BRIDGE_ERR_AUTH;
        }

        ZcBridgeMsgHdr hdr;
        hdr.magic = ZC_BRIDGE_HDR_MAGIC;
        hdr.schema_version = ch->expected_schema;
        hdr.flags = eff_flags;
        hdr.msg_type = items[i].msg_type;
        hdr.payload_len = items[i].payload_len;
        hdr.seq = ch->next_seq + (uint64_t)i;
        if ((eff_flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u) {
            hdr.payload_tag = zc_bridge_compute_halt_tag64(
                &hdr, items[i].payload, items[i].payload_len, ch->halt_key, ch->halt_u8_cap);
        } else if ((eff_flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) != 0u) {
            hdr.payload_tag = zc_bridge_compute_polymac_prepared(
                &hdr, items[i].payload, items[i].payload_len, &ch->auth_pmk);
        } else if ((eff_flags & ZC_BRIDGE_FLAG_FNV1A_TAG) != 0u) {
            hdr.payload_tag = zc_bridge_compute_tag(&hdr, items[i].payload, items[i].payload_len);
        } else {
            hdr.payload_tag = 0u;
        }

        memcpy(slot_ptr, &hdr, sizeof(ZcBridgeMsgHdr));
        if (items[i].payload_len > 0u) {
            memcpy(slot_ptr + sizeof(ZcBridgeMsgHdr), items[i].payload, (size_t)items[i].payload_len);
        }
    }

    ch->next_seq += (uint64_t)to_send;
    ch->local_prod_head = head + (uint64_t)to_send;
    {
        ZcBridgeProdCtrl *pctrl = (ZcBridgeProdCtrl *)(void *)ch->prod_rw;
        zc_bridge_u64_store_rel(&pctrl->prod_head, head + (uint64_t)to_send);
    }
    *out_sent = to_send;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_recv_trusted_batch(
    ZcBridgeChannel *ch,
    ZcBridgeBatchRecvItem *out_items,
    uint32_t max_count,
    uint32_t *out_count
) {
    if (ch == NULL || ch->prod_ro == NULL || ch->cons_rw == NULL || out_count == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    *out_count = 0u;
    if (max_count == 0u) {
        return ZC_BRIDGE_OK;
    }
    if (out_items == NULL || ch->trusted_view_held) {
        return ZC_BRIDGE_ERR_ARG;
    }

    uint64_t tail = ch->local_cons_tail;
    uint64_t cached_avail = ch->cached_prod_head - tail;
    if (cached_avail < (uint64_t)max_count) {
        const ZcBridgeProdCtrl *pctrl = (const ZcBridgeProdCtrl *)(const void *)ch->prod_ro;
        uint64_t raw_head = zc_bridge_u64_load_acq(&pctrl->prod_head);
        uint64_t diff = raw_head - tail;
        if (diff == 0u) {
            return ZC_BRIDGE_ERR_EMPTY;
        }
        uint64_t avail = (diff > (uint64_t)ch->slot_count) ? (uint64_t)ch->slot_count : diff;
        ch->cached_prod_head = tail + avail;
        cached_avail = avail;
    }

    uint32_t to_recv = (cached_avail < (uint64_t)max_count) ? (uint32_t)cached_avail : max_count;
    uint32_t i;
    for (i = 0u; i < to_recv; ++i) {
        uint32_t slot_idx = (uint32_t)((tail + (uint64_t)i) & (uint64_t)ch->slot_mask);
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
        out_items[i].hdr = hdr;
        out_items[i].payload = slot_ptr + sizeof(ZcBridgeMsgHdr);
    }

    ch->trusted_view_held = true;
    ch->trusted_batch_held = to_recv;
    *out_count = to_recv;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_recv_trusted_batch_release(ZcBridgeChannel *ch) {
    return zc_bridge_recv_trusted_release(ch);
}

/* =========================================================================
 * 5c. Full-Duplex Bidirectional RPC (ZcBridgeDuplex)
 * ========================================================================= */

#define ZC_BRIDGE_DUPLEX_R2C_DOMAIN1 0xA5A5A5A5A5A5A5A5ULL
#define ZC_BRIDGE_DUPLEX_R2C_DOMAIN2 0x5A5A5A5A5A5A5A5AULL

typedef struct ZcBridgeDuplex {
    ZcBridgeChannel c2r; /* Client -> Responder (requests) */
    ZcBridgeChannel r2c; /* Responder -> Client (responses) */
    uint32_t mode;
} ZcBridgeDuplex;

static inline int32_t zc_bridge_duplex_init(
    ZcBridgeDuplex *dup,
    ZcBridgeMode mode,
    uint32_t slot_count,
    uint32_t max_payload,
    uint16_t schema_version
) {
    if (dup == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    memset(dup, 0, sizeof(*dup));
    int32_t rc = zc_bridge_channel_open(&dup->c2r, mode, slot_count, max_payload, schema_version);
    if (rc != ZC_BRIDGE_OK) {
        return rc;
    }
    rc = zc_bridge_channel_open(&dup->r2c, mode, slot_count, max_payload, schema_version);
    if (rc != ZC_BRIDGE_OK) {
        zc_bridge_channel_close(&dup->c2r);
        return rc;
    }
    dup->mode = (uint32_t)mode;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_duplex_set_auth_key(
    ZcBridgeDuplex *dup,
    uint64_t key1,
    uint64_t key2
) {
    if (dup == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    int32_t rc = zc_bridge_channel_set_auth_key(&dup->c2r, key1, key2);
    if (rc != ZC_BRIDGE_OK) {
        return rc;
    }
    /* Domain-separated directional keys prevent cross-channel reflection attacks */
    return zc_bridge_channel_set_auth_key(
        &dup->r2c,
        key1 ^ ZC_BRIDGE_DUPLEX_R2C_DOMAIN1,
        key2 ^ ZC_BRIDGE_DUPLEX_R2C_DOMAIN2
    );
}

static inline int32_t zc_bridge_duplex_set_halt_key(
    ZcBridgeDuplex *dup,
    const uint8_t key32[32],
    uint8_t u8_cap_c2r,
    uint8_t u8_cap_r2c
) {
    if (dup == NULL || key32 == NULL || u8_cap_c2r == u8_cap_r2c) {
        return ZC_BRIDGE_ERR_ARG;
    }
    int32_t rc = zc_bridge_channel_set_halt_key(&dup->c2r, key32, u8_cap_c2r);
    if (rc != ZC_BRIDGE_OK) {
        return rc;
    }
    return zc_bridge_channel_set_halt_key(&dup->r2c, key32, u8_cap_r2c);
}

static inline void zc_bridge_duplex_close(ZcBridgeDuplex *dup) {
    if (dup == NULL) {
        return;
    }
    zc_bridge_channel_close(&dup->c2r);
    zc_bridge_channel_close(&dup->r2c);
    zc_bridge_secure_zero(dup, sizeof(*dup));
}

static inline int32_t zc_bridge_duplex_send_req(
    ZcBridgeDuplex *dup,
    uint32_t msg_type,
    uint16_t flags,
    const uint8_t *payload,
    uint32_t payload_len,
    uint64_t *out_req_seq
) {
    if (dup == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    uint64_t req_seq = dup->c2r.next_seq;
    int32_t rc = zc_bridge_send(&dup->c2r, msg_type, flags, payload, payload_len);
    if (rc == ZC_BRIDGE_OK && out_req_seq != NULL) {
        *out_req_seq = req_seq;
    }
    return rc;
}

static inline int32_t zc_bridge_duplex_recv_req(
    ZcBridgeDuplex *dup,
    uint8_t *buf,
    uint32_t cap,
    ZcBridgeMsgHdr *out_hdr
) {
    if (dup == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (dup->mode == (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED) {
        return zc_bridge_recv_untrusted(&dup->c2r, buf, cap, out_hdr);
    }
    return zc_bridge_recv_trusted_copy(&dup->c2r, buf, cap, out_hdr);
}

static inline int32_t zc_bridge_duplex_send_resp(
    ZcBridgeDuplex *dup,
    uint64_t req_seq,
    uint32_t msg_type,
    uint16_t flags,
    const uint8_t *payload,
    uint32_t payload_len
) {
    if (dup == NULL || req_seq == 0u) {
        return ZC_BRIDGE_ERR_ARG;
    }
    return zc_bridge_send_with_seq(&dup->r2c, req_seq, msg_type, flags, payload, payload_len);
}

static inline int32_t zc_bridge_duplex_recv_resp(
    ZcBridgeDuplex *dup,
    uint64_t expected_req_seq,
    uint8_t *buf,
    uint32_t cap,
    ZcBridgeMsgHdr *out_hdr
) {
    if (dup == NULL || out_hdr == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    int32_t rc;
    if (dup->mode == (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED) {
        rc = zc_bridge_recv_untrusted(&dup->r2c, buf, cap, out_hdr);
    } else {
        rc = zc_bridge_recv_trusted_copy(&dup->r2c, buf, cap, out_hdr);
    }
    if (rc != ZC_BRIDGE_OK) {
        return rc;
    }
    if (expected_req_seq != 0u && out_hdr->seq != expected_req_seq) {
        if (buf != NULL && out_hdr->payload_len > 0u) {
            uint32_t scrub_len = (out_hdr->payload_len <= cap) ? out_hdr->payload_len : cap;
            zc_bridge_secure_zero(buf, (size_t)scrub_len);
        }
        return ZC_BRIDGE_ERR_REPLAY;
    }
    return ZC_BRIDGE_OK;
}

static inline uint64_t zc_bridge_channel_accepted_count(const ZcBridgeChannel *ch) {
    if (ch == NULL || ch->cons_ro == NULL) {
        return 0u;
    }
    const ZcBridgeConsCtrl *cctrl = (const ZcBridgeConsCtrl *)(const void *)ch->cons_ro;
    return zc_bridge_u64_load_acq(&cctrl->accepted_frames);
}

static inline uint64_t zc_bridge_channel_rejected_count(const ZcBridgeChannel *ch) {
    if (ch == NULL || ch->cons_ro == NULL) {
        return 0u;
    }
    const ZcBridgeConsCtrl *cctrl = (const ZcBridgeConsCtrl *)(const void *)ch->cons_ro;
    return zc_bridge_u64_load_acq(&cctrl->rejected_frames);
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
        long raw_fd = zc_bridge_memfd_create_hardened(
            "zc_bridge",
            (unsigned int)(MFD_CLOEXEC | MFD_ALLOW_SEALING),
            NULL
        );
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

/* =========================================================================
 * 6b. True Zero-Copy TX `memfd` Freeze (2-Phase In-Place Write -> Seal, 0 write())
 * ========================================================================= */

typedef struct ZcBridgeZcBuf {
    uint8_t *rw_ptr;     /* Direct mmap(PROT_READ|PROT_WRITE) producer view */
    size_t len;          /* Exact payload byte length */
    size_t mapped_len;   /* Active mmap length (0 once unmapped) */
    int32_t fd;          /* Live memfd while writable, -1 once frozen/aborted */
    bool frozen;         /* True after munmap + 4-seal verification */
} ZcBridgeZcBuf;

static inline int32_t zc_bridge_zc_alloc(ZcBridgeZcBuf *buf, size_t len) {
    if (buf == NULL) {
        return -EINVAL;
    }
    memset(buf, 0, sizeof(*buf));
    buf->fd = -1;

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    {
        long raw_fd = zc_bridge_memfd_create_hardened(
            "zc_bridge_zc",
            (unsigned int)(MFD_CLOEXEC | MFD_ALLOW_SEALING),
            NULL
        );
        if (raw_fd < 0) {
            int err = errno;
            return (err > 0) ? -err : -ENOSYS;
        }
        int fd = (int)raw_fd;
        if (ftruncate(fd, (off_t)len) != 0) {
            int err = errno;
            (void)close(fd);
            return (err > 0) ? -err : -EIO;
        }
        if (len > 0u) {
            void *rw = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
            if (rw == MAP_FAILED) {
                int err = errno;
                (void)close(fd);
                return (err > 0) ? -err : -ENOMEM;
            }
            buf->rw_ptr = (uint8_t *)rw;
            buf->mapped_len = len;
        }
        buf->len = len;
        buf->fd = (int32_t)fd;
        buf->frozen = false;
        return ZC_BRIDGE_OK;
    }
#else
    (void)len;
    return -ENOSYS;
#endif
}

static inline void zc_bridge_zc_abort(ZcBridgeZcBuf *buf) {
    if (buf == NULL) {
        return;
    }
#if !defined(_WIN32)
    if (buf->rw_ptr != NULL && buf->mapped_len > 0u) {
        (void)munmap((void *)buf->rw_ptr, buf->mapped_len);
    }
    if (buf->fd >= 0) {
        (void)close((int)buf->fd);
    }
#endif
    memset(buf, 0, sizeof(*buf));
    buf->fd = -1;
}

/*
 * Phase 2 of True Zero-Copy TX:
 *   1. Unmaps the producer's writable view (required before F_SEAL_WRITE).
 *   2. Seals the memfd with F_SEAL_WRITE|F_SEAL_SHRINK|F_SEAL_GROW|F_SEAL_SEAL.
 *   3. Verifies via F_GET_SEALS that all 4 seals are kernel-enforced.
 *   4. Transfers the immutable fd to `*out_fd` with ZERO `write()` syscall copy!
 */
static inline int32_t zc_bridge_zc_seal_freeze(ZcBridgeZcBuf *buf, int32_t *out_fd) {
    if (out_fd == NULL) {
        return -EINVAL;
    }
    *out_fd = -1;
    if (buf == NULL || buf->frozen || buf->fd < 0) {
        return -EINVAL;
    }

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    {
        int fd = (int)buf->fd;
        if (buf->rw_ptr != NULL && buf->mapped_len > 0u) {
            if (munmap((void *)buf->rw_ptr, buf->mapped_len) != 0) {
                int err = errno;
                return (err > 0) ? -err : -EIO;
            }
            buf->rw_ptr = NULL;
            buf->mapped_len = 0u;
        }

        const int req_seals = F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL;
        if (fcntl(fd, F_ADD_SEALS, req_seals) != 0) {
            int err = errno;
            (void)close(fd);
            buf->fd = -1;
            return (err > 0) ? -err : -EPERM;
        }
        int got = fcntl(fd, F_GET_SEALS);
        if (got < 0 || (got & req_seals) != req_seals) {
            (void)close(fd);
            buf->fd = -1;
            return -EPERM;
        }

        buf->fd = -1;
        buf->frozen = true;
        *out_fd = (int32_t)fd;
        return ZC_BRIDGE_OK;
    }
#else
    return -ENOSYS;
#endif
}

/*
 * Linux 5.1+ `F_SEAL_FUTURE_WRITE` freeze helper:
 * Applies `F_SEAL_FUTURE_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL` BEFORE
 * unmapping the producer's writable view (blocking all future writable mappings/write()s
 * immediately), then unmaps `buf->rw_ptr` cleanly. Falls back gracefully to
 * `zc_bridge_zc_seal_freeze` if kernel returns `EINVAL` (pre-5.1).
 */
static inline int32_t zc_bridge_zc_seal_future_write(
    ZcBridgeZcBuf *buf,
    int32_t *out_fd,
    bool *out_used_future_write
) {
    if (out_used_future_write != NULL) {
        *out_used_future_write = false;
    }
    if (out_fd == NULL) {
        return -EINVAL;
    }
    *out_fd = -1;
    if (buf == NULL || buf->frozen || buf->fd < 0) {
        return -EINVAL;
    }

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    {
        int fd = (int)buf->fd;
        /* Step 1: Apply F_SEAL_FUTURE_WRITE immediately while rw_ptr is mapped so no new
         * writable mappings can be created, then unmap rw_ptr and apply full F_SEAL_WRITE
         * so zero pre-existing writable mappings can remain (eliminating TOCTOU). */
        errno = 0;
        if (fcntl(fd, F_ADD_SEALS, F_SEAL_FUTURE_WRITE) != 0) {
            if (errno == EINVAL) {
                return zc_bridge_zc_seal_freeze(buf, out_fd);
            }
            int err = errno;
            if (buf->rw_ptr != NULL && buf->mapped_len > 0u) {
                (void)munmap((void *)buf->rw_ptr, buf->mapped_len);
                buf->rw_ptr = NULL;
                buf->mapped_len = 0u;
            }
            (void)close(fd);
            buf->fd = -1;
            return (err > 0) ? -err : -EPERM;
        }
        if (buf->rw_ptr != NULL && buf->mapped_len > 0u) {
            if (munmap((void *)buf->rw_ptr, buf->mapped_len) != 0) {
                int err = errno;
                (void)close(fd);
                buf->fd = -1;
                return (err > 0) ? -err : -EIO;
            }
            buf->rw_ptr = NULL;
            buf->mapped_len = 0u;
        }
        const int req_seals = F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL;
        if (fcntl(fd, F_ADD_SEALS, req_seals) != 0) {
            int err = errno;
            (void)close(fd);
            buf->fd = -1;
            return (err > 0) ? -err : -EPERM;
        }
        int got = fcntl(fd, F_GET_SEALS);
        if (got < 0 || (got & req_seals) != req_seals) {
            (void)close(fd);
            buf->fd = -1;
            return -EPERM;
        }
        buf->fd = -1;
        buf->frozen = true;
        *out_fd = (int32_t)fd;
        if (out_used_future_write != NULL) {
            *out_used_future_write = true;
        }
        return ZC_BRIDGE_OK;
    }
#else
    return -ENOSYS;
#endif
}

static inline int32_t zc_bridge_verify_future_write_fd(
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
        /* Strictly require F_SEAL_WRITE (not F_SEAL_FUTURE_WRITE alone) to prevent TOCTOU
         * mutations via pre-existing PROT_WRITE mappings held by an untrusted peer. */
        const int req_seals = F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL;
        int got = fcntl((int)fd, F_GET_SEALS);
        if (got < 0 || (got & req_seals) != req_seals) {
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

/* =========================================================================
 * 6d. Wasm-1.0-Style Lazy Value Handles (0 Bytes Copied for Unread Fields)
 * ========================================================================= */

#define ZC_BRIDGE_LAZY_MAGIC      0x5A434C5Au /* "ZCLZ" */
#define ZC_BRIDGE_LAZY_MAX_FIELDS 64u

typedef struct ZcBridgeLazyFieldDesc {
    uint32_t offset;  /* byte offset within backing RO buffer */
    uint32_t length;  /* exact byte length of field */
    uint32_t type_id; /* caller schema / ABI field tag */
    uint32_t flags;   /* reserved / alignment flags */
} ZcBridgeLazyFieldDesc;

typedef struct ZcBridgeLazyTable {
    uint32_t magic;
    uint32_t field_count;
    uint64_t total_payload_bytes;
    ZcBridgeLazyFieldDesc fields[ZC_BRIDGE_LAZY_MAX_FIELDS];
} ZcBridgeLazyTable;

typedef struct ZcBridgeLazyHandle {
    const uint8_t *ro_base;   /* read-only backing buffer (sealed memfd mmap or RO slice) */
    size_t ro_len;            /* exact backing buffer byte length */
    int32_t backing_fd;       /* >= 0 if backed by owned sealed memfd, -1 otherwise */
    bool owns_mapping;        /* true when zc_bridge_lazy_finish must munmap(ro_base, ro_len) */
    bool active;              /* true between publish/attach and finish */
    uint32_t fields_lowered;  /* count of fields lowered by consumer */
    uint64_t bytes_copied;    /* exact bytes copied by consumer (0 for unread fields!) */
    uint64_t bytes_skipped;   /* computed on finish: total_payload_bytes - bytes_copied */
    ZcBridgeLazyTable table;  /* private validated field descriptor table (anti-TOCTOU) */
} ZcBridgeLazyHandle;

static inline int32_t zc_bridge_lazy_init_table(
    ZcBridgeLazyTable *tbl,
    size_t payload_len,
    const ZcBridgeLazyFieldDesc *fields,
    uint32_t field_count
) {
    if (tbl == NULL || field_count > ZC_BRIDGE_LAZY_MAX_FIELDS) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (field_count > 0u && fields == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    memset(tbl, 0, sizeof(*tbl));
    uint32_t i;
    for (i = 0u; i < field_count; ++i) {
        size_t off = (size_t)fields[i].offset;
        size_t len = (size_t)fields[i].length;
        if (off > payload_len || len > payload_len - off) {
            return ZC_BRIDGE_ERR_LEN;
        }
        tbl->fields[i] = fields[i];
    }
    tbl->magic = ZC_BRIDGE_LAZY_MAGIC;
    tbl->field_count = field_count;
    tbl->total_payload_bytes = (uint64_t)payload_len;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_lazy_attach_ro(
    const uint8_t *ro_buf,
    size_t ro_len,
    const ZcBridgeLazyFieldDesc *fields,
    uint32_t field_count,
    ZcBridgeLazyHandle *out_handle
) {
    if (out_handle == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (ro_len > 0u && ro_buf == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    memset(out_handle, 0, sizeof(*out_handle));
    out_handle->backing_fd = -1;
    int32_t rc = zc_bridge_lazy_init_table(&out_handle->table, ro_len, fields, field_count);
    if (rc != ZC_BRIDGE_OK) {
        return rc;
    }
    out_handle->ro_base = ro_buf;
    out_handle->ro_len = ro_len;
    out_handle->owns_mapping = false;
    out_handle->active = true;
    return ZC_BRIDGE_OK;
}

/*
 * Publish a payload as a Lazy Value Handle:
 *   - On Linux with memfd enabled and payload_len > 0, seals the payload into a
 *     kernel-immutable memfd (F_SEAL_WRITE|SHRINK|GROW|SEAL + MFD_NOEXEC_SEAL)
 *     and maps it PROT_READ so unread pages/fields are never copied to the consumer.
 *   - On non-Linux or ZC_BRIDGE_DISABLE_MEMFD, attaches directly to the caller's RO buffer.
 */
static inline int32_t zc_bridge_lazy_publish(
    const uint8_t *payload,
    size_t payload_len,
    const ZcBridgeLazyFieldDesc *fields,
    uint32_t field_count,
    ZcBridgeLazyHandle *out_handle
) {
    if (out_handle == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (payload_len > 0u && payload == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    memset(out_handle, 0, sizeof(*out_handle));
    out_handle->backing_fd = -1;

    int32_t rc = zc_bridge_lazy_init_table(&out_handle->table, payload_len, fields, field_count);
    if (rc != ZC_BRIDGE_OK) {
        return rc;
    }

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    if (payload_len > 0u) {
        int32_t fd = -1;
        rc = zc_bridge_seal_payload_fd(payload, payload_len, &fd);
        if (rc != ZC_BRIDGE_OK) {
            return rc;
        }
        const uint8_t *ro_ptr = NULL;
        size_t mapped_len = 0u;
        rc = zc_bridge_verify_sealed_fd(fd, payload_len, &ro_ptr, &mapped_len);
        if (rc != ZC_BRIDGE_OK) {
            (void)close((int)fd);
            return rc;
        }
        out_handle->ro_base = ro_ptr;
        out_handle->ro_len = mapped_len;
        out_handle->backing_fd = fd;
        out_handle->owns_mapping = true;
        out_handle->active = true;
        return ZC_BRIDGE_OK;
    }
#endif
    out_handle->ro_base = payload;
    out_handle->ro_len = payload_len;
    out_handle->backing_fd = -1;
    out_handle->owns_mapping = false;
    out_handle->active = true;
    return ZC_BRIDGE_OK;
}

/*
 * Lower ONLY field `field_idx` directly into caller's stack buffer (0 malloc,
 * 0 bytes copied for unread fields, overflow-safe bounds check, anti-TOCTOU read-once).
 */
static inline int32_t zc_bridge_lazy_lower_field(
    ZcBridgeLazyHandle *h,
    uint32_t field_idx,
    uint8_t *dst_stack_buf,
    uint32_t dst_cap,
    uint32_t *out_len
) {
    if (h == NULL || !h->active || h->table.magic != ZC_BRIDGE_LAZY_MAGIC) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (field_idx >= h->table.field_count) {
        return ZC_BRIDGE_ERR_LEN;
    }
    ZcBridgeLazyFieldDesc f = h->table.fields[field_idx];
    size_t off = (size_t)f.offset;
    size_t len = (size_t)f.length;
    if (off > h->ro_len || len > h->ro_len - off) {
        return ZC_BRIDGE_ERR_LEN;
    }
    if (f.length > dst_cap) {
        return ZC_BRIDGE_ERR_TOO_LARGE;
    }
    if (len > 0u) {
        if (dst_stack_buf == NULL || h->ro_base == NULL) {
            return ZC_BRIDGE_ERR_ARG;
        }
        zc_bridge_read_once_bytes(dst_stack_buf, h->ro_base + off, len);
    }
    h->fields_lowered += 1u;
    h->bytes_copied += (uint64_t)f.length;
    if (out_len != NULL) {
        *out_len = f.length;
    }
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_lazy_finish(
    ZcBridgeLazyHandle *h,
    uint64_t *out_bytes_copied,
    uint64_t *out_bytes_skipped
) {
    if (h == NULL || !h->active) {
        return ZC_BRIDGE_ERR_ARG;
    }
    uint64_t copied = h->bytes_copied;
    uint64_t total = h->table.total_payload_bytes;
    uint64_t skipped = (total > copied) ? (total - copied) : 0u;
    h->bytes_skipped = skipped;

    if (out_bytes_copied != NULL) {
        *out_bytes_copied = copied;
    }
    if (out_bytes_skipped != NULL) {
        *out_bytes_skipped = skipped;
    }

#if !defined(_WIN32)
    if (h->owns_mapping && h->ro_base != NULL && h->ro_len > 0u) {
        (void)zc_bridge_unmap_sealed_fd(h->ro_base, h->ro_len);
    }
    if (h->backing_fd >= 0) {
        (void)close((int)h->backing_fd);
    }
#endif
    memset(h, 0, sizeof(*h));
    h->backing_fd = -1;
    h->bytes_copied = copied;
    h->bytes_skipped = skipped;
    return ZC_BRIDGE_OK;
}

/* =========================================================================
 * 6e. Apache Arrow C Data Interface & C Device Data Interface (Zero-Malloc)
 * ========================================================================= */

#define ZC_ARROW_DEVICE_CPU       1
#define ZC_ARROW_DEVICE_CUDA      2
#define ZC_ARROW_DEVICE_CUDA_HOST 3
#define ZC_ARROW_DEVICE_VULKAN    7
#define ZC_ARROW_DEVICE_METAL     8
#define ZC_ARROW_DEVICE_ROCM      10

typedef struct ZcArrowSchema {
    const char *format;
    const char *name;
    const char *metadata;
    int64_t flags;
    int64_t n_children;
    struct ZcArrowSchema **children;
    struct ZcArrowSchema *dictionary;
    void (*release)(struct ZcArrowSchema *);
    void *private_data;
} ZcArrowSchema;

typedef struct ZcArrowArray {
    int64_t length;
    int64_t null_count;
    int64_t offset;
    int64_t n_buffers;
    int64_t n_children;
    const void **buffers;
    struct ZcArrowArray **children;
    struct ZcArrowArray *dictionary;
    void (*release)(struct ZcArrowArray *);
    void *private_data;
} ZcArrowArray;

typedef struct ZcArrowDeviceArray {
    ZcArrowArray array;
    int64_t device_id;
    int32_t device_type;
    void *sync_event;
    int64_t reserved[3]; /* Exactly 24 bytes strictly zeroed per Arrow C Device Data ABI */
} ZcArrowDeviceArray;

_Static_assert(sizeof(((ZcArrowDeviceArray *)0)->reserved) == 24u,
               "ZcArrowDeviceArray.reserved must be exactly 24 bytes");

/* Caller-allocated zero-malloc owner block backing exported i64 Arrow buffers[0..1]. */
typedef struct ZcBridgeArrowI64Owner {
    const void *validity_buf; /* buffers[0]: explicit validity bitmap (or NULL) */
    const void *data_buf;     /* buffers[1]: zero-copy i64 data pointer */
    uint64_t release_count;
    bool released;
} ZcBridgeArrowI64Owner;

_Static_assert(offsetof(ZcBridgeArrowI64Owner, validity_buf) == 0u,
               "ZcBridgeArrowI64Owner.validity_buf must be at offset 0");
_Static_assert(offsetof(ZcBridgeArrowI64Owner, data_buf) == sizeof(const void *),
               "ZcBridgeArrowI64Owner validity_buf/data_buf must be contiguous");

static inline void zc_bridge_arrow_release_schema(ZcArrowSchema *schema) {
    if (schema == NULL) {
        return;
    }
    schema->release = NULL;
    schema->private_data = NULL;
}

static inline void zc_bridge_arrow_release_array(ZcArrowArray *array) {
    if (array == NULL) {
        return;
    }
    if (array->private_data != NULL) {
        ZcBridgeArrowI64Owner *owner = (ZcBridgeArrowI64Owner *)array->private_data;
        owner->released = true;
        owner->release_count += 1u;
    }
    array->buffers = NULL;
    array->private_data = NULL;
    array->release = NULL;
}

static inline void zc_bridge_arrow_release(ZcArrowSchema *schema, ZcArrowArray *array) {
    if (schema != NULL && schema->release != NULL) {
        schema->release(schema);
    }
    if (array != NULL && array->release != NULL) {
        array->release(array);
    }
}

/*
 * Zero-copy export of a contiguous `int64_t` buffer into Arrow C Data Interface.
 * Explicitly populates `n_buffers = 2` with `buffers[0]` = validity bitmap (MUST be
 * non-NULL whenever `null_count > 0`) and `buffers[1]` = direct zero-copy `data` pointer.
 */
static inline int32_t zc_bridge_arrow_export_i64(
    const int64_t *data,
    int64_t length,
    const uint8_t *validity_bitmap,
    int64_t null_count,
    ZcBridgeArrowI64Owner *owner,
    ZcArrowSchema *out_schema,
    ZcArrowArray *out_array
) {
    if (owner == NULL || out_schema == NULL || out_array == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (length < 0 || null_count < 0 || null_count > length) {
        return ZC_BRIDGE_ERR_LEN;
    }
    if (length > 0 && data == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (null_count > 0 && validity_bitmap == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }

    memset(owner, 0, sizeof(*owner));
    owner->validity_buf = (const void *)validity_bitmap;
    owner->data_buf = (const void *)data;
    owner->released = false;
    owner->release_count = 0u;

    memset(out_schema, 0, sizeof(*out_schema));
    out_schema->format = "l";
    out_schema->name = "zc_i64";
    out_schema->flags = (null_count > 0) ? 2 : 0; /* ARROW_FLAG_NULLABLE = 2 */
    out_schema->release = zc_bridge_arrow_release_schema;

    memset(out_array, 0, sizeof(*out_array));
    out_array->length = length;
    out_array->null_count = null_count;
    out_array->offset = 0;
    out_array->n_buffers = 2;
    out_array->n_children = 0;
    out_array->buffers = &owner->validity_buf;
    out_array->release = zc_bridge_arrow_release_array;
    out_array->private_data = (void *)owner;
    return ZC_BRIDGE_OK;
}

/*
 * Zero-copy export into Apache Arrow C Device Data Interface (`ZcArrowDeviceArray`).
 * Strictly zeroes all 24 bytes of `reserved[3]` and preserves explicit `buffers[0]` validity.
 */
static inline int32_t zc_bridge_arrow_device_export_i64(
    const int64_t *data,
    int64_t length,
    const uint8_t *validity_bitmap,
    int64_t null_count,
    int32_t device_type,
    int64_t device_id,
    void *sync_event,
    ZcBridgeArrowI64Owner *owner,
    ZcArrowSchema *out_schema,
    ZcArrowDeviceArray *out_dev_array
) {
    if (out_dev_array == NULL || device_type < 1) {
        return ZC_BRIDGE_ERR_ARG;
    }
    memset(out_dev_array, 0, sizeof(*out_dev_array));
    int32_t rc = zc_bridge_arrow_export_i64(
        data, length, validity_bitmap, null_count, owner, out_schema, &out_dev_array->array
    );
    if (rc != ZC_BRIDGE_OK) {
        return rc;
    }
    out_dev_array->device_type = device_type;
    out_dev_array->device_id = device_id;
    out_dev_array->sync_event = sync_event;
    out_dev_array->reserved[0] = 0;
    out_dev_array->reserved[1] = 0;
    out_dev_array->reserved[2] = 0;
    return ZC_BRIDGE_OK;
}

static inline int32_t zc_bridge_arrow_validate_device_array(const ZcArrowDeviceArray *dev) {
    if (dev == NULL || dev->device_type < 1) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (dev->reserved[0] != 0 || dev->reserved[1] != 0 || dev->reserved[2] != 0) {
        return ZC_BRIDGE_ERR_MAGIC;
    }
    if (dev->array.length < 0 || dev->array.null_count < 0 ||
        dev->array.null_count > dev->array.length) {
        return ZC_BRIDGE_ERR_LEN;
    }
    if (dev->array.n_buffers < 2 || dev->array.buffers == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (dev->array.null_count > 0 && dev->array.buffers[0] == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (dev->array.length > 0 && dev->array.buffers[1] == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    return ZC_BRIDGE_OK;
}

/* =========================================================================
 * 6c. Real Cross-Process IPC Attach (POSIX AF_UNIX SCM_RIGHTS & Win32 Named SHM)
 * ========================================================================= */

static inline int32_t zc_bridge_ipc_send_fds(
    int sock_fd,
    int32_t prod_fd,
    int32_t cons_fd
) {
#if defined(_WIN32)
    (void)sock_fd;
    (void)prod_fd;
    (void)cons_fd;
    return -ENOSYS;
#else
    if (sock_fd < 0 || prod_fd < 0 || cons_fd < 0) {
        return ZC_BRIDGE_ERR_ARG;
    }
    uint8_t marker = (uint8_t)'Z';
    struct iovec iov;
    iov.iov_base = &marker;
    iov.iov_len = 1u;

    union {
        uint8_t buf[64];
        struct cmsghdr align;
    } ctrl;
    memset(&ctrl, 0, sizeof(ctrl));
    if (CMSG_SPACE(sizeof(int) * 2u) > sizeof(ctrl.buf)) {
        return ZC_BRIDGE_ERR_SYS;
    }

    struct msghdr msg;
    memset(&msg, 0, sizeof(msg));
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1u;
    msg.msg_control = ctrl.buf;
    msg.msg_controllen = (socklen_t)CMSG_SPACE(sizeof(int) * 2u);

    struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg);
    if (cmsg == NULL) {
        return ZC_BRIDGE_ERR_SYS;
    }
    cmsg->cmsg_level = SOL_SOCKET;
    cmsg->cmsg_type = SCM_RIGHTS;
    cmsg->cmsg_len = (socklen_t)CMSG_LEN(sizeof(int) * 2u);

    int fds[2];
    fds[0] = (int)prod_fd;
    fds[1] = (int)cons_fd;
    memcpy(CMSG_DATA(cmsg), fds, sizeof(fds));

    for (;;) {
        ssize_t n = sendmsg(sock_fd, &msg, 0);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            return ZC_BRIDGE_ERR_SYS;
        }
        return (n == 1) ? ZC_BRIDGE_OK : ZC_BRIDGE_ERR_SYS;
    }
#endif
}

static inline int32_t zc_bridge_ipc_recv_fds(
    int sock_fd,
    int32_t *out_prod_fd,
    int32_t *out_cons_fd
) {
    if (out_prod_fd == NULL || out_cons_fd == NULL) {
        return ZC_BRIDGE_ERR_ARG;
    }
    *out_prod_fd = -1;
    *out_cons_fd = -1;
#if defined(_WIN32)
    (void)sock_fd;
    return -ENOSYS;
#else
    if (sock_fd < 0) {
        return ZC_BRIDGE_ERR_ARG;
    }
    uint8_t marker = 0u;
    struct iovec iov;
    iov.iov_base = &marker;
    iov.iov_len = 1u;

    union {
        uint8_t buf[64];
        struct cmsghdr align;
    } ctrl;
    memset(&ctrl, 0, sizeof(ctrl));
    if (CMSG_SPACE(sizeof(int) * 2u) > sizeof(ctrl.buf)) {
        return ZC_BRIDGE_ERR_SYS;
    }

    struct msghdr msg;
    memset(&msg, 0, sizeof(msg));
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1u;
    msg.msg_control = ctrl.buf;
    msg.msg_controllen = (socklen_t)CMSG_SPACE(sizeof(int) * 2u);

    int recv_flags = 0;
#  if defined(MSG_CMSG_CLOEXEC)
    recv_flags = MSG_CMSG_CLOEXEC;
#  endif

    ssize_t n;
    for (;;) {
        n = recvmsg(sock_fd, &msg, recv_flags);
        if (n < 0 && errno == EINTR) {
            continue;
        }
        break;
    }
    if (n <= 0) {
        return ZC_BRIDGE_ERR_SYS;
    }

    bool ctrunc = (msg.msg_flags & MSG_CTRUNC) != 0;
    int got_fds[2] = { -1, -1 };
    size_t got_count = 0u;
    bool bad_cmsg = false;
    struct cmsghdr *cmsg;
    for (cmsg = CMSG_FIRSTHDR(&msg); cmsg != NULL; cmsg = CMSG_NXTHDR(&msg, cmsg)) {
        if (cmsg->cmsg_level == SOL_SOCKET && cmsg->cmsg_type == SCM_RIGHTS) {
            if (cmsg->cmsg_len < (socklen_t)CMSG_LEN(0)) {
                bad_cmsg = true;
                continue;
            }
            size_t data_bytes = (size_t)cmsg->cmsg_len - (size_t)CMSG_LEN(0);
            size_t nfds = data_bytes / sizeof(int);
            const uint8_t *p = (const uint8_t *)CMSG_DATA(cmsg);
            for (size_t i = 0u; i < nfds; ++i) {
                int fd = -1;
                memcpy(&fd, p + i * sizeof(int), sizeof(int));
                if (!ctrunc && !bad_cmsg && got_count < 2u && fd >= 0) {
                    got_fds[got_count++] = fd;
                } else {
                    bad_cmsg = true;
                    if (fd >= 0) {
                        (void)close(fd);
                    }
                }
            }
        }
    }
    if (ctrunc || bad_cmsg || got_count != 2u || got_fds[0] < 0 || got_fds[1] < 0) {
        if (got_fds[0] >= 0) { (void)close(got_fds[0]); }
        if (got_fds[1] >= 0) { (void)close(got_fds[1]); }
        return ZC_BRIDGE_ERR_SYS;
    }
#  if !defined(MSG_CMSG_CLOEXEC)
    (void)fcntl(got_fds[0], F_SETFD, FD_CLOEXEC);
    (void)fcntl(got_fds[1], F_SETFD, FD_CLOEXEC);
#  endif
    *out_prod_fd = (int32_t)got_fds[0];
    *out_cons_fd = (int32_t)got_fds[1];
    return ZC_BRIDGE_OK;
#endif
}

/*
 * Cross-Process Role-Isolated FD Attach (POSIX):
 *   - ZC_BRIDGE_ROLE_CONSUMER maps ONLY `prod_ro` (PROT_READ) + `cons_rw` (PROT_READ|PROT_WRITE).
 *     `prod_rw` is strictly NULL — hardware MMU denies consumer writes to producer pages!
 *   - ZC_BRIDGE_ROLE_PRODUCER maps ONLY `prod_rw` (PROT_READ|PROT_WRITE) + `cons_ro` (PROT_READ).
 *     `cons_rw` is strictly NULL — hardware MMU denies producer writes to consumer pages!
 * On ZC_BRIDGE_OK, `ch` takes ownership of `prod_fd` and `cons_fd` (closed by zc_bridge_channel_close).
 */
static inline int32_t zc_bridge_channel_attach_fds(
    ZcBridgeChannel *ch,
    int32_t prod_fd,
    int32_t cons_fd,
    ZcBridgeRole role,
    uint16_t expected_schema
) {
#if defined(_WIN32)
    (void)ch;
    (void)prod_fd;
    (void)cons_fd;
    (void)role;
    (void)expected_schema;
    return -ENOSYS;
#else
    if (ch == NULL || prod_fd < 0 || cons_fd < 0) {
        return ZC_BRIDGE_ERR_ARG;
    }
    if (role != ZC_BRIDGE_ROLE_PRODUCER && role != ZC_BRIDGE_ROLE_CONSUMER) {
        return ZC_BRIDGE_ERR_ARG;
    }

    struct stat st_p;
    struct stat st_c;
    if (fstat((int)prod_fd, &st_p) != 0 || fstat((int)cons_fd, &st_c) != 0) {
        return ZC_BRIDGE_ERR_SYS;
    }
    if (st_p.st_size <= 0 || st_c.st_size <= 0) {
        return ZC_BRIDGE_ERR_LEN;
    }

    size_t prod_bytes = (size_t)st_p.st_size;
    size_t cons_bytes = (size_t)st_c.st_size;
    size_t pg = zc_bridge_page_size();
    if (prod_bytes < (size_t)ZC_BRIDGE_DATA_OFFSET ||
        cons_bytes < sizeof(ZcBridgeConsCtrl) ||
        (prod_bytes % pg) != 0u || (cons_bytes % pg) != 0u) {
        return ZC_BRIDGE_ERR_LEN;
    }

    uint8_t *prod_rw = NULL;
    const uint8_t *prod_ro = NULL;
    uint8_t *cons_rw = NULL;
    const uint8_t *cons_ro = NULL;

    if (role == ZC_BRIDGE_ROLE_CONSUMER) {
        void *pro = mmap(NULL, prod_bytes, PROT_READ, MAP_SHARED, (int)prod_fd, 0);
        if (pro == MAP_FAILED) {
            return ZC_BRIDGE_ERR_SYS;
        }
        void *crw = mmap(NULL, cons_bytes, PROT_READ | PROT_WRITE, MAP_SHARED, (int)cons_fd, 0);
        if (crw == MAP_FAILED) {
            (void)munmap(pro, prod_bytes);
            return ZC_BRIDGE_ERR_SYS;
        }
        prod_ro = (const uint8_t *)pro;
        cons_rw = (uint8_t *)crw;
        cons_ro = (const uint8_t *)crw;
    } else {
        void *prw = mmap(NULL, prod_bytes, PROT_READ | PROT_WRITE, MAP_SHARED, (int)prod_fd, 0);
        if (prw == MAP_FAILED) {
            return ZC_BRIDGE_ERR_SYS;
        }
        void *cro = mmap(NULL, cons_bytes, PROT_READ, MAP_SHARED, (int)cons_fd, 0);
        if (cro == MAP_FAILED) {
            (void)munmap(prw, prod_bytes);
            return ZC_BRIDGE_ERR_SYS;
        }
        prod_rw = (uint8_t *)prw;
        prod_ro = (const uint8_t *)prw;
        cons_ro = (const uint8_t *)cro;
    }

    ZcBridgeProdCtrl pctrl;
    memcpy(&pctrl, prod_ro, sizeof(pctrl));
    if (pctrl.magic != ZC_BRIDGE_CTRL_MAGIC ||
        (pctrl.mode != (uint32_t)ZC_BRIDGE_MODE_SHM_TRUSTED &&
         pctrl.mode != (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED) ||
        !zc_bridge_is_pow2_u32(pctrl.slot_count) ||
        pctrl.max_payload == 0u || pctrl.max_payload > ZC_BRIDGE_MAX_PAYLOAD_LIMIT ||
        pctrl.data_offset < (uint32_t)sizeof(ZcBridgeProdCtrl) ||
        pctrl.slot_stride < (uint32_t)(sizeof(ZcBridgeMsgHdr) + (size_t)pctrl.max_payload) ||
        (size_t)pctrl.slot_count > (prod_bytes - (size_t)pctrl.data_offset) / (size_t)pctrl.slot_stride ||
        (expected_schema != 0u && pctrl.version != (uint32_t)expected_schema)) {
        if (prod_rw != NULL) { (void)munmap((void *)prod_rw, prod_bytes); }
        else if (prod_ro != NULL) { (void)munmap((void *)(uintptr_t)prod_ro, prod_bytes); }
        if (cons_rw != NULL) { (void)munmap((void *)cons_rw, cons_bytes); }
        else if (cons_ro != NULL) { (void)munmap((void *)(uintptr_t)cons_ro, cons_bytes); }
        return ZC_BRIDGE_ERR_MAGIC;
    }

    memset(ch, 0, sizeof(*ch));
    ch->prod_rw = prod_rw;
    ch->prod_ro = prod_ro;
    ch->cons_rw = cons_rw;
    ch->cons_ro = cons_ro;
    ch->prod_bytes = prod_bytes;
    ch->cons_bytes = cons_bytes;
    ch->page_size = pg;
    ch->prod_fd = prod_fd;
    ch->cons_fd = cons_fd;
    ch->mode = pctrl.mode;
    ch->backend = (uint32_t)ZC_BRIDGE_BACKEND_LINUX_MEMFD;
    ch->slot_count = pctrl.slot_count;
    ch->slot_mask = pctrl.slot_count - 1u;
    ch->slot_stride = pctrl.slot_stride;
    ch->max_payload = pctrl.max_payload;
    ch->data_offset = pctrl.data_offset;
    ch->expected_schema = (uint16_t)pctrl.version;
    ch->mmu_split_active = true;
    ch->anti_replay_enabled = (pctrl.mode == (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED);
    ch->next_seq = 1u;
    zc_bridge_fence_acq();
    return ZC_BRIDGE_OK;
#endif
}

/* Win32 Cross-Process Named FileMapping Create & Role-Isolated Attach */
static inline bool zc_bridge_format_shm_name(
    const char *base_name,
    const char *suffix,
    char out_buf[256]
) {
    if (base_name == NULL || suffix == NULL) {
        return false;
    }
    size_t blen = strlen(base_name);
    size_t slen = strlen(suffix);
    if (blen == 0u || blen + slen + 1u > 256u) {
        return false;
    }
    memcpy(out_buf, base_name, blen);
    memcpy(out_buf + blen, suffix, slen);
    out_buf[blen + slen] = '\0';
    return true;
}

static inline int32_t zc_bridge_channel_create_named(
    ZcBridgeChannel *ch,
    const char *base_name,
    ZcBridgeMode mode,
    uint32_t slot_count,
    uint32_t max_payload,
    uint16_t schema_version
) {
#if !defined(_WIN32)
    (void)ch;
    (void)base_name;
    (void)mode;
    (void)slot_count;
    (void)max_payload;
    (void)schema_version;
    return -ENOSYS;
#else
    char prod_name[256];
    char cons_name[256];
    if (ch == NULL || !zc_bridge_format_shm_name(base_name, "_prod", prod_name) ||
        !zc_bridge_format_shm_name(base_name, "_cons", cons_name)) {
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
        !zc_bridge_align_up(sizeof(ZcBridgeConsCtrl), pg, &cons_bytes)) {
        return ZC_BRIDGE_ERR_ARG;
    }

    DWORD p_hi = (DWORD)(((uint64_t)prod_bytes) >> 32);
    DWORD p_lo = (DWORD)(((uint64_t)prod_bytes) & 0xFFFFFFFFULL);
    DWORD c_hi = (DWORD)(((uint64_t)cons_bytes) >> 32);
    DWORD c_lo = (DWORD)(((uint64_t)cons_bytes) & 0xFFFFFFFFULL);

    HANDLE hp = CreateFileMappingA(INVALID_HANDLE_VALUE, NULL, PAGE_READWRITE,
                                   p_hi, p_lo, prod_name);
    HANDLE hc = CreateFileMappingA(INVALID_HANDLE_VALUE, NULL, PAGE_READWRITE,
                                   c_hi, c_lo, cons_name);
    if (hp == NULL || hc == NULL) {
        if (hp != NULL) { (void)CloseHandle(hp); }
        if (hc != NULL) { (void)CloseHandle(hc); }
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

    ch->prod_bytes = prod_bytes;
    ch->cons_bytes = cons_bytes;
    ch->page_size = pg;
    ch->mode = (uint32_t)mode;
    ch->backend = (uint32_t)ZC_BRIDGE_BACKEND_WIN32_FILEMAP;
    ch->slot_count = slot_count;
    ch->slot_mask = slot_count - 1u;
    ch->slot_stride = (uint32_t)slot_stride;
    ch->max_payload = max_payload;
    ch->data_offset = (uint32_t)ZC_BRIDGE_DATA_OFFSET;
    ch->expected_schema =
        (schema_version == 0u) ? (uint16_t)ZC_BRIDGE_SCHEMA_V1 : schema_version;
    ch->mmu_split_active = true;
    ch->anti_replay_enabled = (mode == ZC_BRIDGE_MODE_SHM_UNTRUSTED);
    ch->next_seq = 1u;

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
        zc_bridge_u64_init(&cctrl->rejected_frames, 0u);
        zc_bridge_u64_init(&cctrl->accepted_frames, 0u);
        zc_bridge_fence_rel();
    }
    return ZC_BRIDGE_OK;
#endif
}

static inline int32_t zc_bridge_channel_attach_named(
    ZcBridgeChannel *ch,
    const char *base_name,
    ZcBridgeRole role,
    uint16_t expected_schema
) {
#if !defined(_WIN32)
    (void)ch;
    (void)base_name;
    (void)role;
    (void)expected_schema;
    return -ENOSYS;
#else
    char prod_name[256];
    char cons_name[256];
    if (ch == NULL ||
        (role != ZC_BRIDGE_ROLE_PRODUCER && role != ZC_BRIDGE_ROLE_CONSUMER) ||
        !zc_bridge_format_shm_name(base_name, "_prod", prod_name) ||
        !zc_bridge_format_shm_name(base_name, "_cons", cons_name)) {
        return ZC_BRIDGE_ERR_ARG;
    }

    DWORD prod_access = (role == ZC_BRIDGE_ROLE_PRODUCER) ? FILE_MAP_ALL_ACCESS : FILE_MAP_READ;
    DWORD cons_access = (role == ZC_BRIDGE_ROLE_CONSUMER) ? FILE_MAP_ALL_ACCESS : FILE_MAP_READ;
    HANDLE hp = OpenFileMappingA(prod_access, FALSE, prod_name);
    HANDLE hc = OpenFileMappingA(cons_access, FALSE, cons_name);
    if (hp == NULL || hc == NULL) {
        if (hp != NULL) { (void)CloseHandle(hp); }
        if (hc != NULL) { (void)CloseHandle(hc); }
        return ZC_BRIDGE_ERR_SYS;
    }

    void *vp = MapViewOfFile(hp, prod_access, 0u, 0u, 0u);
    void *vc = MapViewOfFile(hc, cons_access, 0u, 0u, 0u);
    if (vp == NULL || vc == NULL) {
        if (vp != NULL) { (void)UnmapViewOfFile(vp); }
        if (vc != NULL) { (void)UnmapViewOfFile(vc); }
        (void)CloseHandle(hp);
        (void)CloseHandle(hc);
        return ZC_BRIDGE_ERR_SYS;
    }

    ZcBridgeProdCtrl pctrl;
    memcpy(&pctrl, vp, sizeof(pctrl));
    if (pctrl.magic != ZC_BRIDGE_CTRL_MAGIC ||
        (pctrl.mode != (uint32_t)ZC_BRIDGE_MODE_SHM_TRUSTED &&
         pctrl.mode != (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED) ||
        !zc_bridge_is_pow2_u32(pctrl.slot_count) ||
        pctrl.max_payload == 0u || pctrl.max_payload > ZC_BRIDGE_MAX_PAYLOAD_LIMIT ||
        (expected_schema != 0u && pctrl.version != (uint32_t)expected_schema)) {
        (void)UnmapViewOfFile(vp);
        (void)UnmapViewOfFile(vc);
        (void)CloseHandle(hp);
        (void)CloseHandle(hc);
        return ZC_BRIDGE_ERR_MAGIC;
    }

    size_t pg = zc_bridge_page_size();
    size_t prod_bytes = 0u;
    size_t cons_bytes = 0u;
    (void)zc_bridge_align_up((size_t)pctrl.data_offset +
                             (size_t)pctrl.slot_count * (size_t)pctrl.slot_stride,
                             pg, &prod_bytes);
    (void)zc_bridge_align_up(sizeof(ZcBridgeConsCtrl), pg, &cons_bytes);

    memset(ch, 0, sizeof(*ch));
    ch->prod_fd = -1;
    ch->cons_fd = -1;
    ch->win_prod_map = (void *)hp;
    ch->win_cons_map = (void *)hc;
    if (role == ZC_BRIDGE_ROLE_CONSUMER) {
        ch->prod_rw = NULL;
        ch->prod_ro = (const uint8_t *)vp;
        ch->cons_rw = (uint8_t *)vc;
        ch->cons_ro = (const uint8_t *)vc;
    } else {
        ch->prod_rw = (uint8_t *)vp;
        ch->prod_ro = (const uint8_t *)vp;
        ch->cons_rw = NULL;
        ch->cons_ro = (const uint8_t *)vc;
    }
    ch->prod_bytes = prod_bytes;
    ch->cons_bytes = cons_bytes;
    ch->page_size = pg;
    ch->mode = pctrl.mode;
    ch->backend = (uint32_t)ZC_BRIDGE_BACKEND_WIN32_FILEMAP;
    ch->slot_count = pctrl.slot_count;
    ch->slot_mask = pctrl.slot_count - 1u;
    ch->slot_stride = pctrl.slot_stride;
    ch->max_payload = pctrl.max_payload;
    ch->data_offset = pctrl.data_offset;
    ch->expected_schema = (uint16_t)pctrl.version;
    ch->mmu_split_active = true;
    ch->anti_replay_enabled = (pctrl.mode == (uint32_t)ZC_BRIDGE_MODE_SHM_UNTRUSTED);
    ch->next_seq = 1u;
    zc_bridge_fence_acq();
    return ZC_BRIDGE_OK;
#endif
}

/* =========================================================================
 * 7. Non-Inline C-ABI Export Guard for Rust / Polyglot Linking
 *    Define ZC_BRIDGE_IMPLEMENTATION in exactly ONE C translation unit.
 * ========================================================================= */

extern int32_t zc_bridge_ffi_send(
    ZcBridgeChannel *ch,
    uint32_t msg_type,
    uint16_t flags,
    const uint8_t *payload,
    uint32_t payload_len
);

extern int32_t zc_bridge_ffi_recv_trusted_copy(
    ZcBridgeChannel *ch,
    uint8_t *dst_buf,
    uint32_t dst_cap,
    ZcBridgeMsgHdr *out_hdr
);

extern int32_t zc_bridge_ffi_recv_untrusted(
    ZcBridgeChannel *ch,
    uint8_t *private_buf,
    uint32_t private_cap,
    ZcBridgeMsgHdr *out_hdr
);

extern int32_t zc_bridge_ffi_set_auth_key(
    ZcBridgeChannel *ch,
    uint64_t key1,
    uint64_t key2
);

extern int32_t zc_bridge_ffi_set_halt_key(
    ZcBridgeChannel *ch,
    const uint8_t key32[32],
    uint8_t u8_cap_domain
);

#ifdef ZC_BRIDGE_IMPLEMENTATION
int32_t zc_bridge_ffi_send(
    ZcBridgeChannel *ch,
    uint32_t msg_type,
    uint16_t flags,
    const uint8_t *payload,
    uint32_t payload_len
) {
    return zc_bridge_send(ch, msg_type, flags, payload, payload_len);
}

int32_t zc_bridge_ffi_recv_trusted_copy(
    ZcBridgeChannel *ch,
    uint8_t *dst_buf,
    uint32_t dst_cap,
    ZcBridgeMsgHdr *out_hdr
) {
    return zc_bridge_recv_trusted_copy(ch, dst_buf, dst_cap, out_hdr);
}

int32_t zc_bridge_ffi_recv_untrusted(
    ZcBridgeChannel *ch,
    uint8_t *private_buf,
    uint32_t private_cap,
    ZcBridgeMsgHdr *out_hdr
) {
    return zc_bridge_recv_untrusted(ch, private_buf, private_cap, out_hdr);
}

int32_t zc_bridge_ffi_set_auth_key(
    ZcBridgeChannel *ch,
    uint64_t key1,
    uint64_t key2
) {
    return zc_bridge_channel_set_auth_key(ch, key1, key2);
}

int32_t zc_bridge_ffi_set_halt_key(
    ZcBridgeChannel *ch,
    const uint8_t key32[32],
    uint8_t u8_cap_domain
) {
    return zc_bridge_channel_set_halt_key(ch, key32, u8_cap_domain);
}
#endif /* ZC_BRIDGE_IMPLEMENTATION */

#endif /* ZCVID_BRIDGE_SHM_H */
