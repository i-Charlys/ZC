/*
 * zcrudp_dma_wrap.h - Problem #5: Dynamic-Page Registered Page Pool State Machine,
 *                     Real ZC-HALT AEAD + Lean Pass-1 Before-Mutation & Modular 16-bit Wrap
 *
 * Grounded in zcrudp (src/nextgen.c, src/crypto.c, src/session_rx.c):
 *   1. Dynamic-Page Registered Page Pool (Tier 1 ReBAR VRAM-to-NIC DMA / Tier 2 pinned ring):
 *      - Dynamic OS page size via zcrudp_os_page_size() (sysconf(_SC_PAGESIZE) / GetSystemInfo)
 *        stored in `pool->page_size` (4 KiB, 16 KiB Apple Silicon, 64 KiB ARM64, 2 MiB hugepages)
 *      - Full 32-bit offset/len extents (`zcrudp_page_extent32_s`, 12 bytes) plus 12-byte legacy
 *        `zcrudp_page_extent_s` compat for structured concurrency ping-pong pools
 *      - Disjoint partition: free_stack |_| live_allocated |_| release_queue
 *      - DMA/protocol UAF freedom: proto_refs > 0 || io_refs > 0 -> live
 *      - Generation ABA guard: gen >= 1, wrap 65535 -> 1 skipping 0
 *      - Subextent bounds: len > 0 && (uint64_t)offset + (uint64_t)len <= (uint64_t)pool->page_size
 *   2. Real AEAD-Before-Mutation RX Guard (`zcrudp_aead_open_and_commit`):
 *      - Read-only 2048-packet sliding replay pre-check (zero mutation)
 *      - REAL ZC-HALT AEAD Verify-Before-Decrypt (`zcvid_crypto.h`)
 *      - REAL Lean-certified Pass-1 structural validation (`zc_zcv_validate` / callback)
 *      - Zero replay-state mutation + `zc_crypto_secure_zero` output scrub on ANY failure!
 *   3. Modular 16-bit Wrap-Around Comparators:
 *      - fec_seq_after: 1 <= ((a - b) mod 65536) < 32768 (strictly < 0x8000U)
 *      - ackvec_gap_ok: ((seq - expected) mod 65536) <= 32768 (<= 0x8000U)
 *      - 32-bit SACK offset validation: offset = base_offset + 1 + bit < rel_count <= 65
 *
 * Strictly C11, self-contained, zero malloc, zero float/double, zero __int128.
 */

#ifndef ZCRUDP_DMA_WRAP_H
#define ZCRUDP_DMA_WRAP_H

#include "zcvid_crypto.h"
#include "zcvid_zerocopy_validator_gen.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <unistd.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Deprecated compile-time 4K constant retained ONLY for legacy fixed-size static
 * test arrays in external harnesses; ALL runtime page pools query zcrudp_os_page_size()
 * and enforce `pool->page_size` dynamically. */
#ifndef ZCRUDP_PAGE_SIZE
#  define ZCRUDP_PAGE_SIZE 4096U
#endif

#define ZCRUDP_FALLBACK_PAGE_SIZE 4096U
#define ZCRUDP_PAGE_POOL_PAGES 64U
#define ZCRUDP_REPLAY_WINDOW 2048U
#define ZCRUDP_REPLAY_WORDS 32U

/* Query actual OS hardware page size dynamically (4K x86-64, 16K Apple Silicon/ARM64, 64K ARM64). */
static inline uint32_t zcrudp_os_page_size(void) {
#if defined(_WIN32)
  SYSTEM_INFO si;
  GetSystemInfo(&si);
  if (si.dwPageSize != 0U && (si.dwPageSize & (si.dwPageSize - 1U)) == 0U) {
    return (uint32_t)si.dwPageSize;
  }
  return ZCRUDP_FALLBACK_PAGE_SIZE;
#else
#  if defined(_SC_PAGESIZE)
  long ps = sysconf(_SC_PAGESIZE);
#  elif defined(_SC_PAGE_SIZE)
  long ps = sysconf(_SC_PAGE_SIZE);
#  else
  long ps = (long)ZCRUDP_FALLBACK_PAGE_SIZE;
#  endif
  if (ps > 0 && (unsigned long)ps <= (unsigned long)UINT32_MAX) {
    uint32_t u = (uint32_t)ps;
    if ((u & (u - 1U)) == 0U) {
      return u;
    }
  }
  return ZCRUDP_FALLBACK_PAGE_SIZE;
#endif
}

/* Legacy 12-byte extent ABI (kept intact for zcvid_structured_concurrency.h). */
typedef struct {
  uint16_t page_id;
  uint16_t offset;
  uint16_t len;
  uint16_t gen;
  uint32_t _reserved;
} zcrudp_page_extent_s;

_Static_assert(sizeof(zcrudp_page_extent_s) == 12,
               "zcrudp_page_extent_s must be 12 bytes");

/* Dynamic 32-bit offset/len extent (12 bytes; supports 4K, 16K, 64K, 2M+ pages). */
typedef struct {
  uint16_t page_id;
  uint16_t gen;
  uint32_t offset;
  uint32_t len;
} zcrudp_page_extent32_s;

_Static_assert(sizeof(zcrudp_page_extent32_s) == 12,
               "zcrudp_page_extent32_s must be 12 bytes");

typedef struct {
  uint16_t gen;
  uint16_t proto_refs;
  uint16_t io_refs;
  uint8_t allocated;
  uint8_t release_pending;
} zcrudp_page_desc_s;

_Static_assert(sizeof(zcrudp_page_desc_s) == 8,
               "zcrudp_page_desc_s must be 8 bytes");

typedef struct {
  size_t page_count;
  uint32_t page_size;
  uint32_t _pool_pad;
  zcrudp_page_desc_s descs[ZCRUDP_PAGE_POOL_PAGES];
  uint16_t free_stack[ZCRUDP_PAGE_POOL_PAGES];
  uint16_t release_queue[ZCRUDP_PAGE_POOL_PAGES];
  uint16_t free_top;
  uint16_t release_head;
  uint16_t release_tail;
  uint16_t release_count;
} zcrudp_page_pool_s;

typedef struct {
  uint64_t session_id;
  uint64_t rx_highest_nonce;
  uint64_t rx_replay_bitmap[ZCRUDP_REPLAY_WORDS];
  uint8_t rx_initialized;
  uint8_t initialized;
  uint8_t _pad[6];
} zcrudp_aead_rx_guard_s;

_Static_assert((ZCRUDP_REPLAY_WINDOW / 64U) == ZCRUDP_REPLAY_WORDS,
               "replay bitmap words must match replay window");
_Static_assert((ZCRUDP_REPLAY_WORDS & (ZCRUDP_REPLAY_WORDS - 1U)) == 0U,
               "replay bitmap words must be a power of 2");

/* =========================================================================
 * Modular 16-Bit Wrap-Around Comparators & 32-Bit SACK Mapping
 * ========================================================================= */

/**
 * @brief Portable C11 serial comparator matching zcrudp fec_seq_after(a, b):
 *        returns true iff 1 <= ((a - b) mod 65536) < 32768.
 *        Equivalent to two's-complement (int16_t)(a - b) > 0 without
 *        implementation-defined signed narrowing.
 */
static inline bool zcrudp_seq_after(uint16_t a, uint16_t b) {
  uint16_t d = (uint16_t)((unsigned)a - (unsigned)b);
  return (d != 0U) && (d < 0x8000U);
}

/**
 * @brief Portable C11 AckVec forward-gap bound matching rudp_ackvec_record:
 *        accepts 0 <= ((seq - expected) mod 65536) <= 32768 (including antipodal 0x8000U).
 */
static inline bool zcrudp_ackvec_gap_ok(uint16_t seq, uint16_t expected) {
  uint16_t gap = (uint16_t)((unsigned)seq - (unsigned)expected);
  return gap <= 0x8000U;
}

/**
 * @brief Validates a 32-bit SACK bit offset against the in-flight reliable window:
 *        offset = ((ack - tail_seq) mod 65536) + 1 + bit < rel_count <= 65.
 */
static inline bool zcrudp_sack_offset_valid(uint16_t ack, uint16_t tail_seq,
                                            uint16_t rel_count, unsigned bit) {
  if (bit >= 32U || rel_count > 65U) {
    return false;
  }
  uint32_t base_offset = (uint32_t)(uint16_t)((unsigned)ack - (unsigned)tail_seq);
  uint32_t offset = base_offset + 1U + (uint32_t)bit;
  return offset < (uint32_t)rel_count;
}

/* =========================================================================
 * Registered Page Pool State Machine (Dynamic Page Size, Generation-Guarded)
 * ========================================================================= */

static inline bool zcrudp_page_size_valid(uint32_t page_size) {
  return (page_size > 0U) && ((page_size & (page_size - 1U)) == 0U);
}

static inline void zcrudp_maybe_enqueue_page_release(zcrudp_page_pool_s *pool,
                                                     uint16_t page_id) {
  zcrudp_page_desc_s *d = &pool->descs[page_id];
  if (d->allocated && !d->release_pending && d->proto_refs == 0U &&
      d->io_refs == 0U && pool->release_count < pool->page_count) {
    d->release_pending = 1U;
    pool->release_queue[pool->release_tail] = page_id;
    pool->release_tail =
        (uint16_t)((pool->release_tail + 1U) % ZCRUDP_PAGE_POOL_PAGES);
    pool->release_count++;
  }
}

static inline int zcrudp_page_pool_init_with_page_size(zcrudp_page_pool_s *pool,
                                                       size_t page_count,
                                                       uint32_t page_size) {
  if (!pool || page_count == 0U || page_count > ZCRUDP_PAGE_POOL_PAGES ||
      !zcrudp_page_size_valid(page_size)) {
    return -1;
  }
  memset(pool, 0, sizeof(*pool));
  pool->page_count = page_count;
  pool->page_size = page_size;
  for (size_t i = 0U; i < page_count; ++i) {
    size_t rev = page_count - 1U - i;
    pool->descs[i].gen = 1U;
    pool->free_stack[i] = (uint16_t)rev;
  }
  pool->free_top = (uint16_t)page_count;
  return 0;
}

static inline int zcrudp_page_pool_init(zcrudp_page_pool_s *pool,
                                        size_t page_count) {
  return zcrudp_page_pool_init_with_page_size(pool, page_count,
                                              zcrudp_os_page_size());
}

/* 32-bit dynamic extent validation (supports 4K / 16K / 64K / 2M+ pages) */
static inline bool zcrudp_page_extent32_valid(const zcrudp_page_pool_s *pool,
                                              zcrudp_page_extent32_s extent) {
  if (!pool || pool->page_count == 0U ||
      pool->page_count > ZCRUDP_PAGE_POOL_PAGES ||
      !zcrudp_page_size_valid(pool->page_size) ||
      extent.page_id >= pool->page_count) {
    return false;
  }
  const zcrudp_page_desc_s *d = &pool->descs[extent.page_id];
  if (!d->allocated || d->release_pending || d->gen == 0U ||
      d->gen != extent.gen) {
    return false;
  }
  if (extent.len == 0U) {
    return false;
  }
  if ((uint64_t)extent.offset + (uint64_t)extent.len >
      (uint64_t)pool->page_size) {
    return false;
  }
  return true;
}

static inline int zcrudp_page_alloc32(zcrudp_page_pool_s *pool, uint32_t len,
                                      zcrudp_page_extent32_s *out_extent) {
  if (!pool || pool->page_count == 0U ||
      pool->page_count > ZCRUDP_PAGE_POOL_PAGES ||
      !zcrudp_page_size_valid(pool->page_size) || !out_extent || len == 0U ||
      len > pool->page_size) {
    return -1;
  }
  if (pool->free_top == 0U) {
    return -3;
  }
  if (pool->free_top > pool->page_count) {
    return -1;
  }
  uint16_t id = pool->free_stack[--pool->free_top];
  if (id >= pool->page_count) {
    return -1;
  }
  zcrudp_page_desc_s *d = &pool->descs[id];
  if (d->gen == 0U) {
    d->gen = 1U;
  }
  d->allocated = 1U;
  d->release_pending = 0U;
  d->proto_refs = 1U;
  d->io_refs = 0U;
  *out_extent = (zcrudp_page_extent32_s){
      .page_id = id,
      .gen = d->gen,
      .offset = 0U,
      .len = len,
  };
  return 0;
}

static inline int zcrudp_page_subextent32(const zcrudp_page_pool_s *pool,
                                          zcrudp_page_extent32_s parent,
                                          uint32_t sub_offset,
                                          uint32_t sub_len,
                                          zcrudp_page_extent32_s *out_sub) {
  if (!out_sub || !zcrudp_page_extent32_valid(pool, parent) || sub_len == 0U) {
    return -1;
  }
  if ((uint64_t)sub_offset + (uint64_t)sub_len > (uint64_t)parent.len) {
    return -1;
  }
  *out_sub = (zcrudp_page_extent32_s){
      .page_id = parent.page_id,
      .gen = parent.gen,
      .offset = parent.offset + sub_offset,
      .len = sub_len,
  };
  return 0;
}

static inline int zcrudp_page_retain_proto32(zcrudp_page_pool_s *pool,
                                             zcrudp_page_extent32_s extent) {
  if (!zcrudp_page_extent32_valid(pool, extent)) {
    return -1;
  }
  zcrudp_page_desc_s *d = &pool->descs[extent.page_id];
  if (d->proto_refs == UINT16_MAX) {
    return -3;
  }
  d->proto_refs++;
  return 0;
}

static inline int zcrudp_page_release_proto32(zcrudp_page_pool_s *pool,
                                              zcrudp_page_extent32_s extent) {
  if (!zcrudp_page_extent32_valid(pool, extent)) {
    return -1;
  }
  zcrudp_page_desc_s *d = &pool->descs[extent.page_id];
  if (d->proto_refs == 0U) {
    return -1;
  }
  d->proto_refs--;
  zcrudp_maybe_enqueue_page_release(pool, extent.page_id);
  return 0;
}

static inline int zcrudp_page_retain_io32(zcrudp_page_pool_s *pool,
                                          zcrudp_page_extent32_s extent) {
  if (!zcrudp_page_extent32_valid(pool, extent)) {
    return -1;
  }
  zcrudp_page_desc_s *d = &pool->descs[extent.page_id];
  if (d->io_refs == UINT16_MAX) {
    return -3;
  }
  d->io_refs++;
  return 0;
}

static inline int zcrudp_page_release_io32(zcrudp_page_pool_s *pool,
                                           zcrudp_page_extent32_s extent) {
  if (!zcrudp_page_extent32_valid(pool, extent)) {
    return -1;
  }
  zcrudp_page_desc_s *d = &pool->descs[extent.page_id];
  if (d->io_refs == 0U) {
    return -1;
  }
  d->io_refs--;
  zcrudp_maybe_enqueue_page_release(pool, extent.page_id);
  return 0;
}

/* Legacy 16-bit extent wrappers (now dynamically checked against pool->page_size). */
static inline bool zcrudp_page_extent_valid(const zcrudp_page_pool_s *pool,
                                            zcrudp_page_extent_s extent) {
  zcrudp_page_extent32_s e32 = {
      .page_id = extent.page_id,
      .gen = extent.gen,
      .offset = (uint32_t)extent.offset,
      .len = (uint32_t)extent.len,
  };
  return zcrudp_page_extent32_valid(pool, e32);
}

static inline int zcrudp_page_alloc(zcrudp_page_pool_s *pool, uint16_t len,
                                    zcrudp_page_extent_s *out_extent) {
  zcrudp_page_extent32_s e32;
  if (!out_extent) {
    return -1;
  }
  int rc = zcrudp_page_alloc32(pool, (uint32_t)len, &e32);
  if (rc != 0) {
    return rc;
  }
  *out_extent = (zcrudp_page_extent_s){
      .page_id = e32.page_id,
      .offset = (uint16_t)e32.offset,
      .len = (uint16_t)e32.len,
      .gen = e32.gen,
      ._reserved = 0U,
  };
  return 0;
}

static inline int zcrudp_page_subextent(const zcrudp_page_pool_s *pool,
                                        zcrudp_page_extent_s parent,
                                        uint16_t sub_offset, uint16_t sub_len,
                                        zcrudp_page_extent_s *out_sub) {
  if (!out_sub || !zcrudp_page_extent_valid(pool, parent) || sub_len == 0U) {
    return -1;
  }
  if ((uint32_t)sub_offset + (uint32_t)sub_len > (uint32_t)parent.len) {
    return -1;
  }
  *out_sub = (zcrudp_page_extent_s){
      .page_id = parent.page_id,
      .offset = (uint16_t)(parent.offset + sub_offset),
      .len = sub_len,
      .gen = parent.gen,
      ._reserved = 0U,
  };
  return 0;
}

static inline int zcrudp_page_retain_proto(zcrudp_page_pool_s *pool,
                                           zcrudp_page_extent_s extent) {
  zcrudp_page_extent32_s e32 = {
      .page_id = extent.page_id,
      .gen = extent.gen,
      .offset = (uint32_t)extent.offset,
      .len = (uint32_t)extent.len,
  };
  return zcrudp_page_retain_proto32(pool, e32);
}

static inline int zcrudp_page_release_proto(zcrudp_page_pool_s *pool,
                                            zcrudp_page_extent_s extent) {
  zcrudp_page_extent32_s e32 = {
      .page_id = extent.page_id,
      .gen = extent.gen,
      .offset = (uint32_t)extent.offset,
      .len = (uint32_t)extent.len,
  };
  return zcrudp_page_release_proto32(pool, e32);
}

static inline int zcrudp_page_retain_io(zcrudp_page_pool_s *pool,
                                        zcrudp_page_extent_s extent) {
  zcrudp_page_extent32_s e32 = {
      .page_id = extent.page_id,
      .gen = extent.gen,
      .offset = (uint32_t)extent.offset,
      .len = (uint32_t)extent.len,
  };
  return zcrudp_page_retain_io32(pool, e32);
}

static inline int zcrudp_page_release_io(zcrudp_page_pool_s *pool,
                                         zcrudp_page_extent_s extent) {
  zcrudp_page_extent32_s e32 = {
      .page_id = extent.page_id,
      .gen = extent.gen,
      .offset = (uint32_t)extent.offset,
      .len = (uint32_t)extent.len,
  };
  return zcrudp_page_release_io32(pool, e32);
}

static inline size_t zcrudp_page_pool_drain_releases(zcrudp_page_pool_s *pool,
                                                     uint16_t *out_page_ids,
                                                     size_t max_ids) {
  if (!pool) {
    return 0U;
  }
  size_t drained = 0U;
  while (pool->release_count > 0U && (!out_page_ids || drained < max_ids)) {
    uint16_t id = pool->release_queue[pool->release_head];
    pool->release_head =
        (uint16_t)((pool->release_head + 1U) % ZCRUDP_PAGE_POOL_PAGES);
    pool->release_count--;

    if (id < pool->page_count) {
      zcrudp_page_desc_s *d = &pool->descs[id];
      d->allocated = 0U;
      d->release_pending = 0U;
      d->gen = (uint16_t)(d->gen + 1U);
      if (d->gen == 0U) {
        d->gen = 1U;
      }
      if (pool->free_top < pool->page_count) {
        pool->free_stack[pool->free_top++] = id;
      }
    }
    if (out_page_ids) {
      out_page_ids[drained] = id;
    }
    drained++;
  }
  return drained;
}

static inline bool zcrudp_page_pool_check_invariants(const zcrudp_page_pool_s *pool) {
  if (!pool || pool->page_count == 0U ||
      pool->page_count > ZCRUDP_PAGE_POOL_PAGES ||
      !zcrudp_page_size_valid(pool->page_size)) {
    return false;
  }
  if ((size_t)pool->free_top > pool->page_count ||
      (size_t)pool->release_count > pool->page_count) {
    return false;
  }
  if (pool->release_head >= ZCRUDP_PAGE_POOL_PAGES ||
      pool->release_tail >= ZCRUDP_PAGE_POOL_PAGES) {
    return false;
  }
  if (((size_t)pool->release_head + (size_t)pool->release_count) %
          ZCRUDP_PAGE_POOL_PAGES !=
      (size_t)pool->release_tail) {
    return false;
  }

  uint8_t in_free[ZCRUDP_PAGE_POOL_PAGES] = {0};
  uint8_t in_rel[ZCRUDP_PAGE_POOL_PAGES] = {0};

  for (uint16_t i = 0U; i < pool->free_top; ++i) {
    uint16_t id = pool->free_stack[i];
    if (id >= pool->page_count || in_free[id] != 0U) {
      return false;
    }
    in_free[id] = 1U;
  }

  for (uint16_t k = 0U; k < pool->release_count; ++k) {
    size_t idx = ((size_t)pool->release_head + (size_t)k) %
                 ZCRUDP_PAGE_POOL_PAGES;
    uint16_t id = pool->release_queue[idx];
    if (id >= pool->page_count || in_rel[id] != 0U) {
      return false;
    }
    in_rel[id] = 1U;
  }

  size_t live_count = 0U;
  for (size_t id = 0U; id < pool->page_count; ++id) {
    const zcrudp_page_desc_s *d = &pool->descs[id];
    if (d->gen == 0U) {
      return false;
    }
    bool f = (in_free[id] != 0U);
    bool r = (in_rel[id] != 0U);
    if (f && r) {
      return false;
    }
    if (f) {
      if (d->allocated != 0U || d->release_pending != 0U ||
          d->proto_refs != 0U || d->io_refs != 0U) {
        return false;
      }
    } else if (r) {
      if (d->allocated == 0U || d->release_pending == 0U ||
          d->proto_refs != 0U || d->io_refs != 0U) {
        return false;
      }
    } else {
      if (d->allocated == 0U || d->release_pending != 0U) {
        return false;
      }
      live_count++;
    }
    if ((d->proto_refs > 0U || d->io_refs > 0U) &&
        (d->allocated == 0U || d->release_pending != 0U || f || r)) {
      return false;
    }
  }

  return (live_count + (size_t)pool->free_top + (size_t)pool->release_count) ==
         pool->page_count;
}

/* =========================================================================
 * Real ZC-HALT AEAD-Before-Mutation & Lean Pass-1 Sliding Anti-Replay Guard
 * ========================================================================= */

typedef bool (*zcrudp_pass1_validator_fn)(const uint8_t *pt, size_t pt_len,
                                          void *ctx);

/* Default Pass-1 structural validator backed by Lean-certified `zc_zcv_validate`. */
static inline bool zcrudp_pass1_zcv_validator(const uint8_t *pt, size_t pt_len,
                                              void *ctx) {
  ZcZcvView view;
  (void)ctx;
  return zc_zcv_validate(pt, pt_len, &view) == ZC_ZCV_OK;
}

static inline void zcrudp_aead_make_nonce(uint64_t session_id,
                                          uint64_t pkt_seq,
                                          uint8_t out_nonce12[12]) {
  zc_crypto_store_le64(out_nonce12 + 0U, session_id);
  zc_crypto_store_le32(out_nonce12 + 8U, (uint32_t)(pkt_seq >> 32U));
}

static inline int zcrudp_aead_guard_init(zcrudp_aead_rx_guard_s *g,
                                         uint64_t session_id) {
  if (!g) {
    return -1;
  }
  memset(g, 0, sizeof(*g));
  g->session_id = session_id;
  g->initialized = 1U;
  return 0;
}

static inline bool zcrudp_aead_replay_precheck(const zcrudp_aead_rx_guard_s *g,
                                               uint64_t pkt_seq) {
  if (g->rx_initialized != 0U && pkt_seq <= g->rx_highest_nonce) {
    uint64_t diff = g->rx_highest_nonce - pkt_seq;
    if (diff >= ZCRUDP_REPLAY_WINDOW) {
      return false;
    }
    uint32_t w = (uint32_t)((pkt_seq >> 6U) & (ZCRUDP_REPLAY_WORDS - 1U));
    uint32_t b = (uint32_t)(pkt_seq & 63U);
    if ((g->rx_replay_bitmap[w] >> b) & UINT64_C(1)) {
      return false;
    }
  }
  return true;
}

static inline void zcrudp_aead_replay_commit(zcrudp_aead_rx_guard_s *g,
                                             uint64_t pkt_seq) {
  uint32_t cur_w = (uint32_t)((pkt_seq >> 6U) & (ZCRUDP_REPLAY_WORDS - 1U));
  uint32_t cur_b = (uint32_t)(pkt_seq & 63U);
  if (g->rx_initialized == 0U) {
    g->rx_initialized = 1U;
    g->rx_highest_nonce = pkt_seq;
    memset(g->rx_replay_bitmap, 0, sizeof(g->rx_replay_bitmap));
    g->rx_replay_bitmap[cur_w] = (UINT64_C(1) << cur_b);
  } else if (pkt_seq > g->rx_highest_nonce) {
    uint64_t shift = pkt_seq - g->rx_highest_nonce;
    if (shift >= ZCRUDP_REPLAY_WINDOW) {
      memset(g->rx_replay_bitmap, 0, sizeof(g->rx_replay_bitmap));
    } else {
      for (uint64_t s = g->rx_highest_nonce + 1ULL; s < pkt_seq; ++s) {
        uint32_t w = (uint32_t)((s >> 6U) & (ZCRUDP_REPLAY_WORDS - 1U));
        uint32_t b = (uint32_t)(s & 63U);
        g->rx_replay_bitmap[w] &= ~(UINT64_C(1) << b);
      }
    }
    g->rx_replay_bitmap[cur_w] |= (UINT64_C(1) << cur_b);
    g->rx_highest_nonce = pkt_seq;
  } else {
    g->rx_replay_bitmap[cur_w] |= (UINT64_C(1) << cur_b);
  }
}

/* Seal a packet with REAL ZC-HALT AEAD bound to (session_id, pkt_seq, aad). */
static inline int zcrudp_aead_seal_packet(uint64_t session_id,
                                          const uint8_t key32[32],
                                          uint64_t pkt_seq,
                                          const uint8_t *aad,
                                          size_t aad_len,
                                          const uint8_t *pt,
                                          size_t pt_len,
                                          uint8_t *out_ct,
                                          uint8_t out_tag16[16]) {
  uint8_t nonce12[12];
  if (!key32 || !out_tag16) {
    return -1;
  }
  zcrudp_aead_make_nonce(session_id, pkt_seq, nonce12);
  return (zc_halt_seal(key32, nonce12, (uint32_t)(pkt_seq & 0xFFFFFFFFULL),
                       aad, aad_len, pt, pt_len, out_ct, out_tag16) ==
          ZC_CRYPTO_OK)
             ? 0
             : -1;
}

/*
 * Real AEAD-Before-Mutation RX open & commit:
 *   1. Read-only anti-replay pre-check (zero state mutation).
 *   2. REAL ZC-HALT AEAD Verify-Before-Decrypt (`zc_halt_open`).
 *   3. REAL Pass-1 structural validation (`pass1_fn`, defaulting to Lean-certified
 *      `zc_zcv_validate` when `pass1_fn == NULL`).
 *   4. On ANY failure: `zc_crypto_secure_zero(out_pt, ct_len)` AND zero mutation to `g`!
 *   5. Only after all 3 gates succeed: commit `pkt_seq` into the 2048-packet replay window.
 */
static inline int zcrudp_aead_open_and_commit(
    zcrudp_aead_rx_guard_s *g,
    const uint8_t key32[32],
    uint64_t pkt_seq,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *ct,
    size_t ct_len,
    const uint8_t tag16[16],
    uint8_t *out_pt,
    zcrudp_pass1_validator_fn pass1_fn,
    void *pass1_ctx) {
  uint8_t nonce12[12];
  zcrudp_pass1_validator_fn eff_pass1 =
      (pass1_fn != NULL) ? pass1_fn : zcrudp_pass1_zcv_validator;

  if (!g || g->initialized == 0U || !key32 || !tag16 ||
      (ct_len > 0U && (!ct || !out_pt))) {
    if (out_pt != NULL && ct_len > 0U) {
      zc_crypto_secure_zero(out_pt, ct_len);
    }
    return -1;
  }

  /* 1. Read-only anti-replay pre-check (zero mutation). */
  if (!zcrudp_aead_replay_precheck(g, pkt_seq)) {
    if (out_pt != NULL && ct_len > 0U) {
      zc_crypto_secure_zero(out_pt, ct_len);
    }
    return -5;
  }

  /* 2. REAL ZC-HALT AEAD verification & decryption before mutating replay state. */
  zcrudp_aead_make_nonce(g->session_id, pkt_seq, nonce12);
  if (zc_halt_open(key32, nonce12, (uint32_t)(pkt_seq & 0xFFFFFFFFULL),
                   aad, aad_len, ct, ct_len, tag16, out_pt) != ZC_CRYPTO_OK) {
    if (out_pt != NULL && ct_len > 0U) {
      zc_crypto_secure_zero(out_pt, ct_len);
    }
    return -5;
  }

  /* 3. REAL Pass-1 structural validation (zc_zcv_validate or callback) before commit. */
  if (!eff_pass1(out_pt, ct_len, pass1_ctx)) {
    if (out_pt != NULL && ct_len > 0U) {
      zc_crypto_secure_zero(out_pt, ct_len);
    }
    return -1;
  }

  /* 4. Commit 2048-packet sliding anti-replay window. */
  zcrudp_aead_replay_commit(g, pkt_seq);
  return 0;
}

/* DEPRECATED legacy boolean-flag compat wrapper (use zcrudp_aead_open_and_commit!). */
static inline int zcrudp_aead_open_before_mutate(zcrudp_aead_rx_guard_s *g,
                                                 uint64_t pkt_seq,
                                                 bool aead_tag_ok,
                                                 bool pass1_valid) {
  if (!g || g->initialized == 0U) {
    return -1;
  }
  if (!zcrudp_aead_replay_precheck(g, pkt_seq)) {
    return -5;
  }
  if (!aead_tag_ok) {
    return -5;
  }
  if (!pass1_valid) {
    return -1;
  }
  zcrudp_aead_replay_commit(g, pkt_seq);
  return 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCRUDP_DMA_WRAP_H */
