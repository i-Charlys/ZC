#ifndef ZCVID_SIM_DST_H
#define ZCVID_SIM_DST_H

/**
 * @file zcvid_sim_dst.h
 * @brief Wall 3 — TigerBeetle-Grade Deterministic Simulation Engine (DST).
 *
 * Strictly portable ISO C11:
 *   - ZERO malloc / free / alloca / <stdlib.h>
 *   - ZERO float / double (100% exact integer / ppm / Q32 arithmetic)
 *   - ZERO POSIX-only headers (portable Linux GCC/Clang, macOS ARM64, Windows MSVC/MinGW)
 *   - Strict-aliasing safe (memcpy-only byte access)
 *
 * Core mechanisms (formally modeled in `lean4/ZcvidSimDst.lean`):
 *   1. Lexicographic `(deliver_ns, seq_id)` binary min-heap virtual clock with
 *      direct idle-time jump (`now_ns = heap[0].deliver_ns`).
 *   2. Split-stream deterministic PRNG: `SplitMix64(seed)` expands into 5
 *      independent `Xoshiro256**` streams (`net_rng`, `disk_rng`, `buggify_rng`,
 *      `swarm_rng`, `app_rng`) so probes/logging never perturb fault schedules.
 *   3. Asymmetric N x N network partition bitmatrix (`ZC_SIM_MAX_NODES = 64`)
 *      with exact ppm drop, 2x-3x duplicate, deterministic bit-flip corruption,
 *      heavy-tail Pareto jitter/reordering, and optional link-rate pacing.
 *   4. Sector-epoch virtual disk separating volatile `dirty` queue from
 *      `durable` sectors (configurable 512B..4096B sectors) with `fsync`,
 *      crash torn-write / drop / commit / misdirected-write, and silent bitrot.
 *   5. Swarm Testing per-seed fault profiles, `zc_sim_buggify`, 256-entry ring
 *      flight recorder, incremental FNV-1a 64-bit trace digest, and 1-seed replay.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Configurable Compile-Time Bounds (Zero Dynamic Allocation)
 * ========================================================================= */

#define ZC_SIM_PPM_SCALE 1000000U

#ifndef ZC_SIM_MAX_NODES
#define ZC_SIM_MAX_NODES 64U
#endif

#ifndef ZC_SIM_MAX_EVENTS
#define ZC_SIM_MAX_EVENTS 2048U
#endif

#ifndef ZC_SIM_MAX_PAYLOAD
#define ZC_SIM_MAX_PAYLOAD 128U
#endif

#ifndef ZC_SIM_MAX_DISK_NODES
#define ZC_SIM_MAX_DISK_NODES 4U
#endif

#ifndef ZC_SIM_DISK_BUF_BYTES
#define ZC_SIM_DISK_BUF_BYTES 65536U
#endif

#ifndef ZC_SIM_MAX_SECTOR_BYTES
#define ZC_SIM_MAX_SECTOR_BYTES 4096U
#endif

#define ZC_SIM_MAX_SECTORS_PER_DISK (ZC_SIM_DISK_BUF_BYTES / 64U)

#ifndef ZC_SIM_MAX_DIRTY_WRITES
#define ZC_SIM_MAX_DIRTY_WRITES 8U
#endif

#define ZC_SIM_FLIGHT_CAP 256U

/* Return codes */
#define ZC_SIM_OK 0
#define ZC_SIM_ERR_ARG (-1)
#define ZC_SIM_ERR_FULL (-2)
#define ZC_SIM_ERR_EMPTY (-3)
#define ZC_SIM_ERR_CRASHED (-4)
#define ZC_SIM_ERR_BOUNDS (-5)

/* Event kinds */
#define ZC_SIM_EV_NONE 0U
#define ZC_SIM_EV_NET_PKT 1U
#define ZC_SIM_EV_TIMER 2U
#define ZC_SIM_EV_DISK_DONE 3U
#define ZC_SIM_EV_CRASH 4U
#define ZC_SIM_EV_RECOVER 5U
#define ZC_SIM_EV_CUSTOM 6U

/* Event flags */
#define ZC_SIM_FLAG_CORRUPTED 1U
#define ZC_SIM_FLAG_DUPLICATE 2U
#define ZC_SIM_FLAG_REORDERED 4U

/* Flight recorder opcodes */
#define ZC_SIM_OP_INIT 1U
#define ZC_SIM_OP_SCHED 2U
#define ZC_SIM_OP_DISPATCH 3U
#define ZC_SIM_OP_NET_DROP 4U
#define ZC_SIM_OP_NET_PART 5U
#define ZC_SIM_OP_NET_CORRUPT 6U
#define ZC_SIM_OP_NET_DUP 7U
#define ZC_SIM_OP_DISK_WRITE 8U
#define ZC_SIM_OP_DISK_FSYNC 9U
#define ZC_SIM_OP_DISK_CRASH 10U
#define ZC_SIM_OP_DISK_TEAR 11U
#define ZC_SIM_OP_DISK_BITROT 12U
#define ZC_SIM_OP_BUGGIFY 13U
#define ZC_SIM_OP_RECOVER 14U

/* Swarm feature bitmask flags */
#define ZC_SIM_SWARM_DROP (1U << 0)
#define ZC_SIM_SWARM_DUP (1U << 1)
#define ZC_SIM_SWARM_CORRUPT (1U << 2)
#define ZC_SIM_SWARM_REORDER (1U << 3)
#define ZC_SIM_SWARM_PARTITION (1U << 4)
#define ZC_SIM_SWARM_CRASH_TEAR (1U << 5)
#define ZC_SIM_SWARM_BITROT (1U << 6)
#define ZC_SIM_SWARM_BUGGIFY (1U << 7)

/* =========================================================================
 * Split-Stream Deterministic PRNG: SplitMix64 + Xoshiro256**
 * ========================================================================= */

typedef struct {
  uint64_t s[4];
} ZcSimRng;

static inline uint64_t zc_sim_rotl64(uint64_t x, uint32_t k) {
  return (x << k) | (x >> (64U - k));
}

static inline uint64_t zc_sim_splitmix64(uint64_t *state) {
  uint64_t z = (*state += 0x9E3779B97F4A7C15ULL);
  z = (z ^ (z >> 30U)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27U)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31U);
}

static inline void zc_sim_rng_seed(ZcSimRng *rng, uint64_t *sm_state) {
  rng->s[0] = zc_sim_splitmix64(sm_state);
  rng->s[1] = zc_sim_splitmix64(sm_state);
  rng->s[2] = zc_sim_splitmix64(sm_state);
  rng->s[3] = zc_sim_splitmix64(sm_state);
  if ((rng->s[0] | rng->s[1] | rng->s[2] | rng->s[3]) == 0ULL) {
    rng->s[0] = 0x9E3779B97F4A7C15ULL;
  }
}

static inline uint64_t zc_sim_rng_u64(ZcSimRng *rng) {
  const uint64_t result = zc_sim_rotl64(rng->s[1] * 5ULL, 7U) * 9ULL;
  const uint64_t t = rng->s[1] << 17U;
  rng->s[2] ^= rng->s[0];
  rng->s[3] ^= rng->s[1];
  rng->s[1] ^= rng->s[2];
  rng->s[0] ^= rng->s[3];
  rng->s[2] ^= t;
  rng->s[3] = zc_sim_rotl64(rng->s[3], 45U);
  return result;
}

/* Exact unbiased integer range [0, bound) using rejection sampling (zero float). */
static inline uint64_t zc_sim_rng_range(ZcSimRng *rng, uint64_t bound) {
  if (bound <= 1ULL) {
    return 0ULL;
  }
  const uint64_t threshold = (0ULL - bound) % bound;
  for (;;) {
    uint64_t r = zc_sim_rng_u64(rng);
    if (r >= threshold) {
      return r % bound;
    }
  }
}

/* Exact integer probability: returns true with probability ppm / 1_000_000. */
static inline bool zc_sim_rng_chance_ppm(ZcSimRng *rng, uint32_t ppm) {
  if (ppm == 0U) {
    return false;
  }
  if (ppm >= ZC_SIM_PPM_SCALE) {
    return true;
  }
  return zc_sim_rng_range(rng, (uint64_t)ZC_SIM_PPM_SCALE) < (uint64_t)ppm;
}

/* =========================================================================
 * Incremental FNV-1a 64-bit Trace Digest (Endian-Independent Little-Endian Mix)
 * ========================================================================= */

#define ZC_SIM_FNV1A_OFFSET 14695981039346656037ULL
#define ZC_SIM_FNV1A_PRIME 1099511628211ULL

static inline uint64_t zc_sim_fnv1a_byte(uint64_t h, uint8_t b) {
  h ^= (uint64_t)b;
  h *= ZC_SIM_FNV1A_PRIME;
  return h;
}

static inline uint64_t zc_sim_fnv1a_u64(uint64_t h, uint64_t v) {
  for (uint32_t i = 0U; i < 8U; ++i) {
    h = zc_sim_fnv1a_byte(h, (uint8_t)((v >> (i * 8U)) & 0xFFU));
  }
  return h;
}

static inline uint64_t zc_sim_fnv1a_u32(uint64_t h, uint32_t v) {
  for (uint32_t i = 0U; i < 4U; ++i) {
    h = zc_sim_fnv1a_byte(h, (uint8_t)((v >> (i * 8U)) & 0xFFU));
  }
  return h;
}

static inline uint64_t zc_sim_fnv1a_bytes(uint64_t h, const uint8_t *buf, size_t len) {
  if (!buf) {
    return h;
  }
  for (size_t i = 0U; i < len; ++i) {
    h = zc_sim_fnv1a_byte(h, buf[i]);
  }
  return h;
}

/* =========================================================================
 * Opt-in Keyed Dual-RNS PolyMAC Trace Commitment (BabyBear + KoalaBear)
 * Zero-DIV 2-adic Montgomery REDC (zero __int128, zero float, zero POSIX)
 * ========================================================================= */

#define ZC_SIM_PMAC_P1 2013265921U /* BabyBear: 15 * 2^27 + 1 */
#define ZC_SIM_PMAC_P2 2130706433U /* KoalaBear: 127 * 2^24 + 1 */
#define ZC_SIM_PMAC_P1_NEG_INV 0x77FFFFFFU
#define ZC_SIM_PMAC_P2_NEG_INV 0x7EFFFFFFU
#define ZC_SIM_PMAC_P1_R 268435454U
#define ZC_SIM_PMAC_P2_R 33554430U
#define ZC_SIM_PMAC_P1_R2 1172168163U
#define ZC_SIM_PMAC_P2_R2 402124772U

static inline uint32_t zc_sim_pmac_redc_p1(uint64_t x) {
  uint32_t q = (uint32_t)x * ZC_SIM_PMAC_P1_NEG_INV;
  uint32_t t = (uint32_t)((x + (uint64_t)q * (uint64_t)ZC_SIM_PMAC_P1) >> 32U);
  return (t >= ZC_SIM_PMAC_P1) ? (t - ZC_SIM_PMAC_P1) : t;
}

static inline uint32_t zc_sim_pmac_redc_p2(uint64_t x) {
  uint32_t q = (uint32_t)x * ZC_SIM_PMAC_P2_NEG_INV;
  uint32_t t = (uint32_t)((x + (uint64_t)q * (uint64_t)ZC_SIM_PMAC_P2) >> 32U);
  return (t >= ZC_SIM_PMAC_P2) ? (t - ZC_SIM_PMAC_P2) : t;
}

static inline void zc_sim_pmac_mix_bytes_(uint32_t *io_h1, uint32_t *io_h2,
                                          uint32_t k1_mont, uint32_t k2_mont,
                                          const uint8_t *buf, size_t len) {
  if (!buf || len == 0U) {
    return;
  }
  uint64_t h1 = (uint64_t)(*io_h1);
  uint64_t h2 = (uint64_t)(*io_h2);
  const uint64_t mk1 = (uint64_t)k1_mont;
  const uint64_t mk2 = (uint64_t)k2_mont;
  for (size_t i = 0U; i < len; ++i) {
    uint64_t b1 = (uint64_t)buf[i] + 1ULL;
    h1 = (uint64_t)zc_sim_pmac_redc_p1(h1 * mk1 + b1 * (uint64_t)ZC_SIM_PMAC_P1_R);
    h2 = (uint64_t)zc_sim_pmac_redc_p2(h2 * mk2 + b1 * (uint64_t)ZC_SIM_PMAC_P2_R);
  }
  *io_h1 = (uint32_t)h1;
  *io_h2 = (uint32_t)h2;
}

/* =========================================================================
 * Core Simulation Data Structures
 * ========================================================================= */

typedef struct {
  uint64_t deliver_ns;
  uint64_t seq_id;
  uint32_t tag;
  uint32_t aux;
  uint16_t src;
  uint16_t dst;
  uint16_t payload_len;
  uint8_t kind;
  uint8_t flags;
  uint8_t payload[ZC_SIM_MAX_PAYLOAD];
} ZcSimEvent;

typedef struct {
  uint32_t drop_ppm;
  uint32_t dup_ppm;
  uint32_t corrupt_ppm;
  uint32_t reorder_ppm;
  uint64_t base_latency_ns;
  uint64_t jitter_max_ns;
  uint64_t pareto_scale_ns;
  uint64_t link_rate_bps;
} ZcSimNetFaultConfig;

typedef struct {
  uint32_t tear_ppm;
  uint32_t drop_dirty_ppm;
  uint32_t bitrot_ppm;
  uint32_t misdirect_ppm;
} ZcSimDiskFaultConfig;

typedef struct {
  uint32_t feature_mask;
  uint32_t buggify_rate_ppm;
  uint64_t buggify_site_mask;
  ZcSimNetFaultConfig net;
  ZcSimDiskFaultConfig disk;
} ZcSimSwarmProfile;

typedef struct {
  uint32_t sector_id;
  uint16_t len;
  uint16_t _pad;
  uint8_t data[ZC_SIM_MAX_SECTOR_BYTES];
} ZcSimDirtyWrite;

typedef struct {
  uint32_t sector_bytes;
  uint32_t num_sectors;
  uint64_t epoch;
  uint32_t dirty_count;
  uint32_t _pad;
  uint64_t durable_epoch[ZC_SIM_MAX_SECTORS_PER_DISK];
  uint8_t durable_buf[ZC_SIM_DISK_BUF_BYTES];
  ZcSimDirtyWrite dirty[ZC_SIM_MAX_DIRTY_WRITES];
} ZcSimDisk;

typedef struct {
  uint64_t time_ns;
  uint64_t seq_id;
  uint32_t aux0;
  uint32_t aux1;
  uint16_t src;
  uint16_t dst;
  uint8_t op;
  uint8_t _pad[3];
} ZcSimFlightEntry;

typedef struct {
  uint64_t pkts_sent;
  uint64_t pkts_delivered;
  uint64_t pkts_dropped_fault;
  uint64_t pkts_dropped_partition;
  uint64_t pkts_duplicated;
  uint64_t pkts_corrupted;
  uint64_t pkts_reordered;
  uint64_t disk_writes;
  uint64_t disk_fsyncs;
  uint64_t disk_crashes;
  uint64_t disk_tears;
  uint64_t disk_dirty_drops;
  uint64_t disk_bitrots;
  uint64_t buggify_hits;
  uint64_t events_scheduled;
  uint64_t events_dispatched;
} ZcSimStats;

typedef struct {
  uint64_t master_seed;
  uint64_t now_ns;
  uint64_t next_seq_id;
  uint64_t trace_digest;

  /* Opt-in keyed Dual-RNS PolyMAC trace commitment (BabyBear + KoalaBear) */
  uint32_t polymac_h1;
  uint32_t polymac_h2;
  uint32_t polymac_k1_mont;
  uint32_t polymac_k2_mont;
  bool polymac_enabled;

  /* 5 independent Xoshiro256** streams (probes never perturb fault streams) */
  ZcSimRng net_rng;
  ZcSimRng disk_rng;
  ZcSimRng buggify_rng;
  ZcSimRng swarm_rng;
  ZcSimRng app_rng;

  uint16_t num_nodes;
  uint16_t num_disk_nodes;
  uint32_t heap_len;

  /* Node crash bitmask (up to 64 nodes) */
  uint64_t crashed_mask;

  /* Asymmetric N x N network partition bitmatrix: bit `dst` in [src] == blocked */
  uint64_t partition_blocked[ZC_SIM_MAX_NODES];

  /* Per-node serialization clock for optional link_rate_bps pacing */
  uint64_t tx_free_ns[ZC_SIM_MAX_NODES];

  /* Active fault & swarm configuration */
  ZcSimNetFaultConfig net_cfg;
  ZcSimDiskFaultConfig disk_cfg;
  ZcSimSwarmProfile swarm;
  uint64_t buggify_site_mask;

  /* 256-entry ring flight recorder */
  uint32_t flight_head;
  uint32_t flight_total;
  ZcSimFlightEntry flight[ZC_SIM_FLIGHT_CAP];

  /* Observability counters */
  ZcSimStats stats;

  /* Lexicographic (deliver_ns, seq_id) binary min-heap */
  ZcSimEvent heap[ZC_SIM_MAX_EVENTS];

  /* Sector-epoch virtual disks */
  ZcSimDisk disks[ZC_SIM_MAX_DISK_NODES];
} ZcSimWorld;

/* =========================================================================
 * Internal Flight Recorder & Trace Digest Helpers
 * ========================================================================= */

static inline void zc_sim_record(ZcSimWorld *w, uint8_t op, uint64_t seq_id,
                                 uint16_t src, uint16_t dst,
                                 uint32_t aux0, uint32_t aux1) {
  ZcSimFlightEntry *e = &w->flight[w->flight_head];
  e->time_ns = w->now_ns;
  e->seq_id = seq_id;
  e->aux0 = aux0;
  e->aux1 = aux1;
  e->src = src;
  e->dst = dst;
  e->op = op;
  e->_pad[0] = 0U;
  e->_pad[1] = 0U;
  e->_pad[2] = 0U;

  w->flight_head = (w->flight_head + 1U) & (ZC_SIM_FLIGHT_CAP - 1U);
  w->flight_total++;

  uint64_t h = w->trace_digest;
  h = zc_sim_fnv1a_byte(h, op);
  h = zc_sim_fnv1a_u64(h, w->now_ns);
  h = zc_sim_fnv1a_u64(h, seq_id);
  uint32_t endpoints = ((uint32_t)src << 16U) | (uint32_t)dst;
  h = zc_sim_fnv1a_u32(h, endpoints);
  h = zc_sim_fnv1a_u32(h, aux0);
  h = zc_sim_fnv1a_u32(h, aux1);
  w->trace_digest = h;

  if (w->polymac_enabled) {
    uint8_t rec[29];
    rec[0] = op;
    for (uint32_t i = 0U; i < 8U; ++i) {
      rec[1U + i] = (uint8_t)((w->now_ns >> (i * 8U)) & 0xFFU);
      rec[9U + i] = (uint8_t)((seq_id >> (i * 8U)) & 0xFFU);
    }
    for (uint32_t i = 0U; i < 4U; ++i) {
      rec[17U + i] = (uint8_t)((endpoints >> (i * 8U)) & 0xFFU);
      rec[21U + i] = (uint8_t)((aux0 >> (i * 8U)) & 0xFFU);
      rec[25U + i] = (uint8_t)((aux1 >> (i * 8U)) & 0xFFU);
    }
    zc_sim_pmac_mix_bytes_(&w->polymac_h1, &w->polymac_h2,
                           w->polymac_k1_mont, w->polymac_k2_mont,
                           rec, sizeof(rec));
  }
}

static inline void zc_sim_trace_mix_u64(ZcSimWorld *w, uint64_t val) {
  if (!w) {
    return;
  }
  w->trace_digest = zc_sim_fnv1a_u64(w->trace_digest, val);
  if (w->polymac_enabled) {
    uint8_t le[8];
    for (uint32_t i = 0U; i < 8U; ++i) {
      le[i] = (uint8_t)((val >> (i * 8U)) & 0xFFU);
    }
    zc_sim_pmac_mix_bytes_(&w->polymac_h1, &w->polymac_h2,
                           w->polymac_k1_mont, w->polymac_k2_mont,
                           le, sizeof(le));
  }
}

static inline void zc_sim_trace_mix_bytes(ZcSimWorld *w, const uint8_t *buf, size_t len) {
  if (!w || !buf) {
    return;
  }
  w->trace_digest = zc_sim_fnv1a_bytes(w->trace_digest, buf, len);
  if (w->polymac_enabled) {
    zc_sim_pmac_mix_bytes_(&w->polymac_h1, &w->polymac_h2,
                           w->polymac_k1_mont, w->polymac_k2_mont,
                           buf, len);
  }
}

/* Enable opt-in keyed Dual-RNS PolyMAC trace commitment (BabyBear + KoalaBear).
 * Preserves legacy FNV-1a `trace_digest` 100% intact and seeds PolyMAC with the
 * derived keys, nonces, and current `trace_digest` so init state is bound. */
static inline int zc_sim_enable_polymac_trace(ZcSimWorld *w, uint64_t key1, uint64_t key2) {
  if (!w) {
    return ZC_SIM_ERR_ARG;
  }
  uint32_t k1 = (uint32_t)((key1 % (uint64_t)(ZC_SIM_PMAC_P1 - 2U)) + 2U);
  uint32_t k2 = (uint32_t)((key2 % (uint64_t)(ZC_SIM_PMAC_P2 - 2U)) + 2U);
  uint32_t n1 = (uint32_t)(((key1 ^ 0x9E3779B97F4A7C15ULL) %
                            (uint64_t)(ZC_SIM_PMAC_P1 - 1U)) + 1U);
  uint32_t n2 = (uint32_t)(((key2 ^ 0xBF58476D1CE4E5B9ULL) %
                            (uint64_t)(ZC_SIM_PMAC_P2 - 1U)) + 1U);
  w->polymac_k1_mont = zc_sim_pmac_redc_p1((uint64_t)k1 * (uint64_t)ZC_SIM_PMAC_P1_R2);
  w->polymac_k2_mont = zc_sim_pmac_redc_p2((uint64_t)k2 * (uint64_t)ZC_SIM_PMAC_P2_R2);
  w->polymac_h1 = n1;
  w->polymac_h2 = n2;
  w->polymac_enabled = true;

  uint8_t init_le[8];
  for (uint32_t i = 0U; i < 8U; ++i) {
    init_le[i] = (uint8_t)((w->trace_digest >> (i * 8U)) & 0xFFU);
  }
  zc_sim_pmac_mix_bytes_(&w->polymac_h1, &w->polymac_h2,
                         w->polymac_k1_mont, w->polymac_k2_mont,
                         init_le, sizeof(init_le));
  return ZC_SIM_OK;
}

/* =========================================================================
 * World Initialization & Swarm Testing Fault Profile Generator
 * ========================================================================= */

static inline int zc_sim_world_init(ZcSimWorld *w, uint64_t seed, uint16_t num_nodes) {
  if (!w || num_nodes == 0U || num_nodes > ZC_SIM_MAX_NODES) {
    return ZC_SIM_ERR_ARG;
  }

  /* Reset metadata & active state cleanly without touching unused disks/heap */
  w->master_seed = seed;
  w->now_ns = 0ULL;
  w->next_seq_id = 1ULL;
  w->trace_digest = ZC_SIM_FNV1A_OFFSET;
  w->polymac_h1 = 0U;
  w->polymac_h2 = 0U;
  w->polymac_k1_mont = 0U;
  w->polymac_k2_mont = 0U;
  w->polymac_enabled = false;

  uint64_t sm = seed;
  zc_sim_rng_seed(&w->net_rng, &sm);
  zc_sim_rng_seed(&w->disk_rng, &sm);
  zc_sim_rng_seed(&w->buggify_rng, &sm);
  zc_sim_rng_seed(&w->swarm_rng, &sm);
  zc_sim_rng_seed(&w->app_rng, &sm);

  w->num_nodes = num_nodes;
  w->num_disk_nodes =
      (num_nodes < (uint16_t)ZC_SIM_MAX_DISK_NODES)
          ? num_nodes
          : (uint16_t)ZC_SIM_MAX_DISK_NODES;
  w->heap_len = 0U;
  w->crashed_mask = 0ULL;

  memset(w->partition_blocked, 0, sizeof(w->partition_blocked));
  memset(w->tx_free_ns, 0, sizeof(w->tx_free_ns));
  memset(&w->net_cfg, 0, sizeof(w->net_cfg));
  memset(&w->disk_cfg, 0, sizeof(w->disk_cfg));
  memset(&w->swarm, 0, sizeof(w->swarm));
  w->buggify_site_mask = UINT64_MAX; /* All sites eligible by default */

  w->flight_head = 0U;
  w->flight_total = 0U;
  memset(w->flight, 0, sizeof(w->flight));
  memset(&w->stats, 0, sizeof(w->stats));

  for (uint16_t n = 0U; n < w->num_disk_nodes; ++n) {
    w->disks[n].sector_bytes = 512U;
    w->disks[n].num_sectors = ZC_SIM_DISK_BUF_BYTES / 512U;
    w->disks[n].epoch = 0ULL;
    w->disks[n].dirty_count = 0U;
    w->disks[n]._pad = 0U;
    memset(w->disks[n].durable_epoch, 0, sizeof(w->disks[n].durable_epoch));
    memset(w->disks[n].durable_buf, 0, sizeof(w->disks[n].durable_buf));
  }

  zc_sim_record(w, ZC_SIM_OP_INIT, 0ULL, num_nodes, w->num_disk_nodes,
                (uint32_t)(seed & 0xFFFFFFFFULL), (uint32_t)(seed >> 32U));
  return ZC_SIM_OK;
}

/* Swarm Testing (Groce et al. / TigerBeetle): deterministically samples a distinct
 * per-seed subset of fault features and intensity rates from `swarm_rng`. */
static inline int zc_sim_world_init_swarm(ZcSimWorld *w, uint64_t seed, uint16_t num_nodes) {
  int rc = zc_sim_world_init(w, seed, num_nodes);
  if (rc != ZC_SIM_OK) {
    return rc;
  }

  uint32_t mask = (uint32_t)(zc_sim_rng_u64(&w->swarm_rng) & 0xFFU);
  if (mask == 0U) {
    mask = ZC_SIM_SWARM_DROP | ZC_SIM_SWARM_REORDER;
  }
  w->swarm.feature_mask = mask;
  w->swarm.buggify_site_mask = zc_sim_rng_u64(&w->swarm_rng);
  if (w->swarm.buggify_site_mask == 0ULL) {
    w->swarm.buggify_site_mask = 0x5555555555555555ULL;
  }
  w->buggify_site_mask = w->swarm.buggify_site_mask;

  /* Network Swarm parameters (exact integer ppm & ns) */
  w->net_cfg.base_latency_ns =
      200000ULL + zc_sim_rng_range(&w->swarm_rng, 4800000ULL); /* 0.2ms..5ms */
  w->net_cfg.jitter_max_ns =
      100000ULL + zc_sim_rng_range(&w->swarm_rng, 4900000ULL); /* 0.1ms..5ms */
  w->net_cfg.drop_ppm =
      (mask & ZC_SIM_SWARM_DROP)
          ? (uint32_t)(10000U + zc_sim_rng_range(&w->swarm_rng, 290001U)) /* 1%..30% */
          : 0U;
  w->net_cfg.dup_ppm =
      (mask & ZC_SIM_SWARM_DUP)
          ? (uint32_t)(5000U + zc_sim_rng_range(&w->swarm_rng, 145001U)) /* 0.5%..15% */
          : 0U;
  w->net_cfg.corrupt_ppm =
      (mask & ZC_SIM_SWARM_CORRUPT)
          ? (uint32_t)(1000U + zc_sim_rng_range(&w->swarm_rng, 49001U)) /* 0.1%..5% */
          : 0U;
  w->net_cfg.reorder_ppm =
      (mask & ZC_SIM_SWARM_REORDER)
          ? (uint32_t)(20000U + zc_sim_rng_range(&w->swarm_rng, 280001U)) /* 2%..30% */
          : 0U;
  w->net_cfg.pareto_scale_ns =
      (mask & ZC_SIM_SWARM_REORDER)
          ? (500000ULL + zc_sim_rng_range(&w->swarm_rng, 2500000ULL))
          : 0ULL;
  w->net_cfg.link_rate_bps = 0ULL;

  /* Disk Swarm parameters */
  w->disk_cfg.tear_ppm =
      (mask & ZC_SIM_SWARM_CRASH_TEAR)
          ? (uint32_t)(150000U + zc_sim_rng_range(&w->swarm_rng, 550001U)) /* 15%..70% */
          : 0U;
  w->disk_cfg.drop_dirty_ppm =
      (mask & ZC_SIM_SWARM_CRASH_TEAR)
          ? (uint32_t)(100000U + zc_sim_rng_range(&w->swarm_rng, 400001U)) /* 10%..50% */
          : 500000U;
  w->disk_cfg.bitrot_ppm =
      (mask & ZC_SIM_SWARM_BITROT)
          ? (uint32_t)(100U + zc_sim_rng_range(&w->swarm_rng, 9901U)) /* 0.01%..1% */
          : 0U;
  w->disk_cfg.misdirect_ppm = 0U;

  w->swarm.buggify_rate_ppm =
      (mask & ZC_SIM_SWARM_BUGGIFY)
          ? (uint32_t)(10000U + zc_sim_rng_range(&w->swarm_rng, 90001U)) /* 1%..10% */
          : 0U;
  w->swarm.net = w->net_cfg;
  w->swarm.disk = w->disk_cfg;

  zc_sim_trace_mix_u64(w, (uint64_t)mask);
  zc_sim_trace_mix_u64(w, w->swarm.buggify_site_mask);
  return ZC_SIM_OK;
}

/* =========================================================================
 * Lexicographic (deliver_ns, seq_id) Binary Min-Heap & Virtual Clock
 * ========================================================================= */

static inline bool zc_sim_event_less(const ZcSimEvent *a, const ZcSimEvent *b) {
  return (a->deliver_ns < b->deliver_ns) ||
         (a->deliver_ns == b->deliver_ns && a->seq_id < b->seq_id);
}

static inline void zc_sim_heap_swap(ZcSimEvent *a, ZcSimEvent *b) {
  ZcSimEvent tmp = *a;
  *a = *b;
  *b = tmp;
}

static inline int zc_sim_schedule_event(ZcSimWorld *w, uint64_t delay_ns,
                                        uint8_t kind, uint16_t src, uint16_t dst,
                                        uint32_t tag, uint32_t aux, uint8_t flags,
                                        const uint8_t *payload, uint16_t payload_len) {
  if (!w) {
    return ZC_SIM_ERR_ARG;
  }
  if (payload_len > ZC_SIM_MAX_PAYLOAD || (payload_len > 0U && !payload)) {
    return ZC_SIM_ERR_ARG;
  }
  if (w->heap_len >= ZC_SIM_MAX_EVENTS) {
    return ZC_SIM_ERR_FULL;
  }

  uint64_t deliver_ns =
      (delay_ns > UINT64_MAX - w->now_ns) ? UINT64_MAX : (w->now_ns + delay_ns);
  uint64_t seq = w->next_seq_id++;

  uint32_t idx = w->heap_len++;
  ZcSimEvent *ev = &w->heap[idx];
  ev->deliver_ns = deliver_ns;
  ev->seq_id = seq;
  ev->tag = tag;
  ev->aux = aux;
  ev->src = src;
  ev->dst = dst;
  ev->payload_len = payload_len;
  ev->kind = kind;
  ev->flags = flags;
  if (payload_len > 0U) {
    memcpy(ev->payload, payload, (size_t)payload_len);
  }

  /* Sift-up preserving min-heap order under lexicographic (deliver_ns, seq_id) */
  while (idx > 0U) {
    uint32_t parent = (idx - 1U) >> 1U;
    if (zc_sim_event_less(&w->heap[idx], &w->heap[parent])) {
      zc_sim_heap_swap(&w->heap[idx], &w->heap[parent]);
      idx = parent;
    } else {
      break;
    }
  }

  w->stats.events_scheduled++;
  zc_sim_record(w, ZC_SIM_OP_SCHED, seq, src, dst, tag, (uint32_t)kind);
  return ZC_SIM_OK;
}

static inline int zc_sim_schedule_timer(ZcSimWorld *w, uint16_t node,
                                        uint64_t delay_ns, uint32_t tag, uint32_t aux) {
  if (!w || node >= w->num_nodes) {
    return ZC_SIM_ERR_ARG;
  }
  return zc_sim_schedule_event(w, delay_ns, ZC_SIM_EV_TIMER, node, node,
                               tag, aux, 0U, NULL, 0U);
}

static inline bool zc_sim_peek_next_ns(const ZcSimWorld *w, uint64_t *out_ns) {
  if (!w || w->heap_len == 0U) {
    return false;
  }
  if (out_ns) {
    *out_ns = w->heap[0].deliver_ns;
  }
  return true;
}

/* Pops unique minimum event and idle-jumps `now_ns` directly to `ev.deliver_ns`. */
static inline int zc_sim_step(ZcSimWorld *w, ZcSimEvent *out_ev) {
  if (!w || !out_ev) {
    return ZC_SIM_ERR_ARG;
  }
  if (w->heap_len == 0U) {
    return ZC_SIM_ERR_EMPTY;
  }

  *out_ev = w->heap[0];
  w->heap_len--;
  if (w->heap_len > 0U) {
    w->heap[0] = w->heap[w->heap_len];
    uint32_t idx = 0U;
    for (;;) {
      uint32_t left = (idx << 1U) + 1U;
      uint32_t right = left + 1U;
      uint32_t smallest = idx;
      if (left < w->heap_len && zc_sim_event_less(&w->heap[left], &w->heap[smallest])) {
        smallest = left;
      }
      if (right < w->heap_len && zc_sim_event_less(&w->heap[right], &w->heap[smallest])) {
        smallest = right;
      }
      if (smallest != idx) {
        zc_sim_heap_swap(&w->heap[idx], &w->heap[smallest]);
        idx = smallest;
      } else {
        break;
      }
    }
  }

  /* Virtual clock idle jump (monotone by ZcvidSimDst.virtual_clock_monotone) */
  if (out_ev->deliver_ns > w->now_ns) {
    w->now_ns = out_ev->deliver_ns;
  }

  w->stats.events_dispatched++;
  if (out_ev->kind == ZC_SIM_EV_NET_PKT) {
    w->stats.pkts_delivered++;
  }
  zc_sim_record(w, ZC_SIM_OP_DISPATCH, out_ev->seq_id, out_ev->src, out_ev->dst,
                out_ev->tag, (uint32_t)out_ev->payload_len);
  return ZC_SIM_OK;
}

static inline int zc_sim_advance_to(ZcSimWorld *w, uint64_t target_ns) {
  if (!w) {
    return ZC_SIM_ERR_ARG;
  }
  if (target_ns < w->now_ns) {
    return ZC_SIM_ERR_ARG;
  }
  if (w->heap_len > 0U && w->heap[0].deliver_ns < target_ns) {
    w->now_ns = w->heap[0].deliver_ns;
    return ZC_SIM_OK;
  }
  w->now_ns = target_ns;
  return ZC_SIM_OK;
}

/* =========================================================================
 * Asymmetric N x N Network Partition Bitmatrix & Fault-Injecting Send
 * ========================================================================= */

static inline int zc_sim_net_partition_dir(ZcSimWorld *w, uint16_t src, uint16_t dst,
                                           bool blocked) {
  if (!w || src >= w->num_nodes || dst >= w->num_nodes) {
    return ZC_SIM_ERR_ARG;
  }
  uint64_t bit = 1ULL << (uint32_t)dst;
  if (blocked) {
    w->partition_blocked[src] |= bit;
  } else {
    w->partition_blocked[src] &= ~bit;
  }
  zc_sim_record(w, ZC_SIM_OP_NET_PART, w->next_seq_id, src, dst, blocked ? 1U : 0U, 0U);
  return ZC_SIM_OK;
}

static inline int zc_sim_net_partition_sym(ZcSimWorld *w, uint16_t a, uint16_t b,
                                           bool blocked) {
  int rc1 = zc_sim_net_partition_dir(w, a, b, blocked);
  if (rc1 != ZC_SIM_OK) {
    return rc1;
  }
  return zc_sim_net_partition_dir(w, b, a, blocked);
}

static inline int zc_sim_net_isolate(ZcSimWorld *w, uint16_t node, bool isolated) {
  if (!w || node >= w->num_nodes) {
    return ZC_SIM_ERR_ARG;
  }
  for (uint16_t other = 0U; other < w->num_nodes; ++other) {
    if (other != node) {
      int rc = zc_sim_net_partition_sym(w, node, other, isolated);
      if (rc != ZC_SIM_OK) {
        return rc;
      }
    }
  }
  return ZC_SIM_OK;
}

static inline void zc_sim_net_heal_all(ZcSimWorld *w) {
  if (!w) {
    return;
  }
  memset(w->partition_blocked, 0, sizeof(w->partition_blocked));
  zc_sim_record(w, ZC_SIM_OP_NET_PART, w->next_seq_id, 0U, 0U, 0U, 0xFFFFU);
}

static inline bool zc_sim_net_is_blocked(const ZcSimWorld *w, uint16_t src, uint16_t dst) {
  if (!w || src >= w->num_nodes || dst >= w->num_nodes) {
    return true;
  }
  return (w->partition_blocked[src] & (1ULL << (uint32_t)dst)) != 0ULL;
}

/* Exact integer heavy-tail Pareto-like delay sampler (zero float). */
static inline uint64_t zc_sim_sample_net_delay_ns(ZcSimWorld *w, uint16_t src,
                                                  uint16_t payload_len,
                                                  bool *out_reordered) {
  static const uint32_t pareto_lut[16] = {
      1U, 1U, 1U, 2U, 2U, 3U, 4U, 6U,
      8U, 12U, 16U, 24U, 32U, 48U, 64U, 128U
  };

  uint64_t delay = w->net_cfg.base_latency_ns;
  if (w->net_cfg.jitter_max_ns > 0ULL) {
    delay += zc_sim_rng_range(&w->net_rng, w->net_cfg.jitter_max_ns + 1ULL);
  }

  bool reordered = false;
  if (w->net_cfg.reorder_ppm > 0U &&
      zc_sim_rng_chance_ppm(&w->net_rng, w->net_cfg.reorder_ppm)) {
    reordered = true;
    uint32_t idx = (uint32_t)(zc_sim_rng_u64(&w->net_rng) & 15U);
    uint64_t scale =
        (w->net_cfg.pareto_scale_ns > 0ULL) ? w->net_cfg.pareto_scale_ns : 1000000ULL;
    delay += (uint64_t)pareto_lut[idx] * scale;
  }

  if (w->net_cfg.link_rate_bps > 0ULL && payload_len > 0U) {
    uint64_t ser_ns =
        ((uint64_t)payload_len * 1000000000ULL) / w->net_cfg.link_rate_bps;
    uint64_t start_ns = (w->tx_free_ns[src] > w->now_ns) ? w->tx_free_ns[src] : w->now_ns;
    uint64_t queue_wait = start_ns - w->now_ns;
    w->tx_free_ns[src] = start_ns + ser_ns;
    delay += queue_wait + ser_ns;
  }

  if (out_reordered) {
    *out_reordered = reordered;
  }
  return delay;
}

/* Returns number of packet copies scheduled (0..3), or negative error code. */
static inline int zc_sim_net_send(ZcSimWorld *w, uint16_t src, uint16_t dst,
                                  uint32_t tag, const uint8_t *payload,
                                  uint16_t payload_len) {
  if (!w || src >= w->num_nodes || dst >= w->num_nodes) {
    return ZC_SIM_ERR_ARG;
  }
  if (payload_len > ZC_SIM_MAX_PAYLOAD || (payload_len > 0U && !payload)) {
    return ZC_SIM_ERR_ARG;
  }

  w->stats.pkts_sent++;

  /* Crashed sender or receiver cannot transmit/receive */
  if (((w->crashed_mask >> (uint32_t)src) & 1ULL) != 0ULL ||
      ((w->crashed_mask >> (uint32_t)dst) & 1ULL) != 0ULL) {
    w->stats.pkts_dropped_fault++;
    zc_sim_record(w, ZC_SIM_OP_NET_DROP, w->next_seq_id, src, dst, tag, 1U);
    return 0;
  }

  /* Asymmetric partition bitmatrix check */
  if (zc_sim_net_is_blocked(w, src, dst)) {
    w->stats.pkts_dropped_partition++;
    zc_sim_record(w, ZC_SIM_OP_NET_DROP, w->next_seq_id, src, dst, tag, 2U);
    return 0;
  }

  /* Exact ppm drop injection */
  if (zc_sim_rng_chance_ppm(&w->net_rng, w->net_cfg.drop_ppm)) {
    w->stats.pkts_dropped_fault++;
    zc_sim_record(w, ZC_SIM_OP_NET_DROP, w->next_seq_id, src, dst, tag, 3U);
    return 0;
  }

  /* Exact ppm duplicate injection (2x or 3x) */
  uint32_t copies = 1U;
  if (zc_sim_rng_chance_ppm(&w->net_rng, w->net_cfg.dup_ppm)) {
    copies = 2U + (uint32_t)(zc_sim_rng_u64(&w->net_rng) & 1ULL);
    w->stats.pkts_duplicated += (uint64_t)(copies - 1U);
    zc_sim_record(w, ZC_SIM_OP_NET_DUP, w->next_seq_id, src, dst, tag, copies);
  }

  int scheduled = 0;
  for (uint32_t c = 0U; c < copies; ++c) {
    uint8_t tmp[ZC_SIM_MAX_PAYLOAD];
    if (payload_len > 0U) {
      memcpy(tmp, payload, (size_t)payload_len);
    }

    uint8_t flags = (c > 0U) ? (uint8_t)ZC_SIM_FLAG_DUPLICATE : 0U;
    if (payload_len > 0U && zc_sim_rng_chance_ppm(&w->net_rng, w->net_cfg.corrupt_ppm)) {
      uint32_t byte_idx = (uint32_t)zc_sim_rng_range(&w->net_rng, (uint64_t)payload_len);
      uint32_t bit_idx = (uint32_t)(zc_sim_rng_u64(&w->net_rng) & 7U);
      tmp[byte_idx] ^= (uint8_t)(1U << bit_idx);
      flags |= (uint8_t)ZC_SIM_FLAG_CORRUPTED;
      w->stats.pkts_corrupted++;
      zc_sim_record(w, ZC_SIM_OP_NET_CORRUPT, w->next_seq_id, src, dst,
                    byte_idx, bit_idx);
    }

    bool reordered = false;
    uint64_t delay_ns = zc_sim_sample_net_delay_ns(w, src, payload_len, &reordered);
    if (reordered) {
      flags |= (uint8_t)ZC_SIM_FLAG_REORDERED;
      w->stats.pkts_reordered++;
    }

    int rc = zc_sim_schedule_event(w, delay_ns, ZC_SIM_EV_NET_PKT, src, dst,
                                   tag, c, flags, payload_len > 0U ? tmp : NULL,
                                   payload_len);
    if (rc != ZC_SIM_OK) {
      return (scheduled > 0) ? scheduled : rc;
    }
    scheduled++;
  }
  return scheduled;
}

/* =========================================================================
 * TigerBeetle-Grade Sector-Epoch Virtual Disk + Crash Torn-Write / Bitrot
 * ========================================================================= */

static inline bool zc_sim_node_is_crashed(const ZcSimWorld *w, uint16_t node) {
  if (!w || node >= w->num_nodes) {
    return true;
  }
  return ((w->crashed_mask >> (uint32_t)node) & 1ULL) != 0ULL;
}

static inline int zc_sim_disk_configure(ZcSimWorld *w, uint16_t node,
                                        uint32_t sector_bytes, uint32_t num_sectors) {
  if (!w || node >= w->num_disk_nodes) {
    return ZC_SIM_ERR_ARG;
  }
  if (sector_bytes < 64U || sector_bytes > ZC_SIM_MAX_SECTOR_BYTES ||
      (sector_bytes & (sector_bytes - 1U)) != 0U) {
    return ZC_SIM_ERR_ARG;
  }
  uint32_t max_sectors = ZC_SIM_DISK_BUF_BYTES / sector_bytes;
  if (num_sectors == 0U || num_sectors > max_sectors ||
      num_sectors > ZC_SIM_MAX_SECTORS_PER_DISK) {
    return ZC_SIM_ERR_ARG;
  }
  ZcSimDisk *d = &w->disks[node];
  d->sector_bytes = sector_bytes;
  d->num_sectors = num_sectors;
  d->dirty_count = 0U;
  d->epoch = 0ULL;
  memset(d->durable_epoch, 0, sizeof(d->durable_epoch));
  memset(d->durable_buf, 0, sizeof(d->durable_buf));
  return ZC_SIM_OK;
}

/* Appends volatile write to dirty queue (durable sectors untouched until fsync). */
static inline int zc_sim_disk_write(ZcSimWorld *w, uint16_t node, uint32_t sector_id,
                                    const uint8_t *data, uint16_t len) {
  if (!w || node >= w->num_disk_nodes || !data || len == 0U) {
    return ZC_SIM_ERR_ARG;
  }
  if (zc_sim_node_is_crashed(w, node)) {
    return ZC_SIM_ERR_CRASHED;
  }
  ZcSimDisk *d = &w->disks[node];
  if (sector_id >= d->num_sectors || (uint32_t)len > d->sector_bytes) {
    return ZC_SIM_ERR_BOUNDS;
  }
  if (d->dirty_count >= ZC_SIM_MAX_DIRTY_WRITES) {
    return ZC_SIM_ERR_FULL;
  }

  ZcSimDirtyWrite *dw = &d->dirty[d->dirty_count++];
  dw->sector_id = sector_id;
  dw->len = len;
  dw->_pad = 0U;
  memcpy(dw->data, data, (size_t)len);

  w->stats.disk_writes++;
  zc_sim_record(w, ZC_SIM_OP_DISK_WRITE, w->next_seq_id, node, node,
                sector_id, (uint32_t)len);
  return ZC_SIM_OK;
}

/* Flushes all volatile dirty writes to durable storage & advances disk epoch. */
static inline int zc_sim_disk_fsync(ZcSimWorld *w, uint16_t node) {
  if (!w || node >= w->num_disk_nodes) {
    return ZC_SIM_ERR_ARG;
  }
  if (zc_sim_node_is_crashed(w, node)) {
    return ZC_SIM_ERR_CRASHED;
  }
  ZcSimDisk *d = &w->disks[node];
  d->epoch++;
  for (uint32_t i = 0U; i < d->dirty_count; ++i) {
    const ZcSimDirtyWrite *dw = &d->dirty[i];
    if (dw->sector_id < d->num_sectors && (uint32_t)dw->len <= d->sector_bytes) {
      size_t off = (size_t)dw->sector_id * (size_t)d->sector_bytes;
      memcpy(d->durable_buf + off, dw->data, (size_t)dw->len);
      d->durable_epoch[dw->sector_id] = d->epoch;
    }
  }
  uint32_t flushed = d->dirty_count;
  d->dirty_count = 0U;
  w->stats.disk_fsyncs++;
  zc_sim_record(w, ZC_SIM_OP_DISK_FSYNC, w->next_seq_id, node, node,
                flushed, (uint32_t)(d->epoch & 0xFFFFFFFFULL));
  return ZC_SIM_OK;
}

/* Reads latest pending dirty write (if present) or durable sector. Optional silent bitrot. */
static inline int zc_sim_disk_read(ZcSimWorld *w, uint16_t node, uint32_t sector_id,
                                   uint8_t *out_buf, uint16_t len) {
  if (!w || node >= w->num_disk_nodes || !out_buf || len == 0U) {
    return ZC_SIM_ERR_ARG;
  }
  if (zc_sim_node_is_crashed(w, node)) {
    return ZC_SIM_ERR_CRASHED;
  }
  ZcSimDisk *d = &w->disks[node];
  if (sector_id >= d->num_sectors || (uint32_t)len > d->sector_bytes) {
    return ZC_SIM_ERR_BOUNDS;
  }

  /* Start with durable sector bytes */
  size_t off = (size_t)sector_id * (size_t)d->sector_bytes;
  memcpy(out_buf, d->durable_buf + off, (size_t)len);

  /* Overlay any pending un-fsynced dirty writes to this sector in order */
  for (uint32_t i = 0U; i < d->dirty_count; ++i) {
    if (d->dirty[i].sector_id == sector_id) {
      uint16_t copy_len = (d->dirty[i].len < len) ? d->dirty[i].len : len;
      memcpy(out_buf, d->dirty[i].data, (size_t)copy_len);
    }
  }

  /* Optional silent bitrot injection on read */
  if (w->disk_cfg.bitrot_ppm > 0U &&
      zc_sim_rng_chance_ppm(&w->disk_rng, w->disk_cfg.bitrot_ppm)) {
    uint32_t byte_idx = (uint32_t)zc_sim_rng_range(&w->disk_rng, (uint64_t)len);
    uint32_t bit_idx = (uint32_t)(zc_sim_rng_u64(&w->disk_rng) & 7U);
    out_buf[byte_idx] ^= (uint8_t)(1U << bit_idx);
    w->stats.disk_bitrots++;
    zc_sim_record(w, ZC_SIM_OP_DISK_BITROT, w->next_seq_id, node, node,
                  sector_id, byte_idx);
  }
  return ZC_SIM_OK;
}

/* Simulates power-loss crash of `node`:
 *   - Every fsynced clean sector (no pending dirty write) survives 100% intact
 *     (matching `ZcvidSimDst.crash_preserves_clean_sectors`).
 *   - Each pending un-fsynced dirty write independently drops, commits whole,
 *     or tears (random prefix 1..len-1 bytes written over old durable sector!). */
static inline int zc_sim_node_crash(ZcSimWorld *w, uint16_t node) {
  if (!w || node >= w->num_nodes) {
    return ZC_SIM_ERR_ARG;
  }
  w->crashed_mask |= (1ULL << (uint32_t)node);
  w->stats.disk_crashes++;

  if (node < w->num_disk_nodes) {
    ZcSimDisk *d = &w->disks[node];
    d->epoch++;
    uint32_t pending = d->dirty_count;
    for (uint32_t i = 0U; i < pending; ++i) {
      const ZcSimDirtyWrite *dw = &d->dirty[i];
      uint32_t target_sec = dw->sector_id;
      if (target_sec >= d->num_sectors || dw->len == 0U ||
          (uint32_t)dw->len > d->sector_bytes) {
        continue;
      }

      /* Optional misdirected write only if explicitly configured */
      if (w->disk_cfg.misdirect_ppm > 0U && d->num_sectors > 1U &&
          zc_sim_rng_chance_ppm(&w->disk_rng, w->disk_cfg.misdirect_ppm)) {
        target_sec = (uint32_t)zc_sim_rng_range(&w->disk_rng, (uint64_t)d->num_sectors);
      }

      uint32_t roll = (uint32_t)zc_sim_rng_range(&w->disk_rng, (uint64_t)ZC_SIM_PPM_SCALE);
      size_t off = (size_t)target_sec * (size_t)d->sector_bytes;
      if (roll < w->disk_cfg.tear_ppm && dw->len > 1U) {
        /* Torn write: partial prefix [1, len - 1] overwrites durable sector */
        uint32_t prefix =
            1U + (uint32_t)zc_sim_rng_range(&w->disk_rng, (uint64_t)(dw->len - 1U));
        memcpy(d->durable_buf + off, dw->data, (size_t)prefix);
        d->durable_epoch[target_sec] = d->epoch;
        w->stats.disk_tears++;
        zc_sim_record(w, ZC_SIM_OP_DISK_TEAR, w->next_seq_id, node, node,
                      target_sec, prefix);
      } else if (roll < w->disk_cfg.tear_ppm + w->disk_cfg.drop_dirty_ppm) {
        /* Dropped un-fsynced write */
        w->stats.disk_dirty_drops++;
      } else {
        /* Un-fsynced write happened to flush completely before power cut */
        memcpy(d->durable_buf + off, dw->data, (size_t)dw->len);
        d->durable_epoch[target_sec] = d->epoch;
      }
    }
    d->dirty_count = 0U;
    zc_sim_record(w, ZC_SIM_OP_DISK_CRASH, w->next_seq_id, node, node,
                  pending, (uint32_t)(d->epoch & 0xFFFFFFFFULL));
  } else {
    zc_sim_record(w, ZC_SIM_OP_DISK_CRASH, w->next_seq_id, node, node, 0U, 0U);
  }
  return ZC_SIM_OK;
}

static inline int zc_sim_node_recover(ZcSimWorld *w, uint16_t node) {
  if (!w || node >= w->num_nodes) {
    return ZC_SIM_ERR_ARG;
  }
  w->crashed_mask &= ~(1ULL << (uint32_t)node);
  zc_sim_record(w, ZC_SIM_OP_RECOVER, w->next_seq_id, node, node, 0U, 0U);
  return ZC_SIM_OK;
}

/* =========================================================================
 * FoundationDB / TigerBeetle-Style Deterministic `zc_sim_buggify`
 * ========================================================================= */

static inline bool zc_sim_buggify(ZcSimWorld *w, uint32_t site_id, uint32_t rate_ppm) {
  if (!w || rate_ppm == 0U) {
    return false;
  }
  /* Per-seed site activation mask (Swarm Testing for BUGGIFY sites) */
  if (((w->buggify_site_mask >> (site_id & 63U)) & 1ULL) == 0ULL) {
    return false;
  }
  if (zc_sim_rng_chance_ppm(&w->buggify_rng, rate_ppm)) {
    w->stats.buggify_hits++;
    zc_sim_record(w, ZC_SIM_OP_BUGGIFY, w->next_seq_id, 0U, 0U, site_id, rate_ppm);
    return true;
  }
  return false;
}

/* =========================================================================
 * Query Helpers (Virtual Clock, Digest, Flight Recorder)
 * ========================================================================= */

static inline uint64_t zc_sim_now_ns(const ZcSimWorld *w) {
  return w ? w->now_ns : 0ULL;
}

static inline uint64_t zc_sim_trace_digest(const ZcSimWorld *w) {
  return w ? w->trace_digest : 0ULL;
}

static inline uint64_t zc_sim_trace_polymac(const ZcSimWorld *w) {
  if (!w || !w->polymac_enabled) {
    return 0ULL;
  }
  return (((uint64_t)w->polymac_h1) << 31U) | (uint64_t)w->polymac_h2;
}

static inline uint32_t zc_sim_pending_events(const ZcSimWorld *w) {
  return w ? w->heap_len : 0U;
}

static inline uint32_t zc_sim_flight_count(const ZcSimWorld *w) {
  if (!w) {
    return 0U;
  }
  return (w->flight_total < ZC_SIM_FLIGHT_CAP) ? w->flight_total : ZC_SIM_FLIGHT_CAP;
}

/* Read flight recorder entry `age_idx` (0 = oldest retained, count-1 = newest). */
static inline bool zc_sim_flight_get(const ZcSimWorld *w, uint32_t age_idx,
                                     ZcSimFlightEntry *out_entry) {
  if (!w || !out_entry) {
    return false;
  }
  uint32_t cnt = zc_sim_flight_count(w);
  if (age_idx >= cnt) {
    return false;
  }
  uint32_t oldest = (w->flight_total < ZC_SIM_FLIGHT_CAP) ? 0U : w->flight_head;
  uint32_t slot = (oldest + age_idx) & (ZC_SIM_FLIGHT_CAP - 1U);
  *out_entry = w->flight[slot];
  return true;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SIM_DST_H */
