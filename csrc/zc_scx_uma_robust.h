#ifndef ZCVID_SCX_UMA_ROBUST_H
#define ZCVID_SCX_UMA_ROBUST_H

/*
 * ZC Wave-4 Distributionally Robust SRRIP/DRRIP Pre-Arming + Lock-Free C11 <stdatomic.h>
 * `ZcSeqLock` Kernel-BPF `scx_zc` Shared-Memory ABI & Fail-Safe Watchdog Controller
 *
 * Formally backed by Pure Lean 4.36.0 Core proofs in:
 *   lean4/ZcvidPreemptEvacRobustUma.lean
 *
 * Breaks Wave-3's Real-Silicon Stochastic Barrier (papers/uma_3party_mpam_wave3.md §5.2):
 *   1. Exact O(1) 4-kink distributionally robust minimax lead-time optimizer
 *      `zcvid_robust_opt_lead_time` matching Lean `optLeadTime_global_min`, balancing
 *      worst-case SRRIP/DRRIP drain-tail misses (`L_drain in [L_min, L_max]`, trigger
 *      jitter `delta_late in [0, Delta_trig]`) against early-arming / false-alarm cost.
 *   2. 64-byte cacheline-isolated lock-free `ZcSeqLock` (`zcvid_scx_seqlock_s`, 192 B,
 *      3 cachelines) using ISO C11 `<stdatomic.h>` (`memory_order_acquire` /
 *      `memory_order_release` + explicit fences), guaranteeing torn-read freedom
 *      (`seqlock_read_consistent`) and monotone epoch freshness (`monotone_epoch_no_stale_apply`).
 *   3. Fail-safe kernel `scx_zc` watchdog (`zcvid_scx_reader_poll`) reverting
 *      deterministically to valid open-throughput default `PARTID` (`k_cpu=0, k_gpu=0,
 *      b_bg=B_max`) after at most `T_wdog` frames of userspace hang or mid-write crash
 *      (`watchdog_bounded_starvation_free`).
 *   4. Hardware-first data plane: 0 malloc, 0 syscalls, 0 floats on hot path, dynamic OS
 *      page-size query (`sysconf(_SC_PAGESIZE)` on POSIX, `GetSystemInfo` on `_WIN32`)
 *      cached once during cold control-plane init.
 */

#include "zc_uma_3party_mpam.h"

#if defined(_MSC_VER)
#include <intrin.h>
#endif

#if defined(_MSC_VER) && !defined(__clang__)
#define ZCVID_SCX_ALIGN64 __declspec(align(64))
#else
#define ZCVID_SCX_ALIGN64 _Alignas(64)
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Return codes for lock-free kernel-side `scx_zc` seqlock reader. */
#define ZCVID_SEQLOCK_OK_FRESH   0U  /* Consistent snapshot with strictly newer epoch */
#define ZCVID_SEQLOCK_OK_SAME    1U  /* Consistent snapshot with unchanged/stale epoch */
#define ZCVID_SEQLOCK_BUSY       2U  /* Writer held odd seq across bounded retries */
#define ZCVID_SEQLOCK_WATCHDOG   3U  /* Heartbeat expired (>= T_wdog); open default active */

#define ZCVID_SEQLOCK_DEFAULT_MAX_RETRIES 8U

/* Exact mirror of Lean `ZcvidPreemptEvacRobustUma.RobustLeadParams`. */
typedef struct {
  uint64_t l_nom;      /* Nominal expected SLC drain lag (e.g. 3) */
  uint64_t l_max;      /* Worst-case SRRIP/DRRIP drain tail upper bound (e.g. 6) */
  uint64_t delta_trig; /* Max shader-queue early-warning trigger jitter (e.g. 1) */
  uint64_t l_bud;      /* Max feasible shader-queue introspection lookahead budget */
  uint64_t w_tail;     /* Penalty weight per worst-case SRRIP tail miss */
  uint64_t w_nom;      /* Penalty weight per bulk nominal drain miss */
  uint64_t c_early;    /* Per-frame early pre-arming & false-alarm throughput cost */
  uint64_t c_over;     /* Penalty per frame exceeding introspection budget l_bud */
} zcvid_robust_lead_params_s;

/* Exact result of `zcvid_robust_opt_lead_time`. */
typedef struct {
  uint64_t l_arm_star;
  uint64_t obj_star;
} zcvid_robust_lead_result_s;

/* Atomic committed 3-party UMA + ARM MPAM snapshot (plain value copy, no atomics).
 * Exact mirror of Lean `ZcvidPreemptEvacRobustUma.ZcUmaSnapshot`. */
typedef struct {
  uint64_t tau;
  uint64_t k_cpu;
  uint64_t k_gpu;
  uint64_t k_bg;
  uint64_t b_cpu;
  uint64_t b_gpu;
  uint64_t b_bg;
  uint64_t lead_time_arm;
  uint64_t cpbm_cpu;
  uint64_t cpbm_gpu;
  uint64_t cpbm_bg;
  uint32_t mbw_max_cpu;
  uint32_t mbw_max_gpu;
  uint32_t mbw_max_bg;
  uint32_t mpam_bwa_wd;
  uint32_t w_slc;
  uint32_t b_max;
  uint64_t epoch_seq;
  uint64_t heartbeat_frame;
} zcvid_scx_snapshot_s;

/* 64-byte cacheline-aligned shared-memory `ZcSeqLock` channel between userspace
 * `zc_frame_sync` (single writer) and kernel `scx_zc` (lock-free concurrent readers).
 * Layout: 3 x 64 B = 192 B total.
 *   Cacheline 0: atomic `seq` counter (even = quiescent committed, odd = write in progress)
 *                + writer metadata (`epoch_seq`, `heartbeat_frame`, `flags`).
 *   Cacheline 1: 3-party UMA simplex control knobs (`tau`, `k_*`, `b_*`, `lead_time_arm`).
 *   Cacheline 2: pre-encoded 3-PARTID ARM MPAM `CPBM` masks & `MBW_MAX` registers. */
typedef struct {
  /* Cacheline 0 (64 bytes) */
#if ZCVID_UMA_HAS_ATOMICS
  ZCVID_SCX_ALIGN64 _Atomic uint64_t seq;
#else
  ZCVID_SCX_ALIGN64 volatile uint64_t seq;
#endif
  uint64_t epoch_seq;
  uint64_t heartbeat_frame;
  uint64_t flags;
  uint64_t cl0_pad[4];

  /* Cacheline 1 (64 bytes) */
  ZCVID_SCX_ALIGN64 uint64_t tau;
  uint64_t k_cpu;
  uint64_t k_gpu;
  uint64_t k_bg;
  uint64_t b_cpu;
  uint64_t b_gpu;
  uint64_t b_bg;
  uint64_t lead_time_arm;

  /* Cacheline 2 (64 bytes) */
  ZCVID_SCX_ALIGN64 uint64_t cpbm_cpu;
  uint64_t cpbm_gpu;
  uint64_t cpbm_bg;
  uint32_t mbw_max_cpu;
  uint32_t mbw_max_gpu;
  uint32_t mbw_max_bg;
  uint32_t mpam_bwa_wd;
  uint32_t w_slc;
  uint32_t b_max;
  uint64_t cl2_pad[2];
} zcvid_scx_seqlock_s;

_Static_assert(sizeof(zcvid_scx_seqlock_s) == 192,
               "zcvid_scx_seqlock_s must be exactly 3 cachelines (192 bytes)");
_Static_assert(_Alignof(zcvid_scx_seqlock_s) == 64,
               "zcvid_scx_seqlock_s must be 64-byte cacheline aligned");

/* Kernel-side `scx_zc` reader + fail-safe watchdog state. */
typedef struct {
  zcvid_scx_snapshot_s active;
  uint64_t last_epoch;
  uint64_t last_seen_heartbeat;
  uint64_t t_wdog;
  uint64_t w_slc;
  uint64_t b_max;
  uint64_t watchdog_triggers;
  uint64_t torn_retries;
  uint64_t stale_rejects;
  uint32_t max_retries;
  bool has_applied;
  bool watchdog_active;
} zcvid_scx_reader_s;

/* Combined Wave-4 userspace robust controller + shared-memory seqlock + kernel reader. */
typedef struct {
  zcvid_uma_params_s clean_params;
  zcvid_uma_params_s storm_params;
  zcvid_uma_opt_result_s clean_opt;
  zcvid_uma_opt_result_s storm_opt;
  zcvid_robust_lead_params_s lead_params;
  uint64_t l_arm_star;
  uint64_t t_dwell;
  uint64_t c_msr;
  size_t page_size_bytes; /* Dynamically queried once via zcvid_uma_query_page_size() */
  uint64_t frame_idx;
  uint64_t next_epoch;
  uint64_t protected_until;
  bool is_protected;
  uint64_t hw_switches;
  uint64_t fp_alarms;
  uint64_t fn_reactives;
} zcvid_scx_robust_ctrl_s;

/* ============================================================================
 * 1. Exact O(1) Distributionally Robust Lead-Time Optimizer (Theorem 1)
 * ============================================================================ */

/* Exact mirror of Lean `ZcvidPreemptEvacRobustUma.robustLeadObj`. */
static inline uint64_t zcvid_robust_eval_lead_obj(const zcvid_robust_lead_params_s *p,
                                                  uint64_t lead) {
  uint64_t k_max = p->l_max + p->delta_trig;
  uint64_t k_nom = p->l_nom + p->delta_trig;
  return p->w_tail * zcvid_uma_sub_sat(k_max, lead) +
         p->w_nom * zcvid_uma_sub_sat(k_nom, lead) +
         p->c_early * lead +
         p->c_over * zcvid_uma_sub_sat(lead, p->l_bud);
}

/* Exact O(1) 4-kink global minimizer matching Lean `optLeadTime_global_min`:
 * evaluates ONLY {0, l_nom + delta_trig, l_max + delta_trig, l_bud}! */
static inline zcvid_robust_lead_result_s zcvid_robust_opt_lead_time(
    const zcvid_robust_lead_params_s *p) {
  zcvid_robust_lead_result_s res;
  if (!p) {
    res.l_arm_star = 0ULL;
    res.obj_star = 0ULL;
    return res;
  }
  const uint64_t cands[4] = {
      0ULL,
      p->l_nom + p->delta_trig,
      p->l_max + p->delta_trig,
      p->l_bud,
  };
  uint64_t best_l = cands[0];
  uint64_t best_v = zcvid_robust_eval_lead_obj(p, best_l);
  for (size_t i = 1; i < 4; ++i) {
    uint64_t v = zcvid_robust_eval_lead_obj(p, cands[i]);
    if (v < best_v) {
      best_v = v;
      best_l = cands[i];
    }
  }
  res.l_arm_star = best_l;
  res.obj_star = best_v;
  return res;
}

/* ============================================================================
 * 2. Valid Open-Throughput Default Snapshot & Snapshot Integrity Check
 * ============================================================================ */

/* Construct valid open-throughput default snapshot matching Lean `openDefaultSnapshot`:
 * k_cpu = 0, k_gpu = 0, k_bg = w_slc, b_cpu = 0, b_gpu = 0, b_bg = b_max. */
static inline zcvid_scx_snapshot_s zcvid_scx_open_default_snapshot(uint64_t w_slc,
                                                                   uint64_t b_max) {
  zcvid_scx_snapshot_s s;
  memset(&s, 0, sizeof(s));
  if (w_slc > ZCVID_UMA_MAX_SLC_WAYS) {
    w_slc = ZCVID_UMA_MAX_SLC_WAYS;
  }
  zcvid_uma_mpam3_regs_s regs =
      zcvid_uma_encode_mpam3(w_slc, 0ULL, 0ULL, b_max, 0ULL, 0ULL, b_max);
  s.k_bg = w_slc;
  s.b_bg = b_max;
  s.cpbm_cpu = regs.cpbm_cpu;
  s.cpbm_gpu = regs.cpbm_gpu;
  s.cpbm_bg = regs.cpbm_bg;
  s.mbw_max_cpu = regs.mbw_max_cpu;
  s.mbw_max_gpu = regs.mbw_max_gpu;
  s.mbw_max_bg = regs.mbw_max_bg;
  s.mpam_bwa_wd = regs.mpam_bwa_wd;
  s.w_slc = (uint32_t)w_slc;
  s.b_max = (uint32_t)b_max;
  return s;
}

/* Verify all Lean `ValidSnapshot` + 3-PARTID MPAM hardware invariants on a snapshot. */
static inline bool zcvid_scx_snapshot_is_sound(const zcvid_scx_snapshot_s *s) {
  if (!s || s->w_slc == 0U || s->w_slc > ZCVID_UMA_MAX_SLC_WAYS || s->b_max == 0U) {
    return false;
  }
  if (s->k_cpu > (uint64_t)s->w_slc || s->k_gpu > (uint64_t)s->w_slc - s->k_cpu) {
    return false;
  }
  if (s->k_cpu + s->k_gpu + s->k_bg != (uint64_t)s->w_slc) {
    return false;
  }
  if (s->b_cpu > (uint64_t)s->b_max || s->b_gpu > (uint64_t)s->b_max - s->b_cpu ||
      s->b_bg > (uint64_t)s->b_max - s->b_cpu - s->b_gpu) {
    return false;
  }
  /* Pairwise CPBM bitwise disjointness */
  if ((s->cpbm_cpu & s->cpbm_gpu) != 0ULL || (s->cpbm_cpu & s->cpbm_bg) != 0ULL ||
      (s->cpbm_gpu & s->cpbm_bg) != 0ULL) {
    return false;
  }
  /* 100% SLC coverage */
  uint64_t full_mask = (UINT64_C(1) << s->w_slc) - 1ULL;
  if (((s->cpbm_cpu | s->cpbm_gpu) | s->cpbm_bg) != full_mask) {
    return false;
  }
  /* Exact match against canonical MPAM encoding */
  zcvid_uma_mpam3_regs_s exp = zcvid_uma_encode_mpam3(
      (uint64_t)s->w_slc, s->k_cpu, s->k_gpu,
      (uint64_t)s->b_max, s->b_cpu, s->b_gpu, s->b_bg);
  if (s->cpbm_cpu != exp.cpbm_cpu || s->cpbm_gpu != exp.cpbm_gpu ||
      s->cpbm_bg != exp.cpbm_bg) {
    return false;
  }
  /* MBW_MAX simplex enclosure */
  uint64_t scale = UINT64_C(1) << ZCVID_UMA_MPAM_BWA_WD;
  if ((uint64_t)s->mbw_max_cpu + (uint64_t)s->mbw_max_gpu + (uint64_t)s->mbw_max_bg > scale) {
    return false;
  }
  return true;
}

/* ============================================================================
 * 3. Lock-Free <stdatomic.h> `ZcSeqLock` Writer & Reader + Watchdog (Theorem 3)
 * ============================================================================ */

static inline uint64_t zcvid_scx_atomic_load_acq(zcvid_scx_seqlock_s *sl) {
#if ZCVID_UMA_HAS_ATOMICS
  return atomic_load_explicit(&sl->seq, memory_order_acquire);
#elif defined(_MSC_VER)
  uint64_t v = sl->seq;
  MemoryBarrier();
  _ReadWriteBarrier();
  return v;
#else
  return sl->seq;
#endif
}

static inline uint64_t zcvid_scx_atomic_load_rlx(zcvid_scx_seqlock_s *sl) {
#if ZCVID_UMA_HAS_ATOMICS
  return atomic_load_explicit(&sl->seq, memory_order_relaxed);
#else
  return sl->seq;
#endif
}

static inline void zcvid_scx_atomic_store_rel(zcvid_scx_seqlock_s *sl, uint64_t v) {
#if ZCVID_UMA_HAS_ATOMICS
  atomic_store_explicit(&sl->seq, v, memory_order_release);
#elif defined(_MSC_VER)
  _ReadWriteBarrier();
  MemoryBarrier();
  sl->seq = v;
#else
  sl->seq = v;
#endif
}

static inline void zcvid_scx_fence_rel(void) {
#if ZCVID_UMA_HAS_ATOMICS
  atomic_thread_fence(memory_order_release);
#elif defined(_MSC_VER)
  _ReadWriteBarrier();
  MemoryBarrier();
#endif
}

static inline void zcvid_scx_fence_acq(void) {
#if ZCVID_UMA_HAS_ATOMICS
  atomic_thread_fence(memory_order_acquire);
#elif defined(_MSC_VER)
  MemoryBarrier();
  _ReadWriteBarrier();
#endif
}

/* Initialize shared-memory `ZcSeqLock` with valid open-throughput snapshot (seq = 0, even). */
static inline bool zcvid_scx_seqlock_init(zcvid_scx_seqlock_s *sl,
                                          uint64_t w_slc, uint64_t b_max) {
  if (!sl || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL) {
    return false;
  }
  memset(sl, 0, sizeof(*sl));
  zcvid_scx_snapshot_s def = zcvid_scx_open_default_snapshot(w_slc, b_max);
  sl->k_bg = def.k_bg;
  sl->b_bg = def.b_bg;
  sl->cpbm_cpu = def.cpbm_cpu;
  sl->cpbm_gpu = def.cpbm_gpu;
  sl->cpbm_bg = def.cpbm_bg;
  sl->mbw_max_cpu = def.mbw_max_cpu;
  sl->mbw_max_gpu = def.mbw_max_gpu;
  sl->mbw_max_bg = def.mbw_max_bg;
  sl->mpam_bwa_wd = def.mpam_bwa_wd;
  sl->w_slc = def.w_slc;
  sl->b_max = def.b_max;
  sl->epoch_seq = 0ULL;
  sl->heartbeat_frame = 0ULL;
  zcvid_scx_atomic_store_rel(sl, 0ULL);
  return true;
}

/* Single-writer lock-free `ZcSeqLock` publish (`zc_frame_sync` -> shared memory).
 * Enforces:
 *   - valid 3-party simplex & canonical MPAM register encoding,
 *   - non-decreasing epoch (`epoch_seq >= prev_epoch`),
 *   - odd-seq release -> payload stores -> release fence -> even-seq release.
 * Zero malloc, zero syscalls, zero floats. */
static inline bool zcvid_scx_seqlock_publish(zcvid_scx_seqlock_s *sl,
                                             uint64_t w_slc, uint64_t b_max,
                                             uint64_t tau,
                                             uint64_t k_cpu, uint64_t k_gpu,
                                             uint64_t b_cpu, uint64_t b_gpu, uint64_t b_bg,
                                             uint64_t lead_time_arm,
                                             uint64_t epoch_seq,
                                             uint64_t heartbeat_frame) {
  if (!sl || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL) {
    return false;
  }
  if (k_cpu > w_slc || k_gpu > w_slc - k_cpu) {
    return false;
  }
  if (b_cpu > b_max || b_gpu > b_max - b_cpu || b_bg > b_max - b_cpu - b_gpu) {
    return false;
  }
  uint64_t s = zcvid_scx_atomic_load_rlx(sl);
  if ((s & 1ULL) != 0ULL) {
    return false; /* Writer invariant violation: previous write not committed */
  }
  if (epoch_seq < sl->epoch_seq) {
    return false; /* Monotone epoch invariant */
  }

  zcvid_uma_mpam3_regs_s regs =
      zcvid_uma_encode_mpam3(w_slc, k_cpu, k_gpu, b_max, b_cpu, b_gpu, b_bg);

  /* Step 1: Begin write (seq -> odd) */
  zcvid_scx_atomic_store_rel(sl, s + 1ULL);
  zcvid_scx_fence_rel();

  /* Step 2: Store all payload words */
  sl->epoch_seq = epoch_seq;
  sl->heartbeat_frame = heartbeat_frame;
  sl->tau = tau;
  sl->k_cpu = k_cpu;
  sl->k_gpu = k_gpu;
  sl->k_bg = w_slc - k_cpu - k_gpu;
  sl->b_cpu = b_cpu;
  sl->b_gpu = b_gpu;
  sl->b_bg = b_bg;
  sl->lead_time_arm = lead_time_arm;
  sl->cpbm_cpu = regs.cpbm_cpu;
  sl->cpbm_gpu = regs.cpbm_gpu;
  sl->cpbm_bg = regs.cpbm_bg;
  sl->mbw_max_cpu = regs.mbw_max_cpu;
  sl->mbw_max_gpu = regs.mbw_max_gpu;
  sl->mbw_max_bg = regs.mbw_max_bg;
  sl->mpam_bwa_wd = regs.mpam_bwa_wd;
  sl->w_slc = (uint32_t)w_slc;
  sl->b_max = (uint32_t)b_max;

  /* Step 3: Commit write (seq -> even) */
  zcvid_scx_atomic_store_rel(sl, s + 2ULL);
  return true;
}

/* Raw bounded lock-free seqlock snapshot read (`seq_before == seq_after && even`). */
static inline bool zcvid_scx_seqlock_try_read(zcvid_scx_seqlock_s *sl,
                                              zcvid_scx_snapshot_s *out,
                                              uint32_t max_retries,
                                              uint64_t *out_retries) {
  if (!sl || !out) {
    return false;
  }
  uint32_t limit = (max_retries == 0U) ? 1U : max_retries;
  for (uint32_t attempt = 0U; attempt < limit; ++attempt) {
    uint64_t s0 = zcvid_scx_atomic_load_acq(sl);
    if ((s0 & 1ULL) != 0ULL) {
      if (out_retries) {
        (*out_retries)++;
      }
      continue;
    }

    zcvid_scx_snapshot_s tmp;
    tmp.tau = sl->tau;
    tmp.k_cpu = sl->k_cpu;
    tmp.k_gpu = sl->k_gpu;
    tmp.k_bg = sl->k_bg;
    tmp.b_cpu = sl->b_cpu;
    tmp.b_gpu = sl->b_gpu;
    tmp.b_bg = sl->b_bg;
    tmp.lead_time_arm = sl->lead_time_arm;
    tmp.cpbm_cpu = sl->cpbm_cpu;
    tmp.cpbm_gpu = sl->cpbm_gpu;
    tmp.cpbm_bg = sl->cpbm_bg;
    tmp.mbw_max_cpu = sl->mbw_max_cpu;
    tmp.mbw_max_gpu = sl->mbw_max_gpu;
    tmp.mbw_max_bg = sl->mbw_max_bg;
    tmp.mpam_bwa_wd = sl->mpam_bwa_wd;
    tmp.w_slc = sl->w_slc;
    tmp.b_max = sl->b_max;
    tmp.epoch_seq = sl->epoch_seq;
    tmp.heartbeat_frame = sl->heartbeat_frame;

    zcvid_scx_fence_acq();
    uint64_t s1 = zcvid_scx_atomic_load_acq(sl);
    if (s0 == s1) {
      *out = tmp;
      return true;
    }
    if (out_retries) {
      (*out_retries)++;
    }
  }
  return false;
}

/* Initialize kernel-side `scx_zc` reader + fail-safe watchdog. */
static inline bool zcvid_scx_reader_init(zcvid_scx_reader_s *rd,
                                         uint64_t w_slc, uint64_t b_max,
                                         uint64_t t_wdog) {
  if (!rd || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL || t_wdog == 0ULL) {
    return false;
  }
  memset(rd, 0, sizeof(*rd));
  rd->w_slc = w_slc;
  rd->b_max = b_max;
  rd->t_wdog = t_wdog;
  rd->max_retries = ZCVID_SEQLOCK_DEFAULT_MAX_RETRIES;
  rd->active = zcvid_scx_open_default_snapshot(w_slc, b_max);
  return true;
}

/* Kernel `scx_zc` hot-path poll:
 *   1. Lock-free `ZcSeqLock` read (torn-read free),
 *   2. Monotone epoch freshness filter (`monotone_epoch_no_stale_apply`),
 *   3. Fail-safe watchdog check (`watchdog_bounded_starvation_free`): if
 *      `now_frame - heartbeat_frame >= t_wdog` (either userspace hung OR crashed mid-write
 *      with stuck odd `seq`), deterministically revert `rd->active` to open default `PARTID`! */
static inline uint32_t zcvid_scx_reader_poll(zcvid_scx_reader_s *rd,
                                             zcvid_scx_seqlock_s *sl,
                                             uint64_t now_frame) {
  if (!rd || !sl) {
    return ZCVID_SEQLOCK_BUSY;
  }
  zcvid_scx_snapshot_s snap;
  bool got = zcvid_scx_seqlock_try_read(sl, &snap, rd->max_retries, &rd->torn_retries);
  uint32_t status = ZCVID_SEQLOCK_BUSY;

  if (got) {
    if (!rd->has_applied || snap.epoch_seq > rd->last_epoch) {
      rd->active = snap;
      rd->last_epoch = snap.epoch_seq;
      rd->last_seen_heartbeat = snap.heartbeat_frame;
      rd->has_applied = true;
      rd->watchdog_active = false;
      status = ZCVID_SEQLOCK_OK_FRESH;
    } else {
      rd->stale_rejects++;
      if (snap.heartbeat_frame > rd->last_seen_heartbeat) {
        rd->last_seen_heartbeat = snap.heartbeat_frame;
      }
      status = ZCVID_SEQLOCK_OK_SAME;
    }
  }

  /* Fail-safe watchdog check: applies BOTH when writer hung on even seq AND when
   * writer crashed mid-write leaving seq stuck odd! */
  uint64_t hb_age = zcvid_uma_sub_sat(now_frame, rd->last_seen_heartbeat);
  if (rd->has_applied && hb_age >= rd->t_wdog) {
    if (!rd->watchdog_active) {
      rd->watchdog_triggers++;
      rd->watchdog_active = true;
    }
    rd->active = zcvid_scx_open_default_snapshot(rd->w_slc, rd->b_max);
    return ZCVID_SEQLOCK_WATCHDOG;
  }
  return status;
}

/* ============================================================================
 * 4. End-to-End Wave-4 Robust Userspace Controller
 * ============================================================================ */

/* Cold control-plane init: queries OS page size dynamically once, precomputes
 * Clean/Storm 3-party UMA simplex optima & exact minimax robust lead time L_arm*. */
static inline bool zcvid_scx_robust_ctrl_init(zcvid_scx_robust_ctrl_s *ctrl,
                                              const zcvid_uma_params_s *clean_p,
                                              const zcvid_uma_params_s *storm_p,
                                              const zcvid_robust_lead_params_s *lead_p,
                                              uint64_t t_dwell,
                                              uint64_t c_msr) {
  if (!ctrl || !zcvid_uma_params_valid(clean_p) || !zcvid_uma_params_valid(storm_p) ||
      !lead_p || t_dwell == 0ULL) {
    return false;
  }
  memset(ctrl, 0, sizeof(*ctrl));
  ctrl->clean_params = *clean_p;
  ctrl->storm_params = *storm_p;
  ctrl->lead_params = *lead_p;
  ctrl->clean_opt = zcvid_uma_opt_3party(clean_p);
  ctrl->storm_opt = zcvid_uma_opt_3party(storm_p);
  ctrl->l_arm_star = zcvid_robust_opt_lead_time(lead_p).l_arm_star;
  ctrl->t_dwell = t_dwell;
  ctrl->c_msr = c_msr;
  ctrl->page_size_bytes = zcvid_uma_query_page_size();
  ctrl->next_epoch = 1ULL;
  return true;
}

/* Zero-syscall hot-path userspace frame sync:
 *   - `early_warn_alarm`: noisy shader-queue early-warning trigger (True Positive or False Positive),
 *   - `storm_active_now`: reactive fallback trigger if a False-Negative storm is observed live,
 *   - `userspace_hung`: when true, simulates hung app (stops publishing & updating heartbeat!). */
static inline bool zcvid_scx_robust_ctrl_step(zcvid_scx_robust_ctrl_s *ctrl,
                                              zcvid_scx_seqlock_s *sl,
                                              bool early_warn_alarm,
                                              bool storm_active_now,
                                              bool userspace_hung) {
  if (!ctrl || !sl) {
    return false;
  }
  uint64_t f = ctrl->frame_idx;
  ctrl->frame_idx++;

  if (userspace_hung) {
    /* Userspace hung/crashed: intentionally emit NO seqlock write and NO heartbeat! */
    return false;
  }

  bool want_protect = false;
  if (early_warn_alarm) {
    want_protect = true;
    uint64_t hold_until = f + ctrl->t_dwell;
    if (hold_until > ctrl->protected_until) {
      ctrl->protected_until = hold_until;
    }
  } else if (storm_active_now) {
    want_protect = true;
    if (!ctrl->is_protected) {
      ctrl->fn_reactives++;
      uint64_t hold_until = f + ctrl->t_dwell;
      if (hold_until > ctrl->protected_until) {
        ctrl->protected_until = hold_until;
      }
    }
  } else if (f < ctrl->protected_until) {
    want_protect = true;
  }

  if (want_protect != ctrl->is_protected) {
    ctrl->is_protected = want_protect;
    ctrl->hw_switches++;
  }

  const zcvid_uma_opt_result_s *sel = ctrl->is_protected ? &ctrl->storm_opt : &ctrl->clean_opt;
  uint64_t ep = ctrl->next_epoch++;
  return zcvid_scx_seqlock_publish(
      sl,
      ctrl->storm_params.w_slc,
      ctrl->storm_params.b_max,
      sel->tau_star,
      sel->k_cpu_star,
      sel->k_gpu_star,
      sel->b_cpu_star,
      sel->b_gpu_star,
      sel->b_bg_star,
      ctrl->l_arm_star,
      ep,
      f);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SCX_UMA_ROBUST_H */
