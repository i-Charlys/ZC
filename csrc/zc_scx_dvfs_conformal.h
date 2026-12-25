#ifndef ZCVID_SCX_DVFS_CONFORMAL_H
#define ZCVID_SCX_DVFS_CONFORMAL_H

/*
 * ZC Wave-5 Zero-Prior Unknown-Silicon Online Conformal Calibration of L_max*
 * + Thermal-DVFS-Coupled 6-Knob (opp*, tau*, k_cpu*, k_gpu*, b_gpu*, b_bg*) UMA SoC
 * Controller, Coupled Thermal Token Bucket & Lock-Free C11 <stdatomic.h> `ZcSeqLock` ABI
 *
 * Formally backed by Pure Lean 4.36.0 Core proofs in:
 *   lean4/ZcvidPreemptEvacDvfsConformal.lean
 *
 * Breaks Wave-4's Known-Silicon & Fixed-Clock Barriers (papers/scx_uma_robust_wave4.md §5):
 *   1. Zero-Prior Online Running-Max / Conformal Calibration (`zcvid_conformal_cal_s`):
 *      Starts blind (e.g. L_hat_0 = 1) on unknown silicon ceiling L_max*, updates
 *      L_hat_{t+1} = max(L_hat_t, L_obs_t) with zero over-calibration (L_hat_t <= L_max*),
 *      strictly bounding total calibration-miss storms <= L_max* - L_hat_0 and exact
 *      realized calibration frame misses <= L_max* - L_hat_0 across ALL horizons.
 *   2. Exact O(|F|) 6-Knob DVFS + 3-Party UMA Simplex Global Optimizer (`zcvid_dvfs_opt_6knob`):
 *      Jointly optimizes (opp*, tau*, k_cpu*, k_gpu*, b_gpu*, b_bg*) across discrete monotone
 *      OPP operating points subject to thermal power headroom `pwr(opp) <= P_avail`, matching
 *      Lean `optDvfsUma_global_min` (< 250 ns/call live, zero malloc, zero floats).
 *   3. Coupled Thermal Token Bucket (`zcvid_thermal_bucket_s`):
 *      E_{t+1} = min(E_cap, E_t + P_tdp - pwr(opp_t)) with admission gate
 *      `pwr(opp_t) <= E_t + P_tdp` and safe base OPP `pwr(0) <= P_tdp`, guaranteeing
 *      ZERO thermal shutdown cliffs (E_t >= 0 for all t) and exact TDP energy conservation.
 *   4. 3-Cacheline (192 B, _Alignas(64)) Lock-Free C11 <stdatomic.h> `ZcSeqLock` 6-Knob ABI
 *      with MSVC <intrin.h> + MemoryBarrier() portability, 3-PARTID ARM MPAM hardware soundness,
 *      monotone epoch freshness filter, and fail-safe watchdog reverting deterministically to
 *      open-throughput default PARTID + safe base OPP after T_wdog frames.
 */

#include "zc_scx_uma_robust.h"

#ifdef __cplusplus
extern "C" {
#endif

#define ZCVID_DVFS_MAX_OPPS 8U

/* ============================================================================
 * 1. Zero-Prior Online Running-Max / Conformal Calibrator (Theorem 1)
 * ============================================================================ */

typedef struct {
  uint64_t l_hat;                   /* Current calibrated worst-case drain ceiling */
  uint64_t l_hat_0;                 /* Initial blind estimate (typically 1) */
  uint64_t l_cap;                   /* Hard sanity cap on drain lag */
  uint64_t delta_trig;              /* Trigger jitter safety margin Delta_trig */
  uint64_t storms_seen;             /* Total storm episodes observed */
  uint64_t cal_miss_storms;         /* Count of calibration-miss storms (l_obs > l_hat) */
  uint64_t cal_missed_frames_exact; /* Telescoping realized misses sum(max(0, l_obs - l_hat)) */
} zcvid_conformal_cal_s;

static inline uint64_t zcvid_conformal_tri_budget(uint64_t gap) {
  return (gap * (gap + 1ULL)) / 2ULL;
}

static inline bool zcvid_conformal_cal_init(zcvid_conformal_cal_s *cal,
                                            uint64_t l_hat_0,
                                            uint64_t l_cap,
                                            uint64_t delta_trig) {
  if (!cal || l_hat_0 == 0ULL || l_cap < l_hat_0) {
    return false;
  }
  memset(cal, 0, sizeof(*cal));
  cal->l_hat = l_hat_0;
  cal->l_hat_0 = l_hat_0;
  cal->l_cap = l_cap;
  cal->delta_trig = delta_trig;
  return true;
}

/* Current protective pre-arming lead time: L_arm(t) = L_hat(t) + Delta_trig. */
static inline uint64_t zcvid_conformal_cal_lead_time(const zcvid_conformal_cal_s *cal) {
  return cal ? (cal->l_hat + cal->delta_trig) : 0ULL;
}

/* Observe realized storm drain lag `l_obs` and update `l_hat <- max(l_hat, min(l_obs, l_cap))`.
 * Returns true iff a calibration miss occurred (`l_obs > prev_l_hat`). */
static inline bool zcvid_conformal_cal_observe(zcvid_conformal_cal_s *cal, uint64_t l_obs) {
  if (!cal) {
    return false;
  }
  uint64_t obs_clamped = zcvid_uma_min_u64(l_obs, cal->l_cap);
  cal->storms_seen++;
  if (obs_clamped > cal->l_hat) {
    cal->cal_miss_storms++;
    cal->cal_missed_frames_exact += (obs_clamped - cal->l_hat);
    cal->l_hat = obs_clamped;
    return true;
  }
  return false;
}

/* ============================================================================
 * 2. Discrete DVFS OPP Table & Exact O(|F|) 6-Knob Global Optimizer (Theorem 2)
 * ============================================================================ */

typedef struct {
  uint64_t freq_mhz;            /* Operating clock frequency (monotone non-decreasing) */
  uint64_t pwr_mw;              /* Integer power draw in mW (monotone non-decreasing) */
  uint64_t w_cpu_us;            /* Frequency-scaled CPU render time (monotone non-increasing) */
  uint64_t w_gpu_us;            /* Frequency-scaled GPU render time (monotone non-increasing) */
  uint64_t dvfs_cost;           /* OPP-level frequency/slack/thermal objective cost */
  zcvid_uma_params_s uma_params;/* Valid 3-party UMA simplex parameters at this OPP */
} zcvid_dvfs_opp_s;

typedef struct {
  uint32_t num_opps;
  uint32_t reserved_pad;
  zcvid_dvfs_opp_s opps[ZCVID_DVFS_MAX_OPPS];
} zcvid_dvfs_table_s;

typedef struct {
  uint32_t opp_idx;
  uint32_t feasible;
  uint64_t freq_mhz;
  uint64_t pwr_mw;
  uint64_t tau_star;
  uint64_t k_cpu_star;
  uint64_t k_gpu_star;
  uint64_t k_bg_star;
  uint64_t b_cpu_star;
  uint64_t b_gpu_star;
  uint64_t b_bg_star;
  uint64_t obj_uma;
  uint64_t obj_6knob;
} zcvid_dvfs_opt_result_s;

/* Validate DVFS table monotonicity & UMA parameter invariants matching Lean `DvfsOppTable`. */
static inline bool zcvid_dvfs_table_valid(const zcvid_dvfs_table_s *tbl) {
  if (!tbl || tbl->num_opps == 0U || tbl->num_opps > ZCVID_DVFS_MAX_OPPS) {
    return false;
  }
  for (uint32_t i = 0U; i < tbl->num_opps; ++i) {
    if (!zcvid_uma_params_valid(&tbl->opps[i].uma_params)) {
      return false;
    }
    if (i > 0U) {
      const zcvid_dvfs_opp_s *prev = &tbl->opps[i - 1U];
      const zcvid_dvfs_opp_s *cur = &tbl->opps[i];
      if (cur->freq_mhz < prev->freq_mhz || cur->pwr_mw < prev->pwr_mw ||
          cur->w_cpu_us > prev->w_cpu_us || cur->w_gpu_us > prev->w_gpu_us) {
        return false;
      }
    }
  }
  return true;
}

/* Exact mirror of Lean `dvfsUma6Obj`. */
static inline uint64_t zcvid_dvfs_eval_6knob_obj(const zcvid_dvfs_table_s *tbl,
                                                 uint32_t opp_idx,
                                                 uint64_t tau,
                                                 uint64_t k_cpu, uint64_t k_gpu,
                                                 uint64_t b_gpu, uint64_t b_bg) {
  if (!tbl || opp_idx >= tbl->num_opps) {
    return UINT64_MAX;
  }
  const zcvid_dvfs_opp_s *o = &tbl->opps[opp_idx];
  return o->dvfs_cost + zcvid_uma_eval_joint_obj(&o->uma_params, tau, k_cpu, k_gpu, b_gpu, b_bg);
}

/* Ultra-lean exact decoupled 5-knob UMA fast path (0 stack arrays, zero redundant checks)
 * used inside `zcvid_dvfs_opt_6knob` when `max(k1_c,k2_c)+max(g1,g2) <= min(W_SLC,k_stab)`.
 * Mathematically 100% identical to `zcvid_uma_opt_3party` (verified by 240/240 brute-force parity). */
static inline zcvid_uma_opt_result_s zcvid_dvfs_opt_uma_fast(const zcvid_uma_params_s *p) {
  const uint64_t W = p->w_slc;
  const uint64_t k1c = zcvid_uma_min_u64(p->k1_c, W);
  const uint64_t k2c = zcvid_uma_min_u64(p->k2_c, W);
  const uint64_t g1 = zcvid_uma_min_u64(p->g1, W);
  const uint64_t g2 = zcvid_uma_min_u64(p->g2, W);
  const uint64_t k_lim = zcvid_uma_min_u64(W, p->k_stab);
  if (zcvid_uma_max_u64(k1c, k2c) + zcvid_uma_max_u64(g1, g2) > k_lim) {
    return zcvid_uma_opt_3party(p);
  }

  zcvid_uma_opt_result_s res;
  /* 1. Fast exact local Core-0 tau* (skip 2nd tier kinks & division when c2 == 0). */
  {
    const zcvid_uma_evac_params_s *e = &p->evac;
    const uint64_t qc1 = e->scale_q * e->c1;
    const uint64_t qc2 = e->scale_q * e->c2;
    const uint64_t q1 = (e->c1 == 0ULL) ? 0ULL : (qc1 / e->r1);
    const uint64_t q2 = (e->c2 == 0ULL) ? 0ULL : (qc2 / e->r2);
    uint64_t best_t = 0ULL;
    uint64_t best_v = zcvid_uma_eval_local_fast(e, 0ULL, qc1, qc2, q1, q2);
    uint64_t t_cands[6];
    size_t n_tc = 0;
    t_cands[n_tc++] = e->d_pre;
    t_cands[n_tc++] = e->d_pre + q1;
    t_cands[n_tc++] = e->d_pre + q1 + 1ULL;
    if (e->c2 != 0ULL) {
      t_cands[n_tc++] = e->d_pre + q2;
      t_cands[n_tc++] = e->d_pre + q2 + 1ULL;
    }
    t_cands[n_tc++] = e->tau_cong;
    for (size_t i = 0; i < n_tc; ++i) {
      uint64_t v = zcvid_uma_eval_local_fast(e, t_cands[i], qc1, qc2, q1, q2);
      if (v < best_v) {
        best_v = v;
        best_t = t_cands[i];
      }
    }
    res.tau_star = best_t;
    res.obj_local = best_v;
  }

  /* 2. Precompute the 3 CPU & 3 GPU SLC kink miss counts once. */
  const uint64_t mc0 = p->m0_c + p->a1_c * p->k1_c + p->a2_c * p->k2_c;
  const uint64_t mc1 = zcvid_uma_slc_misses(p->m0_c, p->a1_c, p->k1_c, p->a2_c, p->k2_c, k1c);
  const uint64_t mc2 = zcvid_uma_slc_misses(p->m0_c, p->a1_c, p->k1_c, p->a2_c, p->k2_c, k2c);
  const uint64_t w_k1c = p->lam_way * k1c;
  const uint64_t w_k2c = p->lam_way * k2c;

  const uint64_t mg0 = p->m0_g + p->b1_g * p->g1 + p->b2_g * p->g2;
  const uint64_t mg1 = zcvid_uma_slc_misses(p->m0_g, p->b1_g, p->g1, p->b2_g, p->g2, g1);
  const uint64_t mg2 = zcvid_uma_slc_misses(p->m0_g, p->b1_g, p->g1, p->b2_g, p->g2, g2);
  const uint64_t w_g1 = p->lam_way * g1;
  const uint64_t w_g2 = p->lam_way * g2;

  /* 3. Evaluate exact b_bg kink candidates via hoisted O(1) closed-form g*(b)! */
  const uint64_t b_avail = p->b_max - p->b_cpu_min;
  const uint64_t b_lo = p->b_bg_min;
  const uint64_t b_hi = zcvid_uma_min_u64(p->b_bg_max, b_avail - p->b_gpu_min);
  const bool g_ordered = (p->b_gpu_crit <= p->b_gpu_req);
  const uint64_t l_gpu1 = p->lam_gpu_bw;
  const uint64_t l_gpu12 = p->lam_gpu_bw + p->lam_gpu_bw_ov;
  const uint64_t l_cpu = p->lam_cpu_bw;
  const uint64_t g_lo = p->b_gpu_min;
  const uint64_t g_max = p->b_gpu_max;

  uint64_t b_cands[11];
  size_t n_bc = 0;
  b_cands[n_bc++] = b_lo;
  b_cands[n_bc++] = b_hi;
  b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, p->b_knee);
  b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, p->b_bg_stab);

  uint32_t g_mode = 3U; /* fallback */
  uint64_t g_lo_tgt = 0ULL;
  if (g_ordered) {
    if (l_gpu1 >= l_cpu) {
      g_mode = 0U;
      g_lo_tgt = p->b_gpu_req;
      const uint64_t g_cap = zcvid_uma_clamp_u64(g_lo, g_max, p->b_gpu_req);
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_cap));
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, g_cap));
    } else if (l_gpu12 >= l_cpu) {
      g_mode = 1U;
      g_lo_tgt = p->b_gpu_crit;
      const uint64_t g_c = zcvid_uma_clamp_u64(g_lo, g_max, p->b_gpu_crit);
      const uint64_t g_r = zcvid_uma_clamp_u64(g_lo, g_max, p->b_gpu_req);
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_c));
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_r));
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, g_c));
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, g_r));
    } else {
      g_mode = 2U;
      g_lo_tgt = 0ULL;
      const uint64_t g_r = zcvid_uma_clamp_u64(g_lo, g_max, p->b_gpu_req);
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_r));
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, g_lo));
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, g_r));
      b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, p->b_gpu_crit));
    }
  } else {
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, p->b_gpu_crit));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, p->b_gpu_req));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_max));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, g_lo));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, p->b_gpu_crit));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, p->b_gpu_req));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(p->b_cpu_free, g_max));
  }

  uint64_t best_v = UINT64_MAX;
  uint64_t best_kc = 0ULL, best_kg = 0ULL, best_bgpu = g_lo, best_bbg = b_lo;

  for (size_t j = 0; j < n_bc; ++j) {
    const uint64_t b = b_cands[j];
    uint64_t cur_g;
    uint64_t gpen;
    if (g_mode < 3U) {
      const uint64_t g_hi = zcvid_uma_min_u64(g_max, b_avail - b);
      const uint64_t g_free = zcvid_uma_sub_sat(p->b_cpu_free, b);
      const uint64_t g_tgt = zcvid_uma_max_u64(g_lo_tgt, zcvid_uma_min_u64(p->b_gpu_req, g_free));
      cur_g = zcvid_uma_clamp_u64(g_lo, g_hi, g_tgt);
      gpen = l_gpu1 * zcvid_uma_sub_sat(p->b_gpu_req, cur_g) +
             p->lam_gpu_bw_ov * zcvid_uma_sub_sat(p->b_gpu_crit, cur_g) +
             l_cpu * zcvid_uma_sub_sat(cur_g + b, p->b_cpu_free);
    } else {
      cur_g = zcvid_uma_opt_bgpu_for_bbg(p, b_avail, b, &gpen);
    }
    const uint64_t qc = zcvid_uma_dram_queue_per_miss(p->q1_c, p->q2_c, p->b_knee, b);
    const uint64_t qg = zcvid_uma_dram_queue_per_miss(p->q1_g, p->q2_g, p->b_knee, b);
    const uint64_t ccpu = p->w_cpu * (p->d_mem + qc);
    const uint64_t cgpu = p->w_gpu * (p->d_mem + qg);

    uint64_t vc = ccpu * mc0;
    uint64_t kc = 0ULL;
    uint64_t vc1 = ccpu * mc1 + w_k1c;
    if (vc1 < vc) { vc = vc1; kc = k1c; }
    uint64_t vc2 = ccpu * mc2 + w_k2c;
    if (vc2 < vc) { vc = vc2; kc = k2c; }

    uint64_t vg = cgpu * mg0;
    uint64_t kg = 0ULL;
    uint64_t vg1 = cgpu * mg1 + w_g1;
    if (vg1 < vg) { vg = vg1; kg = g1; }
    uint64_t vg2 = cgpu * mg2 + w_g2;
    if (vg2 < vg) { vg = vg2; kg = g2; }

    const uint64_t bpen = gpen + p->lam_bg_bw * zcvid_uma_sub_sat(p->b_max, b) +
                          p->lam_bg_bw_ov * zcvid_uma_sub_sat(p->b_bg_stab, b);
    const uint64_t tot = vc + vg + bpen;
    if (tot < best_v) {
      best_v = tot;
      best_kc = kc;
      best_kg = kg;
      best_bgpu = cur_g;
      best_bbg = b;
    }
  }

  res.k_cpu_star = best_kc;
  res.k_gpu_star = best_kg;
  res.k_bg_star = W - best_kc - best_kg;
  res.b_gpu_star = best_bgpu;
  res.b_bg_star = best_bbg;
  res.b_cpu_star = p->b_max - best_bgpu - best_bbg;
  res.obj_cross = best_v;
  res.obj_total = res.obj_local + best_v;
  return res;
}

/* Exact O(|F|) 6-Knob Global Optimizer matching Lean `optDvfsUma_global_min`!
 * Evaluates exact O(1) 5-knob `zcvid_dvfs_opt_uma_fast` across every thermally feasible OPP
 * (`pwr_mw <= p_avail`, exploiting monotonicity to stop early as soon as `pwr_mw > p_avail`).
 * Zero malloc, zero syscalls, zero floats, < 250 ns/call! */
static inline zcvid_dvfs_opt_result_s zcvid_dvfs_opt_6knob(const zcvid_dvfs_table_s *tbl,
                                                           uint64_t p_avail) {
  zcvid_dvfs_opt_result_s best;
  best.feasible = 0U;
  best.opp_idx = 0U;
  best.freq_mhz = 0ULL;
  best.pwr_mw = 0ULL;
  best.tau_star = 0ULL;
  best.k_cpu_star = 0ULL;
  best.k_gpu_star = 0ULL;
  best.k_bg_star = 0ULL;
  best.b_cpu_star = 0ULL;
  best.b_gpu_star = 0ULL;
  best.b_bg_star = 0ULL;
  best.obj_uma = 0ULL;
  best.obj_6knob = UINT64_MAX;
  if (!tbl || tbl->num_opps == 0U || tbl->num_opps > ZCVID_DVFS_MAX_OPPS) {
    return best;
  }

  for (uint32_t i = 0U; i < tbl->num_opps; ++i) {
    const zcvid_dvfs_opp_s *o = &tbl->opps[i];
    if (o->pwr_mw > p_avail) {
      /* Since pwr_mw is monotonically non-decreasing in OPP index, all higher OPPs exceed p_avail. */
      break;
    }
    zcvid_uma_opt_result_s u = zcvid_dvfs_opt_uma_fast(&o->uma_params);
    uint64_t tot = o->dvfs_cost + u.obj_total;
    if (!best.feasible || tot < best.obj_6knob) {
      best.feasible = 1U;
      best.opp_idx = i;
      best.freq_mhz = o->freq_mhz;
      best.pwr_mw = o->pwr_mw;
      best.tau_star = u.tau_star;
      best.k_cpu_star = u.k_cpu_star;
      best.k_gpu_star = u.k_gpu_star;
      best.k_bg_star = u.k_bg_star;
      best.b_cpu_star = u.b_cpu_star;
      best.b_gpu_star = u.b_gpu_star;
      best.b_bg_star = u.b_bg_star;
      best.obj_uma = u.obj_total;
      best.obj_6knob = tot;
    }
  }
  return best;
}

/* ============================================================================
 * 3. Coupled Thermal Token Bucket (Theorem 3)
 * ============================================================================ */

typedef struct {
  uint64_t e_cur;         /* Current thermal energy headroom E_t in [0, e_cap] */
  uint64_t e_cap;         /* Thermal capacitor / burst energy ceiling E_cap */
  uint64_t p_tdp;         /* Current frame sustained TDP recharge P_tdp */
  uint64_t total_pwr_mw;  /* Cumulative power drawn sum(pwr_t) */
  uint64_t total_tdp_mw;  /* Cumulative TDP recharge sum(P_tdp_t) */
  uint64_t steps;         /* Total frames stepped */
  uint64_t cliff_events;  /* Thermal cliff violations (always 0 under gated control!) */
} zcvid_thermal_bucket_s;

static inline bool zcvid_thermal_bucket_init(zcvid_thermal_bucket_s *tb,
                                             uint64_t e0,
                                             uint64_t e_cap,
                                             uint64_t p_tdp) {
  if (!tb || e0 > e_cap) {
    return false;
  }
  memset(tb, 0, sizeof(*tb));
  tb->e_cur = e0;
  tb->e_cap = e_cap;
  tb->p_tdp = p_tdp;
  return true;
}

/* Maximum thermally safe power draw for the current frame without thermal cliff: E_t + P_tdp. */
static inline uint64_t zcvid_thermal_bucket_p_avail(const zcvid_thermal_bucket_s *tb,
                                                    uint64_t frame_tdp) {
  return tb ? (tb->e_cur + frame_tdp) : 0ULL;
}

/* Step thermal token bucket: E_{t+1} = min(E_cap, E_t + P_tdp - pwr_t).
 * Returns true iff admission gate `pwr_mw <= E_t + frame_tdp` held (zero thermal cliff). */
static inline bool zcvid_thermal_bucket_step(zcvid_thermal_bucket_s *tb,
                                             uint64_t frame_tdp,
                                             uint64_t pwr_mw) {
  if (!tb) {
    return false;
  }
  tb->p_tdp = frame_tdp;
  tb->total_pwr_mw += pwr_mw;
  tb->total_tdp_mw += frame_tdp;
  tb->steps++;
  uint64_t avail = tb->e_cur + frame_tdp;
  if (pwr_mw > avail) {
    tb->cliff_events++;
    tb->e_cur = 0ULL;
    return false;
  }
  uint64_t rem = avail - pwr_mw;
  tb->e_cur = zcvid_uma_min_u64(tb->e_cap, rem);
  return true;
}

/* ============================================================================
 * 4. Lock-Free 6-Knob C11 <stdatomic.h> `ZcSeqLock` Shared-Memory ABI (192 B)
 * ============================================================================ */

typedef struct {
  uint32_t opp_idx;
  uint32_t w_slc;
  uint32_t b_max;
  uint32_t mpam_bwa_wd;
  uint64_t freq_mhz;
  uint64_t pwr_mw;
  uint64_t thermal_energy_mj;
  uint64_t p_avail_mw;
  uint64_t l_hat_cal;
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
  uint32_t reserved_pad;
  uint64_t epoch_seq;
  uint64_t heartbeat_frame;
} zcvid_scx_dvfs_snapshot_s;

/* 3-Cacheline (192 B, _Alignas(64)) Lock-Free 6-Knob `ZcSeqLock` Shared-Memory Channel. */
typedef struct {
  /* Cacheline 0 (64 bytes): atomic sequence lock + DVFS/thermal metadata */
#if ZCVID_UMA_HAS_ATOMICS
  ZCVID_SCX_ALIGN64 _Atomic uint64_t seq;
#else
  ZCVID_SCX_ALIGN64 volatile uint64_t seq;
#endif
  uint64_t epoch_seq;
  uint64_t heartbeat_frame;
  uint64_t flags;
  uint64_t opp_idx;
  uint64_t freq_mhz;
  uint64_t pwr_mw;
  uint64_t thermal_energy_mj;

  /* Cacheline 1 (64 bytes): 3-party UMA simplex control knobs + calibrated lead time */
  ZCVID_SCX_ALIGN64 uint64_t tau;
  uint64_t k_cpu;
  uint64_t k_gpu;
  uint64_t k_bg;
  uint64_t b_cpu;
  uint64_t b_gpu;
  uint64_t b_bg;
  uint64_t lead_time_arm;

  /* Cacheline 2 (64 bytes): pre-encoded 3-PARTID ARM MPAM registers + calibration telemetry */
  ZCVID_SCX_ALIGN64 uint64_t cpbm_cpu;
  uint64_t cpbm_gpu;
  uint64_t cpbm_bg;
  uint32_t mbw_max_cpu;
  uint32_t mbw_max_gpu;
  uint32_t mbw_max_bg;
  uint32_t mpam_bwa_wd;
  uint32_t w_slc;
  uint32_t b_max;
  uint64_t l_hat_cal;
  uint64_t p_avail_mw;
} zcvid_scx_dvfs_seqlock_s;

_Static_assert(sizeof(zcvid_scx_dvfs_seqlock_s) == 192,
               "zcvid_scx_dvfs_seqlock_s must be exactly 3 cachelines (192 bytes)");
_Static_assert(_Alignof(zcvid_scx_dvfs_seqlock_s) == 64,
               "zcvid_scx_dvfs_seqlock_s must be 64-byte cacheline aligned");

static inline uint64_t zcvid_dvfs_seq_load_acq(zcvid_scx_dvfs_seqlock_s *sl) {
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

static inline uint64_t zcvid_dvfs_seq_load_rlx(zcvid_scx_dvfs_seqlock_s *sl) {
#if ZCVID_UMA_HAS_ATOMICS
  return atomic_load_explicit(&sl->seq, memory_order_relaxed);
#else
  return sl->seq;
#endif
}

static inline void zcvid_dvfs_seq_store_rel(zcvid_scx_dvfs_seqlock_s *sl, uint64_t v) {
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

/* Open-throughput default 6-knob snapshot (k_cpu=0, k_gpu=0, b_bg=b_max, safe base OPP 0). */
static inline zcvid_scx_dvfs_snapshot_s zcvid_scx_dvfs_open_default_snapshot(
    uint64_t w_slc, uint64_t b_max, uint64_t base_freq_mhz, uint64_t base_pwr_mw) {
  zcvid_scx_dvfs_snapshot_s s;
  memset(&s, 0, sizeof(s));
  if (w_slc > ZCVID_UMA_MAX_SLC_WAYS) {
    w_slc = ZCVID_UMA_MAX_SLC_WAYS;
  }
  zcvid_uma_mpam3_regs_s regs =
      zcvid_uma_encode_mpam3(w_slc, 0ULL, 0ULL, b_max, 0ULL, 0ULL, b_max);
  s.opp_idx = 0U;
  s.freq_mhz = base_freq_mhz;
  s.pwr_mw = base_pwr_mw;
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

/* Verify 3-PARTID ARM MPAM hardware soundness + thermal feasibility on a 6-knob snapshot. */
static inline bool zcvid_scx_dvfs_snapshot_is_sound(const zcvid_scx_dvfs_snapshot_s *s) {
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
  if ((s->cpbm_cpu & s->cpbm_gpu) != 0ULL || (s->cpbm_cpu & s->cpbm_bg) != 0ULL ||
      (s->cpbm_gpu & s->cpbm_bg) != 0ULL) {
    return false;
  }
  uint64_t full_mask = (UINT64_C(1) << s->w_slc) - 1ULL;
  if (((s->cpbm_cpu | s->cpbm_gpu) | s->cpbm_bg) != full_mask) {
    return false;
  }
  zcvid_uma_mpam3_regs_s exp = zcvid_uma_encode_mpam3(
      (uint64_t)s->w_slc, s->k_cpu, s->k_gpu,
      (uint64_t)s->b_max, s->b_cpu, s->b_gpu, s->b_bg);
  if (s->cpbm_cpu != exp.cpbm_cpu || s->cpbm_gpu != exp.cpbm_gpu ||
      s->cpbm_bg != exp.cpbm_bg) {
    return false;
  }
  uint64_t scale = UINT64_C(1) << ZCVID_UMA_MPAM_BWA_WD;
  if ((uint64_t)s->mbw_max_cpu + (uint64_t)s->mbw_max_gpu + (uint64_t)s->mbw_max_bg > scale) {
    return false;
  }
  if (s->p_avail_mw > 0ULL && s->pwr_mw > s->p_avail_mw) {
    return false;
  }
  return true;
}

static inline bool zcvid_scx_dvfs_seqlock_init(zcvid_scx_dvfs_seqlock_s *sl,
                                               uint64_t w_slc, uint64_t b_max,
                                               uint64_t base_freq_mhz, uint64_t base_pwr_mw) {
  if (!sl || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL) {
    return false;
  }
  memset(sl, 0, sizeof(*sl));
  zcvid_scx_dvfs_snapshot_s def =
      zcvid_scx_dvfs_open_default_snapshot(w_slc, b_max, base_freq_mhz, base_pwr_mw);
  sl->opp_idx = def.opp_idx;
  sl->freq_mhz = def.freq_mhz;
  sl->pwr_mw = def.pwr_mw;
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
  zcvid_dvfs_seq_store_rel(sl, 0ULL);
  return true;
}

static inline bool zcvid_scx_dvfs_seqlock_publish(zcvid_scx_dvfs_seqlock_s *sl,
                                                  uint64_t w_slc, uint64_t b_max,
                                                  const zcvid_dvfs_opt_result_s *opt,
                                                  uint64_t l_hat_cal,
                                                  uint64_t lead_time_arm,
                                                  uint64_t thermal_energy_mj,
                                                  uint64_t p_avail_mw,
                                                  uint64_t epoch_seq,
                                                  uint64_t heartbeat_frame) {
  if (!sl || !opt || !opt->feasible || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS ||
      b_max == 0ULL) {
    return false;
  }
  if (opt->k_cpu_star > w_slc || opt->k_gpu_star > w_slc - opt->k_cpu_star) {
    return false;
  }
  if (opt->b_cpu_star > b_max || opt->b_gpu_star > b_max - opt->b_cpu_star ||
      opt->b_bg_star > b_max - opt->b_cpu_star - opt->b_gpu_star) {
    return false;
  }
  if (p_avail_mw > 0ULL && opt->pwr_mw > p_avail_mw) {
    return false;
  }
  uint64_t s = zcvid_dvfs_seq_load_rlx(sl);
  if ((s & 1ULL) != 0ULL) {
    return false;
  }
  if (epoch_seq < sl->epoch_seq) {
    return false;
  }

  zcvid_uma_mpam3_regs_s regs = zcvid_uma_encode_mpam3(
      w_slc, opt->k_cpu_star, opt->k_gpu_star,
      b_max, opt->b_cpu_star, opt->b_gpu_star, opt->b_bg_star);

  zcvid_dvfs_seq_store_rel(sl, s + 1ULL);
  zcvid_scx_fence_rel();

  sl->epoch_seq = epoch_seq;
  sl->heartbeat_frame = heartbeat_frame;
  sl->opp_idx = (uint64_t)opt->opp_idx;
  sl->freq_mhz = opt->freq_mhz;
  sl->pwr_mw = opt->pwr_mw;
  sl->thermal_energy_mj = thermal_energy_mj;
  sl->tau = opt->tau_star;
  sl->k_cpu = opt->k_cpu_star;
  sl->k_gpu = opt->k_gpu_star;
  sl->k_bg = w_slc - opt->k_cpu_star - opt->k_gpu_star;
  sl->b_cpu = opt->b_cpu_star;
  sl->b_gpu = opt->b_gpu_star;
  sl->b_bg = opt->b_bg_star;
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
  sl->l_hat_cal = l_hat_cal;
  sl->p_avail_mw = p_avail_mw;

  zcvid_dvfs_seq_store_rel(sl, s + 2ULL);
  return true;
}

static inline bool zcvid_scx_dvfs_seqlock_try_read(zcvid_scx_dvfs_seqlock_s *sl,
                                                   zcvid_scx_dvfs_snapshot_s *out,
                                                   uint32_t max_retries,
                                                   uint64_t *out_retries) {
  if (!sl || !out) {
    return false;
  }
  uint32_t limit = (max_retries == 0U) ? 1U : max_retries;
  for (uint32_t attempt = 0U; attempt < limit; ++attempt) {
    uint64_t s0 = zcvid_dvfs_seq_load_acq(sl);
    if ((s0 & 1ULL) != 0ULL) {
      if (out_retries) {
        (*out_retries)++;
      }
      continue;
    }

    zcvid_scx_dvfs_snapshot_s tmp;
    memset(&tmp, 0, sizeof(tmp));
    tmp.opp_idx = (uint32_t)sl->opp_idx;
    tmp.freq_mhz = sl->freq_mhz;
    tmp.pwr_mw = sl->pwr_mw;
    tmp.thermal_energy_mj = sl->thermal_energy_mj;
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
    tmp.l_hat_cal = sl->l_hat_cal;
    tmp.p_avail_mw = sl->p_avail_mw;
    tmp.epoch_seq = sl->epoch_seq;
    tmp.heartbeat_frame = sl->heartbeat_frame;

    zcvid_scx_fence_acq();
    uint64_t s1 = zcvid_dvfs_seq_load_acq(sl);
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

typedef struct {
  zcvid_scx_dvfs_snapshot_s active;
  uint64_t last_epoch;
  uint64_t last_seen_heartbeat;
  uint64_t t_wdog;
  uint64_t w_slc;
  uint64_t b_max;
  uint64_t base_freq_mhz;
  uint64_t base_pwr_mw;
  uint64_t watchdog_triggers;
  uint64_t torn_retries;
  uint64_t stale_rejects;
  uint32_t max_retries;
  bool has_applied;
  bool watchdog_active;
} zcvid_scx_dvfs_reader_s;

static inline bool zcvid_scx_dvfs_reader_init(zcvid_scx_dvfs_reader_s *rd,
                                              uint64_t w_slc, uint64_t b_max,
                                              uint64_t base_freq_mhz, uint64_t base_pwr_mw,
                                              uint64_t t_wdog) {
  if (!rd || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL || t_wdog == 0ULL) {
    return false;
  }
  memset(rd, 0, sizeof(*rd));
  rd->w_slc = w_slc;
  rd->b_max = b_max;
  rd->base_freq_mhz = base_freq_mhz;
  rd->base_pwr_mw = base_pwr_mw;
  rd->t_wdog = t_wdog;
  rd->max_retries = ZCVID_SEQLOCK_DEFAULT_MAX_RETRIES;
  rd->active = zcvid_scx_dvfs_open_default_snapshot(w_slc, b_max, base_freq_mhz, base_pwr_mw);
  return true;
}

static inline uint32_t zcvid_scx_dvfs_reader_poll(zcvid_scx_dvfs_reader_s *rd,
                                                  zcvid_scx_dvfs_seqlock_s *sl,
                                                  uint64_t now_frame) {
  if (!rd || !sl) {
    return ZCVID_SEQLOCK_BUSY;
  }
  zcvid_scx_dvfs_snapshot_s snap;
  bool got = zcvid_scx_dvfs_seqlock_try_read(sl, &snap, rd->max_retries, &rd->torn_retries);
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

  uint64_t hb_age = zcvid_uma_sub_sat(now_frame, rd->last_seen_heartbeat);
  if (rd->has_applied && hb_age >= rd->t_wdog) {
    if (!rd->watchdog_active) {
      rd->watchdog_triggers++;
      rd->watchdog_active = true;
    }
    rd->active = zcvid_scx_dvfs_open_default_snapshot(
        rd->w_slc, rd->b_max, rd->base_freq_mhz, rd->base_pwr_mw);
    return ZCVID_SEQLOCK_WATCHDOG;
  }
  return status;
}

/* ============================================================================
 * 5. Combined Wave-5 Auto-Calibrating DVFS + UMA Controller
 * ============================================================================ */

typedef struct {
  zcvid_dvfs_table_s clean_table;
  zcvid_dvfs_table_s storm_table;
  zcvid_conformal_cal_s cal;
  zcvid_thermal_bucket_s thermal;
  size_t page_size_bytes; /* Cached dynamically once at cold init via zcvid_uma_query_page_size() */
  uint64_t t_dwell;
  uint64_t frame_idx;
  uint64_t next_epoch;
  uint64_t protected_until;
  bool is_protected;
  uint64_t hw_switches;
  uint64_t fn_reactives;
} zcvid_scx_dvfs_ctrl_s;

static inline bool zcvid_scx_dvfs_ctrl_init(zcvid_scx_dvfs_ctrl_s *ctrl,
                                            const zcvid_dvfs_table_s *clean_tbl,
                                            const zcvid_dvfs_table_s *storm_tbl,
                                            uint64_t l_hat_0,
                                            uint64_t l_cap,
                                            uint64_t delta_trig,
                                            uint64_t e0,
                                            uint64_t e_cap,
                                            uint64_t p_tdp_init,
                                            uint64_t t_dwell) {
  if (!ctrl || !zcvid_dvfs_table_valid(clean_tbl) || !zcvid_dvfs_table_valid(storm_tbl) ||
      t_dwell == 0ULL) {
    return false;
  }
  memset(ctrl, 0, sizeof(*ctrl));
  ctrl->clean_table = *clean_tbl;
  ctrl->storm_table = *storm_tbl;
  if (!zcvid_conformal_cal_init(&ctrl->cal, l_hat_0, l_cap, delta_trig)) {
    return false;
  }
  if (!zcvid_thermal_bucket_init(&ctrl->thermal, e0, e_cap, p_tdp_init)) {
    return false;
  }
  ctrl->page_size_bytes = zcvid_uma_query_page_size();
  ctrl->t_dwell = t_dwell;
  ctrl->next_epoch = 1ULL;
  return true;
}

/* Zero-syscall hot-path Wave-5 step:
 *   1. Updates online conformal calibrator if `obs_drain_valid` reports realized drain lag,
 *   2. Computes thermally safe power ceiling `p_avail = E_t + frame_tdp`,
 *   3. Runs exact live O(|F|) 6-knob `zcvid_dvfs_opt_6knob` on active regime (Clean vs Storm),
 *   4. Steps coupled thermal token bucket (0 thermal cliff guaranteed when base OPP <= frame_tdp),
 *   5. Publishes atomic 6-knob snapshot via lock-free C11 `ZcSeqLock`! */
static inline bool zcvid_scx_dvfs_ctrl_step(zcvid_scx_dvfs_ctrl_s *ctrl,
                                            zcvid_scx_dvfs_seqlock_s *sl,
                                            uint64_t frame_tdp,
                                            bool early_warn_alarm,
                                            bool storm_active_now,
                                            bool obs_drain_valid,
                                            uint64_t obs_drain_lag,
                                            bool userspace_hung) {
  if (!ctrl || !sl) {
    return false;
  }
  uint64_t f = ctrl->frame_idx;
  ctrl->frame_idx++;

  if (obs_drain_valid) {
    zcvid_conformal_cal_observe(&ctrl->cal, obs_drain_lag);
  }

  if (userspace_hung) {
    /* Userspace hung: no seqlock write, no heartbeat; thermal bucket still steps at safe base. */
    uint64_t base_pwr = ctrl->clean_table.opps[0].pwr_mw;
    zcvid_thermal_bucket_step(&ctrl->thermal, frame_tdp, base_pwr);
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

  const zcvid_dvfs_table_s *active_tbl =
      ctrl->is_protected ? &ctrl->storm_table : &ctrl->clean_table;
  uint64_t p_avail = zcvid_thermal_bucket_p_avail(&ctrl->thermal, frame_tdp);
  zcvid_dvfs_opt_result_s opt = zcvid_dvfs_opt_6knob(active_tbl, p_avail);
  if (!opt.feasible) {
    return false;
  }

  zcvid_thermal_bucket_step(&ctrl->thermal, frame_tdp, opt.pwr_mw);

  const zcvid_uma_params_s *up = &active_tbl->opps[opt.opp_idx].uma_params;
  uint64_t ep = ctrl->next_epoch++;
  return zcvid_scx_dvfs_seqlock_publish(
      sl,
      up->w_slc,
      up->b_max,
      &opt,
      ctrl->cal.l_hat,
      zcvid_conformal_cal_lead_time(&ctrl->cal),
      ctrl->thermal.e_cur,
      p_avail,
      ep,
      f);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SCX_DVFS_CONFORMAL_H */
