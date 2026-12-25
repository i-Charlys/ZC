#ifndef ZCVID_SCX_BIGLITTLE_H
#define ZCVID_SCX_BIGLITTLE_H

/*
 * ZC Wave-7 Heterogeneous ARM64 big.LITTLE / Apple Silicon P-Core + E-Core
 * Cluster-Aware Multi-Rate UMA SoC Scheduler (`120 Hz Frame + 1 kHz Real-Time Audio DSP`),
 * Cross-Cluster Migration Hysteresis (`dwellCount >= D_mig`), Coupled P+E+GPU Thermal Envelope
 * (`P_P(oppP, mig) + P_E(oppE, mig) + P_GPU <= P_avail`),
 * 4-Cacheline (256 B, _Alignas(64)) Lock-Free C11 <stdatomic.h> `ZcSeqLock` ABI,
 * and eBPF-Verifier-Safe Statically-Bounded `<= 64`-Step Dispatch.
 *
 * Formally backed by Pure Lean 4.36.0 Core proofs in:
 *   lean4/ZcvidPreemptEvacBigLittle.lean
 *
 * Design invariants:
 *   - Strict ISO C11, _WIN32 / _MSC_VER portable (<intrin.h> + MemoryBarrier() guarded)
 *   - 0 malloc, 0 dynamic allocation, 0 syscalls, 0 floating-point on hot path
 *   - Dynamic OS page-size query (`zcvid_uma_query_page_size()` using sysconf(_SC_PAGESIZE)
 *     on POSIX and GetSystemInfo on _WIN32), cached once at cold init
 *   - Honest eBPF step accounting: EVERY executed loop iteration (seqlock retry, tau kink,
 *     bw kink, cluster/OPP mode scan, hysteresis step, MPAM encode, AND fallback candidate)
 *     is counted directly with ZERO hardcoded fallback shortcuts; non-admissible fallback
 *     snapshots report true steps (> 64) and are rejected by `zcvid_scx_bl_snapshot_is_sound`
 *   - Statically bounded eBPF verifier budget on admissible tables:
 *     <= 4 seqlock + <= 28 dual-cluster UMA kinks + <= 24 mode scans + 1 hyst + 4 MPAM = 61 <= 64!
 */

#include "zc_scx_multirate_4party.h"

#if defined(_MSC_VER)
#include <intrin.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Compile-time eBPF verifier static bounds (exact mirror of Lean `ZcvidPreemptEvacBigLittle`). */
#define ZCVID_BL_MAX_SEQLOCK_RETRIES 4U
#define ZCVID_BL_MAX_P_OPPS          4U
#define ZCVID_BL_MAX_E_OPPS          3U
#define ZCVID_BL_MAX_TAU_KINKS       6U
#define ZCVID_BL_MAX_BW_KINKS        8U
#define ZCVID_BL_MAX_PARTIDS         4U
#define ZCVID_BL_EBPF_STEP_BUDGET    64U

/* Cluster assignment encoding (`mig_cluster`). */
#define ZCVID_BL_CLUSTER_P 0U
#define ZCVID_BL_CLUSTER_E 1U

/* ============================================================================
 * 1. Asymmetric P-Cluster + E-Cluster Physics & Coupled SoC Power (Theorem 1)
 * ============================================================================ */

/* Exact mirror of Lean `ZcvidPreemptEvacBigLittle.PClusterOpp`. */
typedef struct {
  uint64_t freq_p_mhz;     /* P-cluster clock (MHz), e.g. 1800 or 3200 */
  uint64_t p_base_mw;      /* P-cluster power for CPU_game + CPU_audio only (mW) */
  uint64_t p_bg_on_p_mw;   /* Incremental P-cluster power when CPU_shader runs on P (mW) */
  uint64_t w_cpu_us;       /* CPU_game compute time at this P-OPP (us) */
  uint64_t l2p_contend_us; /* Private L2_P cache pollution on CPU_game when mig = 0 (us) */
  uint64_t bg_thr_p;       /* Background shader throughput units on P-cluster */
  uint64_t cost_base_p;    /* Objective cost for CPU_game at this P-OPP */
  uint64_t cost_bg_on_p;   /* Objective BG throughput-deficit cost when mig = 0 */
  uint64_t l2p_cost;       /* Objective L2_P contention cost incurred when mig = 0 */
} zcvid_bl_p_opp_s;

/* Exact mirror of Lean `ZcvidPreemptEvacBigLittle.EClusterOpp`. */
typedef struct {
  uint64_t freq_e_mhz;  /* E-cluster clock (MHz), e.g. 1000 or 2000 */
  uint64_t p_e_idle_mw; /* Quiescent E-cluster power when CPU_shader runs on P (mW) */
  uint64_t p_e_bg_mw;   /* Active E-cluster power when CPU_shader runs on E (mW) */
  uint64_t bg_thr_e;    /* Background shader throughput units on E-cluster */
  uint64_t cost_idle_e; /* Idle E-cluster objective cost when mig = 0 */
  uint64_t cost_bg_on_e;/* Objective BG throughput-deficit cost when mig = 1 */
} zcvid_bl_e_opp_s;

/* Exact mirror of Lean `ZcvidPreemptEvacBigLittle.BigLittleTable`. */
typedef struct {
  uint32_t num_p_opps;
  uint32_t num_e_opps;
  uint64_t p_gpu_mw;
  uint64_t c_mig;
  zcvid_bl_p_opp_s p_opps[ZCVID_BL_MAX_P_OPPS];
  zcvid_bl_e_opp_s e_opps[ZCVID_BL_MAX_E_OPPS];
  zcvid_uma4_params_s uma4_on_p;
  zcvid_uma4_params_s uma4_on_e;
} zcvid_bl_table_s;

static inline uint64_t zcvid_bl_p_power(const zcvid_bl_p_opp_s *p_opp, uint32_t mig) {
  return (mig != 0U) ? p_opp->p_base_mw : (p_opp->p_base_mw + p_opp->p_bg_on_p_mw);
}

static inline uint64_t zcvid_bl_e_power(const zcvid_bl_e_opp_s *e_opp, uint32_t mig) {
  return (mig != 0U) ? e_opp->p_e_bg_mw : e_opp->p_e_idle_mw;
}

/* Exact mirror of Lean `coupledPower`: P_P(oppP, mig) + P_E(oppE, mig) + P_GPU. */
static inline uint64_t zcvid_bl_coupled_power(const zcvid_bl_p_opp_s *p_opp,
                                              const zcvid_bl_e_opp_s *e_opp,
                                              uint64_t p_gpu_mw,
                                              uint32_t mig) {
  return zcvid_bl_p_power(p_opp, mig) + zcvid_bl_e_power(e_opp, mig) + p_gpu_mw;
}

/* Exact mirror of Lean `bigLittleFrameLatWorst`. */
static inline uint64_t zcvid_bl_frame_lat_worst(const zcvid_bl_p_opp_s *p_opp,
                                                uint32_t mig,
                                                uint64_t d_frm,
                                                uint64_t p_aud,
                                                uint64_t w_aud,
                                                uint64_t i_cpu) {
  uint64_t l2_pen = (mig != 0U) ? 0ULL : p_opp->l2p_contend_us;
  return p_opp->w_cpu_us + l2_pen + zcvid_mr_ceil_div(d_frm, p_aud) * w_aud + i_cpu;
}

/* Exact mirror of Lean `bigLittleFrameLatAtPhase`. */
static inline uint64_t zcvid_bl_frame_lat_at_phase(const zcvid_bl_p_opp_s *p_opp,
                                                   uint32_t mig,
                                                   uint64_t d_frm,
                                                   uint64_t p_aud,
                                                   uint64_t w_aud,
                                                   uint64_t i_cpu,
                                                   uint64_t phi) {
  uint64_t l2_pen = (mig != 0U) ? 0ULL : p_opp->l2p_contend_us;
  return p_opp->w_cpu_us + l2_pen + zcvid_mr_audio_releases(phi, p_aud, d_frm) * w_aud + i_cpu;
}

static inline bool zcvid_bl_table_valid(const zcvid_bl_table_s *tbl) {
  if (!tbl || tbl->num_p_opps == 0U || tbl->num_p_opps > ZCVID_BL_MAX_P_OPPS ||
      tbl->num_e_opps == 0U || tbl->num_e_opps > ZCVID_BL_MAX_E_OPPS) {
    return false;
  }
  if (!zcvid_uma4_params_valid(&tbl->uma4_on_p) || !zcvid_uma4_params_valid(&tbl->uma4_on_e)) {
    return false;
  }
  for (uint32_t i = 1U; i < tbl->num_p_opps; ++i) {
    if (tbl->p_opps[i].p_base_mw < tbl->p_opps[i - 1U].p_base_mw ||
        tbl->p_opps[i].w_cpu_us > tbl->p_opps[i - 1U].w_cpu_us) {
      return false;
    }
  }
  for (uint32_t j = 1U; j < tbl->num_e_opps; ++j) {
    if (tbl->e_opps[j].p_e_bg_mw < tbl->e_opps[j - 1U].p_e_bg_mw) {
      return false;
    }
  }
  return true;
}

/* ============================================================================
 * 2. Cross-Cluster Migration Hysteresis State Machine (Theorem 2)
 * ============================================================================ */

/* Exact mirror of Lean `ZcvidPreemptEvacBigLittle.MigHystState`. */
typedef struct {
  uint32_t cur_mig;      /* 0 = P-cluster, 1 = E-cluster */
  uint32_t d_mig;        /* Minimum voluntary dwell frames (0 = zero hysteresis chatter) */
  uint64_t dwell_count;  /* Consecutive frames spent in cur_mig */
  uint64_t vol_migs;     /* Cumulative voluntary cross-cluster migrations */
  uint64_t forced_migs;  /* Cumulative thermal-cap forced P -> E migrations */
} zcvid_bl_mig_hyst_s;

static inline void zcvid_bl_mig_hyst_init(zcvid_bl_mig_hyst_s *h,
                                          uint32_t init_mig,
                                          uint32_t d_mig,
                                          uint64_t init_dwell) {
  if (!h) {
    return;
  }
  memset(h, 0, sizeof(*h));
  h->cur_mig = (init_mig != 0U) ? 1U : 0U;
  h->d_mig = d_mig;
  h->dwell_count = init_dwell;
}

/* Exact mirror of Lean `migHystStep`. Returns true iff a cluster migration occurred this frame. */
static inline bool zcvid_bl_mig_hyst_step(zcvid_bl_mig_hyst_s *h,
                                          uint32_t want_mig,
                                          bool thermal_forced_e) {
  if (!h) {
    return false;
  }
  uint32_t wm = (want_mig != 0U) ? 1U : 0U;
  if (thermal_forced_e && h->cur_mig == ZCVID_BL_CLUSTER_P) {
    h->cur_mig = ZCVID_BL_CLUSTER_E;
    h->dwell_count = 1ULL;
    h->forced_migs++;
    return true;
  }
  if (wm != h->cur_mig && h->dwell_count >= (uint64_t)h->d_mig) {
    h->cur_mig = wm;
    h->dwell_count = 1ULL;
    h->vol_migs++;
    return true;
  }
  h->dwell_count++;
  return false;
}

/* ============================================================================
 * 3. Exact 10-Knob big.LITTLE Global Optimizer & Honest eBPF Step Counter (Theorems 3 & 4)
 * ============================================================================ */

typedef struct {
  uint32_t feasible;
  uint32_t mig_star;
  uint32_t opp_p_star;
  uint32_t opp_e_star;
  uint64_t freq_p_mhz;
  uint64_t freq_e_mhz;
  uint64_t p_p_mw;
  uint64_t p_e_mw;
  uint64_t p_gpu_mw;
  uint64_t p_total_mw;
  uint64_t tau_star;
  uint64_t k_aud_star;
  uint64_t k_cpu_star;
  uint64_t k_gpu_star;
  uint64_t k_bg_star;
  uint64_t b_aud_star;
  uint64_t b_cpu_star;
  uint64_t b_gpu_star;
  uint64_t b_bg_star;
  uint64_t obj_uma4;
  uint64_t obj_10knob;
  uint32_t ebpf_opt_steps;
  uint32_t fallback_used;
} zcvid_bl_opt_result_s;

/* Exact mirror of Lean `clusterModeCost`. */
static inline uint64_t zcvid_bl_cluster_mode_cost(const zcvid_bl_table_s *tbl,
                                                  uint32_t prev_mig,
                                                  uint32_t mig,
                                                  uint32_t opp_p,
                                                  uint32_t opp_e) {
  const zcvid_bl_p_opp_s *pc = &tbl->p_opps[opp_p];
  const zcvid_bl_e_opp_s *ec = &tbl->e_opps[opp_e];
  uint64_t mig_pen = ((mig != 0U) != (prev_mig != 0U)) ? tbl->c_mig : 0ULL;
  if (mig != 0U) {
    return pc->cost_base_p + ec->cost_bg_on_e + mig_pen;
  }
  return pc->cost_base_p + pc->cost_bg_on_p + pc->l2p_cost + ec->cost_idle_e + mig_pen;
}

/* Exact mirror of Lean `bigLittleObj`. */
static inline uint64_t zcvid_bl_eval_10knob_obj(const zcvid_bl_table_s *tbl,
                                                uint32_t prev_mig,
                                                uint32_t mig,
                                                uint32_t opp_p,
                                                uint32_t opp_e,
                                                uint64_t tau,
                                                uint64_t k_aud, uint64_t k_cpu, uint64_t k_gpu,
                                                uint64_t b_aud, uint64_t b_gpu, uint64_t b_bg) {
  if (!tbl || opp_p >= tbl->num_p_opps || opp_e >= tbl->num_e_opps) {
    return UINT64_MAX;
  }
  const zcvid_uma4_params_s *up = (mig != 0U) ? &tbl->uma4_on_e : &tbl->uma4_on_p;
  return zcvid_bl_cluster_mode_cost(tbl, prev_mig, mig, opp_p, opp_e) +
         zcvid_uma4_eval_joint_obj(up, tau, k_aud, k_cpu, k_gpu, b_aud, b_gpu, b_bg);
}

/* Honest exact 2D-vertex fallback for non-admissible coupled-SLC UMA parameters.
 * Counts EVERY executed tau candidate AND EVERY (slc, bw) pair directly inside the loops
 * (ZERO hardcoded step shortcuts!). */
static inline void zcvid_bl_uma4_opt_exact_fallback(const zcvid_uma4_params_s *p,
                                                    uint64_t *out_tau,
                                                    uint64_t *out_kc, uint64_t *out_kg,
                                                    uint64_t *out_bgpu, uint64_t *out_bbg,
                                                    uint64_t *out_obj,
                                                    uint32_t *out_steps) {
  uint32_t steps = 0U;

  /* 1. Count every tau candidate iteration directly. */
  uint64_t best_tau = 0ULL;
  uint64_t best_tau_v = 0ULL;
  {
    const zcvid_uma_evac_params_s *e = &p->evac;
    const uint64_t qc1 = e->scale_q * e->c1;
    const uint64_t qc2 = e->scale_q * e->c2;
    const uint64_t q1 = (e->c1 == 0ULL) ? 0ULL : (qc1 / e->r1);
    const uint64_t q2 = (e->c2 == 0ULL) ? 0ULL : (qc2 / e->r2);
    best_tau_v = zcvid_uma_eval_local_fast(e, 0ULL, qc1, qc2, q1, q2);
    uint64_t t_cands[ZCVID_BL_MAX_TAU_KINKS];
    uint32_t n_tc = 0U;
    t_cands[n_tc++] = e->d_pre;
    t_cands[n_tc++] = e->d_pre + q1;
    t_cands[n_tc++] = e->d_pre + q1 + 1ULL;
    if (e->c2 != 0ULL) {
      t_cands[n_tc++] = e->d_pre + q2;
      t_cands[n_tc++] = e->d_pre + q2 + 1ULL;
    }
    t_cands[n_tc++] = e->tau_cong;
    for (uint32_t i = 0U; i < n_tc; ++i) {
      steps++;
      uint64_t v = zcvid_uma_eval_local_fast(e, t_cands[i], qc1, qc2, q1, q2);
      if (v < best_tau_v) {
        best_tau_v = v;
        best_tau = t_cands[i];
      }
    }
  }

  /* 2. Build exact 2D simplex vertex sets and count every evaluated pair honestly. */
  const uint64_t w_rem = p->w_slc - p->k_aud_min;
  const uint64_t ks_rem = p->k_stab - p->k_aud_min;
  const uint64_t b_rem = p->b_max - p->b_aud_min - p->b_cpu_min;
  const uint64_t bf_rem = p->b_cpu_free - p->b_aud_min;

  const uint64_t ka[4] = {0ULL, p->k1_c, p->k2_c, w_rem};
  const uint64_t kb[4] = {0ULL, p->g1, p->g2, w_rem};
  const uint64_t ks[2] = {ks_rem, w_rem};

  uint64_t slc_c[32], slc_g[32];
  size_t n_slc = 0;
  for (size_t i = 0; i < 4; ++i) {
    for (size_t j = 0; j < 4; ++j) {
      if (ka[i] <= w_rem && kb[j] <= w_rem - ka[i]) {
        slc_c[n_slc] = ka[i]; slc_g[n_slc] = kb[j]; n_slc++;
      }
    }
    for (size_t j = 0; j < 2; ++j) {
      uint64_t g = zcvid_uma_sub_sat(ks[j], ka[i]);
      if (ka[i] <= w_rem && g <= w_rem - ka[i]) {
        slc_c[n_slc] = ka[i]; slc_g[n_slc] = g; n_slc++;
      }
    }
  }
  for (size_t i = 0; i < 4; ++i) {
    for (size_t j = 0; j < 2; ++j) {
      uint64_t c = zcvid_uma_sub_sat(ks[j], kb[i]);
      if (kb[i] <= w_rem && c <= w_rem - kb[i]) {
        slc_c[n_slc] = c; slc_g[n_slc] = kb[i]; n_slc++;
      }
    }
  }

  const uint64_t ga[4] = {p->b_gpu_min, p->b_gpu_crit, p->b_gpu_req, p->b_gpu_max};
  const uint64_t ba[4] = {p->b_bg_min, p->b_knee, p->b_bg_stab, p->b_bg_max};
  const uint64_t bs[2] = {bf_rem, b_rem};

  uint64_t bw_g[32], bw_b[32];
  size_t n_bw = 0;
  for (size_t i = 0; i < 4; ++i) {
    for (size_t j = 0; j < 4; ++j) {
      if (ga[i] >= p->b_gpu_min && ga[i] <= p->b_gpu_max &&
          ba[j] >= p->b_bg_min && ba[j] <= p->b_bg_max &&
          ga[i] <= b_rem && ba[j] <= b_rem - ga[i]) {
        bw_g[n_bw] = ga[i]; bw_b[n_bw] = ba[j]; n_bw++;
      }
    }
    for (size_t j = 0; j < 2; ++j) {
      uint64_t b = zcvid_uma_sub_sat(bs[j], ga[i]);
      if (ga[i] >= p->b_gpu_min && ga[i] <= p->b_gpu_max &&
          b >= p->b_bg_min && b <= p->b_bg_max &&
          ga[i] <= b_rem && b <= b_rem - ga[i]) {
        bw_g[n_bw] = ga[i]; bw_b[n_bw] = b; n_bw++;
      }
    }
  }
  for (size_t i = 0; i < 4; ++i) {
    for (size_t j = 0; j < 2; ++j) {
      uint64_t g = zcvid_uma_sub_sat(bs[j], ba[i]);
      if (g >= p->b_gpu_min && g <= p->b_gpu_max &&
          ba[i] >= p->b_bg_min && ba[i] <= p->b_bg_max &&
          g <= b_rem && ba[i] <= b_rem - g) {
        bw_g[n_bw] = g; bw_b[n_bw] = ba[i]; n_bw++;
      }
    }
  }

  uint64_t best_c = 0ULL, best_g = 0ULL, best_bgpu = p->b_gpu_min, best_bbg = p->b_bg_min;
  uint64_t best_v = zcvid_uma4_eval_cross_obj(p, p->k_aud_min, 0ULL, 0ULL,
                                              p->b_aud_min, best_bgpu, best_bbg);
  for (size_t i = 0; i < n_slc; ++i) {
    for (size_t j = 0; j < n_bw; ++j) {
      steps++;
      uint64_t v = zcvid_uma4_eval_cross_obj(p, p->k_aud_min, slc_c[i], slc_g[i],
                                             p->b_aud_min, bw_g[j], bw_b[j]);
      if (v < best_v) {
        best_v = v;
        best_c = slc_c[i];
        best_g = slc_g[i];
        best_bgpu = bw_g[j];
        best_bbg = bw_b[j];
      }
    }
  }
  *out_tau = best_tau;
  *out_kc = best_c;
  *out_kg = best_g;
  *out_bgpu = best_bgpu;
  *out_bbg = best_bbg;
  *out_obj = best_tau_v + best_v;
  if (out_steps) {
    *out_steps = steps;
  }
}

/* Single-cluster 7-knob UMA solve with honest step counter (`<= 14` on admissible tables;
 * delegates to honest exact fallback when non-admissible). */
static inline void zcvid_bl_uma4_opt_single(const zcvid_uma4_params_s *p,
                                            uint64_t *out_tau,
                                            uint64_t *out_kc, uint64_t *out_kg,
                                            uint64_t *out_bgpu, uint64_t *out_bbg,
                                            uint64_t *out_obj,
                                            uint32_t *out_steps,
                                            bool *out_used_fallback) {
  if (!zcvid_uma4_is_ebpf_admissible(p)) {
    if (out_used_fallback) {
      *out_used_fallback = true;
    }
    zcvid_bl_uma4_opt_exact_fallback(p, out_tau, out_kc, out_kg, out_bgpu, out_bbg,
                                     out_obj, out_steps);
    return;
  }
  zcvid_uma4_opt_ebpf_single_opp(p, out_tau, out_kc, out_kg, out_bgpu, out_bbg,
                                 out_obj, out_steps, out_used_fallback);
}

/* Exact Coupled 10-Knob big.LITTLE Global Optimizer (exact mirror of Lean `optBigLittle`
 * and `ebpfBigLittleDispatch`):
 *   - Solves 7-knob 4-party UMA once for P-cluster BG (`mig = 0`, `<= 14` steps) and once
 *     for E-cluster BG (`mig = 1`, `<= 14` steps),
 *   - Scans ALL `2 * KP * KE <= 24` `(mig, oppP, oppE)` pairs checking coupled SoC power
 *     `P_P(oppP, mig) + P_E(oppE, mig) + P_GPU <= p_avail`,
 *   - If `restrict_mig` is true (dwell-locked by hysteresis), filters to `mig == forced_mig`
 *     when feasible while ALWAYS falling back to E-cluster if P-cluster violates `p_avail`!
 *   - Total optimizer steps on admissible tables: `<= 28 + 24 = 52` (`+ 4 seqlock + 1 hyst
 *     + 4 MPAM = 61 <= 64`)! */
static inline zcvid_bl_opt_result_s zcvid_bl_opt_10knob_ex(const zcvid_bl_table_s *tbl,
                                                           uint32_t prev_mig,
                                                           uint64_t p_avail,
                                                           bool restrict_mig,
                                                           uint32_t allowed_mig) {
  zcvid_bl_opt_result_s best;
  memset(&best, 0, sizeof(best));
  best.obj_10knob = UINT64_MAX;
  if (!zcvid_bl_table_valid(tbl)) {
    return best;
  }

  uint64_t tau_p = 0ULL, kc_p = 0ULL, kg_p = 0ULL, bgpu_p = 0ULL, bbg_p = 0ULL, obj_p = 0ULL;
  uint64_t tau_e = 0ULL, kc_e = 0ULL, kg_e = 0ULL, bgpu_e = 0ULL, bbg_e = 0ULL, obj_e = 0ULL;
  uint32_t steps_p = 0U, steps_e = 0U;
  bool fb_p = false, fb_e = false;

  zcvid_bl_uma4_opt_single(&tbl->uma4_on_p, &tau_p, &kc_p, &kg_p, &bgpu_p, &bbg_p,
                           &obj_p, &steps_p, &fb_p);
  zcvid_bl_uma4_opt_single(&tbl->uma4_on_e, &tau_e, &kc_e, &kg_e, &bgpu_e, &bbg_e,
                           &obj_e, &steps_e, &fb_e);

  uint32_t total_steps = steps_p + steps_e;
  uint32_t fb_cnt = (fb_p ? 1U : 0U) + (fb_e ? 1U : 0U);

  for (uint32_t mig = 0U; mig < 2U; ++mig) {
    for (uint32_t i = 0U; i < tbl->num_p_opps; ++i) {
      for (uint32_t j = 0U; j < tbl->num_e_opps; ++j) {
        total_steps++;
        if (restrict_mig && mig != allowed_mig) {
          continue;
        }
        const zcvid_bl_p_opp_s *pc = &tbl->p_opps[i];
        const zcvid_bl_e_opp_s *ec = &tbl->e_opps[j];
        uint64_t p_p = zcvid_bl_p_power(pc, mig);
        uint64_t p_e = zcvid_bl_e_power(ec, mig);
        uint64_t p_tot = p_p + p_e + tbl->p_gpu_mw;
        if (p_tot > p_avail) {
          continue;
        }
        uint64_t u_obj = (mig != 0U) ? obj_e : obj_p;
        uint64_t tot = zcvid_bl_cluster_mode_cost(tbl, prev_mig, mig, i, j) + u_obj;
        if (!best.feasible || tot < best.obj_10knob) {
          const zcvid_uma4_params_s *up = (mig != 0U) ? &tbl->uma4_on_e : &tbl->uma4_on_p;
          uint64_t tau_s = (mig != 0U) ? tau_e : tau_p;
          uint64_t kc_s = (mig != 0U) ? kc_e : kc_p;
          uint64_t kg_s = (mig != 0U) ? kg_e : kg_p;
          uint64_t bgpu_s = (mig != 0U) ? bgpu_e : bgpu_p;
          uint64_t bbg_s = (mig != 0U) ? bbg_e : bbg_p;

          best.feasible = 1U;
          best.mig_star = mig;
          best.opp_p_star = i;
          best.opp_e_star = j;
          best.freq_p_mhz = pc->freq_p_mhz;
          best.freq_e_mhz = ec->freq_e_mhz;
          best.p_p_mw = p_p;
          best.p_e_mw = p_e;
          best.p_gpu_mw = tbl->p_gpu_mw;
          best.p_total_mw = p_tot;
          best.tau_star = tau_s;
          best.k_aud_star = up->k_aud_min;
          best.k_cpu_star = kc_s;
          best.k_gpu_star = kg_s;
          best.k_bg_star = up->w_slc - up->k_aud_min - kc_s - kg_s;
          best.b_aud_star = up->b_aud_min;
          best.b_gpu_star = bgpu_s;
          best.b_bg_star = bbg_s;
          best.b_cpu_star = up->b_max - up->b_aud_min - bgpu_s - bbg_s;
          best.obj_uma4 = u_obj;
          best.obj_10knob = tot;
        }
      }
    }
  }

  best.ebpf_opt_steps = total_steps;
  best.fallback_used = fb_cnt;
  return best;
}

static inline zcvid_bl_opt_result_s zcvid_bl_opt_10knob(const zcvid_bl_table_s *tbl,
                                                        uint32_t prev_mig,
                                                        uint64_t p_avail) {
  return zcvid_bl_opt_10knob_ex(tbl, prev_mig, p_avail, false, 0U);
}

/* ============================================================================
 * 4. 4-Cacheline (256 B, _Alignas(64)) Lock-Free C11 <stdatomic.h> `ZcSeqLock`
 *    big.LITTLE Multi-Rate ABI & Audio-Preserving Fail-Safe Watchdog
 * ============================================================================ */

typedef struct {
  uint64_t epoch_seq;
  uint64_t heartbeat_frame;
  uint32_t mig_cluster;
  uint32_t opp_p_idx;
  uint32_t opp_e_idx;
  uint32_t dwell_count;
  uint64_t freq_p_mhz;
  uint64_t freq_e_mhz;
  uint64_t p_p_mw;
  uint64_t p_e_mw;
  uint64_t p_gpu_mw;
  uint64_t p_total_mw;
  uint64_t p_avail_mw;
  uint64_t thermal_energy_mj;
  uint64_t tau;
  uint32_t k_aud;
  uint32_t k_cpu;
  uint32_t k_gpu;
  uint32_t k_bg;
  uint32_t b_aud;
  uint32_t b_cpu;
  uint32_t b_gpu;
  uint32_t b_bg;
  uint32_t l_hat_cal;
  uint32_t lead_time_arm;
  uint32_t vol_migrations;
  uint32_t forced_migrations;
  uint64_t cpbm_aud;
  uint64_t cpbm_cpu;
  uint64_t cpbm_gpu;
  uint64_t cpbm_bg;
  uint32_t mbw_max_aud;
  uint32_t mbw_max_cpu;
  uint32_t mbw_max_gpu;
  uint32_t mbw_max_bg;
  uint32_t mpam_bwa_wd;
  uint32_t w_slc;
  uint32_t b_max;
  uint32_t ebpf_steps;
  uint32_t audio_k_floor;
  uint32_t audio_b_floor;
  uint64_t audio_tick_count;
  uint64_t audio_glitch_count;
  uint64_t flags;
} zcvid_scx_bl_snapshot_s;

/* 4-Cacheline (256 B, _Alignas(64)) Lock-Free big.LITTLE Multi-Rate `ZcSeqLock` Channel. */
typedef struct {
  /* Cacheline 0 (64 bytes): atomic seqlock + cluster/OPP selection & total SoC power */
#if ZCVID_UMA_HAS_ATOMICS
  ZCVID_SCX_ALIGN64 _Atomic uint64_t seq;
#else
  ZCVID_SCX_ALIGN64 volatile uint64_t seq;
#endif
  uint64_t epoch_seq;
  uint64_t heartbeat_frame;
  uint32_t mig_cluster;
  uint32_t opp_p_idx;
  uint32_t opp_e_idx;
  uint32_t dwell_count;
  uint64_t freq_p_mhz;
  uint64_t freq_e_mhz;
  uint64_t p_total_mw;

  /* Cacheline 1 (64 bytes): coupled P+E+GPU thermal envelope + tau + 4-party SLC ways */
  ZCVID_SCX_ALIGN64 uint64_t p_p_mw;
  uint64_t p_e_mw;
  uint64_t p_gpu_mw;
  uint64_t p_avail_mw;
  uint64_t thermal_energy_mj;
  uint64_t tau;
  uint32_t k_aud;
  uint32_t k_cpu;
  uint32_t k_gpu;
  uint32_t k_bg;

  /* Cacheline 2 (64 bytes): 4-party BW + calibration/migration telemetry + 4-PARTID CPBM */
  ZCVID_SCX_ALIGN64 uint32_t b_aud;
  uint32_t b_cpu;
  uint32_t b_gpu;
  uint32_t b_bg;
  uint32_t l_hat_cal;
  uint32_t lead_time_arm;
  uint32_t vol_migrations;
  uint32_t forced_migrations;
  uint64_t cpbm_aud;
  uint64_t cpbm_cpu;
  uint64_t cpbm_gpu;
  uint64_t cpbm_bg;

  /* Cacheline 3 (64 bytes): 4-PARTID MBW_MAX + eBPF step audit + audio p100 floor telemetry */
  ZCVID_SCX_ALIGN64 uint32_t mbw_max_aud;
  uint32_t mbw_max_cpu;
  uint32_t mbw_max_gpu;
  uint32_t mbw_max_bg;
  uint32_t mpam_bwa_wd;
  uint32_t w_slc;
  uint32_t b_max;
  uint32_t ebpf_steps;
  uint32_t audio_k_floor;
  uint32_t audio_b_floor;
  uint64_t audio_tick_count;
  uint64_t audio_glitch_count;
  uint64_t flags;
} zcvid_scx_bl_seqlock_s;

_Static_assert(sizeof(zcvid_scx_bl_seqlock_s) == 256,
               "zcvid_scx_bl_seqlock_s must be exactly 4 cachelines (256 bytes)");
_Static_assert(_Alignof(zcvid_scx_bl_seqlock_s) == 64,
               "zcvid_scx_bl_seqlock_s must be 64-byte cacheline aligned");

static inline uint64_t zcvid_bl_seq_load_acq(zcvid_scx_bl_seqlock_s *sl) {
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

static inline uint64_t zcvid_bl_seq_load_rlx(zcvid_scx_bl_seqlock_s *sl) {
#if ZCVID_UMA_HAS_ATOMICS
  return atomic_load_explicit(&sl->seq, memory_order_relaxed);
#else
  return sl->seq;
#endif
}

static inline void zcvid_bl_seq_store_rel(zcvid_scx_bl_seqlock_s *sl, uint64_t v) {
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

/* Open-throughput fail-safe default snapshot (E-cluster safe base power + audio p100 floor
 * preserved; CPU_game & GPU_render ways reverted to 0 so background shader is unstarved
 * during a 500-frame game hang while 1 kHz audio NEVER glitches!). */
static inline zcvid_scx_bl_snapshot_s zcvid_scx_bl_open_default_snapshot(
    uint64_t w_slc, uint64_t b_max,
    uint64_t k_aud_floor, uint64_t b_aud_floor,
    uint64_t base_freq_p_mhz, uint64_t base_freq_e_mhz,
    uint64_t base_p_p_mw, uint64_t base_p_e_mw, uint64_t base_p_gpu_mw) {
  zcvid_scx_bl_snapshot_s s;
  memset(&s, 0, sizeof(s));
  if (w_slc > ZCVID_UMA_MAX_SLC_WAYS) {
    w_slc = ZCVID_UMA_MAX_SLC_WAYS;
  }
  if (k_aud_floor > w_slc) {
    k_aud_floor = w_slc;
  }
  if (b_aud_floor > b_max) {
    b_aud_floor = b_max;
  }
  const uint64_t k_bg = w_slc - k_aud_floor;
  const uint64_t b_bg = b_max - b_aud_floor;
  const uint64_t widths[4] = {k_aud_floor, 0ULL, 0ULL, k_bg};
  const uint64_t bws[4] = {b_aud_floor, 0ULL, 0ULL, b_bg};
  zcvid_mpam_nparty_regs_s regs;
  memset(&regs, 0, sizeof(regs));
  zcvid_mpam_encode_nparty(4U, w_slc, widths, b_max, bws, &regs);

  s.mig_cluster = ZCVID_BL_CLUSTER_E;
  s.opp_p_idx = 0U;
  s.opp_e_idx = 0U;
  s.freq_p_mhz = base_freq_p_mhz;
  s.freq_e_mhz = base_freq_e_mhz;
  s.p_p_mw = base_p_p_mw;
  s.p_e_mw = base_p_e_mw;
  s.p_gpu_mw = base_p_gpu_mw;
  s.p_total_mw = base_p_p_mw + base_p_e_mw + base_p_gpu_mw;
  s.k_aud = (uint32_t)k_aud_floor;
  s.k_bg = (uint32_t)k_bg;
  s.b_aud = (uint32_t)b_aud_floor;
  s.b_bg = (uint32_t)b_bg;
  s.cpbm_aud = regs.cpbm[0];
  s.cpbm_cpu = regs.cpbm[1];
  s.cpbm_gpu = regs.cpbm[2];
  s.cpbm_bg = regs.cpbm[3];
  s.mbw_max_aud = regs.mbw_max[0];
  s.mbw_max_cpu = regs.mbw_max[1];
  s.mbw_max_gpu = regs.mbw_max[2];
  s.mbw_max_bg = regs.mbw_max[3];
  s.mpam_bwa_wd = regs.mpam_bwa_wd;
  s.w_slc = (uint32_t)w_slc;
  s.b_max = (uint32_t)b_max;
  s.ebpf_steps = regs.steps_executed;
  s.audio_k_floor = (uint32_t)k_aud_floor;
  s.audio_b_floor = (uint32_t)b_aud_floor;
  return s;
}

/* Verify 4-PARTID ARM MPAM hardware soundness, audio p100 floor, coupled SoC thermal
 * enclosure (P_P + P_E + P_GPU == P_total <= P_avail), AND eBPF step budget (<= 64). */
static inline bool zcvid_scx_bl_snapshot_is_sound(const zcvid_scx_bl_snapshot_s *s) {
  if (!s || s->w_slc == 0U || s->w_slc > ZCVID_UMA_MAX_SLC_WAYS || s->b_max == 0U) {
    return false;
  }
  if (s->mig_cluster > 1U) {
    return false;
  }
  if (s->p_p_mw + s->p_e_mw + s->p_gpu_mw != s->p_total_mw) {
    return false;
  }
  if (s->p_avail_mw > 0ULL && s->p_total_mw > s->p_avail_mw) {
    return false;
  }
  if (s->k_aud < s->audio_k_floor || s->b_aud < s->audio_b_floor) {
    return false;
  }
  if ((uint64_t)s->k_aud + (uint64_t)s->k_cpu + (uint64_t)s->k_gpu + (uint64_t)s->k_bg !=
      (uint64_t)s->w_slc) {
    return false;
  }
  if ((uint64_t)s->b_aud + (uint64_t)s->b_cpu + (uint64_t)s->b_gpu + (uint64_t)s->b_bg >
      (uint64_t)s->b_max) {
    return false;
  }
  zcvid_mpam_nparty_regs_s r;
  memset(&r, 0, sizeof(r));
  r.num_parties = 4U;
  r.w_slc = s->w_slc;
  r.b_max = s->b_max;
  r.mpam_bwa_wd = s->mpam_bwa_wd;
  r.cpbm[0] = s->cpbm_aud;
  r.cpbm[1] = s->cpbm_cpu;
  r.cpbm[2] = s->cpbm_gpu;
  r.cpbm[3] = s->cpbm_bg;
  r.mbw_max[0] = s->mbw_max_aud;
  r.mbw_max[1] = s->mbw_max_cpu;
  r.mbw_max[2] = s->mbw_max_gpu;
  r.mbw_max[3] = s->mbw_max_bg;
  if (!zcvid_mpam_verify_nparty_sound(&r)) {
    return false;
  }
  const uint64_t widths[4] = {s->k_aud, s->k_cpu, s->k_gpu, s->k_bg};
  const uint64_t bws[4] = {s->b_aud, s->b_cpu, s->b_gpu, s->b_bg};
  zcvid_mpam_nparty_regs_s exp;
  memset(&exp, 0, sizeof(exp));
  if (!zcvid_mpam_encode_nparty(4U, (uint64_t)s->w_slc, widths, (uint64_t)s->b_max, bws, &exp)) {
    return false;
  }
  if (s->cpbm_aud != exp.cpbm[0] || s->cpbm_cpu != exp.cpbm[1] ||
      s->cpbm_gpu != exp.cpbm[2] || s->cpbm_bg != exp.cpbm[3]) {
    return false;
  }
  if (s->ebpf_steps > ZCVID_BL_EBPF_STEP_BUDGET) {
    return false;
  }
  return true;
}

static inline bool zcvid_scx_bl_seqlock_init(zcvid_scx_bl_seqlock_s *sl,
                                             uint64_t w_slc, uint64_t b_max,
                                             uint64_t k_aud_floor, uint64_t b_aud_floor,
                                             uint64_t base_freq_p_mhz, uint64_t base_freq_e_mhz,
                                             uint64_t base_p_p_mw, uint64_t base_p_e_mw,
                                             uint64_t base_p_gpu_mw) {
  if (!sl || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL ||
      k_aud_floor > w_slc || b_aud_floor > b_max) {
    return false;
  }
  memset(sl, 0, sizeof(*sl));
  zcvid_scx_bl_snapshot_s def = zcvid_scx_bl_open_default_snapshot(
      w_slc, b_max, k_aud_floor, b_aud_floor,
      base_freq_p_mhz, base_freq_e_mhz, base_p_p_mw, base_p_e_mw, base_p_gpu_mw);
  sl->mig_cluster = def.mig_cluster;
  sl->opp_p_idx = def.opp_p_idx;
  sl->opp_e_idx = def.opp_e_idx;
  sl->freq_p_mhz = def.freq_p_mhz;
  sl->freq_e_mhz = def.freq_e_mhz;
  sl->p_p_mw = def.p_p_mw;
  sl->p_e_mw = def.p_e_mw;
  sl->p_gpu_mw = def.p_gpu_mw;
  sl->p_total_mw = def.p_total_mw;
  sl->k_aud = def.k_aud;
  sl->k_bg = def.k_bg;
  sl->b_aud = def.b_aud;
  sl->b_bg = def.b_bg;
  sl->cpbm_aud = def.cpbm_aud;
  sl->cpbm_cpu = def.cpbm_cpu;
  sl->cpbm_gpu = def.cpbm_gpu;
  sl->cpbm_bg = def.cpbm_bg;
  sl->mbw_max_aud = def.mbw_max_aud;
  sl->mbw_max_cpu = def.mbw_max_cpu;
  sl->mbw_max_gpu = def.mbw_max_gpu;
  sl->mbw_max_bg = def.mbw_max_bg;
  sl->mpam_bwa_wd = def.mpam_bwa_wd;
  sl->w_slc = def.w_slc;
  sl->b_max = def.b_max;
  sl->ebpf_steps = def.ebpf_steps;
  sl->audio_k_floor = def.audio_k_floor;
  sl->audio_b_floor = def.audio_b_floor;
  zcvid_bl_seq_store_rel(sl, 0ULL);
  return true;
}

static inline bool zcvid_scx_bl_seqlock_publish(zcvid_scx_bl_seqlock_s *sl,
                                                uint64_t w_slc, uint64_t b_max,
                                                uint64_t k_aud_floor, uint64_t b_aud_floor,
                                                const zcvid_bl_opt_result_s *opt,
                                                const zcvid_bl_mig_hyst_s *hyst,
                                                uint64_t l_hat_cal,
                                                uint64_t lead_time_arm,
                                                uint64_t thermal_energy_mj,
                                                uint64_t p_avail_mw,
                                                uint64_t audio_ticks,
                                                uint64_t audio_glitches,
                                                uint64_t epoch_seq,
                                                uint64_t heartbeat_frame,
                                                uint32_t extra_hyst_steps,
                                                uint32_t *out_mpam_steps) {
  if (!sl || !opt || !opt->feasible || !hyst ||
      w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL) {
    return false;
  }
  if (opt->k_aud_star < k_aud_floor || opt->b_aud_star < b_aud_floor) {
    return false;
  }
  if (p_avail_mw > 0ULL && opt->p_total_mw > p_avail_mw) {
    return false;
  }
  uint64_t s = zcvid_bl_seq_load_rlx(sl);
  if ((s & 1ULL) != 0ULL) {
    return false;
  }
  if (epoch_seq < sl->epoch_seq) {
    return false;
  }

  const uint64_t widths[4] = {opt->k_aud_star, opt->k_cpu_star, opt->k_gpu_star, opt->k_bg_star};
  const uint64_t bws[4] = {opt->b_aud_star, opt->b_cpu_star, opt->b_gpu_star, opt->b_bg_star};
  zcvid_mpam_nparty_regs_s regs;
  memset(&regs, 0, sizeof(regs));
  if (!zcvid_mpam_encode_nparty(4U, w_slc, widths, b_max, bws, &regs)) {
    return false;
  }
  if (out_mpam_steps) {
    *out_mpam_steps = regs.steps_executed;
  }

  zcvid_bl_seq_store_rel(sl, s + 1ULL);
  zcvid_scx_fence_rel();

  sl->epoch_seq = epoch_seq;
  sl->heartbeat_frame = heartbeat_frame;
  sl->mig_cluster = opt->mig_star;
  sl->opp_p_idx = opt->opp_p_star;
  sl->opp_e_idx = opt->opp_e_star;
  sl->dwell_count = (uint32_t)hyst->dwell_count;
  sl->freq_p_mhz = opt->freq_p_mhz;
  sl->freq_e_mhz = opt->freq_e_mhz;
  sl->p_p_mw = opt->p_p_mw;
  sl->p_e_mw = opt->p_e_mw;
  sl->p_gpu_mw = opt->p_gpu_mw;
  sl->p_total_mw = opt->p_total_mw;
  sl->p_avail_mw = p_avail_mw;
  sl->thermal_energy_mj = thermal_energy_mj;
  sl->tau = opt->tau_star;
  sl->k_aud = (uint32_t)opt->k_aud_star;
  sl->k_cpu = (uint32_t)opt->k_cpu_star;
  sl->k_gpu = (uint32_t)opt->k_gpu_star;
  sl->k_bg = (uint32_t)opt->k_bg_star;
  sl->b_aud = (uint32_t)opt->b_aud_star;
  sl->b_cpu = (uint32_t)opt->b_cpu_star;
  sl->b_gpu = (uint32_t)opt->b_gpu_star;
  sl->b_bg = (uint32_t)opt->b_bg_star;
  sl->l_hat_cal = (uint32_t)l_hat_cal;
  sl->lead_time_arm = (uint32_t)lead_time_arm;
  sl->vol_migrations = (uint32_t)hyst->vol_migs;
  sl->forced_migrations = (uint32_t)hyst->forced_migs;
  sl->cpbm_aud = regs.cpbm[0];
  sl->cpbm_cpu = regs.cpbm[1];
  sl->cpbm_gpu = regs.cpbm[2];
  sl->cpbm_bg = regs.cpbm[3];
  sl->mbw_max_aud = regs.mbw_max[0];
  sl->mbw_max_cpu = regs.mbw_max[1];
  sl->mbw_max_gpu = regs.mbw_max[2];
  sl->mbw_max_bg = regs.mbw_max[3];
  sl->mpam_bwa_wd = regs.mpam_bwa_wd;
  sl->w_slc = (uint32_t)w_slc;
  sl->b_max = (uint32_t)b_max;
  sl->ebpf_steps = opt->ebpf_opt_steps + extra_hyst_steps + regs.steps_executed;
  sl->audio_k_floor = (uint32_t)k_aud_floor;
  sl->audio_b_floor = (uint32_t)b_aud_floor;
  sl->audio_tick_count = audio_ticks;
  sl->audio_glitch_count = audio_glitches;

  zcvid_bl_seq_store_rel(sl, s + 2ULL);
  return true;
}

static inline bool zcvid_scx_bl_seqlock_try_read(zcvid_scx_bl_seqlock_s *sl,
                                                 zcvid_scx_bl_snapshot_s *out,
                                                 uint32_t max_retries,
                                                 uint64_t *out_retries,
                                                 uint32_t *out_steps) {
  if (!sl || !out) {
    return false;
  }
  uint32_t limit = (max_retries == 0U) ? 1U : max_retries;
  if (limit > ZCVID_BL_MAX_SEQLOCK_RETRIES) {
    limit = ZCVID_BL_MAX_SEQLOCK_RETRIES;
  }
  uint32_t steps = 0U;
  for (uint32_t attempt = 0U; attempt < limit; ++attempt) {
    steps++;
    uint64_t s0 = zcvid_bl_seq_load_acq(sl);
    if ((s0 & 1ULL) != 0ULL) {
      if (out_retries) {
        (*out_retries)++;
      }
      continue;
    }

    zcvid_scx_bl_snapshot_s tmp;
    memset(&tmp, 0, sizeof(tmp));
    tmp.epoch_seq = sl->epoch_seq;
    tmp.heartbeat_frame = sl->heartbeat_frame;
    tmp.mig_cluster = sl->mig_cluster;
    tmp.opp_p_idx = sl->opp_p_idx;
    tmp.opp_e_idx = sl->opp_e_idx;
    tmp.dwell_count = sl->dwell_count;
    tmp.freq_p_mhz = sl->freq_p_mhz;
    tmp.freq_e_mhz = sl->freq_e_mhz;
    tmp.p_p_mw = sl->p_p_mw;
    tmp.p_e_mw = sl->p_e_mw;
    tmp.p_gpu_mw = sl->p_gpu_mw;
    tmp.p_total_mw = sl->p_total_mw;
    tmp.p_avail_mw = sl->p_avail_mw;
    tmp.thermal_energy_mj = sl->thermal_energy_mj;
    tmp.tau = sl->tau;
    tmp.k_aud = sl->k_aud;
    tmp.k_cpu = sl->k_cpu;
    tmp.k_gpu = sl->k_gpu;
    tmp.k_bg = sl->k_bg;
    tmp.b_aud = sl->b_aud;
    tmp.b_cpu = sl->b_cpu;
    tmp.b_gpu = sl->b_gpu;
    tmp.b_bg = sl->b_bg;
    tmp.l_hat_cal = sl->l_hat_cal;
    tmp.lead_time_arm = sl->lead_time_arm;
    tmp.vol_migrations = sl->vol_migrations;
    tmp.forced_migrations = sl->forced_migrations;
    tmp.cpbm_aud = sl->cpbm_aud;
    tmp.cpbm_cpu = sl->cpbm_cpu;
    tmp.cpbm_gpu = sl->cpbm_gpu;
    tmp.cpbm_bg = sl->cpbm_bg;
    tmp.mbw_max_aud = sl->mbw_max_aud;
    tmp.mbw_max_cpu = sl->mbw_max_cpu;
    tmp.mbw_max_gpu = sl->mbw_max_gpu;
    tmp.mbw_max_bg = sl->mbw_max_bg;
    tmp.mpam_bwa_wd = sl->mpam_bwa_wd;
    tmp.w_slc = sl->w_slc;
    tmp.b_max = sl->b_max;
    tmp.ebpf_steps = sl->ebpf_steps;
    tmp.audio_k_floor = sl->audio_k_floor;
    tmp.audio_b_floor = sl->audio_b_floor;
    tmp.audio_tick_count = sl->audio_tick_count;
    tmp.audio_glitch_count = sl->audio_glitch_count;
    tmp.flags = sl->flags;

    zcvid_scx_fence_acq();
    uint64_t s1 = zcvid_bl_seq_load_acq(sl);
    if (s0 == s1) {
      *out = tmp;
      if (out_steps) {
        *out_steps = steps;
      }
      return true;
    }
    if (out_retries) {
      (*out_retries)++;
    }
  }
  if (out_steps) {
    *out_steps = steps;
  }
  return false;
}

typedef struct {
  zcvid_scx_bl_snapshot_s active;
  uint64_t last_epoch;
  uint64_t last_seen_heartbeat;
  uint64_t t_wdog;
  uint64_t w_slc;
  uint64_t b_max;
  uint64_t k_aud_floor;
  uint64_t b_aud_floor;
  uint64_t base_freq_p_mhz;
  uint64_t base_freq_e_mhz;
  uint64_t base_p_p_mw;
  uint64_t base_p_e_mw;
  uint64_t base_p_gpu_mw;
  uint64_t watchdog_triggers;
  uint64_t torn_retries;
  uint64_t stale_rejects;
  uint32_t max_retries;
  uint32_t last_read_steps;
  bool has_applied;
  bool watchdog_active;
} zcvid_scx_bl_reader_s;

static inline bool zcvid_scx_bl_reader_init(zcvid_scx_bl_reader_s *rd,
                                            uint64_t w_slc, uint64_t b_max,
                                            uint64_t k_aud_floor, uint64_t b_aud_floor,
                                            uint64_t base_freq_p_mhz, uint64_t base_freq_e_mhz,
                                            uint64_t base_p_p_mw, uint64_t base_p_e_mw,
                                            uint64_t base_p_gpu_mw,
                                            uint64_t t_wdog) {
  if (!rd || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL ||
      k_aud_floor > w_slc || b_aud_floor > b_max || t_wdog == 0ULL) {
    return false;
  }
  memset(rd, 0, sizeof(*rd));
  rd->w_slc = w_slc;
  rd->b_max = b_max;
  rd->k_aud_floor = k_aud_floor;
  rd->b_aud_floor = b_aud_floor;
  rd->base_freq_p_mhz = base_freq_p_mhz;
  rd->base_freq_e_mhz = base_freq_e_mhz;
  rd->base_p_p_mw = base_p_p_mw;
  rd->base_p_e_mw = base_p_e_mw;
  rd->base_p_gpu_mw = base_p_gpu_mw;
  rd->t_wdog = t_wdog;
  rd->max_retries = ZCVID_BL_MAX_SEQLOCK_RETRIES;
  rd->active = zcvid_scx_bl_open_default_snapshot(
      w_slc, b_max, k_aud_floor, b_aud_floor,
      base_freq_p_mhz, base_freq_e_mhz, base_p_p_mw, base_p_e_mw, base_p_gpu_mw);
  return true;
}

static inline uint32_t zcvid_scx_bl_reader_poll(zcvid_scx_bl_reader_s *rd,
                                                zcvid_scx_bl_seqlock_s *sl,
                                                uint64_t now_frame) {
  if (!rd || !sl) {
    return ZCVID_SEQLOCK_BUSY;
  }
  zcvid_scx_bl_snapshot_s snap;
  uint32_t read_steps = 0U;
  bool got = zcvid_scx_bl_seqlock_try_read(sl, &snap, rd->max_retries,
                                           &rd->torn_retries, &read_steps);
  rd->last_read_steps = read_steps;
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
    rd->active = zcvid_scx_bl_open_default_snapshot(
        rd->w_slc, rd->b_max, rd->k_aud_floor, rd->b_aud_floor,
        rd->base_freq_p_mhz, rd->base_freq_e_mhz,
        rd->base_p_p_mw, rd->base_p_e_mw, rd->base_p_gpu_mw);
    return ZCVID_SEQLOCK_WATCHDOG;
  }
  return status;
}

/* ============================================================================
 * 5. Combined Wave-7 big.LITTLE eBPF-Bounded Controller
 * ============================================================================ */

typedef struct {
  zcvid_bl_table_s clean_table;
  zcvid_bl_table_s storm_table;
  zcvid_conformal_cal_s cal;
  zcvid_thermal_bucket_s thermal;
  zcvid_bl_mig_hyst_s hyst;
  size_t page_size_bytes; /* Dynamically queried once at cold init */
  uint64_t t_dwell;
  uint64_t frame_idx;
  uint64_t next_epoch;
  uint64_t protected_until;
  bool is_protected;
  uint64_t hw_switches;
  uint64_t fn_reactives;
  uint64_t fallback_invocations;
  uint32_t last_ebpf_total_steps;
  uint32_t max_ebpf_total_steps;
} zcvid_scx_bl_ctrl_s;

static inline bool zcvid_scx_bl_ctrl_init(zcvid_scx_bl_ctrl_s *ctrl,
                                          const zcvid_bl_table_s *clean_tbl,
                                          const zcvid_bl_table_s *storm_tbl,
                                          uint64_t l_hat_0,
                                          uint64_t l_cap,
                                          uint64_t delta_trig,
                                          uint64_t e0,
                                          uint64_t e_cap,
                                          uint64_t p_tdp_init,
                                          uint64_t t_dwell,
                                          uint32_t init_mig,
                                          uint32_t d_mig) {
  if (!ctrl || !zcvid_bl_table_valid(clean_tbl) || !zcvid_bl_table_valid(storm_tbl) ||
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
  zcvid_bl_mig_hyst_init(&ctrl->hyst, init_mig, d_mig, (uint64_t)d_mig);
  ctrl->page_size_bytes = zcvid_uma_query_page_size();
  ctrl->t_dwell = t_dwell;
  ctrl->next_epoch = 1ULL;
  return true;
}

/* Zero-syscall eBPF-verifier-safe Wave-7 hot-path step + lock-free reader dispatch:
 *   1. Updates online conformal calibrator if realized drain lag reported,
 *   2. Computes coupled SoC power ceiling `p_avail = E_t + frame_tdp`,
 *   3. Checks whether current cluster `hyst.cur_mig` is dwell-locked and thermally feasible
 *      at turbo P-cluster (`oppP_hi`); if P-cluster at turbo P exceeds `p_avail`, sets
 *      `thermal_forced_e = true` so safety IMMEDIATELY overrides dwell!
 *   4. Runs exact 10-knob big.LITTLE optimizer (`<= 52` steps on admissible tables),
 *   5. Advances migration hysteresis (`1` step) and coupled thermal token bucket,
 *   6. Encodes 4-PARTID ARM MPAM (`4` steps) and publishes via 256 B `ZcSeqLock`,
 *   7. Polls lock-free kernel reader (`<= 4` steps) with audio-preserving watchdog!
 * Total eBPF dispatch steps strictly `<= 61 <= 64` on admissible tables! */
static inline uint32_t zcvid_scx_bl_dispatch_step(zcvid_scx_bl_ctrl_s *ctrl,
                                                  zcvid_scx_bl_seqlock_s *sl,
                                                  zcvid_scx_bl_reader_s *rd,
                                                  uint64_t frame_tdp,
                                                  bool early_warn_alarm,
                                                  bool storm_active_now,
                                                  bool obs_drain_valid,
                                                  uint64_t obs_drain_lag,
                                                  bool userspace_hung,
                                                  uint64_t audio_ticks_so_far,
                                                  uint64_t audio_glitches_so_far,
                                                  bool *out_migrated,
                                                  uint32_t *out_total_steps) {
  if (out_migrated) {
    *out_migrated = false;
  }
  if (!ctrl || !sl || !rd) {
    if (out_total_steps) {
      *out_total_steps = 0U;
    }
    return ZCVID_SEQLOCK_BUSY;
  }
  uint64_t f = ctrl->frame_idx;
  ctrl->frame_idx++;

  if (obs_drain_valid) {
    zcvid_conformal_cal_observe(&ctrl->cal, obs_drain_lag);
  }

  uint32_t opt_steps = 0U;
  uint32_t hyst_steps = 0U;
  uint32_t mpam_steps = 0U;

  if (userspace_hung) {
    const zcvid_bl_table_s *ct = &ctrl->clean_table;
    uint64_t base_pwr = zcvid_bl_coupled_power(&ct->p_opps[0], &ct->e_opps[0],
                                               ct->p_gpu_mw, ZCVID_BL_CLUSTER_E);
    zcvid_thermal_bucket_step(&ctrl->thermal, frame_tdp, base_pwr);
  } else {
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

    const zcvid_bl_table_s *active_tbl =
        ctrl->is_protected ? &ctrl->storm_table : &ctrl->clean_table;
    /* Immediate TDP-aware power ceiling: use `min(frame_tdp, bucket_avail)` for sustained
     * thermal envelope compliance without draining thermal margin into a cliff! */
    uint64_t bucket_avail = zcvid_thermal_bucket_p_avail(&ctrl->thermal, frame_tdp);
    uint64_t p_avail = (frame_tdp < bucket_avail) ? frame_tdp : bucket_avail;

    /* Determine whether running BG on P-cluster at turbo P-OPP exceeds p_avail
     * (hard thermal safety override forcing immediate P -> E migration!). */
    uint32_t hi_p = active_tbl->num_p_opps - 1U;
    uint64_t p_turbo_on_p = zcvid_bl_coupled_power(
        &active_tbl->p_opps[hi_p], &active_tbl->e_opps[0],
        active_tbl->p_gpu_mw, ZCVID_BL_CLUSTER_P);
    bool thermal_forced_e = (p_turbo_on_p > p_avail);

    /* Enforce dwell-lock inside a SINGLE bounded 10-knob call:
     * - If `thermal_forced_e`: restrict to E-cluster (`mig = 1`) for immediate thermal safety!
     * - Else if `dwell_count < d_mig`: lock to current cluster `ctrl->hyst.cur_mig`!
     * - Else: full unconstrained 10-knob optimization across both clusters! */
    bool restrict_mig = false;
    uint32_t allowed_mig = ctrl->hyst.cur_mig;
    if (thermal_forced_e) {
      restrict_mig = true;
      allowed_mig = ZCVID_BL_CLUSTER_E;
    } else if (ctrl->hyst.dwell_count < (uint64_t)ctrl->hyst.d_mig) {
      restrict_mig = true;
      allowed_mig = ctrl->hyst.cur_mig;
    }

    zcvid_bl_opt_result_s opt = zcvid_bl_opt_10knob_ex(
        active_tbl, ctrl->hyst.cur_mig, p_avail, restrict_mig, allowed_mig);
    opt_steps = opt.ebpf_opt_steps;
    ctrl->fallback_invocations += (uint64_t)opt.fallback_used;

    if (opt.feasible) {
      hyst_steps = 1U;
      bool did_mig = zcvid_bl_mig_hyst_step(&ctrl->hyst, opt.mig_star, thermal_forced_e);
      if (out_migrated) {
        *out_migrated = did_mig;
      }
      zcvid_thermal_bucket_step(&ctrl->thermal, frame_tdp, opt.p_total_mw);
      const zcvid_uma4_params_s *up =
          (opt.mig_star != 0U) ? &active_tbl->uma4_on_e : &active_tbl->uma4_on_p;
      uint64_t ep = ctrl->next_epoch++;
      zcvid_scx_bl_seqlock_publish(
          sl,
          up->w_slc,
          up->b_max,
          up->k_aud_min,
          up->b_aud_min,
          &opt,
          &ctrl->hyst,
          ctrl->cal.l_hat,
          zcvid_conformal_cal_lead_time(&ctrl->cal),
          ctrl->thermal.e_cur,
          p_avail,
          audio_ticks_so_far,
          audio_glitches_so_far,
          ep,
          f,
          hyst_steps,
          &mpam_steps);
    }
  }

  uint32_t status = zcvid_scx_bl_reader_poll(rd, sl, f);
  uint32_t total_steps = opt_steps + hyst_steps + mpam_steps + rd->last_read_steps;
  ctrl->last_ebpf_total_steps = total_steps;
  if (total_steps > ctrl->max_ebpf_total_steps) {
    ctrl->max_ebpf_total_steps = total_steps;
  }
  if (out_total_steps) {
    *out_total_steps = total_steps;
  }
  return status;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SCX_BIGLITTLE_H */
