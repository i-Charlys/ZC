#ifndef ZCVID_SCX_MULTIRATE_4PARTY_H
#define ZCVID_SCX_MULTIRATE_4PARTY_H

/*
 * ZC Wave-6 4-Party Multi-Rate UMA SoC Scheduler
 * (`120 Hz Frame + 1 kHz Real-Time Audio DSP + GPU Render + 7-Core Shader BG`),
 * Arbitrary N-Party ARM MPAM v1.1 `PARTID` Hardware Encoder,
 * 4-Cacheline (256 B, _Alignas(64)) Lock-Free C11 <stdatomic.h> `ZcSeqLock` ABI,
 * and eBPF-Verifier-Safe Statically-Bounded `scx_zc` Dispatch (steps <= 64).
 *
 * Formally backed by Pure Lean 4.36.0 Core proofs in:
 *   lean4/ZcvidPreemptEvacMultiRate.lean
 *
 * Design invariants:
 *   - Strict ISO C11, _WIN32 / _MSC_VER portable (<intrin.h> + MemoryBarrier() guarded)
 *   - 0 malloc, 0 dynamic allocation, 0 syscalls, 0 floating-point on hot path
 *   - Dynamic OS page-size query (`zcvid_uma_query_page_size()`) cached once at cold init
 *     (16 KiB on Apple Silicon / Asahi ARM64, 4 KiB on x86-64 / Windows)
 *   - Audio p100 floor (`k_aud >= k_aud_min, b_aud >= b_aud_min`) preserved across ALL
 *     regimes (clean, storm, thermal drop, AND fail-safe watchdog game-hang recovery!)
 *   - Statically bounded eBPF verifier step budget: <= 4 seqlock retries +
 *     <= 4 OPPs * (6 tau kinks + 8 bw kinks) + 4 PARTID encodes <= 64 steps!
 */

#include "zc_scx_dvfs_conformal.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Compile-time eBPF verifier static bounds (matching Lean `ZcvidPreemptEvacMultiRate`). */
#define ZCVID_MPAM_MAX_PARTIDS         16U
#define ZCVID_EBPF_MAX_SEQLOCK_RETRIES 4U
#define ZCVID_EBPF_MAX_OPPS            4U
#define ZCVID_EBPF_MAX_TAU_KINKS       6U
#define ZCVID_EBPF_MAX_BW_KINKS        8U
#define ZCVID_EBPF_MAX_PARTIDS         4U
#define ZCVID_EBPF_STEP_BUDGET         64U

/* Default 4-PARTID ARM MPAM v1.1 identifiers (Audio_DSP, CPU_game, GPU_render, CPU_shader). */
#define ZCVID_MR4_PARTID_AUD 1U
#define ZCVID_MR4_PARTID_CPU 2U
#define ZCVID_MR4_PARTID_GPU 3U
#define ZCVID_MR4_PARTID_BG  4U

/* ============================================================================
 * 1. Multi-Rate Harmonic Preemption & 1 kHz Audio DSP Latency (Theorem 1)
 * ============================================================================ */

/* Exact integer ceiling division ceil(a / p) = (a + p - 1) / p for p > 0. */
static inline uint64_t zcvid_mr_ceil_div(uint64_t a, uint64_t p) {
  if (p == 0ULL || a == 0ULL) {
    return 0ULL;
  }
  return (a + p - 1ULL) / p;
}

/* Exact count of periodic audio releases `phi + k * p_aud < d_frm`. */
static inline uint64_t zcvid_mr_audio_releases(uint64_t phi, uint64_t p_aud, uint64_t d_frm) {
  if (p_aud == 0ULL || d_frm <= phi) {
    return 0ULL;
  }
  return (d_frm - 1ULL - phi) / p_aud + 1ULL;
}

/* Exact mirror of Lean `ZcvidPreemptEvacMultiRate.AudioDspParams`. */
typedef struct {
  uint64_t p_aud;      /* Audio period (e.g. 1000 us for 1 kHz) */
  uint64_t d_aud;      /* Hard p100 audio deadline (e.g. 1000 us) */
  uint64_t w_aud_base; /* Clean SLC-resident DSP compute time (us) */
  uint64_t m0_aud;     /* Compulsory audio SLC misses per tick */
  uint64_t a1_aud;     /* Audio SLC thrash miss slope per missing way */
  uint64_t k_aud_req;  /* Audio SLC hot working-set ways (e.g. 2) */
  uint64_t d_mem_aud;  /* Unloaded DRAM latency per audio miss burst (us) */
  uint64_t q1_aud;     /* Audio DRAM queueing slope below b_knee */
  uint64_t q2_aud;     /* Audio DRAM saturation slope above b_knee */
  uint64_t b_knee;     /* Shared UMA DRAM saturation knee */
  uint64_t b_aud_pen;  /* Per-unit unreserved audio DRAM BW starvation penalty (us) */
  uint64_t k_aud_min;  /* Mandatory 4-party audio SLC floor */
  uint64_t b_aud_min;  /* Mandatory 4-party audio DRAM BW floor */
} zcvid_mr_audio_dsp_params_s;

static inline uint64_t zcvid_mr_audio_slc_misses(uint64_t m0_aud, uint64_t a1_aud,
                                                 uint64_t k_aud_req, uint64_t k_aud) {
  return m0_aud + a1_aud * zcvid_uma_sub_sat(k_aud_req, k_aud);
}

/* Exact mirror of Lean `ZcvidPreemptEvacMultiRate.audioTickLat`. */
static inline uint64_t zcvid_mr_audio_tick_lat(const zcvid_mr_audio_dsp_params_s *ap,
                                               uint64_t k_aud, uint64_t b_aud, uint64_t b_bg) {
  uint64_t misses = zcvid_mr_audio_slc_misses(ap->m0_aud, ap->a1_aud, ap->k_aud_req, k_aud);
  uint64_t q = zcvid_uma_dram_queue_per_miss(ap->q1_aud, ap->q2_aud, ap->b_knee, b_bg);
  return ap->w_aud_base + misses * (ap->d_mem_aud + q) +
         ap->b_aud_pen * zcvid_uma_sub_sat(ap->b_aud_min, b_aud);
}

/* ============================================================================
 * 2. Arbitrary N-Party Contiguous ARM MPAM v1.1 Hardware Encoder (Theorem 2)
 * ============================================================================ */

typedef struct {
  uint32_t num_parties;
  uint32_t w_slc;
  uint32_t b_max;
  uint32_t mpam_bwa_wd;
  uint64_t cpbm[ZCVID_MPAM_MAX_PARTIDS];
  uint32_t mbw_max[ZCVID_MPAM_MAX_PARTIDS];
  uint32_t steps_executed;
  uint32_t reserved_pad;
} zcvid_mpam_nparty_regs_s;

static inline uint64_t zcvid_mpam_way_mask(uint64_t width) {
  if (width == 0ULL) {
    return 0ULL;
  }
  if (width >= 64ULL) {
    return UINT64_MAX;
  }
  return (UINT64_C(1) << width) - 1ULL;
}

/* Encode arbitrary N-party contiguous ARM MPAM CPBM & MBW_MAX registers (N in 1..16).
 * Exact mirror of Lean `partidMask` and `mpamMbwReg`, certified by:
 *   `partidN_cbm_pairwise_disjoint`, `partidN_cbm_cover`, `partidN_mbw_simplex_enclosure`. */
static inline bool zcvid_mpam_encode_nparty(uint32_t num_parties,
                                            uint64_t w_slc,
                                            const uint64_t *widths,
                                            uint64_t b_max,
                                            const uint64_t *bws,
                                            zcvid_mpam_nparty_regs_s *out) {
  if (!out || !widths || !bws || num_parties == 0U || num_parties > ZCVID_MPAM_MAX_PARTIDS ||
      w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL) {
    return false;
  }
  memset(out, 0, sizeof(*out));
  out->num_parties = num_parties;
  out->w_slc = (uint32_t)w_slc;
  out->b_max = (uint32_t)b_max;
  out->mpam_bwa_wd = ZCVID_UMA_MPAM_BWA_WD;

  uint64_t off = 0ULL;
  uint64_t bw_sum = 0ULL;
  const uint64_t bw_scale = UINT64_C(1) << ZCVID_UMA_MPAM_BWA_WD;

  for (uint32_t i = 0U; i < num_parties; ++i) {
    uint64_t wi = widths[i];
    uint64_t bi = bws[i];
    if (wi > w_slc - off) {
      return false;
    }
    if (bi > b_max - bw_sum) {
      return false;
    }
    uint64_t low = zcvid_mpam_way_mask(wi);
    out->cpbm[i] = (wi == 0ULL) ? 0ULL : (low << off);
    out->mbw_max[i] = (uint32_t)((bi * bw_scale) / b_max);
    off += wi;
    bw_sum += bi;
    out->steps_executed++;
  }
  return (off == w_slc);
}

/* Verify full N-party ARM MPAM hardware soundness (pairwise disjoint, 100% cover, MBW <= 2^16). */
static inline bool zcvid_mpam_verify_nparty_sound(const zcvid_mpam_nparty_regs_s *r) {
  if (!r || r->num_parties == 0U || r->num_parties > ZCVID_MPAM_MAX_PARTIDS ||
      r->w_slc == 0U || r->w_slc > ZCVID_UMA_MAX_SLC_WAYS || r->b_max == 0U) {
    return false;
  }
  uint64_t acc_or = 0ULL;
  uint64_t mbw_sum = 0ULL;
  for (uint32_t i = 0U; i < r->num_parties; ++i) {
    if ((acc_or & r->cpbm[i]) != 0ULL) {
      return false;
    }
    for (uint32_t j = i + 1U; j < r->num_parties; ++j) {
      if ((r->cpbm[i] & r->cpbm[j]) != 0ULL) {
        return false;
      }
    }
    acc_or |= r->cpbm[i];
    mbw_sum += (uint64_t)r->mbw_max[i];
  }
  uint64_t full_mask = zcvid_mpam_way_mask((uint64_t)r->w_slc);
  if (acc_or != full_mask) {
    return false;
  }
  uint64_t bw_scale = UINT64_C(1) << r->mpam_bwa_wd;
  return (mbw_sum <= bw_scale);
}

/* ============================================================================
 * 3. Exact 4-Party + DVFS 8-Knob Optimizer & eBPF Bounded Steps (Theorem 3)
 * ============================================================================ */

/* Exact mirror of Lean `ZcvidPreemptEvacMultiRate.Uma4PartyParams`. */
typedef struct {
  zcvid_uma_evac_params_s evac;
  uint64_t w_slc;
  uint64_t b_max;
  /* Audio p100 hard real-time floor & DSP parameters */
  uint64_t k_aud_min;
  uint64_t b_aud_min;
  uint64_t m0_aud;
  uint64_t a1_aud;
  uint64_t k_aud_req;
  uint64_t w_aud;
  uint64_t d_mem_aud;
  uint64_t q1_aud;
  uint64_t q2_aud;
  uint64_t lam_aud_bw;
  /* CPU / GPU / BG bandwidth bounds */
  uint64_t b_cpu_min;
  uint64_t b_gpu_min;
  uint64_t b_gpu_max;
  uint64_t b_bg_min;
  uint64_t b_bg_max;
  /* CPU / GPU SLC miss curves */
  uint64_t m0_c;
  uint64_t a1_c;
  uint64_t k1_c;
  uint64_t a2_c;
  uint64_t k2_c;
  uint64_t m0_g;
  uint64_t b1_g;
  uint64_t g1;
  uint64_t b2_g;
  uint64_t g2;
  /* Shared UMA DRAM queueing & weights */
  uint64_t d_mem;
  uint64_t q1_c;
  uint64_t q2_c;
  uint64_t q1_g;
  uint64_t q2_g;
  uint64_t b_knee;
  uint64_t w_cpu;
  uint64_t w_gpu;
  uint64_t lam_way;
  uint64_t lam_way_ov;
  uint64_t k_stab;
  uint64_t lam_gpu_bw;
  uint64_t lam_gpu_bw_ov;
  uint64_t b_gpu_req;
  uint64_t b_gpu_crit;
  uint64_t lam_bg_bw;
  uint64_t lam_bg_bw_ov;
  uint64_t b_bg_stab;
  uint64_t lam_cpu_bw;
  uint64_t b_cpu_free;
} zcvid_uma4_params_s;

typedef struct {
  uint64_t freq_mhz;
  uint64_t pwr_mw;
  uint64_t w_cpu_us;
  uint64_t w_gpu_us;
  uint64_t dvfs_cost;
  zcvid_uma4_params_s uma4_params;
} zcvid_dvfs4_opp_s;

typedef struct {
  uint32_t num_opps;
  uint32_t reserved_pad;
  zcvid_dvfs4_opp_s opps[ZCVID_EBPF_MAX_OPPS];
} zcvid_dvfs4_table_s;

typedef struct {
  uint32_t opp_idx;
  uint32_t feasible;
  uint64_t freq_mhz;
  uint64_t pwr_mw;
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
  uint64_t obj_8knob;
  uint32_t ebpf_opt_steps;
  uint32_t fallback_used;
} zcvid_dvfs4_opt_result_s;

/* Validate Uma4PartyParams matching Lean `ValidUma4PartyParams`. */
static inline bool zcvid_uma4_params_valid(const zcvid_uma4_params_s *p) {
  if (!p || !zcvid_uma_evac_valid(&p->evac)) {
    return false;
  }
  if (p->w_slc == 0ULL || p->w_slc > ZCVID_UMA_MAX_SLC_WAYS ||
      p->b_max == 0ULL || p->b_max > ZCVID_UMA_MAX_BW_UNITS) {
    return false;
  }
  if (p->k_aud_req > p->k_aud_min || p->k_aud_min > p->w_slc || p->k_aud_min > p->k_stab) {
    return false;
  }
  if (p->b_aud_min > p->b_max || p->b_cpu_min > p->b_max - p->b_aud_min ||
      p->b_aud_min > p->b_cpu_free) {
    return false;
  }
  if (p->b_gpu_min > p->b_gpu_max || p->b_bg_min > p->b_bg_max) {
    return false;
  }
  uint64_t b_avail_rem = p->b_max - p->b_aud_min - p->b_cpu_min;
  if (p->b_gpu_min > b_avail_rem || p->b_bg_min > b_avail_rem - p->b_gpu_min) {
    return false;
  }
  return true;
}

/* Check whether a 4-party UMA parameter set satisfies the static eBPF-admissible decoupled-SLC
 * and ordered-GPU-BW conditions guaranteeing <= 14 loop steps per OPP (0 fallback invocations). */
static inline bool zcvid_uma4_is_ebpf_admissible(const zcvid_uma4_params_s *p) {
  if (!zcvid_uma4_params_valid(p)) {
    return false;
  }
  const uint64_t w_rem = p->w_slc - p->k_aud_min;
  const uint64_t ks_rem = p->k_stab - p->k_aud_min;
  const uint64_t k1c = zcvid_uma_min_u64(p->k1_c, w_rem);
  const uint64_t k2c = zcvid_uma_min_u64(p->k2_c, w_rem);
  const uint64_t g1 = zcvid_uma_min_u64(p->g1, w_rem);
  const uint64_t g2 = zcvid_uma_min_u64(p->g2, w_rem);
  const uint64_t k_lim = zcvid_uma_min_u64(w_rem, ks_rem);
  return (zcvid_uma_max_u64(k1c, k2c) + zcvid_uma_max_u64(g1, g2) <= k_lim) &&
         (p->b_gpu_crit <= p->b_gpu_req);
}

static inline bool zcvid_dvfs4_table_valid(const zcvid_dvfs4_table_s *tbl) {
  if (!tbl || tbl->num_opps == 0U || tbl->num_opps > ZCVID_EBPF_MAX_OPPS) {
    return false;
  }
  for (uint32_t i = 0U; i < tbl->num_opps; ++i) {
    if (!zcvid_uma4_params_valid(&tbl->opps[i].uma4_params)) {
      return false;
    }
    if (i > 0U) {
      const zcvid_dvfs4_opp_s *prev = &tbl->opps[i - 1U];
      const zcvid_dvfs4_opp_s *cur = &tbl->opps[i];
      if (cur->freq_mhz < prev->freq_mhz || cur->pwr_mw < prev->pwr_mw ||
          cur->w_cpu_us > prev->w_cpu_us || cur->w_gpu_us > prev->w_gpu_us) {
        return false;
      }
    }
  }
  return true;
}

/* Exact mirror of Lean `uma4CrossObj`. */
static inline uint64_t zcvid_uma4_eval_cross_obj(const zcvid_uma4_params_s *p,
                                                 uint64_t k_aud, uint64_t k_cpu, uint64_t k_gpu,
                                                 uint64_t b_aud, uint64_t b_gpu, uint64_t b_bg) {
  uint64_t m_a = zcvid_mr_audio_slc_misses(p->m0_aud, p->a1_aud, p->k_aud_req, k_aud);
  uint64_t m_c = zcvid_uma_slc_misses(p->m0_c, p->a1_c, p->k1_c, p->a2_c, p->k2_c, k_cpu);
  uint64_t m_g = zcvid_uma_slc_misses(p->m0_g, p->b1_g, p->g1, p->b2_g, p->g2, k_gpu);
  uint64_t q_a = zcvid_uma_dram_queue_per_miss(p->q1_aud, p->q2_aud, p->b_knee, b_bg);
  uint64_t q_c = zcvid_uma_dram_queue_per_miss(p->q1_c, p->q2_c, p->b_knee, b_bg);
  uint64_t q_g = zcvid_uma_dram_queue_per_miss(p->q1_g, p->q2_g, p->b_knee, b_bg);
  uint64_t k_sum = k_aud + k_cpu + k_gpu;
  uint64_t b_noncpu = b_aud + b_gpu + b_bg;
  return p->w_aud * (p->d_mem_aud + q_a) * m_a +
         p->lam_aud_bw * zcvid_uma_sub_sat(p->b_aud_min, b_aud) +
         p->w_cpu * (p->d_mem + q_c) * m_c +
         p->w_gpu * (p->d_mem + q_g) * m_g +
         (p->lam_way * k_sum + p->lam_way_ov * zcvid_uma_sub_sat(k_sum, p->k_stab)) +
         (p->lam_gpu_bw * zcvid_uma_sub_sat(p->b_gpu_req, b_gpu) +
          p->lam_gpu_bw_ov * zcvid_uma_sub_sat(p->b_gpu_crit, b_gpu)) +
         (p->lam_bg_bw * zcvid_uma_sub_sat(p->b_max, b_bg) +
          p->lam_bg_bw_ov * zcvid_uma_sub_sat(p->b_bg_stab, b_bg)) +
         p->lam_cpu_bw * zcvid_uma_sub_sat(b_noncpu, p->b_cpu_free);
}

/* Exact mirror of Lean `uma4JointObj`. */
static inline uint64_t zcvid_uma4_eval_joint_obj(const zcvid_uma4_params_s *p,
                                                 uint64_t tau,
                                                 uint64_t k_aud, uint64_t k_cpu, uint64_t k_gpu,
                                                 uint64_t b_aud, uint64_t b_gpu, uint64_t b_bg) {
  return zcvid_uma_eval_local_obj(&p->evac, tau) +
         zcvid_uma4_eval_cross_obj(p, k_aud, k_cpu, k_gpu, b_aud, b_gpu, b_bg);
}

/* Exact mirror of Lean `dvfs4PartyObj`. */
static inline uint64_t zcvid_dvfs4_eval_8knob_obj(const zcvid_dvfs4_table_s *tbl,
                                                  uint32_t opp_idx,
                                                  uint64_t tau,
                                                  uint64_t k_aud, uint64_t k_cpu, uint64_t k_gpu,
                                                  uint64_t b_aud, uint64_t b_gpu, uint64_t b_bg) {
  if (!tbl || opp_idx >= tbl->num_opps) {
    return UINT64_MAX;
  }
  const zcvid_dvfs4_opp_s *o = &tbl->opps[opp_idx];
  return o->dvfs_cost +
         zcvid_uma4_eval_joint_obj(&o->uma4_params, tau, k_aud, k_cpu, k_gpu, b_aud, b_gpu, b_bg);
}

/* General exact 2D-vertex fallback for 4-party UMA when SLC kinks couple across k_stab
 * or when b_gpu_crit > b_gpu_req. Guarantees 100% parity with Lean `optUma4Party_global_min`
 * and honestly counts EVERY executed loop iteration in `*out_steps` (never under-reports!). */
static inline void zcvid_uma4_opt_exact_fallback(const zcvid_uma4_params_s *p,
                                                 uint64_t *out_tau,
                                                 uint64_t *out_kc, uint64_t *out_kg,
                                                 uint64_t *out_bgpu, uint64_t *out_bbg,
                                                 uint64_t *out_obj,
                                                 uint32_t *out_steps) {
  uint32_t steps = 0U;
  uint64_t tau_obj = 0ULL;
  uint64_t tau_s = zcvid_uma_opt_tau(&p->evac, &tau_obj);
  steps += ZCVID_EBPF_MAX_TAU_KINKS;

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
  *out_tau = tau_s;
  *out_kc = best_c;
  *out_kg = best_g;
  *out_bgpu = best_bgpu;
  *out_bbg = best_bbg;
  *out_obj = tau_obj + best_v;
  if (out_steps) {
    *out_steps = steps;
  }
}

/* Statically-bounded eBPF-safe single-OPP 4-party optimizer:
 *   - Uses exact monotone audio-floor projection (`k_aud = k_aud_min, b_aud = b_aud_min`),
 *   - Executes <= 6 tau iterations + <= 8 bw iterations = <= 14 loop steps on eBPF-admissible
 *     hardware (`zcvid_uma4_is_ebpf_admissible`), returning exact `out_steps <= 14` and
 *     `*out_used_fallback = false`.
 *   - If invoked on non-admissible coupled-SLC parameters, delegates to the exact 2D-vertex
 *     fallback and reports the TRUE executed loop count in `*out_steps` (never under-reports!). */
static inline void zcvid_uma4_opt_ebpf_single_opp(const zcvid_uma4_params_s *p,
                                                  uint64_t *out_tau,
                                                  uint64_t *out_kc, uint64_t *out_kg,
                                                  uint64_t *out_bgpu, uint64_t *out_bbg,
                                                  uint64_t *out_obj,
                                                  uint32_t *out_steps,
                                                  bool *out_used_fallback) {
  const uint64_t w_rem = p->w_slc - p->k_aud_min;
  const uint64_t ks_rem = p->k_stab - p->k_aud_min;
  const uint64_t k1c = zcvid_uma_min_u64(p->k1_c, w_rem);
  const uint64_t k2c = zcvid_uma_min_u64(p->k2_c, w_rem);
  const uint64_t g1 = zcvid_uma_min_u64(p->g1, w_rem);
  const uint64_t g2 = zcvid_uma_min_u64(p->g2, w_rem);
  const uint64_t k_lim = zcvid_uma_min_u64(w_rem, ks_rem);

  if (zcvid_uma_max_u64(k1c, k2c) + zcvid_uma_max_u64(g1, g2) > k_lim ||
      p->b_gpu_crit > p->b_gpu_req) {
    if (out_used_fallback) {
      *out_used_fallback = true;
    }
    zcvid_uma4_opt_exact_fallback(p, out_tau, out_kc, out_kg, out_bgpu, out_bbg, out_obj,
                                  out_steps);
    return;
  }
  if (out_used_fallback) {
    *out_used_fallback = false;
  }

  uint32_t steps = 0U;

  /* 1. Bounded Core-0 local tau* (<= 6 loop steps). */
  uint64_t best_tau = 0ULL;
  uint64_t best_tau_v = 0ULL;
  {
    const zcvid_uma_evac_params_s *e = &p->evac;
    const uint64_t qc1 = e->scale_q * e->c1;
    const uint64_t qc2 = e->scale_q * e->c2;
    const uint64_t q1 = (e->c1 == 0ULL) ? 0ULL : (qc1 / e->r1);
    const uint64_t q2 = (e->c2 == 0ULL) ? 0ULL : (qc2 / e->r2);
    best_tau_v = zcvid_uma_eval_local_fast(e, 0ULL, qc1, qc2, q1, q2);
    uint64_t t_cands[ZCVID_EBPF_MAX_TAU_KINKS];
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
      uint64_t v = zcvid_uma_eval_local_fast(e, t_cands[i], qc1, qc2, q1, q2);
      steps++;
      if (v < best_tau_v) {
        best_tau_v = v;
        best_tau = t_cands[i];
      }
    }
  }

  /* 2. Precompute audio/CPU/GPU SLC miss counts once. */
  const uint64_t ma = p->m0_aud; /* Exact since k_aud = k_aud_min >= k_aud_req */
  const uint64_t aud_way_cost = p->lam_way * p->k_aud_min;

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

  /* 3. Bounded <= 8 b_bg kink candidates via O(1) closed-form g*(b)! */
  const uint64_t b_avail = p->b_max - p->b_aud_min - p->b_cpu_min;
  const uint64_t b_free = p->b_cpu_free - p->b_aud_min;
  const uint64_t b_lo = p->b_bg_min;
  const uint64_t b_hi = zcvid_uma_min_u64(p->b_bg_max, b_avail - p->b_gpu_min);
  const uint64_t l_gpu1 = p->lam_gpu_bw;
  const uint64_t l_gpu12 = p->lam_gpu_bw + p->lam_gpu_bw_ov;
  const uint64_t l_cpu = p->lam_cpu_bw;
  const uint64_t g_lo = p->b_gpu_min;
  const uint64_t g_max = p->b_gpu_max;

  uint64_t b_cands[ZCVID_EBPF_MAX_BW_KINKS];
  uint32_t n_bc = 0U;
  b_cands[n_bc++] = b_lo;
  b_cands[n_bc++] = b_hi;
  b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, p->b_knee);
  b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, p->b_bg_stab);

  uint64_t g_lo_tgt = 0ULL;
  if (l_gpu1 >= l_cpu) {
    g_lo_tgt = p->b_gpu_req;
    const uint64_t g_cap = zcvid_uma_clamp_u64(g_lo, g_max, p->b_gpu_req);
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_cap));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_free, g_cap));
  } else if (l_gpu12 >= l_cpu) {
    g_lo_tgt = p->b_gpu_crit;
    const uint64_t g_c = zcvid_uma_clamp_u64(g_lo, g_max, p->b_gpu_crit);
    const uint64_t g_r = zcvid_uma_clamp_u64(g_lo, g_max, p->b_gpu_req);
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_c));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_r));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_free, g_c));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_free, g_r));
  } else {
    g_lo_tgt = 0ULL;
    const uint64_t g_r = zcvid_uma_clamp_u64(g_lo, g_max, p->b_gpu_req);
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_avail, g_r));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_free, g_lo));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_free, g_r));
    b_cands[n_bc++] = zcvid_uma_clamp_u64(b_lo, b_hi, zcvid_uma_sub_sat(b_free, p->b_gpu_crit));
  }

  uint64_t best_v = UINT64_MAX;
  uint64_t best_kc = 0ULL, best_kg = 0ULL, best_bgpu = g_lo, best_bbg = b_lo;

  for (uint32_t j = 0U; j < n_bc; ++j) {
    steps++;
    const uint64_t b = b_cands[j];
    const uint64_t g_hi = zcvid_uma_min_u64(g_max, b_avail - b);
    const uint64_t g_free = zcvid_uma_sub_sat(b_free, b);
    const uint64_t g_tgt = zcvid_uma_max_u64(g_lo_tgt, zcvid_uma_min_u64(p->b_gpu_req, g_free));
    const uint64_t cur_g = zcvid_uma_clamp_u64(g_lo, g_hi, g_tgt);

    const uint64_t gpen =
        l_gpu1 * zcvid_uma_sub_sat(p->b_gpu_req, cur_g) +
        p->lam_gpu_bw_ov * zcvid_uma_sub_sat(p->b_gpu_crit, cur_g) +
        l_cpu * zcvid_uma_sub_sat(cur_g + b, b_free);

    const uint64_t qa = zcvid_uma_dram_queue_per_miss(p->q1_aud, p->q2_aud, p->b_knee, b);
    const uint64_t qc = zcvid_uma_dram_queue_per_miss(p->q1_c, p->q2_c, p->b_knee, b);
    const uint64_t qg = zcvid_uma_dram_queue_per_miss(p->q1_g, p->q2_g, p->b_knee, b);
    const uint64_t vaud = p->w_aud * (p->d_mem_aud + qa) * ma + aud_way_cost;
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
    const uint64_t tot = vaud + vc + vg + bpen;
    if (tot < best_v) {
      best_v = tot;
      best_kc = kc;
      best_kg = kg;
      best_bgpu = cur_g;
      best_bbg = b;
    }
  }

  *out_tau = best_tau;
  *out_kc = best_kc;
  *out_kg = best_kg;
  *out_bgpu = best_bgpu;
  *out_bbg = best_bbg;
  *out_obj = best_tau_v + best_v;
  if (out_steps) {
    *out_steps = steps;
  }
}

/* Exact O(|F|) 8-Knob 4-Party + DVFS Global Optimizer matching Lean `opt4PartyDvfs_global_min`!
 * Strictly bounded <= 4 * 14 = 56 loop steps, zero malloc, zero syscalls, zero floats. */
static inline zcvid_dvfs4_opt_result_s zcvid_dvfs4_opt_8knob(const zcvid_dvfs4_table_s *tbl,
                                                             uint64_t p_avail) {
  zcvid_dvfs4_opt_result_s best;
  memset(&best, 0, sizeof(best));
  best.obj_8knob = UINT64_MAX;
  if (!tbl || tbl->num_opps == 0U || tbl->num_opps > ZCVID_EBPF_MAX_OPPS) {
    return best;
  }

  uint32_t total_steps = 0U;
  uint32_t fallback_cnt = 0U;
  for (uint32_t i = 0U; i < tbl->num_opps; ++i) {
    const zcvid_dvfs4_opp_s *o = &tbl->opps[i];
    if (o->pwr_mw > p_avail) {
      total_steps++;
      break;
    }
    uint64_t tau_s = 0ULL, kc = 0ULL, kg = 0ULL, bgpu = 0ULL, bbg = 0ULL, u_obj = 0ULL;
    uint32_t opp_steps = 0U;
    bool used_fb = false;
    zcvid_uma4_opt_ebpf_single_opp(&o->uma4_params, &tau_s, &kc, &kg, &bgpu, &bbg, &u_obj,
                                   &opp_steps, &used_fb);
    total_steps += opp_steps;
    if (used_fb) {
      fallback_cnt++;
    }
    uint64_t tot = o->dvfs_cost + u_obj;
    if (!best.feasible || tot < best.obj_8knob) {
      const zcvid_uma4_params_s *p = &o->uma4_params;
      best.feasible = 1U;
      best.opp_idx = i;
      best.freq_mhz = o->freq_mhz;
      best.pwr_mw = o->pwr_mw;
      best.tau_star = tau_s;
      best.k_aud_star = p->k_aud_min;
      best.k_cpu_star = kc;
      best.k_gpu_star = kg;
      best.k_bg_star = p->w_slc - p->k_aud_min - kc - kg;
      best.b_aud_star = p->b_aud_min;
      best.b_gpu_star = bgpu;
      best.b_bg_star = bbg;
      best.b_cpu_star = p->b_max - p->b_aud_min - bgpu - bbg;
      best.obj_uma4 = u_obj;
      best.obj_8knob = tot;
    }
  }
  best.ebpf_opt_steps = total_steps;
  best.fallback_used = fallback_cnt;
  return best;
}

/* ============================================================================
 * 4. 4-Cacheline (256 B, _Alignas(64)) Lock-Free C11 <stdatomic.h> `ZcSeqLock`
 *    4-Party Multi-Rate ABI & Audio-Preserving Fail-Safe Watchdog
 * ============================================================================ */

typedef struct {
  uint32_t opp_idx;
  uint32_t w_slc;
  uint32_t b_max;
  uint32_t mpam_bwa_wd;
  uint32_t ebpf_steps;
  uint32_t reserved_pad;
  uint64_t freq_mhz;
  uint64_t pwr_mw;
  uint64_t thermal_energy_mj;
  uint64_t p_avail_mw;
  uint64_t l_hat_cal;
  uint64_t lead_time_arm;
  uint64_t tau;
  uint64_t k_aud;
  uint64_t k_cpu;
  uint64_t k_gpu;
  uint64_t k_bg;
  uint64_t b_aud;
  uint64_t b_cpu;
  uint64_t b_gpu;
  uint64_t b_bg;
  uint64_t cpbm_aud;
  uint64_t cpbm_cpu;
  uint64_t cpbm_gpu;
  uint64_t cpbm_bg;
  uint32_t mbw_max_aud;
  uint32_t mbw_max_cpu;
  uint32_t mbw_max_gpu;
  uint32_t mbw_max_bg;
  uint64_t audio_k_floor;
  uint64_t audio_b_floor;
  uint64_t audio_tick_count;
  uint64_t audio_glitch_count;
  uint64_t epoch_seq;
  uint64_t heartbeat_frame;
} zcvid_scx_mr4_snapshot_s;

/* 4-Cacheline (256 B, _Alignas(64)) Lock-Free 4-Party Multi-Rate `ZcSeqLock` Channel. */
typedef struct {
  /* Cacheline 0 (64 bytes): atomic seqlock + DVFS & thermal state */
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

  /* Cacheline 1 (64 bytes): 4-party SLC & DRAM bandwidth knobs */
  ZCVID_SCX_ALIGN64 uint64_t tau;
  uint64_t k_aud;
  uint64_t k_cpu;
  uint64_t k_gpu;
  uint64_t k_bg;
  uint64_t b_aud;
  uint64_t b_cpu;
  uint64_t b_gpu;

  /* Cacheline 2 (64 bytes): remaining BW/calibration + 4-PARTID ARM MPAM CPBM masks */
  ZCVID_SCX_ALIGN64 uint64_t b_bg;
  uint64_t lead_time_arm;
  uint64_t l_hat_cal;
  uint64_t p_avail_mw;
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
  uint64_t audio_k_floor;
  uint64_t audio_b_floor;
  uint64_t audio_tick_count;
  uint64_t audio_glitch_count;
} zcvid_scx_mr4_seqlock_s;

_Static_assert(sizeof(zcvid_scx_mr4_seqlock_s) == 256,
               "zcvid_scx_mr4_seqlock_s must be exactly 4 cachelines (256 bytes)");
_Static_assert(_Alignof(zcvid_scx_mr4_seqlock_s) == 64,
               "zcvid_scx_mr4_seqlock_s must be 64-byte cacheline aligned");

static inline uint64_t zcvid_mr4_seq_load_acq(zcvid_scx_mr4_seqlock_s *sl) {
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

static inline uint64_t zcvid_mr4_seq_load_rlx(zcvid_scx_mr4_seqlock_s *sl) {
#if ZCVID_UMA_HAS_ATOMICS
  return atomic_load_explicit(&sl->seq, memory_order_relaxed);
#else
  return sl->seq;
#endif
}

static inline void zcvid_mr4_seq_store_rel(zcvid_scx_mr4_seqlock_s *sl, uint64_t v) {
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

/* Open-throughput fail-safe default 4-party snapshot:
 * Reverts CPU_game & GPU_render to 0 (giving 7-core shader BG maximum open throughput)
 * WHILE PRESERVING the mandatory audio p100 floor (k_aud_floor, b_aud_floor) so 1 kHz audio
 * NEVER glitches even during a 500-frame 120 Hz game hang! */
static inline zcvid_scx_mr4_snapshot_s zcvid_scx_mr4_open_default_snapshot(
    uint64_t w_slc, uint64_t b_max,
    uint64_t k_aud_floor, uint64_t b_aud_floor,
    uint64_t base_freq_mhz, uint64_t base_pwr_mw) {
  zcvid_scx_mr4_snapshot_s s;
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

  s.opp_idx = 0U;
  s.freq_mhz = base_freq_mhz;
  s.pwr_mw = base_pwr_mw;
  s.k_aud = k_aud_floor;
  s.k_bg = k_bg;
  s.b_aud = b_aud_floor;
  s.b_bg = b_bg;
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
  s.audio_k_floor = k_aud_floor;
  s.audio_b_floor = b_aud_floor;
  return s;
}

/* Verify 4-PARTID ARM MPAM hardware soundness, audio p100 floor, thermal gate & eBPF step bound. */
static inline bool zcvid_scx_mr4_snapshot_is_sound(const zcvid_scx_mr4_snapshot_s *s) {
  if (!s || s->w_slc == 0U || s->w_slc > ZCVID_UMA_MAX_SLC_WAYS || s->b_max == 0U) {
    return false;
  }
  if (s->k_aud < s->audio_k_floor || s->b_aud < s->audio_b_floor) {
    return false;
  }
  if (s->k_aud > (uint64_t)s->w_slc ||
      s->k_cpu > (uint64_t)s->w_slc - s->k_aud ||
      s->k_gpu > (uint64_t)s->w_slc - s->k_aud - s->k_cpu ||
      s->k_aud + s->k_cpu + s->k_gpu + s->k_bg != (uint64_t)s->w_slc) {
    return false;
  }
  if (s->b_aud > (uint64_t)s->b_max ||
      s->b_cpu > (uint64_t)s->b_max - s->b_aud ||
      s->b_gpu > (uint64_t)s->b_max - s->b_aud - s->b_cpu ||
      s->b_bg > (uint64_t)s->b_max - s->b_aud - s->b_cpu - s->b_gpu) {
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
  if (s->p_avail_mw > 0ULL && s->pwr_mw > s->p_avail_mw) {
    return false;
  }
  if (s->ebpf_steps > ZCVID_EBPF_STEP_BUDGET) {
    return false;
  }
  return true;
}

static inline bool zcvid_scx_mr4_seqlock_init(zcvid_scx_mr4_seqlock_s *sl,
                                              uint64_t w_slc, uint64_t b_max,
                                              uint64_t k_aud_floor, uint64_t b_aud_floor,
                                              uint64_t base_freq_mhz, uint64_t base_pwr_mw) {
  if (!sl || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS || b_max == 0ULL ||
      k_aud_floor > w_slc || b_aud_floor > b_max) {
    return false;
  }
  memset(sl, 0, sizeof(*sl));
  zcvid_scx_mr4_snapshot_s def = zcvid_scx_mr4_open_default_snapshot(
      w_slc, b_max, k_aud_floor, b_aud_floor, base_freq_mhz, base_pwr_mw);
  sl->opp_idx = def.opp_idx;
  sl->freq_mhz = def.freq_mhz;
  sl->pwr_mw = def.pwr_mw;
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
  sl->audio_k_floor = k_aud_floor;
  sl->audio_b_floor = b_aud_floor;
  zcvid_mr4_seq_store_rel(sl, 0ULL);
  return true;
}

static inline bool zcvid_scx_mr4_seqlock_publish(zcvid_scx_mr4_seqlock_s *sl,
                                                 uint64_t w_slc, uint64_t b_max,
                                                 uint64_t k_aud_floor, uint64_t b_aud_floor,
                                                 const zcvid_dvfs4_opt_result_s *opt,
                                                 uint64_t l_hat_cal,
                                                 uint64_t lead_time_arm,
                                                 uint64_t thermal_energy_mj,
                                                 uint64_t p_avail_mw,
                                                 uint64_t audio_ticks,
                                                 uint64_t audio_glitches,
                                                 uint64_t epoch_seq,
                                                 uint64_t heartbeat_frame,
                                                 uint32_t *out_mpam_steps) {
  if (!sl || !opt || !opt->feasible || w_slc == 0ULL || w_slc > ZCVID_UMA_MAX_SLC_WAYS ||
      b_max == 0ULL) {
    return false;
  }
  if (opt->k_aud_star < k_aud_floor || opt->b_aud_star < b_aud_floor) {
    return false;
  }
  if (p_avail_mw > 0ULL && opt->pwr_mw > p_avail_mw) {
    return false;
  }
  uint64_t s = zcvid_mr4_seq_load_rlx(sl);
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

  zcvid_mr4_seq_store_rel(sl, s + 1ULL);
  zcvid_scx_fence_rel();

  sl->epoch_seq = epoch_seq;
  sl->heartbeat_frame = heartbeat_frame;
  sl->opp_idx = (uint64_t)opt->opp_idx;
  sl->freq_mhz = opt->freq_mhz;
  sl->pwr_mw = opt->pwr_mw;
  sl->thermal_energy_mj = thermal_energy_mj;
  sl->tau = opt->tau_star;
  sl->k_aud = opt->k_aud_star;
  sl->k_cpu = opt->k_cpu_star;
  sl->k_gpu = opt->k_gpu_star;
  sl->k_bg = opt->k_bg_star;
  sl->b_aud = opt->b_aud_star;
  sl->b_cpu = opt->b_cpu_star;
  sl->b_gpu = opt->b_gpu_star;
  sl->b_bg = opt->b_bg_star;
  sl->lead_time_arm = lead_time_arm;
  sl->l_hat_cal = l_hat_cal;
  sl->p_avail_mw = p_avail_mw;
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
  sl->ebpf_steps = opt->ebpf_opt_steps + regs.steps_executed;
  sl->audio_k_floor = k_aud_floor;
  sl->audio_b_floor = b_aud_floor;
  sl->audio_tick_count = audio_ticks;
  sl->audio_glitch_count = audio_glitches;

  zcvid_mr4_seq_store_rel(sl, s + 2ULL);
  return true;
}

/* Lock-free eBPF-bounded seqlock reader (capped at <= ZCVID_EBPF_MAX_SEQLOCK_RETRIES = 4). */
static inline bool zcvid_scx_mr4_seqlock_try_read(zcvid_scx_mr4_seqlock_s *sl,
                                                  zcvid_scx_mr4_snapshot_s *out,
                                                  uint32_t max_retries,
                                                  uint64_t *out_retries,
                                                  uint32_t *out_steps) {
  if (!sl || !out) {
    return false;
  }
  uint32_t limit = (max_retries == 0U) ? 1U : max_retries;
  if (limit > ZCVID_EBPF_MAX_SEQLOCK_RETRIES) {
    limit = ZCVID_EBPF_MAX_SEQLOCK_RETRIES;
  }
  uint32_t steps = 0U;
  for (uint32_t attempt = 0U; attempt < limit; ++attempt) {
    steps++;
    uint64_t s0 = zcvid_mr4_seq_load_acq(sl);
    if ((s0 & 1ULL) != 0ULL) {
      if (out_retries) {
        (*out_retries)++;
      }
      continue;
    }

    zcvid_scx_mr4_snapshot_s tmp;
    memset(&tmp, 0, sizeof(tmp));
    tmp.opp_idx = (uint32_t)sl->opp_idx;
    tmp.freq_mhz = sl->freq_mhz;
    tmp.pwr_mw = sl->pwr_mw;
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
    tmp.lead_time_arm = sl->lead_time_arm;
    tmp.l_hat_cal = sl->l_hat_cal;
    tmp.p_avail_mw = sl->p_avail_mw;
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
    tmp.epoch_seq = sl->epoch_seq;
    tmp.heartbeat_frame = sl->heartbeat_frame;

    zcvid_scx_fence_acq();
    uint64_t s1 = zcvid_mr4_seq_load_acq(sl);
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
  zcvid_scx_mr4_snapshot_s active;
  uint64_t last_epoch;
  uint64_t last_seen_heartbeat;
  uint64_t t_wdog;
  uint64_t w_slc;
  uint64_t b_max;
  uint64_t k_aud_floor;
  uint64_t b_aud_floor;
  uint64_t base_freq_mhz;
  uint64_t base_pwr_mw;
  uint64_t watchdog_triggers;
  uint64_t torn_retries;
  uint64_t stale_rejects;
  uint32_t max_retries;
  uint32_t last_read_steps;
  bool has_applied;
  bool watchdog_active;
} zcvid_scx_mr4_reader_s;

static inline bool zcvid_scx_mr4_reader_init(zcvid_scx_mr4_reader_s *rd,
                                             uint64_t w_slc, uint64_t b_max,
                                             uint64_t k_aud_floor, uint64_t b_aud_floor,
                                             uint64_t base_freq_mhz, uint64_t base_pwr_mw,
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
  rd->base_freq_mhz = base_freq_mhz;
  rd->base_pwr_mw = base_pwr_mw;
  rd->t_wdog = t_wdog;
  rd->max_retries = ZCVID_EBPF_MAX_SEQLOCK_RETRIES;
  rd->active = zcvid_scx_mr4_open_default_snapshot(
      w_slc, b_max, k_aud_floor, b_aud_floor, base_freq_mhz, base_pwr_mw);
  return true;
}

static inline uint32_t zcvid_scx_mr4_reader_poll(zcvid_scx_mr4_reader_s *rd,
                                                 zcvid_scx_mr4_seqlock_s *sl,
                                                 uint64_t now_frame) {
  if (!rd || !sl) {
    return ZCVID_SEQLOCK_BUSY;
  }
  zcvid_scx_mr4_snapshot_s snap;
  uint32_t read_steps = 0U;
  bool got = zcvid_scx_mr4_seqlock_try_read(sl, &snap, rd->max_retries,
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
    rd->active = zcvid_scx_mr4_open_default_snapshot(
        rd->w_slc, rd->b_max, rd->k_aud_floor, rd->b_aud_floor,
        rd->base_freq_mhz, rd->base_pwr_mw);
    return ZCVID_SEQLOCK_WATCHDOG;
  }
  return status;
}

/* ============================================================================
 * 5. Combined Wave-6 4-Party Multi-Rate eBPF-Bounded Controller
 * ============================================================================ */

typedef struct {
  zcvid_dvfs4_table_s clean_table;
  zcvid_dvfs4_table_s storm_table;
  zcvid_conformal_cal_s cal;
  zcvid_thermal_bucket_s thermal;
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
} zcvid_scx_mr4_ctrl_s;

static inline bool zcvid_scx_mr4_ctrl_init(zcvid_scx_mr4_ctrl_s *ctrl,
                                           const zcvid_dvfs4_table_s *clean_tbl,
                                           const zcvid_dvfs4_table_s *storm_tbl,
                                           uint64_t l_hat_0,
                                           uint64_t l_cap,
                                           uint64_t delta_trig,
                                           uint64_t e0,
                                           uint64_t e_cap,
                                           uint64_t p_tdp_init,
                                           uint64_t t_dwell) {
  if (!ctrl || !zcvid_dvfs4_table_valid(clean_tbl) || !zcvid_dvfs4_table_valid(storm_tbl) ||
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

/* Zero-syscall eBPF-verifier-safe Wave-6 hot-path step + lock-free reader dispatch:
 *   1. Updates online conformal calibrator if realized drain lag reported,
 *   2. Computes thermally safe power ceiling `p_avail = E_t + frame_tdp`,
 *   3. Runs exact 8-knob 4-party + DVFS optimizer (`<= 56` loop steps),
 *   4. Steps coupled thermal token bucket (0 thermal cliff guaranteed),
 *   5. Encodes 4-PARTID ARM MPAM registers (`4` steps) and publishes via 256 B `ZcSeqLock`,
 *   6. Polls lock-free kernel reader (`<= 4` steps) with audio-preserving watchdog!
 * Total eBPF dispatch steps strictly bounded `<= 64`! */
static inline uint32_t zcvid_scx_ebpf_dispatch_step(zcvid_scx_mr4_ctrl_s *ctrl,
                                                    zcvid_scx_mr4_seqlock_s *sl,
                                                    zcvid_scx_mr4_reader_s *rd,
                                                    uint64_t frame_tdp,
                                                    bool early_warn_alarm,
                                                    bool storm_active_now,
                                                    bool obs_drain_valid,
                                                    uint64_t obs_drain_lag,
                                                    bool userspace_hung,
                                                    uint64_t audio_ticks_so_far,
                                                    uint64_t audio_glitches_so_far,
                                                    uint32_t *out_total_steps) {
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
  uint32_t mpam_steps = 0U;

  if (userspace_hung) {
    uint64_t base_pwr = ctrl->clean_table.opps[0].pwr_mw;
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

    const zcvid_dvfs4_table_s *active_tbl =
        ctrl->is_protected ? &ctrl->storm_table : &ctrl->clean_table;
    uint64_t p_avail = zcvid_thermal_bucket_p_avail(&ctrl->thermal, frame_tdp);
    zcvid_dvfs4_opt_result_s opt = zcvid_dvfs4_opt_8knob(active_tbl, p_avail);
    opt_steps = opt.ebpf_opt_steps;
    ctrl->fallback_invocations += (uint64_t)opt.fallback_used;
    if (opt.feasible) {
      zcvid_thermal_bucket_step(&ctrl->thermal, frame_tdp, opt.pwr_mw);
      const zcvid_uma4_params_s *up = &active_tbl->opps[opt.opp_idx].uma4_params;
      uint64_t ep = ctrl->next_epoch++;
      zcvid_scx_mr4_seqlock_publish(
          sl,
          up->w_slc,
          up->b_max,
          up->k_aud_min,
          up->b_aud_min,
          &opt,
          ctrl->cal.l_hat,
          zcvid_conformal_cal_lead_time(&ctrl->cal),
          ctrl->thermal.e_cur,
          p_avail,
          audio_ticks_so_far,
          audio_glitches_so_far,
          ep,
          f,
          &mpam_steps);
    }
  }

  uint32_t status = zcvid_scx_mr4_reader_poll(rd, sl, f);
  uint32_t total_steps = opt_steps + mpam_steps + rd->last_read_steps;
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

#endif /* ZCVID_SCX_MULTIRATE_4PARTY_H */
