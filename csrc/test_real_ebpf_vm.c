/*
 * Wave-8 Real Linux eBPF ELF64 Bytecode Verification & Bit-Exact VM Parity Suite
 *
 * Verifies:
 *   1. Real `clang --target=bpf -O2` compiled ELF64 bytecode (`ZC_REAL_EBPF_INSNS[6361]`)
 *      passes the strict ISO C11 static eBPF ISA verifier (`0` backward jumps, `0` calls,
 *      stack depth `<= 512` B, all 8 `BPF_DIV` statically zero-guarded, exact DAG bound),
 *   2. 9 planted negative controls (backward jump, stack underflow `-520`, stack upper OOB,
 *      write-to-`R10`, OOB forward jump, disallowed `BPF_CALL`, div-by-0 imm/reg/bypass,
 *      mutated real bytecode, RO table write fault),
 *   3. 100% BIT-EXACT OUTPUT PARITY between the REAL eBPF bytecode VM (`zc_ebpf_vm_exec`)
 *      and native C11 `zcvid_scx_biglittle.h` across 1,200+ randomized & adversarial
 *      big.LITTLE SoC states (thermal drops, storms, hysteresis, audio floors, 4-PARTID MPAM),
 *   4. 3-way benchmark: real eBPF VM vs native C11 big.LITTLE optimizer vs brute-force oracle.
 *
 * Strict ISO C11, zero malloc on hot path, _WIN32 / _MSC_VER / GCC / Clang / UBSan portable.
 */

#if !defined(_WIN32)
#define _POSIX_C_SOURCE 200809L
#endif

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <time.h>
#endif

#include "zc_real_ebpf_vm.h"

static uint64_t now_ns(void) {
#if defined(_WIN32)
  LARGE_INTEGER freq, cnt;
  QueryPerformanceFrequency(&freq);
  QueryPerformanceCounter(&cnt);
  return (uint64_t)((cnt.QuadPart * 1000000000LL) / freq.QuadPart);
#else
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static uint64_t splitmix64_next(uint64_t *state) {
  uint64_t z = (*state += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30U)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27U)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31U);
}

static uint64_t rng_range(uint64_t *st, uint64_t lo, uint64_t hi) {
  if (hi <= lo) {
    return lo;
  }
  return lo + (splitmix64_next(st) % (hi - lo + 1ULL));
}

static zcvid_uma4_params_s make_canonical_uma4(bool storm, bool on_e) {
  zcvid_uma4_params_s p;
  memset(&p, 0, sizeof(p));
  p.evac.scale_q = 100ULL;
  p.evac.d_pre = 30ULL;
  p.evac.c1 = storm ? (on_e ? 18ULL : 24ULL) : (on_e ? 6ULL : 8ULL);
  p.evac.r1 = 60ULL;
  p.evac.c2 = storm ? (on_e ? 30ULL : 42ULL) : 0ULL;
  p.evac.r2 = 35ULL;
  p.evac.w_lat = 10ULL;
  p.evac.lam_bg = 200ULL;
  p.evac.lam_ov = 1200ULL;
  p.evac.tau_cong = 400ULL;

  p.w_slc = 24ULL;
  p.b_max = 100ULL;

  p.k_aud_min = 2ULL;
  p.b_aud_min = 5ULL;
  p.m0_aud = 1ULL;
  p.a1_aud = 9ULL;
  p.k_aud_req = 2ULL;
  p.w_aud = 8ULL;
  p.d_mem_aud = 15ULL;
  p.q1_aud = 1ULL;
  p.q2_aud = 2ULL;
  p.lam_aud_bw = 5000ULL;

  p.b_cpu_min = 15ULL;
  p.b_gpu_min = 15ULL;
  p.b_gpu_max = 65ULL;
  p.b_bg_min = 10ULL;
  p.b_bg_max = 65ULL;

  p.m0_c = storm ? 2ULL : 1ULL;
  p.a1_c = storm ? 3ULL : 2ULL;
  p.k1_c = 4ULL;
  p.a2_c = storm ? 2ULL : 0ULL;
  p.k2_c = 8ULL;

  p.m0_g = storm ? 3ULL : 2ULL;
  p.b1_g = storm ? 4ULL : 2ULL;
  p.g1 = 4ULL;
  p.b2_g = storm ? 2ULL : 0ULL;
  p.g2 = 10ULL;

  p.d_mem = 400ULL;
  p.q1_c = 1ULL;
  p.q2_c = storm ? 3ULL : 1ULL;
  p.q1_g = storm ? 2ULL : 1ULL;
  p.q2_g = storm ? 4ULL : 1ULL;
  p.b_knee = 35ULL;

  p.w_cpu = storm ? 10ULL : 6ULL;
  p.w_gpu = storm ? 12ULL : 6ULL;
  p.lam_way = storm ? 2000ULL : 3000ULL;
  p.lam_way_ov = 25000ULL;
  p.k_stab = 20ULL;

  p.lam_gpu_bw = storm ? 600ULL : 100ULL;
  p.lam_gpu_bw_ov = storm ? 2000ULL : 1500ULL;
  p.b_gpu_req = 45ULL;
  p.b_gpu_crit = 25ULL;

  p.lam_bg_bw = storm ? 120ULL : 350ULL;
  p.lam_bg_bw_ov = 1000ULL;
  p.b_bg_stab = 30ULL;
  p.lam_cpu_bw = 900ULL;
  p.b_cpu_free = 85ULL;
  return p;
}

static zcvid_bl_table_s make_canonical_table(bool storm) {
  zcvid_bl_table_s tbl;
  memset(&tbl, 0, sizeof(tbl));
  tbl.num_p_opps = 2U;
  tbl.num_e_opps = 2U;
  tbl.p_gpu_mw = 2200ULL;
  tbl.c_mig = 6000ULL;

  tbl.p_opps[0].freq_p_mhz = 1800ULL;
  tbl.p_opps[0].p_base_mw = 2000ULL;
  tbl.p_opps[0].p_bg_on_p_mw = 1800ULL;
  tbl.p_opps[0].w_cpu_us = 4320ULL;
  tbl.p_opps[0].l2p_contend_us = 180ULL;
  tbl.p_opps[0].bg_thr_p = 75ULL;
  tbl.p_opps[0].cost_base_p = 95000ULL;
  tbl.p_opps[0].cost_bg_on_p = 25000ULL;
  tbl.p_opps[0].l2p_cost = 18000ULL;

  tbl.p_opps[1].freq_p_mhz = 3200ULL;
  tbl.p_opps[1].p_base_mw = 3200ULL;
  tbl.p_opps[1].p_bg_on_p_mw = 4800ULL;
  tbl.p_opps[1].w_cpu_us = 4050ULL;
  tbl.p_opps[1].l2p_contend_us = 195ULL;
  tbl.p_opps[1].bg_thr_p = 100ULL;
  tbl.p_opps[1].cost_base_p = 0ULL;
  tbl.p_opps[1].cost_bg_on_p = 0ULL;
  tbl.p_opps[1].l2p_cost = 12000ULL;

  tbl.e_opps[0].freq_e_mhz = 1000ULL;
  tbl.e_opps[0].p_e_idle_mw = 200ULL;
  tbl.e_opps[0].p_e_bg_mw = 700ULL;
  tbl.e_opps[0].bg_thr_e = 58ULL;
  tbl.e_opps[0].cost_idle_e = 0ULL;
  tbl.e_opps[0].cost_bg_on_e = 42000ULL;

  tbl.e_opps[1].freq_e_mhz = 2000ULL;
  tbl.e_opps[1].p_e_idle_mw = 300ULL;
  tbl.e_opps[1].p_e_bg_mw = 1200ULL;
  tbl.e_opps[1].bg_thr_e = 86ULL;
  tbl.e_opps[1].cost_idle_e = 4000ULL;
  tbl.e_opps[1].cost_bg_on_e = 22000ULL;

  tbl.uma4_on_p = make_canonical_uma4(storm, false);
  tbl.uma4_on_e = make_canonical_uma4(storm, true);
  assert(zcvid_bl_table_valid(&tbl));
  return tbl;
}

static zcvid_uma4_params_s make_random_admissible_uma4(uint64_t *rng, uint32_t regime_hint) {
  zcvid_uma4_params_s p;
  memset(&p, 0, sizeof(p));

  p.evac.scale_q = rng_range(rng, 20ULL, 200ULL);
  p.evac.d_pre = rng_range(rng, 5ULL, 80ULL);
  p.evac.c1 = (rng_range(rng, 0ULL, 7ULL) == 0ULL) ? 0ULL : rng_range(rng, 2ULL, 40ULL);
  p.evac.r1 = rng_range(rng, 1ULL, p.evac.scale_q / 2ULL);
  p.evac.c2 = (rng_range(rng, 0ULL, 2ULL) == 0ULL) ? 0ULL : rng_range(rng, 1ULL, 50ULL);
  p.evac.r2 = rng_range(rng, 1ULL, p.evac.scale_q - p.evac.r1);
  p.evac.w_lat = rng_range(rng, 1ULL, 30ULL);
  p.evac.lam_bg = rng_range(rng, 10ULL, 600ULL);
  p.evac.lam_ov = rng_range(rng, 0ULL, 2500ULL);
  p.evac.tau_cong = rng_range(rng, 10ULL, 600ULL);

  p.w_slc = rng_range(rng, 16ULL, 48ULL);
  p.k_aud_min = rng_range(rng, 1ULL, 4ULL);
  p.k_aud_req = rng_range(rng, 0ULL, p.k_aud_min);
  p.k_stab = rng_range(rng, p.k_aud_min + 8ULL, p.w_slc);
  uint64_t k_lim = zcvid_uma_min_u64(p.w_slc - p.k_aud_min, p.k_stab - p.k_aud_min);
  uint64_t half_k = k_lim / 2ULL;

  p.m0_aud = rng_range(rng, 1ULL, 4ULL);
  p.a1_aud = rng_range(rng, 1ULL, 12ULL);
  p.w_aud = rng_range(rng, 2ULL, 20ULL);
  p.d_mem_aud = rng_range(rng, 10ULL, 50ULL);
  p.q1_aud = rng_range(rng, 0ULL, 4ULL);
  p.q2_aud = rng_range(rng, 0ULL, 6ULL);
  p.lam_aud_bw = rng_range(rng, 1000ULL, 8000ULL);

  p.b_max = rng_range(rng, 60ULL, 200ULL);
  p.b_aud_min = rng_range(rng, 2ULL, 10ULL);
  p.b_cpu_min = rng_range(rng, 5ULL, 20ULL);
  uint64_t b_rem = p.b_max - p.b_aud_min - p.b_cpu_min;
  p.b_gpu_min = rng_range(rng, 2ULL, b_rem / 4ULL);
  p.b_bg_min = rng_range(rng, 2ULL, b_rem / 4ULL);
  p.b_gpu_max = rng_range(rng, p.b_gpu_min, b_rem);
  p.b_bg_max = rng_range(rng, p.b_bg_min, b_rem);
  p.b_cpu_free = rng_range(rng, p.b_aud_min + 10ULL, p.b_max);

  p.m0_c = rng_range(rng, 1ULL, 6ULL);
  p.a1_c = rng_range(rng, 1ULL, 8ULL);
  p.k1_c = rng_range(rng, 0ULL, half_k);
  p.a2_c = rng_range(rng, 0ULL, 6ULL);
  p.k2_c = rng_range(rng, 0ULL, half_k);

  p.m0_g = rng_range(rng, 1ULL, 6ULL);
  p.b1_g = rng_range(rng, 1ULL, 8ULL);
  p.g1 = rng_range(rng, 0ULL, k_lim - zcvid_uma_max_u64(p.k1_c, p.k2_c));
  p.b2_g = rng_range(rng, 0ULL, 6ULL);
  p.g2 = rng_range(rng, 0ULL, k_lim - zcvid_uma_max_u64(p.k1_c, p.k2_c));

  p.d_mem = rng_range(rng, 100ULL, 600ULL);
  p.q1_c = rng_range(rng, 0ULL, 5ULL);
  p.q2_c = rng_range(rng, 0ULL, 8ULL);
  p.q1_g = rng_range(rng, 0ULL, 5ULL);
  p.q2_g = rng_range(rng, 0ULL, 8ULL);
  p.b_knee = rng_range(rng, 5ULL, p.b_max);

  p.w_cpu = rng_range(rng, 1ULL, 20ULL);
  p.w_gpu = rng_range(rng, 1ULL, 20ULL);
  p.lam_way = rng_range(rng, 200ULL, 6000ULL);
  p.lam_way_ov = rng_range(rng, 5000ULL, 40000ULL);

  p.b_gpu_crit = rng_range(rng, 0ULL, b_rem);
  p.b_gpu_req = rng_range(rng, p.b_gpu_crit, p.b_max);
  p.b_bg_stab = rng_range(rng, 0ULL, p.b_max);

  /* Cycle across ALL 3 GPU-vs-CPU bandwidth priority regimes! */
  p.lam_cpu_bw = rng_range(rng, 200ULL, 1500ULL);
  if (regime_hint % 3U == 0U) {
    p.lam_gpu_bw = p.lam_cpu_bw + rng_range(rng, 0ULL, 800ULL);
    p.lam_gpu_bw_ov = rng_range(rng, 0ULL, 2000ULL);
  } else if (regime_hint % 3U == 1U) {
    p.lam_gpu_bw = rng_range(rng, 0ULL, p.lam_cpu_bw - 1ULL);
    p.lam_gpu_bw_ov = (p.lam_cpu_bw - p.lam_gpu_bw) + rng_range(rng, 0ULL, 1500ULL);
  } else {
    p.lam_gpu_bw = rng_range(rng, 0ULL, p.lam_cpu_bw / 2ULL);
    p.lam_gpu_bw_ov = rng_range(rng, 0ULL, (p.lam_cpu_bw - p.lam_gpu_bw) - 1ULL);
  }
  p.lam_bg_bw = rng_range(rng, 20ULL, 900ULL);
  p.lam_bg_bw_ov = rng_range(rng, 0ULL, 2000ULL);

  assert(zcvid_uma4_is_ebpf_admissible(&p));
  return p;
}

static zcvid_bl_table_s make_random_bl_table(uint64_t *rng, uint32_t idx) {
  zcvid_bl_table_s tbl;
  memset(&tbl, 0, sizeof(tbl));
  tbl.num_p_opps = (uint32_t)rng_range(rng, 1ULL, ZCVID_BL_MAX_P_OPPS);
  tbl.num_e_opps = (uint32_t)rng_range(rng, 1ULL, ZCVID_BL_MAX_E_OPPS);
  tbl.p_gpu_mw = rng_range(rng, 800ULL, 3500ULL);
  tbl.c_mig = rng_range(rng, 0ULL, 25000ULL);

  uint64_t freq_p = 1200ULL;
  uint64_t p_base = 1200ULL;
  uint64_t w_cpu = 5500ULL;
  for (uint32_t i = 0U; i < tbl.num_p_opps; ++i) {
    freq_p += rng_range(rng, 200ULL, 700ULL);
    p_base += rng_range(rng, 200ULL, 1100ULL);
    uint64_t dec = rng_range(rng, 0ULL, 400ULL);
    w_cpu = (w_cpu > dec + 1000ULL) ? (w_cpu - dec) : 1000ULL;
    tbl.p_opps[i].freq_p_mhz = freq_p;
    tbl.p_opps[i].p_base_mw = p_base;
    tbl.p_opps[i].p_bg_on_p_mw = rng_range(rng, 500ULL, 5000ULL);
    tbl.p_opps[i].w_cpu_us = w_cpu;
    tbl.p_opps[i].l2p_contend_us = rng_range(rng, 50ULL, 350ULL);
    tbl.p_opps[i].bg_thr_p = rng_range(rng, 50ULL, 120ULL);
    tbl.p_opps[i].cost_base_p = rng_range(rng, 0ULL, 150000ULL);
    tbl.p_opps[i].cost_bg_on_p = rng_range(rng, 0ULL, 50000ULL);
    tbl.p_opps[i].l2p_cost = rng_range(rng, 0ULL, 30000ULL);
  }

  uint64_t freq_e = 700ULL;
  uint64_t p_ebg = 400ULL;
  for (uint32_t j = 0U; j < tbl.num_e_opps; ++j) {
    freq_e += rng_range(rng, 200ULL, 600ULL);
    p_ebg += rng_range(rng, 100ULL, 700ULL);
    tbl.e_opps[j].freq_e_mhz = freq_e;
    tbl.e_opps[j].p_e_idle_mw = rng_range(rng, 50ULL, 400ULL);
    tbl.e_opps[j].p_e_bg_mw = p_ebg;
    tbl.e_opps[j].bg_thr_e = rng_range(rng, 30ULL, 100ULL);
    tbl.e_opps[j].cost_idle_e = rng_range(rng, 0ULL, 10000ULL);
    tbl.e_opps[j].cost_bg_on_e = rng_range(rng, 0ULL, 70000ULL);
  }

  tbl.uma4_on_p = make_random_admissible_uma4(rng, idx);
  tbl.uma4_on_e = make_random_admissible_uma4(rng, idx + 1U);
  assert(zcvid_bl_table_valid(&tbl));
  return tbl;
}

/* Native C11 reference execution mirroring the exact `zc_bl_dispatch` contract. */
static uint64_t run_native_c11_reference(zc_bpf_bl_ctx_s *ctx, const zcvid_bl_table_s *tbl) {
  if (!ctx || !tbl) {
    return 0ULL;
  }
  ctx->feasible = 0U;
  ctx->migrated = 0U;
  ctx->thermal_forced_e = 0U;
  ctx->ebpf_opt_steps = 0U;
  ctx->mpam_steps = 0U;
  ctx->mpam_bwa_wd = ZCVID_UMA_MPAM_BWA_WD;
  ctx->obj_10knob = UINT64_MAX;
  ctx->error_code = ZC_BPF_ERR_INVALID_TABLE;

  if (!zcvid_bl_table_valid(tbl)) {
    return 0ULL;
  }
  if (!zcvid_uma4_is_ebpf_admissible(&tbl->uma4_on_p) ||
      !zcvid_uma4_is_ebpf_admissible(&tbl->uma4_on_e)) {
    ctx->error_code = ZC_BPF_ERR_NON_ADMISSIBLE;
    return 0ULL;
  }

  uint32_t prev_mig = (ctx->prev_mig != 0U) ? 1U : 0U;
  bool restrict_mig = false;
  uint32_t allowed_mig = prev_mig;
  bool thermal_forced_e = false;

  if (ctx->apply_hyst != 0U) {
    uint32_t hi_p = tbl->num_p_opps - 1U;
    uint64_t p_turbo_on_p = zcvid_bl_coupled_power(
        &tbl->p_opps[hi_p], &tbl->e_opps[0], tbl->p_gpu_mw, ZCVID_BL_CLUSTER_P);
    if (p_turbo_on_p > ctx->p_avail_mw) {
      thermal_forced_e = true;
      restrict_mig = true;
      allowed_mig = ZCVID_BL_CLUSTER_E;
    } else if (ctx->dwell_count_in < (uint64_t)ctx->d_mig) {
      restrict_mig = true;
      allowed_mig = prev_mig;
    }
  } else if ((ctx->input_flags & ZC_BPF_FLAG_RESTRICT_MIG) != 0U) {
    restrict_mig = true;
    allowed_mig = ((ctx->input_flags & ZC_BPF_FLAG_ALLOWED_E) != 0U) ? 1U : 0U;
  }

  ctx->thermal_forced_e = thermal_forced_e ? 1U : 0U;
  zcvid_bl_opt_result_s opt = zcvid_bl_opt_10knob_ex(
      tbl, prev_mig, ctx->p_avail_mw, restrict_mig, allowed_mig);
  ctx->ebpf_opt_steps = opt.ebpf_opt_steps;

  if (!opt.feasible) {
    ctx->error_code = ZC_BPF_ERR_INFEASIBLE;
    ctx->dwell_count_out = ctx->dwell_count_in;
    ctx->vol_migs_out = ctx->vol_migs_in;
    ctx->forced_migs_out = ctx->forced_migs_in;
    return 0ULL;
  }

  zcvid_bl_mig_hyst_s h;
  zcvid_bl_mig_hyst_init(&h, prev_mig, ctx->d_mig, ctx->dwell_count_in);
  h.vol_migs = ctx->vol_migs_in;
  h.forced_migs = ctx->forced_migs_in;
  bool did_mig = false;
  if (ctx->apply_hyst != 0U) {
    did_mig = zcvid_bl_mig_hyst_step(&h, opt.mig_star, thermal_forced_e);
  }

  const zcvid_uma4_params_s *up = (opt.mig_star != 0U) ? &tbl->uma4_on_e : &tbl->uma4_on_p;
  const uint64_t widths[4] = {opt.k_aud_star, opt.k_cpu_star, opt.k_gpu_star, opt.k_bg_star};
  const uint64_t bws[4] = {opt.b_aud_star, opt.b_cpu_star, opt.b_gpu_star, opt.b_bg_star};
  zcvid_mpam_nparty_regs_s regs;
  memset(&regs, 0, sizeof(regs));
  bool enc_ok = zcvid_mpam_encode_nparty(4U, up->w_slc, widths, up->b_max, bws, &regs);
  assert(enc_ok);
  assert(zcvid_mpam_verify_nparty_sound(&regs));

  ctx->feasible = 1U;
  ctx->mig_star = opt.mig_star;
  ctx->opp_p_star = opt.opp_p_star;
  ctx->opp_e_star = opt.opp_e_star;
  ctx->migrated = did_mig ? 1U : 0U;
  ctx->mpam_steps = regs.steps_executed;
  ctx->dwell_count_out = h.dwell_count;
  ctx->vol_migs_out = h.vol_migs;
  ctx->forced_migs_out = h.forced_migs;
  ctx->freq_p_mhz = opt.freq_p_mhz;
  ctx->freq_e_mhz = opt.freq_e_mhz;
  ctx->p_total_mw = opt.p_total_mw;
  ctx->p_p_mw = opt.p_p_mw;
  ctx->p_e_mw = opt.p_e_mw;
  ctx->tau_star = opt.tau_star;
  ctx->obj_uma4 = opt.obj_uma4;
  ctx->obj_10knob = opt.obj_10knob;
  ctx->k_aud_star = (uint32_t)opt.k_aud_star;
  ctx->k_cpu_star = (uint32_t)opt.k_cpu_star;
  ctx->k_gpu_star = (uint32_t)opt.k_gpu_star;
  ctx->k_bg_star = (uint32_t)opt.k_bg_star;
  ctx->b_aud_star = (uint32_t)opt.b_aud_star;
  ctx->b_cpu_star = (uint32_t)opt.b_cpu_star;
  ctx->b_gpu_star = (uint32_t)opt.b_gpu_star;
  ctx->b_bg_star = (uint32_t)opt.b_bg_star;
  ctx->mpam_bwa_wd = regs.mpam_bwa_wd;
  ctx->error_code = ZC_BPF_ERR_OK;
  for (uint32_t p = 0U; p < 4U; ++p) {
    ctx->cpbm[p] = regs.cpbm[p];
    ctx->mbw_max[p] = regs.mbw_max[p];
  }
  return 1ULL;
}

/* Brute-force 10-knob oracle on a compact table for independent 3-way validation & benchmarking. */
static uint64_t brute_force_10knob_obj(const zcvid_bl_table_s *tbl,
                                       uint32_t prev_mig,
                                       uint64_t p_avail) {
  uint64_t best = UINT64_MAX;
  for (uint32_t mig = 0U; mig < 2U; ++mig) {
    const zcvid_uma4_params_s *p = (mig != 0U) ? &tbl->uma4_on_e : &tbl->uma4_on_p;
    uint64_t best_tau_v = UINT64_MAX;
    uint64_t tau_lim = p->evac.d_pre + p->evac.tau_cong + 10ULL;
    for (uint64_t tau = 0ULL; tau <= tau_lim; ++tau) {
      uint64_t v = zcvid_uma_eval_local_obj(&p->evac, tau);
      if (v < best_tau_v) {
        best_tau_v = v;
      }
    }
    uint64_t best_cross = UINT64_MAX;
    uint64_t w_rem = p->w_slc - p->k_aud_min;
    uint64_t b_rem = p->b_max - p->b_aud_min - p->b_cpu_min;
    for (uint64_t kc = 0ULL; kc <= w_rem; ++kc) {
      for (uint64_t kg = 0ULL; kc + kg <= w_rem; ++kg) {
        for (uint64_t bgpu = p->b_gpu_min; bgpu <= p->b_gpu_max && bgpu <= b_rem; ++bgpu) {
          for (uint64_t bbg = p->b_bg_min; bbg <= p->b_bg_max && bgpu + bbg <= b_rem; ++bbg) {
            uint64_t v = zcvid_uma4_eval_cross_obj(p, p->k_aud_min, kc, kg,
                                                   p->b_aud_min, bgpu, bbg);
            if (v < best_cross) {
              best_cross = v;
            }
          }
        }
      }
    }
    for (uint32_t i = 0U; i < tbl->num_p_opps; ++i) {
      for (uint32_t j = 0U; j < tbl->num_e_opps; ++j) {
        uint64_t pt = zcvid_bl_coupled_power(&tbl->p_opps[i], &tbl->e_opps[j], tbl->p_gpu_mw, mig);
        if (pt <= p_avail) {
          uint64_t tot = zcvid_bl_cluster_mode_cost(tbl, prev_mig, mig, i, j) +
                         best_tau_v + best_cross;
          if (tot < best) {
            best = tot;
          }
        }
      }
    }
  }
  return best;
}

static zc_ebpf_verify_ws_s g_ver_ws;
static uint64_t g_mutated_prog[ZC_REAL_EBPF_INSNS_LEN];

static void test_static_verifier_and_negative_controls(zc_ebpf_verify_report_s *out_real_rep) {
  zc_ebpf_verify_report_s rep;
  zc_ebpf_ver_err_e rc = zc_ebpf_verify(ZC_REAL_EBPF_INSNS, ZC_REAL_EBPF_INSNS_LEN,
                                        &g_ver_ws, &rep);
  assert(rc == ZC_EBPF_VER_OK);
  assert(rep.num_slots == ZC_REAL_EBPF_INSNS_LEN);
  assert(rep.num_backward_jumps == 0U);
  assert(rep.num_calls == 0U);
  assert(rep.max_stack_depth_bytes <= ZC_EBPF_MAX_STACK_BYTES);
  assert(rep.num_divs_verified == 8U);
  assert(rep.max_exec_insns > 0U && rep.max_exec_insns <= rep.num_slots);
  if (out_real_rep) {
    *out_real_rep = rep;
  }
  printf("[PASS] Real clang --target=bpf -O2 bytecode statically verified:\n");
  printf("       slots=%u, insns=%u (ld64=%u), stack=%u B (<=512 B), back_jumps=%u, calls=%u, "
         "divs_proven=%u, max_exec_insns=%u\n",
         rep.num_slots, rep.num_insns, rep.num_ld64, rep.max_stack_depth_bytes,
         rep.num_backward_jumps, rep.num_calls, rep.num_divs_verified, rep.max_exec_insns);

  /* Negative Control 1: Backward jump (infinite loop) rejected */
  {
    const uint64_t bad[2] = {
        zc_ebpf_encode(0x05U, 0U, 0U, -1, 0), /* JA -1 -> pc=0 loop */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_BACKWARD_JUMP);
  }

  /* Negative Control 2: Stack overflow R10 - 520 rejected */
  {
    const uint64_t bad[2] = {
        zc_ebpf_encode(0x79U, 1U, 10U, -520, 0), /* LDX DW r1 = *(r10 - 520) */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_STACK_OOB);
  }

  /* Negative Control 3: Stack upper-bound overflow R10 - 4 with 8-byte store rejected */
  {
    const uint64_t bad[2] = {
        zc_ebpf_encode(0x7BU, 10U, 1U, -4, 0), /* STX DW *(r10 - 4) = r1 -> [-4, +4) */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_STACK_OOB);
  }

  /* Negative Control 4: Direct write to frame pointer R10 rejected */
  {
    const uint64_t bad[2] = {
        zc_ebpf_encode(0xB7U, 10U, 0U, 0, 0), /* MOV64_K r10 = 0 */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_WRITE_R10);
  }

  /* Negative Control 5: Out-of-bounds forward jump rejected */
  {
    const uint64_t bad[2] = {
        zc_ebpf_encode(0x05U, 0U, 0U, 5, 0), /* JA +5 -> pc=6 >= 2 */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_JUMP_OOB);
  }

  /* Negative Control 6: Disallowed BPF_CALL helper invocation rejected */
  {
    const uint64_t bad[2] = {
        zc_ebpf_encode(0x85U, 0U, 0U, 0, 1), /* CALL helper #1 */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_DISALLOWED_CALL);
  }

  /* Negative Control 7: Division-by-zero (immediate 0, unguarded reg, and bypassed guard) rejected */
  {
    const uint64_t bad_imm[2] = {
        zc_ebpf_encode(0x37U, 0U, 0U, 0, 0), /* DIV64_K r0 /= 0 */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad_imm, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_DIV_BY_ZERO);

    const uint64_t bad_reg[2] = {
        zc_ebpf_encode(0x3FU, 0U, 2U, 0, 0), /* DIV64_X r0 /= r2 (unguarded!) */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad_reg, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_DIV_BY_ZERO);

    /* Bypassing guard via forward jump landing directly on DIV64_X must reset nz_mask & reject! */
    const uint64_t bad_bypass[4] = {
        zc_ebpf_encode(0x15U, 1U, 0U, 1, 0), /* JEQ r1 == 0 goto +1 (lands on pc=2 DIV!) */
        zc_ebpf_encode(0x15U, 2U, 0U, 1, 0), /* JEQ r2 == 0 goto +1 (exit) */
        zc_ebpf_encode(0x3FU, 0U, 2U, 0, 0), /* pc=2: DIV64_X r0 /= r2 (bypassable!) */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad_bypass, 4U, &g_ver_ws, &rep) == ZC_EBPF_VER_ERR_DIV_BY_ZERO);
  }

  /* Negative Control 8: Read-only table write attempt rejected by sandboxed VM */
  {
    const uint64_t bad_ro[2] = {
        zc_ebpf_encode(0x7BU, 2U, 1U, 0, 0), /* STX DW *(r2 + 0) = r1 (tbl is RO!) */
        zc_ebpf_encode(0x95U, 0U, 0U, 0, 0)
    };
    assert(zc_ebpf_verify(bad_ro, 2U, &g_ver_ws, &rep) == ZC_EBPF_VER_OK);
    zc_bpf_bl_ctx_s ctx;
    zcvid_bl_table_s tbl = make_canonical_table(false);
    memset(&ctx, 0, sizeof(ctx));
    uint64_t r0 = 0ULL;
    assert(zc_ebpf_vm_exec(bad_ro, 2U, &ctx, sizeof(ctx), &tbl, sizeof(tbl),
                           16U, &r0, NULL) == ZC_EBPF_VM_ERR_MEM_FAULT);
  }

  /* Negative Control 9: Mutated real bytecode caught by VM bit-exact parity check */
  {
    memcpy(g_mutated_prog, ZC_REAL_EBPF_INSNS, sizeof(g_mutated_prog));
    /* Locate the final `ret = 1` (`0xb7`, imm=1) right before EXIT and flip imm to 2. */
    uint32_t patched = 0U;
    for (uint32_t k = ZC_REAL_EBPF_INSNS_LEN; k > ZC_REAL_EBPF_INSNS_LEN - 20U; --k) {
      zc_ebpf_insn_s ins = zc_ebpf_decode(g_mutated_prog[k - 1U]);
      if (ins.code == 0xB7U && ins.imm == 1) {
        g_mutated_prog[k - 1U] = zc_ebpf_encode(0xB7U, ins.dst, 0U, 0, 2);
        patched = 1U;
        break;
      }
    }
    assert(patched == 1U);
    zcvid_bl_table_s tbl = make_canonical_table(true);
    zc_bpf_bl_ctx_s ctx_mut, ctx_ref;
    memset(&ctx_mut, 0, sizeof(ctx_mut));
    ctx_mut.p_avail_mw = 6800ULL;
    ctx_mut.apply_hyst = 1U;
    ctx_mut.d_mig = 8U;
    ctx_mut.dwell_count_in = 3U;
    ctx_ref = ctx_mut;
    uint64_t r0_mut = 0ULL;
    uint64_t r0_ref = run_native_c11_reference(&ctx_ref, &tbl);
    assert(zc_ebpf_vm_exec(g_mutated_prog, ZC_REAL_EBPF_INSNS_LEN,
                           &ctx_mut, sizeof(ctx_mut), &tbl, sizeof(tbl),
                           ZC_REAL_EBPF_INSNS_LEN + 1U, &r0_mut, NULL) == ZC_EBPF_VM_OK);
    assert(r0_ref == 1ULL && r0_mut == 2ULL && r0_mut != r0_ref);
  }

  printf("[PASS] All 9 planted negative controls rejected (back-jump, stack -520, stack -4/DW, "
         "write R10, OOB jump, BPF_CALL, div0/bypass, RO-tbl fault, mutated bytecode parity)\n");
}

static void assert_ctx_bit_exact(const zc_bpf_bl_ctx_s *bpf_ctx,
                                 const zc_bpf_bl_ctx_s *ref_ctx,
                                 uint64_t bpf_r0, uint64_t ref_r0) {
  assert(bpf_r0 == ref_r0);
  assert(memcmp(bpf_ctx, ref_ctx, sizeof(zc_bpf_bl_ctx_s)) == 0);
}

static void test_1200_bit_exact_parity(uint32_t static_max_exec) {
  uint64_t rng = UINT64_C(0x20260808CAFEBABE);
  uint32_t total_cases = 0U;
  uint32_t feasible_cases = 0U;
  uint32_t forced_e_cases = 0U;
  uint32_t vol_mig_cases = 0U;
  uint32_t min_dyn_steps = UINT32_MAX;
  uint32_t max_dyn_steps = 0U;
  uint64_t sum_dyn_steps = 0ULL;

  /* Part A: Canonical Apple Silicon / ARM64 big.LITTLE adversarial scenarios */
  const uint64_t canon_tdps[6] = {12000ULL, 8200ULL, 6800ULL, 6600ULL, 5000ULL, 3500ULL};
  for (int storm = 0; storm <= 1; ++storm) {
    zcvid_bl_table_s tbl = make_canonical_table(storm != 0);
    for (size_t ti = 0; ti < 6; ++ti) {
      for (uint32_t prev = 0U; prev <= 1U; ++prev) {
        for (uint32_t apply_h = 0U; apply_h <= 1U; ++apply_h) {
          for (uint32_t dwell = 1U; dwell <= 10U; dwell += 9U) {
            zc_bpf_bl_ctx_s c_bpf, c_ref;
            memset(&c_bpf, 0, sizeof(c_bpf));
            c_bpf.p_avail_mw = canon_tdps[ti];
            c_bpf.prev_mig = prev;
            c_bpf.d_mig = 8U;
            c_bpf.dwell_count_in = (uint64_t)dwell;
            c_bpf.vol_migs_in = 3ULL;
            c_bpf.forced_migs_in = 1ULL;
            c_bpf.apply_hyst = apply_h;
            c_ref = c_bpf;

            uint64_t r0_bpf = 0ULL;
            uint32_t dyn_steps = 0U;
            zc_ebpf_vm_err_e vrc = zc_ebpf_vm_exec(
                ZC_REAL_EBPF_INSNS, ZC_REAL_EBPF_INSNS_LEN,
                &c_bpf, sizeof(c_bpf), &tbl, sizeof(tbl),
                static_max_exec + 1U, &r0_bpf, &dyn_steps);
            assert(vrc == ZC_EBPF_VM_OK);
            assert(dyn_steps <= static_max_exec);

            uint64_t r0_ref = run_native_c11_reference(&c_ref, &tbl);
            assert_ctx_bit_exact(&c_bpf, &c_ref, r0_bpf, r0_ref);

            total_cases++;
            if (c_bpf.feasible) { feasible_cases++; }
            if (c_bpf.thermal_forced_e) { forced_e_cases++; }
            if (c_bpf.migrated && c_bpf.vol_migs_out > c_bpf.vol_migs_in) { vol_mig_cases++; }
            if (dyn_steps < min_dyn_steps) { min_dyn_steps = dyn_steps; }
            if (dyn_steps > max_dyn_steps) { max_dyn_steps = dyn_steps; }
            sum_dyn_steps += (uint64_t)dyn_steps;
          }
        }
      }
    }
  }

  /* Part B: 1,200 randomized & adversarial big.LITTLE SoC states */
  for (uint32_t k = 0U; k < 1200U; ++k) {
    zcvid_bl_table_s tbl = make_random_bl_table(&rng, k);
    zc_bpf_bl_ctx_s c_bpf, c_ref;
    memset(&c_bpf, 0, sizeof(c_bpf));

    uint64_t min_p = tbl.p_opps[0].p_base_mw + tbl.e_opps[0].p_e_bg_mw + tbl.p_gpu_mw;
    uint64_t hi_p_val = tbl.p_opps[tbl.num_p_opps - 1U].p_base_mw +
                        tbl.p_opps[tbl.num_p_opps - 1U].p_bg_on_p_mw +
                        tbl.e_opps[tbl.num_e_opps - 1U].p_e_bg_mw + tbl.p_gpu_mw;
    if (k % 20U == 0U) {
      c_bpf.p_avail_mw = (min_p > 500ULL) ? (min_p - 500ULL) : 0ULL; /* Infeasible TDP */
    } else if (k % 3U == 0U) {
      c_bpf.p_avail_mw = rng_range(&rng, min_p, hi_p_val); /* Thermal drop / rescue zone */
    } else {
      c_bpf.p_avail_mw = hi_p_val + rng_range(&rng, 0ULL, 5000ULL); /* Unconstrained cool */
    }
    c_bpf.prev_mig = (uint32_t)(k & 1U);
    c_bpf.d_mig = (uint32_t)rng_range(&rng, 0ULL, 16ULL);
    c_bpf.dwell_count_in = rng_range(&rng, 0ULL, 20ULL);
    c_bpf.vol_migs_in = rng_range(&rng, 0ULL, 50ULL);
    c_bpf.forced_migs_in = rng_range(&rng, 0ULL, 20ULL);
    c_bpf.apply_hyst = (k % 4U == 0U) ? 0U : 1U;
    if (c_bpf.apply_hyst == 0U && (k % 8U == 0U)) {
      c_bpf.input_flags = ZC_BPF_FLAG_RESTRICT_MIG | ((k & 16U) ? ZC_BPF_FLAG_ALLOWED_E : 0U);
    }
    c_ref = c_bpf;

    uint64_t r0_bpf = 0ULL;
    uint32_t dyn_steps = 0U;
    zc_ebpf_vm_err_e vrc = zc_ebpf_vm_exec(
        ZC_REAL_EBPF_INSNS, ZC_REAL_EBPF_INSNS_LEN,
        &c_bpf, sizeof(c_bpf), &tbl, sizeof(tbl),
        static_max_exec + 1U, &r0_bpf, &dyn_steps);
    assert(vrc == ZC_EBPF_VM_OK);
    assert(dyn_steps <= static_max_exec);

    uint64_t r0_ref = run_native_c11_reference(&c_ref, &tbl);
    assert_ctx_bit_exact(&c_bpf, &c_ref, r0_bpf, r0_ref);

    if (c_bpf.feasible) {
      assert(c_bpf.ebpf_opt_steps <= 52U);
      assert(c_bpf.ebpf_opt_steps + c_bpf.mpam_steps + 5U <= ZCVID_BL_EBPF_STEP_BUDGET);
      feasible_cases++;
    }
    if (c_bpf.thermal_forced_e) { forced_e_cases++; }
    if (c_bpf.migrated && c_bpf.vol_migs_out > c_bpf.vol_migs_in) { vol_mig_cases++; }
    if (dyn_steps < min_dyn_steps) { min_dyn_steps = dyn_steps; }
    if (dyn_steps > max_dyn_steps) { max_dyn_steps = dyn_steps; }
    sum_dyn_steps += (uint64_t)dyn_steps;
    total_cases++;
  }

  /* Part C: Error-path bit-exact parity (invalid table, non-admissible table, NULL ptrs) */
  {
    zcvid_bl_table_s bad_tbl = make_canonical_table(false);
    bad_tbl.num_p_opps = 0U;
    zc_bpf_bl_ctx_s c_bpf, c_ref;
    memset(&c_bpf, 0, sizeof(c_bpf));
    c_bpf.p_avail_mw = 12000ULL;
    c_ref = c_bpf;
    uint64_t r0_bpf = 99ULL;
    assert(zc_ebpf_vm_exec(ZC_REAL_EBPF_INSNS, ZC_REAL_EBPF_INSNS_LEN,
                           &c_bpf, sizeof(c_bpf), &bad_tbl, sizeof(bad_tbl),
                           static_max_exec + 1U, &r0_bpf, NULL) == ZC_EBPF_VM_OK);
    uint64_t r0_ref = run_native_c11_reference(&c_ref, &bad_tbl);
    assert_ctx_bit_exact(&c_bpf, &c_ref, r0_bpf, r0_ref);
    assert(c_bpf.error_code == ZC_BPF_ERR_INVALID_TABLE);

    zcvid_bl_table_s non_adm = make_canonical_table(true);
    non_adm.uma4_on_p.k1_c = 12ULL;
    non_adm.uma4_on_p.g1 = 12ULL; /* k1_c + g1 = 24 > k_lim = 18 -> non-admissible */
    memset(&c_bpf, 0, sizeof(c_bpf));
    c_bpf.p_avail_mw = 12000ULL;
    c_ref = c_bpf;
    assert(zc_ebpf_vm_exec(ZC_REAL_EBPF_INSNS, ZC_REAL_EBPF_INSNS_LEN,
                           &c_bpf, sizeof(c_bpf), &non_adm, sizeof(non_adm),
                           static_max_exec + 1U, &r0_bpf, NULL) == ZC_EBPF_VM_OK);
    r0_ref = run_native_c11_reference(&c_ref, &non_adm);
    assert_ctx_bit_exact(&c_bpf, &c_ref, r0_bpf, r0_ref);
    assert(c_bpf.error_code == ZC_BPF_ERR_NON_ADMISSIBLE);

    /* NULL ctx / tbl handled cleanly without memory fault */
    assert(zc_ebpf_vm_exec(ZC_REAL_EBPF_INSNS, ZC_REAL_EBPF_INSNS_LEN,
                           NULL, 0U, &non_adm, sizeof(non_adm),
                           static_max_exec + 1U, &r0_bpf, NULL) == ZC_EBPF_VM_OK);
    assert(r0_bpf == 0ULL);
  }

  printf("[PASS] 100%% BIT-EXACT PARITY across %u big.LITTLE SoC states "
         "(feasible=%u, thermal_forced_e=%u, vol_migs=%u)\n",
         total_cases, feasible_cases, forced_e_cases, vol_mig_cases);
  printf("       Dynamic eBPF VM executed insns: min=%u, avg=%u, max=%u (<= static DAG bound %u)\n",
         min_dyn_steps, (uint32_t)(sum_dyn_steps / (uint64_t)total_cases),
         max_dyn_steps, static_max_exec);
}

static void test_benchmark_3way(uint32_t static_max_exec) {
  /* Build a compact table so brute-force finishes quickly for honest 3-way timing */
  zcvid_bl_table_s tbl = make_canonical_table(true);
  tbl.uma4_on_p.w_slc = 14ULL;
  tbl.uma4_on_p.k_stab = 14ULL;
  tbl.uma4_on_p.k1_c = 3ULL; tbl.uma4_on_p.k2_c = 5ULL;
  tbl.uma4_on_p.g1 = 3ULL;   tbl.uma4_on_p.g2 = 6ULL;
  tbl.uma4_on_p.b_max = 50ULL;
  tbl.uma4_on_p.b_cpu_min = 8ULL; tbl.uma4_on_p.b_gpu_min = 8ULL; tbl.uma4_on_p.b_gpu_max = 30ULL;
  tbl.uma4_on_p.b_bg_min = 6ULL;  tbl.uma4_on_p.b_bg_max = 30ULL;
  tbl.uma4_on_p.b_gpu_crit = 12ULL; tbl.uma4_on_p.b_gpu_req = 22ULL;
  tbl.uma4_on_p.b_knee = 18ULL; tbl.uma4_on_p.b_bg_stab = 15ULL; tbl.uma4_on_p.b_cpu_free = 42ULL;
  tbl.uma4_on_p.evac.tau_cong = 120ULL;
  tbl.uma4_on_e = tbl.uma4_on_p;
  tbl.uma4_on_e.evac.c1 = 14ULL;
  assert(zcvid_bl_table_valid(&tbl));
  assert(zcvid_uma4_is_ebpf_admissible(&tbl.uma4_on_p));

  const uint64_t p_avail = 6800ULL;
  zc_bpf_bl_ctx_s ctx;
  memset(&ctx, 0, sizeof(ctx));
  ctx.p_avail_mw = p_avail;
  ctx.prev_mig = 0U;
  ctx.apply_hyst = 0U;

  uint64_t r0 = 0ULL;
  uint32_t dyn_steps = 0U;
  assert(zc_ebpf_vm_exec(ZC_REAL_EBPF_INSNS, ZC_REAL_EBPF_INSNS_LEN,
                         &ctx, sizeof(ctx), &tbl, sizeof(tbl),
                         static_max_exec + 1U, &r0, &dyn_steps) == ZC_EBPF_VM_OK);
  assert(r0 == 1ULL && ctx.feasible == 1U);

  zc_bpf_bl_ctx_s ctx_ref;
  memset(&ctx_ref, 0, sizeof(ctx_ref));
  ctx_ref.p_avail_mw = p_avail;
  assert(run_native_c11_reference(&ctx_ref, &tbl) == 1ULL);
  assert_ctx_bit_exact(&ctx, &ctx_ref, 1ULL, 1ULL);

  uint64_t t0_bf = now_ns();
  uint64_t bf_obj = brute_force_10knob_obj(&tbl, 0U, p_avail);
  uint64_t t1_bf = now_ns();
  assert(ctx.obj_10knob == bf_obj);

  /* Benchmark real eBPF VM (10,000 invocations) */
  const uint32_t N_VM = 10000U;
  volatile uint64_t sink = 0ULL;
  uint64_t t0_vm = now_ns();
  for (uint32_t i = 0U; i < N_VM; ++i) {
    ctx.p_avail_mw = p_avail + (uint64_t)(i & 15U);
    zc_ebpf_vm_exec(ZC_REAL_EBPF_INSNS, ZC_REAL_EBPF_INSNS_LEN,
                    &ctx, sizeof(ctx), &tbl, sizeof(tbl),
                    static_max_exec + 1U, &r0, NULL);
    sink += ctx.obj_10knob;
  }
  uint64_t t1_vm = now_ns();

  /* Benchmark native C11 optimizer + MPAM (100,000 invocations) */
  const uint32_t N_NAT = 100000U;
  uint64_t t0_nat = now_ns();
  for (uint32_t i = 0U; i < N_NAT; ++i) {
    ctx_ref.p_avail_mw = p_avail + (uint64_t)(i & 15U);
    run_native_c11_reference(&ctx_ref, &tbl);
    sink += ctx_ref.obj_10knob;
  }
  uint64_t t1_nat = now_ns();

  uint64_t bf_ns = (t1_bf > t0_bf) ? (t1_bf - t0_bf) : 1ULL;
  uint64_t vm_ns_per_call = (t1_vm - t0_vm) / (uint64_t)N_VM;
  uint64_t nat_ns_per_call = (t1_nat - t0_nat) / (uint64_t)N_NAT;
  size_t os_page = zcvid_uma_query_page_size();

  printf("[PASS] 3-Way Exact Global Optimality & Benchmark (OS page=%zu B, sink=%" PRIu64 "):\n",
         os_page, (uint64_t)sink);
  printf("       Exact 10-knob obj = %" PRIu64 " (eBPF VM == Native C11 == Brute-Force Oracle)\n",
         bf_obj);
  printf("       Latency/call: Native C11 = %" PRIu64 " ns | Real eBPF Bytecode VM = %" PRIu64
         " ns (%u BPF insns) | Brute-Force = %" PRIu64 " ns\n",
         nat_ns_per_call, vm_ns_per_call, dyn_steps, bf_ns);
}

int main(void) {
  printf("=== ZC Wave-8 Real Linux eBPF ELF64 Bytecode Verifier & VM Test Suite ===\n");
  printf("Embedded SHA-256: %s (%u slots / %u bytes)\n",
         ZC_REAL_EBPF_SHA256, ZC_REAL_EBPF_INSNS_LEN, ZC_REAL_EBPF_BYTECODE_BYTES);
  zc_ebpf_verify_report_s real_rep;
  test_static_verifier_and_negative_controls(&real_rep);
  test_1200_bit_exact_parity(real_rep.max_exec_insns);
  test_benchmark_3way(real_rep.max_exec_insns);
  printf("=== ALL WAVE-8 REAL EBPF VERIFIER & VM TESTS PASSED ===\n");
  return 0;
}
