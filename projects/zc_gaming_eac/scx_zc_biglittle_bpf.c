/*
 * ZC Wave-8 Real Standalone Linux eBPF Kernel Program (`clang --target=bpf -O2`)
 *
 * Implements the Wave-7 Heterogeneous ARM64 big.LITTLE (P-Cluster + E-Cluster)
 * 10-Knob Optimizer + Cross-Cluster Migration Hysteresis + 4-PARTID ARM MPAM v1.1
 * Hardware Encoder (`CPBM` bitmasks + `MBW_MAX` fixed-point registers) as genuine
 * kernel-compatible ELF64 eBPF bytecode.
 *
 * Architectural & Verifier Invariants:
 *   - 100% standalone freestanding eBPF C (0 external headers, 0 libc, 0 malloc, 0 float)
 *   - 0 external BPF helper calls (`BPF_CALL` count == 0)
 *   - 0 backward jumps (strictly acyclic forward DAG CFG, unconditionally terminating)
 *   - Stack frame strictly <= 512 bytes (Linux kernel `MAX_BPF_STACK` invariant)
 *   - Every division (`BPF_DIV`) statically guarded against divisor == 0
 *   - 100% bit-exact output parity with native C11 `csrc/zcvid_scx_biglittle.h`
 *
 * Compile directly to real Linux eBPF ELF64 bytecode:
 *   clang --target=bpf -O2 -Wall -Wextra -Werror -c csrc/scx_zc_biglittle_bpf.c -o /tmp/scx_zc_biglittle_bpf.o
 *
 * Honest scope boundary:
 *   This file compiles to genuine Linux ELF64 eBPF (`EM_BPF`, `SEC("struct_ops/zc_bl_dispatch")`)
 *   bytecode statically certified by both our Pure Lean 4.36.0 Core ISA verifier and our
 *   strict ISO C11 verifier/VM. Live privileged kernel loading via `bpf(BPF_PROG_LOAD)` into
 *   Linux `sched_ext` additionally requires `CAP_BPF` / `CAP_SYS_ADMIN` and a kernel built
 *   with `CONFIG_SCHED_CLASS_EXT=y`.
 */

typedef unsigned char zc_u8;
typedef unsigned short zc_u16;
typedef unsigned int zc_u32;
typedef unsigned long long zc_u64;

#define ZC_BPF_SEC(NAME) __attribute__((section(NAME), used))
#define ZC_BPF_INLINE static __attribute__((always_inline)) inline
#define ZC_BPF_BARRIER(x) __asm__ volatile("" : "+r"(x))

#define ZC_BPF_MAX_P_OPPS     4U
#define ZC_BPF_MAX_E_OPPS     3U
#define ZC_BPF_MAX_SLC_WAYS   63ULL
#define ZC_BPF_MAX_SCALE_Q    65536ULL
#define ZC_BPF_MAX_TIME_UNITS 100000000ULL
#define ZC_BPF_MAX_WEIGHT     100000ULL
#define ZC_BPF_MAX_BW_UNITS   100000ULL
#define ZC_BPF_MPAM_BWA_WD    16U
#define ZC_BPF_U64_MAX        (~0ULL)

#define ZC_BPF_CLUSTER_P 0U
#define ZC_BPF_CLUSTER_E 1U

#define ZC_BPF_ERR_OK             0U
#define ZC_BPF_ERR_INVALID_TABLE  1U
#define ZC_BPF_ERR_NON_ADMISSIBLE 2U
#define ZC_BPF_ERR_INFEASIBLE     3U

/* Flag bits for `zc_bpf_bl_ctx.input_flags` when `apply_hyst == 0`. */
#define ZC_BPF_FLAG_RESTRICT_MIG  1U
#define ZC_BPF_FLAG_ALLOWED_E     2U

/* ============================================================================
 * 1. Exact Binary-Compatible Structs (`zcvid_scx_biglittle.h` ABI)
 * ============================================================================ */

struct zc_bpf_evac_params {
  zc_u64 scale_q;
  zc_u64 d_pre;
  zc_u64 c1;
  zc_u64 r1;
  zc_u64 c2;
  zc_u64 r2;
  zc_u64 w_lat;
  zc_u64 lam_bg;
  zc_u64 lam_ov;
  zc_u64 tau_cong;
};

struct zc_bpf_uma4_params {
  struct zc_bpf_evac_params evac;
  zc_u64 w_slc;
  zc_u64 b_max;
  zc_u64 k_aud_min;
  zc_u64 b_aud_min;
  zc_u64 m0_aud;
  zc_u64 a1_aud;
  zc_u64 k_aud_req;
  zc_u64 w_aud;
  zc_u64 d_mem_aud;
  zc_u64 q1_aud;
  zc_u64 q2_aud;
  zc_u64 lam_aud_bw;
  zc_u64 b_cpu_min;
  zc_u64 b_gpu_min;
  zc_u64 b_gpu_max;
  zc_u64 b_bg_min;
  zc_u64 b_bg_max;
  zc_u64 m0_c;
  zc_u64 a1_c;
  zc_u64 k1_c;
  zc_u64 a2_c;
  zc_u64 k2_c;
  zc_u64 m0_g;
  zc_u64 b1_g;
  zc_u64 g1;
  zc_u64 b2_g;
  zc_u64 g2;
  zc_u64 d_mem;
  zc_u64 q1_c;
  zc_u64 q2_c;
  zc_u64 q1_g;
  zc_u64 q2_g;
  zc_u64 b_knee;
  zc_u64 w_cpu;
  zc_u64 w_gpu;
  zc_u64 lam_way;
  zc_u64 lam_way_ov;
  zc_u64 k_stab;
  zc_u64 lam_gpu_bw;
  zc_u64 lam_gpu_bw_ov;
  zc_u64 b_gpu_req;
  zc_u64 b_gpu_crit;
  zc_u64 lam_bg_bw;
  zc_u64 lam_bg_bw_ov;
  zc_u64 b_bg_stab;
  zc_u64 lam_cpu_bw;
  zc_u64 b_cpu_free;
};

struct zc_bpf_p_opp {
  zc_u64 freq_p_mhz;
  zc_u64 p_base_mw;
  zc_u64 p_bg_on_p_mw;
  zc_u64 w_cpu_us;
  zc_u64 l2p_contend_us;
  zc_u64 bg_thr_p;
  zc_u64 cost_base_p;
  zc_u64 cost_bg_on_p;
  zc_u64 l2p_cost;
};

struct zc_bpf_e_opp {
  zc_u64 freq_e_mhz;
  zc_u64 p_e_idle_mw;
  zc_u64 p_e_bg_mw;
  zc_u64 bg_thr_e;
  zc_u64 cost_idle_e;
  zc_u64 cost_bg_on_e;
};

/* Exact binary mirror of `zcvid_bl_table_s` in `csrc/zcvid_scx_biglittle.h`. */
struct zc_bpf_bl_table {
  zc_u32 num_p_opps;
  zc_u32 num_e_opps;
  zc_u64 p_gpu_mw;
  zc_u64 c_mig;
  struct zc_bpf_p_opp p_opps[ZC_BPF_MAX_P_OPPS];
  struct zc_bpf_e_opp e_opps[ZC_BPF_MAX_E_OPPS];
  struct zc_bpf_uma4_params uma4_on_p;
  struct zc_bpf_uma4_params uma4_on_e;
};

/* Exact packed 256-byte (4-cacheline) eBPF dispatch context & output struct. */
struct zc_bpf_bl_ctx {
  /* Inputs (48 bytes: offsets 0..47) */
  zc_u64 p_avail_mw;
  zc_u64 dwell_count_in;
  zc_u64 vol_migs_in;
  zc_u64 forced_migs_in;
  zc_u32 prev_mig;
  zc_u32 d_mig;
  zc_u32 apply_hyst;
  zc_u32 input_flags;

  /* Outputs: cluster/OPP/hysteresis/power (80 bytes: offsets 48..127) */
  zc_u32 feasible;
  zc_u32 mig_star;
  zc_u32 opp_p_star;
  zc_u32 opp_e_star;
  zc_u32 migrated;
  zc_u32 thermal_forced_e;
  zc_u32 ebpf_opt_steps;
  zc_u32 mpam_steps;
  zc_u64 dwell_count_out;
  zc_u64 vol_migs_out;
  zc_u64 forced_migs_out;
  zc_u64 freq_p_mhz;
  zc_u64 freq_e_mhz;
  zc_u64 p_total_mw;

  /* Outputs: power breakdown + 10-knob UMA + objective (80 bytes: offsets 128..207) */
  zc_u64 p_p_mw;
  zc_u64 p_e_mw;
  zc_u64 tau_star;
  zc_u64 obj_uma4;
  zc_u64 obj_10knob;
  zc_u32 k_aud_star;
  zc_u32 k_cpu_star;
  zc_u32 k_gpu_star;
  zc_u32 k_bg_star;
  zc_u32 b_aud_star;
  zc_u32 b_cpu_star;
  zc_u32 b_gpu_star;
  zc_u32 b_bg_star;
  zc_u32 mpam_bwa_wd;
  zc_u32 error_code;

  /* Outputs: 4-PARTID ARM MPAM v1.1 registers (48 bytes: offsets 208..255) */
  zc_u64 cpbm[4];
  zc_u32 mbw_max[4];
};

_Static_assert(sizeof(struct zc_bpf_bl_ctx) == 256,
               "struct zc_bpf_bl_ctx must be exactly 256 bytes (4 cachelines)");
_Static_assert(sizeof(struct zc_bpf_bl_table) == 1368,
               "struct zc_bpf_bl_table must match exact 1368-byte zcvid_bl_table_s ABI");

struct zc_bpf_slc_mini {
  zc_u64 mc0, mc1, mc2;
  zc_u64 mg0, mg1, mg2;
  zc_u64 k1c, k2c, g1, g2;
};

/* ============================================================================
 * 2. Pure Integer Arithmetic Helpers (Zero Float, Zero Division-By-Zero)
 * ============================================================================ */

ZC_BPF_INLINE zc_u64 zc_sub_sat(zc_u64 a, zc_u64 b) {
  zc_u64 r = 0ULL;
  if (a > b) {
    r = a - b;
    ZC_BPF_BARRIER(r);
  }
  return r;
}

ZC_BPF_INLINE zc_u64 zc_min_u64(zc_u64 a, zc_u64 b) {
  zc_u64 r = a;
  if (b < r) {
    r = b;
    ZC_BPF_BARRIER(r);
  }
  return r;
}

ZC_BPF_INLINE zc_u64 zc_max_u64(zc_u64 a, zc_u64 b) {
  zc_u64 r = a;
  if (b > r) {
    r = b;
    ZC_BPF_BARRIER(r);
  }
  return r;
}

ZC_BPF_INLINE zc_u64 zc_clamp_u64(zc_u64 lo, zc_u64 hi, zc_u64 x) {
  return zc_min_u64(hi, zc_max_u64(lo, x));
}

ZC_BPF_INLINE zc_u64 zc_safe_div(zc_u64 num, zc_u64 den) {
  if (den == 0ULL) {
    return 0ULL;
  }
  return num / den;
}

ZC_BPF_INLINE zc_u64 zc_slc_misses(zc_u64 m0, zc_u64 a1, zc_u64 k1,
                                   zc_u64 a2, zc_u64 k2, zc_u64 k) {
  return m0 + a1 * zc_sub_sat(k1, k) + a2 * zc_sub_sat(k2, k);
}

ZC_BPF_INLINE zc_u64 zc_dram_q(zc_u64 q1, zc_u64 q2, zc_u64 b_knee, zc_u64 b_bg) {
  return q1 * b_bg + q2 * zc_sub_sat(b_bg, b_knee);
}

ZC_BPF_INLINE zc_u64 zc_eval_local(const struct zc_bpf_evac_params *e,
                                   zc_u64 tau, zc_u64 q1, zc_u64 q2) {
  ZC_BPF_BARRIER(e);
  zc_u64 qc1 = e->scale_q * e->c1;
  zc_u64 qc2 = e->scale_q * e->c2;
  zc_u64 pre_rem = e->scale_q * zc_sub_sat(e->d_pre, tau);
  zc_u64 u = zc_sub_sat(tau, e->d_pre);
  zc_u64 c1_rem = (u > q1) ? 0ULL : zc_sub_sat(qc1, e->r1 * u);
  zc_u64 c2_rem = (u > q2) ? 0ULL : zc_sub_sat(qc2, e->r2 * u);
  zc_u64 stall = pre_rem + c1_rem + c2_rem;
  zc_u64 ov = zc_sub_sat(tau, e->tau_cong);
  return e->w_lat * stall + e->lam_bg * tau + e->lam_ov * ov;
}

ZC_BPF_INLINE zc_u64 zc_way_mask(zc_u64 width) {
  if (width == 0ULL) {
    return 0ULL;
  }
  if (width >= 64ULL) {
    return ZC_BPF_U64_MAX;
  }
  return (1ULL << width) - 1ULL;
}

/* ============================================================================
 * 3. Validation & eBPF Admissibility Checks (Branch-Minimal, Acyclic)
 * ============================================================================ */

ZC_BPF_INLINE zc_u32 zc_uma4_check(const struct zc_bpf_uma4_params *p) {
  ZC_BPF_BARRIER(p);
  const struct zc_bpf_evac_params *e = &p->evac;
  zc_u32 bad = 0U;
  bad |= (e->scale_q == 0ULL) | (e->scale_q > ZC_BPF_MAX_SCALE_Q);
  bad |= (e->r1 == 0ULL) | (e->r2 == 0ULL);
  bad |= (e->r1 > e->scale_q);
  bad |= (e->lam_bg == 0ULL);
  bad |= (e->d_pre > ZC_BPF_MAX_TIME_UNITS) | (e->c1 > ZC_BPF_MAX_TIME_UNITS);
  bad |= (e->c2 > ZC_BPF_MAX_TIME_UNITS) | (e->tau_cong > ZC_BPF_MAX_TIME_UNITS);
  bad |= (e->w_lat > ZC_BPF_MAX_WEIGHT);
  bad |= (e->lam_bg > ZC_BPF_MAX_WEIGHT * ZC_BPF_MAX_SCALE_Q);
  bad |= (e->lam_ov > ZC_BPF_MAX_WEIGHT * ZC_BPF_MAX_SCALE_Q);
  bad |= (p->w_slc == 0ULL) | (p->w_slc > ZC_BPF_MAX_SLC_WAYS);
  bad |= (p->b_max == 0ULL) | (p->b_max > ZC_BPF_MAX_BW_UNITS);
  bad |= (p->k_aud_req > p->k_aud_min) | (p->k_aud_min > p->w_slc) | (p->k_aud_min > p->k_stab);
  bad |= (p->b_aud_min > p->b_max) | (p->b_aud_min > p->b_cpu_free);
  bad |= (p->b_gpu_min > p->b_gpu_max) | (p->b_bg_min > p->b_bg_max);
  if (bad != 0U) {
    return ZC_BPF_ERR_INVALID_TABLE;
  }
  if (e->r2 > e->scale_q - e->r1) {
    return ZC_BPF_ERR_INVALID_TABLE;
  }
  if (p->b_cpu_min > p->b_max - p->b_aud_min) {
    return ZC_BPF_ERR_INVALID_TABLE;
  }
  zc_u64 b_rem = p->b_max - p->b_aud_min - p->b_cpu_min;
  if (p->b_gpu_min > b_rem || p->b_bg_min > b_rem - p->b_gpu_min) {
    return ZC_BPF_ERR_INVALID_TABLE;
  }
  zc_u64 w_rem = p->w_slc - p->k_aud_min;
  zc_u64 ks_rem = p->k_stab - p->k_aud_min;
  zc_u64 k1c = zc_min_u64(p->k1_c, w_rem);
  zc_u64 k2c = zc_min_u64(p->k2_c, w_rem);
  zc_u64 g1 = zc_min_u64(p->g1, w_rem);
  zc_u64 g2 = zc_min_u64(p->g2, w_rem);
  zc_u64 k_lim = zc_min_u64(w_rem, ks_rem);
  if (zc_max_u64(k1c, k2c) + zc_max_u64(g1, g2) > k_lim || p->b_gpu_crit > p->b_gpu_req) {
    return ZC_BPF_ERR_NON_ADMISSIBLE;
  }
  return ZC_BPF_ERR_OK;
}

/* ============================================================================
 * 4. Compact Acyclic Single-Cluster 7-Knob UMA Optimizer (<= 14 steps)
 * ============================================================================ */

ZC_BPF_INLINE zc_u64 zc_eval_bw_score(const struct zc_bpf_uma4_params *p,
                                      const struct zc_bpf_slc_mini *c,
                                      zc_u64 b,
                                      zc_u64 g_lo_tgt) {
  ZC_BPF_BARRIER(p);
  ZC_BPF_BARRIER(c);
  ZC_BPF_BARRIER(b);
  zc_u64 b_avail = p->b_max - p->b_aud_min - p->b_cpu_min;
  zc_u64 b_free = p->b_cpu_free - p->b_aud_min;
  zc_u64 g_hi = zc_min_u64(p->b_gpu_max, b_avail - b);
  zc_u64 g_free = zc_sub_sat(b_free, b);
  zc_u64 g_tgt = zc_max_u64(g_lo_tgt, zc_min_u64(p->b_gpu_req, g_free));
  zc_u64 cur_g = zc_clamp_u64(p->b_gpu_min, g_hi, g_tgt);

  zc_u64 tot = p->lam_gpu_bw * zc_sub_sat(p->b_gpu_req, cur_g) +
               p->lam_gpu_bw_ov * zc_sub_sat(p->b_gpu_crit, cur_g) +
               p->lam_cpu_bw * zc_sub_sat(cur_g + b, b_free) +
               p->lam_bg_bw * zc_sub_sat(p->b_max, b) +
               p->lam_bg_bw_ov * zc_sub_sat(p->b_bg_stab, b);

  tot += p->w_aud * (p->d_mem_aud + zc_dram_q(p->q1_aud, p->q2_aud, p->b_knee, b)) * p->m0_aud +
         p->lam_way * p->k_aud_min;

  zc_u64 lw = p->lam_way;
  zc_u64 ccpu = p->w_cpu * (p->d_mem + zc_dram_q(p->q1_c, p->q2_c, p->b_knee, b));
  zc_u64 vc = zc_min_u64(ccpu * c->mc0,
                         zc_min_u64(ccpu * c->mc1 + lw * c->k1c, ccpu * c->mc2 + lw * c->k2c));
  tot += vc;

  zc_u64 cgpu = p->w_gpu * (p->d_mem + zc_dram_q(p->q1_g, p->q2_g, p->b_knee, b));
  zc_u64 vg = zc_min_u64(cgpu * c->mg0,
                         zc_min_u64(cgpu * c->mg1 + lw * c->g1, cgpu * c->mg2 + lw * c->g2));
  tot += vg;

  return tot;
}

ZC_BPF_INLINE void zc_opt_uma4_and_scan(struct zc_bpf_bl_ctx *ctx,
                                        const struct zc_bpf_bl_table *tbl,
                                        const struct zc_bpf_uma4_params *p,
                                        struct zc_bpf_slc_mini *c,
                                        zc_u32 mig,
                                        zc_u32 prev_mig,
                                        zc_u32 restrict_mig,
                                        zc_u32 allowed_mig) {
  ZC_BPF_BARRIER(p);
  ZC_BPF_BARRIER(c);
  const struct zc_bpf_evac_params *e = &p->evac;
  zc_u64 q1 = (e->c1 == 0ULL) ? 0ULL : zc_safe_div(e->scale_q * e->c1, e->r1);
  zc_u64 q2 = (e->c2 == 0ULL) ? 0ULL : zc_safe_div(e->scale_q * e->c2, e->r2);

  zc_u64 best_tau = 0ULL;
  zc_u64 best_tau_v = zc_eval_local(e, 0ULL, q1, q2);
  zc_u32 steps = 0U;

  {
    zc_u64 t = e->d_pre;
    zc_u64 v = zc_eval_local(e, t, q1, q2);
    steps++;
    if (v < best_tau_v) { best_tau_v = v; best_tau = t; }
  }
  {
    zc_u64 t = e->d_pre + q1;
    zc_u64 v = zc_eval_local(e, t, q1, q2);
    steps++;
    if (v < best_tau_v) { best_tau_v = v; best_tau = t; }
  }
  {
    zc_u64 t = e->d_pre + q1 + 1ULL;
    zc_u64 v = zc_eval_local(e, t, q1, q2);
    steps++;
    if (v < best_tau_v) { best_tau_v = v; best_tau = t; }
  }
  if (e->c2 != 0ULL) {
    zc_u64 t = e->d_pre + q2;
    zc_u64 v = zc_eval_local(e, t, q1, q2);
    steps++;
    if (v < best_tau_v) { best_tau_v = v; best_tau = t; }

    t = e->d_pre + q2 + 1ULL;
    v = zc_eval_local(e, t, q1, q2);
    steps++;
    if (v < best_tau_v) { best_tau_v = v; best_tau = t; }
  }
  {
    zc_u64 t = e->tau_cong;
    zc_u64 v = zc_eval_local(e, t, q1, q2);
    steps++;
    if (v < best_tau_v) { best_tau_v = v; best_tau = t; }
  }

  zc_u64 w_rem = p->w_slc - p->k_aud_min;
  zc_u64 k1c = zc_min_u64(p->k1_c, w_rem);
  zc_u64 k2c = zc_min_u64(p->k2_c, w_rem);
  zc_u64 g1 = zc_min_u64(p->g1, w_rem);
  zc_u64 g2 = zc_min_u64(p->g2, w_rem);

  c->mc0 = p->m0_c + p->a1_c * p->k1_c + p->a2_c * p->k2_c;
  c->mc1 = zc_slc_misses(p->m0_c, p->a1_c, p->k1_c, p->a2_c, p->k2_c, k1c);
  c->mc2 = zc_slc_misses(p->m0_c, p->a1_c, p->k1_c, p->a2_c, p->k2_c, k2c);
  c->mg0 = p->m0_g + p->b1_g * p->g1 + p->b2_g * p->g2;
  c->mg1 = zc_slc_misses(p->m0_g, p->b1_g, p->g1, p->b2_g, p->g2, g1);
  c->mg2 = zc_slc_misses(p->m0_g, p->b1_g, p->g1, p->b2_g, p->g2, g2);
  c->k1c = k1c;
  c->k2c = k2c;
  c->g1 = g1;
  c->g2 = g2;

  zc_u64 b_avail = p->b_max - p->b_aud_min - p->b_cpu_min;
  zc_u64 b_free = p->b_cpu_free - p->b_aud_min;
  zc_u64 b_lo = p->b_bg_min;
  zc_u64 b_hi = zc_min_u64(p->b_bg_max, b_avail - p->b_gpu_min);

  zc_u64 g_lo_tgt = 0ULL;
  if (p->lam_gpu_bw >= p->lam_cpu_bw) {
    g_lo_tgt = p->b_gpu_req;
  } else if (p->lam_gpu_bw + p->lam_gpu_bw_ov >= p->lam_cpu_bw) {
    g_lo_tgt = p->b_gpu_crit;
  }

  zc_u64 best_b = b_lo;
  zc_u64 best_v = zc_eval_bw_score(p, c, b_lo, g_lo_tgt);
  steps++;

  {
    zc_u64 v = zc_eval_bw_score(p, c, b_hi, g_lo_tgt);
    steps++;
    if (v < best_v) { best_v = v; best_b = b_hi; }
  }
  {
    zc_u64 bk = zc_clamp_u64(b_lo, b_hi, p->b_knee);
    zc_u64 v = zc_eval_bw_score(p, c, bk, g_lo_tgt);
    steps++;
    if (v < best_v) { best_v = v; best_b = bk; }
  }
  {
    zc_u64 bs = zc_clamp_u64(b_lo, b_hi, p->b_bg_stab);
    zc_u64 v = zc_eval_bw_score(p, c, bs, g_lo_tgt);
    steps++;
    if (v < best_v) { best_v = v; best_b = bs; }
  }

  /* Compute regime-specific 2 or 4 candidates sequentially to keep live regs <= 8. */
  zc_u64 g_cap_r = zc_clamp_u64(p->b_gpu_min, p->b_gpu_max, p->b_gpu_req);
  zc_u64 g_cap_c = zc_clamp_u64(p->b_gpu_min, p->b_gpu_max, p->b_gpu_crit);
  zc_u32 regime = 2U;
  if (p->lam_gpu_bw >= p->lam_cpu_bw) {
    regime = 0U;
  } else if (p->lam_gpu_bw + p->lam_gpu_bw_ov >= p->lam_cpu_bw) {
    regime = 1U;
  }

  {
    zc_u64 b4 = (regime == 1U)
        ? zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_avail, g_cap_c))
        : zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_avail, g_cap_r));
    zc_u64 v = zc_eval_bw_score(p, c, b4, g_lo_tgt);
    steps++;
    if (v < best_v) { best_v = v; best_b = b4; }
  }
  {
    zc_u64 b5 = (regime == 0U)
        ? zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_free, g_cap_r))
        : ((regime == 1U)
            ? zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_avail, g_cap_r))
            : zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_free, p->b_gpu_min)));
    zc_u64 v = zc_eval_bw_score(p, c, b5, g_lo_tgt);
    steps++;
    if (v < best_v) { best_v = v; best_b = b5; }
  }
  if (regime != 0U) {
    zc_u64 b6 = (regime == 1U)
        ? zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_free, g_cap_c))
        : zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_free, g_cap_r));
    zc_u64 v6 = zc_eval_bw_score(p, c, b6, g_lo_tgt);
    steps++;
    if (v6 < best_v) { best_v = v6; best_b = b6; }

    zc_u64 b7 = (regime == 1U)
        ? zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_free, g_cap_r))
        : zc_clamp_u64(b_lo, b_hi, zc_sub_sat(b_free, p->b_gpu_crit));
    zc_u64 v7 = zc_eval_bw_score(p, c, b7, g_lo_tgt);
    steps++;
    if (v7 < best_v) { best_v = v7; best_b = b7; }
  }

  zc_u64 u_obj = best_tau_v + best_v;
  zc_u32 num_p = tbl->num_p_opps;
  zc_u32 num_e = tbl->num_e_opps;
  ctx->ebpf_opt_steps += steps + num_p * num_e;

  /* Immediately scan all num_p * num_e <= 12 modes for this cluster, storing best in ctx! */
  zc_u64 p_avail = ctx->p_avail_mw;
  zc_u64 mig_pen = (mig != prev_mig) ? tbl->c_mig : 0ULL;

  zc_u32 won_here = 0U;
  zc_u32 win_p = 0U;
  zc_u32 win_e = 0U;
  zc_u64 best_obj = ctx->obj_10knob;
  zc_u32 has_prev = ctx->feasible;

  zc_u32 do_scan = (restrict_mig == 0U) | (mig == allowed_mig);
  ZC_BPF_BARRIER(do_scan);
  if (__builtin_expect(do_scan != 0U, 1)) {
#pragma clang loop unroll(full)
    for (zc_u32 i = 0U; i < ZC_BPF_MAX_P_OPPS; ++i) {
      if (__builtin_expect(i < num_p, 1)) {
#pragma clang loop unroll(full)
        for (zc_u32 j = 0U; j < ZC_BPF_MAX_E_OPPS; ++j) {
          if (__builtin_expect(j < num_e, 1)) {
            const struct zc_bpf_p_opp *pc = &tbl->p_opps[i];
            const struct zc_bpf_e_opp *ec = &tbl->e_opps[j];
            zc_u64 p_p = (mig != 0U) ? pc->p_base_mw : (pc->p_base_mw + pc->p_bg_on_p_mw);
            zc_u64 p_e = (mig != 0U) ? ec->p_e_bg_mw : ec->p_e_idle_mw;
            zc_u64 p_tot = p_p + p_e + tbl->p_gpu_mw;
            if (__builtin_expect(p_tot <= p_avail, 1)) {
              zc_u64 mode_cost = (mig != 0U)
                  ? (pc->cost_base_p + ec->cost_bg_on_e + mig_pen)
                  : (pc->cost_base_p + pc->cost_bg_on_p + pc->l2p_cost + ec->cost_idle_e + mig_pen);
              zc_u64 tot = mode_cost + u_obj;
              if (!has_prev || tot < best_obj) {
                has_prev = 1U;
                won_here = 1U;
                best_obj = tot;
                win_p = i;
                win_e = j;
              }
            }
          }
        }
      }
    }
  }

  if (__builtin_expect(won_here != 0U, 1)) {
    ctx->feasible = 1U;
    ctx->mig_star = mig;
    ctx->opp_p_star = win_p;
    ctx->opp_e_star = win_e;
    ctx->tau_star = best_tau;
    ctx->obj_uma4 = u_obj;
    ctx->obj_10knob = best_obj;
    ctx->b_bg_star = (zc_u32)best_b;
  }
}

ZC_BPF_INLINE void zc_reconstruct_winner(const struct zc_bpf_uma4_params *p,
                                         zc_u64 b,
                                         zc_u64 *out_kc,
                                         zc_u64 *out_kg,
                                         zc_u64 *out_bgpu) {
  ZC_BPF_BARRIER(p);
  zc_u64 b_avail = p->b_max - p->b_aud_min - p->b_cpu_min;
  zc_u64 b_free = p->b_cpu_free - p->b_aud_min;
  zc_u64 g_lo_tgt = 0ULL;
  if (p->lam_gpu_bw >= p->lam_cpu_bw) {
    g_lo_tgt = p->b_gpu_req;
  } else if (p->lam_gpu_bw + p->lam_gpu_bw_ov >= p->lam_cpu_bw) {
    g_lo_tgt = p->b_gpu_crit;
  }
  zc_u64 g_hi = zc_min_u64(p->b_gpu_max, b_avail - b);
  zc_u64 g_free = zc_sub_sat(b_free, b);
  zc_u64 g_tgt = zc_max_u64(g_lo_tgt, zc_min_u64(p->b_gpu_req, g_free));
  *out_bgpu = zc_clamp_u64(p->b_gpu_min, g_hi, g_tgt);

  zc_u64 w_rem = p->w_slc - p->k_aud_min;
  zc_u64 k1c = zc_min_u64(p->k1_c, w_rem);
  zc_u64 k2c = zc_min_u64(p->k2_c, w_rem);
  zc_u64 ccpu = p->w_cpu * (p->d_mem + zc_dram_q(p->q1_c, p->q2_c, p->b_knee, b));
  zc_u64 vc = ccpu * (p->m0_c + p->a1_c * p->k1_c + p->a2_c * p->k2_c);
  zc_u64 kc = 0ULL;
  zc_u64 vc1 = ccpu * zc_slc_misses(p->m0_c, p->a1_c, p->k1_c, p->a2_c, p->k2_c, k1c) +
               p->lam_way * k1c;
  if (vc1 < vc) { vc = vc1; kc = k1c; }
  zc_u64 vc2 = ccpu * zc_slc_misses(p->m0_c, p->a1_c, p->k1_c, p->a2_c, p->k2_c, k2c) +
               p->lam_way * k2c;
  if (vc2 < vc) { kc = k2c; }
  *out_kc = kc;

  zc_u64 g1 = zc_min_u64(p->g1, w_rem);
  zc_u64 g2 = zc_min_u64(p->g2, w_rem);
  zc_u64 cgpu = p->w_gpu * (p->d_mem + zc_dram_q(p->q1_g, p->q2_g, p->b_knee, b));
  zc_u64 vg = cgpu * (p->m0_g + p->b1_g * p->g1 + p->b2_g * p->g2);
  zc_u64 kg = 0ULL;
  zc_u64 vg1 = cgpu * zc_slc_misses(p->m0_g, p->b1_g, p->g1, p->b2_g, p->g2, g1) +
               p->lam_way * g1;
  if (vg1 < vg) { vg = vg1; kg = g1; }
  zc_u64 vg2 = cgpu * zc_slc_misses(p->m0_g, p->b1_g, p->g1, p->b2_g, p->g2, g2) +
               p->lam_way * g2;
  if (vg2 < vg) { kg = g2; }
  *out_kg = kg;
}

/* ============================================================================
 * 5. Real Linux eBPF Entry Point: `SEC("struct_ops/zc_bl_dispatch")`
 *    Single structured exit at the very end -> strictly 0 backward jumps!
 * ============================================================================ */

ZC_BPF_SEC("struct_ops/zc_bl_dispatch")
zc_u64 zc_bl_dispatch(struct zc_bpf_bl_ctx *ctx, const struct zc_bpf_bl_table *tbl) {
  zc_u64 ret = 0ULL;

  if (__builtin_expect(ctx != 0 && tbl != 0, 1)) {
    ctx->feasible = 0U;
    ctx->migrated = 0U;
    ctx->thermal_forced_e = 0U;
    ctx->ebpf_opt_steps = 0U;
    ctx->mpam_steps = 0U;
    ctx->mpam_bwa_wd = ZC_BPF_MPAM_BWA_WD;
    ctx->obj_10knob = ZC_BPF_U64_MAX;

    zc_u32 num_p = tbl->num_p_opps;
    zc_u32 num_e = tbl->num_e_opps;
    zc_u32 err = ZC_BPF_ERR_OK;

    if (__builtin_expect(num_p == 0U || num_p > ZC_BPF_MAX_P_OPPS ||
                         num_e == 0U || num_e > ZC_BPF_MAX_E_OPPS, 0)) {
      err = ZC_BPF_ERR_INVALID_TABLE;
    }

    if (__builtin_expect(err == ZC_BPF_ERR_OK, 1)) {
#pragma clang loop unroll(full)
      for (zc_u32 i = 1U; i < ZC_BPF_MAX_P_OPPS; ++i) {
        if (i < num_p) {
          if (tbl->p_opps[i].p_base_mw < tbl->p_opps[i - 1U].p_base_mw ||
              tbl->p_opps[i].w_cpu_us > tbl->p_opps[i - 1U].w_cpu_us) {
            err = ZC_BPF_ERR_INVALID_TABLE;
          }
        }
      }
#pragma clang loop unroll(full)
      for (zc_u32 j = 1U; j < ZC_BPF_MAX_E_OPPS; ++j) {
        if (j < num_e) {
          if (tbl->e_opps[j].p_e_bg_mw < tbl->e_opps[j - 1U].p_e_bg_mw) {
            err = ZC_BPF_ERR_INVALID_TABLE;
          }
        }
      }
    }

    if (__builtin_expect(err == ZC_BPF_ERR_OK, 1)) {
      err = zc_uma4_check(&tbl->uma4_on_p);
    }
    if (__builtin_expect(err == ZC_BPF_ERR_OK, 1)) {
      err = zc_uma4_check(&tbl->uma4_on_e);
    }

    if (__builtin_expect(err == ZC_BPF_ERR_OK, 1)) {
      zc_u32 prev_mig = (ctx->prev_mig != 0U) ? 1U : 0U;
      zc_u32 restrict_mig = 0U;
      zc_u32 allowed_mig = prev_mig;
      zc_u32 thermal_forced_e = 0U;

      if (ctx->apply_hyst != 0U) {
        zc_u32 hi_p = num_p - 1U;
        zc_u64 p_turbo_on_p = tbl->p_opps[hi_p].p_base_mw + tbl->p_opps[hi_p].p_bg_on_p_mw +
                              tbl->e_opps[0].p_e_idle_mw + tbl->p_gpu_mw;
        if (p_turbo_on_p > ctx->p_avail_mw) {
          thermal_forced_e = 1U;
          restrict_mig = 1U;
          allowed_mig = ZC_BPF_CLUSTER_E;
        } else if (ctx->dwell_count_in < (zc_u64)ctx->d_mig) {
          restrict_mig = 1U;
          allowed_mig = prev_mig;
        }
      } else if ((ctx->input_flags & ZC_BPF_FLAG_RESTRICT_MIG) != 0U) {
        restrict_mig = 1U;
        allowed_mig = ((ctx->input_flags & ZC_BPF_FLAG_ALLOWED_E) != 0U) ? 1U : 0U;
      }

      ctx->thermal_forced_e = thermal_forced_e;

      struct zc_bpf_slc_mini slc_mini;
      zc_opt_uma4_and_scan(ctx, tbl, &tbl->uma4_on_p, &slc_mini,
                           ZC_BPF_CLUSTER_P, prev_mig, restrict_mig, allowed_mig);
      zc_opt_uma4_and_scan(ctx, tbl, &tbl->uma4_on_e, &slc_mini,
                           ZC_BPF_CLUSTER_E, prev_mig, restrict_mig, allowed_mig);

      if (__builtin_expect(ctx->feasible == 0U, 0)) {
        err = ZC_BPF_ERR_INFEASIBLE;
        ctx->dwell_count_out = ctx->dwell_count_in;
        ctx->vol_migs_out = ctx->vol_migs_in;
        ctx->forced_migs_out = ctx->forced_migs_in;
      }
      if (__builtin_expect(ctx->feasible != 0U, 1)) {
        zc_u32 best_mig = ctx->mig_star;
        zc_u32 best_opp_p = ctx->opp_p_star;
        zc_u32 best_opp_e = ctx->opp_e_star;
        zc_u64 win_b = (zc_u64)ctx->b_bg_star;

        const struct zc_bpf_p_opp *wpc = &tbl->p_opps[best_opp_p];
        const struct zc_bpf_e_opp *wec = &tbl->e_opps[best_opp_e];
        const struct zc_bpf_uma4_params *up = (best_mig != 0U) ? &tbl->uma4_on_e : &tbl->uma4_on_p;

        zc_u64 win_kc = 0ULL, win_kg = 0ULL, win_bgpu = 0ULL;
        zc_reconstruct_winner(up, win_b, &win_kc, &win_kg, &win_bgpu);

        zc_u64 p_p_win = (best_mig != 0U) ? wpc->p_base_mw : (wpc->p_base_mw + wpc->p_bg_on_p_mw);
        zc_u64 p_e_win = (best_mig != 0U) ? wec->p_e_bg_mw : wec->p_e_idle_mw;

        zc_u64 dwell_out = ctx->dwell_count_in;
        zc_u64 vol_out = ctx->vol_migs_in;
        zc_u64 forced_out = ctx->forced_migs_in;
        zc_u32 did_mig = 0U;
        if (ctx->apply_hyst != 0U) {
          if (thermal_forced_e != 0U && prev_mig == ZC_BPF_CLUSTER_P) {
            dwell_out = 1ULL;
            forced_out += 1ULL;
            did_mig = 1U;
          } else if (best_mig != prev_mig && dwell_out >= (zc_u64)ctx->d_mig) {
            dwell_out = 1ULL;
            vol_out += 1ULL;
            did_mig = 1U;
          } else {
            dwell_out += 1ULL;
          }
        }

        zc_u64 k_aud = up->k_aud_min;
        zc_u64 k_bg = up->w_slc - k_aud - win_kc - win_kg;
        zc_u64 b_aud = up->b_aud_min;
        zc_u64 b_cpu = up->b_max - b_aud - win_bgpu - win_b;

        zc_u64 off = 0ULL;
        ctx->cpbm[0] = (k_aud == 0ULL) ? 0ULL : (zc_way_mask(k_aud) << off);
        off += k_aud;
        ctx->cpbm[1] = (win_kc == 0ULL) ? 0ULL : (zc_way_mask(win_kc) << off);
        off += win_kc;
        ctx->cpbm[2] = (win_kg == 0ULL) ? 0ULL : (zc_way_mask(win_kg) << off);
        off += win_kg;
        ctx->cpbm[3] = (k_bg == 0ULL) ? 0ULL : (zc_way_mask(k_bg) << off);

        zc_u64 b_max = up->b_max;
        ctx->mbw_max[0] = (zc_u32)zc_safe_div(b_aud << ZC_BPF_MPAM_BWA_WD, b_max);
        ctx->mbw_max[1] = (zc_u32)zc_safe_div(b_cpu << ZC_BPF_MPAM_BWA_WD, b_max);
        ctx->mbw_max[2] = (zc_u32)zc_safe_div(win_bgpu << ZC_BPF_MPAM_BWA_WD, b_max);
        ctx->mbw_max[3] = (zc_u32)zc_safe_div(win_b << ZC_BPF_MPAM_BWA_WD, b_max);

        ctx->migrated = did_mig;
        ctx->mpam_steps = 4U;
        ctx->dwell_count_out = dwell_out;
        ctx->vol_migs_out = vol_out;
        ctx->forced_migs_out = forced_out;
        ctx->freq_p_mhz = wpc->freq_p_mhz;
        ctx->freq_e_mhz = wec->freq_e_mhz;
        ctx->p_total_mw = p_p_win + p_e_win + tbl->p_gpu_mw;
        ctx->p_p_mw = p_p_win;
        ctx->p_e_mw = p_e_win;
        ctx->k_aud_star = (zc_u32)k_aud;
        ctx->k_cpu_star = (zc_u32)win_kc;
        ctx->k_gpu_star = (zc_u32)win_kg;
        ctx->k_bg_star = (zc_u32)k_bg;
        ctx->b_aud_star = (zc_u32)b_aud;
        ctx->b_cpu_star = (zc_u32)b_cpu;
        ctx->b_gpu_star = (zc_u32)win_bgpu;
        ctx->mpam_bwa_wd = ZC_BPF_MPAM_BWA_WD;
        ret = 1ULL;
      }
    }

    ctx->error_code = err;
  }

  ZC_BPF_BARRIER(ret);
  return ret;
}
