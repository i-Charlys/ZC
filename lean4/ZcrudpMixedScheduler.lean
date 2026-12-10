/-!
Problem #4: Multi-Class Token-Preemptive Scheduler & Optimal Frame Drop
Pure Lean 4.36.0 Core (zero Mathlib).

Proved results (inside the stated Strict Network Calculus & token-bucket model):
1. Strict Network Calculus Horizontal Deviation Bound (integer form & µs-scaled form):
   Class 0 worst-case delay is bounded by `d_max` independently of arbitrary Class 1/2
   arrivals `alpha_1, alpha_2` (e.g., 300 Mbit/s video saturation or bursty loss).
2. Token-Reserve Isolation:
   Class 1/2 admissions and refills preserve `tokens >= crit_reserve`, so Class 0
   critical packets up to `crit_burst <= crit_reserve` are never starved by Class 1/2.
3. Optimal Frame-Drop Soundness:
   When remaining frame work exceeds `(D - t_now) * C` (scaled by `10^6`) or when
   `lost_chunks > parity_margin`, no causal rate-`<= C` schedule can complete the
   frame by `D`, and 32-bit modular `frame_id_after` is irreflexive and asymmetric.
-/

namespace ZcrudpMixedScheduler

/-! ## 1. Strict Network Calculus Horizontal Deviation Bound (Integer Form) -/

/-- Core Strict Network Calculus horizontal deviation inequality (integer form).
    Class 0 arrival envelope `alpha_0(t) = b0 + r0 * t` lies below the leftover
    strict service curve `beta_0(t + d_max) = C * (t + d_max - theta) - L_max_low`
    for all `t >= 0`, independently of arbitrary Class 1/2 arrival envelopes
    `alpha_1, alpha_2`. -/
theorem horizontal_deviation_bound
    (t b0 r0 C d_max theta L_max_low : Int)
    (_alpha1 _alpha2 : Int → Int)
    (ht : 0 ≤ t)
    (hr : r0 ≤ C)
    (hbw : b0 + L_max_low ≤ C * (d_max - theta)) :
    b0 + r0 * t ≤ C * (t + d_max - theta) - L_max_low := by
  have hrt : r0 * t ≤ C * t := Int.mul_le_mul_of_nonneg_right hr ht
  have h_dist : C * (t + d_max - theta) = C * t + C * (d_max - theta) := by
    have h1 : t + d_max - theta = t + (d_max - theta) := by omega
    rw [h1, Int.mul_add]
  omega

/-- Equivalent leftover-service form: at departure time `t + d_max`, the leftover
    service available to Class 0 after wakeup latency `theta` and at most one
    non-preemptive lower-priority packet `L_max_low` dominates `b0 + r0 * t`. -/
theorem strict_priority_delay_bound
    (t b0 r0 C d_max theta L_max_low : Int)
    (alpha1 alpha2 : Int → Int)
    (ht : 0 ≤ t)
    (hr : r0 ≤ C)
    (hbw : b0 + L_max_low ≤ C * (d_max - theta)) :
    b0 + r0 * t ≤ C * (t + d_max - theta) - L_max_low ∧
    0 ≤ C * (t + d_max - theta) - L_max_low - (b0 + r0 * t) := by
  have h := horizontal_deviation_bound t b0 r0 C d_max theta L_max_low alpha1 alpha2 ht hr hbw
  exact ⟨h, by omega⟩

/-- Exact tightness at `t = 0`: when `C * (d_max - theta) = b0 + L_max_low`,
    the bound holds with equality at `t = 0`. -/
theorem horizontal_deviation_tight_at_zero
    (b0 C d_max theta L_max_low : Int)
    (heq : C * (d_max - theta) = b0 + L_max_low) :
    b0 = C * (0 + d_max - theta) - L_max_low := by
  have h0 : 0 + d_max - theta = d_max - theta := by omega
  rw [h0, heq]
  omega

/-- Microsecond-scaled ceiling formula matching `zcrudp_mixed_sched_wc_delay_us`:
    if `C > 0`, `0 <= b0`, `0 <= L_max_low`, and
    `d_us >= theta_us + ((b0 + L_max_low) * 1000000 + C - 1) / C`,
    then `C * (d_us - theta_us) >= (b0 + L_max_low) * 1000000` and the
    microsecond-scaled horizontal deviation inequality holds for all `t >= 0`. -/
theorem wc_delay_ceil_sound
    (t b0 r0 C d_us theta_us L_max_low : Int)
    (ht : 0 ≤ t)
    (hC : 0 < C)
    (hr : r0 ≤ C)
    (hd : theta_us + ((b0 + L_max_low) * 1000000 + C - 1) / C ≤ d_us) :
    (b0 + L_max_low) * 1000000 ≤ C * (d_us - theta_us) ∧
    b0 * 1000000 + r0 * t ≤ C * (t + d_us - theta_us) - L_max_low * 1000000 := by
  have hq_le : ((b0 + L_max_low) * 1000000 + C - 1) / C ≤ d_us - theta_us := by
    omega
  have hC_nonneg : 0 ≤ C := by omega
  have hmul_le :
      C * (((b0 + L_max_low) * 1000000 + C - 1) / C) ≤ C * (d_us - theta_us) :=
    Int.mul_le_mul_of_nonneg_left hq_le hC_nonneg
  have hdiv_rem :
      C * (((b0 + L_max_low) * 1000000 + C - 1) / C) +
      ((b0 + L_max_low) * 1000000 + C - 1) % C =
      (b0 + L_max_low) * 1000000 + C - 1 :=
    Int.mul_ediv_add_emod ((b0 + L_max_low) * 1000000 + C - 1) C
  have hrem_lt : ((b0 + L_max_low) * 1000000 + C - 1) % C < C :=
    Int.emod_lt_of_pos ((b0 + L_max_low) * 1000000 + C - 1) hC
  have hnum_le_Cq :
      (b0 + L_max_low) * 1000000 ≤
      C * (((b0 + L_max_low) * 1000000 + C - 1) / C) := by
    omega
  have hadd : b0 * 1000000 + L_max_low * 1000000 = (b0 + L_max_low) * 1000000 := by
    rw [Int.add_mul]
  have hbw : b0 * 1000000 + L_max_low * 1000000 ≤ C * (d_us - theta_us) := by
    omega
  refine ⟨by omega, ?_⟩
  exact horizontal_deviation_bound t (b0 * 1000000) r0 C d_us theta_us
    (L_max_low * 1000000) (fun _ => 0) (fun _ => 0) ht hr hbw

/-! ## 2. Token-Reserve Isolation -/

structure SchedTokens where
  tokens : Int
  crit_reserve : Int
  max_tokens : Int
  deriving Repr

def SchedValid (s : SchedTokens) : Prop :=
  0 ≤ s.crit_reserve ∧ s.crit_reserve ≤ s.max_tokens

def ReserveInvariant (s : SchedTokens) : Prop :=
  s.crit_reserve ≤ s.tokens

def canSendCrit (s : SchedTokens) (pkt_bytes : Int) : Prop :=
  0 ≤ pkt_bytes ∧ pkt_bytes ≤ s.tokens

def canSendLow (s : SchedTokens) (pkt_bytes : Int) : Prop :=
  0 ≤ pkt_bytes ∧ pkt_bytes + s.crit_reserve ≤ s.tokens

def sendCrit (s : SchedTokens) (pkt_bytes : Int) : SchedTokens :=
  { s with tokens := s.tokens - pkt_bytes }

def sendLow (s : SchedTokens) (pkt_bytes : Int) : SchedTokens :=
  { s with tokens := s.tokens - pkt_bytes }

def refillTokens (s : SchedTokens) (added : Int) : SchedTokens :=
  let next := if s.tokens + added ≤ s.max_tokens then s.tokens + added else s.max_tokens
  { s with tokens := next }

inductive LowOrRefillOp where
  | sendLow (pkt_bytes : Int)
  | refill (added : Int)

def opAdmissible (s : SchedTokens) : LowOrRefillOp → Prop
  | .sendLow pkt => canSendLow s pkt
  | .refill added => 0 ≤ added

def applyOp (s : SchedTokens) : LowOrRefillOp → SchedTokens
  | .sendLow pkt => sendLow s pkt
  | .refill added => refillTokens s added

def traceAdmissible : SchedTokens → List LowOrRefillOp → Prop
  | _, [] => True
  | s, op :: rest => opAdmissible s op ∧ traceAdmissible (applyOp s op) rest

def runTrace : SchedTokens → List LowOrRefillOp → SchedTokens
  | s, [] => s
  | s, op :: rest => runTrace (applyOp s op) rest

theorem low_send_preserves_reserve
    (s : SchedTokens) (pkt_bytes : Int)
    (hguard : canSendLow s pkt_bytes) :
    ReserveInvariant (sendLow s pkt_bytes) := by
  rcases hguard with ⟨_, htok⟩
  change s.crit_reserve ≤ s.tokens - pkt_bytes
  omega

theorem refill_preserves_reserve
    (s : SchedTokens) (added : Int)
    (hvalid : SchedValid s)
    (hres : ReserveInvariant s)
    (hadd : 0 ≤ added) :
    ReserveInvariant (refillTokens s added) := by
  rcases hvalid with ⟨_, hmax⟩
  unfold ReserveInvariant refillTokens
  dsimp only
  by_cases hcap : s.tokens + added ≤ s.max_tokens
  · simp only [hcap, ↓reduceIte]
    unfold ReserveInvariant at hres
    omega
  · simp only [hcap, ↓reduceIte]
    exact hmax

/-- Token-reserve isolation across arbitrary sequences of Class 1/2 transmissions
    and token refills: `tokens >= crit_reserve` is strictly invariant. -/
theorem token_reserve_isolation
    (ops : List LowOrRefillOp) (s : SchedTokens)
    (hvalid : SchedValid s)
    (hres : ReserveInvariant s)
    (hadm : traceAdmissible s ops) :
    ReserveInvariant (runTrace s ops) ∧ SchedValid (runTrace s ops) := by
  induction ops generalizing s with
  | nil =>
    exact ⟨hres, hvalid⟩
  | cons op rest ih =>
    rcases hadm with ⟨hop, hrest⟩
    cases op with
    | sendLow pkt =>
      have hres' : ReserveInvariant (sendLow s pkt) := low_send_preserves_reserve s pkt hop
      have hvalid' : SchedValid (sendLow s pkt) := hvalid
      exact ih (sendLow s pkt) hvalid' hres' hrest
    | refill added =>
      have hres' : ReserveInvariant (refillTokens s added) :=
        refill_preserves_reserve s added hvalid hres hop
      have hvalid' : SchedValid (refillTokens s added) := hvalid
      exact ih (refillTokens s added) hvalid' hres' hrest

theorem runTrace_crit_reserve (ops : List LowOrRefillOp) (s : SchedTokens) :
    (runTrace s ops).crit_reserve = s.crit_reserve := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | sendLow pkt => exact ih (sendLow s pkt)
    | refill added => exact ih (refillTokens s added)

/-- Non-starvation of Class 0: whenever `pkt_bytes <= crit_burst <= crit_reserve`,
    Class 0 admission is always available after any Class 1/2 trace. -/
theorem crit_never_blocked_by_low
    (ops : List LowOrRefillOp) (s : SchedTokens)
    (crit_burst pkt_bytes : Int)
    (hvalid : SchedValid s)
    (hres : ReserveInvariant s)
    (hadm : traceAdmissible s ops)
    (hpkt : 0 ≤ pkt_bytes)
    (hburst : pkt_bytes ≤ crit_burst)
    (hcfg : crit_burst ≤ s.crit_reserve) :
    canSendCrit (runTrace s ops) pkt_bytes := by
  have hinv := (token_reserve_isolation ops s hvalid hres hadm).1
  unfold ReserveInvariant at hinv
  have hcr : (runTrace s ops).crit_reserve = s.crit_reserve := runTrace_crit_reserve ops s
  refine ⟨hpkt, ?_⟩
  omega

/-! ## 3. Optimal Frame-Drop Soundness & 32-Bit Wrap Safety -/

/-- Optimal frame-drop soundness (work/deadline bound):
    if remaining frame bytes `K_rem * L_slice * 10^6 > (D - t_now) * C`,
    then any causal rate-`<= C` schedule transmitting `tx_scaled <= (D - t_now) * C`
    strictly fails to reach the remaining work by deadline `D`. -/
theorem optimal_frame_drop_soundness
    (K_rem L_slice D t_now C tx_scaled : Int)
    (hdrop : K_rem * L_slice * 1000000 > (D - t_now) * C)
    (hcausal : tx_scaled ≤ (D - t_now) * C) :
    tx_scaled < K_rem * L_slice * 1000000 := by
  omega

/-- Deadline already expired (`D <= t_now`) with positive remaining work and
    non-negative link rate immediately satisfies the frame-drop infeasibility condition. -/
theorem expired_deadline_infeasible
    (K_rem L_slice D t_now C tx_scaled : Int)
    (hK : 0 < K_rem)
    (hL : 0 < L_slice)
    (hC : 0 ≤ C)
    (hexp : D ≤ t_now)
    (hcausal : tx_scaled ≤ (D - t_now) * C) :
    tx_scaled < K_rem * L_slice * 1000000 := by
  have hnonpos_dt : D - t_now ≤ 0 := by omega
  have hmul_nonpos : (D - t_now) * C ≤ 0 := by
    have hneg : 0 ≤ (t_now - D) * C := Int.mul_nonneg (by omega) hC
    have heq : (D - t_now) * C = -((t_now - D) * C) := by
      have hsub : D - t_now = -(t_now - D) := by omega
      rw [hsub, Int.neg_mul]
    omega
  have hKL_pos : 0 < K_rem * L_slice := Int.mul_pos hK hL
  have hwork_pos : 0 < K_rem * L_slice * 1000000 := Int.mul_pos hKL_pos (by omega)
  omega

/-- Loss-exhaustion soundness: if `lost_chunks > parity_margin`, the remaining
    recoverable chunks are strictly below the MDS recovery threshold
    `total_chunks - parity_margin`. -/
theorem loss_exhaustion_soundness
    (total_chunks lost_chunks parity_margin : Int)
    (hlost : lost_chunks > parity_margin) :
    total_chunks - lost_chunks < total_chunks - parity_margin := by
  omega

/-- 32-bit serial `frame_id_after` comparator matching C11
    `uint32_t d = a - b; return d != 0U && d < 0x80000000U;`. -/
def frameIdAfter (a b : Nat) : Prop :=
  let a32 := a % 4294967296
  let b32 := b % 4294967296
  let d := (a32 + 4294967296 - b32) % 4294967296
  d ≠ 0 ∧ d < 2147483648

theorem frameIdAfter_irrefl (a : Nat) : ¬ frameIdAfter a a := by
  unfold frameIdAfter
  dsimp only
  have hmod : a % 4294967296 < 4294967296 := Nat.mod_lt a (by omega)
  have h0 : (a % 4294967296 + 4294967296 - a % 4294967296) % 4294967296 = 0 := by
    omega
  intro ⟨hne, _⟩
  exact hne h0

theorem frameIdAfter_asym (a b : Nat) :
    frameIdAfter a b → ¬ frameIdAfter b a := by
  unfold frameIdAfter
  dsimp only
  intro ⟨hab_ne, hab_lt⟩ ⟨hba_ne, hba_lt⟩
  have ha : a % 4294967296 < 4294967296 := Nat.mod_lt a (by omega)
  have hb : b % 4294967296 < 4294967296 := Nat.mod_lt b (by omega)
  omega

/-! ## 4. Axiom Audit -/

#print axioms horizontal_deviation_bound
#print axioms strict_priority_delay_bound
#print axioms horizontal_deviation_tight_at_zero
#print axioms wc_delay_ceil_sound
#print axioms token_reserve_isolation
#print axioms crit_never_blocked_by_low
#print axioms optimal_frame_drop_soundness
#print axioms expired_deadline_infeasible
#print axioms loss_exhaustion_soundness
#print axioms frameIdAfter_irrefl
#print axioms frameIdAfter_asym

#print axioms low_send_preserves_reserve
#print axioms refill_preserves_reserve
#print axioms runTrace_crit_reserve

end ZcrudpMixedScheduler
