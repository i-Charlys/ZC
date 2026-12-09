/-!
# ZcvidJevMorCert.lean — Wave 4 Flagship 1 Formal Verification
# Jev-Style Calibrated System-1 Decisions + Mixture-of-Recursions (MoR) Zero-Malloc Engine
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies 14 core mathematical invariants of `csrc/zcvid_jev_mor.h`:
  1. `jev_choice_conf_bounds`             — Normalized `ZcJevChoice` confidence stays in `[0, Q]`
  2. `jev_choice_conf_uniform_zero`       — Exact uniform distribution yields `conf = 0`
  3. `jev_choice_conf_onehot_max`         — One-hot distribution yields `conf = Q`
  4. `jev_choice_conf_monotone`           — Choice confidence is monotone non-decreasing in `p_max`
  5. `jev_noul_conf_bounds_and_symmetry`  — `ZcJevNoul` confidence `|2p - Q| <= Q` and symmetric `conf(p) = conf(Q - p)`
  6. `jev_noul_conf_extrema`              — `ZcJevNoul` extrema: `conf(Q/2) = 0`, `conf(0) = Q`, `conf(Q) = Q`
  7. `jev_score_dispersion_bounds`        — Popoviciu exact integer variance bound: `0 <= dispersion <= Q` and `0 <= conf <= Q`
  8. `jev_score_adjacent_lt_extreme`      — Adjacent ordinal hesitation penalized strictly less than extreme split (`K >= 3`)
  9. `jev_brier_strictly_proper`          — Strictly Proper Brier Score Theorem: `E[L(p, q)] - E[L(p, p)] = Q*(q - p)^2`
 10. `jev_ece_bounds_and_zero_calibrated` — Exact integer ECE lies in `[0, Q]` and vanishes iff every bin is calibrated
 11. `jev_gate_monotonicity`              — System-1/System-2 escalation gate monotonicity in confidence and threshold
 12. `mor_active_tokens_monotone`         — Bitmask compaction monotonicity: `active(r + 1) <= active(r) <= seq_len`
 13. `mor_kv_cache_compression_bound`     — MoR compacted KV writes & depth-1 KV sharing exact compression bounds
 14. `mor_shared_weight_footprint_reduction` — Shared-weight recursion `W <= R * W` and exact 4x reduction at `R = 4`
-/

namespace ZcvidJevMorCert

/-! ## Section 1: ZcJevChoice — Normalized n-Way Calibrated Confidence -/

/-- Exact Q16 integer normalized choice confidence matching `zc_jev_choice_from_probs`:
    `conf = (n * p_max - Q) / (n - 1)` for `n >= 2`. -/
def choiceConf (n pMax Q : Nat) : Nat :=
  (n * pMax - Q) / (n - 1)

/-- Theorem 1 (`jev_choice_conf_bounds`):
    For any `n >= 2`, scale `Q > 0`, and `pMax` satisfying `pMax <= Q` and `Q <= n * pMax`
    (the pigeonhole bound whenever `n` probabilities sum to `Q`),
    `0 <= choiceConf n pMax Q <= Q`. -/
theorem jev_choice_conf_bounds (n pMax Q : Nat) (hn : n ≥ 2) (hp : pMax ≤ Q) :
    choiceConf n pMax Q ≤ Q := by
  unfold choiceConf
  have hnm1 : n - 1 > 0 := by omega
  have hmul : n * pMax ≤ n * Q := Nat.mul_le_mul_left n hp
  have hsub : n * pMax - Q ≤ (n - 1) * Q := by
    have hnq : n * Q = (n - 1) * Q + Q := by
      have h1 : n = (n - 1) + 1 := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  exact (Nat.div_le_iff_le_mul_add_pred hnm1).2 (by
    have hcomm : Q * (n - 1) = (n - 1) * Q := Nat.mul_comm Q (n - 1)
    omega)

/-- Theorem 2 (`jev_choice_conf_uniform_zero`):
    Under an exact uniform distribution (`n * pMax = Q`), `choiceConf n pMax Q = 0`. -/
theorem jev_choice_conf_uniform_zero (n pMax Q : Nat) (hunif : n * pMax = Q) :
    choiceConf n pMax Q = 0 := by
  unfold choiceConf
  rw [hunif, Nat.sub_self, Nat.zero_div]

/-- Theorem 3 (`jev_choice_conf_onehot_max`):
    Under a one-hot distribution (`pMax = Q`, `n >= 2`), `choiceConf n Q Q = Q`. -/
theorem jev_choice_conf_onehot_max (n Q : Nat) (hn : n ≥ 2) :
    choiceConf n Q Q = Q := by
  unfold choiceConf
  have hnm1 : n - 1 > 0 := by omega
  have hsub : n * Q - Q = Q * (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n * Q = (n - 1) * Q + Q := by
      conv => lhs; rw [h1]
      rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm Q (n - 1)]
    omega
  rw [hsub, Nat.mul_div_cancel Q hnm1]

/-- Theorem 4 (`jev_choice_conf_monotone`):
    `choiceConf` is monotone non-decreasing in `pMax`: `p1 <= p2 -> choiceConf n p1 Q <= choiceConf n p2 Q`. -/
theorem jev_choice_conf_monotone (n p1 p2 Q : Nat) (hle : p1 ≤ p2) :
    choiceConf n p1 Q ≤ choiceConf n p2 Q := by
  unfold choiceConf
  have hmul : n * p1 ≤ n * p2 := Nat.mul_le_mul_left n hle
  have hsub : n * p1 - Q ≤ n * p2 - Q := Nat.sub_le_sub_right hmul Q
  exact Nat.div_le_div_right hsub

/-! ## Section 2: ZcJevNoul — Binary Calibrated Probability & Symmetric Confidence -/

/-- Exact integer Noul confidence `|2 * p - Q|` matching `zc_jev_noul_from_prob`. -/
def noulConf (p Q : Nat) : Nat :=
  if 2 * p ≥ Q then 2 * p - Q else Q - 2 * p

/-- Theorem 5 (`jev_noul_conf_bounds_and_symmetry`):
    For any `p <= Q`:
      1. `noulConf p Q <= Q`
      2. Symmetry around `Q/2`: `noulConf p Q = noulConf (Q - p) Q`. -/
theorem jev_noul_conf_bounds_and_symmetry (p Q : Nat) (hp : p ≤ Q) :
    noulConf p Q ≤ Q ∧ noulConf p Q = noulConf (Q - p) Q := by
  unfold noulConf
  by_cases h1 : 2 * p ≥ Q
  · by_cases h2 : 2 * (Q - p) ≥ Q
    · simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [h1, h2, ↓reduceIte]
      omega
  · by_cases h2 : 2 * (Q - p) ≥ Q
    · simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [h1, h2, ↓reduceIte]
      omega

/-- Theorem 6 (`jev_noul_conf_extrema`):
    For `Q = 2 * H` (e.g., `Q = 65536, H = 32768`):
      1. Maximum uncertainty at `p = H`: `noulConf H (2 * H) = 0`
      2. Certain false at `p = 0`: `noulConf 0 (2 * H) = 2 * H`
      3. Certain true at `p = 2 * H`: `noulConf (2 * H) (2 * H) = 2 * H`. -/
theorem jev_noul_conf_extrema (H : Nat) :
    noulConf H (2 * H) = 0 ∧
    noulConf 0 (2 * H) = 2 * H ∧
    noulConf (2 * H) (2 * H) = 2 * H := by
  unfold noulConf
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · split <;> omega

/-! ## Section 3: ZcJevScore — Ordinal Rubric Exact Popoviciu Dispersion & Confidence -/

/-- Sum of probabilities `sum_i p_i`. -/
def sumProbs : List Nat → Nat
  | [] => 0
  | p :: ps => p + sumProbs ps

/-- First moment `sum_{k} k * p_k` starting from index `idx`. -/
def sumLinAux (idx : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => idx * p + sumLinAux (idx + 1) ps

/-- Second moment `sum_{k} k^2 * p_k` starting from index `idx`. -/
def sumSqAux (idx : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => idx * idx * p + sumSqAux (idx + 1) ps

/-- Exact integer Cauchy-Schwarz & Popoviciu moment helper:
    For all `k in [idx, m]`, `k * k * p <= m * (k * p)`. -/
private theorem sumSq_le_max_mul_sumLin (idx m : Nat) (ps : List Nat)
    (hbound : idx + ps.length ≤ m + 1) :
    sumSqAux idx ps ≤ m * sumLinAux idx ps := by
  induction ps generalizing idx with
  | nil =>
    simp [sumSqAux, sumLinAux]
  | cons p rest ih =>
    simp only [sumSqAux, sumLinAux]
    have hlen : (p :: rest).length = rest.length + 1 := rfl
    have hidx : idx ≤ m := by omega
    have hnext : idx + 1 + rest.length ≤ m + 1 := by omega
    have hrest := ih (idx + 1) hnext
    have hhead : idx * idx * p ≤ m * (idx * p) := by
      have h1 : idx * idx ≤ m * idx := Nat.mul_le_mul_right idx hidx
      have h2 : idx * idx * p ≤ m * idx * p := Nat.mul_le_mul_right p h1
      rw [Nat.mul_assoc m idx p] at h2
      exact h2
    rw [Nat.mul_add]
    exact Nat.add_le_add hhead hrest

/-- Exact integer Cauchy-Schwarz on moments over `Int`:
    `(sumLinAux idx ps)^2 <= (sumProbs ps) * (sumSqAux idx ps)`. -/
private theorem cauchy_schwarz_moments (idx : Nat) (ps : List Nat) :
    ((sumLinAux idx ps : Int) * (sumLinAux idx ps : Int)) ≤
    ((sumProbs ps : Int) * (sumSqAux idx ps : Int)) := by
  induction ps generalizing idx with
  | nil =>
    simp [sumLinAux, sumProbs, sumSqAux]
  | cons p rest ih =>
    simp only [sumLinAux, sumProbs, sumSqAux]
    have hih := ih (idx + 1)
    let k : Int := (idx : Int)
    let a : Int := (p : Int)
    let S : Int := (sumProbs rest : Int)
    let L : Int := (sumLinAux (idx + 1) rest : Int)
    let Q2 : Int := (sumSqAux (idx + 1) rest : Int)
    have ha : a ≥ 0 := Int.natCast_nonneg p
    have hS : S ≥ 0 := Int.natCast_nonneg (sumProbs rest)
    have hsq_nonneg : (k * S - L) * (k * S - L) ≥ 0 := by
      by_cases hsign : k * S - L ≥ 0
      · exact Int.mul_nonneg hsign hsign
      · have hneg : -(k * S - L) ≥ 0 := by omega
        have hpos := Int.mul_nonneg hneg hneg
        have heq : (-(k * S - L)) * (-(k * S - L)) = (k * S - L) * (k * S - L) := by
          rw [Int.neg_mul_neg]
        omega
    -- Wait: cross term is a * (k^2 * S + Q2 - 2 * k * L).
    -- Since S * Q2 >= L^2, we prove directly:
    -- S * (k^2 * S + Q2 - 2 * k * L) = (k * S - L)^2 + (S * Q2 - L^2) >= 0.
    -- Handle S = 0 vs S > 0 cleanly!
    have hcross : a * (k * k * S + Q2 - 2 * k * L) ≥ 0 := by
      by_cases hS0 : S = 0
      · -- If sumProbs rest = 0, then every element of rest is 0, so L = 0 and Q2 = 0.
        have hrest_zero : ∀ (j : Nat) (xs : List Nat), sumProbs xs = 0 →
            sumLinAux j xs = 0 ∧ sumSqAux j xs = 0 := by
          intro j xs hzs
          induction xs generalizing j with
          | nil => exact ⟨rfl, rfl⟩
          | cons y ys ihy =>
            simp only [sumProbs] at hzs
            have hy0 : y = 0 := by omega
            have hys0 : sumProbs ys = 0 := by omega
            have hrec := ihy (j + 1) hys0
            simp only [sumLinAux, sumSqAux, hy0, hrec.1, hrec.2]
            exact ⟨by omega, by omega⟩
        have hsum0 : sumProbs rest = 0 := by
          change (sumProbs rest : Int) = 0 at hS0
          omega
        have hzr := hrest_zero (idx + 1) rest hsum0
        have hL0 : L = 0 := by change (sumLinAux (idx + 1) rest : Int) = 0; rw [hzr.1]; rfl
        have hQ0 : Q2 = 0 := by change (sumSqAux (idx + 1) rest : Int) = 0; rw [hzr.2]; rfl
        rw [hS0, hL0, hQ0]
        omega
      · have hSpos : S > 0 := by omega
        have hmul_nonneg : S * (k * k * S + Q2 - 2 * k * L) ≥ 0 := by
          have hid : S * (k * k * S + Q2 - 2 * k * L) =
              (k * S - L) * (k * S - L) + (S * Q2 - L * L) := by
            rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
            have t1 : S * (k * k * S) = k * S * (k * S) := by
              calc S * (k * k * S)
                _ = k * k * S * S := by rw [Int.mul_comm S (k * k * S)]
                _ = k * (k * S) * S := by rw [Int.mul_assoc k k S]
                _ = k * (S * k) * S := by rw [Int.mul_comm k S]
                _ = k * S * k * S := by rw [← Int.mul_assoc k S k]
                _ = k * S * (k * S) := by rw [Int.mul_assoc (k * S) k S]
            have t2 : S * (2 * k * L) = k * S * L + L * (k * S) := by
              have h2 : (2 : Int) * k = k + k := by omega
              rw [h2, Int.add_mul, Int.mul_add]
              have s1 : S * (k * L) = k * S * L := by
                rw [← Int.mul_assoc, Int.mul_comm S k]
              have s2 : S * (k * L) = L * (k * S) := by
                rw [s1, Int.mul_comm (k * S) L]
              omega
            omega
          have hih' : S * Q2 - L * L ≥ 0 := by
            change (sumProbs rest : Int) * (sumSqAux (idx + 1) rest : Int) -
                   (sumLinAux (idx + 1) rest : Int) * (sumLinAux (idx + 1) rest : Int) ≥ 0
            omega
          omega
        have hinner : k * k * S + Q2 - 2 * k * L ≥ 0 := by
          by_cases hneg : k * k * S + Q2 - 2 * k * L ≥ 0
          · exact hneg
          · have hlt : k * k * S + Q2 - 2 * k * L < 0 := by omega
            have hneg_prod : S * (k * k * S + Q2 - 2 * k * L) < 0 := by
              have hp1 : S * (-(k * k * S + Q2 - 2 * k * L)) > 0 :=
                Int.mul_pos hSpos (by omega)
              rw [Int.mul_neg] at hp1
              omega
            omega
        exact Int.mul_nonneg ha hinner
    -- Expand (a + S)*(k^2*a + Q2) - (k*a + L)^2 = a*(k^2*S + Q2 - 2*k*L) + (S*Q2 - L^2)
    have hcast_lhs : ((idx * p + sumLinAux (idx + 1) rest : Nat) : Int) = k * a + L := by
      simp [k, a, L]
    have hcast_s : ((p + sumProbs rest : Nat) : Int) = a + S := by
      simp [a, S]
    have hcast_q : ((idx * idx * p + sumSqAux (idx + 1) rest : Nat) : Int) = k * k * a + Q2 := by
      simp [k, a, Q2]
    rw [hcast_lhs, hcast_s, hcast_q]
    have hexpand :
        (a + S) * (k * k * a + Q2) - (k * a + L) * (k * a + L) =
        a * (k * k * S + Q2 - 2 * k * L) + (S * Q2 - L * L) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
          Int.mul_sub, Int.mul_add]
      have e1 : a * (k * k * a) = k * a * (k * a) := by
        calc a * (k * k * a)
          _ = k * k * a * a := by rw [Int.mul_comm a (k * k * a)]
          _ = k * (k * a) * a := by rw [Int.mul_assoc k k a]
          _ = k * (a * k) * a := by rw [Int.mul_comm k a]
          _ = k * a * k * a := by rw [← Int.mul_assoc k a k]
          _ = k * a * (k * a) := by rw [Int.mul_assoc (k * a) k a]
      have e2 : S * (k * k * a) = a * (k * k * S) := by
        rw [Int.mul_comm S (k * k * a), Int.mul_assoc (k * k) a S, Int.mul_comm a S,
            ← Int.mul_assoc, Int.mul_comm (k * k * S) a]
      have e3 : a * (2 * k * L) = k * a * L + L * (k * a) := by
        have h2 : (2 : Int) * k = k + k := by omega
        rw [h2, Int.add_mul, Int.mul_add]
        have s1 : a * (k * L) = k * a * L := by
          rw [← Int.mul_assoc, Int.mul_comm a k]
        have s2 : a * (k * L) = L * (k * a) := by
          rw [s1, Int.mul_comm (k * a) L]
        omega
      omega
    have hih' : S * Q2 - L * L ≥ 0 := by
      change (sumProbs rest : Int) * (sumSqAux (idx + 1) rest : Int) -
             (sumLinAux (idx + 1) rest : Int) * (sumLinAux (idx + 1) rest : Int) ≥ 0
      omega
    omega

/-- Exact integer Popoviciu dispersion in Q16 matching `zc_jev_score_from_probs`:
    `dispersion = (4 * (Q * sumSq - sumLin^2)) / ((K - 1)^2 * Q)`. -/
def scoreDispersion (ps : List Nat) (Q : Nat) : Nat :=
  let K := ps.length
  let s1 := sumLinAux 0 ps
  let s2 := sumSqAux 0 ps
  let varNum := Q * s2 - s1 * s1
  (4 * varNum) / ((K - 1) * (K - 1) * Q)

/-- Theorem 7 (`jev_score_dispersion_bounds`):
    For any ordinal distribution `ps` over `K >= 2` levels summing to `Q > 0`:
      1. `sumLin^2 <= Q * sumSq` (exact variance numerator is non-negative, zero underflow)
      2. `4 * (Q * sumSq - sumLin^2) <= (K - 1)^2 * Q^2` (exact integer Popoviciu inequality)
      3. `scoreDispersion ps Q <= Q` (normalized dispersion in `[0, Q]`, hence `conf = Q - disp` in `[0, Q]`). -/
theorem jev_score_dispersion_bounds (ps : List Nat) (Q : Nat)
    (hK : ps.length ≥ 2) (hQ : Q > 0) (hsum : sumProbs ps = Q) :
    let K := ps.length
    let s1 := sumLinAux 0 ps
    let s2 := sumSqAux 0 ps
    s1 * s1 ≤ Q * s2 ∧
    4 * (Q * s2 - s1 * s1) ≤ (K - 1) * (K - 1) * Q * Q ∧
    scoreDispersion ps Q ≤ Q := by
  intro K s1 s2
  have hcs_int := cauchy_schwarz_moments 0 ps
  rw [hsum] at hcs_int
  have hcs : s1 * s1 ≤ Q * s2 := by
    have h1 : ((s1 * s1 : Nat) : Int) ≤ ((Q * s2 : Nat) : Int) := by
      simpa [s1, s2] using hcs_int
    omega
  have hpop_lin : s2 ≤ (K - 1) * s1 := by
    have hb : 0 + ps.length ≤ (K - 1) + 1 := by omega
    exact sumSq_le_max_mul_sumLin 0 (K - 1) ps hb
  have hpop : 4 * (Q * s2 - s1 * s1) ≤ (K - 1) * (K - 1) * Q * Q := by
    have hstep1 : Q * s2 ≤ Q * ((K - 1) * s1) := Nat.mul_le_mul_left Q hpop_lin
    -- Work in Int: ((K-1)*Q - 2*s1)^2 >= 0 => 4*Q*(K-1)*s1 - 4*s1^2 <= (K-1)^2 * Q^2
    let m : Int := ((K - 1 : Nat) : Int)
    let qi : Int := (Q : Int)
    let li : Int := (s1 : Int)
    have hsq : (m * qi - 2 * li) * (m * qi - 2 * li) ≥ 0 := by
      by_cases hs : m * qi - 2 * li ≥ 0
      · exact Int.mul_nonneg hs hs
      · have hneg : -(m * qi - 2 * li) ≥ 0 := by omega
        have hp := Int.mul_nonneg hneg hneg
        rw [Int.neg_mul_neg] at hp
        exact hp
    have hexp : (m * qi - 2 * li) * (m * qi - 2 * li) =
        m * m * qi * qi - 4 * qi * (m * li) + 4 * (li * li) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : m * qi * (m * qi) = m * m * qi * qi := by
        rw [← Int.mul_assoc, Int.mul_assoc m qi m, Int.mul_comm qi m, ← Int.mul_assoc]
      have e2 : m * qi * (2 * li) + 2 * li * (m * qi) = 4 * qi * (m * li) := by
        have r1 : m * qi * (2 * li) = 2 * qi * (m * li) := by
          calc m * qi * (2 * li)
            _ = (2 * li) * (m * qi) := Int.mul_comm (m * qi) (2 * li)
            _ = 2 * (li * (m * qi)) := Int.mul_assoc 2 li (m * qi)
            _ = 2 * (qi * (m * li)) := by
                  rw [Int.mul_comm m qi, ← Int.mul_assoc li qi m, Int.mul_comm li qi,
                      Int.mul_assoc qi li m, Int.mul_comm li m]
            _ = 2 * qi * (m * li) := (Int.mul_assoc 2 qi (m * li)).symm
        have r2 : 2 * li * (m * qi) = 2 * qi * (m * li) := by
          calc 2 * li * (m * qi)
            _ = 2 * (li * (m * qi)) := Int.mul_assoc 2 li (m * qi)
            _ = 2 * (qi * (m * li)) := by
                  rw [Int.mul_comm m qi, ← Int.mul_assoc li qi m, Int.mul_comm li qi,
                      Int.mul_assoc qi li m, Int.mul_comm li m]
            _ = 2 * qi * (m * li) := (Int.mul_assoc 2 qi (m * li)).symm
        have h4 : (4 : Int) * qi * (m * li) = 2 * qi * (m * li) + 2 * qi * (m * li) := by
          have h22 : (4 : Int) * qi = 2 * qi + 2 * qi := by omega
          rw [h22, Int.add_mul]
        omega
      have e3 : 2 * li * (2 * li) = 4 * (li * li) := by
        rw [Int.mul_assoc 2 li (2 * li), Int.mul_comm li (2 * li),
            Int.mul_assoc 2 li li, ← Int.mul_assoc]
        omega
      omega
    have hint_bound : 4 * qi * (m * li) - 4 * (li * li) ≤ m * m * qi * qi := by omega
    have hnat_bound : 4 * (Q * ((K - 1) * s1)) - 4 * (s1 * s1) ≤ (K - 1) * (K - 1) * Q * Q := by
      have hcast_a : ((4 * (Q * ((K - 1) * s1)) : Nat) : Int) = 4 * qi * (m * li) := by
        simp [m, qi, li, Int.mul_assoc]
      have hcast_b : ((4 * (s1 * s1) : Nat) : Int) = 4 * (li * li) := by
        simp [li]
      have hcast_c : (((K - 1) * (K - 1) * Q * Q : Nat) : Int) = m * m * qi * qi := by
        simp [m, qi, Int.mul_assoc]
      omega
    have h4 : 4 * (Q * s2 - s1 * s1) = 4 * (Q * s2) - 4 * (s1 * s1) := Nat.mul_sub_left_distrib 4 (Q * s2) (s1 * s1)
    have h4le : 4 * (Q * s2) ≤ 4 * (Q * ((K - 1) * s1)) := Nat.mul_le_mul_left 4 hstep1
    omega
  have hdisp_le : scoreDispersion ps Q ≤ Q := by
    unfold scoreDispersion
    have hden_pos : (K - 1) * (K - 1) * Q > 0 := by
      have hkm1 : K - 1 > 0 := by omega
      have hsq : (K - 1) * (K - 1) > 0 := Nat.mul_pos hkm1 hkm1
      exact Nat.mul_pos hsq hQ
    exact (Nat.div_le_iff_le_mul_add_pred hden_pos).2 (Nat.le_trans hpop (Nat.le_add_right _ _))
  exact ⟨hcs, hpop, hdisp_le⟩

/-- Theorem 8 (`jev_score_adjacent_lt_extreme`):
    For an ordinal rubric with `K >= 3` levels and even scale `Q = 2 * H` (`H > 0`),
    an adjacent 50/50 split `{j, j+1}` has variance numerator `H^2` (`4 * var = Q^2`),
    whereas an extreme 50/50 split `{0, K-1}` has variance numerator `(K-1)^2 * H^2`
    (`4 * var = (K-1)^2 * Q^2`), so the adjacent dispersion is strictly smaller than
    the extreme dispersion (`disp_adj < disp_ext = Q`). -/
theorem jev_score_adjacent_lt_extreme (K j H : Nat) (hK : K ≥ 3) (hH : H > 0) :
    let Q := 2 * H
    let varAdj := Q * (j * j * H + (j + 1) * (j + 1) * H) -
                  (j * H + (j + 1) * H) * (j * H + (j + 1) * H)
    let varExt := Q * ((K - 1) * (K - 1) * H) -
                  ((K - 1) * H) * ((K - 1) * H)
    let den := (K - 1) * (K - 1) * Q
    varAdj = H * H ∧
    varExt = (K - 1) * (K - 1) * (H * H) ∧
    (4 * varAdj) / den < (4 * varExt) / den ∧
    (4 * varExt) / den = Q := by
  intro Q varAdj varExt den
  have hQpos : Q > 0 := by omega
  have hkm1 : K - 1 ≥ 2 := by omega
  have hvarAdj : varAdj = H * H := by
    have h1 : Q * (j * j * H + (j + 1) * (j + 1) * H) =
        (4 * j * j + 4 * j + 2) * (H * H) := by
      have ha : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [ha]
      have hb : j * j * H + (j * j + 2 * j + 1) * H = (2 * j * j + 2 * j + 1) * H := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have h2j : 2 * j = j + j := by omega
        have h2jj : 2 * j * j = j * j + j * j := by rw [h2j, Nat.add_mul]
        rw [h2jj, Nat.add_mul]
        omega
      rw [hb]
      change (2 * H) * ((2 * j * j + 2 * j + 1) * H) = (4 * j * j + 4 * j + 2) * (H * H)
      have hc : (2 * H) * ((2 * j * j + 2 * j + 1) * H) =
          (2 * (2 * j * j + 2 * j + 1)) * (H * H) := by
        rw [Nat.mul_comm 2 H, Nat.mul_assoc H 2 _, ← Nat.mul_assoc 2 _ H,
            Nat.mul_comm H _, Nat.mul_assoc _ H H]
      rw [hc]
      have hd : 2 * (2 * j * j + 2 * j + 1) = 4 * j * j + 4 * j + 2 := by
        rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hd]
    have h2 : (j * H + (j + 1) * H) * (j * H + (j + 1) * H) =
        (4 * j * j + 4 * j + 1) * (H * H) := by
      have ha : j * H + (j + 1) * H = (2 * j + 1) * H := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
        have h2j : 2 * j = j + j := by omega
        rw [h2j, Nat.add_mul]
        omega
      rw [ha]
      have hb : ((2 * j + 1) * H) * ((2 * j + 1) * H) =
          ((2 * j + 1) * (2 * j + 1)) * (H * H) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc H (2 * j + 1) H, Nat.mul_comm H (2 * j + 1),
            Nat.mul_assoc (2 * j + 1) H H, ← Nat.mul_assoc]
      rw [hb]
      have hc : (2 * j + 1) * (2 * j + 1) = 4 * j * j + 4 * j + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have h4 : 2 * j * (2 * j) = 4 * j * j := by
          rw [Nat.mul_assoc 2 j (2 * j), Nat.mul_comm j (2 * j), Nat.mul_assoc 2 j j,
              ← Nat.mul_assoc 2 2 _, ← Nat.mul_assoc]
        omega
      rw [hc]
    change Q * (j * j * H + (j + 1) * (j + 1) * H) -
           (j * H + (j + 1) * H) * (j * H + (j + 1) * H) = H * H
    rw [h1, h2]
    have hsub : (4 * j * j + 4 * j + 2) * (H * H) - (4 * j * j + 4 * j + 1) * (H * H) =
        1 * (H * H) := by
      rw [← Nat.sub_mul]
      have hdiff : (4 * j * j + 4 * j + 2) - (4 * j * j + 4 * j + 1) = 1 := by omega
      rw [hdiff]
    rw [hsub, Nat.one_mul]
  have hvarExt : varExt = (K - 1) * (K - 1) * (H * H) := by
    let m := K - 1
    have h1 : Q * (m * m * H) = 2 * (m * m * (H * H)) := by
      change (2 * H) * (m * m * H) = 2 * (m * m * (H * H))
      rw [Nat.mul_assoc 2 H (m * m * H), ← Nat.mul_assoc H (m * m) H,
          Nat.mul_comm H (m * m), Nat.mul_assoc (m * m) H H]
    have h2 : (m * H) * (m * H) = m * m * (H * H) := by
      rw [Nat.mul_assoc m H (m * H), ← Nat.mul_assoc H m H,
          Nat.mul_comm H m, Nat.mul_assoc m H H, ← Nat.mul_assoc]
    change Q * (m * m * H) - (m * H) * (m * H) = m * m * (H * H)
    rw [h1, h2]
    omega
  have h4h2 : 4 * (H * H) = Q * Q := by
    change 4 * (H * H) = (2 * H) * (2 * H)
    rw [Nat.mul_assoc 2 H (2 * H), ← Nat.mul_assoc H 2 H,
        Nat.mul_comm H 2, Nat.mul_assoc 2 H H, ← Nat.mul_assoc 2 2 (H * H)]
  have hden_pos : den > 0 := by
    have hs : (K - 1) * (K - 1) > 0 := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos hs hQpos
  have hext_eq : (4 * varExt) / den = Q := by
    rw [hvarExt]
    have hnum : 4 * ((K - 1) * (K - 1) * (H * H)) = Q * den := by
      change 4 * ((K - 1) * (K - 1) * (H * H)) = Q * ((K - 1) * (K - 1) * Q)
      rw [← Nat.mul_assoc 4 ((K - 1) * (K - 1)) (H * H),
          Nat.mul_comm 4 ((K - 1) * (K - 1)),
          Nat.mul_assoc ((K - 1) * (K - 1)) 4 (H * H), h4h2,
          Nat.mul_comm ((K - 1) * (K - 1)) (Q * Q),
          Nat.mul_assoc Q Q ((K - 1) * (K - 1)),
          Nat.mul_comm Q ((K - 1) * (K - 1))]
    rw [hnum, Nat.mul_div_cancel Q hden_pos]
  have hadj_lt : (4 * varAdj) / den < Q := by
    rw [hvarAdj, h4h2]
    have hlt : Q * Q < Q * den := by
      have hkm1_sq : (K - 1) * (K - 1) ≥ 4 := by
        have hle := Nat.mul_le_mul hkm1 hkm1
        omega
      have hq_lt_den : Q < den := by
        change Q < (K - 1) * (K - 1) * Q
        have h1 : 4 * Q ≤ (K - 1) * (K - 1) * Q := Nat.mul_le_mul_right Q hkm1_sq
        omega
      exact Nat.mul_lt_mul_of_pos_left hq_lt_den hQpos
    exact (Nat.div_lt_iff_lt_mul hden_pos).2 (by rw [Nat.mul_comm]; exact hlt)
  exact ⟨hvarAdj, hvarExt, by omega, hext_eq⟩

/-! ## Section 4: Strictly Proper Brier Score Theorem (Exact Integers) -/

/-- Exact integer expected Brier loss (scaled by `Q` to remain division-free):
    For true outcome probability `p / Q` and forecast `q / Q`:
      `E[Brier(p, q)] * Q^3 = p * (Q - q)^2 + (Q - p) * q^2`. -/
def expectedBrierNum (p q Q : Int) : Int :=
  p * (Q - q) * (Q - q) + (Q - p) * q * q

private theorem int_mul_sub_sq (a b c : Int) :
    a * (b - c) * (b - c) = a * b * b - 2 * a * b * c + a * c * c := by
  rw [Int.mul_sub a b c, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have c1 : a * c * b = a * b * c := by
    rw [Int.mul_assoc, Int.mul_comm c b, ← Int.mul_assoc]
  have c2 : 2 * a * b * c = a * b * c + a * b * c := by
    have h2 : (2 : Int) * a = a + a := by omega
    rw [h2, Int.add_mul, Int.add_mul]
  omega

/-- Theorem 9 (`jev_brier_strictly_proper`):
    **Strictly Proper Scoring Rule Theorem (Exact Integers)**:
    For any scale `Q > 0`, true probability `p`, and forecast `q`:
      1. Exact Bregman-quadratic decomposition:
           `expectedBrierNum p q Q - expectedBrierNum p p Q = Q * (q - p) * (q - p)`
      2. Truthful forecast minimizes expected Brier loss:
           `expectedBrierNum p p Q <= expectedBrierNum p q Q`
      3. Strict propriety: any miscalibrated forecast `q ≠ p` incurs STRICTLY higher loss:
           `q ≠ p → expectedBrierNum p p Q < expectedBrierNum p q Q`. -/
theorem jev_brier_strictly_proper (p q Q : Int) (hQ : Q > 0) :
    expectedBrierNum p q Q - expectedBrierNum p p Q = Q * (q - p) * (q - p) ∧
    expectedBrierNum p p Q ≤ expectedBrierNum p q Q ∧
    (q ≠ p → expectedBrierNum p p Q < expectedBrierNum p q Q) := by
  have hdecomp : expectedBrierNum p q Q - expectedBrierNum p p Q = Q * (q - p) * (q - p) := by
    unfold expectedBrierNum
    have hL1 := int_mul_sub_sq p Q q
    have hL2 : (Q - p) * q * q = Q * q * q - p * q * q := by
      rw [Int.sub_mul, Int.sub_mul]
    have hR1 := int_mul_sub_sq p Q p
    have hR2 : (Q - p) * p * p = Q * p * p - p * p * p := by
      rw [Int.sub_mul, Int.sub_mul]
    have hRHS := int_mul_sub_sq Q q p
    have hcomm1 : 2 * p * Q * q = 2 * Q * q * p := by
      rw [Int.mul_assoc 2 p Q, Int.mul_comm p Q, ← Int.mul_assoc 2 Q p,
          Int.mul_assoc (2 * Q) p q, Int.mul_comm p q, ← Int.mul_assoc]
    have hcomm2 : 2 * p * Q * p = 2 * Q * p * p := by
      rw [Int.mul_assoc 2 p Q, Int.mul_comm p Q, ← Int.mul_assoc 2 Q p]
    have h2qpp : 2 * Q * p * p = Q * p * p + Q * p * p := by
      have h2 : (2 : Int) * Q = Q + Q := by omega
      rw [h2, Int.add_mul, Int.add_mul]
    rw [hL1, hL2, hR1, hR2, hRHS, hcomm1, hcomm2, h2qpp]
    omega
  have hsq_nonneg : (q - p) * (q - p) ≥ 0 := by
    by_cases hsign : q - p ≥ 0
    · exact Int.mul_nonneg hsign hsign
    · have hneg : -(q - p) ≥ 0 := by omega
      have hp := Int.mul_nonneg hneg hneg
      rw [Int.neg_mul_neg] at hp
      exact hp
  have hdiff_nonneg : Q * (q - p) * (q - p) ≥ 0 := by
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (by omega) hsq_nonneg
  refine ⟨hdecomp, by omega, ?_⟩
  intro hne
  have hsq_pos : (q - p) * (q - p) > 0 := by
    by_cases hgt : q - p > 0
    · exact Int.mul_pos hgt hgt
    · have hneg : -(q - p) > 0 := by omega
      have hp := Int.mul_pos hneg hneg
      rw [Int.neg_mul_neg] at hp
      exact hp
  have hdiff_pos : Q * (q - p) * (q - p) > 0 := by
    rw [Int.mul_assoc]
    exact Int.mul_pos hQ hsq_pos
  omega

/-! ## Section 5: Expected Calibration Error (ECE) & System-1/System-2 Gate -/

/-- Exact integer bin calibration gap `|sumConf - Q * sumAcc|`. -/
def binAbsGap (sumConf sumAcc Q : Nat) : Nat :=
  if sumConf ≥ Q * sumAcc then sumConf - Q * sumAcc else Q * sumAcc - sumConf

/-- Exact integer ECE numerator across bins `(n_b, sumConf_b, sumAcc_b)`. -/
def eceNum (Q : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, sc, sa) :: bs => binAbsGap sc sa Q + eceNum Q bs

/-- Total sample count `N = sum_b n_b`. -/
def eceTotalN : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (nb, _, _) :: bs => nb + eceTotalN bs

/-- Validity invariant on every calibration bin: `sumConf_b <= nb * Q` and `sumAcc_b <= nb`. -/
def validEceBins (Q : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (nb, sc, sa) :: bs => sc ≤ nb * Q ∧ sa ≤ nb ∧ validEceBins Q bs

/-- Perfectly calibrated bin predicate: `sumConf_b = Q * sumAcc_b` in every bin. -/
def perfectEceBins (Q : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (_, sc, sa) :: bs => sc = Q * sa ∧ perfectEceBins Q bs

private theorem eceNum_le_totalN_mul_Q (Q : Nat) (bs : List (Nat × Nat × Nat))
    (hvalid : validEceBins Q bs) :
    eceNum Q bs ≤ eceTotalN bs * Q := by
  induction bs with
  | nil =>
    simp [eceNum, eceTotalN]
  | cons b rest ih =>
    rcases b with ⟨nb, sc, sa⟩
    rcases hvalid with ⟨hsc, hsa, hrest⟩
    simp only [eceNum, eceTotalN]
    have hrec := ih hrest
    have hqsa : Q * sa ≤ nb * Q := by
      rw [Nat.mul_comm Q sa]
      exact Nat.mul_le_mul_right Q hsa
    have hgap : binAbsGap sc sa Q ≤ nb * Q := by
      unfold binAbsGap
      by_cases h : sc ≥ Q * sa
      · simp only [h, ↓reduceIte]; omega
      · simp only [h, ↓reduceIte]; omega
    rw [Nat.add_mul]
    exact Nat.add_le_add hgap hrec

private theorem eceNum_eq_zero_iff (Q : Nat) (bs : List (Nat × Nat × Nat)) :
    eceNum Q bs = 0 ↔ perfectEceBins Q bs := by
  induction bs with
  | nil =>
    simp [eceNum, perfectEceBins]
  | cons b rest ih =>
    rcases b with ⟨nb, sc, sa⟩
    simp only [eceNum, perfectEceBins]
    constructor
    · intro hz
      have hg0 : binAbsGap sc sa Q = 0 := by omega
      have hr0 : eceNum Q rest = 0 := by omega
      have heq : sc = Q * sa := by
        unfold binAbsGap at hg0
        by_cases h : sc ≥ Q * sa
        · simp only [h, ↓reduceIte] at hg0; omega
        · simp only [h, ↓reduceIte] at hg0; omega
      exact ⟨heq, ih.1 hr0⟩
    · intro ⟨heq, hrest⟩
      have hg0 : binAbsGap sc sa Q = 0 := by
        unfold binAbsGap
        rw [heq]
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]
      have hr0 := ih.2 hrest
      omega

/-- Theorem 10 (`jev_ece_bounds_and_zero_calibrated`):
    For any valid calibration bins with total sample count `N = eceTotalN bs > 0`:
      1. Exact integer ECE `eceNum Q bs / N <= Q`
      2. `eceNum Q bs = 0 ↔ perfectEceBins Q bs` (zero calibration gap iff every bin is calibrated). -/
theorem jev_ece_bounds_and_zero_calibrated (Q : Nat) (bs : List (Nat × Nat × Nat))
    (hvalid : validEceBins Q bs) (hN : eceTotalN bs > 0) :
    eceNum Q bs / eceTotalN bs ≤ Q ∧ (eceNum Q bs = 0 ↔ perfectEceBins Q bs) := by
  have hle := eceNum_le_totalN_mul_Q Q bs hvalid
  have hdiv : eceNum Q bs / eceTotalN bs ≤ Q := by
    exact (Nat.div_le_iff_le_mul_add_pred hN).2 (by
      have hcomm : Q * eceTotalN bs = eceTotalN bs * Q := Nat.mul_comm Q (eceTotalN bs)
      omega)
  exact ⟨hdiv, eceNum_eq_zero_iff Q bs⟩

/-- System-1 / System-2 gate predicate (`true` = `FAST_ACCEPT`, `false` = `ESCALATE_SYS2`). -/
def gateFastAccept (conf thresh : Nat) : Bool :=
  decide (conf ≥ thresh)

/-- Theorem 11 (`jev_gate_monotonicity`):
    1. Raising confidence preserves `FAST_ACCEPT`: `c1 <= c2 ∧ gateFastAccept c1 t = true → gateFastAccept c2 t = true`.
    2. Raising threshold preserves `ESCALATE_SYS2`: `t1 <= t2 ∧ gateFastAccept c t1 = false → gateFastAccept c t2 = false`. -/
theorem jev_gate_monotonicity (c c1 c2 t t1 t2 : Nat) :
    (c1 ≤ c2 → gateFastAccept c1 t = true → gateFastAccept c2 t = true) ∧
    (t1 ≤ t2 → gateFastAccept c t1 = false → gateFastAccept c t2 = false) := by
  unfold gateFastAccept
  refine ⟨?_, ?_⟩
  · intro hle hacc
    have hc1 : c1 ≥ t := of_decide_eq_true hacc
    exact decide_eq_true (by omega)
  · intro hle hesc
    have hlt : ¬ (c ≥ t1) := of_decide_eq_false hesc
    exact decide_eq_false (by omega)

/-! ## Section 6: Mixture-of-Recursions (MoR) Compaction, KV-Cache & Weight Sharing -/

/-- Exact count of active tokens in `[0, n)` under boolean active mask `active`. -/
def activeCount (active : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => activeCount active n + if active n then 1 else 0

private theorem activeCount_le_len (active : Nat → Bool) (n : Nat) :
    activeCount active n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [activeCount]
    cases active k <;> simp <;> omega

private theorem activeCount_mono_mask (mNext mPrev : Nat → Bool) (n : Nat)
    (hsub : ∀ i, i < n → mNext i = true → mPrev i = true) :
    activeCount mNext n ≤ activeCount mPrev n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [activeCount]
    have hrec := ih (fun i hi hm => hsub i (by omega) hm)
    cases hmk : mNext k
    · cases hpk : mPrev k <;> simp <;> omega
    · have hpk : mPrev k = true := hsub k (by omega) hmk
      simp [hpk]
      omega

/-- Theorem 12 (`mor_active_tokens_monotone`):
    When MoR updates active masks monotonically (`active(r+1, i) = active(r, i) && cont(r, i)`),
    active-token counts are monotonically non-increasing across recursion depths and never
    exceed `seqLen`:
      `activeCount (active (r+1)) seqLen <= activeCount (active r) seqLen <= seqLen`. -/
theorem mor_active_tokens_monotone
    (maskPrev cont : Nat → Bool) (seqLen : Nat) :
    let maskNext := fun i => maskPrev i && cont i
    activeCount maskNext seqLen ≤ activeCount maskPrev seqLen ∧
    activeCount maskPrev seqLen ≤ seqLen := by
  intro maskNext
  refine ⟨?_, activeCount_le_len maskPrev seqLen⟩
  apply activeCount_mono_mask maskNext maskPrev seqLen
  intro i _hi hnext
  change (maskPrev i && cont i) = true at hnext
  cases hmp : maskPrev i
  · simp [hmp] at hnext
  · rfl

/-- Sum of active token counts across depths `[0 .. R-1]`. -/
def sumActive : List Nat → Nat
  | [] => 0
  | a :: as => a + sumActive as

/-- Bound predicate: every depth's active count is `<= seqLen`. -/
def allLeSeq (seqLen : Nat) : List Nat → Prop
  | [] => True
  | a :: as => a ≤ seqLen ∧ allLeSeq seqLen as

private theorem sumActive_le_mul (seqLen : Nat) (acts : List Nat) (h : allLeSeq seqLen acts) :
    sumActive acts ≤ acts.length * seqLen := by
  induction acts with
  | nil =>
    simp [sumActive]
  | cons a rest ih =>
    rcases h with ⟨ha, hrest⟩
    have hrec := ih hrest
    simp only [sumActive, List.length_cons]
    have hmul : (rest.length + 1) * seqLen = rest.length * seqLen + seqLen := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Theorem 13 (`mor_kv_cache_compression_bound`):
    For recursion depth `R = acts.length >= 1`, sequence length `seqLen`, and `kvPerTok` bytes/token:
      1. Dynamic compacted KV writes `sumActive acts * kvPerTok <= R * seqLen * kvPerTok`
         with exact savings `(R * seqLen - sumActive acts) * kvPerTok`.
      2. Depth-1 KV sharing (`kvShared = seqLen * kvPerTok`) satisfies
         `kvShared <= R * seqLen * kvPerTok` and exact `R`-fold compression
         `R * kvShared = kvDense` (75% KV reduction at `R = 4`). -/
theorem mor_kv_cache_compression_bound
    (seqLen kvPerTok : Nat) (acts : List Nat)
    (hR : acts.length ≥ 1) (hle : allLeSeq seqLen acts) :
    let R := acts.length
    let kvDense := R * seqLen * kvPerTok
    let kvDyn := sumActive acts * kvPerTok
    let kvShared := seqLen * kvPerTok
    kvDyn ≤ kvDense ∧
    kvDense - kvDyn = (R * seqLen - sumActive acts) * kvPerTok ∧
    kvShared ≤ kvDense ∧
    R * kvShared = kvDense := by
  intro R kvDense kvDyn kvShared
  have hsum := sumActive_le_mul seqLen acts hle
  have hdyn_le : kvDyn ≤ kvDense := Nat.mul_le_mul_right kvPerTok hsum
  have hdiff : kvDense - kvDyn = (R * seqLen - sumActive acts) * kvPerTok := by
    exact (Nat.sub_mul (R * seqLen) (sumActive acts) kvPerTok).symm
  have hshared_eq : R * kvShared = kvDense := by
    exact (Nat.mul_assoc R seqLen kvPerTok).symm
  have hshared_le : kvShared ≤ kvDense := by
    rw [← hshared_eq]
    have h1 : 1 * kvShared ≤ R * kvShared := Nat.mul_le_mul_right kvShared hR
    rw [Nat.one_mul] at h1
    exact h1
  exact ⟨hdyn_le, hdiff, hshared_le, hshared_eq⟩

/-- Theorem 14 (`mor_shared_weight_footprint_reduction`):
    Sharing a single quantized block of `W` bytes across `R >= 1` recursion depths reduces
    hot weight footprint from `unshared = R * W` to `W`:
      1. `W <= R * W`
      2. Exact hot-weight bytes saved: `R * W - W = (R - 1) * W`
      3. At `R = 4`, exact 4x hot-weight reduction (`4 * W = unshared`, 75% L3/SLC savings). -/
theorem mor_shared_weight_footprint_reduction (W R : Nat) (hR : R ≥ 1) :
    W ≤ R * W ∧
    R * W - W = (R - 1) * W ∧
    4 * W - W = 3 * W := by
  have hle : W ≤ R * W := by
    have h1 : 1 * W ≤ R * W := Nat.mul_le_mul_right W hR
    rw [Nat.one_mul] at h1
    exact h1
  have hsub : R * W - W = (R - 1) * W := by
    have h1 : R = (R - 1) + 1 := by omega
    conv => lhs; rw [h1]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h4 : 4 * W - W = 3 * W := by omega
  exact ⟨hle, hsub, h4⟩

end ZcvidJevMorCert

#print axioms ZcvidJevMorCert.jev_choice_conf_bounds
#print axioms ZcvidJevMorCert.jev_choice_conf_uniform_zero
#print axioms ZcvidJevMorCert.jev_choice_conf_onehot_max
#print axioms ZcvidJevMorCert.jev_choice_conf_monotone
#print axioms ZcvidJevMorCert.jev_noul_conf_bounds_and_symmetry
#print axioms ZcvidJevMorCert.jev_noul_conf_extrema
#print axioms ZcvidJevMorCert.jev_score_dispersion_bounds
#print axioms ZcvidJevMorCert.jev_score_adjacent_lt_extreme
#print axioms ZcvidJevMorCert.jev_brier_strictly_proper
#print axioms ZcvidJevMorCert.jev_ece_bounds_and_zero_calibrated
#print axioms ZcvidJevMorCert.jev_gate_monotonicity
#print axioms ZcvidJevMorCert.mor_active_tokens_monotone
#print axioms ZcvidJevMorCert.mor_kv_cache_compression_bound
#print axioms ZcvidJevMorCert.mor_shared_weight_footprint_reduction
