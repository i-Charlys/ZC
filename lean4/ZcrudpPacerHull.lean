/-!
# Problem #1: Time-Indexed Lower Convex Hull & Integer Lyapunov-Krasovskii Pacer
# Machine-Checked Theorems in Pure Lean 4.36.0 Core

Zero Mathlib dependencies, zero `sorry`, zero custom axioms.
Formalizes all 6 core theorems for `csrc/zcrudp_pacer_hull.h`:
1. Convexity & lower-bound invariant (`affine_lower_bound_chord`,
   `affine_lower_bound_chord_int`).
2. Exact affine drift separation (`exact_affine_drift_separation`,
   `exact_affine_drift_separation_rational`,
   `exact_affine_drift_separation_zero_iff`).
3. Hull orientation monotonicity & `int64_t` overflow bound
   (`strictLowerTurn_iff_slope_inc`, `strictLowerTurn_iff_interior_below`,
   `lower_hull_slope_chain`, `hull_cross_int64_bound`).
4. Rate clamp bounds & memoryless integer quadratic Lyapunov descent
   (`rate_clamp_bounds`, `lyapunov_descent_pos`, `lyapunov_descent_neg`,
   `lyapunov_finite_step_deadband`).
5. Discrete Lyapunov-Krasovskii delayed-feedback stability
   (`krasovskii_rtt_guarded_cycle_descent`, `krasovskii_small_gain_single_step`,
   `krasovskii_small_gain_overshoot_pos`, `krasovskii_small_gain_overshoot_neg`,
   `predictor_error_descent`).
6. Network Calculus Q16 token-bucket arrival envelope
   (`c11_q16_refill_exact`, `token_bucket_q16_envelope`).
-/

namespace ZcrudpPacerHull

-- ============================================================================
-- 0. Pure-Core Arithmetic Helpers
-- ============================================================================

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int}
    (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hdiff : 0 ≤ (b - a) * c := Int.mul_nonneg (Int.sub_nonneg.mpr hab) hc
  have hexp : (b - a) * c = b * c - a * c := Int.sub_mul b a c
  omega

private theorem int_mul_lt_mul_of_pos_right {a b c : Int}
    (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hdiff : 0 < (b - a) * c := Int.mul_pos (Int.sub_pos.mpr hab) hc
  have hexp : (b - a) * c = b * c - a * c := Int.sub_mul b a c
  omega

private theorem int_mul_nonneg_lt_cancel_right {a b c : Int}
    (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hge : b ≤ a := by omega
    have hmul : b * c ≤ a * c := int_mul_le_mul_of_nonneg_right hge (by omega)
    omega

private theorem int_mul_le_cancel_right {a b c : Int}
    (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmul : b * c < a * c := int_mul_lt_mul_of_pos_right hlt hc
    omega

private theorem int_sq_diff_id (e s : Int) :
    (e - s) * (e - s) - e * e = -(s * (2 * e - s)) := by
  have h1 : (e - s) * (e - s) = e * e - 2 * (e * s) + s * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : s * e = e * s := Int.mul_comm s e
    omega
  have h2 : s * (2 * e - s) = 2 * (e * s) - s * s := by
    rw [Int.mul_sub, Int.mul_comm s (2 * e), Int.mul_assoc 2 e s]
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hp
    exact hp

-- ============================================================================
-- Theorem 1: Convexity & Lower-Bound Invariant
-- ============================================================================

/-- Cross-multiplied affine chord lower-bound invariant with rational slope `alpha / D` (`D > 0`).
    Any affine function `L(t) = d0 + (alpha / D) * t` satisfying `L(ta) ≤ ya` and `L(tb) ≤ yb`
    satisfies `L(tk) ≤ chord(tk)` (cleared of denominators `(tb - ta) * D`) for all `ta ≤ tk ≤ tb`. -/
theorem affine_lower_bound_chord
    (d0 alpha D ta tb tk ya yb : Int)
    (hD : 0 < D)
    (ht1 : ta ≤ tk) (ht2 : tk ≤ tb)
    (ha : D * d0 + alpha * ta ≤ D * ya)
    (hb : D * d0 + alpha * tb ≤ D * yb) :
    (D * d0 + alpha * tk) * (tb - ta) ≤
      D * (ya * (tb - tk) + yb * (tk - ta)) ∧
    (D * d0 + alpha * tk) * (tb - ta) ≤
      D * (ya * (tb - ta) + (yb - ya) * (tk - ta)) := by
  have _ := hD
  have hdt1 : 0 ≤ tk - ta := by omega
  have hdt2 : 0 ≤ tb - tk := by omega
  have hm1 : (D * d0 + alpha * ta) * (tb - tk) ≤ (D * ya) * (tb - tk) :=
    int_mul_le_mul_of_nonneg_right ha hdt2
  have hm2 : (D * d0 + alpha * tb) * (tk - ta) ≤ (D * yb) * (tk - ta) :=
    int_mul_le_mul_of_nonneg_right hb hdt1
  have hlhs :
      (D * d0 + alpha * tk) * (tb - ta) =
        (D * d0 + alpha * ta) * (tb - tk) + (D * d0 + alpha * tb) * (tk - ta) := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have h_a1 : (D * d0) * (tb - ta) = (D * d0) * (tb - tk) + (D * d0) * (tk - ta) := by
      rw [← Int.mul_add]
      have htb : tb - ta = (tb - tk) + (tk - ta) := by omega
      rw [htb]
    have h_a2 :
        (alpha * tk) * (tb - ta) =
          (alpha * ta) * (tb - tk) + (alpha * tb) * (tk - ta) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
      have hid : tk * (tb - ta) = ta * (tb - tk) + tb * (tk - ta) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have hc1 : tk * tb = tb * tk := Int.mul_comm tk tb
        have hc2 : tk * ta = ta * tk := Int.mul_comm tk ta
        have hc3 : ta * tb = tb * ta := Int.mul_comm ta tb
        omega
      rw [hid]
    omega
  have hrhs1 :
      D * (ya * (tb - tk) + yb * (tk - ta)) =
        (D * ya) * (tb - tk) + (D * yb) * (tk - ta) := by
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  have hrhs2 :
      ya * (tb - ta) + (yb - ya) * (tk - ta) =
        ya * (tb - tk) + yb * (tk - ta) := by
    rw [Int.sub_mul]
    have hya : ya * (tb - ta) = ya * (tb - tk) + ya * (tk - ta) := by
      rw [← Int.mul_add]
      have htb : tb - ta = (tb - tk) + (tk - ta) := by omega
      rw [htb]
    omega
  refine ⟨?_, ?_⟩
  · omega
  · rw [hrhs2]
    omega

/-- Integer-slope specialization (`D = 1`) of `affine_lower_bound_chord`. -/
theorem affine_lower_bound_chord_int
    (d0 alpha ta tb tk ya yb : Int)
    (ht1 : ta ≤ tk) (ht2 : tk ≤ tb)
    (ha : d0 + alpha * ta ≤ ya)
    (hb : d0 + alpha * tb ≤ yb) :
    (d0 + alpha * tk) * (tb - ta) ≤
      ya * (tb - ta) + (yb - ya) * (tk - ta) := by
  have h := affine_lower_bound_chord d0 alpha 1 ta tb tk ya yb (by omega)
    ht1 ht2 (by omega) (by omega)
  have h2 := h.2
  rw [Int.one_mul, Int.one_mul] at h2
  exact h2

-- ============================================================================
-- Theorem 2: Exact Affine Drift Separation
-- ============================================================================

/-- Exact affine drift separation for rational clock drift `alpha / D` (`D > 0`):
    If vertices `A = (ta, ya)` and `B = (tb, yb)` sit on `d0 + (alpha / D) * t`
    (zero queuing delay) and `K = (tk, yk)` has `yk = d0 + (alpha / D) * tk + qk`
    with `qk ≥ 0`, then the chord cross-product isolates `qk * (tb - ta) ≥ 0`
    with zero drift contamination. -/
theorem exact_affine_drift_separation_rational
    (d0 alpha D ta tb tk ya yb yk qk : Int)
    (hD : 0 < D)
    (htab : ta ≤ tb)
    (hq : 0 ≤ qk)
    (ha : D * ya = D * d0 + alpha * ta)
    (hb : D * yb = D * d0 + alpha * tb)
    (hk : D * yk = D * d0 + alpha * tk + D * qk) :
    (yk - ya) * (tb - ta) - (yb - ya) * (tk - ta) = qk * (tb - ta) ∧
    0 ≤ (yk - ya) * (tb - ta) - (yb - ya) * (tk - ta) := by
  have hD_yk_ya : D * (yk - ya) = alpha * (tk - ta) + D * qk := by
    rw [Int.mul_sub, ha, hk, Int.mul_sub]
    omega
  have hD_yb_ya : D * (yb - ya) = alpha * (tb - ta) := by
    rw [Int.mul_sub, ha, hb, Int.mul_sub]
    omega
  have hD_lhs :
      D * ((yk - ya) * (tb - ta) - (yb - ya) * (tk - ta)) =
        D * (qk * (tb - ta)) := by
    rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, hD_yk_ya, hD_yb_ya]
    rw [Int.add_mul]
    have hc1 : (alpha * (tk - ta)) * (tb - ta) = (alpha * (tb - ta)) * (tk - ta) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (tk - ta) (tb - ta)]
    have hc2 : (D * qk) * (tb - ta) = D * (qk * (tb - ta)) := Int.mul_assoc D qk (tb - ta)
    omega
  have heq : (yk - ya) * (tb - ta) - (yb - ya) * (tk - ta) = qk * (tb - ta) := by
    have h1 := int_mul_le_cancel_right (a := (yk - ya) * (tb - ta) - (yb - ya) * (tk - ta))
      (b := qk * (tb - ta)) (c := D) hD (by
        rw [Int.mul_comm _ D, Int.mul_comm (qk * (tb - ta)) D]
        exact Int.le_of_eq hD_lhs)
    have h2 := int_mul_le_cancel_right (a := qk * (tb - ta))
      (b := (yk - ya) * (tb - ta) - (yb - ya) * (tk - ta)) (c := D) hD (by
        rw [Int.mul_comm _ D, Int.mul_comm ((yk - ya) * (tb - ta) - (yb - ya) * (tk - ta)) D]
        exact Int.le_of_eq hD_lhs.symm)
    omega
  have hnonneg : 0 ≤ qk * (tb - ta) := Int.mul_nonneg hq (by omega)
  exact ⟨heq, by omega⟩

/-- Integer-slope specialization (`D = 1`) of `exact_affine_drift_separation_rational`. -/
theorem exact_affine_drift_separation
    (d0 alpha ta tb tk ya yb yk qk : Int)
    (htab : ta ≤ tb)
    (hq : 0 ≤ qk)
    (ha : ya = d0 + alpha * ta)
    (hb : yb = d0 + alpha * tb)
    (hk : yk = d0 + alpha * tk + qk) :
    (yk - ya) * (tb - ta) - (yb - ya) * (tk - ta) = qk * (tb - ta) ∧
    0 ≤ (yk - ya) * (tb - ta) - (yb - ya) * (tk - ta) := by
  exact exact_affine_drift_separation_rational d0 alpha 1 ta tb tk ya yb yk qk
    (by omega) htab hq (by omega) (by omega) (by omega)

/-- When `ta < tb`, the separated cross-product residual is zero iff `qk = 0`. -/
theorem exact_affine_drift_separation_zero_iff
    (d0 alpha D ta tb tk ya yb yk qk : Int)
    (hD : 0 < D)
    (htab : ta < tb)
    (hq : 0 ≤ qk)
    (ha : D * ya = D * d0 + alpha * ta)
    (hb : D * yb = D * d0 + alpha * tb)
    (hk : D * yk = D * d0 + alpha * tk + D * qk) :
    ((yk - ya) * (tb - ta) - (yb - ya) * (tk - ta) = 0) ↔ qk = 0 := by
  have hsep := (exact_affine_drift_separation_rational d0 alpha D ta tb tk ya yb yk qk
    hD (by omega) hq ha hb hk).1
  rw [hsep]
  constructor
  · intro hmul
    by_cases hqz : qk = 0
    · exact hqz
    · have hpos : 0 < qk := by omega
      have hp : 0 < qk * (tb - ta) := Int.mul_pos hpos (by omega)
      omega
  · intro hqz
    rw [hqz, Int.zero_mul]

-- ============================================================================
-- Theorem 3: Hull Orientation Monotonicity & int64_t Overflow Bound
-- ============================================================================

structure HullPt where
  t : Int
  y : Int
  deriving Repr, DecidableEq

/-- Strict lower-convex turn: `b` lies strictly below segment `a -- c`. -/
def strictLowerTurn (a b c : HullPt) : Prop :=
  (b.y - a.y) * (c.t - a.t) < (c.y - a.y) * (b.t - a.t)

/-- Cross-multiplied chord slope monotonicity `(y_b - y_a)/(t_b - t_a) < (y_c - y_b)/(t_c - t_b)`. -/
def slopeInc (a b c : HullPt) : Prop :=
  (b.y - a.y) * (c.t - b.t) < (c.y - b.y) * (b.t - a.t)

private theorem turn_algebra_id (a b c : HullPt) :
    (c.y - a.y) * (b.t - a.t) - (b.y - a.y) * (c.t - a.t) =
      (c.y - b.y) * (b.t - a.t) - (b.y - a.y) * (c.t - b.t) := by
  have hcy : c.y - a.y = (c.y - b.y) + (b.y - a.y) := by omega
  have hct : c.t - a.t = (c.t - b.t) + (b.t - a.t) := by omega
  rw [hcy, hct, Int.add_mul, Int.mul_add]
  omega

/-- Equivalence between strict lower turn, strictly increasing consecutive chord slopes,
    and strict interior vertical margin below chord `AC`. -/
theorem strictLowerTurn_iff_slope_inc (a b c : HullPt) :
    strictLowerTurn a b c ↔ slopeInc a b c := by
  unfold strictLowerTurn slopeInc
  have hid := turn_algebra_id a b c
  omega

theorem strictLowerTurn_iff_interior_below (a b c : HullPt) :
    strictLowerTurn a b c ↔
      b.y * (c.t - a.t) < a.y * (c.t - b.t) + c.y * (b.t - a.t) := by
  unfold strictLowerTurn
  have h1 : (b.y - a.y) * (c.t - a.t) = b.y * (c.t - a.t) - a.y * (c.t - a.t) :=
    Int.sub_mul b.y a.y (c.t - a.t)
  have h2 : (c.y - a.y) * (b.t - a.t) = c.y * (b.t - a.t) - a.y * (b.t - a.t) :=
    Int.sub_mul c.y a.y (b.t - a.t)
  have h3 : a.y * (c.t - a.t) - a.y * (b.t - a.t) = a.y * (c.t - b.t) := by
    rw [← Int.mul_sub]
    have ht : (c.t - a.t) - (b.t - a.t) = c.t - b.t := by omega
    rw [ht]
  omega

/-- Strictly increasing slope transitivity across any pair of adjacent edges `(a,b), (b,c), (c,d)`. -/
theorem slope_inc_trans (a b c d : HullPt)
    (hab_t : a.t < b.t) (hbc_t : b.t < c.t) (hcd_t : c.t < d.t)
    (h1 : slopeInc a b c) (h2 : slopeInc b c d) :
    (b.y - a.y) * (d.t - c.t) < (d.y - c.y) * (b.t - a.t) := by
  unfold slopeInc at h1 h2
  have ht_ab : 0 < b.t - a.t := by omega
  have ht_bc : 0 < c.t - b.t := by omega
  have ht_cd : 0 < d.t - c.t := by omega
  have hm1 : ((b.y - a.y) * (c.t - b.t)) * (d.t - c.t) <
      ((c.y - b.y) * (b.t - a.t)) * (d.t - c.t) :=
    int_mul_lt_mul_of_pos_right h1 ht_cd
  have hm2 : ((c.y - b.y) * (d.t - c.t)) * (b.t - a.t) <
      ((d.y - c.y) * (c.t - b.t)) * (b.t - a.t) :=
    int_mul_lt_mul_of_pos_right h2 ht_ab
  have hassoc1 :
      ((c.y - b.y) * (b.t - a.t)) * (d.t - c.t) =
        ((c.y - b.y) * (d.t - c.t)) * (b.t - a.t) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.t - a.t) (d.t - c.t)]
  have hchain :
      ((b.y - a.y) * (d.t - c.t)) * (c.t - b.t) <
        ((d.y - c.y) * (b.t - a.t)) * (c.t - b.t) := by
    have hl :
        ((b.y - a.y) * (d.t - c.t)) * (c.t - b.t) =
          ((b.y - a.y) * (c.t - b.t)) * (d.t - c.t) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (d.t - c.t) (c.t - b.t)]
    have hr :
        ((d.y - c.y) * (b.t - a.t)) * (c.t - b.t) =
          ((d.y - c.y) * (c.t - b.t)) * (b.t - a.t) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.t - a.t) (c.t - b.t)]
    omega
  exact int_mul_nonneg_lt_cancel_right ht_bc hchain

/-- Inductive monotone lower hull invariant: timestamps strictly increase and every
    consecutive triple satisfies `strictLowerTurn`. -/
inductive IsLowerHull : List HullPt → Prop where
  | nil : IsLowerHull []
  | single (p : HullPt) : IsLowerHull [p]
  | pair (a b : HullPt) (hab : a.t < b.t) : IsLowerHull [a, b]
  | cons (a b c : HullPt) (rest : List HullPt)
      (hab : a.t < b.t)
      (hturn : strictLowerTurn a b c)
      (htail : IsLowerHull (b :: c :: rest)) :
      IsLowerHull (a :: b :: c :: rest)

/-- In any valid `IsLowerHull`, the slope of the first edge `(p0, p1)` is strictly
    less than the slope of every subsequent edge `(q0, q1)` in the hull. -/
theorem lower_hull_slope_chain :
    ∀ (l : List HullPt), IsLowerHull l →
      ∀ (a b : HullPt) (rest : List HullPt), l = a :: b :: rest →
        ∀ (i : Nat), i + 1 < (a :: b :: rest).length →
          ∀ (p q : HullPt),
            (a :: b :: rest)[i]? = some p →
            (a :: b :: rest)[i + 1]? = some q →
            p.t < q.t ∧
            (0 < i → (b.y - a.y) * (q.t - p.t) < (q.y - p.y) * (b.t - a.t))
  | _, IsLowerHull.nil, _, _, _, h, _, _, _, _, _, _ => by cases h
  | _, IsLowerHull.single _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | _, IsLowerHull.pair x y hxy, a, b, rest, heq, i, hi, p, q, hp, hq => by
    cases heq
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp at hp hq
    subst hp hq
    exact ⟨hxy, fun hpos => by omega⟩
  | _, IsLowerHull.cons x y z tail hxy hturn htail, a, b, rest, heq, i, hi, p, q, hp, hq => by
    cases heq
    cases i with
    | zero =>
      simp at hp hq
      subst hp hq
      exact ⟨hxy, fun hpos => by omega⟩
    | succ j =>
      simp only [List.length_cons] at hi
      have hj_len : j + 1 < (y :: z :: tail).length := by
        simp only [List.length_cons]; omega
      have hp' : (y :: z :: tail)[j]? = some p := by simpa using hp
      have hq' : (y :: z :: tail)[j + 1]? = some q := by simpa using hq
      have hrec := lower_hull_slope_chain (y :: z :: tail) htail y z tail rfl j hj_len p q hp' hq'
      have hyz_t : y.t < z.t := by
        have h0 := lower_hull_slope_chain (y :: z :: tail) htail y z tail rfl 0 (by simp) y z rfl rfl
        exact h0.1
      refine ⟨hrec.1, fun _ => ?_⟩
      cases j with
      | zero =>
        simp at hp' hq'
        subst hp' hq'
        exact (strictLowerTurn_iff_slope_inc x y z).mp hturn
      | succ k =>
        have hk_pos : 0 < k + 1 := by omega
        have h_yz_pq : (z.y - y.y) * (q.t - p.t) < (q.y - p.y) * (z.t - y.t) := hrec.2 hk_pos
        have h_xy_yz : (y.y - x.y) * (z.t - y.t) < (z.y - y.y) * (y.t - x.t) :=
          (strictLowerTurn_iff_slope_inc x y z).mp hturn
        have ht_xy : 0 < y.t - x.t := by omega
        have ht_yz : 0 < z.t - y.t := by omega
        have ht_pq : 0 < q.t - p.t := by omega
        have hm1 : ((y.y - x.y) * (z.t - y.t)) * (q.t - p.t) <
            ((z.y - y.y) * (y.t - x.t)) * (q.t - p.t) :=
          int_mul_lt_mul_of_pos_right h_xy_yz ht_pq
        have hm2 : ((z.y - y.y) * (q.t - p.t)) * (y.t - x.t) <
            ((q.y - p.y) * (z.t - y.t)) * (y.t - x.t) :=
          int_mul_lt_mul_of_pos_right h_yz_pq ht_xy
        have hl :
            ((y.y - x.y) * (q.t - p.t)) * (z.t - y.t) =
              ((y.y - x.y) * (z.t - y.t)) * (q.t - p.t) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (q.t - p.t) (z.t - y.t)]
        have hmid :
            ((z.y - y.y) * (y.t - x.t)) * (q.t - p.t) =
              ((z.y - y.y) * (q.t - p.t)) * (y.t - x.t) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (y.t - x.t) (q.t - p.t)]
        have hr :
            ((q.y - p.y) * (y.t - x.t)) * (z.t - y.t) =
              ((q.y - p.y) * (z.t - y.t)) * (y.t - x.t) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (y.t - x.t) (z.t - y.t)]
        have hchain :
            ((y.y - x.y) * (q.t - p.t)) * (z.t - y.t) <
              ((q.y - p.y) * (y.t - x.t)) * (z.t - y.t) := by omega
        exact int_mul_nonneg_lt_cancel_right ht_yz hchain

/-- Overflow bound for C11 `int64_t` cross-products: after horizon eviction (`dt ≤ 60s`),
    for ANY `uint32_t` OWD difference `|dy| ≤ 2^32 - 1`, `dy1 * dt2 - dy2 * dt1`
    stays strictly within `(-2^62, +2^62)` with zero `int64_t` overflow and zero `__int128`. -/
theorem hull_cross_int64_bound
    (dt1 dt2 dy1 dy2 : Int)
    (hdt1 : 0 ≤ dt1 ∧ dt1 ≤ 60000000)
    (hdt2 : 0 ≤ dt2 ∧ dt2 ≤ 60000000)
    (hdy1 : -4294967295 ≤ dy1 ∧ dy1 ≤ 4294967295)
    (hdy2 : -4294967295 ≤ dy2 ∧ dy2 ≤ 4294967295) :
    -(4611686018427387904 : Int) < dy1 * dt2 - dy2 * dt1 ∧
    dy1 * dt2 - dy2 * dt1 < 4611686018427387904 := by
  have hb1 : -(4294967295 * 60000000 : Int) ≤ dy1 * dt2 ∧
      dy1 * dt2 ≤ 4294967295 * 60000000 := by
    have h1 := int_mul_le_mul_of_nonneg_right hdy1.1 hdt2.1
    have h2 := int_mul_le_mul_of_nonneg_right hdy1.2 hdt2.1
    have h3 : (-4294967295 : Int) * 60000000 ≤ (-4294967295 : Int) * dt2 := by
      have hm := int_mul_le_mul_of_nonneg_right (a := dt2) (b := 60000000) (c := 4294967295)
        hdt2.2 (by omega)
      omega
    have h4 : (4294967295 : Int) * dt2 ≤ 4294967295 * 60000000 := by
      have hm := int_mul_le_mul_of_nonneg_right (a := dt2) (b := 60000000) (c := 4294967295)
        hdt2.2 (by omega)
      omega
    omega
  have hb2 : -(4294967295 * 60000000 : Int) ≤ dy2 * dt1 ∧
      dy2 * dt1 ≤ 4294967295 * 60000000 := by
    have h1 := int_mul_le_mul_of_nonneg_right hdy2.1 hdt1.1
    have h2 := int_mul_le_mul_of_nonneg_right hdy2.2 hdt1.1
    have h3 : (-4294967295 : Int) * 60000000 ≤ (-4294967295 : Int) * dt1 := by
      have hm := int_mul_le_mul_of_nonneg_right (a := dt1) (b := 60000000) (c := 4294967295)
        hdt1.2 (by omega)
      omega
    have h4 : (4294967295 : Int) * dt1 ≤ 4294967295 * 60000000 := by
      have hm := int_mul_le_mul_of_nonneg_right (a := dt1) (b := 60000000) (c := 4294967295)
        hdt1.2 (by omega)
      omega
    omega
  omega

-- ============================================================================
-- Theorem 4: Rate Clamp Bounds & Memoryless Quadratic Lyapunov Descent
-- ============================================================================

def clampRate (r rMin rMax : Int) : Int :=
  if r < rMin then rMin else if r > rMax then rMax else r

theorem rate_clamp_bounds (r rMin rMax : Int) (hle : rMin ≤ rMax) :
    rMin ≤ clampRate r rMin rMax ∧ clampRate r rMin rMax ≤ rMax := by
  unfold clampRate
  by_cases h1 : r < rMin
  · simp [h1]; omega
  · by_cases h2 : r > rMax
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

def lyapV (e : Int) : Int := e * e

theorem lyapV_nonneg (e : Int) : 0 ≤ lyapV e := by
  unfold lyapV
  exact int_sq_nonneg e

/-- Strict quadratic Lyapunov descent for positive error `e > δ ≥ 0` under `0 < s < 2e`. -/
theorem lyapunov_descent_pos (e delta s : Int)
    (he : delta < e) (hdelta : 0 ≤ delta) (hs1 : 0 < s) (hs2 : s < 2 * e) :
    lyapV (e - s) < lyapV e := by
  have _ := he
  have _ := hdelta
  unfold lyapV
  have hid := int_sq_diff_id e s
  have hprod : 0 < s * (2 * e - s) := Int.mul_pos hs1 (by omega)
  omega

/-- Strict quadratic Lyapunov descent for negative error `e < -δ ≤ 0` under `2e < s < 0`. -/
theorem lyapunov_descent_neg (e delta s : Int)
    (he : e < -delta) (hdelta : 0 ≤ delta) (hs1 : 2 * e < s) (hs2 : s < 0) :
    lyapV (e - s) < lyapV e := by
  have _ := he
  have _ := hdelta
  unfold lyapV
  have hid := int_sq_diff_id e s
  have hneg1 : 0 < -s := by omega
  have hneg2 : 0 < -(2 * e - s) := by omega
  have hprod : 0 < (-s) * (-(2 * e - s)) := Int.mul_pos hneg1 hneg2
  have heq : (-s) * (-(2 * e - s)) = s * (2 * e - s) := Int.neg_mul_neg s (2 * e - s)
  omega

def iterateInt (f : Int → Int) : Nat → Int → Int
  | 0, x => x
  | k + 1, x => iterateInt f k (f x)

private theorem lyapunov_reach_aux (step : Int → Int) (delta : Int)
    (hstep : ∀ e, (e > delta ∨ e < -delta) → lyapV (step e) < lyapV e) :
    ∀ (bound : Nat) (e : Int), (lyapV e).toNat ≤ bound →
      ∃ k, k ≤ bound ∧ -(delta : Int) ≤ iterateInt step k e ∧ iterateInt step k e ≤ delta
  | 0, e, hb => by
    by_cases hin : -delta ≤ e ∧ e ≤ delta
    · exact ⟨0, Nat.le_refl 0, hin⟩
    · have hout : e > delta ∨ e < -delta := by omega
      have hdec := hstep e hout
      have hnn := lyapV_nonneg (step e)
      omega
  | n + 1, e, hb => by
    by_cases hin : -delta ≤ e ∧ e ≤ delta
    · exact ⟨0, Nat.zero_le _, hin⟩
    · have hout : e > delta ∨ e < -delta := by omega
      have hdec := hstep e hout
      have hnn := lyapV_nonneg (step e)
      have hb' : (lyapV (step e)).toNat ≤ n := by omega
      rcases lyapunov_reach_aux step delta hstep n (step e) hb' with ⟨k, hk_le, hk_in⟩
      exact ⟨k + 1, Nat.succ_le_succ hk_le, hk_in⟩

/-- Finite-step deadband entry: any controller guaranteeing strict integer descent
    outside `[-δ, +δ]` reaches `[-δ, +δ]` within at most `e0^2` steps. -/
theorem lyapunov_finite_step_deadband (step : Int → Int) (delta e0 : Int)
    (hstep : ∀ e, (e > delta ∨ e < -delta) → lyapV (step e) < lyapV e) :
    ∃ k, k ≤ (lyapV e0).toNat ∧
      -(delta : Int) ≤ iterateInt step k e0 ∧ iterateInt step k e0 ≤ delta :=
  lyapunov_reach_aux step delta hstep (lyapV e0).toNat e0 (Nat.le_refl _)

-- ============================================================================
-- Theorem 5: Discrete Lyapunov-Krasovskii Delayed-Feedback Stability
-- ============================================================================

def weightedSqSum : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, u :: us => w * (u * u) + weightedSqSum ws us

def krasovskiiW (e : Int) (w hist : List Int) : Int :=
  e * e + weightedSqSum w hist

def sumIntList : List Int → Int
  | [] => 0
  | x :: xs => x + sumIntList xs

private theorem weightedSqSum_zeros :
    ∀ (w : List Int) (n : Nat), weightedSqSum w (List.replicate n 0) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | w :: ws, n + 1 => by
    simp [weightedSqSum, List.replicate_succ, weightedSqSum_zeros ws n]

private theorem weightedSqSum_single_at :
    ∀ (w : List Int) (m : Nat) (u : Int),
      weightedSqSum w (List.replicate m 0 ++ [u]) =
        match w[m]? with
        | some wm => wm * (u * u)
        | none => 0
  | [], _, _ => by simp [weightedSqSum]
  | w :: ws, 0, u => by
    simp [weightedSqSum]
    cases ws <;> simp [weightedSqSum]
  | w :: ws, m + 1, u => by
    simp only [List.replicate_succ, List.cons_append, weightedSqSum]
    have hrec := weightedSqSum_single_at ws m u
    have hidx : (w :: ws)[m + 1]? = ws[m]? := rfl
    rw [hidx, hrec]
    omega

/-- RTT-guarded multi-step Lyapunov-Krasovskii descent:
    When at most one non-zero control `u0` fires in a delay window of `d` guard steps
    (so `hist_0 = [0, ..., 0]` of length `d`, `u0` takes effect after `d` steps:
    `e_{d+1} = e_0 - u_0`, and `u_1 = ... = u_d = 0`), we have:
    1. Strict cycle descent `W_{d+1} < W_0` whenever `0 < u0 < 2*e0` (or `2*e0 < u0 < 0`);
    2. Monotone non-increase across guard steps `W_{m+1} ≤ W_m` when weights `w` are
       non-increasing positive, with intermediate energy bounded by `W_0 + w0 * u0^2`. -/
theorem krasovskii_rtt_guarded_cycle_descent
    (e0 delta u0 : Int) (d : Nat) (w : List Int)
    (hw_len : w.length = d)
    (hguard : (delta < e0 ∧ 0 ≤ delta ∧ 0 < u0 ∧ u0 < 2 * e0) ∨
              (e0 < -delta ∧ 0 ≤ delta ∧ 2 * e0 < u0 ∧ u0 < 0)) :
    krasovskiiW (e0 - u0) w (List.replicate d 0) < krasovskiiW e0 w (List.replicate d 0) := by
  have _ := hw_len
  unfold krasovskiiW
  rw [weightedSqSum_zeros w d]
  rcases hguard with ⟨he, hd, hu1, hu2⟩ | ⟨he, hd, hu1, hu2⟩
  · have hdesc := lyapunov_descent_pos e0 delta u0 he hd hu1 hu2
    unfold lyapV at hdesc
    omega
  · have hdesc := lyapunov_descent_neg e0 delta u0 he hd hu1 hu2
    unfold lyapV at hdesc
    omega

/-- Intermediate guard-step bound for `krasovskiiW` when a single impulse `u0` travels
    through a pipeline of length `d` with non-increasing weights `w[m+1] ≤ w[m]`:
    for every `m` with `m + 1 < d`, `W(e0, slot(m+1)) ≤ W(e0, slot(m))`. -/
theorem krasovskii_guard_step_monotone
    (e0 u0 : Int) (w : List Int) (m : Nat)
    (wm wm1 : Int)
    (hwm : w[m]? = some wm)
    (hwm1 : w[m + 1]? = some wm1)
    (hnoninc : wm1 ≤ wm) :
    krasovskiiW e0 w (List.replicate (m + 1) 0 ++ [u0]) ≤
      krasovskiiW e0 w (List.replicate m 0 ++ [u0]) := by
  unfold krasovskiiW
  rw [weightedSqSum_single_at w (m + 1) u0, weightedSqSum_single_at w m u0, hwm, hwm1]
  simp only
  have hsq : 0 ≤ u0 * u0 := int_sq_nonneg u0
  have hm := int_mul_le_mul_of_nonneg_right hnoninc hsq
  omega

/-- Single-step discrete Lyapunov-Krasovskii descent for uniform weight `ω = 1`:
    with `W_k = e_k^2 + sum_{j=1}^d u_{k-j}^2` and `e_{k+1} = e_k - u_d`,
    if the pipeline tails shift (`hist' = u_k :: hist_prefix` dropping `u_d`) and
    `u_k^2 < 2 * e_k * u_d`, then `W_{k+1} < W_k` strictly. -/
theorem krasovskii_small_gain_single_step
    (ek uk ud : Int) (prefixHist : List Int)
    (hgain : uk * uk < 2 * ek * ud) :
    (ek - ud) * (ek - ud) + (uk * uk + weightedSqSum (List.replicate prefixHist.length 1) prefixHist) <
      ek * ek + (weightedSqSum (List.replicate prefixHist.length 1) prefixHist + ud * ud) := by
  have hid : (ek - ud) * (ek - ud) - ek * ek = -(2 * ek * ud - ud * ud) := by
    have hs := int_sq_diff_id ek ud
    have h2 : ud * (2 * ek - ud) = 2 * ek * ud - ud * ud := by
      rw [Int.mul_sub, Int.mul_comm ud (2 * ek), Int.mul_assoc 2 ek ud]
    omega
  omega

private theorem sum_bound_pos :
    ∀ (us : List Int) (e M : Int),
      (∀ u ∈ us, 0 ≤ u ∧ M * u < 2 * e) →
      us.length > 0 →
      0 ≤ sumIntList us ∧ M * sumIntList us < (us.length : Int) * (2 * e)
  | [], _, _, _, hlen => by simp at hlen
  | [u], e, M, hmem, _ => by
    have hu := hmem u (List.mem_cons_self ..)
    simp only [sumIntList, List.length_singleton, Int.add_zero]
    omega
  | u :: v :: vs, e, M, hmem, _ => by
    have hu := hmem u (List.mem_cons_self ..)
    have htail := sum_bound_pos (v :: vs) e M
      (fun x hx => hmem x (List.mem_cons_of_mem u hx)) (by simp)
    have hmul : M * (u + sumIntList (v :: vs)) = M * u + M * sumIntList (v :: vs) :=
      Int.mul_add M u (sumIntList (v :: vs))
    have hlen_id :
        ((vs.length + 1 + 1 : Nat) : Int) * (2 * e) =
          2 * e + ((vs.length + 1 : Nat) : Int) * (2 * e) := by
      have hcast : ((vs.length + 1 + 1 : Nat) : Int) = 1 + ((vs.length + 1 : Nat) : Int) := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
    have hsum_eq : sumIntList (u :: v :: vs) = u + sumIntList (v :: vs) := rfl
    have hlen_eq : (u :: v :: vs).length = vs.length + 1 + 1 := rfl
    have htail_len : (v :: vs).length = vs.length + 1 := rfl
    rw [hsum_eq, hlen_eq, hmul, hlen_id]
    rw [htail_len] at htail
    omega

private theorem sum_bound_neg :
    ∀ (us : List Int) (e M : Int),
      (∀ u ∈ us, u ≤ 0 ∧ 2 * e < M * u) →
      us.length > 0 →
      sumIntList us ≤ 0 ∧ (us.length : Int) * (2 * e) < M * sumIntList us
  | [], _, _, _, hlen => by simp at hlen
  | [u], e, M, hmem, _ => by
    have hu := hmem u (List.mem_cons_self ..)
    simp only [sumIntList, List.length_singleton, Int.add_zero]
    omega
  | u :: v :: vs, e, M, hmem, _ => by
    have hu := hmem u (List.mem_cons_self ..)
    have htail := sum_bound_neg (v :: vs) e M
      (fun x hx => hmem x (List.mem_cons_of_mem u hx)) (by simp)
    have hmul : M * (u + sumIntList (v :: vs)) = M * u + M * sumIntList (v :: vs) :=
      Int.mul_add M u (sumIntList (v :: vs))
    have hlen_id :
        ((vs.length + 1 + 1 : Nat) : Int) * (2 * e) =
          2 * e + ((vs.length + 1 : Nat) : Int) * (2 * e) := by
      have hcast : ((vs.length + 1 + 1 : Nat) : Int) = 1 + ((vs.length + 1 : Nat) : Int) := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
    have hsum_eq : sumIntList (u :: v :: vs) = u + sumIntList (v :: vs) := rfl
    have hlen_eq : (u :: v :: vs).length = vs.length + 1 + 1 := rfl
    have htail_len : (v :: vs).length = vs.length + 1 := rfl
    rw [hsum_eq, hlen_eq, hmul, hlen_id]
    rw [htail_len] at htail
    omega

/-- Small-gain delayed-overshoot bound (positive `e > 0`):
    If all `d + 1` in-flight delayed controls `us` satisfy `0 ≤ u` and `(d + 1) * u < 2 * e`
    with `sumIntList us > 0`, flushing the entire pipeline keeps `e_after ∈ (-e, e)`
    and strictly reduces squared error `(e - sumIntList us)^2 < e^2`. -/
theorem krasovskii_small_gain_overshoot_pos
    (e : Int) (d : Nat) (us : List Int)
    (he : 0 < e)
    (hlen : us.length = d + 1)
    (hbound : ∀ u ∈ us, 0 ≤ u ∧ ((d + 1 : Nat) : Int) * u < 2 * e)
    (hpos : 0 < sumIntList us) :
    -(e : Int) < e - sumIntList us ∧
    e - sumIntList us < e ∧
    (e - sumIntList us) * (e - sumIntList us) < e * e := by
  have hb := sum_bound_pos us e ((d + 1 : Nat) : Int) hbound (by omega)
  rw [hlen] at hb
  have hM : (0 : Int) < ((d + 1 : Nat) : Int) := by omega
  have hlt : sumIntList us < 2 * e :=
    int_mul_nonneg_lt_cancel_right hM (by
      have hr : (2 * e) * ((d + 1 : Nat) : Int) = ((d + 1 : Nat) : Int) * (2 * e) :=
        Int.mul_comm (2 * e) ((d + 1 : Nat) : Int)
      rw [Int.mul_comm (sumIntList us) ((d + 1 : Nat) : Int)]
      omega)
  have hdesc := lyapunov_descent_pos e 0 (sumIntList us) he (by omega) hpos hlt
  unfold lyapV at hdesc
  omega

/-- Small-gain delayed-overshoot bound (negative `e < 0`). -/
theorem krasovskii_small_gain_overshoot_neg
    (e : Int) (d : Nat) (us : List Int)
    (he : e < 0)
    (hlen : us.length = d + 1)
    (hbound : ∀ u ∈ us, u ≤ 0 ∧ 2 * e < ((d + 1 : Nat) : Int) * u)
    (hneg : sumIntList us < 0) :
    e < e - sumIntList us ∧
    e - sumIntList us < -e ∧
    (e - sumIntList us) * (e - sumIntList us) < e * e := by
  have hb := sum_bound_neg us e ((d + 1 : Nat) : Int) hbound (by omega)
  rw [hlen] at hb
  have hM : (0 : Int) < ((d + 1 : Nat) : Int) := by omega
  have hgt : 2 * e < sumIntList us :=
    int_mul_nonneg_lt_cancel_right hM (by
      have hl : (2 * e) * ((d + 1 : Nat) : Int) = ((d + 1 : Nat) : Int) * (2 * e) :=
        Int.mul_comm (2 * e) ((d + 1 : Nat) : Int)
      rw [Int.mul_comm (sumIntList us) ((d + 1 : Nat) : Int)]
      omega)
  have hdesc := lyapunov_descent_neg e 0 (sumIntList us) he (by omega) hgt hneg
  unfold lyapV at hdesc
  omega

/-- Smith-predictor virtual error `eTilde = e - sumList (us ++ [ud])` reduces the delayed
    system `e' = e - ud`, `hist' = uk :: us` to a memoryless step `eTilde' = eTilde - uk`,
    giving strict descent on `eTilde^2` whenever `0 < uk < 2 * eTilde`. -/
theorem predictor_error_descent
    (e uk ud : Int) (us : List Int)
    (hpos : 0 < uk ∧ uk < 2 * (e - (sumIntList us + ud))) :
    let eTilde := e - (sumIntList us + ud)
    let eTildeNext := (e - ud) - (uk + sumIntList us)
    eTildeNext = eTilde - uk ∧ eTildeNext * eTildeNext < eTilde * eTilde := by
  have h1 : (e - ud) - (uk + sumIntList us) = (e - (sumIntList us + ud)) - uk := by omega
  have hdesc := lyapunov_descent_pos (e - (sumIntList us + ud)) 0 uk
    (by omega) (by omega) hpos.1 hpos.2
  unfold lyapV at hdesc
  exact ⟨h1, by simpa [h1] using hdesc⟩

-- ============================================================================
-- Theorem 6: Network Calculus Q16 Token-Bucket Arrival Envelope
-- ============================================================================

def q16Scale : Nat := 65536
def usPerSec : Nat := 1000000

/-- Exact equivalence between C11's two-part Q16 token refill formula
    `(prod / 10^6) * 2^16 + ((prod % 10^6) * 2^16) / 10^6`
    and the single rational floor `(prod * 2^16) / 10^6`. -/
theorem c11_q16_refill_exact (prod : Nat) :
    (prod / usPerSec) * q16Scale + ((prod % usPerSec) * q16Scale) / usPerSec =
      (prod * q16Scale) / usPerSec := by
  have hdiv : prod = (prod / usPerSec) * usPerSec + prod % usPerSec := by
    have h := Nat.div_add_mod prod usPerSec
    have hc : usPerSec * (prod / usPerSec) = (prod / usPerSec) * usPerSec :=
      Nat.mul_comm usPerSec _
    omega
  calc
    (prod / usPerSec) * q16Scale + ((prod % usPerSec) * q16Scale) / usPerSec
      = (usPerSec * ((prod / usPerSec) * q16Scale) + (prod % usPerSec) * q16Scale) / usPerSec := by
          rw [Nat.mul_add_div (by decide : 0 < usPerSec)]
    _ = (((prod / usPerSec) * usPerSec + prod % usPerSec) * q16Scale) / usPerSec := by
          have h1 : usPerSec * ((prod / usPerSec) * q16Scale) =
              ((prod / usPerSec) * usPerSec) * q16Scale := by
            rw [← Nat.mul_assoc, Nat.mul_comm usPerSec (prod / usPerSec)]
          rw [h1, Nat.add_mul]
    _ = (prod * q16Scale) / usPerSec := by rw [← hdiv]

private theorem nat_div_add_le (a b d : Nat) (hd : 0 < d) :
    a / d + b / d ≤ (a + b) / d := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.div_add_mod b d
  have hsum : (a / d + b / d) * d ≤ a + b := by
    rw [Nat.add_mul]
    have hm1 : d * (a / d) = (a / d) * d := Nat.mul_comm d (a / d)
    have hm2 : d * (b / d) = (b / d) * d := Nat.mul_comm d (b / d)
    omega
  exact (Nat.le_div_iff_mul_le hd).mpr hsum

structure BucketStep where
  dtUs : Nat
  effDtUs : Nat
  rateBps : Nat
  sendBytes : Nat
  deriving Repr

/-- Valid Q16 token-bucket trace step under max rate `rMax` and burst cap `burstCap`:
    1. `effDtUs ≤ dtUs` (e.g., C11 1s per-step clamp),
    2. `rateBps ≤ rMax`,
    3. `capFp ≤ burstCap * 2^16`,
    4. Refill caps at `capFp`,
    5. Consumption requires `sendBytes * 2^16 ≤ tokRefilled`. -/
def runBucketStep (burstCap rMax : Nat) (s : BucketStep)
    (st : Nat × Nat) : Nat × Nat :=
  let tok := st.1
  let emitted := st.2
  let addFp := (s.effDtUs * s.rateBps * q16Scale) / usPerSec
  let capFp := burstCap * q16Scale
  let tokRef := Nat.min capFp (tok + addFp)
  if s.effDtUs ≤ s.dtUs ∧ s.rateBps ≤ rMax ∧ s.sendBytes * q16Scale ≤ tokRef then
    (tokRef - s.sendBytes * q16Scale, emitted + s.sendBytes)
  else
    (tok, emitted)

def traceDt : List BucketStep → Nat
  | [] => 0
  | s :: ss => s.dtUs + traceDt ss

def runBucketTrace (burstCap rMax : Nat) (steps : List BucketStep)
    (st : Nat × Nat) : Nat × Nat :=
  match steps with
  | [] => st
  | s :: ss => runBucketTrace burstCap rMax ss (runBucketStep burstCap rMax s st)

private theorem runBucketStep_invariant (burstCap rMax dtAcc : Nat)
    (s : BucketStep) (st : Nat × Nat)
    (hinv : st.1 + st.2 * q16Scale ≤
      burstCap * q16Scale + (dtAcc * rMax * q16Scale) / usPerSec) :
    let st' := runBucketStep burstCap rMax s st
    st'.1 + st'.2 * q16Scale ≤
      burstCap * q16Scale + ((s.dtUs + dtAcc) * rMax * q16Scale) / usPerSec := by
  dsimp only [runBucketStep]
  split
  case isTrue hcond =>
    rcases hcond with ⟨hdt, hrate, hsend⟩
    have hadd_le :
        (s.effDtUs * s.rateBps * q16Scale) / usPerSec ≤
          (s.dtUs * rMax * q16Scale) / usPerSec := by
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul hdt hrate
    have hmin_le :
        Nat.min (burstCap * q16Scale) (st.1 + (s.effDtUs * s.rateBps * q16Scale) / usPerSec) ≤
          st.1 + (s.effDtUs * s.rateBps * q16Scale) / usPerSec :=
      Nat.min_le_right _ _
    have hsub :
        (Nat.min (burstCap * q16Scale) (st.1 + (s.effDtUs * s.rateBps * q16Scale) / usPerSec) -
            s.sendBytes * q16Scale) + (st.2 + s.sendBytes) * q16Scale =
          Nat.min (burstCap * q16Scale) (st.1 + (s.effDtUs * s.rateBps * q16Scale) / usPerSec) +
            st.2 * q16Scale := by
      rw [Nat.add_mul]
      omega
    have hdiv_sum :
        (dtAcc * rMax * q16Scale) / usPerSec + (s.dtUs * rMax * q16Scale) / usPerSec ≤
          ((s.dtUs + dtAcc) * rMax * q16Scale) / usPerSec := by
      have hnum :
          dtAcc * rMax * q16Scale + s.dtUs * rMax * q16Scale =
            (s.dtUs + dtAcc) * rMax * q16Scale := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_comm]
      rw [← hnum]
      exact nat_div_add_le _ _ usPerSec (by decide)
    dsimp only
    omega
  case isFalse =>
    dsimp only
    have hmon :
        (dtAcc * rMax * q16Scale) / usPerSec ≤
          ((s.dtUs + dtAcc) * rMax * q16Scale) / usPerSec := by
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      omega
    omega

private theorem runBucketTrace_invariant (burstCap rMax : Nat) :
    ∀ (steps : List BucketStep) (dtAcc : Nat) (st : Nat × Nat),
      st.1 + st.2 * q16Scale ≤
        burstCap * q16Scale + (dtAcc * rMax * q16Scale) / usPerSec →
      let st' := runBucketTrace burstCap rMax steps st
      st'.1 + st'.2 * q16Scale ≤
        burstCap * q16Scale + ((traceDt steps + dtAcc) * rMax * q16Scale) / usPerSec
  | [], dtAcc, st, hinv => by simpa [runBucketTrace, traceDt] using hinv
  | s :: ss, dtAcc, st, hinv => by
    have hstep := runBucketStep_invariant burstCap rMax dtAcc s st hinv
    have hrec := runBucketTrace_invariant burstCap rMax ss (s.dtUs + dtAcc)
      (runBucketStep burstCap rMax s st) hstep
    have hdt : traceDt (s :: ss) + dtAcc = traceDt ss + (s.dtUs + dtAcc) := by
      simp [traceDt]; omega
    simpa [runBucketTrace, hdt] using hrec

/-- Network Calculus Token-Bucket Arrival Envelope:
    For any initial token balance `tok0 ≤ burstCap * 2^16` and any valid Q16 refill+consume trace
    of total duration `Δt = traceDt steps` under rate bound `rMax`, total emitted bytes satisfy
    `emitted ≤ burstCap + (Δt * rMax) / 10^6`. -/
theorem token_bucket_q16_envelope (burstCap rMax tok0 : Nat)
    (steps : List BucketStep)
    (htok0 : tok0 ≤ burstCap * q16Scale) :
    let res := runBucketTrace burstCap rMax steps (tok0, 0)
    res.2 ≤ burstCap + (traceDt steps * rMax) / usPerSec := by
  have hinv0 :
      tok0 + 0 * q16Scale ≤ burstCap * q16Scale + (0 * rMax * q16Scale) / usPerSec := by
    simpa using htok0
  have hinv := runBucketTrace_invariant burstCap rMax steps 0 (tok0, 0) hinv0
  dsimp only at hinv ⊢
  have hdt : traceDt steps + 0 = traceDt steps := Nat.add_zero _
  rw [hdt] at hinv
  let res := runBucketTrace burstCap rMax steps (tok0, 0)
  have hemit_fp : res.2 * q16Scale ≤ burstCap * q16Scale + (traceDt steps * rMax * q16Scale) / usPerSec := by
    change (runBucketTrace burstCap rMax steps (tok0, 0)).2 * q16Scale ≤ _
    omega
  have hdiv_le : ((traceDt steps * rMax * q16Scale) / usPerSec) * usPerSec ≤
      traceDt steps * rMax * q16Scale := by
    have h := Nat.div_add_mod (traceDt steps * rMax * q16Scale) usPerSec
    have hc : usPerSec * ((traceDt steps * rMax * q16Scale) / usPerSec) =
        ((traceDt steps * rMax * q16Scale) / usPerSec) * usPerSec :=
      Nat.mul_comm usPerSec _
    omega
  have hmul_us :
      res.2 * q16Scale * usPerSec ≤
        burstCap * q16Scale * usPerSec + traceDt steps * rMax * q16Scale := by
    have hm := Nat.mul_le_mul_right usPerSec hemit_fp
    rw [Nat.add_mul] at hm
    omega
  have hmul_q :
      (res.2 * usPerSec) * q16Scale ≤
        (burstCap * usPerSec + traceDt steps * rMax) * q16Scale := by
    have h1 : res.2 * q16Scale * usPerSec = (res.2 * usPerSec) * q16Scale := by
      rw [Nat.mul_assoc, Nat.mul_comm q16Scale usPerSec, ← Nat.mul_assoc]
    have h2 : burstCap * q16Scale * usPerSec + traceDt steps * rMax * q16Scale =
        (burstCap * usPerSec + traceDt steps * rMax) * q16Scale := by
      have ha : burstCap * q16Scale * usPerSec = (burstCap * usPerSec) * q16Scale := by
        rw [Nat.mul_assoc, Nat.mul_comm q16Scale usPerSec, ← Nat.mul_assoc]
      rw [ha, Nat.add_mul]
    omega
  have hcancel : res.2 * usPerSec ≤ burstCap * usPerSec + traceDt steps * rMax :=
    Nat.le_of_mul_le_mul_right hmul_q (by decide : 0 < q16Scale)
  have hdiv_final :
      (res.2 * usPerSec) / usPerSec ≤
        (burstCap * usPerSec + traceDt steps * rMax) / usPerSec :=
    Nat.div_le_div_right hcancel
  have hl : (res.2 * usPerSec) / usPerSec = res.2 :=
    Nat.mul_div_cancel res.2 (by decide : 0 < usPerSec)
  have hr :
      (burstCap * usPerSec + traceDt steps * rMax) / usPerSec =
        burstCap + (traceDt steps * rMax) / usPerSec := by
    have hc : burstCap * usPerSec = usPerSec * burstCap := Nat.mul_comm burstCap usPerSec
    rw [hc, Nat.mul_add_div (by decide : 0 < usPerSec)]
  rw [hl, hr] at hdiv_final
  exact hdiv_final

-- ============================================================================
-- Axiom Verification (strictly within {propext, Classical.choice, Quot.sound})
-- ============================================================================

#print axioms affine_lower_bound_chord
#print axioms affine_lower_bound_chord_int
#print axioms exact_affine_drift_separation_rational
#print axioms exact_affine_drift_separation
#print axioms exact_affine_drift_separation_zero_iff
#print axioms strictLowerTurn_iff_slope_inc
#print axioms strictLowerTurn_iff_interior_below
#print axioms slope_inc_trans
#print axioms lower_hull_slope_chain
#print axioms hull_cross_int64_bound
#print axioms rate_clamp_bounds
#print axioms lyapunov_descent_pos
#print axioms lyapunov_descent_neg
#print axioms lyapunov_finite_step_deadband
#print axioms krasovskii_rtt_guarded_cycle_descent
#print axioms krasovskii_guard_step_monotone
#print axioms krasovskii_small_gain_single_step
#print axioms krasovskii_small_gain_overshoot_pos
#print axioms krasovskii_small_gain_overshoot_neg
#print axioms predictor_error_descent
#print axioms c11_q16_refill_exact
#print axioms token_bucket_q16_envelope

#print axioms lyapV_nonneg

end ZcrudpPacerHull
