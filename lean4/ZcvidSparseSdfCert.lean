/-!
# ZcvidSparseSdfCert.lean — Wave 4 Flagship 2 Formal Verification
# Dynamic 1-Lipschitz Sparse Brick Clipmap SDF + Confidence-Guided Adaptive Subdivision
# ("Mike's Dynamic SDF x Jev Adaptive Refinement")
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies 14 core mathematical invariants of `csrc/zcvid_sparse_sdf.h`:
  1. `lipschitz_empty_brick_pos_sound`            — `f c > r` & 1-Lipschitz ⇒ `∀ x ∈ brick, f x > 0`
  2. `lipschitz_empty_brick_neg_sound`            — `f c < -r` & 1-Lipschitz ⇒ `∀ x ∈ brick, f x < 0`
  3. `lipschitz_empty_brick_uniform_sign`         — `|f c| > r` ⇒ no zero-crossing & uniform sign across brick
  4. `tropical_union_laws`                        — Tropical CSG Union (`min`) assoc / comm / idemp
  5. `tropical_intersect_laws`                    — Tropical CSG Intersection (`max`) assoc / comm / idemp
  6. `tropical_subtract_preserves_lipschitz`      — Subtraction `max(a, -b)` preserves 1-Lipschitz
  7. `tropical_ops_clamp_preserve_lipschitz`      — `min`, `max`, and `clamp` preserve 1-Lipschitz
  8. `tropical_smin_far_exact_and_bounded`        — Quadratic `smin` exact identity when `b - a ≥ k` & tight band `[min - k/4, min]`
  9. `tropical_smin_preserves_lipschitz`          — Quadratic `smin` preserves 1-Lipschitz via monotonicity + shift equivariance
 10. `narrow_band_edit_identity_outside_aabb`     — Clamped narrow-band CSG ops act as exact identity outside `band + k`
 11. `incremental_dirty_brick_equiv`              — Updating edit `idx` leaves `f(x)` bit-identical outside `old_aabb ∪ new_aabb`
 12. `clipmap_exponential_cell_reduction`         — Dyadic clipmap covers `8^(L-1) * G^3` cells with `L * G^3` storage
 13. `conf_q16_bounds_symmetry_and_pruning_mono`  — Exact Q16 confidence `|2p - 65536|` bounds, symmetry & pruning monotonicity
 14. `direct_sdf_sphere_separation_sound`         — Direct SDF sphere push-out eliminates penetration without triangle meshes
-/

namespace ZcvidSparseSdfCert

/-! ## Section 1: 1-Lipschitz Empty-Brick Pruning Soundness -/

/-- A scalar field `f : α → Int` is 1-Lipschitz with respect to a non-negative metric `dist`. -/
def IsOneLipschitz {α : Type} (dist : α → α → Int) (f : α → Int) : Prop :=
  ∀ x y : α, f x - f y ≤ dist x y ∧ f y - f x ≤ dist x y

/-- Theorem 1 (`lipschitz_empty_brick_pos_sound`):
    If `f` is 1-Lipschitz and `f c > r` at brick center `c`, then EVERY point `x` in the
    brick (`dist x c ≤ r`) satisfies `f x > 0` (strictly outside, zero-crossing impossible). -/
theorem lipschitz_empty_brick_pos_sound
    {α : Type} (dist : α → α → Int) (f : α → Int) (c : α) (r : Int)
    (hlip : IsOneLipschitz dist f) (hpos : f c > r) :
    ∀ x : α, dist x c ≤ r → f x > 0 := by
  intro x hdx
  have h := (hlip x c).2
  omega

/-- Theorem 2 (`lipschitz_empty_brick_neg_sound`):
    If `f` is 1-Lipschitz and `f c < -r` at brick center `c`, then EVERY point `x` in the
    brick (`dist x c ≤ r`) satisfies `f x < 0` (strictly inside, zero-crossing impossible). -/
theorem lipschitz_empty_brick_neg_sound
    {α : Type} (dist : α → α → Int) (f : α → Int) (c : α) (r : Int)
    (hlip : IsOneLipschitz dist f) (hneg : f c < -r) :
    ∀ x : α, dist x c ≤ r → f x < 0 := by
  intro x hdx
  have h := (hlip x c).1
  omega

/-- Theorem 3 (`lipschitz_empty_brick_uniform_sign`):
    If `|f c| > r` (i.e. `f c > r ∨ f c < -r`), then the brick has NO zero-crossing (`f x ≠ 0`)
    and every pair of points `(x, y)` in the brick has strictly uniform sign. -/
theorem lipschitz_empty_brick_uniform_sign
    {α : Type} (dist : α → α → Int) (f : α → Int) (c : α) (r : Int)
    (hlip : IsOneLipschitz dist f) (hfar : f c > r ∨ f c < -r) :
    (∀ x : α, dist x c ≤ r → f x ≠ 0) ∧
    (∀ x y : α, dist x c ≤ r → dist y c ≤ r → (f x > 0 ∧ f y > 0) ∨ (f x < 0 ∧ f y < 0)) := by
  cases hfar with
  | inl hpos =>
    have hall := lipschitz_empty_brick_pos_sound dist f c r hlip hpos
    refine ⟨?_, ?_⟩
    · intro x hx
      have hfx := hall x hx
      omega
    · intro x y hx hy
      exact Or.inl ⟨hall x hx, hall y hy⟩
  | inr hneg =>
    have hall := lipschitz_empty_brick_neg_sound dist f c r hlip hneg
    refine ⟨?_, ?_⟩
    · intro x hx
      have hfx := hall x hx
      omega
    · intro x y hx hy
      exact Or.inr ⟨hall x hx, hall y hy⟩

/-! ## Section 2: Tropical CSG Algebra & 1-Lipschitz Preservation -/

/-- Exact integer minimum (Tropical Union). -/
def tMin (a b : Int) : Int := if a ≤ b then a else b

/-- Exact integer maximum (Tropical Intersection). -/
def tMax (a b : Int) : Int := if a ≤ b then b else a

/-- Exact integer clamp to `[lo, hi]`. -/
def tClamp (x lo hi : Int) : Int := tMax lo (tMin x hi)

/-- Theorem 4 (`tropical_union_laws`):
    Tropical Union (`tMin`) is associative, commutative, and idempotent. -/
theorem tropical_union_laws (a b c : Int) :
    tMin (tMin a b) c = tMin a (tMin b c) ∧
    tMin a b = tMin b a ∧
    tMin a a = a := by
  unfold tMin
  split <;> split <;> split <;> omega

/-- Theorem 5 (`tropical_intersect_laws`):
    Tropical Intersection (`tMax`) is associative, commutative, and idempotent. -/
theorem tropical_intersect_laws (a b c : Int) :
    tMax (tMax a b) c = tMax a (tMax b c) ∧
    tMax a b = tMax b a ∧
    tMax a a = a := by
  unfold tMax
  split <;> split <;> split <;> omega

/-- Theorem 6 (`tropical_subtract_preserves_lipschitz`):
    CSG Subtraction `fun x => tMax (a x) (-b x)` preserves the 1-Lipschitz property. -/
theorem tropical_subtract_preserves_lipschitz
    {α : Type} (dist : α → α → Int) (a b : α → Int)
    (ha : IsOneLipschitz dist a) (hb : IsOneLipschitz dist b) :
    IsOneLipschitz dist (fun x => tMax (a x) (-b x)) := by
  intro x y
  have hax := ha x y
  have hbx := hb x y
  unfold tMax
  by_cases h1 : a x ≤ -b x <;> by_cases h2 : a y ≤ -b y <;>
    simp only [h1, h2, ↓reduceIte] <;> omega

/-- Theorem 7 (`tropical_ops_clamp_preserve_lipschitz`):
    Tropical Union (`tMin`), Tropical Intersection (`tMax`), and narrow-band clamping
    (`tClamp · (-B) B`) all preserve the 1-Lipschitz property. -/
theorem tropical_ops_clamp_preserve_lipschitz
    {α : Type} (dist : α → α → Int) (a b : α → Int) (B : Int) (_hB : 0 ≤ B)
    (ha : IsOneLipschitz dist a) (hb : IsOneLipschitz dist b) :
    IsOneLipschitz dist (fun x => tMin (a x) (b x)) ∧
    IsOneLipschitz dist (fun x => tMax (a x) (b x)) ∧
    IsOneLipschitz dist (fun x => tClamp (a x) (-B) B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hax := ha x y
    have hbx := hb x y
    unfold tMin
    by_cases h1 : a x ≤ b x <;> by_cases h2 : a y ≤ b y <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  · intro x y
    have hax := ha x y
    have hbx := hb x y
    unfold tMax
    by_cases h1 : a x ≤ b x <;> by_cases h2 : a y ≤ b y <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  · intro x y
    have hax := ha x y
    unfold tClamp tMax tMin
    by_cases h1 : a x ≤ B <;> by_cases h2 : a y ≤ B <;>
      simp only [h1, h2, ↓reduceIte]
    · by_cases h3 : -B ≤ a x <;> by_cases h4 : -B ≤ a y <;>
        simp only [h3, h4, ↓reduceIte] <;> omega
    · by_cases h3 : -B ≤ a x <;> by_cases h4 : -B ≤ B <;>
        simp only [h3, h4, ↓reduceIte] <;> omega
    · by_cases h3 : -B ≤ B <;> by_cases h4 : -B ≤ a y <;>
        simp only [h3, h4, ↓reduceIte] <;> omega
    · by_cases h3 : -B ≤ B <;>
        simp only [h3, ↓reduceIte] <;> omega

/-! ## Section 3: Finite-Temperature Tropical Smooth-Min (`smin`) -/

/-- Exact denominator-cleared quadratic smooth-min scaled by `4 * k` (for `k > 0`):
      `smin4k a b k = 4 * k * min(a, b) - (max(k - |a - b|, 0))^2`.
    Dividing by `4 * k` yields the exact polynomial `smin(a, b, k) = min(a, b) - h^2 * k / 4`
    implemented in `csrc/zcvid_sparse_sdf.h`. -/
def tAbsDiff (a b : Int) : Int := if a ≤ b then b - a else a - b

def smin4k (a b k : Int) : Int :=
  let diff := tAbsDiff a b
  let h := tMax (k - diff) 0
  4 * k * tMin a b - h * h

/-- Theorem 8 (`tropical_smin_far_exact_and_bounded`):
    For `k > 0`:
    (a) Exact far-field identity: if `b - a ≥ k`, then `smin4k a b k = 4 * k * a`
        (zero blend error outside radius `k`).
    (b) Tight tropical deformation band:
        `4 * k * tMin a b - k * k ≤ smin4k a b k ≤ 4 * k * tMin a b`
        (i.e. `smin` stays within `[min(a, b) - k/4, min(a, b)]`). -/
theorem tropical_smin_far_exact_and_bounded (a b k : Int) (hk : k > 0) :
    (b - a ≥ k → smin4k a b k = 4 * k * a) ∧
    (4 * k * tMin a b - k * k ≤ smin4k a b k ∧ smin4k a b k ≤ 4 * k * tMin a b) := by
  refine ⟨?_, ?_⟩
  · intro hfar
    unfold smin4k tAbsDiff tMax tMin
    have hab : a ≤ b := by omega
    have hkd : k - (b - a) ≤ 0 := by omega
    simp only [hab, hkd, ↓reduceIte]
    omega
  · unfold smin4k tAbsDiff tMax
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte]
      by_cases hkd : k - (b - a) ≤ 0
      · simp only [hkd, ↓reduceIte]
        have hkk : 0 ≤ k * k := Int.mul_nonneg (by omega) (by omega)
        omega
      · simp only [hkd, ↓reduceIte]
        have hh_nonneg : 0 ≤ k - (b - a) := by omega
        have hh_le_k : k - (b - a) ≤ k := by omega
        have hsq_nonneg : 0 ≤ (k - (b - a)) * (k - (b - a)) :=
          Int.mul_nonneg hh_nonneg hh_nonneg
        have hsq_le : (k - (b - a)) * (k - (b - a)) ≤ k * k := by
          have h1 : (k - (b - a)) * (k - (b - a)) ≤ (k - (b - a)) * k :=
            Int.mul_le_mul_of_nonneg_left hh_le_k hh_nonneg
          have h2 : (k - (b - a)) * k ≤ k * k :=
            Int.mul_le_mul_of_nonneg_right hh_le_k (by omega)
          omega
        omega
    · simp only [hab, ↓reduceIte]
      by_cases hkd : k - (a - b) ≤ 0
      · simp only [hkd, ↓reduceIte]
        have hkk : 0 ≤ k * k := Int.mul_nonneg (by omega) (by omega)
        omega
      · simp only [hkd, ↓reduceIte]
        have hh_nonneg : 0 ≤ k - (a - b) := by omega
        have hh_le_k : k - (a - b) ≤ k := by omega
        have hsq_nonneg : 0 ≤ (k - (a - b)) * (k - (a - b)) :=
          Int.mul_nonneg hh_nonneg hh_nonneg
        have hsq_le : (k - (a - b)) * (k - (a - b)) ≤ k * k := by
          have h1 : (k - (a - b)) * (k - (a - b)) ≤ (k - (a - b)) * k :=
            Int.mul_le_mul_of_nonneg_left hh_le_k hh_nonneg
          have h2 : (k - (a - b)) * k ≤ k * k :=
            Int.mul_le_mul_of_nonneg_right hh_le_k (by omega)
          omega
        omega

/-- Helper: `smin4k` is shift-equivariant: `smin4k (a + δ) (b + δ) k = smin4k a b k + 4 * k * δ`. -/
private theorem smin4k_shift (a b k δ : Int) :
    smin4k (a + δ) (b + δ) k = smin4k a b k + 4 * k * δ := by
  unfold smin4k tAbsDiff tMin
  by_cases hab : a ≤ b
  · have habd : a + δ ≤ b + δ := by omega
    have hdiff : (b + δ) - (a + δ) = b - a := by omega
    simp only [hab, habd, hdiff, ↓reduceIte]
    have hm : 4 * k * (a + δ) = 4 * k * a + 4 * k * δ := Int.mul_add (4 * k) a δ
    omega
  · have habd : ¬ (a + δ ≤ b + δ) := by omega
    have hdiff : (a + δ) - (b + δ) = a - b := by omega
    simp only [hab, habd, hdiff, ↓reduceIte]
    have hm : 4 * k * (b + δ) = 4 * k * b + 4 * k * δ := Int.mul_add (4 * k) b δ
    omega

/-- Helper: `smin4k` is symmetric in `(a, b)`. -/
private theorem smin4k_comm (a b k : Int) : smin4k a b k = smin4k b a k := by
  unfold smin4k tAbsDiff tMin
  by_cases hab : a ≤ b
  · by_cases hba : b ≤ a
    · have heq : a = b := by omega
      subst heq
      rfl
    · simp only [hab, hba, ↓reduceIte]
  · have hba : b ≤ a := by omega
    simp only [hab, hba, ↓reduceIte]

/-- Helper: `smin4k` is monotone in its first argument (`a1 ≤ a2 → smin4k a1 b k ≤ smin4k a2 b k`). -/
private theorem smin4k_mono_left (a1 a2 b k : Int) (hk : k > 0) (hle : a1 ≤ a2) :
    smin4k a1 b k ≤ smin4k a2 b k := by
  -- Use `smin4k_shift` with `δ = -b` to reduce to `b = 0`!
  suffices h0 : ∀ x1 x2 : Int, x1 ≤ x2 → smin4k x1 0 k ≤ smin4k x2 0 k by
    have hs1 := smin4k_shift a1 b k (-b)
    have hs2 := smin4k_shift a2 b k (-b)
    have hsub : b + -b = 0 := by omega
    rw [hsub] at hs1 hs2
    have h := h0 (a1 + -b) (a2 + -b) (by omega)
    omega
  intro x1 x2 hx
  -- For `b = 0`, `f(x) = smin4k x 0 k` is:
  --   x ≤ -k:       4*k*x
  --   -k ≤ x ≤ k:   -(x - k)^2   (wait: check!
  --     if x ≤ 0 and -k ≤ x: 4*k*x - (k + x)^2 = -(x - k)^2 !
  --     if 0 ≤ x ≤ k:        0 - (k - x)^2     = -(x - k)^2 !!)
  --   x ≥ k:        0
  -- That piecewise formula is manifestly non-decreasing everywhere!
  have hchar : ∀ x : Int,
      (x ≤ -k → smin4k x 0 k = 4 * k * x) ∧
      (-k ≤ x ∧ x ≤ k → smin4k x 0 k = -((k - x) * (k - x))) ∧
      (k ≤ x → smin4k x 0 k = 0) := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · intro hx1
      unfold smin4k tAbsDiff tMax tMin
      have h1 : x ≤ 0 := by omega
      have h2 : k - (0 - x) ≤ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · intro ⟨hlo, hhi⟩
      unfold smin4k tAbsDiff tMax tMin
      by_cases h0 : x ≤ 0
      · by_cases hkd : k - (0 - x) ≤ 0
        · simp only [h0, hkd, ↓reduceIte]
          have hxk : x = -k := by omega
          rw [hxk]
          have heq1 : k - -k = 2 * k := by omega
          rw [heq1]
          have h1 : (2 * k) * (2 * k) = 4 * (k * k) := by
            rw [Int.mul_assoc, ← Int.mul_assoc k 2 k, Int.mul_comm k 2,
                Int.mul_assoc 2 k k, ← Int.mul_assoc 2 2 (k * k)]
            rfl
          have h2 : 4 * k * -k = -(4 * (k * k)) := by
            rw [Int.mul_neg, Int.mul_assoc]
          omega
        · simp only [h0, hkd, ↓reduceIte]
          have hsum : k - (0 - x) = k + x := by omega
          rw [hsum]
          have hexp1 : (k + x) * (k + x) = k * k + 2 * (k * x) + x * x := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm x k]
            omega
          have hexp2 : (k - x) * (k - x) = k * k - 2 * (k * x) + x * x := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x k]
            omega
          have hm4 : 4 * k * x = 4 * (k * x) := Int.mul_assoc 4 k x
          omega
      · by_cases hkd : k - (x - 0) ≤ 0
        · simp only [h0, hkd, ↓reduceIte]
          have hxk : x = k := by omega
          rw [hxk]
          have hz : k - k = 0 := by omega
          rw [hz]
          omega
        · simp only [h0, hkd, ↓reduceIte]
          have hsub : x - 0 = x := by omega
          rw [hsub]
          omega
    · intro hx1
      unfold smin4k tAbsDiff tMax tMin
      have h0 : ¬ (x ≤ 0) := by omega
      have h2 : k - (x - 0) ≤ 0 := by omega
      simp only [h0, h2, ↓reduceIte]
      omega
  have hc1 := hchar x1
  have hc2 := hchar x2
  -- Monotonicity across the 3 regions `(-∞, -k]`, `[-k, k]`, `[k, +∞)`:
  have hmid_mono : ∀ u v : Int, -k ≤ u → u ≤ v → v ≤ k →
      -((k - u) * (k - u)) ≤ -((k - v) * (k - v)) := by
    intro u v _hlo huv hhi
    have h1 : 0 ≤ k - v := by omega
    have h2 : k - v ≤ k - u := by omega
    have hsq1 : (k - v) * (k - v) ≤ (k - v) * (k - u) :=
      Int.mul_le_mul_of_nonneg_left h2 h1
    have hsq2 : (k - v) * (k - u) ≤ (k - u) * (k - u) :=
      Int.mul_le_mul_of_nonneg_right h2 (by omega)
    omega
  have hbound_negk : 4 * k * (-k) = -((k - (-k)) * (k - (-k))) := by
    have heq1 : k - (-k) = 2 * k := by omega
    rw [heq1]
    have h1 : (2 * k) * (2 * k) = 4 * (k * k) := by
      rw [Int.mul_assoc, ← Int.mul_assoc k 2 k, Int.mul_comm k 2,
          Int.mul_assoc 2 k k, ← Int.mul_assoc 2 2 (k * k)]
      rfl
    have h2 : 4 * k * (-k) = -(4 * (k * k)) := by
      rw [Int.mul_neg, Int.mul_assoc]
    omega
  by_cases h1a : x1 ≤ -k
  · rw [hc1.1 h1a]
    by_cases h2a : x2 ≤ -k
    · rw [hc2.1 h2a]
      exact Int.mul_le_mul_of_nonneg_left hx (by omega)
    · by_cases h2b : x2 ≤ k
      · rw [hc2.2.1 ⟨by omega, h2b⟩]
        have hstep1 : 4 * k * x1 ≤ 4 * k * (-k) :=
          Int.mul_le_mul_of_nonneg_left h1a (by omega)
        have hstep2 := hmid_mono (-k) x2 (by omega) (by omega) h2b
        omega
      · rw [hc2.2.2 (by omega)]
        have hstep1 : 4 * k * x1 ≤ 4 * k * (-k) :=
          Int.mul_le_mul_of_nonneg_left h1a (by omega)
        have hkk : 0 ≤ (k - (-k)) * (k - (-k)) := Int.mul_nonneg (by omega) (by omega)
        omega
  · by_cases h1b : x1 ≤ k
    · rw [hc1.2.1 ⟨by omega, h1b⟩]
      by_cases h2b : x2 ≤ k
      · rw [hc2.2.1 ⟨by omega, h2b⟩]
        exact hmid_mono x1 x2 (by omega) hx h2b
      · rw [hc2.2.2 (by omega)]
        have hsq : 0 ≤ (k - x1) * (k - x1) := Int.mul_nonneg (by omega) (by omega)
        omega
    · rw [hc1.2.2 (by omega), hc2.2.2 (by omega)]
      omega

/-- Theorem 9 (`tropical_smin_preserves_lipschitz`):
    For any `k > 0` and any 1-Lipschitz fields `a, b`, the scaled quadratic smooth-min
    `smin4k (a x) (b x) k` is `(4 * k)`-Lipschitz — i.e., `smin(a, b, k) = smin4k / (4k)`
    is strictly **1-Lipschitz**! -/
theorem tropical_smin_preserves_lipschitz
    {α : Type} (dist : α → α → Int) (a b : α → Int) (k : Int) (hk : k > 0)
    (ha : IsOneLipschitz dist a) (hb : IsOneLipschitz dist b) :
    ∀ x y : α,
      smin4k (a x) (b x) k - smin4k (a y) (b y) k ≤ 4 * k * dist x y ∧
      smin4k (a y) (b y) k - smin4k (a x) (b x) k ≤ 4 * k * dist x y := by
  have hstep : ∀ u v : α,
      a u ≤ a v + dist u v → b u ≤ b v + dist u v →
      smin4k (a u) (b u) k ≤ smin4k (a v) (b v) k + 4 * k * dist u v := by
    intro u v hau hbu
    have h1 : smin4k (a u) (b u) k ≤ smin4k (a v + dist u v) (b u) k :=
      smin4k_mono_left (a u) (a v + dist u v) (b u) k hk hau
    have h2 : smin4k (a v + dist u v) (b u) k ≤
              smin4k (a v + dist u v) (b v + dist u v) k := by
      rw [smin4k_comm (a v + dist u v) (b u) k,
          smin4k_comm (a v + dist u v) (b v + dist u v) k]
      exact smin4k_mono_left (b u) (b v + dist u v) (a v + dist u v) k hk hbu
    have h3 := smin4k_shift (a v) (b v) k (dist u v)
    omega
  intro x y
  have hax := ha x y
  have hbx := hb x y
  have h1 := hstep x y (by omega) (by omega)
  have h2 : smin4k (a y) (b y) k ≤ smin4k (a x) (b x) k + 4 * k * dist x y := by
    have h2a : smin4k (a y) (b y) k ≤ smin4k (a x + dist x y) (b y) k :=
      smin4k_mono_left (a y) (a x + dist x y) (b y) k hk (by omega)
    have h2b : smin4k (a x + dist x y) (b y) k ≤
               smin4k (a x + dist x y) (b x + dist x y) k := by
      rw [smin4k_comm (a x + dist x y) (b y) k,
          smin4k_comm (a x + dist x y) (b x + dist x y) k]
      exact smin4k_mono_left (b y) (b x + dist x y) (a x + dist x y) k hk (by omega)
    have h2c := smin4k_shift (a x) (b x) k (dist x y)
    omega
  exact ⟨by omega, by omega⟩

/-! ## Section 4: Narrow-Band Locality & Incremental Dirty-Brick Equivalence -/

/-- Theorem 10 (`narrow_band_edit_identity_outside_aabb`):
    For any narrow-band state `d ∈ [-B, B]` (`B ≥ 0`) and any primitive distance `d_edit ≥ B + k`
    (`k > 0`) outside the edit's expanded influence AABB:
      - Union `tMin d (tClamp d_edit (-B) B) = d`
      - Subtract `tMax d (tClamp (-d_edit) (-B) B) = d`
      - Smooth-Union `smin4k d d_edit k = 4 * k * d` (exact identity!)
      - Smooth-Subtract `-smin4k (-d) d_edit k = 4 * k * d` (exact identity!). -/
theorem narrow_band_edit_identity_outside_aabb
    (d d_edit B k : Int) (hk : k > 0)
    (hd_lo : -B ≤ d) (hd_hi : d ≤ B) (hfar : d_edit ≥ B + k) :
    tMin d (tClamp d_edit (-B) B) = d ∧
    tMax d (tClamp (-d_edit) (-B) B) = d ∧
    smin4k d d_edit k = 4 * k * d ∧
    -(smin4k (-d) d_edit k) = 4 * k * d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold tClamp tMax tMin
    by_cases h1 : d_edit ≤ B <;> by_cases h2 : -B ≤ B <;> by_cases h3 : d ≤ B <;>
      simp only [h1, h2, h3, ↓reduceIte] <;> omega
  · unfold tClamp tMax tMin
    by_cases h1 : -d_edit ≤ B <;> by_cases h2 : -B ≤ -d_edit <;> by_cases h3 : d ≤ -B <;>
      simp only [h1, h2, h3, ↓reduceIte] <;> omega
  · exact (tropical_smin_far_exact_and_bounded d d_edit k hk).1 (by omega)
  · have hs := (tropical_smin_far_exact_and_bounded (-d) d_edit k hk).1 (by omega)
    rw [hs]
    have hneg : 4 * k * (-d) = -(4 * k * d) := Int.mul_neg (4 * k) d
    omega

/-- Abstract CSG edit step: either affects `x` (when `inAabb x` holds) or acts as identity. -/
structure SdfEditOp (α : Type) where
  inAabb : α → Prop
  apply  : α → Int → Int
  local_id : ∀ x d, ¬ inAabb x → apply x d = d

/-- Sequential evaluation of an edit list starting from narrow-band background `init`. -/
def evalEditList {α : Type} (edits : List (SdfEditOp α)) (x : α) (init : Int) : Int :=
  edits.foldl (fun acc e => e.apply x acc) init

/-- Theorem 11 (`incremental_dirty_brick_equiv`):
    Replacing edit `e_old` with `e_new` inside any CSG edit list `pre ++ [e_old] ++ post`
    produces the **exact same SDF value** at every point `x ∉ old_aabb ∪ new_aabb`.
    Therefore, incremental dirty-brick updates touching ONLY `old_aabb ∪ new_aabb` are
    100% bit-exact equivalent to a full rebuild! -/
theorem incremental_dirty_brick_equiv
    {α : Type} (pre post : List (SdfEditOp α)) (e_old e_new : SdfEditOp α)
    (x : α) (init : Int)
    (h_not_old : ¬ e_old.inAabb x) (h_not_new : ¬ e_new.inAabb x) :
    evalEditList (pre ++ [e_new] ++ post) x init =
    evalEditList (pre ++ [e_old] ++ post) x init := by
  unfold evalEditList
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [e_new.local_id x _ h_not_new, e_old.local_id x _ h_not_old]

/-! ## Section 5: Dyadic Clipmap Exponential Cell Reduction -/

/-- Exact 3D cube helper. -/
def cube (n : Nat) : Nat := n * n * n

/-- Helper: `cube (a * b) = cube a * cube b`. -/
private theorem cube_mul (a b : Nat) : cube (a * b) = cube a * cube b := by
  unfold cube
  -- Normalize associativity and commutativity of Nat multiplication step by step
  have h1 : a * b * (a * b) = a * a * (b * b) := by
    rw [Nat.mul_assoc a b (a * b), ← Nat.mul_assoc b a b, Nat.mul_comm b a,
        Nat.mul_assoc a b b, ← Nat.mul_assoc a a (b * b)]
  rw [h1]
  rw [Nat.mul_assoc (a * a) (b * b) (a * b), ← Nat.mul_assoc (b * b) a b,
      Nat.mul_comm (b * b) a, Nat.mul_assoc a (b * b) b,
      ← Nat.mul_assoc (a * a) a (b * b * b)]

/-- Helper: `cube (2 ^ k) = 8 ^ k`. -/
private theorem cube_pow_two (k : Nat) : cube (2 ^ k) = 8 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, cube_mul, ih, Nat.pow_succ]
    rfl

/-- Helper: `k + 1 < 8 ^ k` for every `k ≥ 1`. -/
private theorem succ_lt_eight_pow (k : Nat) (hk : k ≥ 1) : k + 1 < 8 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      decide
    · have hm1 : m ≥ 1 := by omega
      have hprev := ih hm1
      rw [Nat.pow_succ]
      omega

/-- Theorem 12 (`clipmap_exponential_cell_reduction`):
    A nested dyadic clipmap with `L ≥ 2` levels of `G^3` cells (`G ≥ 1`) covers a virtual
    fine-resolution volume of `(G * 2^(L-1))^3 = 8^(L-1) * G^3` cells using only `L * G^3`
    directory slots, achieving strictly exponential cell reduction (`L * G^3 < (G * 2^(L-1))^3`),
    and specifically for `L = 4` levels: `512x` virtual volume per level (`128x` total vs flat)! -/
theorem clipmap_exponential_cell_reduction (L G : Nat) (hL : L ≥ 2) (hG : G ≥ 1) :
    cube (G * 2 ^ (L - 1)) = 8 ^ (L - 1) * cube G ∧
    L * cube G < cube (G * 2 ^ (L - 1)) ∧
    8 ^ (4 - 1) = 512 := by
  have h1 : cube (G * 2 ^ (L - 1)) = 8 ^ (L - 1) * cube G := by
    rw [cube_mul, cube_pow_two, Nat.mul_comm]
  refine ⟨h1, ?_, by decide⟩
  rw [h1]
  have hcube_pos : 0 < cube G := by
    unfold cube
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlt : L < 8 ^ (L - 1) := by
    have h := succ_lt_eight_pow (L - 1) (by omega)
    have heq : (L - 1) + 1 = L := by omega
    rw [heq] at h
    exact h
  exact Nat.mul_lt_mul_of_pos_right hlt hcube_pos

/-! ## Section 6: Confidence-Guided Adaptive Subdivision ("Jev Pixels x Clipmap") -/

/-- Exact Q16 confidence `|2p - 65536|` matching `zc_sdf_conf_q16`. -/
def confQ16 (p : Nat) : Nat :=
  if 2 * p ≥ 65536 then 2 * p - 65536 else 65536 - 2 * p

/-- Pruning predicate: cell prunes when confidence meets or exceeds threshold `thresh`. -/
def shouldPruneQ16 (p thresh : Nat) : Prop :=
  confQ16 p ≥ thresh

/-- Exact integer distance from maximum-uncertainty midpoint `32768`. -/
def distMidQ16 (p : Nat) : Nat :=
  if p ≥ 32768 then p - 32768 else 32768 - p

/-- Helper: `confQ16 p = 2 * distMidQ16 p` for every `p : Nat`. -/
private theorem confQ16_eq_two_distMid (p : Nat) : confQ16 p = 2 * distMidQ16 p := by
  unfold confQ16 distMidQ16
  by_cases h : p ≥ 32768
  · have h2 : 2 * p ≥ 65536 := by omega
    simp only [h, h2, ↓reduceIte]
    omega
  · have h2 : ¬ (2 * p ≥ 65536) := by omega
    simp only [h, h2, ↓reduceIte]
    omega

/-- Theorem 13 (`conf_q16_bounds_symmetry_and_pruning_mono`):
    For exact Q16 occupancy `p ∈ [0, 65536]`:
      (a) `confQ16 p ≤ 65536`, `confQ16 0 = 65536`, `confQ16 65536 = 65536`, `confQ16 32768 = 0`.
      (b) Exact symmetry: `confQ16 (65536 - p) = confQ16 p`.
      (c) Threshold monotonicity: `t1 ≤ t2 → shouldPruneQ16 p t2 → shouldPruneQ16 p t1`.
      (d) Certainty monotonicity: `distMidQ16 p1 ≤ distMidQ16 p2 → confQ16 p1 ≤ confQ16 p2`.
      (e) Lossless boundary preservation: `shouldPruneQ16 p 65536 ↔ (p = 0 ∨ p = 65536)`. -/
theorem conf_q16_bounds_symmetry_and_pruning_mono
    (p p1 p2 t1 t2 : Nat) (hp : p ≤ 65536) :
    (confQ16 p ≤ 65536 ∧ confQ16 0 = 65536 ∧ confQ16 65536 = 65536 ∧ confQ16 32768 = 0) ∧
    (confQ16 (65536 - p) = confQ16 p) ∧
    (t1 ≤ t2 → shouldPruneQ16 p t2 → shouldPruneQ16 p t1) ∧
    (distMidQ16 p1 ≤ distMidQ16 p2 → confQ16 p1 ≤ confQ16 p2) ∧
    (shouldPruneQ16 p 65536 ↔ (p = 0 ∨ p = 65536)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold confQ16
      by_cases h : 2 * p ≥ 65536 <;> simp only [h, ↓reduceIte] <;> omega
    · unfold confQ16
      have h : ¬ (2 * 0 ≥ 65536) := by omega
      simp only [h, ↓reduceIte]
    · unfold confQ16
      have h : 2 * 65536 ≥ 65536 := by omega
      simp only [h, ↓reduceIte]
    · unfold confQ16
      have h : 2 * 32768 ≥ 65536 := by omega
      simp only [h, ↓reduceIte]
  · unfold confQ16
    by_cases h1 : 2 * (65536 - p) ≥ 65536 <;> by_cases h2 : 2 * p ≥ 65536 <;>
      simp only [h1, h2, ↓reduceIte] <;> omega
  · intro ht hpr
    unfold shouldPruneQ16 at *
    omega
  · intro hdm
    rw [confQ16_eq_two_distMid p1, confQ16_eq_two_distMid p2]
    omega
  · unfold shouldPruneQ16 confQ16
    by_cases h : 2 * p ≥ 65536 <;> simp only [h, ↓reduceIte] <;> omega

/-! ## Section 7: Direct SDF Physics — Sphere Penetration & Separation Push-Out -/

/-- Theorem 14 (`direct_sdf_sphere_separation_sound`):
    Given a 1-Lipschitz SDF `f`, a sphere of radius `R > 0` at center `c` penetrating the
    surface (`f c < R`, penetration depth `pen = R - f c > 0`):
    (a) Any push-out displacement `c'` of length `dist c' c ≤ pen` satisfies `f c' ≤ R`
        (cannot jump past a flat surface into tunneling).
    (b) Pushing along the exact SDF gradient (`f c' = f c + pen`) resolves penetration to
        exact surface tangency (`f c' = R`, zero residual penetration) with zero triangle meshes. -/
theorem direct_sdf_sphere_separation_sound
    {α : Type} (dist : α → α → Int) (f : α → Int) (c c' : α) (R : Int)
    (_hR : R > 0) (hlip : IsOneLipschitz dist f) (hpen : f c < R) :
    let pen := R - f c
    pen > 0 ∧
    (dist c' c ≤ pen → f c' ≤ R) ∧
    (f c' = f c + pen → f c' = R) := by
  intro pen
  refine ⟨by omega, ?_, ?_⟩
  · intro hdist
    have h := (hlip c' c).1
    omega
  · intro hgrad
    omega

end ZcvidSparseSdfCert

#print axioms ZcvidSparseSdfCert.lipschitz_empty_brick_pos_sound
#print axioms ZcvidSparseSdfCert.lipschitz_empty_brick_neg_sound
#print axioms ZcvidSparseSdfCert.lipschitz_empty_brick_uniform_sign
#print axioms ZcvidSparseSdfCert.tropical_union_laws
#print axioms ZcvidSparseSdfCert.tropical_intersect_laws
#print axioms ZcvidSparseSdfCert.tropical_subtract_preserves_lipschitz
#print axioms ZcvidSparseSdfCert.tropical_ops_clamp_preserve_lipschitz
#print axioms ZcvidSparseSdfCert.tropical_smin_far_exact_and_bounded
#print axioms ZcvidSparseSdfCert.tropical_smin_preserves_lipschitz
#print axioms ZcvidSparseSdfCert.narrow_band_edit_identity_outside_aabb
#print axioms ZcvidSparseSdfCert.incremental_dirty_brick_equiv
#print axioms ZcvidSparseSdfCert.clipmap_exponential_cell_reduction
#print axioms ZcvidSparseSdfCert.conf_q16_bounds_symmetry_and_pruning_mono
#print axioms ZcvidSparseSdfCert.direct_sdf_sphere_separation_sound
