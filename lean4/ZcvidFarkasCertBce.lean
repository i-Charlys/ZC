/-!
# Brique 9 — Farkas-Certified Polyhedral Proof-Carrying BCE, Overflow & Range-Disjointness
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formalizes exact cleared-denominator rational Farkas certificates for arbitrary-dimension
integer polyhedra `P = { x ∈ ℤ^d | ∀ i < m, ⟨A_i, x⟩ ≤ b_i }`, providing a tiny trusted
proof-carrying checker for:

1. **Exact Integer Vector & Row-Combination Algebra** (arbitrary dimension `d`, arbitrary `m`):
   - `dot`, `scaleVec`, `negVec`, `addVec`, `subVec`, `zeroVec`, `isZeroVec`, `nonnegVec`,
     `vecEquiv`, `combineRows`, `satisfiesPoly`, `evalAffine`.
   - Fundamental linearity and monotonicity lemmas with zero dimension hardcoding.

2. **General Polyhedral Farkas Soundness (`farkas_upper_sound`, `farkas_lower_sound`, `farkas_infeasible_sound`)**:
   - Exact integer-scaled rational dual witness `y_i = p_i / q` (`p_i ≥ 0`, `q > 0`).
   - Constant and parametric (affine-expression) upper/lower bounds.
   - Strict inequality and infeasibility (dead-branch elimination) soundness.

3. **Certified Polyhedral BCE, Overflow-Freedom & Slice-Range Disjointness**:
   - `farkas_bce_sound` (constant length) and `farkas_bce_parametric_sound` (affine length `len(x)`).
   - `farkas_no_overflow_sound` with `i32` / `i64` corollaries.
   - `farkas_disjoint_ranges_sound` and `farkas_disjoint_subslice_bce_sound` (proving C11
     `restrict` non-aliasing + BCE without runtime checks).

4. **Bilinear / 2D-Grid & 3D-Tensor Lifting Soundness**:
   - `grid2d_index_bounds`, `grid2d_index_injective`, `farkas_2d_stencil_sound`,
     `farkas_3d_tensor_sound`.

5. **Certificate Algebra & Composition**:
   - Positive scaling, additive composition, bound relaxation, polyhedron strengthening
     (constraint padding), and affine transitivity.

6. **Computable Decidable Checkers & Soundness Bridges**:
   - Executable `Bool` verifiers (`checkUpperCert`, `checkAffineUpperCert`, `checkBceCert`,
     `checkOverflowCert`, `checkDisjointCert`, `checkInfeasibleCert`, `checkStencil2DCert`)
     mirroring `csrc/zcvid_farkas_cert.h` and `python/verify_farkas_cert.py` line-for-line,
     each paired with a machine-checked soundness theorem.

7. **Machine-Verified Concrete Instances**:
   - 2D stencil `(y + 1) * W + (x - 1)` on parametric `H × W` grid,
   - strided access `2 * i + 3 * j + 1` with fractional Farkas denominator `q = 2`,
   - disjoint slices `[0, mid)` vs `[mid, n)`,
   - infeasible dead branch (`2*x + 2*y ≥ 9` vs `x + y ≤ 4`).
-/

namespace ZcvidFarkasCertBce

/-! ## Section 1: Exact Integer Vector Algebra (Arbitrary Dimension `d`) -/

/-- Exact integer inner product of two vectors (short-circuits at shorter length). -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Multiply every coordinate of a vector by an integer scalar `q`. -/
def scaleVec (q : Int) : List Int → List Int
  | [] => []
  | a :: as => (q * a) :: scaleVec q as

/-- Negate every coordinate of a vector. -/
def negVec : List Int → List Int
  | [] => []
  | a :: as => (-a) :: negVec as

/-- Componentwise vector addition, zero-padding the shorter vector. -/
def addVec : List Int → List Int → List Int
  | [], v => v
  | u, [] => u
  | a :: as, b :: bs => (a + b) :: addVec as bs

/-- Componentwise vector subtraction `u - v`, zero-padding the shorter vector. -/
def subVec (u v : List Int) : List Int :=
  addVec u (negVec v)

/-- Zero vector of dimension `d`. -/
def zeroVec (d : Nat) : List Int :=
  List.replicate d 0

/-- Predicate asserting every entry of `v` is zero (independent of length). -/
def isZeroVec (v : List Int) : Prop :=
  ∀ a ∈ v, a = 0

/-- Predicate asserting every dual multiplier `pi ∈ p` is non-negative. -/
def nonnegVec (p : List Int) : Prop :=
  ∀ pi ∈ p, 0 ≤ pi

/-- Read coordinate `k` of a vector, defaulting to `0` out of bounds. -/
def getCoeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => getCoeff as k

/-- Zero-padded vector equivalence (handles trailing zeros / differing lengths cleanly). -/
def vecEquiv (u v : List Int) : Prop :=
  ∀ k : Nat, getCoeff u k = getCoeff v k

/-- Linear combination of rows `∑_i p_i · A_i` for arbitrary constraint count `m` and dimension `d`. -/
def combineRows : List Int → List (List Int) → List Int
  | [], _ => []
  | _, [] => []
  | pi :: ps, row :: rows => addVec (scaleVec pi row) (combineRows ps rows)

/-- Polyhedral membership `∀ i, ⟨A_i, x⟩ ≤ b_i`. -/
def satisfiesPoly : List (List Int) → List Int → List Int → Prop
  | [], _, _ => True
  | _, [], _ => True
  | row :: rows, bi :: bs, x => dot row x ≤ bi ∧ satisfiesPoly rows bs x

/-- Affine expression `⟨c, x⟩ + c0`. -/
def evalAffine (c : List Int) (c0 : Int) (x : List Int) : Int :=
  dot c x + c0

theorem dot_nil_left (x : List Int) : dot [] x = 0 := by
  rfl

theorem dot_nil_right (u : List Int) : dot u [] = 0 := by
  cases u <;> rfl

theorem dot_comm (u v : List Int) : dot u v = dot v u := by
  induction u generalizing v with
  | nil =>
      rw [dot_nil_left, dot_nil_right]
  | cons a as ih =>
      cases v with
      | nil =>
          simp [dot]
      | cons b bs =>
          simp only [dot, ih bs, Int.mul_comm]

theorem dot_scaleVec_left (q : Int) (u x : List Int) :
    dot (scaleVec q u) x = q * dot u x := by
  induction u generalizing x with
  | nil =>
      simp [scaleVec, dot]
  | cons a as ih =>
      cases x with
      | nil =>
          simp [scaleVec, dot]
      | cons z zs =>
          simp only [scaleVec, dot, ih zs]
          rw [Int.mul_add, Int.mul_assoc]

theorem dot_negVec_left (u x : List Int) :
    dot (negVec u) x = - dot u x := by
  induction u generalizing x with
  | nil =>
      simp [negVec, dot]
  | cons a as ih =>
      cases x with
      | nil =>
          simp [negVec, dot]
      | cons z zs =>
          simp only [negVec, dot, ih zs]
          rw [Int.neg_mul]
          omega

theorem dot_addVec_left (u v x : List Int) :
    dot (addVec u v) x = dot u x + dot v x := by
  induction u generalizing v x with
  | nil =>
      simp [addVec, dot]
  | cons a as ih =>
      cases v with
      | nil =>
          simp [addVec, dot]
      | cons b bs =>
          cases x with
          | nil =>
              simp [addVec, dot]
          | cons z zs =>
              simp only [addVec, dot, ih bs zs]
              rw [Int.add_mul]
              omega

theorem dot_subVec_left (u v x : List Int) :
    dot (subVec u v) x = dot u x - dot v x := by
  unfold subVec
  rw [dot_addVec_left, dot_negVec_left]
  omega

theorem dot_isZeroVec_left {u : List Int} (hu : isZeroVec u) (x : List Int) :
    dot u x = 0 := by
  induction u generalizing x with
  | nil =>
      rfl
  | cons a as ih =>
      cases x with
      | nil =>
          rfl
      | cons z zs =>
          have ha : a = 0 := hu a (by simp)
          have has : isZeroVec as := fun b hb => hu b (by simp [hb])
          simp only [dot, ha, Int.zero_mul, ih has zs]
          omega

theorem isZeroVec_zeroVec (d : Nat) : isZeroVec (zeroVec d) := by
  intro a ha
  unfold zeroVec at ha
  exact (List.mem_replicate.mp ha).2

theorem dot_zeroVec_left (d : Nat) (x : List Int) :
    dot (zeroVec d) x = 0 :=
  dot_isZeroVec_left (isZeroVec_zeroVec d) x

theorem vecEquiv_refl (u : List Int) : vecEquiv u u :=
  fun _ => rfl

theorem vecEquiv_symm {u v : List Int} (h : vecEquiv u v) : vecEquiv v u :=
  fun k => (h k).symm

theorem vecEquiv_trans {u v w : List Int} (h1 : vecEquiv u v) (h2 : vecEquiv v w) :
    vecEquiv u w :=
  fun k => (h1 k).trans (h2 k)

theorem eq_implies_vecEquiv {u v : List Int} (h : u = v) : vecEquiv u v := by
  subst h
  exact vecEquiv_refl u

theorem vecEquiv_dot_eq {u v : List Int} (h : vecEquiv u v) (x : List Int) :
    dot u x = dot v x := by
  induction x generalizing u v with
  | nil =>
      rw [dot_nil_right, dot_nil_right]
  | cons z zs ih =>
      cases u with
      | nil =>
          cases v with
          | nil => rfl
          | cons b bs =>
              have hb : 0 = b := h 0
              have htail : vecEquiv [] bs := fun k => h (k + 1)
              have iht := ih htail
              simp only [dot, ← hb, Int.zero_mul] at iht ⊢
              omega
      | cons a as =>
          cases v with
          | nil =>
              have ha : a = 0 := h 0
              have htail : vecEquiv as [] := fun k => h (k + 1)
              have iht := ih htail
              simp only [dot, ha, Int.zero_mul] at iht ⊢
              omega
          | cons b bs =>
              have hab : a = b := h 0
              have htail : vecEquiv as bs := fun k => h (k + 1)
              simp only [dot, hab, ih htail]

theorem dot_combineRows (p : List Int) (A : List (List Int)) (x : List Int) :
    dot (combineRows p A) x = dot p (A.map (fun row => dot row x)) := by
  induction p generalizing A with
  | nil =>
      simp [combineRows, dot]
  | cons pi ps ih =>
      cases A with
      | nil =>
          simp [combineRows, dot]
      | cons row rows =>
          simp only [combineRows, List.map_cons, dot]
          rw [dot_addVec_left, dot_scaleVec_left, ih rows]

/-- Positive integer left-cancellation for `≤` (pure Core, no Mathlib). -/
theorem int_mul_le_cancel_pos {q a b : Int} (hq : 0 < q) (h : q * a ≤ q * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b + 1 ≤ a := by omega
    have hmul : q * (b + 1) ≤ q * a := Int.mul_le_mul_of_nonneg_left hba (by omega)
    rw [Int.mul_add, Int.mul_one] at hmul
    omega

/-- Positive integer left-cancellation for `<` (pure Core, no Mathlib). -/
theorem int_mul_lt_cancel_pos {q a b : Int} (hq : 0 < q) (h : q * a < q * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hba : b ≤ a := by omega
    have hmul : q * b ≤ q * a := Int.mul_le_mul_of_nonneg_left hba (by omega)
    omega

/-- Core polyhedral consequence: any non-negative combination of `A_i · x ≤ b_i`
    satisfies `⟨combineRows p A, x⟩ ≤ ⟨p, b⟩`. -/
theorem combineRows_le_dot_b
    {p : List Int} {A : List (List Int)} {b x : List Int}
    (hp : nonnegVec p)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hsat : satisfiesPoly A b x) :
    dot (combineRows p A) x ≤ dot p b := by
  induction p generalizing A b with
  | nil =>
      simp [combineRows, dot]
  | cons pi ps ih =>
      cases A with
      | nil =>
          simp at hlenPA
      | cons row rows =>
          cases b with
          | nil =>
              simp at hlenAB
          | cons bi bs =>
              have hpi : 0 ≤ pi := hp pi (by simp)
              have hps : nonnegVec ps := fun y hy => hp y (by simp [hy])
              have hlenPA' : ps.length = rows.length := by simpa using hlenPA
              have hlenAB' : rows.length = bs.length := by simpa using hlenAB
              have hrow : dot row x ≤ bi := hsat.1
              have hrest : satisfiesPoly rows bs x := hsat.2
              have hmul : pi * dot row x ≤ pi * bi :=
                Int.mul_le_mul_of_nonneg_left hrow hpi
              have htail : dot (combineRows ps rows) x ≤ dot ps bs :=
                ih hps hlenPA' hlenAB' hrest
              simp only [combineRows, dot]
              rw [dot_addVec_left, dot_scaleVec_left]
              omega

/-! ## Section 2: General Polyhedral Farkas Soundness Theorems -/

/-- General Polyhedral Farkas Upper-Bound Soundness (with zero-padded `vecEquiv`).
    Holds for arbitrary dimension `d` and arbitrary constraint count `m`. -/
theorem farkas_upper_sound_equiv
    {A : List (List Int)} {b c p : List Int} {q c0 U : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q c))
    (hrhs : dot p b + q * c0 ≤ q * U)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    dot c x + c0 ≤ U := by
  have h1 : dot (combineRows p A) x ≤ dot p b :=
    combineRows_le_dot_b hp hlenPA hlenAB hsat
  have h2 : dot (combineRows p A) x = q * dot c x := by
    rw [vecEquiv_dot_eq hcomb x, dot_scaleVec_left]
  have h3 : q * (dot c x + c0) ≤ q * U := by
    rw [Int.mul_add]
    omega
  exact int_mul_le_cancel_pos hq h3

/-- General Polyhedral Farkas Upper-Bound Soundness (exact `combineRows p A = scaleVec q c`). -/
theorem farkas_upper_sound
    {A : List (List Int)} {b c p : List Int} {q c0 U : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcomb : combineRows p A = scaleVec q c)
    (hrhs : dot p b + q * c0 ≤ q * U)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    dot c x + c0 ≤ U :=
  farkas_upper_sound_equiv hp hq hlenPA hlenAB (eq_implies_vecEquiv hcomb) hrhs hsat

/-- General Polyhedral Farkas Strict Upper-Bound Soundness (`dot c x + c0 < U`). -/
theorem farkas_strict_upper_sound
    {A : List (List Int)} {b c p : List Int} {q c0 U : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q c))
    (hrhs : dot p b + q * c0 < q * U)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    dot c x + c0 < U := by
  have h1 : dot (combineRows p A) x ≤ dot p b :=
    combineRows_le_dot_b hp hlenPA hlenAB hsat
  have h2 : dot (combineRows p A) x = q * dot c x := by
    rw [vecEquiv_dot_eq hcomb x, dot_scaleVec_left]
  have h3 : q * (dot c x + c0) < q * U := by
    rw [Int.mul_add]
    omega
  exact int_mul_lt_cancel_pos hq h3

/-- General Polyhedral Farkas Lower-Bound Soundness (via negated target `-c, -c0, -L`,
    with `vecEquiv`). -/
theorem farkas_lower_sound_equiv
    {A : List (List Int)} {b c p : List Int} {q c0 L : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q (negVec c)))
    (hrhs : dot p b + q * (-c0) ≤ q * (-L))
    {x : List Int} (hsat : satisfiesPoly A b x) :
    L ≤ dot c x + c0 := by
  have hup : dot (negVec c) x + (-c0) ≤ -L :=
    farkas_upper_sound_equiv hp hq hlenPA hlenAB hcomb hrhs hsat
  rw [dot_negVec_left] at hup
  omega

/-- General Polyhedral Farkas Lower-Bound Soundness (exact `combineRows p A = scaleVec q (negVec c)`). -/
theorem farkas_lower_sound
    {A : List (List Int)} {b c p : List Int} {q c0 L : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcomb : combineRows p A = scaleVec q (negVec c))
    (hrhs : dot p b + q * (-c0) ≤ q * (-L))
    {x : List Int} (hsat : satisfiesPoly A b x) :
    L ≤ dot c x + c0 :=
  farkas_lower_sound_equiv hp hq hlenPA hlenAB (eq_implies_vecEquiv hcomb) hrhs hsat

/-- General Polyhedral Farkas Infeasibility Witness Soundness (Dead-Branch Elimination):
    if `combineRows p A = 0` and `dot p b < 0` for `p ≥ 0`, then NO `x` satisfies `A x ≤ b`. -/
theorem farkas_infeasible_sound
    {A : List (List Int)} {b p : List Int}
    (hp : nonnegVec p)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hzero : isZeroVec (combineRows p A))
    (hneg : dot p b < 0)
    (x : List Int) :
    ¬ satisfiesPoly A b x := by
  intro hsat
  have h1 : dot (combineRows p A) x ≤ dot p b :=
    combineRows_le_dot_b hp hlenPA hlenAB hsat
  have h2 : dot (combineRows p A) x = 0 := dot_isZeroVec_left hzero x
  omega

/-- Dead-branch elimination corollary: an infeasible polyhedron vacuously entails any property `P`. -/
theorem farkas_infeasible_implies_anything
    {A : List (List Int)} {b p : List Int} {P : Prop}
    (hp : nonnegVec p)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hzero : isZeroVec (combineRows p A))
    (hneg : dot p b < 0)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    P :=
  False.elim (farkas_infeasible_sound hp hlenPA hlenAB hzero hneg x hsat)

/-- Parametric Farkas Affine Upper-Bound Soundness:
    certifies `⟨c, x⟩ + c0 ≤ ⟨u, x⟩ + u0` by applying Farkas to `(c - u, c0 - u0) ≤ 0`. -/
theorem farkas_affine_upper_sound
    {A : List (List Int)} {b c u p : List Int} {q c0 u0 : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q (subVec c u)))
    (hrhs : dot p b + q * (c0 - u0) ≤ 0)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    evalAffine c c0 x ≤ evalAffine u u0 x := by
  have hrhs0 : dot p b + q * (c0 - u0) ≤ q * 0 := by
    rw [Int.mul_zero]
    exact hrhs
  have h := farkas_upper_sound_equiv hp hq hlenPA hlenAB hcomb hrhs0 hsat
  rw [dot_subVec_left] at h
  unfold evalAffine
  omega

/-- Parametric Farkas Strict Affine Upper-Bound Soundness:
    certifies `⟨c, x⟩ + c0 < ⟨u, x⟩ + u0` via integer tightening `⟨c, x⟩ + c0 + 1 ≤ ⟨u, x⟩ + u0`. -/
theorem farkas_affine_lt_sound
    {A : List (List Int)} {b c u p : List Int} {q c0 u0 : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q (subVec c u)))
    (hrhs : dot p b + q * (c0 + 1 - u0) ≤ 0)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    evalAffine c c0 x < evalAffine u u0 x := by
  have h := farkas_affine_upper_sound hp hq hlenPA hlenAB hcomb hrhs hsat
  unfold evalAffine at h ⊢
  omega

/-- Parametric Farkas Affine Lower-Bound Soundness:
    certifies `⟨l, x⟩ + l0 ≤ ⟨c, x⟩ + c0`. -/
theorem farkas_affine_lower_sound
    {A : List (List Int)} {b l c p : List Int} {q l0 c0 : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q (subVec l c)))
    (hrhs : dot p b + q * (l0 - c0) ≤ 0)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    evalAffine l l0 x ≤ evalAffine c c0 x :=
  farkas_affine_upper_sound hp hq hlenPA hlenAB hcomb hrhs hsat

/-! ## Section 3: Certified Polyhedral BCE, Overflow-Freedom & Slice Disjointness -/

/-- Certified Polyhedral Bounds-Check Elimination (constant length `len`):
    a lower Farkas witness (`L ≥ 0`) and an upper Farkas witness (`U < len`) prove
    `0 ≤ ⟨c, x⟩ + c0 ∧ ⟨c, x⟩ + c0 < len` for EVERY `x ∈ P`. -/
theorem farkas_bce_sound
    {A : List (List Int)} {b c pLo pHi : List Int} {qLo qHi c0 L U len : Int}
    (hpLo : nonnegVec pLo) (hqLo : 0 < qLo) (hlenLo : pLo.length = A.length)
    (hcombLo : vecEquiv (combineRows pLo A) (scaleVec qLo (negVec c)))
    (hrhsLo : dot pLo b + qLo * (-c0) ≤ qLo * (-L))
    (hL : 0 ≤ L)
    (hpHi : nonnegVec pHi) (hqHi : 0 < qHi) (hlenHi : pHi.length = A.length)
    (hcombHi : vecEquiv (combineRows pHi A) (scaleVec qHi c))
    (hrhsHi : dot pHi b + qHi * c0 ≤ qHi * U)
    (hU : U < len)
    (hlenAB : A.length = b.length)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    0 ≤ dot c x + c0 ∧ dot c x + c0 < len := by
  have hlo : L ≤ dot c x + c0 :=
    farkas_lower_sound_equiv hpLo hqLo hlenLo hlenAB hcombLo hrhsLo hsat
  have hhi : dot c x + c0 ≤ U :=
    farkas_upper_sound_equiv hpHi hqHi hlenHi hlenAB hcombHi hrhsHi hsat
  omega

/-- Certified Parametric Polyhedral BCE (variable/affine slice length `len(x) = ⟨lenC, x⟩ + len0`):
    proves `0 ≤ ⟨c, x⟩ + c0 ∧ ⟨c, x⟩ + c0 < ⟨lenC, x⟩ + len0` for EVERY `x ∈ P`. -/
theorem farkas_bce_parametric_sound
    {A : List (List Int)} {b c lenC pLo pHi : List Int} {qLo qHi c0 len0 : Int}
    (hpLo : nonnegVec pLo) (hqLo : 0 < qLo) (hlenLo : pLo.length = A.length)
    (hcombLo : vecEquiv (combineRows pLo A) (scaleVec qLo (negVec c)))
    (hrhsLo : dot pLo b + qLo * (-c0) ≤ 0)
    (hpHi : nonnegVec pHi) (hqHi : 0 < qHi) (hlenHi : pHi.length = A.length)
    (hcombHi : vecEquiv (combineRows pHi A) (scaleVec qHi (subVec c lenC)))
    (hrhsHi : dot pHi b + qHi * (c0 + 1 - len0) ≤ 0)
    (hlenAB : A.length = b.length)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    0 ≤ evalAffine c c0 x ∧ evalAffine c c0 x < evalAffine lenC len0 x := by
  have hrhsLo0 : dot pLo b + qLo * (-c0) ≤ qLo * (-0) := by
    simp only [Int.neg_zero, Int.mul_zero]
    exact hrhsLo
  have hlo : 0 ≤ dot c x + c0 :=
    farkas_lower_sound_equiv hpLo hqLo hlenLo hlenAB hcombLo hrhsLo0 hsat
  have hhi : evalAffine c c0 x < evalAffine lenC len0 x :=
    farkas_affine_lt_sound hpHi hqHi hlenHi hlenAB hcombHi hrhsHi hsat
  exact ⟨hlo, hhi⟩

/-- Certified Overflow-Freedom Theorem:
    proves `lo ≤ ⟨c, x⟩ + c0 ∧ ⟨c, x⟩ + c0 ≤ hi` for arbitrary signed bounds `[lo, hi]`. -/
theorem farkas_no_overflow_sound
    {A : List (List Int)} {b c pLo pHi : List Int} {qLo qHi c0 lo hi : Int}
    (hpLo : nonnegVec pLo) (hqLo : 0 < qLo) (hlenLo : pLo.length = A.length)
    (hcombLo : vecEquiv (combineRows pLo A) (scaleVec qLo (negVec c)))
    (hrhsLo : dot pLo b + qLo * (-c0) ≤ qLo * (-lo))
    (hpHi : nonnegVec pHi) (hqHi : 0 < qHi) (hlenHi : pHi.length = A.length)
    (hcombHi : vecEquiv (combineRows pHi A) (scaleVec qHi c))
    (hrhsHi : dot pHi b + qHi * c0 ≤ qHi * hi)
    (hlenAB : A.length = b.length)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    lo ≤ dot c x + c0 ∧ dot c x + c0 ≤ hi := by
  have hlo : lo ≤ dot c x + c0 :=
    farkas_lower_sound_equiv hpLo hqLo hlenLo hlenAB hcombLo hrhsLo hsat
  have hhi : dot c x + c0 ≤ hi :=
    farkas_upper_sound_equiv hpHi hqHi hlenHi hlenAB hcombHi hrhsHi hsat
  exact ⟨hlo, hhi⟩

/-- Exact signed 32-bit integer range bounds. -/
def i32Min : Int := -2147483648
def i32Max : Int := 2147483647

/-- Exact signed 64-bit integer range bounds. -/
def i64Min : Int := -9223372036854775808
def i64Max : Int := 9223372036854775807

/-- Certified `i32` Overflow-Freedom corollary. -/
theorem farkas_i32_no_overflow_sound
    {A : List (List Int)} {b c pLo pHi : List Int} {qLo qHi c0 : Int}
    (hpLo : nonnegVec pLo) (hqLo : 0 < qLo) (hlenLo : pLo.length = A.length)
    (hcombLo : vecEquiv (combineRows pLo A) (scaleVec qLo (negVec c)))
    (hrhsLo : dot pLo b + qLo * (-c0) ≤ qLo * (-i32Min))
    (hpHi : nonnegVec pHi) (hqHi : 0 < qHi) (hlenHi : pHi.length = A.length)
    (hcombHi : vecEquiv (combineRows pHi A) (scaleVec qHi c))
    (hrhsHi : dot pHi b + qHi * c0 ≤ qHi * i32Max)
    (hlenAB : A.length = b.length)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    i32Min ≤ dot c x + c0 ∧ dot c x + c0 ≤ i32Max :=
  farkas_no_overflow_sound hpLo hqLo hlenLo hcombLo hrhsLo hpHi hqHi hlenHi hcombHi hrhsHi hlenAB hsat

/-- Certified `i64` Overflow-Freedom corollary. -/
theorem farkas_i64_no_overflow_sound
    {A : List (List Int)} {b c pLo pHi : List Int} {qLo qHi c0 : Int}
    (hpLo : nonnegVec pLo) (hqLo : 0 < qLo) (hlenLo : pLo.length = A.length)
    (hcombLo : vecEquiv (combineRows pLo A) (scaleVec qLo (negVec c)))
    (hrhsLo : dot pLo b + qLo * (-c0) ≤ qLo * (-i64Min))
    (hpHi : nonnegVec pHi) (hqHi : 0 < qHi) (hlenHi : pHi.length = A.length)
    (hcombHi : vecEquiv (combineRows pHi A) (scaleVec qHi c))
    (hrhsHi : dot pHi b + qHi * c0 ≤ qHi * i64Max)
    (hlenAB : A.length = b.length)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    i64Min ≤ dot c x + c0 ∧ dot c x + c0 ≤ i64Max :=
  farkas_no_overflow_sound hpLo hqLo hlenLo hcombLo hrhsLo hpHi hqHi hlenHi hcombHi hrhsHi hlenAB hsat

/-- Pure interval disjointness lemma for half-open integer ranges `[a1, b1)` and `[a2, b2)`. -/
theorem half_open_disjoint_of_sep {a1 b1 a2 b2 : Int}
    (hsep : b1 ≤ a2 ∨ b2 ≤ a1) :
    ∀ k1 k2 : Int, a1 ≤ k1 → k1 < b1 → a2 ≤ k2 → k2 < b2 → k1 ≠ k2 := by
  intro k1 k2 h1lo h1hi h2lo h2hi
  cases hsep with
  | inl h => omega
  | inr h => omega

/-- Certified Slice-Range Disjointness Theorem (C11 `restrict` soundness without runtime checks):
    given affine half-open slices `[a1(x), b1(x))` and `[a2(x), b2(x))`, a single Farkas witness
    certifying either `b1(x) ≤ a2(x)` or `b2(x) ≤ a1(x)` proves that EVERY index `k1 ∈ [a1, b1)`
    and `k2 ∈ [a2, b2)` satisfy `k1 ≠ k2`. -/
theorem farkas_disjoint_ranges_sound
    {A : List (List Int)} {b a1 b1 a2 b2 p : List Int} {q a10 b10 a20 b20 : Int}
    (hp : nonnegVec p)
    (hq : 0 < q)
    (hlenPA : p.length = A.length)
    (hlenAB : A.length = b.length)
    (hcert :
      (vecEquiv (combineRows p A) (scaleVec q (subVec b1 a2)) ∧ dot p b + q * (b10 - a20) ≤ 0) ∨
      (vecEquiv (combineRows p A) (scaleVec q (subVec b2 a1)) ∧ dot p b + q * (b20 - a10) ≤ 0))
    {x : List Int} (hsat : satisfiesPoly A b x) :
    ∀ k1 k2 : Int,
      evalAffine a1 a10 x ≤ k1 → k1 < evalAffine b1 b10 x →
      evalAffine a2 a20 x ≤ k2 → k2 < evalAffine b2 b20 x →
      k1 ≠ k2 := by
  have hsep :
      evalAffine b1 b10 x ≤ evalAffine a2 a20 x ∨
      evalAffine b2 b20 x ≤ evalAffine a1 a10 x := by
    cases hcert with
    | inl h =>
        exact Or.inl (farkas_affine_upper_sound hp hq hlenPA hlenAB h.1 h.2 hsat)
    | inr h =>
        exact Or.inr (farkas_affine_upper_sound hp hq hlenPA hlenAB h.1 h.2 hsat)
  exact half_open_disjoint_of_sep hsep

/-- Combined Disjoint + In-Bounds Subslice Theorem:
    if `[a1, b1)` and `[a2, b2)` are both inside `[0, len)` and separated, then every
    element of both slices is in-bounds and non-aliasing. -/
theorem farkas_disjoint_subslice_bce_sound
    {a1 b1 a2 b2 len : Int}
    (h1lo : 0 ≤ a1) (h1hi : b1 ≤ len)
    (h2lo : 0 ≤ a2) (h2hi : b2 ≤ len)
    (hsep : b1 ≤ a2 ∨ b2 ≤ a1) :
    (∀ k1 : Int, a1 ≤ k1 → k1 < b1 → 0 ≤ k1 ∧ k1 < len) ∧
    (∀ k2 : Int, a2 ≤ k2 → k2 < b2 → 0 ≤ k2 ∧ k2 < len) ∧
    (∀ k1 k2 : Int, a1 ≤ k1 → k1 < b1 → a2 ≤ k2 → k2 < b2 → k1 ≠ k2) := by
  refine ⟨?_, ?_, half_open_disjoint_of_sep hsep⟩
  · intro k1 hlo hhi; omega
  · intro k2 hlo hhi; omega

/-! ## Section 4: Bilinear / 2D-Grid & 3D-Tensor Lifting Soundness -/

/-- Pure 2D row-major linearization bounds lemma:
    if `0 ≤ ry < H` and `0 ≤ rx < W`, then `0 ≤ ry * W + rx < H * W`. -/
theorem grid2d_index_bounds {ry rx H W : Int}
    (hry0 : 0 ≤ ry) (hryH : ry < H)
    (hrx0 : 0 ≤ rx) (hrxW : rx < W) :
    0 ≤ ry * W + rx ∧ ry * W + rx < H * W := by
  have hW : 0 < W := by omega
  have hprod0 : 0 ≤ ry * W := Int.mul_nonneg hry0 (by omega)
  have hry1 : ry + 1 ≤ H := by omega
  have hmul : (ry + 1) * W ≤ H * W := Int.mul_le_mul_of_nonneg_right hry1 (by omega)
  rw [Int.add_mul, Int.one_mul] at hmul
  omega

/-- Pure 2D row-major linearization injectivity lemma:
    distinct in-bounds 2D coordinates `(ry1, rx1) ≠ (ry2, rx2)` never alias in the flat buffer! -/
theorem grid2d_index_injective {ry1 rx1 ry2 rx2 W : Int}
    (hrx10 : 0 ≤ rx1) (hrx1W : rx1 < W)
    (hrx20 : 0 ≤ rx2) (hrx2W : rx2 < W)
    (heq : ry1 * W + rx1 = ry2 * W + rx2) :
    ry1 = ry2 ∧ rx1 = rx2 := by
  by_cases hy : ry1 = ry2
  · subst hy
    exact ⟨rfl, by omega⟩
  · exfalso
    by_cases hlt : ry1 < ry2
    · have h1 : ry1 + 1 ≤ ry2 := by omega
      have hmul : (ry1 + 1) * W ≤ ry2 * W :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      rw [Int.add_mul, Int.one_mul] at hmul
      omega
    · have h1 : ry2 + 1 ≤ ry1 := by omega
      have hmul : (ry2 + 1) * W ≤ ry1 * W :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      rw [Int.add_mul, Int.one_mul] at hmul
      omega

/-- Bilinear / 2D-Grid Lifting Soundness Theorem:
    Farkas-certified parametric bounds `0 ≤ rowExpr(x) < H(x)` and `0 ≤ colExpr(x) < W(x)`
    lift to the bilinear flat index `idx = rowExpr(x) * W(x) + colExpr(x) ∈ [0, H(x) * W(x))`! -/
theorem farkas_2d_stencil_sound
    {A : List (List Int)} {b : List Int}
    {cy cx hC wC : List Int} {c0y c0x h0 w0 : Int}
    {pYLo pYHi pXLo pXHi : List Int} {qYLo qYHi qXLo qXHi : Int}
    (hpYLo : nonnegVec pYLo) (hqYLo : 0 < qYLo) (hlenYLo : pYLo.length = A.length)
    (hcombYLo : vecEquiv (combineRows pYLo A) (scaleVec qYLo (negVec cy)))
    (hrhsYLo : dot pYLo b + qYLo * (-c0y) ≤ 0)
    (hpYHi : nonnegVec pYHi) (hqYHi : 0 < qYHi) (hlenYHi : pYHi.length = A.length)
    (hcombYHi : vecEquiv (combineRows pYHi A) (scaleVec qYHi (subVec cy hC)))
    (hrhsYHi : dot pYHi b + qYHi * (c0y + 1 - h0) ≤ 0)
    (hpXLo : nonnegVec pXLo) (hqXLo : 0 < qXLo) (hlenXLo : pXLo.length = A.length)
    (hcombXLo : vecEquiv (combineRows pXLo A) (scaleVec qXLo (negVec cx)))
    (hrhsXLo : dot pXLo b + qXLo * (-c0x) ≤ 0)
    (hpXHi : nonnegVec pXHi) (hqXHi : 0 < qXHi) (hlenXHi : pXHi.length = A.length)
    (hcombXHi : vecEquiv (combineRows pXHi A) (scaleVec qXHi (subVec cx wC)))
    (hrhsXHi : dot pXHi b + qXHi * (c0x + 1 - w0) ≤ 0)
    (hlenAB : A.length = b.length)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    0 ≤ evalAffine cy c0y x * evalAffine wC w0 x + evalAffine cx c0x x ∧
    evalAffine cy c0y x * evalAffine wC w0 x + evalAffine cx c0x x <
      evalAffine hC h0 x * evalAffine wC w0 x := by
  have hy := farkas_bce_parametric_sound
    hpYLo hqYLo hlenYLo hcombYLo hrhsYLo
    hpYHi hqYHi hlenYHi hcombYHi hrhsYHi hlenAB hsat
  have hx := farkas_bce_parametric_sound
    hpXLo hqXLo hlenXLo hcombXLo hrhsXLo
    hpXHi hqXHi hlenXHi hcombXHi hrhsXHi hlenAB hsat
  exact grid2d_index_bounds hy.1 hy.2 hx.1 hx.2

/-- 3D-Tensor Row-Major Lifting Soundness Theorem:
    if `0 ≤ rz < D`, `0 ≤ ry < H`, `0 ≤ rx < W`, then
    `0 ≤ (rz * H + ry) * W + rx < D * H * W`. -/
theorem grid3d_index_bounds {rz ry rx D H W : Int}
    (hrz0 : 0 ≤ rz) (hrzD : rz < D)
    (hry0 : 0 ≤ ry) (hryH : ry < H)
    (hrx0 : 0 ≤ rx) (hrxW : rx < W) :
    0 ≤ (rz * H + ry) * W + rx ∧ (rz * H + ry) * W + rx < (D * H) * W := by
  have hzy := grid2d_index_bounds hrz0 hrzD hry0 hryH
  exact grid2d_index_bounds hzy.1 hzy.2 hrx0 hrxW

/-- Trilinear / 3D-Tensor Lifting Soundness Theorem:
    Farkas-certified parametric bounds `0 ≤ zExpr(x) < D(x)`, `0 ≤ yExpr(x) < H(x)`,
    and `0 ≤ xExpr(x) < W(x)` lift to the flat 3D row-major index
    `(zExpr(x) * H(x) + yExpr(x)) * W(x) + xExpr(x) ∈ [0, (D(x) * H(x)) * W(x))`. -/
theorem farkas_3d_tensor_sound
    {A : List (List Int)} {b : List Int}
    {cz cy cx dC hC wC : List Int} {c0z c0y c0x d0 h0 w0 : Int}
    {pZLo pZHi pYLo pYHi pXLo pXHi : List Int} {qZLo qZHi qYLo qYHi qXLo qXHi : Int}
    (hpZLo : nonnegVec pZLo) (hqZLo : 0 < qZLo) (hlenZLo : pZLo.length = A.length)
    (hcombZLo : vecEquiv (combineRows pZLo A) (scaleVec qZLo (negVec cz)))
    (hrhsZLo : dot pZLo b + qZLo * (-c0z) ≤ 0)
    (hpZHi : nonnegVec pZHi) (hqZHi : 0 < qZHi) (hlenZHi : pZHi.length = A.length)
    (hcombZHi : vecEquiv (combineRows pZHi A) (scaleVec qZHi (subVec cz dC)))
    (hrhsZHi : dot pZHi b + qZHi * (c0z + 1 - d0) ≤ 0)
    (hpYLo : nonnegVec pYLo) (hqYLo : 0 < qYLo) (hlenYLo : pYLo.length = A.length)
    (hcombYLo : vecEquiv (combineRows pYLo A) (scaleVec qYLo (negVec cy)))
    (hrhsYLo : dot pYLo b + qYLo * (-c0y) ≤ 0)
    (hpYHi : nonnegVec pYHi) (hqYHi : 0 < qYHi) (hlenYHi : pYHi.length = A.length)
    (hcombYHi : vecEquiv (combineRows pYHi A) (scaleVec qYHi (subVec cy hC)))
    (hrhsYHi : dot pYHi b + qYHi * (c0y + 1 - h0) ≤ 0)
    (hpXLo : nonnegVec pXLo) (hqXLo : 0 < qXLo) (hlenXLo : pXLo.length = A.length)
    (hcombXLo : vecEquiv (combineRows pXLo A) (scaleVec qXLo (negVec cx)))
    (hrhsXLo : dot pXLo b + qXLo * (-c0x) ≤ 0)
    (hpXHi : nonnegVec pXHi) (hqXHi : 0 < qXHi) (hlenXHi : pXHi.length = A.length)
    (hcombXHi : vecEquiv (combineRows pXHi A) (scaleVec qXHi (subVec cx wC)))
    (hrhsXHi : dot pXHi b + qXHi * (c0x + 1 - w0) ≤ 0)
    (hlenAB : A.length = b.length)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    0 ≤ (evalAffine cz c0z x * evalAffine hC h0 x + evalAffine cy c0y x) * evalAffine wC w0 x +
          evalAffine cx c0x x ∧
    (evalAffine cz c0z x * evalAffine hC h0 x + evalAffine cy c0y x) * evalAffine wC w0 x +
          evalAffine cx c0x x <
      (evalAffine dC d0 x * evalAffine hC h0 x) * evalAffine wC w0 x := by
  have hz := farkas_bce_parametric_sound
    hpZLo hqZLo hlenZLo hcombZLo hrhsZLo
    hpZHi hqZHi hlenZHi hcombZHi hrhsZHi hlenAB hsat
  have hy := farkas_bce_parametric_sound
    hpYLo hqYLo hlenYLo hcombYLo hrhsYLo
    hpYHi hqYHi hlenYHi hcombYHi hrhsYHi hlenAB hsat
  have hx := farkas_bce_parametric_sound
    hpXLo hqXLo hlenXLo hcombXLo hrhsXLo
    hpXHi hqXHi hlenXHi hcombXHi hrhsXHi hlenAB hsat
  exact grid3d_index_bounds hz.1 hz.2 hy.1 hy.2 hx.1 hx.2

/-! ## Section 5: Certificate Algebra & Composition -/

theorem getCoeff_scaleVec (q : Int) (u : List Int) (k : Nat) :
    getCoeff (scaleVec q u) k = q * getCoeff u k := by
  induction u generalizing k with
  | nil =>
      simp [scaleVec, getCoeff]
  | cons a as ih =>
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

theorem getCoeff_addVec (u v : List Int) (k : Nat) :
    getCoeff (addVec u v) k = getCoeff u k + getCoeff v k := by
  induction u generalizing v k with
  | nil =>
      simp [addVec, getCoeff]
  | cons a as ih =>
      cases v with
      | nil =>
          simp [addVec, getCoeff]
      | cons b bs =>
          cases k with
          | zero => rfl
          | succ k' => exact ih bs k'

theorem combineRows_scaleVec (k : Int) (p : List Int) (A : List (List Int)) :
    vecEquiv (combineRows (scaleVec k p) A) (scaleVec k (combineRows p A)) := by
  intro idx
  induction p generalizing A with
  | nil =>
      simp [scaleVec, combineRows, getCoeff]
  | cons pi ps ih =>
      cases A with
      | nil =>
          simp [scaleVec, combineRows, getCoeff]
      | cons row rows =>
          simp only [scaleVec, combineRows, getCoeff_addVec, getCoeff_scaleVec]
          rw [ih rows, getCoeff_scaleVec, Int.mul_add, Int.mul_assoc]

theorem combineRows_addVec (p1 p2 : List Int) (A : List (List Int))
    (hlen : p1.length = p2.length) :
    vecEquiv (combineRows (addVec p1 p2) A) (addVec (combineRows p1 A) (combineRows p2 A)) := by
  intro idx
  induction p1 generalizing p2 A with
  | nil =>
      cases p2 with
      | nil => simp [addVec, combineRows]
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases p2 with
      | nil => simp at hlen
      | cons b bs =>
          cases A with
          | nil => simp [addVec, combineRows]
          | cons row rows =>
              have hlen' : as.length = bs.length := by simpa using hlen
              simp only [addVec, combineRows, getCoeff_addVec, getCoeff_scaleVec]
              rw [ih bs rows hlen', getCoeff_addVec, Int.add_mul]
              omega

theorem nonnegVec_scaleVec {k : Int} {p : List Int} (hk : 0 ≤ k) (hp : nonnegVec p) :
    nonnegVec (scaleVec k p) := by
  induction p with
  | nil =>
      intro y hy
      simp [scaleVec] at hy
  | cons pi ps ih =>
      intro y hy
      simp only [scaleVec, List.mem_cons] at hy
      cases hy with
      | inl h =>
          subst h
          exact Int.mul_nonneg hk (hp pi (by simp))
      | inr h =>
          exact ih (fun z hz => hp z (by simp [hz])) y h

theorem nonnegVec_addVec {p1 p2 : List Int} (h1 : nonnegVec p1) (h2 : nonnegVec p2) :
    nonnegVec (addVec p1 p2) := by
  induction p1 generalizing p2 with
  | nil =>
      simpa [addVec] using h2
  | cons a as ih =>
      cases p2 with
      | nil =>
          simpa [addVec] using h1
      | cons b bs =>
          intro y hy
          simp only [addVec, List.mem_cons] at hy
          cases hy with
          | inl h =>
              subst h
              have ha := h1 a (by simp)
              have hb := h2 b (by simp)
              omega
          | inr h =>
              exact ih (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz])) y h

theorem length_scaleVec (k : Int) (p : List Int) : (scaleVec k p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [scaleVec, ih]

theorem length_addVec_eq {p1 p2 : List Int} (h : p1.length = p2.length) :
    (addVec p1 p2).length = p1.length := by
  induction p1 generalizing p2 with
  | nil =>
      cases p2 with
      | nil => rfl
      | cons _ _ => simp at h
  | cons _ as ih =>
      cases p2 with
      | nil => simp at h
      | cons _ bs =>
          have h' : as.length = bs.length := by simpa using h
          simp [addVec, ih h']

/-- Certificate Positive Scaling: multiplying `(p, q)` by any `k > 0` preserves certificate validity. -/
theorem farkas_scale_cert_valid
    {A : List (List Int)} {b c p : List Int} {q k c0 U : Int}
    (hp : nonnegVec p) (hq : 0 < q) (hk : 0 < k)
    (hlenPA : p.length = A.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q c))
    (hrhs : dot p b + q * c0 ≤ q * U) :
    nonnegVec (scaleVec k p) ∧
    0 < k * q ∧
    (scaleVec k p).length = A.length ∧
    vecEquiv (combineRows (scaleVec k p) A) (scaleVec (k * q) c) ∧
    dot (scaleVec k p) b + (k * q) * c0 ≤ (k * q) * U := by
  refine ⟨nonnegVec_scaleVec (by omega) hp, Int.mul_pos hk hq, ?_, ?_, ?_⟩
  · rw [length_scaleVec, hlenPA]
  · intro idx
    rw [combineRows_scaleVec k p A idx, getCoeff_scaleVec, hcomb idx,
        getCoeff_scaleVec, getCoeff_scaleVec, Int.mul_assoc]
  · rw [dot_scaleVec_left]
    have hmul : k * (dot p b + q * c0) ≤ k * (q * U) :=
      Int.mul_le_mul_of_nonneg_left hrhs (by omega)
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc] at hmul
    exact hmul

/-- Certificate Additive Composition:
    combining Farkas upper certificates `(p1, q1)` for `(c1, c01, U1)` and `(p2, q2)` for
    `(c2, c02, U2)` produces a single valid Farkas certificate
    `(addVec (scaleVec q2 p1) (scaleVec q1 p2), q1 * q2)` for `(c1 + c2, c01 + c02, U1 + U2)`. -/
theorem farkas_add_upper_certs_valid
    {A : List (List Int)} {b c1 c2 p1 p2 : List Int} {q1 q2 c01 c02 U1 U2 : Int}
    (hp1 : nonnegVec p1) (hq1 : 0 < q1) (hlen1 : p1.length = A.length)
    (hcomb1 : vecEquiv (combineRows p1 A) (scaleVec q1 c1))
    (hrhs1 : dot p1 b + q1 * c01 ≤ q1 * U1)
    (hp2 : nonnegVec p2) (hq2 : 0 < q2) (hlen2 : p2.length = A.length)
    (hcomb2 : vecEquiv (combineRows p2 A) (scaleVec q2 c2))
    (hrhs2 : dot p2 b + q2 * c02 ≤ q2 * U2) :
    let p := addVec (scaleVec q2 p1) (scaleVec q1 p2)
    let q := q1 * q2
    nonnegVec p ∧
    0 < q ∧
    p.length = A.length ∧
    vecEquiv (combineRows p A) (scaleVec q (addVec c1 c2)) ∧
    dot p b + q * (c01 + c02) ≤ q * (U1 + U2) := by
  intro p q
  have hlenScaled : (scaleVec q2 p1).length = (scaleVec q1 p2).length := by
    rw [length_scaleVec, length_scaleVec, hlen1, hlen2]
  refine ⟨?_, Int.mul_pos hq1 hq2, ?_, ?_, ?_⟩
  · exact nonnegVec_addVec
      (nonnegVec_scaleVec (by omega) hp1)
      (nonnegVec_scaleVec (by omega) hp2)
  · dsimp [p]
    rw [length_addVec_eq hlenScaled, length_scaleVec, hlen1]
  · intro idx
    dsimp [p, q]
    rw [combineRows_addVec _ _ A hlenScaled idx,
        getCoeff_addVec,
        combineRows_scaleVec q2 p1 A idx,
        combineRows_scaleVec q1 p2 A idx,
        getCoeff_scaleVec, getCoeff_scaleVec,
        hcomb1 idx, hcomb2 idx,
        getCoeff_scaleVec, getCoeff_scaleVec,
        getCoeff_scaleVec, getCoeff_addVec]
    have h1 : q2 * (q1 * getCoeff c1 idx) = (q1 * q2) * getCoeff c1 idx := by
      rw [← Int.mul_assoc, Int.mul_comm q2 q1]
    have h2 : q1 * (q2 * getCoeff c2 idx) = (q1 * q2) * getCoeff c2 idx := by
      rw [← Int.mul_assoc]
    rw [h1, h2, Int.mul_add]
  · dsimp [p, q]
    rw [dot_addVec_left, dot_scaleVec_left, dot_scaleVec_left]
    have hm1 : q2 * (dot p1 b + q1 * c01) ≤ q2 * (q1 * U1) :=
      Int.mul_le_mul_of_nonneg_left hrhs1 (by omega)
    have hm2 : q1 * (dot p2 b + q2 * c02) ≤ q1 * (q2 * U2) :=
      Int.mul_le_mul_of_nonneg_left hrhs2 (by omega)
    rw [Int.mul_add] at hm1 hm2
    have ha1 : q2 * (q1 * c01) = (q1 * q2) * c01 := by
      rw [← Int.mul_assoc, Int.mul_comm q2 q1]
    have ha2 : q2 * (q1 * U1) = (q1 * q2) * U1 := by
      rw [← Int.mul_assoc, Int.mul_comm q2 q1]
    have hb1 : q1 * (q2 * c02) = (q1 * q2) * c02 := by
      rw [← Int.mul_assoc]
    have hb2 : q1 * (q2 * U2) = (q1 * q2) * U2 := by
      rw [← Int.mul_assoc]
    rw [ha1, ha2] at hm1
    rw [hb1, hb2] at hm2
    rw [Int.mul_add, Int.mul_add]
    omega

/-- Monotonicity / Relaxation: any Farkas upper certificate for `U` is valid for any `U' ≥ U`. -/
theorem farkas_relax_upper_valid
    {b p : List Int} {q c0 U U' : Int}
    (hq : 0 < q) (hUU' : U ≤ U')
    (hrhs : dot p b + q * c0 ≤ q * U) :
    dot p b + q * c0 ≤ q * U' := by
  have hmul : q * U ≤ q * U' := Int.mul_le_mul_of_nonneg_left hUU' (by omega)
  omega

theorem isZeroVec_scaleVec_zero (r : List Int) : isZeroVec (scaleVec 0 r) := by
  induction r with
  | nil =>
      intro z hz; simp [scaleVec] at hz
  | cons e es ih =>
      intro z hz
      simp only [scaleVec, List.mem_cons] at hz
      cases hz with
      | inl he => omega
      | inr he => exact ih z he

theorem isZeroVec_addVec {u v : List Int} (hu : isZeroVec u) (hv : isZeroVec v) :
    isZeroVec (addVec u v) := by
  induction u generalizing v with
  | nil =>
      simpa [addVec] using hv
  | cons u0 us ih =>
      cases v with
      | nil =>
          simpa [addVec] using hu
      | cons v0 vs =>
          intro w hw
          simp only [addVec, List.mem_cons] at hw
          cases hw with
          | inl hew =>
              have hu0 := hu u0 (by simp)
              have hv0 := hv v0 (by simp)
              omega
          | inr hew =>
              exact ih (fun z hz => hu z (by simp [hz])) (fun z hz => hv z (by simp [hz])) w hew

theorem isZeroVec_combineRows_zeros (A : List (List Int)) :
    isZeroVec (combineRows (zeroVec A.length) A) := by
  induction A with
  | nil =>
      intro a ha; simp [zeroVec, combineRows] at ha
  | cons r rs ih =>
      simp only [List.length_cons, zeroVec, List.replicate_succ, combineRows]
      exact isZeroVec_addVec (isZeroVec_scaleVec_zero r) ih

/-- Polyhedron Strengthening (Constraint Padding): appending extra constraints `(A2, b2)`
    preserves every existing Farkas certificate `(p, q)` by padding `p` with `0`s. -/
theorem combineRows_append_zeros
    (p : List Int) (A1 A2 : List (List Int))
    (hlen : p.length = A1.length) :
    vecEquiv (combineRows (p ++ zeroVec A2.length) (A1 ++ A2)) (combineRows p A1) := by
  intro idx
  induction p generalizing A1 with
  | nil =>
      cases A1 with
      | nil =>
          simp only [List.nil_append, combineRows]
          have h0 : isZeroVec (combineRows (zeroVec A2.length) A2) :=
            isZeroVec_combineRows_zeros A2
          have hgc : ∀ v, isZeroVec v → ∀ k, getCoeff v k = 0 := by
            intro v hv
            induction v with
            | nil => intro k; rfl
            | cons a as ihv =>
                intro k
                cases k with
                | zero => exact hv a (by simp)
                | succ k' => exact ihv (fun z hz => hv z (by simp [hz])) k'
          exact hgc _ h0 idx
      | cons _ _ => simp at hlen
  | cons pi ps ih =>
      cases A1 with
      | nil => simp at hlen
      | cons row rows =>
          have hlen' : ps.length = rows.length := by simpa using hlen
          simp only [List.cons_append, combineRows, getCoeff_addVec]
          rw [ih rows hlen']

theorem dot_append_zeros (p b1 b2 : List Int) (hlen : p.length = b1.length) :
    dot (p ++ zeroVec b2.length) (b1 ++ b2) = dot p b1 := by
  induction p generalizing b1 with
  | nil =>
      cases b1 with
      | nil =>
          simp only [List.nil_append]
          exact dot_zeroVec_left b2.length b2
      | cons _ _ => simp at hlen
  | cons pi ps ih =>
      cases b1 with
      | nil => simp at hlen
      | cons bi bs =>
          have hlen' : ps.length = bs.length := by simpa using hlen
          simp only [List.cons_append, dot, ih bs hlen']

/-- Strengthening a polyhedron preserves every valid Farkas upper certificate. -/
theorem farkas_strengthen_poly_valid
    {A1 A2 : List (List Int)} {b1 b2 c p : List Int} {q c0 U : Int}
    (hp : nonnegVec p)
    (hlenPA1 : p.length = A1.length)
    (hlenA1b1 : A1.length = b1.length)
    (hlenA2b2 : A2.length = b2.length)
    (hcomb : vecEquiv (combineRows p A1) (scaleVec q c))
    (hrhs : dot p b1 + q * c0 ≤ q * U) :
    let p' := p ++ zeroVec A2.length
    nonnegVec p' ∧
    p'.length = (A1 ++ A2).length ∧
    vecEquiv (combineRows p' (A1 ++ A2)) (scaleVec q c) ∧
    dot p' (b1 ++ b2) + q * c0 ≤ q * U := by
  intro p'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [p', List.mem_append] at hy
    cases hy with
    | inl h => exact hp y h
    | inr h =>
        have h0 : y = 0 := isZeroVec_zeroVec A2.length y h
        omega
  · dsimp [p', zeroVec]
    simp [hlenPA1]
  · exact vecEquiv_trans (combineRows_append_zeros p A1 A2 hlenPA1) hcomb
  · dsimp [p']
    rw [hlenA2b2, dot_append_zeros p b1 b2 (hlenPA1.trans hlenA1b1)]
    exact hrhs

/-- Affine Transitivity via Farkas Certificate Composition:
    if `f(x) ≤ g(x)` and `g(x) ≤ h(x)` have Farkas witnesses, their composed witness
    certifies `f(x) ≤ h(x)`. -/
theorem farkas_affine_trans_sound
    {A : List (List Int)} {b f g h p1 p2 : List Int} {q1 q2 f0 g0 h0 : Int}
    (hp1 : nonnegVec p1) (hq1 : 0 < q1) (hlen1 : p1.length = A.length)
    (hcomb1 : vecEquiv (combineRows p1 A) (scaleVec q1 (subVec f g)))
    (hrhs1 : dot p1 b + q1 * (f0 - g0) ≤ 0)
    (hp2 : nonnegVec p2) (hq2 : 0 < q2) (hlen2 : p2.length = A.length)
    (hcomb2 : vecEquiv (combineRows p2 A) (scaleVec q2 (subVec g h)))
    (hrhs2 : dot p2 b + q2 * (g0 - h0) ≤ 0)
    (hlenAB : A.length = b.length)
    {x : List Int} (hsat : satisfiesPoly A b x) :
    evalAffine f f0 x ≤ evalAffine h h0 x := by
  have hfg := farkas_affine_upper_sound hp1 hq1 hlen1 hlenAB hcomb1 hrhs1 hsat
  have hgh := farkas_affine_upper_sound hp2 hq2 hlen2 hlenAB hcomb2 hrhs2 hsat
  omega

/-! ## Section 6: Computable Decidable Certificate Checkers & Soundness Bridges -/

/-- Polyhedron `A x ≤ b` represented cleanly as a structure. -/
structure Poly where
  A : List (List Int)
  b : List Int
  deriving Repr

/-- Affine expression `⟨c, x⟩ + c0`. -/
structure AffineExpr where
  c  : List Int
  c0 : Int
  deriving Repr

/-- Half-open affine slice range `[lo(x), hi(x))`. -/
structure AffineRange where
  lo : AffineExpr
  hi : AffineExpr
  deriving Repr

/-- Single cleared-denominator Farkas dual certificate `(p, q)`. -/
structure FarkasCert where
  p : List Int
  q : Int
  deriving Repr

/-- Paired lower/upper certificate for BCE or overflow bounds. -/
structure BoundsCert where
  lo : FarkasCert
  hi : FarkasCert
  deriving Repr

/-- Disjointness certificate with direction flag (`dir = true` proves `r1.hi ≤ r2.lo`,
    `dir = false` proves `r2.hi ≤ r1.lo`). -/
structure DisjointCert where
  dir  : Bool
  cert : FarkasCert
  deriving Repr

/-- 2D stencil certificate pairing vertical `[0, H)` and horizontal `[0, W)` BCE certificates. -/
structure Stencil2DCert where
  rowBce : BoundsCert
  colBce : BoundsCert
  deriving Repr

/-- Decidable `nonnegVec` checker. -/
def checkNonnegVec : List Int → Bool
  | [] => true
  | a :: as => decide (0 ≤ a) && checkNonnegVec as

/-- Decidable `isZeroVec` checker. -/
def checkIsZeroVec : List Int → Bool
  | [] => true
  | a :: as => decide (a = 0) && checkIsZeroVec as

/-- Decidable `vecEquiv` checker (compares up to `max u.length v.length` with zero padding). -/
def checkVecEquiv : List Int → List Int → Bool
  | [], v => checkIsZeroVec v
  | u, [] => checkIsZeroVec u
  | a :: as, b :: bs => decide (a = b) && checkVecEquiv as bs

theorem checkNonnegVec_sound {p : List Int} (h : checkNonnegVec p = true) :
    nonnegVec p := by
  induction p with
  | nil =>
      intro y hy; cases hy
  | cons a as ih =>
      simp only [checkNonnegVec, Bool.and_eq_true, decide_eq_true_eq] at h
      intro y hy
      simp only [List.mem_cons] at hy
      cases hy with
      | inl he => subst he; exact h.1
      | inr hr => exact ih h.2 y hr

theorem checkIsZeroVec_sound {v : List Int} (h : checkIsZeroVec v = true) :
    isZeroVec v := by
  induction v with
  | nil =>
      intro y hy; cases hy
  | cons a as ih =>
      simp only [checkIsZeroVec, Bool.and_eq_true, decide_eq_true_eq] at h
      intro y hy
      simp only [List.mem_cons] at hy
      cases hy with
      | inl he => subst he; exact h.1
      | inr hr => exact ih h.2 y hr

theorem isZeroVec_getCoeff {v : List Int} (hv : isZeroVec v) (k : Nat) :
    getCoeff v k = 0 := by
  induction v generalizing k with
  | nil => rfl
  | cons a as ih =>
      cases k with
      | zero => exact hv a (by simp)
      | succ k' => exact ih (fun z hz => hv z (by simp [hz])) k'

theorem checkVecEquiv_sound {u v : List Int} (h : checkVecEquiv u v = true) :
    vecEquiv u v := by
  induction u generalizing v with
  | nil =>
      intro k
      have hv : isZeroVec v := checkIsZeroVec_sound h
      simp [getCoeff, isZeroVec_getCoeff hv k]
  | cons a as ih =>
      cases v with
      | nil =>
          intro k
          have hu : isZeroVec (a :: as) := checkIsZeroVec_sound h
          simp [getCoeff, isZeroVec_getCoeff hu k]
      | cons b bs =>
          simp only [checkVecEquiv, Bool.and_eq_true, decide_eq_true_eq] at h
          intro k
          cases k with
          | zero => exact h.1
          | succ k' => exact ih h.2 k'

/-- Trusted computable checker for constant upper bound `evalAffine e x ≤ U`. -/
def checkUpperCert (P : Poly) (cert : FarkasCert) (e : AffineExpr) (U : Int) : Bool :=
  decide (cert.p.length = P.A.length) &&
  decide (P.A.length = P.b.length) &&
  decide (0 < cert.q) &&
  checkNonnegVec cert.p &&
  checkVecEquiv (combineRows cert.p P.A) (scaleVec cert.q e.c) &&
  decide (dot cert.p P.b + cert.q * e.c0 ≤ cert.q * U)

/-- Trusted computable checker for constant lower bound `L ≤ evalAffine e x`. -/
def checkLowerCert (P : Poly) (cert : FarkasCert) (e : AffineExpr) (L : Int) : Bool :=
  decide (cert.p.length = P.A.length) &&
  decide (P.A.length = P.b.length) &&
  decide (0 < cert.q) &&
  checkNonnegVec cert.p &&
  checkVecEquiv (combineRows cert.p P.A) (scaleVec cert.q (negVec e.c)) &&
  decide (dot cert.p P.b + cert.q * (-e.c0) ≤ cert.q * (-L))

/-- Trusted computable checker for parametric affine upper bound `e1(x) ≤ e2(x)`. -/
def checkAffineUpperCert (P : Poly) (cert : FarkasCert) (e1 e2 : AffineExpr) : Bool :=
  decide (cert.p.length = P.A.length) &&
  decide (P.A.length = P.b.length) &&
  decide (0 < cert.q) &&
  checkNonnegVec cert.p &&
  checkVecEquiv (combineRows cert.p P.A) (scaleVec cert.q (subVec e1.c e2.c)) &&
  decide (dot cert.p P.b + cert.q * (e1.c0 - e2.c0) ≤ 0)

/-- Trusted computable checker for parametric strict upper bound `e1(x) < e2(x)`. -/
def checkAffineLtCert (P : Poly) (cert : FarkasCert) (e1 e2 : AffineExpr) : Bool :=
  checkAffineUpperCert P cert { c := e1.c, c0 := e1.c0 + 1 } e2

/-- Trusted computable checker for constant-length BCE `0 ≤ L ≤ idx(x) ≤ U < len`. -/
def checkBceConstCert (P : Poly) (cert : BoundsCert) (idx : AffineExpr) (L U len : Int) : Bool :=
  decide (0 ≤ L) &&
  decide (U < len) &&
  checkLowerCert P cert.lo idx L &&
  checkUpperCert P cert.hi idx U

/-- Trusted computable checker for parametric BCE `0 ≤ idx(x) < len(x)`. -/
def checkBceCert (P : Poly) (cert : BoundsCert) (idx len : AffineExpr) : Bool :=
  checkLowerCert P cert.lo idx 0 &&
  checkAffineLtCert P cert.hi idx len

/-- Trusted computable checker for overflow-freedom `lo ≤ e(x) ≤ hi` (with `lo ≤ hi`). -/
def checkOverflowCert (P : Poly) (cert : BoundsCert) (e : AffineExpr) (lo hi : Int) : Bool :=
  decide (lo ≤ hi) &&
  checkLowerCert P cert.lo e lo &&
  checkUpperCert P cert.hi e hi

/-- Trusted computable checker for half-open slice disjointness `[r1.lo, r1.hi) ∩ [r2.lo, r2.hi) = ∅`. -/
def checkDisjointCert (P : Poly) (cert : DisjointCert) (r1 r2 : AffineRange) : Bool :=
  if cert.dir then
    checkAffineUpperCert P cert.cert r1.hi r2.lo
  else
    checkAffineUpperCert P cert.cert r2.hi r1.lo

/-- Trusted computable checker for polyhedron infeasibility (dead-branch elimination). -/
def checkInfeasibleCert (P : Poly) (cert : FarkasCert) : Bool :=
  decide (cert.p.length = P.A.length) &&
  decide (P.A.length = P.b.length) &&
  checkNonnegVec cert.p &&
  checkIsZeroVec (combineRows cert.p P.A) &&
  decide (dot cert.p P.b < 0)

/-- Trusted computable checker for 2D stencil lifting `0 ≤ row(x) * W(x) + col(x) < H(x) * W(x)`. -/
def checkStencil2DCert (P : Poly) (cert : Stencil2DCert)
    (rowExpr colExpr hExpr wExpr : AffineExpr) : Bool :=
  checkBceCert P cert.rowBce rowExpr hExpr &&
  checkBceCert P cert.colBce colExpr wExpr

theorem checkUpperCert_sound {P : Poly} {cert : FarkasCert} {e : AffineExpr} {U : Int}
    (h : checkUpperCert P cert e U = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    evalAffine e.c e.c0 x ≤ U := by
  simp only [checkUpperCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hlenPA, hlenAB⟩, hq⟩, hp⟩, hcomb⟩, hrhs⟩
  exact farkas_upper_sound_equiv
    (checkNonnegVec_sound hp) hq hlenPA hlenAB (checkVecEquiv_sound hcomb) hrhs hsat

theorem checkLowerCert_sound {P : Poly} {cert : FarkasCert} {e : AffineExpr} {L : Int}
    (h : checkLowerCert P cert e L = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    L ≤ evalAffine e.c e.c0 x := by
  simp only [checkLowerCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hlenPA, hlenAB⟩, hq⟩, hp⟩, hcomb⟩, hrhs⟩
  exact farkas_lower_sound_equiv
    (checkNonnegVec_sound hp) hq hlenPA hlenAB (checkVecEquiv_sound hcomb) hrhs hsat

theorem checkAffineUpperCert_sound {P : Poly} {cert : FarkasCert} {e1 e2 : AffineExpr}
    (h : checkAffineUpperCert P cert e1 e2 = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    evalAffine e1.c e1.c0 x ≤ evalAffine e2.c e2.c0 x := by
  simp only [checkAffineUpperCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hlenPA, hlenAB⟩, hq⟩, hp⟩, hcomb⟩, hrhs⟩
  exact farkas_affine_upper_sound
    (checkNonnegVec_sound hp) hq hlenPA hlenAB (checkVecEquiv_sound hcomb) hrhs hsat

theorem checkAffineLtCert_sound {P : Poly} {cert : FarkasCert} {e1 e2 : AffineExpr}
    (h : checkAffineLtCert P cert e1 e2 = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    evalAffine e1.c e1.c0 x < evalAffine e2.c e2.c0 x := by
  have hle := checkAffineUpperCert_sound h hsat
  dsimp only [evalAffine] at hle ⊢
  omega

theorem checkBceConstCert_sound {P : Poly} {cert : BoundsCert} {idx : AffineExpr} {L U len : Int}
    (h : checkBceConstCert P cert idx L U len = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    0 ≤ evalAffine idx.c idx.c0 x ∧ evalAffine idx.c idx.c0 x < len := by
  simp only [checkBceConstCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hL, hU⟩, hlo⟩, hhi⟩
  have h1 := checkLowerCert_sound hlo hsat
  have h2 := checkUpperCert_sound hhi hsat
  omega

theorem checkBceCert_sound {P : Poly} {cert : BoundsCert} {idx len : AffineExpr}
    (h : checkBceCert P cert idx len = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    0 ≤ evalAffine idx.c idx.c0 x ∧ evalAffine idx.c idx.c0 x < evalAffine len.c len.c0 x := by
  simp only [checkBceCert, Bool.and_eq_true] at h
  exact ⟨checkLowerCert_sound h.1 hsat, checkAffineLtCert_sound h.2 hsat⟩

theorem checkOverflowCert_sound {P : Poly} {cert : BoundsCert} {e : AffineExpr} {lo hi : Int}
    (h : checkOverflowCert P cert e lo hi = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    lo ≤ evalAffine e.c e.c0 x ∧ evalAffine e.c e.c0 x ≤ hi := by
  simp only [checkOverflowCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨_, hlo⟩, hhi⟩
  exact ⟨checkLowerCert_sound hlo hsat, checkUpperCert_sound hhi hsat⟩

theorem checkDisjointCert_sound {P : Poly} {cert : DisjointCert} {r1 r2 : AffineRange}
    (h : checkDisjointCert P cert r1 r2 = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    ∀ k1 k2 : Int,
      evalAffine r1.lo.c r1.lo.c0 x ≤ k1 → k1 < evalAffine r1.hi.c r1.hi.c0 x →
      evalAffine r2.lo.c r2.lo.c0 x ≤ k2 → k2 < evalAffine r2.hi.c r2.hi.c0 x →
      k1 ≠ k2 := by
  cases hdir : cert.dir with
  | true =>
      simp only [checkDisjointCert, hdir, ite_true] at h
      exact half_open_disjoint_of_sep (Or.inl (checkAffineUpperCert_sound h hsat))
  | false =>
      simp only [checkDisjointCert, hdir, Bool.false_eq_true, ite_false] at h
      exact half_open_disjoint_of_sep (Or.inr (checkAffineUpperCert_sound h hsat))

theorem checkInfeasibleCert_sound {P : Poly} {cert : FarkasCert}
    (h : checkInfeasibleCert P cert = true)
    (x : List Int) :
    ¬ satisfiesPoly P.A P.b x := by
  simp only [checkInfeasibleCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hlenPA, hlenAB⟩, hp⟩, hzero⟩, hneg⟩
  exact farkas_infeasible_sound
    (checkNonnegVec_sound hp) hlenPA hlenAB (checkIsZeroVec_sound hzero) hneg x

theorem checkStencil2DCert_sound {P : Poly} {cert : Stencil2DCert}
    {rowExpr colExpr hExpr wExpr : AffineExpr}
    (h : checkStencil2DCert P cert rowExpr colExpr hExpr wExpr = true)
    {x : List Int} (hsat : satisfiesPoly P.A P.b x) :
    0 ≤ evalAffine rowExpr.c rowExpr.c0 x * evalAffine wExpr.c wExpr.c0 x +
          evalAffine colExpr.c colExpr.c0 x ∧
    evalAffine rowExpr.c rowExpr.c0 x * evalAffine wExpr.c wExpr.c0 x +
          evalAffine colExpr.c colExpr.c0 x <
      evalAffine hExpr.c hExpr.c0 x * evalAffine wExpr.c wExpr.c0 x := by
  simp only [checkStencil2DCert, Bool.and_eq_true] at h
  have hrow := checkBceCert_sound h.1 hsat
  have hcol := checkBceCert_sound h.2 hsat
  exact grid2d_index_bounds hrow.1 hrow.2 hcol.1 hcol.2

/-! ## Section 7: Machine-Verified Concrete Instances -/

/-- Instance 1: 2D stencil `(y + 1) * W + (x - 1)` on 4D polyhedron `[y, x, H, W]` with
    `1 ≤ y`, `y ≤ H - 2`, `1 ≤ x`, `x ≤ W - 1`. -/
def stencilPoly : Poly :=
  { A := [[-1, 0, 0, 0], [1, 0, -1, 0], [0, -1, 0, 0], [0, 1, 0, -1]]
    b := [-1, -2, -1, -1] }

def stencilCert : Stencil2DCert :=
  { rowBce := { lo := { p := [1, 0, 0, 0], q := 1 }, hi := { p := [0, 1, 0, 0], q := 1 } }
    colBce := { lo := { p := [0, 0, 1, 0], q := 1 }, hi := { p := [0, 0, 0, 1], q := 1 } } }

theorem stencil2d_example_verified (y x H W : Int)
    (hy1 : 1 ≤ y) (hy2 : y ≤ H - 2) (hx1 : 1 ≤ x) (hx2 : x ≤ W - 1) :
    0 ≤ (y + 1) * W + (x - 1) ∧ (y + 1) * W + (x - 1) < H * W := by
  have hchk :
      checkStencil2DCert stencilPoly stencilCert
        { c := [1, 0, 0, 0], c0 := 1 }
        { c := [0, 1, 0, 0], c0 := -1 }
        { c := [0, 0, 1, 0], c0 := 0 }
        { c := [0, 0, 0, 1], c0 := 0 } = true := by
    rfl
  have hsat : satisfiesPoly stencilPoly.A stencilPoly.b [y, x, H, W] := by
    simp only [stencilPoly, satisfiesPoly, dot]
    exact ⟨by omega, by omega, by omega, by omega, trivial⟩
  have hres := checkStencil2DCert_sound hchk hsat
  simp only [evalAffine, dot] at hres
  have hr1 : 1 * y + (0 * x + (0 * H + (0 * W + 0))) + 1 = y + 1 := by omega
  have hr2 : 0 * y + (0 * x + (0 * H + (1 * W + 0))) + 0 = W := by omega
  have hr3 : 0 * y + (1 * x + (0 * H + (0 * W + 0))) + -1 = x - 1 := by omega
  have hr4 : 0 * y + (0 * x + (1 * H + (0 * W + 0))) + 0 = H := by omega
  rw [hr1, hr2, hr3, hr4] at hres
  exact hres

/-- Instance 2: Strided access `2 * i + 3 * j + 1` in `[0, n)` with fractional Farkas
    denominator `q = 2` on `[i, j, n]` with `0 ≤ i`, `0 ≤ j`, `4*i + 6*j ≤ 2*n - 4`. -/
def stridedPoly : Poly :=
  { A := [[-1, 0, 0], [0, -1, 0], [4, 6, -2]]
    b := [0, 0, -4] }

def stridedCert : BoundsCert :=
  { lo := { p := [2, 3, 0], q := 1 }
    hi := { p := [0, 0, 1], q := 2 } }

theorem strided_fractional_bce_verified (i j n : Int)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hbound : 4 * i + 6 * j ≤ 2 * n - 4) :
    0 ≤ 2 * i + 3 * j + 1 ∧ 2 * i + 3 * j + 1 < n := by
  have hchk :
      checkBceCert stridedPoly stridedCert
        { c := [2, 3, 0], c0 := 1 }
        { c := [0, 0, 1], c0 := 0 } = true := by
    rfl
  have hsat : satisfiesPoly stridedPoly.A stridedPoly.b [i, j, n] := by
    simp only [stridedPoly, satisfiesPoly, dot]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hres := checkBceCert_sound hchk hsat
  simpa [evalAffine, dot] using hres

/-- Instance 3: Disjoint split slices `[0, mid)` and `[mid, n)` on `[mid, n]` with
    `0 ≤ mid`, `mid ≤ n`. -/
def splitPoly : Poly :=
  { A := [[-1, 0], [1, -1]]
    b := [0, 0] }

def splitDisjointCert : DisjointCert :=
  { dir := true
    cert := { p := [0, 0], q := 1 } }

theorem split_slices_disjoint_verified (mid n : Int)
    (h0 : 0 ≤ mid) (h1 : mid ≤ n) :
    ∀ k1 k2 : Int, 0 ≤ k1 → k1 < mid → mid ≤ k2 → k2 < n → k1 ≠ k2 := by
  have hchk :
      checkDisjointCert splitPoly splitDisjointCert
        { lo := { c := [0, 0], c0 := 0 }, hi := { c := [1, 0], c0 := 0 } }
        { lo := { c := [1, 0], c0 := 0 }, hi := { c := [0, 1], c0 := 0 } } = true := by
    rfl
  have hsat : satisfiesPoly splitPoly.A splitPoly.b [mid, n] := by
    simp only [splitPoly, satisfiesPoly, dot]
    exact ⟨by omega, by omega, trivial⟩
  have hres := checkDisjointCert_sound hchk hsat
  simpa [evalAffine, dot] using hres

/-- Instance 4: Infeasible dead branch `x + y ≤ 4` and `2*x + 2*y ≥ 9` (`-2*x - 2*y ≤ -9`)
    certified dead by `p = [2, 1]`. -/
def deadBranchPoly : Poly :=
  { A := [[1, 1], [-2, -2]]
    b := [4, -9] }

def deadBranchCert : FarkasCert :=
  { p := [2, 1], q := 1 }

theorem dead_branch_infeasible_verified (x y : Int) :
    ¬ (x + y ≤ 4 ∧ -(2 * x + 2 * y) ≤ -9) := by
  have hchk : checkInfeasibleCert deadBranchPoly deadBranchCert = true := by
    rfl
  intro h
  have hsat : satisfiesPoly deadBranchPoly.A deadBranchPoly.b [x, y] := by
    simp only [deadBranchPoly, satisfiesPoly, dot]
    omega
  exact checkInfeasibleCert_sound hchk [x, y] hsat

/-! ## Axiom Verification -/

#print axioms farkas_upper_sound_equiv
#print axioms farkas_upper_sound
#print axioms farkas_strict_upper_sound
#print axioms farkas_lower_sound_equiv
#print axioms farkas_lower_sound
#print axioms farkas_infeasible_sound
#print axioms farkas_infeasible_implies_anything
#print axioms farkas_affine_upper_sound
#print axioms farkas_affine_lt_sound
#print axioms farkas_affine_lower_sound
#print axioms farkas_bce_sound
#print axioms farkas_bce_parametric_sound
#print axioms farkas_no_overflow_sound
#print axioms farkas_i32_no_overflow_sound
#print axioms farkas_i64_no_overflow_sound
#print axioms farkas_disjoint_ranges_sound
#print axioms farkas_disjoint_subslice_bce_sound
#print axioms grid2d_index_bounds
#print axioms grid2d_index_injective
#print axioms farkas_2d_stencil_sound
#print axioms grid3d_index_bounds
#print axioms farkas_3d_tensor_sound
#print axioms farkas_scale_cert_valid
#print axioms farkas_add_upper_certs_valid
#print axioms farkas_relax_upper_valid
#print axioms farkas_strengthen_poly_valid
#print axioms farkas_affine_trans_sound
#print axioms checkUpperCert_sound
#print axioms checkLowerCert_sound
#print axioms checkAffineUpperCert_sound
#print axioms checkAffineLtCert_sound
#print axioms checkBceConstCert_sound
#print axioms checkBceCert_sound
#print axioms checkOverflowCert_sound
#print axioms checkDisjointCert_sound
#print axioms checkInfeasibleCert_sound
#print axioms checkStencil2DCert_sound
#print axioms stencil2d_example_verified
#print axioms strided_fractional_bce_verified
#print axioms split_slices_disjoint_verified
#print axioms dead_branch_infeasible_verified

#print axioms dot_nil_left
#print axioms dot_nil_right
#print axioms dot_comm
#print axioms dot_scaleVec_left
#print axioms dot_negVec_left
#print axioms dot_addVec_left
#print axioms dot_subVec_left
#print axioms dot_isZeroVec_left
#print axioms isZeroVec_zeroVec
#print axioms dot_zeroVec_left
#print axioms vecEquiv_refl
#print axioms vecEquiv_symm
#print axioms vecEquiv_trans
#print axioms eq_implies_vecEquiv
#print axioms vecEquiv_dot_eq
#print axioms dot_combineRows
#print axioms int_mul_le_cancel_pos
#print axioms int_mul_lt_cancel_pos
#print axioms combineRows_le_dot_b
#print axioms half_open_disjoint_of_sep
#print axioms getCoeff_scaleVec
#print axioms getCoeff_addVec
#print axioms combineRows_scaleVec
#print axioms combineRows_addVec
#print axioms nonnegVec_scaleVec
#print axioms nonnegVec_addVec
#print axioms length_scaleVec
#print axioms length_addVec_eq
#print axioms isZeroVec_scaleVec_zero
#print axioms isZeroVec_addVec
#print axioms isZeroVec_combineRows_zeros
#print axioms combineRows_append_zeros
#print axioms dot_append_zeros
#print axioms checkNonnegVec_sound
#print axioms checkIsZeroVec_sound
#print axioms isZeroVec_getCoeff
#print axioms checkVecEquiv_sound

end ZcvidFarkasCertBce
