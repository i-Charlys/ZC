/-!
# Certified Lean 4 → C11 Farkas Proof-Certificate Verifier Generator

Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, standard axioms only).

Closes the Lean 4 ↔ C11 gap for Brique 9 (Farkas-Certified Polyhedral BCE, Disjointness,
2D Stencil Lifting & Dead-Branch Infeasibility):

1. **Exact Polyhedral Semantics & Column-Wise Executable Specs**:
   - Models the exact column-wise O(m * d) loop executed by the emitted C11 verifier:
     * `checkUpperSpec`        (constant upper bound `⟨c, x⟩ + c0 ≤ U`)
     * `checkLowerSpec`        (constant lower bound `L ≤ ⟨c, x⟩ + c0`)
     * `checkAffineShiftedSpec` (parametric shifted bound `⟨c1, x⟩ + c10 + delta ≤ ⟨c2, x⟩ + c20`)
     * `checkBceConstSpec`     (constant-length BCE `0 ≤ ⟨c, x⟩ + c0 < len`)
     * `checkBceSpec`          (parametric affine-length BCE `0 ≤ idx(x) < len(x)`)
     * `checkDisjointSpec`     (slice range disjointness `[a1, b1) ∩ [a2, b2) = ∅`)
     * `checkStencil2DSpec`    (2D bilinear stencil lifting `0 ≤ row(x)*W(x) + col(x) < H(x)*W(x)`)
     * `checkInfeasibleSpec`   (polyhedron infeasibility / dead-branch elimination)

2. **Machine-Checked Soundness Theorems**:
   - `checkUpperSpec_sound`
   - `checkLowerSpec_sound`
   - `checkAffineShiftedSpec_sound`
   - `checkBceConstSpec_sound`
   - `checkBceSpec_sound`
   - `checkDisjointSpec_sound`
   - `checkStencil2DSpec_sound`
   - `checkInfeasibleSpec_sound`
   - `i64_mul_fits_i128` & `i64_mul_neg_fits_i128` (proving every `int64_t * int64_t` product and
     its negation fit strictly inside signed 128-bit `[-2^127, 2^127 - 1]`).

3. **Deterministic Lean 4 → ISO C11 Header Emitter (`emitFarkasCertGenHeader`)**:
   - Emits `csrc/zcvid_farkas_cert_gen.h`: pure header-only ISO C11, ZERO `malloc`/`calloc`/`realloc`/`free`,
     ZERO compiler extensions (portable overflow-checked 128-bit signed arithmetic `ZcFarkasGenI128`),
     strict-aliasing & UBSan/ASan clean.
   - CLI entry point:
     `lean --run lean4/ZcvidFarkasCertGen.lean [--out <path> | --check <path>]`
-/

namespace ZcvidFarkasCertGen

-- ============================================================================
-- 1. Core Exact Integer Vector & Polyhedron Semantics
-- ============================================================================

/-- Safe coordinate access on `List Int`, defaulting to `0` out of bounds. -/
def getAt : List Int → Nat → Int
  | [], _      => 0
  | a :: _, 0  => a
  | _ :: as, k + 1 => getAt as k

/-- Exact integer inner product over the first `d` coordinates `∑_{j=0}^{d-1} u[j] * v[j]`. -/
def dotN : Nat → List Int → List Int → Int
  | 0, _, _     => 0
  | d + 1, u, v => dotN d u v + getAt u d * getAt v d

/-- Exact integer list inner product `∑_i u_i * v_i`. -/
def dotList : List Int → List Int → Int
  | [], _              => 0
  | _, []              => 0
  | a :: as, b :: bs   => a * b + dotList as bs

/-- Column-wise Farkas linear combination `∑_i p_i * A[i][col]`, mirroring the C11 loop. -/
def colCombine : List (List Int) → List Int → Nat → Int
  | [], _, _               => 0
  | _, [], _               => 0
  | row :: rows, pi :: ps, col => pi * getAt row col + colCombine rows ps col

/-- Polyhedral membership `∀ i, dotN d A_i x ≤ b_i`. -/
def satisfiesPoly (d : Nat) : List (List Int) → List Int → List Int → Prop
  | [], _, _               => True
  | _, [], _               => True
  | row :: rows, bi :: bs, x => dotN d row x ≤ bi ∧ satisfiesPoly d rows bs x

/-- Affine expression evaluation `dotN d c x + c0`. -/
def evalAffine (d : Nat) (c : List Int) (c0 : Int) (x : List Int) : Int :=
  dotN d c x + c0

/-- Boolean check that every entry of `p` is non-negative (`p[i] ≥ 0`). -/
def allNonnegB : List Int → Bool
  | []      => true
  | pi :: ps => decide (0 ≤ pi) && allNonnegB ps

/-- Boolean check that `A`, `b`, `p` have matching row count `m` and each row of `A` has length `d`. -/
def polyShapeOk (d : Nat) (A : List (List Int)) (b p : List Int) : Bool :=
  (A.length == b.length) && (p.length == A.length) && A.all (fun row => row.length == d)

/-- Boolean check of a column-wise predicate `pred j` for all `j < d`. -/
def allColsB : Nat → (Nat → Bool) → Bool
  | 0, _     => true
  | d + 1, f => allColsB d f && f d

-- ============================================================================
-- 2. Fundamental Linear Algebra & Positive-Cancellation Lemmas
-- ============================================================================

private theorem allNonnegB_spec :
    ∀ p : List Int, allNonnegB p = true → ∀ pi, pi ∈ p → 0 ≤ pi
  | [], _, _, hmem => nomatch hmem
  | a :: as, h, pi, hmem => by
      simp only [allNonnegB, Bool.and_eq_true, decide_eq_true_eq] at h
      cases hmem with
      | head => exact h.1
      | tail _ ht => exact allNonnegB_spec as h.2 pi ht

private theorem allColsB_spec :
    ∀ (d : Nat) (f : Nat → Bool), allColsB d f = true → ∀ j, j < d → f j = true
  | 0, _, _, _, hlt => nomatch hlt
  | d + 1, f, h, j, hlt => by
      simp only [allColsB, Bool.and_eq_true] at h
      by_cases hjd : j = d
      · subst hjd; exact h.2
      · exact allColsB_spec d f h.1 j (by omega)

/-- Exact bilinear identity linking the column-wise C11 loop `colCombine` to row-wise polyhedral sums:
    `∑_{j < d} (colCombine A p j) * x[j] = ∑_i p_i * (dotN d A_i x)`. -/
private def sumColWeighted (d : Nat) (A : List (List Int)) (p x : List Int) : Int :=
  match d with
  | 0     => 0
  | d' + 1 => sumColWeighted d' A p x + colCombine A p d' * getAt x d'

private def sumRowWeighted (d : Nat) : List (List Int) → List Int → List Int → Int
  | [], _, _               => 0
  | _, [], _               => 0
  | row :: rows, pi :: ps, x => pi * dotN d row x + sumRowWeighted d rows ps x

private theorem sumColWeighted_eq_sumRowWeighted (d : Nat) :
    ∀ (A : List (List Int)) (p x : List Int),
      sumColWeighted d A p x = sumRowWeighted d A p x := by
  induction d with
  | zero =>
      intro A p x
      induction A generalizing p with
      | nil => rfl
      | cons row rows ih =>
          cases p with
          | nil => rfl
          | cons pi ps =>
              simp only [sumColWeighted, sumRowWeighted, dotN, Int.mul_zero, Int.zero_add]
              exact ih ps
  | succ d' ih =>
      intro A p x
      induction A generalizing p with
      | nil =>
          simp only [sumColWeighted, colCombine, Int.zero_mul, Int.add_zero]
          exact ih [] p x
      | cons row rows iha =>
          cases p with
          | nil =>
              simp only [sumColWeighted, colCombine, Int.zero_mul, Int.add_zero]
              exact ih (row :: rows) [] x
          | cons pi ps =>
              have hstep : sumColWeighted d' (row :: rows) (pi :: ps) x =
                  pi * dotN d' row x + sumRowWeighted d' rows ps x := ih (row :: rows) (pi :: ps) x
              have htail := iha ps
              have htail' : sumColWeighted d' rows ps x = sumRowWeighted d' rows ps x := ih rows ps x
              simp only [sumColWeighted, colCombine, sumRowWeighted, dotN] at htail ⊢
              rw [hstep, Int.add_mul, Int.mul_add, Int.mul_assoc]
              omega

/-- Non-negative linear combination of `dotN d A_i x ≤ b_i` satisfies
    `sumRowWeighted d A p x ≤ dotList p b`. -/
private theorem sumRowWeighted_le_dotList (d : Nat) :
    ∀ (A : List (List Int)) (b p x : List Int),
      allNonnegB p = true →
      A.length = b.length →
      p.length = A.length →
      satisfiesPoly d A b x →
      sumRowWeighted d A p x ≤ dotList p b
  | [], [], [], _, _, _, _, _ => by simp [sumRowWeighted, dotList]
  | [], _ :: _, _, _, _, hAB, _, _ => by simp at hAB
  | _ :: _, [], _, _, _, hAB, _, _ => by simp at hAB
  | _ :: _, _ :: _, [], _, _, _, hPA, _ => by simp at hPA
  | [], [], _ :: _, _, _, _, hPA, _ => by simp at hPA
  | row :: rows, bi :: bs, pi :: ps, x, hnn, hAB, hPA, hsat => by
      simp only [allNonnegB, Bool.and_eq_true, decide_eq_true_eq] at hnn
      have hAB' : rows.length = bs.length := by simpa using hAB
      have hPA' : ps.length = rows.length := by simpa using hPA
      have hmul : pi * dotN d row x ≤ pi * bi :=
        Int.mul_le_mul_of_nonneg_left hsat.1 hnn.1
      have htail := sumRowWeighted_le_dotList d rows bs ps x hnn.2 hAB' hPA' hsat.2
      simp only [sumRowWeighted, dotList]
      omega

/-- Positive integer left-cancellation for `≤`. -/
private theorem int_mul_le_cancel_pos {q a b : Int} (hq : 0 < q) (h : q * a ≤ q * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b + 1 ≤ a := by omega
    have hmul : q * (b + 1) ≤ q * a := Int.mul_le_mul_of_nonneg_left hba (by omega)
    rw [Int.mul_add, Int.mul_one] at hmul
    omega

/-- When `colCombine A p j = q * c[j]` for every `j < d`, `sumColWeighted d A p x = q * dotN d c x`. -/
private theorem sumColWeighted_eq_mul_dotN
    (A : List (List Int)) (p c x : List Int) (q : Int) :
    ∀ d : Nat,
      (∀ j, j < d → colCombine A p j = q * getAt c j) →
      sumColWeighted d A p x = q * dotN d c x
  | 0, _ => by simp [sumColWeighted, dotN]
  | d' + 1, hcol => by
      have ih := sumColWeighted_eq_mul_dotN A p c x q d' (fun j hj => hcol j (by omega))
      have hd := hcol d' (Nat.lt_succ_self d')
      simp only [sumColWeighted, dotN]
      rw [ih, hd, Int.mul_add, Int.mul_assoc]

/-- When `colCombine A p j = -(q * c[j])` for every `j < d`, `sumColWeighted d A p x = -(q * dotN d c x)`. -/
private theorem sumColWeighted_eq_neg_mul_dotN
    (A : List (List Int)) (p c x : List Int) (q : Int) :
    ∀ d : Nat,
      (∀ j, j < d → colCombine A p j = -(q * getAt c j)) →
      sumColWeighted d A p x = -(q * dotN d c x)
  | 0, _ => by simp [sumColWeighted, dotN]
  | d' + 1, hcol => by
      have ih := sumColWeighted_eq_neg_mul_dotN A p c x q d' (fun j hj => hcol j (by omega))
      have hd := hcol d' (Nat.lt_succ_self d')
      simp only [sumColWeighted, dotN]
      rw [ih, hd, Int.neg_mul, Int.mul_add, Int.mul_assoc]
      omega

/-- When `colCombine A p j = q * c1[j] - q * c2[j]` for every `j < d`,
    `sumColWeighted d A p x = q * dotN d c1 x - q * dotN d c2 x`. -/
private theorem sumColWeighted_eq_sub_mul_dotN
    (A : List (List Int)) (p c1 c2 x : List Int) (q : Int) :
    ∀ d : Nat,
      (∀ j, j < d → colCombine A p j = q * getAt c1 j - q * getAt c2 j) →
      sumColWeighted d A p x = q * dotN d c1 x - q * dotN d c2 x
  | 0, _ => by simp [sumColWeighted, dotN]
  | d' + 1, hcol => by
      have ih := sumColWeighted_eq_sub_mul_dotN A p c1 c2 x q d' (fun j hj => hcol j (by omega))
      have hd := hcol d' (Nat.lt_succ_self d')
      simp only [sumColWeighted, dotN]
      rw [ih, hd, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
      omega

/-- When `colCombine A p j = 0` for every `j < d`, `sumColWeighted d A p x = 0`. -/
private theorem sumColWeighted_eq_zero
    (A : List (List Int)) (p x : List Int) :
    ∀ d : Nat,
      (∀ j, j < d → colCombine A p j = 0) →
      sumColWeighted d A p x = 0
  | 0, _ => rfl
  | d' + 1, hcol => by
      have ih := sumColWeighted_eq_zero A p x d' (fun j hj => hcol j (by omega))
      have hd := hcol d' (Nat.lt_succ_self d')
      simp only [sumColWeighted, ih, hd, Int.zero_mul, Int.add_zero]

-- ============================================================================
-- 3. Executable Verifier Specifications (Exact Mirror of Emitted C11)
-- ============================================================================

/-- Executable upper-bound checker spec: verifies `dotN d c x + c0 ≤ U` on `A x ≤ b`. -/
def checkUpperSpec (d : Nat) (A : List (List Int)) (b p c : List Int) (q c0 U : Int) : Bool :=
  decide (0 < q) &&
  polyShapeOk d A b p &&
  allNonnegB p &&
  allColsB d (fun j => colCombine A p j == q * getAt c j) &&
  decide (dotList p b + (q * c0 - q * U) ≤ 0)

/-- Executable lower-bound checker spec: verifies `L ≤ dotN d c x + c0` on `A x ≤ b`. -/
def checkLowerSpec (d : Nat) (A : List (List Int)) (b p c : List Int) (q c0 L : Int) : Bool :=
  decide (0 < q) &&
  polyShapeOk d A b p &&
  allNonnegB p &&
  allColsB d (fun j => colCombine A p j == -(q * getAt c j)) &&
  decide (dotList p b + (q * L - q * c0) ≤ 0)

/-- Executable shifted affine upper-bound checker spec:
    verifies `evalAffine d c1 c10 x + delta ≤ evalAffine d c2 c20 x` on `A x ≤ b`. -/
def checkAffineShiftedSpec (d : Nat) (A : List (List Int)) (b p c1 c2 : List Int)
    (q c10 c20 delta : Int) : Bool :=
  decide (0 < q) &&
  polyShapeOk d A b p &&
  allNonnegB p &&
  allColsB d (fun j => colCombine A p j == q * getAt c1 j - q * getAt c2 j) &&
  decide (dotList p b + ((q * c10 - q * c20) + q * delta) ≤ 0)

/-- Executable constant-length BCE checker spec:
    verifies `0 ≤ evalAffine d c c0 x < len` on `A x ≤ b` (uses `idx + 1 ≤ len`, avoiding `len - 1` underflow). -/
def checkBceConstSpec (d : Nat) (A : List (List Int)) (b pLo pHi c : List Int)
    (qLo qHi c0 len : Int) : Bool :=
  checkLowerSpec d A b pLo c qLo c0 0 &&
  checkUpperSpec d A b pHi c qHi (c0 + 1) len

/-- Executable parametric BCE checker spec:
    verifies `0 ≤ evalAffine d c c0 x < evalAffine d lenC len0 x` on `A x ≤ b`. -/
def checkBceSpec (d : Nat) (A : List (List Int)) (b pLo pHi c lenC : List Int)
    (qLo qHi c0 len0 : Int) : Bool :=
  checkLowerSpec d A b pLo c qLo c0 0 &&
  checkAffineShiftedSpec d A b pHi c lenC qHi c0 len0 1

/-- Executable slice-range disjointness checker spec:
    verifies `[a1(x), b1(x)) ∩ [a2(x), b2(x)) = ∅` via `b1(x) ≤ a2(x)` (`r1BeforeR2 = true`)
    or `b2(x) ≤ a1(x)` (`r1BeforeR2 = false`). -/
def checkDisjointSpec (d : Nat) (A : List (List Int)) (b p : List Int) (q : Int)
    (a1 b1 a2 b2 : List Int) (a10 b10 a20 b20 : Int) (r1BeforeR2 : Bool) : Bool :=
  if r1BeforeR2 then
    checkAffineShiftedSpec d A b p b1 a2 q b10 a20 0
  else
    checkAffineShiftedSpec d A b p b2 a1 q b20 a10 0

/-- Executable 2D bilinear stencil checker spec:
    verifies `0 ≤ row(x) < H(x)` and `0 ≤ col(x) < W(x)`. -/
def checkStencil2DSpec (d : Nat) (A : List (List Int)) (b : List Int)
    (pRLo pRHi pCLo pCHi : List Int) (qRLo qRHi qCLo qCHi : Int)
    (rowC colC hC wC : List Int) (row0 col0 h0 w0 : Int) : Bool :=
  checkBceSpec d A b pRLo pRHi rowC hC qRLo qRHi row0 h0 &&
  checkBceSpec d A b pCLo pCHi colC wC qCLo qCHi col0 w0

/-- Executable polyhedron infeasibility checker spec: verifies `A x ≤ b` has no solution. -/
def checkInfeasibleSpec (d : Nat) (A : List (List Int)) (b p : List Int) : Bool :=
  polyShapeOk d A b p &&
  allNonnegB p &&
  allColsB d (fun j => colCombine A p j == 0) &&
  decide (dotList p b < 0)

-- ============================================================================
-- 4. Machine-Checked Soundness Theorems for Every Verifier
-- ============================================================================

private theorem polyShapeOk_lens {d : Nat} {A : List (List Int)} {b p : List Int}
    (h : polyShapeOk d A b p = true) : A.length = b.length ∧ p.length = A.length := by
  unfold polyShapeOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

/-- **Soundness of `checkUpperSpec`**: acceptance proves `dotN d c x + c0 ≤ U` for EVERY `x ∈ P`. -/
theorem checkUpperSpec_sound {d : Nat} {A : List (List Int)} {b p c : List Int} {q c0 U : Int}
    (hchk : checkUpperSpec d A b p c q c0 U = true)
    {x : List Int} (hsat : satisfiesPoly d A b x) :
    evalAffine d c c0 x ≤ U := by
  unfold checkUpperSpec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hq, hshape⟩, hnn⟩, hcols⟩, hrhs⟩ := hchk
  have ⟨hAB, hPA⟩ := polyShapeOk_lens hshape
  have hcolEq : ∀ j, j < d → colCombine A p j = q * getAt c j := by
    intro j hj
    have := allColsB_spec d _ hcols j hj
    simpa [beq_iff_eq] using this
  have hcomb : sumColWeighted d A p x = q * dotN d c x :=
    sumColWeighted_eq_mul_dotN A p c x q d hcolEq
  have hle : sumRowWeighted d A p x ≤ dotList p b :=
    sumRowWeighted_le_dotList d A b p x hnn hAB hPA hsat
  rw [← sumColWeighted_eq_sumRowWeighted, hcomb] at hle
  have hqle : q * (dotN d c x + c0) ≤ q * U := by
    rw [Int.mul_add]
    omega
  exact int_mul_le_cancel_pos hq hqle

/-- **Soundness of `checkLowerSpec`**: acceptance proves `L ≤ dotN d c x + c0` for EVERY `x ∈ P`. -/
theorem checkLowerSpec_sound {d : Nat} {A : List (List Int)} {b p c : List Int} {q c0 L : Int}
    (hchk : checkLowerSpec d A b p c q c0 L = true)
    {x : List Int} (hsat : satisfiesPoly d A b x) :
    L ≤ evalAffine d c c0 x := by
  unfold checkLowerSpec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hq, hshape⟩, hnn⟩, hcols⟩, hrhs⟩ := hchk
  have ⟨hAB, hPA⟩ := polyShapeOk_lens hshape
  have hcolEq : ∀ j, j < d → colCombine A p j = -(q * getAt c j) := by
    intro j hj
    have := allColsB_spec d _ hcols j hj
    simpa [beq_iff_eq] using this
  have hcomb : sumColWeighted d A p x = -(q * dotN d c x) :=
    sumColWeighted_eq_neg_mul_dotN A p c x q d hcolEq
  have hle : sumRowWeighted d A p x ≤ dotList p b :=
    sumRowWeighted_le_dotList d A b p x hnn hAB hPA hsat
  rw [← sumColWeighted_eq_sumRowWeighted, hcomb] at hle
  have hqle : q * L ≤ q * (dotN d c x + c0) := by
    rw [Int.mul_add]
    omega
  exact int_mul_le_cancel_pos hq hqle

/-- **Soundness of `checkAffineShiftedSpec`**:
    acceptance proves `evalAffine d c1 c10 x + delta ≤ evalAffine d c2 c20 x` for EVERY `x ∈ P`. -/
theorem checkAffineShiftedSpec_sound {d : Nat} {A : List (List Int)} {b p c1 c2 : List Int}
    {q c10 c20 delta : Int}
    (hchk : checkAffineShiftedSpec d A b p c1 c2 q c10 c20 delta = true)
    {x : List Int} (hsat : satisfiesPoly d A b x) :
    evalAffine d c1 c10 x + delta ≤ evalAffine d c2 c20 x := by
  unfold checkAffineShiftedSpec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hq, hshape⟩, hnn⟩, hcols⟩, hrhs⟩ := hchk
  have ⟨hAB, hPA⟩ := polyShapeOk_lens hshape
  have hcolEq : ∀ j, j < d → colCombine A p j = q * getAt c1 j - q * getAt c2 j := by
    intro j hj
    have := allColsB_spec d _ hcols j hj
    simpa [beq_iff_eq] using this
  have hcomb : sumColWeighted d A p x = q * dotN d c1 x - q * dotN d c2 x :=
    sumColWeighted_eq_sub_mul_dotN A p c1 c2 x q d hcolEq
  have hle : sumRowWeighted d A p x ≤ dotList p b :=
    sumRowWeighted_le_dotList d A b p x hnn hAB hPA hsat
  rw [← sumColWeighted_eq_sumRowWeighted, hcomb] at hle
  have hqle : q * (dotN d c1 x + c10 + delta) ≤ q * (dotN d c2 x + c20) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  exact int_mul_le_cancel_pos hq hqle

/-- **Soundness of `checkBceConstSpec`**:
    acceptance proves `0 ≤ evalAffine d c c0 x ∧ evalAffine d c c0 x < len` for EVERY `x ∈ P`. -/
theorem checkBceConstSpec_sound {d : Nat} {A : List (List Int)} {b pLo pHi c : List Int}
    {qLo qHi c0 len : Int}
    (hchk : checkBceConstSpec d A b pLo pHi c qLo qHi c0 len = true)
    {x : List Int} (hsat : satisfiesPoly d A b x) :
    0 ≤ evalAffine d c c0 x ∧ evalAffine d c c0 x < len := by
  unfold checkBceConstSpec at hchk
  simp only [Bool.and_eq_true] at hchk
  have hlo := checkLowerSpec_sound hchk.1 hsat
  have hhi := checkUpperSpec_sound hchk.2 hsat
  unfold evalAffine at hlo hhi ⊢
  omega

/-- **Soundness of `checkBceSpec`**:
    acceptance proves `0 ≤ evalAffine d c c0 x ∧ evalAffine d c c0 x < evalAffine d lenC len0 x`
    for EVERY `x ∈ P`. -/
theorem checkBceSpec_sound {d : Nat} {A : List (List Int)} {b pLo pHi c lenC : List Int}
    {qLo qHi c0 len0 : Int}
    (hchk : checkBceSpec d A b pLo pHi c lenC qLo qHi c0 len0 = true)
    {x : List Int} (hsat : satisfiesPoly d A b x) :
    0 ≤ evalAffine d c c0 x ∧ evalAffine d c c0 x < evalAffine d lenC len0 x := by
  unfold checkBceSpec at hchk
  simp only [Bool.and_eq_true] at hchk
  have hlo := checkLowerSpec_sound hchk.1 hsat
  have hhi := checkAffineShiftedSpec_sound hchk.2 hsat
  exact ⟨hlo, by omega⟩

/-- **Soundness of `checkDisjointSpec`**:
    acceptance proves every `k1 ∈ [a1(x), b1(x))` and `k2 ∈ [a2(x), b2(x))` satisfy `k1 ≠ k2`. -/
theorem checkDisjointSpec_sound {d : Nat} {A : List (List Int)} {b p : List Int} {q : Int}
    {a1 b1 a2 b2 : List Int} {a10 b10 a20 b20 : Int} {r1BeforeR2 : Bool}
    (hchk : checkDisjointSpec d A b p q a1 b1 a2 b2 a10 b10 a20 b20 r1BeforeR2 = true)
    {x : List Int} (hsat : satisfiesPoly d A b x) :
    ∀ k1 k2 : Int,
      evalAffine d a1 a10 x ≤ k1 → k1 < evalAffine d b1 b10 x →
      evalAffine d a2 a20 x ≤ k2 → k2 < evalAffine d b2 b20 x →
      k1 ≠ k2 := by
  unfold checkDisjointSpec at hchk
  cases r1BeforeR2 with
  | true =>
      simp only [↓reduceIte] at hchk
      have hsep := checkAffineShiftedSpec_sound hchk hsat
      intro k1 k2 _ h1hi h2lo _
      omega
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hsep := checkAffineShiftedSpec_sound hchk hsat
      intro k1 k2 h1lo _ _ h2hi
      omega

/-- **Soundness of `checkStencil2DSpec`**:
    acceptance proves `0 ≤ row(x) * W(x) + col(x) < H(x) * W(x)` for EVERY `x ∈ P`. -/
theorem checkStencil2DSpec_sound {d : Nat} {A : List (List Int)} {b : List Int}
    {pRLo pRHi pCLo pCHi : List Int} {qRLo qRHi qCLo qCHi : Int}
    {rowC colC hC wC : List Int} {row0 col0 h0 w0 : Int}
    (hchk : checkStencil2DSpec d A b pRLo pRHi pCLo pCHi qRLo qRHi qCLo qCHi
      rowC colC hC wC row0 col0 h0 w0 = true)
    {x : List Int} (hsat : satisfiesPoly d A b x) :
    0 ≤ evalAffine d rowC row0 x * evalAffine d wC w0 x + evalAffine d colC col0 x ∧
    evalAffine d rowC row0 x * evalAffine d wC w0 x + evalAffine d colC col0 x <
      evalAffine d hC h0 x * evalAffine d wC w0 x := by
  unfold checkStencil2DSpec at hchk
  simp only [Bool.and_eq_true] at hchk
  have ⟨hr0, hrH⟩ := checkBceSpec_sound hchk.1 hsat
  have ⟨hc0, hcW⟩ := checkBceSpec_sound hchk.2 hsat
  have hWpos : 0 < evalAffine d wC w0 x := by omega
  have hprod0 : 0 ≤ evalAffine d rowC row0 x * evalAffine d wC w0 x :=
    Int.mul_nonneg hr0 (by omega)
  have hr1 : evalAffine d rowC row0 x + 1 ≤ evalAffine d hC h0 x := by omega
  have hmul := Int.mul_le_mul_of_nonneg_right hr1 (by omega : 0 ≤ evalAffine d wC w0 x)
  rw [Int.add_mul, Int.one_mul] at hmul
  omega

/-- **Soundness of `checkInfeasibleSpec`**:
    acceptance proves NO `x` satisfies `A x ≤ b`. -/
theorem checkInfeasibleSpec_sound {d : Nat} {A : List (List Int)} {b p : List Int}
    (hchk : checkInfeasibleSpec d A b p = true)
    (x : List Int) :
    ¬ satisfiesPoly d A b x := by
  unfold checkInfeasibleSpec at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hshape, hnn⟩, hcols⟩, hneg⟩ := hchk
  have ⟨hAB, hPA⟩ := polyShapeOk_lens hshape
  intro hsat
  have hcol0 : ∀ j, j < d → colCombine A p j = 0 := by
    intro j hj
    have := allColsB_spec d _ hcols j hj
    simpa [beq_iff_eq] using this
  have hcomb : sumColWeighted d A p x = 0 := sumColWeighted_eq_zero A p x d hcol0
  have hle : sumRowWeighted d A p x ≤ dotList p b :=
    sumRowWeighted_le_dotList d A b p x hnn hAB hPA hsat
  rw [← sumColWeighted_eq_sumRowWeighted, hcomb] at hle
  omega

-- ============================================================================
-- 5. Exact 128-Bit Signed Arithmetic Range Soundness for C11 Backend
-- ============================================================================

def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int :=  9223372036854775807
def I128_MIN : Int := -170141183460469231731687303715884105728
def I128_MAX : Int :=  170141183460469231731687303715884105727

private theorem mul_bound_of_abs_le {a b M : Int}
    (hM : 0 ≤ M) (ha1 : -M ≤ a) (ha2 : a ≤ M) (hb1 : -M ≤ b) (hb2 : b ≤ M) :
    -(M * M) ≤ a * b ∧ a * b ≤ M * M := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have h1 : 0 ≤ a * b := Int.mul_nonneg ha hb
      have h2 : a * b ≤ M * b := Int.mul_le_mul_of_nonneg_right ha2 hb
      have h3 : M * b ≤ M * M := Int.mul_le_mul_of_nonneg_left hb2 hM
      have h4 : 0 ≤ M * M := Int.mul_nonneg hM hM
      omega
    · have hbn : 0 ≤ -b := by omega
      have hbnM : -b ≤ M := by omega
      have h1 : 0 ≤ a * (-b) := Int.mul_nonneg ha hbn
      have h2 : a * (-b) ≤ M * (-b) := Int.mul_le_mul_of_nonneg_right ha2 hbn
      have h3 : M * (-b) ≤ M * M := Int.mul_le_mul_of_nonneg_left hbnM hM
      rw [Int.mul_neg] at h1 h2
      have h4 : 0 ≤ M * M := Int.mul_nonneg hM hM
      omega
  · by_cases hb : 0 ≤ b
    · have han : 0 ≤ -a := by omega
      have hanM : -a ≤ M := by omega
      have h1 : 0 ≤ (-a) * b := Int.mul_nonneg han hb
      have h2 : (-a) * b ≤ M * b := Int.mul_le_mul_of_nonneg_right hanM hb
      have h3 : M * b ≤ M * M := Int.mul_le_mul_of_nonneg_left hb2 hM
      rw [Int.neg_mul] at h1 h2
      have h4 : 0 ≤ M * M := Int.mul_nonneg hM hM
      omega
    · have han : 0 ≤ -a := by omega
      have hanM : -a ≤ M := by omega
      have hbn : 0 ≤ -b := by omega
      have hbnM : -b ≤ M := by omega
      have h1 : 0 ≤ (-a) * (-b) := Int.mul_nonneg han hbn
      have h2 : (-a) * (-b) ≤ M * (-b) := Int.mul_le_mul_of_nonneg_right hanM hbn
      have h3 : M * (-b) ≤ M * M := Int.mul_le_mul_of_nonneg_left hbnM hM
      rw [Int.neg_mul_neg] at h1 h2
      have h4 : 0 ≤ M * M := Int.mul_nonneg hM hM
      omega

/-- Every product `a * b` of two `int64_t` values fits strictly inside signed 128-bit
    (specifically `|a * b| ≤ 2^126 < 2^127`), so `zc_farkas_gen_i128_mul_i64` can NEVER overflow. -/
theorem i64_mul_fits_i128 {a b : Int}
    (ha1 : I64_MIN ≤ a) (ha2 : a ≤ I64_MAX)
    (hb1 : I64_MIN ≤ b) (hb2 : b ≤ I64_MAX) :
    I128_MIN ≤ a * b ∧ a * b ≤ I128_MAX := by
  have h := mul_bound_of_abs_le (M := (9223372036854775808 : Int)) (by decide)
    (by unfold I64_MIN at ha1; omega) (by unfold I64_MAX at ha2; omega)
    (by unfold I64_MIN at hb1; omega) (by unfold I64_MAX at hb2; omega)
  unfold I128_MIN I128_MAX
  omega

/-- The negation `-(a * b)` of any `int64_t * int64_t` product ALSO fits strictly inside
    signed 128-bit (`|-(a * b)| ≤ 2^126 < 2^127`), justifying `zc_farkas_gen_i128_neg` inside `mul_i64`
    and `verify_lower`. -/
theorem i64_mul_neg_fits_i128 {a b : Int}
    (ha1 : I64_MIN ≤ a) (ha2 : a ≤ I64_MAX)
    (hb1 : I64_MIN ≤ b) (hb2 : b ≤ I64_MAX) :
    I128_MIN ≤ -(a * b) ∧ -(a * b) ≤ I128_MAX := by
  have h := mul_bound_of_abs_le (M := (9223372036854775808 : Int)) (by decide)
    (by unfold I64_MIN at ha1; omega) (by unfold I64_MAX at ha2; omega)
    (by unfold I64_MIN at hb1; omega) (by unfold I64_MAX at hb2; omega)
  unfold I128_MIN I128_MAX
  omega

-- ============================================================================
-- 6. Deterministic Pure-Lean C11 Header Generator (`csrc/zcvid_farkas_cert_gen.h`)
-- ============================================================================

/-- Deterministic generator for `csrc/zcvid_farkas_cert_gen.h`.
    Emits strict ISO C11, zero heap allocations, overflow-checked portable 128-bit
    arithmetic, and exact mirrors of every machine-verified spec in this module. -/
def emitFarkasCertGenHeader : String :=
  String.intercalate "\n" [
    "/*",
    " * zcvid_farkas_cert_gen.h - AUTO-GENERATED BY LEAN 4.36.0 — DO NOT EDIT MANUALLY",
    " *",
    " * Source of truth : lean4/ZcvidFarkasCertGen.lean",
    " * Regeneration    : lean --run lean4/ZcvidFarkasCertGen.lean --out csrc/zcvid_farkas_cert_gen.h",
    " * Parity check    : lean --run lean4/ZcvidFarkasCertGen.lean --check csrc/zcvid_farkas_cert_gen.h",
    " *",
    " * Machine-checked soundness theorems (pure Lean 4.36.0 Core, 0 sorryAx, 0 native_decide):",
    " *   - ZcvidFarkasCertGen.checkUpperSpec_sound",
    " *   - ZcvidFarkasCertGen.checkLowerSpec_sound",
    " *   - ZcvidFarkasCertGen.checkAffineShiftedSpec_sound",
    " *   - ZcvidFarkasCertGen.checkBceConstSpec_sound",
    " *   - ZcvidFarkasCertGen.checkBceSpec_sound",
    " *   - ZcvidFarkasCertGen.checkDisjointSpec_sound",
    " *   - ZcvidFarkasCertGen.checkStencil2DSpec_sound",
    " *   - ZcvidFarkasCertGen.checkInfeasibleSpec_sound",
    " *   - ZcvidFarkasCertGen.i64_mul_fits_i128 & i64_mul_neg_fits_i128",
    " *",
    " * Guardrails:",
    " *   - Strict ISO C11 (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG)",
    " *   - Zero malloc/calloc/realloc/free, O(1) stack space, zero __int128 extensions",
    " *   - Overflow-checked portable 128-bit signed arithmetic (ZcFarkasGenI128)",
    " *   - Strict-aliasing & UBSan/ASan clean",
    " */",
    "",
    "#ifndef ZCVID_FARKAS_CERT_GEN_H",
    "#define ZCVID_FARKAS_CERT_GEN_H",
    "",
    "#include <limits.h>",
    "#include <stdbool.h>",
    "#include <stddef.h>",
    "#include <stdint.h>",
    "",
    "#ifdef __cplusplus",
    "extern \"C\" {",
    "#endif",
    "",
    "/* =========================================================================",
    " * 0. Status Codes",
    " * ========================================================================= */",
    "",
    "typedef enum {",
    "    ZC_FARKAS_GEN_OK                 = 0,",
    "    ZC_FARKAS_GEN_ERR_INVALID_ARG    = 1,",
    "    ZC_FARKAS_GEN_ERR_BAD_DENOM      = 2,",
    "    ZC_FARKAS_GEN_ERR_NEG_MULTIPLIER = 3,",
    "    ZC_FARKAS_GEN_ERR_COMB_MISMATCH  = 4,",
    "    ZC_FARKAS_GEN_ERR_RHS_VIOLATED   = 5,",
    "    ZC_FARKAS_GEN_ERR_OVERFLOW       = 6",
    "} ZcFarkasGenStatus;",
    "",
    "/* =========================================================================",
    " * 1. Portable Overflow-Checked 128-Bit Signed Arithmetic (Value = hi * 2^64 + lo)",
    " * ========================================================================= */",
    "",
    "typedef struct {",
    "    int64_t  hi;",
    "    uint64_t lo;",
    "} ZcFarkasGenI128;",
    "",
    "static inline ZcFarkasGenI128 zc_farkas_gen_i128_zero(void) {",
    "    ZcFarkasGenI128 z;",
    "    z.hi = 0;",
    "    z.lo = 0u;",
    "    return z;",
    "}",
    "",
    "static inline int zc_farkas_gen_i128_cmp(ZcFarkasGenI128 a, ZcFarkasGenI128 b) {",
    "    if (a.hi < b.hi) return -1;",
    "    if (a.hi > b.hi) return 1;",
    "    if (a.lo < b.lo) return -1;",
    "    if (a.lo > b.lo) return 1;",
    "    return 0;",
    "}",
    "",
    "static inline bool zc_farkas_gen_i128_eq(ZcFarkasGenI128 a, ZcFarkasGenI128 b) {",
    "    return a.hi == b.hi && a.lo == b.lo;",
    "}",
    "",
    "static inline bool zc_farkas_gen_add_i64_carry(int64_t a, int64_t b, uint64_t carry, int64_t *out) {",
    "    if (carry != 0u) {",
    "        if (b < INT64_MAX) {",
    "            b += 1;",
    "        } else if (a < INT64_MAX) {",
    "            a += 1;",
    "        } else {",
    "            return false;",
    "        }",
    "    }",
    "    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {",
    "        return false;",
    "    }",
    "    *out = a + b;",
    "    return true;",
    "}",
    "",
    "static inline bool zc_farkas_gen_sub_i64_borrow(int64_t a, int64_t b, uint64_t borrow, int64_t *out) {",
    "    if (b == INT64_MIN) {",
    "        if (borrow != 0u) {",
    "            if (a > 0) return false;",
    "            *out = a + INT64_MAX;",
    "            return true;",
    "        } else {",
    "            if (a >= 0) return false;",
    "            *out = (a + 1) + INT64_MAX;",
    "            return true;",
    "        }",
    "    } else {",
    "        int64_t nb = -b;",
    "        if (borrow != 0u) {",
    "            nb -= 1;",
    "        }",
    "        return zc_farkas_gen_add_i64_carry(a, nb, 0u, out);",
    "    }",
    "}",
    "",
    "static inline bool zc_farkas_gen_i128_add(ZcFarkasGenI128 a, ZcFarkasGenI128 b, ZcFarkasGenI128 *out) {",
    "    uint64_t lo = a.lo + b.lo;",
    "    uint64_t carry = (lo < a.lo) ? 1u : 0u;",
    "    int64_t hi = 0;",
    "    if (!zc_farkas_gen_add_i64_carry(a.hi, b.hi, carry, &hi)) {",
    "        return false;",
    "    }",
    "    out->hi = hi;",
    "    out->lo = lo;",
    "    return true;",
    "}",
    "",
    "static inline bool zc_farkas_gen_i128_sub(ZcFarkasGenI128 a, ZcFarkasGenI128 b, ZcFarkasGenI128 *out) {",
    "    uint64_t lo = a.lo - b.lo;",
    "    uint64_t borrow = (a.lo < b.lo) ? 1u : 0u;",
    "    int64_t hi = 0;",
    "    if (!zc_farkas_gen_sub_i64_borrow(a.hi, b.hi, borrow, &hi)) {",
    "        return false;",
    "    }",
    "    out->hi = hi;",
    "    out->lo = lo;",
    "    return true;",
    "}",
    "",
    "static inline bool zc_farkas_gen_i128_neg(ZcFarkasGenI128 a, ZcFarkasGenI128 *out) {",
    "    if (a.hi == INT64_MIN && a.lo == 0u) {",
    "        return false;",
    "    }",
    "    if (a.lo == 0u) {",
    "        out->hi = -a.hi;",
    "        out->lo = 0u;",
    "    } else {",
    "        out->lo = (uint64_t)0u - a.lo;",
    "        out->hi = (a.hi == INT64_MIN) ? INT64_MAX : (-a.hi - 1);",
    "    }",
    "    return true;",
    "}",
    "",
    "/* Certified by `i64_mul_fits_i128` & `i64_mul_neg_fits_i128`: |a * b| <= 2^126 < 2^127. */",
    "static inline ZcFarkasGenI128 zc_farkas_gen_i128_mul_i64(int64_t a, int64_t b) {",
    "    if (a == 0 || b == 0) {",
    "        return zc_farkas_gen_i128_zero();",
    "    }",
    "    bool neg = (a < 0) != (b < 0);",
    "    uint64_t ua = (a < 0) ? ((uint64_t)0u - (uint64_t)a) : (uint64_t)a;",
    "    uint64_t ub = (b < 0) ? ((uint64_t)0u - (uint64_t)b) : (uint64_t)b;",
    "    uint64_t a0 = ua & 0xFFFFFFFFULL;",
    "    uint64_t a1 = ua >> 32u;",
    "    uint64_t b0 = ub & 0xFFFFFFFFULL;",
    "    uint64_t b1 = ub >> 32u;",
    "    uint64_t p00 = a0 * b0;",
    "    uint64_t p01 = a0 * b1;",
    "    uint64_t p10 = a1 * b0;",
    "    uint64_t p11 = a1 * b1;",
    "    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);",
    "    uint64_t uhi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);",
    "    uint64_t ulo = (p00 & 0xFFFFFFFFULL) | (mid << 32u);",
    "    ZcFarkasGenI128 mag;",
    "    mag.hi = (int64_t)uhi;",
    "    mag.lo = ulo;",
    "    if (!neg) {",
    "        return mag;",
    "    }",
    "    ZcFarkasGenI128 res;",
    "    (void)zc_farkas_gen_i128_neg(mag, &res);",
    "    return res;",
    "}",
    "",
    "/* =========================================================================",
    " * 2. Zero-Copy Polyhedron, Affine Expression & Certificate Views",
    " * ========================================================================= */",
    "",
    "typedef struct {",
    "    size_t         m; /* constraint count */",
    "    size_t         d; /* dimension */",
    "    const int64_t *A; /* row-major m * d matrix (NULL allowed iff m == 0 || d == 0) */",
    "    const int64_t *b; /* length m RHS vector (NULL allowed iff m == 0) */",
    "} ZcFarkasGenPoly;",
    "",
    "typedef struct {",
    "    const int64_t *c;  /* length d coefficient vector (NULL allowed iff d == 0) */",
    "    int64_t        c0; /* constant offset */",
    "} ZcFarkasGenAffine;",
    "",
    "typedef struct {",
    "    ZcFarkasGenAffine lo;",
    "    ZcFarkasGenAffine hi;",
    "} ZcFarkasGenRange;",
    "",
    "typedef struct {",
    "    const int64_t *p; /* length m non-negative multipliers (NULL allowed iff m == 0) */",
    "    int64_t        q; /* positive common denominator (q > 0) */",
    "} ZcFarkasGenCert;",
    "",
    "/* =========================================================================",
    " * 3. Internal Helpers (Exact Mirror of Lean `polyShapeOk`, `allNonnegB`, `colCombine`, `dotList`)",
    " * ========================================================================= */",
    "",
    "static inline ZcFarkasGenStatus zc_farkas_gen_check_poly_p(",
    "    const ZcFarkasGenPoly *poly,",
    "    const int64_t *p",
    ") {",
    "    if (poly == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (poly->m > 0u) {",
    "        if (poly->b == NULL || p == NULL) {",
    "            return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "        }",
    "        if (poly->d > 0u) {",
    "            if (poly->A == NULL) {",
    "                return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "            }",
    "            if (poly->d > SIZE_MAX / poly->m) {",
    "                return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "            }",
    "        }",
    "    }",
    "    for (size_t i = 0u; i < poly->m; ++i) {",
    "        if (p[i] < 0) {",
    "            return ZC_FARKAS_GEN_ERR_NEG_MULTIPLIER;",
    "        }",
    "    }",
    "    return ZC_FARKAS_GEN_OK;",
    "}",
    "",
    "static inline ZcFarkasGenStatus zc_farkas_gen_col_combine(",
    "    const ZcFarkasGenPoly *poly,",
    "    const int64_t *p,",
    "    size_t col,",
    "    ZcFarkasGenI128 *out_val",
    ") {",
    "    ZcFarkasGenI128 acc = zc_farkas_gen_i128_zero();",
    "    for (size_t i = 0u; i < poly->m; ++i) {",
    "        ZcFarkasGenI128 term = zc_farkas_gen_i128_mul_i64(p[i], poly->A[i * poly->d + col]);",
    "        if (!zc_farkas_gen_i128_add(acc, term, &acc)) {",
    "            return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "        }",
    "    }",
    "    *out_val = acc;",
    "    return ZC_FARKAS_GEN_OK;",
    "}",
    "",
    "static inline ZcFarkasGenStatus zc_farkas_gen_dot_pb(",
    "    const ZcFarkasGenPoly *poly,",
    "    const int64_t *p,",
    "    ZcFarkasGenI128 *out_pb",
    ") {",
    "    ZcFarkasGenI128 acc = zc_farkas_gen_i128_zero();",
    "    for (size_t i = 0u; i < poly->m; ++i) {",
    "        ZcFarkasGenI128 term = zc_farkas_gen_i128_mul_i64(p[i], poly->b[i]);",
    "        if (!zc_farkas_gen_i128_add(acc, term, &acc)) {",
    "            return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "        }",
    "    }",
    "    *out_pb = acc;",
    "    return ZC_FARKAS_GEN_OK;",
    "}",
    "",
    "/* =========================================================================",
    " * 4. Public Machine-Verified Farkas Certificate Verifiers",
    " * ========================================================================= */",
    "",
    "/* Exact mirror of `checkUpperSpec` (`checkUpperSpec_sound`): dot(c, x) + c0 <= U. */",
    "static inline ZcFarkasGenStatus zc_farkas_gen_verify_upper(",
    "    const ZcFarkasGenPoly *poly,",
    "    const ZcFarkasGenCert *cert,",
    "    const ZcFarkasGenAffine *expr,",
    "    int64_t U",
    ") {",
    "    if (poly == NULL || cert == NULL || expr == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (poly->d > 0u && expr->c == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (cert->q <= 0) {",
    "        return ZC_FARKAS_GEN_ERR_BAD_DENOM;",
    "    }",
    "    ZcFarkasGenStatus st = zc_farkas_gen_check_poly_p(poly, cert->p);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    for (size_t j = 0u; j < poly->d; ++j) {",
    "        ZcFarkasGenI128 lhs;",
    "        st = zc_farkas_gen_col_combine(poly, cert->p, j, &lhs);",
    "        if (st != ZC_FARKAS_GEN_OK) {",
    "            return st;",
    "        }",
    "        ZcFarkasGenI128 rhs = zc_farkas_gen_i128_mul_i64(cert->q, expr->c[j]);",
    "        if (!zc_farkas_gen_i128_eq(lhs, rhs)) {",
    "            return ZC_FARKAS_GEN_ERR_COMB_MISMATCH;",
    "        }",
    "    }",
    "    ZcFarkasGenI128 pb;",
    "    st = zc_farkas_gen_dot_pb(poly, cert->p, &pb);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    ZcFarkasGenI128 qc0 = zc_farkas_gen_i128_mul_i64(cert->q, expr->c0);",
    "    ZcFarkasGenI128 qU  = zc_farkas_gen_i128_mul_i64(cert->q, U);",
    "    ZcFarkasGenI128 diff;",
    "    if (!zc_farkas_gen_i128_sub(qc0, qU, &diff)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    ZcFarkasGenI128 sum;",
    "    if (!zc_farkas_gen_i128_add(pb, diff, &sum)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    if (zc_farkas_gen_i128_cmp(sum, zc_farkas_gen_i128_zero()) > 0) {",
    "        return ZC_FARKAS_GEN_ERR_RHS_VIOLATED;",
    "    }",
    "    return ZC_FARKAS_GEN_OK;",
    "}",
    "",
    "/* Exact mirror of `checkLowerSpec` (`checkLowerSpec_sound`): L <= dot(c, x) + c0. */",
    "static inline ZcFarkasGenStatus zc_farkas_gen_verify_lower(",
    "    const ZcFarkasGenPoly *poly,",
    "    const ZcFarkasGenCert *cert,",
    "    const ZcFarkasGenAffine *expr,",
    "    int64_t L",
    ") {",
    "    if (poly == NULL || cert == NULL || expr == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (poly->d > 0u && expr->c == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (cert->q <= 0) {",
    "        return ZC_FARKAS_GEN_ERR_BAD_DENOM;",
    "    }",
    "    ZcFarkasGenStatus st = zc_farkas_gen_check_poly_p(poly, cert->p);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    for (size_t j = 0u; j < poly->d; ++j) {",
    "        ZcFarkasGenI128 lhs;",
    "        st = zc_farkas_gen_col_combine(poly, cert->p, j, &lhs);",
    "        if (st != ZC_FARKAS_GEN_OK) {",
    "            return st;",
    "        }",
    "        ZcFarkasGenI128 qcj = zc_farkas_gen_i128_mul_i64(cert->q, expr->c[j]);",
    "        ZcFarkasGenI128 neg_qcj;",
    "        if (!zc_farkas_gen_i128_neg(qcj, &neg_qcj)) {",
    "            return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "        }",
    "        if (!zc_farkas_gen_i128_eq(lhs, neg_qcj)) {",
    "            return ZC_FARKAS_GEN_ERR_COMB_MISMATCH;",
    "        }",
    "    }",
    "    ZcFarkasGenI128 pb;",
    "    st = zc_farkas_gen_dot_pb(poly, cert->p, &pb);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    ZcFarkasGenI128 qc0 = zc_farkas_gen_i128_mul_i64(cert->q, expr->c0);",
    "    ZcFarkasGenI128 qL  = zc_farkas_gen_i128_mul_i64(cert->q, L);",
    "    ZcFarkasGenI128 diff;",
    "    if (!zc_farkas_gen_i128_sub(qL, qc0, &diff)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    ZcFarkasGenI128 sum;",
    "    if (!zc_farkas_gen_i128_add(pb, diff, &sum)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    if (zc_farkas_gen_i128_cmp(sum, zc_farkas_gen_i128_zero()) > 0) {",
    "        return ZC_FARKAS_GEN_ERR_RHS_VIOLATED;",
    "    }",
    "    return ZC_FARKAS_GEN_OK;",
    "}",
    "",
    "/* Exact mirror of `checkAffineShiftedSpec` (`checkAffineShiftedSpec_sound`):",
    " * e1(x) + delta <= e2(x). */",
    "static inline ZcFarkasGenStatus zc_farkas_gen_verify_affine_le_shifted(",
    "    const ZcFarkasGenPoly *poly,",
    "    const ZcFarkasGenCert *cert,",
    "    const ZcFarkasGenAffine *e1,",
    "    const ZcFarkasGenAffine *e2,",
    "    int64_t delta",
    ") {",
    "    if (poly == NULL || cert == NULL || e1 == NULL || e2 == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (poly->d > 0u && (e1->c == NULL || e2->c == NULL)) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (cert->q <= 0) {",
    "        return ZC_FARKAS_GEN_ERR_BAD_DENOM;",
    "    }",
    "    ZcFarkasGenStatus st = zc_farkas_gen_check_poly_p(poly, cert->p);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    for (size_t j = 0u; j < poly->d; ++j) {",
    "        ZcFarkasGenI128 lhs;",
    "        st = zc_farkas_gen_col_combine(poly, cert->p, j, &lhs);",
    "        if (st != ZC_FARKAS_GEN_OK) {",
    "            return st;",
    "        }",
    "        ZcFarkasGenI128 q1 = zc_farkas_gen_i128_mul_i64(cert->q, e1->c[j]);",
    "        ZcFarkasGenI128 q2 = zc_farkas_gen_i128_mul_i64(cert->q, e2->c[j]);",
    "        ZcFarkasGenI128 rhs;",
    "        if (!zc_farkas_gen_i128_sub(q1, q2, &rhs)) {",
    "            return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "        }",
    "        if (!zc_farkas_gen_i128_eq(lhs, rhs)) {",
    "            return ZC_FARKAS_GEN_ERR_COMB_MISMATCH;",
    "        }",
    "    }",
    "    ZcFarkasGenI128 pb;",
    "    st = zc_farkas_gen_dot_pb(poly, cert->p, &pb);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    ZcFarkasGenI128 qc1 = zc_farkas_gen_i128_mul_i64(cert->q, e1->c0);",
    "    ZcFarkasGenI128 qc2 = zc_farkas_gen_i128_mul_i64(cert->q, e2->c0);",
    "    ZcFarkasGenI128 qd  = zc_farkas_gen_i128_mul_i64(cert->q, delta);",
    "    ZcFarkasGenI128 diff;",
    "    if (!zc_farkas_gen_i128_sub(qc1, qc2, &diff)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    if (!zc_farkas_gen_i128_add(diff, qd, &diff)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    ZcFarkasGenI128 sum;",
    "    if (!zc_farkas_gen_i128_add(pb, diff, &sum)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    if (zc_farkas_gen_i128_cmp(sum, zc_farkas_gen_i128_zero()) > 0) {",
    "        return ZC_FARKAS_GEN_ERR_RHS_VIOLATED;",
    "    }",
    "    return ZC_FARKAS_GEN_OK;",
    "}",
    "",
    "/* Exact mirror of `checkBceConstSpec` (`checkBceConstSpec_sound`): 0 <= idx(x) < len. */",
    "static inline ZcFarkasGenStatus zc_farkas_gen_verify_bce_const(",
    "    const ZcFarkasGenPoly *poly,",
    "    const ZcFarkasGenCert *cert_lo,",
    "    const ZcFarkasGenCert *cert_hi,",
    "    const ZcFarkasGenAffine *idx,",
    "    int64_t len",
    ") {",
    "    if (poly == NULL || cert_lo == NULL || cert_hi == NULL || idx == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    ZcFarkasGenStatus st = zc_farkas_gen_verify_lower(poly, cert_lo, idx, 0);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    /* Verify idx(x) + 1 <= len in 128-bit without risking int64_t overflow on idx->c0 + 1 or len - 1. */",
    "    if (poly->d > 0u && idx->c == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (cert_hi->q <= 0) {",
    "        return ZC_FARKAS_GEN_ERR_BAD_DENOM;",
    "    }",
    "    st = zc_farkas_gen_check_poly_p(poly, cert_hi->p);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    for (size_t j = 0u; j < poly->d; ++j) {",
    "        ZcFarkasGenI128 lhs;",
    "        st = zc_farkas_gen_col_combine(poly, cert_hi->p, j, &lhs);",
    "        if (st != ZC_FARKAS_GEN_OK) {",
    "            return st;",
    "        }",
    "        ZcFarkasGenI128 rhs = zc_farkas_gen_i128_mul_i64(cert_hi->q, idx->c[j]);",
    "        if (!zc_farkas_gen_i128_eq(lhs, rhs)) {",
    "            return ZC_FARKAS_GEN_ERR_COMB_MISMATCH;",
    "        }",
    "    }",
    "    ZcFarkasGenI128 pb;",
    "    st = zc_farkas_gen_dot_pb(poly, cert_hi->p, &pb);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    ZcFarkasGenI128 qc0  = zc_farkas_gen_i128_mul_i64(cert_hi->q, idx->c0);",
    "    ZcFarkasGenI128 qlen = zc_farkas_gen_i128_mul_i64(cert_hi->q, len);",
    "    ZcFarkasGenI128 q1   = zc_farkas_gen_i128_mul_i64(cert_hi->q, 1);",
    "    ZcFarkasGenI128 diff;",
    "    if (!zc_farkas_gen_i128_sub(qc0, qlen, &diff)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    if (!zc_farkas_gen_i128_add(diff, q1, &diff)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    ZcFarkasGenI128 sum;",
    "    if (!zc_farkas_gen_i128_add(pb, diff, &sum)) {",
    "        return ZC_FARKAS_GEN_ERR_OVERFLOW;",
    "    }",
    "    if (zc_farkas_gen_i128_cmp(sum, zc_farkas_gen_i128_zero()) > 0) {",
    "        return ZC_FARKAS_GEN_ERR_RHS_VIOLATED;",
    "    }",
    "    return ZC_FARKAS_GEN_OK;",
    "}",
    "",
    "/* Exact mirror of `checkBceSpec` (`checkBceSpec_sound`): 0 <= idx(x) < len_expr(x). */",
    "static inline ZcFarkasGenStatus zc_farkas_gen_verify_bce(",
    "    const ZcFarkasGenPoly *poly,",
    "    const ZcFarkasGenCert *cert_lo,",
    "    const ZcFarkasGenCert *cert_hi,",
    "    const ZcFarkasGenAffine *idx,",
    "    const ZcFarkasGenAffine *len_expr",
    ") {",
    "    if (poly == NULL || cert_lo == NULL || cert_hi == NULL || idx == NULL || len_expr == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    ZcFarkasGenStatus st = zc_farkas_gen_verify_lower(poly, cert_lo, idx, 0);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    return zc_farkas_gen_verify_affine_le_shifted(poly, cert_hi, idx, len_expr, 1);",
    "}",
    "",
    "/* Exact mirror of `checkDisjointSpec` (`checkDisjointSpec_sound`): [r1.lo, r1.hi) disjoint [r2.lo, r2.hi). */",
    "static inline ZcFarkasGenStatus zc_farkas_gen_verify_disjoint(",
    "    const ZcFarkasGenPoly *poly,",
    "    const ZcFarkasGenCert *cert,",
    "    const ZcFarkasGenRange *r1,",
    "    const ZcFarkasGenRange *r2,",
    "    bool r1_before_r2",
    ") {",
    "    if (poly == NULL || cert == NULL || r1 == NULL || r2 == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (poly->d > 0u &&",
    "        (r1->lo.c == NULL || r1->hi.c == NULL || r2->lo.c == NULL || r2->hi.c == NULL)) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    if (r1_before_r2) {",
    "        return zc_farkas_gen_verify_affine_le_shifted(poly, cert, &r1->hi, &r2->lo, 0);",
    "    } else {",
    "        return zc_farkas_gen_verify_affine_le_shifted(poly, cert, &r2->hi, &r1->lo, 0);",
    "    }",
    "}",
    "",
    "/* Exact mirror of `checkStencil2DSpec` (`checkStencil2DSpec_sound`):",
    " * 0 <= row(x) < H(x) and 0 <= col(x) < W(x) => 0 <= row*W + col < H*W. */",
    "static inline ZcFarkasGenStatus zc_farkas_gen_verify_2d_stencil(",
    "    const ZcFarkasGenPoly *poly,",
    "    const ZcFarkasGenCert *row_lo,",
    "    const ZcFarkasGenCert *row_hi,",
    "    const ZcFarkasGenCert *col_lo,",
    "    const ZcFarkasGenCert *col_hi,",
    "    const ZcFarkasGenAffine *row_expr,",
    "    const ZcFarkasGenAffine *col_expr,",
    "    const ZcFarkasGenAffine *h_expr,",
    "    const ZcFarkasGenAffine *w_expr",
    ") {",
    "    if (poly == NULL || row_lo == NULL || row_hi == NULL || col_lo == NULL || col_hi == NULL ||",
    "        row_expr == NULL || col_expr == NULL || h_expr == NULL || w_expr == NULL) {",
    "        return ZC_FARKAS_GEN_ERR_INVALID_ARG;",
    "    }",
    "    ZcFarkasGenStatus st = zc_farkas_gen_verify_bce(poly, row_lo, row_hi, row_expr, h_expr);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    return zc_farkas_gen_verify_bce(poly, col_lo, col_hi, col_expr, w_expr);",
    "}",
    "",
    "/* Exact mirror of `checkInfeasibleSpec` (`checkInfeasibleSpec_sound`): A x <= b infeasible. */",
    "static inline ZcFarkasGenStatus zc_farkas_gen_verify_infeasible(",
    "    const ZcFarkasGenPoly *poly,",
    "    const int64_t *p",
    ") {",
    "    ZcFarkasGenStatus st = zc_farkas_gen_check_poly_p(poly, p);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    ZcFarkasGenI128 zero = zc_farkas_gen_i128_zero();",
    "    for (size_t j = 0u; j < poly->d; ++j) {",
    "        ZcFarkasGenI128 col_sum;",
    "        st = zc_farkas_gen_col_combine(poly, p, j, &col_sum);",
    "        if (st != ZC_FARKAS_GEN_OK) {",
    "            return st;",
    "        }",
    "        if (!zc_farkas_gen_i128_eq(col_sum, zero)) {",
    "            return ZC_FARKAS_GEN_ERR_COMB_MISMATCH;",
    "        }",
    "    }",
    "    ZcFarkasGenI128 pb;",
    "    st = zc_farkas_gen_dot_pb(poly, p, &pb);",
    "    if (st != ZC_FARKAS_GEN_OK) {",
    "        return st;",
    "    }",
    "    if (zc_farkas_gen_i128_cmp(pb, zero) >= 0) {",
    "        return ZC_FARKAS_GEN_ERR_RHS_VIOLATED;",
    "    }",
    "    return ZC_FARKAS_GEN_OK;",
    "}",
    "",
    "#ifdef __cplusplus",
    "}",
    "#endif",
    "",
    "#endif /* ZCVID_FARKAS_CERT_GEN_H */",
    ""
  ]

-- ============================================================================
-- 7. Axiom Audit (Strictly Standard Lean Core Axioms Only, Zero `sorryAx`)
-- ============================================================================

#print axioms checkUpperSpec_sound
#print axioms checkLowerSpec_sound
#print axioms checkAffineShiftedSpec_sound
#print axioms checkBceConstSpec_sound
#print axioms checkBceSpec_sound
#print axioms checkDisjointSpec_sound
#print axioms checkStencil2DSpec_sound
#print axioms checkInfeasibleSpec_sound
#print axioms i64_mul_fits_i128
#print axioms i64_mul_neg_fits_i128

end ZcvidFarkasCertGen

-- ============================================================================
-- 8. CLI Entry Point for Reproducible C11 Header Emission (LF-Normalized)
-- ============================================================================

private def normalizeLF (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c != '\r'))

def main (args : List String) : IO UInt32 := do
  let generated := normalizeLF ZcvidFarkasCertGen.emitFarkasCertGenHeader
  match args with
  | ["--out", path] =>
      IO.FS.writeFile path generated
      return 0
  | ["--check", path] =>
      let existing ← IO.FS.readFile path
      if existing == generated then
        return 0
      else
        IO.eprintln s!"Mismatch between emitted header and {path}"
        return 1
  | [] =>
      IO.print generated
      return 0
  | _ =>
      IO.eprintln "Usage: lean --run lean4/ZcvidFarkasCertGen.lean [--out <path> | --check <path>]"
      return 2
