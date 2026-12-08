/-!
# Brique 2 — Static Stack High-Water-Mark Bounds via Polynomial AARA, Sized Types & Farkas Certificates
# Machine-Checked Soundness, Non-Monotone Stack Reuse, LP Duality & Brique 1 OOM-Freedom Bridge
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formalizes the compile-time static stack reservation calculus missing on top of
Brique 1 (`ZcvidRegionDpsTypes.lean` — LIFO regions + QTT + DPS cursors) and
heapless packed structures (`#1/#2/#10`):

1. **General Cleared-Denominator Rational LP, Farkas Lemma & Verified Checkers:**
   - Arbitrary-dimension `(m, k)` finite-sum algebra over `Int` (`sumFin_swap`).
   - `farkas_infeasibility_sound`: exact Farkas witness `y ≥ 0, y^T A ≤ 0, y^T b > 0`
     implies NO rational primal solution `(D > 0, x ≥ 0, A x ≥ D b)` exists.
   - `lp_weak_duality` & `lp_strong_duality_optimality`: zero duality gap
     `D_p (y^T b) = D_d (c^T x)` proves exact global optimality of an AARA bound.
   - `lp_strict_suboptimal_farkas`: any budget strictly below the dual optimum
     admits an explicit Farkas infeasibility witness.
   - Computable decidable checkers `checkPrimalCert`, `checkFarkasCert`,
     `checkDualOptCert` with machine-checked soundness theorems.

2. **Non-Monotone Stack High-Water-Mark Resource Monoid `(hwm, net)` & Brique 1 Bridge:**
   - `ResTrace := (hwm, net)` with associative sequential composition
     `(h₁, n₁) ⊕ (h₂, n₂) = (max h₁ (n₁ + h₂), n₁ + n₂)` and scoped LIFO frame
     reclamation `scoped k body = (push k ⊕ body) ⊕ pop k`.
   - `resTrace_scoped_seq_reuses_stack`: sequential `scoped` frames take `max(k₁, k₂)`,
     not `k₁ + k₂` (true non-monotone stack reuse).
   - `AmortizedOk` soundness closure under `empty`, `dpsEmit`, `scoped`, `seq`,
     `branch`, and `weaken`.
   - `brique1_oom_free_of_aara_bound`: pre-reserving `cap ≥ ⌈Φ(x)/D⌉` bytes in a
     Brique 1 caller frame statically eliminates `EvalRes.oom`.

3. **Polynomial Potential Algebra in the Binomial Basis `C(n, k)` & Bivariate Graph Potentials:**
   - Exact binomial coefficients `choose n k`, Pascal identity, monotonicity,
     exact closed forms for `k = 1, 2, 3`, and Vandermonde identities.
   - Arbitrary-degree univariate potential `phiPoly p n = ∑_{k=0}^{d-1} p_k C(n, k+1)`
     with linear Pascal shift operator `shiftPoly`:
     `phiPoly_succ_exact`: `phiPoly p (n + 1) = p 0 + phiPoly (shiftPoly p) n`
     for ALL degrees `d ≥ 1`.
   - Degree-2 binary tree decomposition `phiDeg2_tree_node_exact` with exact
     nonnegative cross-term `p₂ · (l · r)`.
   - Bivariate graph potential `phiGraph q0 pV pV2 pE pVE V E` with exact vertex/edge
     shifts and size-subtyping monotonicity (`V' ≤ V ∧ E' ≤ E`).

4. **Sized Types, Subtyping & Static Call-Stack Depth Bounds:**
   - `SizedTy` (`sUnit`, `sList`, `sTree`, `sGraph`, `sCursor`) + reflexive/transitive
     subtyping `SizedSub` + dynamic filter size preservation (`sized_filter_preserves_bound`).
   - `log2Floor` and balanced binary tree split `buildBalancedSize`: proves exact
     node count `n` and logarithmic call-stack depth `≤ log2Floor n + 1`.
   - Exact binary tree stack high-water-mark theorem (`tree_rec_hwm_and_net_bound`):
     `hwm(t) ≤ frame · height(t) + nodeBytes · size(t)` and `net(t) = nodeBytes · size(t)`
     (exploiting left-subtree call-frame reclamation before right-subtree recursion).

5. **Core AARA + Sized-Type Calculus (`AaraCmd`) & End-to-End Resource Soundness:**
   - Big-step operational resource evaluator `evalCmd` parameterized by an arbitrary
     unknown dynamic branch oracle `oracle : Nat → Nat → Bool` and input size `n`.
   - Declarative AARA typing judgement `AaraTyped D q p cmd q' p'` with non-monotone
     potential reclamation across `scopedFrame` and nested `foldList` loops.
   - End-to-end **`aara_soundness`** theorem proving `D · hwm ≤ q + Φ_p(n)` and
     `D · net + q' + Φ_{p'}(n) ≤ q + Φ_p(n)` for ALL `n` and ALL dynamic oracles.

6. **Concrete Certified Programs, Optimality & Farkas Infeasibility Witnesses:**
   - `filterListCmd` (`List^n → List^n`): certified linear bound `32 + 16 n` +
     machine-checked dual LP optimality certificate + Farkas proof that `32 + 15 n`
     is infeasible.
   - `seqScopedReuseCmd`: sequential `128B` + `192B` scoped frames certified at
     `192B < 320B` (impossible under monotone heap AARA).
   - `allPairsCmd` (nested `foldList 16 (foldList 8 (dpsEmit 8))`):
     - exact degree-2 certified bound `16 n + 8 C(n, 2)` (bit-exact!),
     - machine-checked **Farkas infeasibility proof** (`allPairs_degree1_farkas_infeasible`)
       showing NO linear (`degree ≤ 1`) rational potential can bound `allPairsCmd`,
     - machine-checked **LP dual optimality proof** (`allPairs_degree2_lp_optimal`).
   - `filterGraph` (`Graph^{V,E} → Graph^{V,E}`): certified bivariate bound
     `64 + 16 V + 8 E` with exact dual LP optimality certificate + sequential pass
     scratch reuse (`max(48, 32) = 48 < 80`).
   - `buildBalancedTree` (`Tree^{N, H}`): exact `hwm ≤ 24 · (log2Floor N + 1) + 16 · N`
     (e.g. `N = 511 ⇒ hwm ≤ 8392 B` vs naive `20440 B`).
-/

namespace ZcvidAaraSizedStack

-- ============================================================================
-- SECTION 1: Finite Sums over `Fin n`, Exact Rational LP & Farkas Lemma
-- ============================================================================

/-- Finite sum over `Fin n` in pure Lean 4 Core. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Computable universal quantifier over `Fin n`. -/
def allFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allFin (fun i : Fin n => f i.castSucc) && f ⟨n, Nat.lt_succ_self n⟩

private theorem allFin_iff {n : Nat} (f : Fin n → Bool) :
    allFin f = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ m ih =>
    constructor
    · intro h i
      simp only [allFin, Bool.and_eq_true] at h
      by_cases hi : i.val < m
      · have hcast : i = (⟨i.val, hi⟩ : Fin m).castSucc := by
          apply Fin.ext; rfl
        rw [hcast]
        exact (ih (fun j : Fin m => f j.castSucc)).mp h.1 ⟨i.val, hi⟩
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext
          change i.val = m
          have := i.isLt; omega
        rw [heq]; exact h.2
    · intro h
      simp only [allFin, Bool.and_eq_true]
      exact ⟨(ih (fun j : Fin m => f j.castSucc)).mpr (fun j => h j.castSucc),
             h ⟨m, Nat.lt_succ_self m⟩⟩

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem sumFin_nonpos {n : Nat} (f : Fin n → Int) (h : ∀ i, f i ≤ 0) :
    sumFin f ≤ 0 := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem sumFin_le_sumFin {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem sumFin_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h ⟨m, Nat.lt_succ_self m⟩]

/-- Double-sum interchange `∑_i ∑_j f i j = ∑_j ∑_i f i j` (core of Farkas & LP duality). -/
theorem sumFin_swap {m k : Nat} (f : Fin m → Fin k → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero
  | succ m' ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

/-- Cleared-denominator rational primal feasibility for `A x ≥ b, x ≥ 0` (`x_rat = x / D`, `D > 0`). -/
def PrimalFeasible {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int)
    (D : Int) (x : Fin k → Int) : Prop :=
  0 < D ∧ (∀ j, 0 ≤ x j) ∧ (∀ i, D * b i ≤ sumFin (fun j => A i j * x j))

/-- Exact Farkas infeasibility witness for `A x ≥ b, x ≥ 0`:
    `y ≥ 0`, `y^T A ≤ 0`, `y^T b > 0`. -/
def FarkasWitness {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int)
    (y : Fin m → Int) : Prop :=
  (∀ i, 0 ≤ y i) ∧
  (∀ j, sumFin (fun i => y i * A i j) ≤ 0) ∧
  0 < sumFin (fun i => y i * b i)

/-- Cleared-denominator dual feasibility for `max y^T b` s.t. `y^T A ≤ c, y ≥ 0` (`y_rat = y / Dd`). -/
def DualFeasible {m k : Nat} (A : Fin m → Fin k → Int) (c : Fin k → Int)
    (Dd : Int) (y : Fin m → Int) : Prop :=
  0 < Dd ∧ (∀ i, 0 ≤ y i) ∧ (∀ j, sumFin (fun i => y i * A i j) ≤ Dd * c j)

/-- Exact global optimality of cleared-denominator primal solution `(Dp, x)` for
    `min c^T x` subject to `A x ≥ b, x ≥ 0`. -/
def IsOptimal {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int) (c : Fin k → Int)
    (Dp : Int) (x : Fin k → Int) : Prop :=
  PrimalFeasible A b Dp x ∧
  ∀ (D' : Int) (x' : Fin k → Int), PrimalFeasible A b D' x' →
    D' * sumFin (fun j => c j * x j) ≤ Dp * sumFin (fun j => c j * x' j)

private theorem bilinear_swap {m k : Nat} (A : Fin m → Fin k → Int)
    (y : Fin m → Int) (x : Fin k → Int) :
    sumFin (fun i => y i * sumFin (fun j => A i j * x j)) =
    sumFin (fun j => sumFin (fun i => y i * A i j) * x j) := by
  have h1 : sumFin (fun i => y i * sumFin (fun j => A i j * x j)) =
            sumFin (fun i => sumFin (fun j => y i * (A i j * x j))) := by
    apply sumFin_congr; intro i; rw [← sumFin_mul_left]
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro j
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro i
  exact (Int.mul_assoc (y i) (A i j) (x j)).symm

/-- **Theorem 1.1 (General Machine-Checked Farkas Infeasibility Soundness):**
    If `y` is a Farkas witness (`y ≥ 0`, `y^T A ≤ 0`, `y^T b > 0`), then the
    rational linear inequality system `A x ≥ b, x ≥ 0` has NO solution over `ℚ`. -/
theorem farkas_infeasibility_sound {m k : Nat}
    (A : Fin m → Fin k → Int) (b : Fin m → Int) (y : Fin m → Int)
    (hF : FarkasWitness A b y) :
    ¬ ∃ (D : Int) (x : Fin k → Int), PrimalFeasible A b D x := by
  rcases hF with ⟨hy_nn, hyA_np, hyb_pos⟩
  rintro ⟨D, x, hD_pos, hx_nn, hAx⟩
  have hL : D * sumFin (fun i => y i * b i) ≤
            sumFin (fun i => y i * sumFin (fun j => A i j * x j)) := by
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin
    intro i
    have hmul : y i * (D * b i) ≤ y i * sumFin (fun j => A i j * x j) :=
      Int.mul_le_mul_of_nonneg_left (hAx i) (hy_nn i)
    have hcomm : D * (y i * b i) = y i * (D * b i) := by
      rw [← Int.mul_assoc, Int.mul_comm D (y i), Int.mul_assoc]
    omega
  rw [bilinear_swap] at hL
  have hR : sumFin (fun j => sumFin (fun i => y i * A i j) * x j) ≤ 0 := by
    apply sumFin_nonpos
    intro j
    have hmul : sumFin (fun i => y i * A i j) * x j ≤ 0 * x j :=
      Int.mul_le_mul_of_nonneg_right (hyA_np j) (hx_nn j)
    simpa using hmul
  have hpos : 0 < D * sumFin (fun i => y i * b i) := Int.mul_pos hD_pos hyb_pos
  omega

/-- **Theorem 1.2 (General LP Weak Duality over `ℚ`):**
    For any primal feasible `(Dp, x)` and dual feasible `(Dd, y)`,
    `(y^T b) / Dd ≤ (c^T x) / Dp`, cleared as `Dp · (y^T b) ≤ Dd · (c^T x)`. -/
theorem lp_weak_duality {m k : Nat}
    (A : Fin m → Fin k → Int) (b : Fin m → Int) (c : Fin k → Int)
    (Dp : Int) (x : Fin k → Int) (Dd : Int) (y : Fin m → Int)
    (hP : PrimalFeasible A b Dp x) (hD : DualFeasible A c Dd y) :
    Dp * sumFin (fun i => y i * b i) ≤ Dd * sumFin (fun j => c j * x j) := by
  rcases hP with ⟨_hDp, hx_nn, hAx⟩
  rcases hD with ⟨_hDd, hy_nn, hyA⟩
  have h1 : Dp * sumFin (fun i => y i * b i) ≤
            sumFin (fun i => y i * sumFin (fun j => A i j * x j)) := by
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin
    intro i
    have hmul := Int.mul_le_mul_of_nonneg_left (hAx i) (hy_nn i)
    have hcomm : Dp * (y i * b i) = y i * (Dp * b i) := by
      rw [← Int.mul_assoc, Int.mul_comm Dp (y i), Int.mul_assoc]
    omega
  rw [bilinear_swap] at h1
  have h2 : sumFin (fun j => sumFin (fun i => y i * A i j) * x j) ≤
            Dd * sumFin (fun j => c j * x j) := by
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin
    intro j
    have hmul := Int.mul_le_mul_of_nonneg_right (hyA j) (hx_nn j)
    have hassoc : Dd * c j * x j = Dd * (c j * x j) := Int.mul_assoc Dd (c j) (x j)
    omega
  omega

/-- **Theorem 1.3 (LP Strong-Duality Optimality Certificate):**
    If `(Dp, x)` is primal feasible, `(Dd, y)` is dual feasible, and their
    objectives match (`Dp · (y^T b) = Dd · (c^T x)`), then `(Dp, x)` is
    globally optimal among ALL rational feasible solutions! -/
theorem lp_strong_duality_optimality {m k : Nat}
    (A : Fin m → Fin k → Int) (b : Fin m → Int) (c : Fin k → Int)
    (Dp : Int) (x : Fin k → Int) (Dd : Int) (y : Fin m → Int)
    (hP : PrimalFeasible A b Dp x) (hD : DualFeasible A c Dd y)
    (hEq : Dp * sumFin (fun i => y i * b i) = Dd * sumFin (fun j => c j * x j)) :
    IsOptimal A b c Dp x := by
  refine ⟨hP, ?_⟩
  intro D' x' hP'
  have hW := lp_weak_duality A b c D' x' Dd y hP' hD
  have hDd_pos : 0 < Dd := hD.1
  -- Multiply `hW : D' * yb ≤ Dd * cx'` by `Dp > 0` and rewrite `Dp * yb = Dd * cx`:
  have hDp_pos : 0 < Dp := hP.1
  have hmul : Dp * (D' * sumFin (fun i => y i * b i)) ≤
              Dp * (Dd * sumFin (fun j => c j * x' j)) :=
    Int.mul_le_mul_of_nonneg_left hW (by omega)
  have hL : Dp * (D' * sumFin (fun i => y i * b i)) =
            Dd * (D' * sumFin (fun j => c j * x j)) := by
    calc Dp * (D' * sumFin (fun i => y i * b i))
        = D' * (Dp * sumFin (fun i => y i * b i)) := by
            rw [← Int.mul_assoc, Int.mul_comm Dp D', Int.mul_assoc]
      _ = D' * (Dd * sumFin (fun j => c j * x j)) := by rw [hEq]
      _ = Dd * (D' * sumFin (fun j => c j * x j)) := by
            rw [← Int.mul_assoc, Int.mul_comm D' Dd, Int.mul_assoc]
  have hR : Dp * (Dd * sumFin (fun j => c j * x' j)) =
            Dd * (Dp * sumFin (fun j => c j * x' j)) := by
    rw [← Int.mul_assoc, Int.mul_comm Dp Dd, Int.mul_assoc]
  rw [hL, hR] at hmul
  by_cases hgt : D' * sumFin (fun j => c j * x j) ≤ Dp * sumFin (fun j => c j * x' j)
  · exact hgt
  · have hlt : Dp * sumFin (fun j => c j * x' j) < D' * sumFin (fun j => c j * x j) := by omega
    have hdiff : 0 < D' * sumFin (fun j => c j * x j) - Dp * sumFin (fun j => c j * x' j) := by omega
    have hprod : 0 < Dd * (D' * sumFin (fun j => c j * x j) - Dp * sumFin (fun j => c j * x' j)) :=
      Int.mul_pos hDd_pos hdiff
    rw [Int.mul_sub] at hprod
    omega

/-- **Theorem 1.4 (Strict Sub-Optimal Budget Impossibility):**
    Given a dual feasible certificate `(Dd, y)`, NO primal feasible `(D, x)`
    can achieve objective strictly smaller than `y^T b / Dd`. -/
theorem lp_no_strictly_better_bound {m k : Nat}
    (A : Fin m → Fin k → Int) (b : Fin m → Int) (c : Fin k → Int)
    (Dd : Int) (y : Fin m → Int) (hD : DualFeasible A c Dd y)
    (Bnum Bden : Int) (hBden : 0 < Bden)
    (hStrict : Dd * Bnum < Bden * sumFin (fun i => y i * b i)) :
    ¬ ∃ (D : Int) (x : Fin k → Int),
      PrimalFeasible A b D x ∧ Bden * sumFin (fun j => c j * x j) ≤ D * Bnum := by
  rintro ⟨D, x, hP, hB⟩
  have hW := lp_weak_duality A b c D x Dd y hP hD
  have hD_pos : 0 < D := hP.1
  have hDd_pos : 0 < Dd := hD.1
  -- `Bden * (D * yb) ≤ Bden * (Dd * cx) = Dd * (Bden * cx) ≤ Dd * (D * Bnum) = D * (Dd * Bnum)`
  have h1 : Bden * (D * sumFin (fun i => y i * b i)) ≤
            Bden * (Dd * sumFin (fun j => c j * x j)) :=
    Int.mul_le_mul_of_nonneg_left hW (by omega)
  have h2 : Dd * (Bden * sumFin (fun j => c j * x j)) ≤ Dd * (D * Bnum) :=
    Int.mul_le_mul_of_nonneg_left hB (by omega)
  have h3 : Bden * (Dd * sumFin (fun j => c j * x j)) =
            Dd * (Bden * sumFin (fun j => c j * x j)) := by
    rw [← Int.mul_assoc, Int.mul_comm Bden Dd, Int.mul_assoc]
  have h4 : Bden * (D * sumFin (fun i => y i * b i)) =
            D * (Bden * sumFin (fun i => y i * b i)) := by
    rw [← Int.mul_assoc, Int.mul_comm Bden D, Int.mul_assoc]
  have h5 : Dd * (D * Bnum) = D * (Dd * Bnum) := by
    rw [← Int.mul_assoc, Int.mul_comm Dd D, Int.mul_assoc]
  have h6 : D * (Bden * sumFin (fun i => y i * b i)) ≤ D * (Dd * Bnum) := by omega
  have hdiff : 0 < Bden * sumFin (fun i => y i * b i) - Dd * Bnum := by omega
  have hpos : 0 < D * (Bden * sumFin (fun i => y i * b i) - Dd * Bnum) :=
    Int.mul_pos hD_pos hdiff
  rw [Int.mul_sub] at hpos
  omega

/-- Computable primal feasibility checker. -/
def checkPrimalCert {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int)
    (D : Int) (x : Fin k → Int) : Bool :=
  decide (0 < D) &&
  allFin (fun j => decide (0 ≤ x j)) &&
  allFin (fun i => decide (D * b i ≤ sumFin (fun j => A i j * x j)))

/-- Computable Farkas infeasibility checker. -/
def checkFarkasCert {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int)
    (y : Fin m → Int) : Bool :=
  allFin (fun i => decide (0 ≤ y i)) &&
  allFin (fun j => decide (sumFin (fun i => y i * A i j) ≤ 0)) &&
  decide (0 < sumFin (fun i => y i * b i))

/-- Computable primal-dual optimality checker. -/
def checkDualOptCert {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int)
    (c : Fin k → Int) (Dp : Int) (x : Fin k → Int) (Dd : Int) (y : Fin m → Int) : Bool :=
  checkPrimalCert A b Dp x &&
  decide (0 < Dd) &&
  allFin (fun i => decide (0 ≤ y i)) &&
  allFin (fun j => decide (sumFin (fun i => y i * A i j) ≤ Dd * c j)) &&
  decide (Dp * sumFin (fun i => y i * b i) = Dd * sumFin (fun j => c j * x j))

theorem checkPrimalCert_sound {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int)
    (D : Int) (x : Fin k → Int) (h : checkPrimalCert A b D x = true) :
    PrimalFeasible A b D x := by
  simp only [checkPrimalCert, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem checkFarkasCert_sound {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int)
    (y : Fin m → Int) (h : checkFarkasCert A b y = true) :
    ¬ ∃ (D : Int) (x : Fin k → Int), PrimalFeasible A b D x := by
  simp only [checkFarkasCert, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
  exact farkas_infeasibility_sound A b y ⟨h.1.1, h.1.2, h.2⟩

theorem checkDualOptCert_sound {m k : Nat} (A : Fin m → Fin k → Int) (b : Fin m → Int)
    (c : Fin k → Int) (Dp : Int) (x : Fin k → Int) (Dd : Int) (y : Fin m → Int)
    (h : checkDualOptCert A b c Dp x Dd y = true) :
    IsOptimal A b c Dp x := by
  simp only [checkDualOptCert, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
  have hP := checkPrimalCert_sound A b Dp x h.1.1.1.1
  have hD : DualFeasible A c Dd y := ⟨h.1.1.1.2, h.1.1.2, h.1.2⟩
  exact lp_strong_duality_optimality A b c Dp x Dd y hP hD h.2

-- ============================================================================
-- SECTION 2: Non-Monotone Stack High-Water-Mark Monoid `(hwm, net)` & Brique 1 Bridge
-- ============================================================================

/-- Exact non-monotone stack resource trace:
    - `hwm` = peak (high-water-mark) stack bytes simultaneously live during execution;
    - `net` = net bytes retained after return (e.g. caller-frame DPS output, or `< 0` on pop). -/
structure ResTrace where
  hwm : Int
  net : Int
  deriving DecidableEq, Repr

/-- Well-formedness of a resource trace (`0 ≤ hwm` and `net ≤ hwm`). -/
def ResTrace.wf (t : ResTrace) : Prop :=
  0 ≤ t.hwm ∧ t.net ≤ t.hwm

def ResTrace.empty : ResTrace := ⟨0, 0⟩

/-- Push `k` bytes onto stack / emit `k` bytes into caller DPS frame. -/
def ResTrace.alloc (k : Nat) : ResTrace := ⟨(k : Int), (k : Int)⟩

/-- Pop `k` bytes from stack (reclaiming memory). -/
def ResTrace.free (k : Nat) : ResTrace := ⟨0, -(k : Int)⟩

/-- Associative sequential composition in the high-water-mark monoid. -/
def ResTrace.seq (t₁ t₂ : ResTrace) : ResTrace :=
  ⟨max t₁.hwm (t₁.net + t₂.hwm), t₁.net + t₂.net⟩

/-- Scoped LIFO stack frame: push `k` scratch bytes, execute `body`, pop `k` bytes. -/
def ResTrace.scoped (k : Nat) (body : ResTrace) : ResTrace :=
  ⟨(k : Int) + body.hwm, body.net⟩

theorem resTrace_empty_wf : ResTrace.empty.wf := by
  exact ⟨by decide, by decide⟩

theorem resTrace_alloc_wf (k : Nat) : (ResTrace.alloc k).wf := by
  simp only [ResTrace.wf, ResTrace.alloc]; omega

theorem resTrace_free_wf (k : Nat) : (ResTrace.free k).wf := by
  simp only [ResTrace.wf, ResTrace.free]; omega

theorem resTrace_seq_wf (t₁ t₂ : ResTrace) (h₁ : t₁.wf) (h₂ : t₂.wf) :
    (t₁.seq t₂).wf := by
  rcases h₁ with ⟨h1a, h1b⟩
  rcases h₂ with ⟨h2a, h2b⟩
  simp only [ResTrace.wf, ResTrace.seq]
  omega

theorem resTrace_scoped_wf (k : Nat) (b : ResTrace) (hb : b.wf) :
    (ResTrace.scoped k b).wf := by
  rcases hb with ⟨hba, hbb⟩
  simp only [ResTrace.wf, ResTrace.scoped]
  omega

/-- Exact algebraic equivalence: `scoped k b = (alloc k ⊕ b) ⊕ free k`. -/
theorem resTrace_scoped_eq_alloc_body_free (k : Nat) (b : ResTrace) (hb : b.wf) :
    ((ResTrace.alloc k).seq b).seq (ResTrace.free k) = ResTrace.scoped k b := by
  cases b with
  | mk h n =>
    rcases hb with ⟨hba, hbb⟩
    dsimp only at hba hbb
    simp only [ResTrace.alloc, ResTrace.free, ResTrace.seq, ResTrace.scoped]
    congr 1 <;> omega

theorem resTrace_seq_assoc (t₁ t₂ t₃ : ResTrace) :
    (t₁.seq t₂).seq t₃ = t₁.seq (t₂.seq t₃) := by
  cases t₁; cases t₂; cases t₃
  simp only [ResTrace.seq]
  congr 1 <;> omega

theorem resTrace_seq_empty_left (t : ResTrace) (ht : t.wf) :
    ResTrace.empty.seq t = t := by
  cases t
  rcases ht with ⟨ha, _⟩
  dsimp only at ha
  simp only [ResTrace.empty, ResTrace.seq]
  congr 1 <;> omega

theorem resTrace_seq_empty_right (t : ResTrace) (ht : t.wf) :
    t.seq ResTrace.empty = t := by
  cases t
  rcases ht with ⟨_, hb⟩
  dsimp only at hb
  simp only [ResTrace.empty, ResTrace.seq]
  congr 1 <;> omega

/-- **Theorem 2.1 (Non-Monotone Stack Reclamation Witness):**
    Two sequential scoped scratch frames of sizes `k₁` and `k₂` have peak
    `max(k₁, k₂)` and net `0` (NOT `k₁ + k₂`). -/
theorem resTrace_scoped_seq_reuses_stack (k₁ k₂ : Nat) :
    (ResTrace.scoped k₁ ResTrace.empty).seq (ResTrace.scoped k₂ ResTrace.empty) =
    ⟨max (k₁ : Int) (k₂ : Int), 0⟩ := by
  simp only [ResTrace.scoped, ResTrace.empty, ResTrace.seq, Int.add_zero, Int.zero_add]

/-- Cleared-denominator amortized stack soundness predicate:
    - Peak high-water-mark fits within input potential: `D · hwm ≤ phiIn`
    - Potential conservation across net change: `D · net + phiOut ≤ phiIn` -/
def AmortizedOk (D phiIn phiOut : Int) (t : ResTrace) : Prop :=
  D * t.hwm ≤ phiIn ∧ D * t.net + phiOut ≤ phiIn

theorem amortized_empty (D phiIn phiOut : Int) (h0 : 0 ≤ phiIn) (hle : phiOut ≤ phiIn) :
    AmortizedOk D phiIn phiOut ResTrace.empty := by
  exact ⟨by simpa [ResTrace.empty] using h0, by simpa [ResTrace.empty] using hle⟩

theorem amortized_alloc (D phiIn phiOut : Int) (k : Nat)
    (h1 : D * (k : Int) ≤ phiIn) (h2 : D * (k : Int) + phiOut ≤ phiIn) :
    AmortizedOk D phiIn phiOut (ResTrace.alloc k) := by
  exact ⟨h1, h2⟩

theorem amortized_weaken (D phiIn phiIn' phiOut phiOut' : Int) (t : ResTrace)
    (h : AmortizedOk D phiIn phiOut t) (hIn : phiIn ≤ phiIn') (hOut : phiOut' ≤ phiOut) :
    AmortizedOk D phiIn' phiOut' t := by
  rcases h with ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

theorem amortized_shift_const (D phiIn phiOut s : Int) (t : ResTrace)
    (h : AmortizedOk D phiIn phiOut t) (hs : 0 ≤ s) :
    AmortizedOk D (phiIn + s) (phiOut + s) t := by
  rcases h with ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

/-- **Theorem 2.2 (High-Water-Mark Sequential Composition Soundness):**
    Chaining `t₁` (`phiIn → phiMid`) and `t₂` (`phiMid → phiOut`) preserves both
    peak and net amortized inequalities! -/
theorem amortized_seq_sound (D phiIn phiMid phiOut : Int) (t₁ t₂ : ResTrace)
    (h₁ : AmortizedOk D phiIn phiMid t₁) (h₂ : AmortizedOk D phiMid phiOut t₂)
    (_hD : 0 < D) :
    AmortizedOk D phiIn phiOut (t₁.seq t₂) := by
  rcases h₁ with ⟨h1_hwm, h1_net⟩
  rcases h₂ with ⟨h2_hwm, h2_net⟩
  constructor
  · simp only [ResTrace.seq]
    by_cases hle : t₁.hwm ≤ t₁.net + t₂.hwm
    · have hmax : max t₁.hwm (t₁.net + t₂.hwm) = t₁.net + t₂.hwm := by omega
      rw [hmax, Int.mul_add]
      omega
    · have hmax : max t₁.hwm (t₁.net + t₂.hwm) = t₁.hwm := by omega
      rw [hmax]
      exact h1_hwm
  · simp only [ResTrace.seq]
    rw [Int.mul_add]
    omega

/-- **Theorem 2.3 (Scoped LIFO Frame Reclamation Soundness):**
    Pushing `k` scratch bytes spends `D · k` entering `body` and RECOVERS
    `D · k` upon popping! -/
theorem amortized_scoped_sound (D phiIn phiOut : Int) (k : Nat) (body : ResTrace)
    (hBody : AmortizedOk D phiIn phiOut body) :
    AmortizedOk D (D * (k : Int) + phiIn) (D * (k : Int) + phiOut) (ResTrace.scoped k body) := by
  rcases hBody with ⟨hb_hwm, hb_net⟩
  constructor
  · simp only [ResTrace.scoped]
    rw [Int.mul_add]
    omega
  · simp only [ResTrace.scoped]
    omega

/-- **Theorem 2.4 (Brique 1 OOM-Freedom Bridge):**
    If a Brique 1 caller pre-reserves `cap` bytes in its LIFO region stack satisfying
    `phiIn ≤ D · cap` (for cleared denominator `D > 0`), then ANY execution certified
    by `AmortizedOk D phiIn phiOut t` has peak `t.hwm ≤ cap` and retained DPS bytes
    `t.net ≤ cap` (provided `0 ≤ phiOut`), statically eliminating `EvalRes.oom`! -/
theorem brique1_oom_free_of_aara_bound (D phiIn phiOut : Int) (cap : Nat) (t : ResTrace)
    (hD : 0 < D) (hOk : AmortizedOk D phiIn phiOut t) (hOutNN : 0 ≤ phiOut)
    (hCap : phiIn ≤ D * (cap : Int)) :
    t.hwm ≤ (cap : Int) ∧ t.net ≤ (cap : Int) := by
  rcases hOk with ⟨h1, h2⟩
  have h1' : D * t.hwm ≤ D * (cap : Int) := by omega
  have h2' : D * t.net ≤ D * (cap : Int) := by omega
  constructor
  · by_cases hle : t.hwm ≤ (cap : Int)
    · exact hle
    · have hpos : 0 < D * (t.hwm - (cap : Int)) := Int.mul_pos hD (by omega)
      rw [Int.mul_sub] at hpos; omega
  · by_cases hle : t.net ≤ (cap : Int)
    · exact hle
    · have hpos : 0 < D * (t.net - (cap : Int)) := Int.mul_pos hD (by omega)
      rw [Int.mul_sub] at hpos; omega

-- ============================================================================
-- SECTION 3: Binomial Basis Polynomial Potentials & Bivariate Graph Potentials
-- ============================================================================

/-- Exact binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [choose, choose_zero_right, ih]; omega

theorem choose_two_formula (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hstep : choose (m + 1) 2 = m + choose m 2 := by
      change choose (m + 1) (1 + 1) = m + choose m 2
      rw [choose_succ_succ, choose_one]
    rw [hstep]
    cases m with
    | zero => rfl
    | succ m' =>
      have hsub : m' + 1 - 1 = m' := by omega
      have hsub2 : m' + 1 + 1 - 1 = m' + 1 := by omega
      rw [hsub] at ih
      rw [hsub2]
      have hexp : (m' + 1 + 1) * (m' + 1) = 2 * (m' + 1) + (m' + 1) * m' := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        omega
      omega

theorem choose_three_formula (n : Nat) : 6 * choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hstep : choose (m + 1) 3 = choose m 2 + choose m 3 := by
      change choose (m + 1) (2 + 1) = choose m 2 + choose m 3
      rw [choose_succ_succ]
    rw [hstep]
    have h2 := choose_two_formula m
    cases m with
    | zero => rfl
    | succ m1 =>
      cases m1 with
      | zero => rfl
      | succ m2 =>
        have hs1 : m2 + 2 - 1 = m2 + 1 := by omega
        have hs2 : m2 + 2 - 2 = m2 := by omega
        have hs3 : m2 + 3 - 1 = m2 + 2 := by omega
        have hs4 : m2 + 3 - 2 = m2 + 1 := by omega
        have ha1 : m2 + 1 + 1 = m2 + 2 := by omega
        have ha2 : m2 + 1 + 1 + 1 = m2 + 3 := by omega
        rw [ha1] at ih h2
        rw [ha1, ha2]
        rw [hs1, hs2] at ih
        rw [hs1] at h2
        rw [hs3, hs4]
        have hmul : (m2 + 3) * (m2 + 2) * (m2 + 1) =
                    3 * ((m2 + 2) * (m2 + 1)) + (m2 + 2) * (m2 + 1) * m2 := by
          have ha : (m2 + 3) * (m2 + 2) = 3 * (m2 + 2) + m2 * (m2 + 2) := by
            rw [Nat.add_mul]; omega
          rw [ha, Nat.add_mul]
          have hb : m2 * (m2 + 2) * (m2 + 1) = (m2 + 2) * (m2 + 1) * m2 := by
            rw [Nat.mul_comm m2 (m2 + 2), Nat.mul_assoc, Nat.mul_comm m2 (m2 + 1), ← Nat.mul_assoc]
          have hc : 3 * (m2 + 2) * (m2 + 1) = 3 * ((m2 + 2) * (m2 + 1)) := Nat.mul_assoc 3 (m2 + 2) (m2 + 1)
          omega
        omega

theorem choose_mono_left {n₁ n₂ : Nat} (k : Nat) (h : n₁ ≤ n₂) :
    choose n₁ k ≤ choose n₂ k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp [choose_zero_right]
    | succ k' =>
      simp only [choose_succ_succ]
      omega

/-- Degree-2 Vandermonde identity: `C(a + b, 2) = C(a, 2) + a·b + C(b, 2)`. -/
theorem choose_add_two (a b : Nat) :
    choose (a + b) 2 = choose a 2 + a * b + choose b 2 := by
  induction a with
  | zero => simp [choose]
  | succ a' ih =>
    have hsucc : (a' + 1) + b = (a' + b) + 1 := by omega
    have hs1 : choose ((a' + b) + 1) 2 = (a' + b) + choose (a' + b) 2 := by
      change choose ((a' + b) + 1) (1 + 1) = (a' + b) + choose (a' + b) 2
      rw [choose_succ_succ, choose_one]
    have hs2 : choose (a' + 1) 2 = a' + choose a' 2 := by
      change choose (a' + 1) (1 + 1) = a' + choose a' 2
      rw [choose_succ_succ, choose_one]
    rw [hsucc, hs1, ih, hs2]
    have hmul : (a' + 1) * b = a' * b + b := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- General super-additivity of `C(n, k)` for `k ≥ 1`: `C(a, k) + C(b, k) ≤ C(a + b, k)`. -/
theorem choose_add_ge_sum (a b k : Nat) (hk : 1 ≤ k) :
    choose a k + choose b k ≤ choose (a + b) k := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => simp [choose_zero_succ]
  | succ a' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      have hsucc : (a' + 1) + b = (a' + b) + 1 := by omega
      rw [hsucc, choose_succ_succ, choose_succ_succ]
      cases k' with
      | zero =>
        simp [choose_zero_right, choose_one]; omega
      | succ k'' =>
        have h1 := choose_mono_left (k'' + 1) (Nat.le_add_right a' b)
        have h2 := ih (k'' + 1 + 1) (by omega)
        omega

/-- Arbitrary-degree polynomial potential in the binomial basis:
    `phiPoly p n = ∑_{k=0}^{d-1} p_k · C(n, k + 1)`. -/
def phiPoly {d : Nat} (p : Fin d → Int) (n : Nat) : Int :=
  sumFin (fun k : Fin d => p k * (choose n (k.val + 1) : Int))

/-- Linear Pascal shift operator `(shiftPoly p)_k = p_k + p_{k+1}` (with `p_d := 0`). -/
def shiftPoly {d : Nat} (p : Fin d → Int) : Fin d → Int :=
  fun k => if h : k.val + 1 < d then p k + p ⟨k.val + 1, h⟩ else p k

/-- Zero potential vector. -/
def zeroPoly {d : Nat} : Fin d → Int := fun _ => 0

theorem phiPoly_zero_size {d : Nat} (p : Fin d → Int) : phiPoly p 0 = 0 := by
  unfold phiPoly
  have h : (fun k : Fin d => p k * (choose 0 (k.val + 1) : Int)) = fun _ => 0 := by
    funext k; simp [choose_zero_succ]
  rw [h]
  exact sumFin_zero

theorem phiPoly_zero_vec {d : Nat} (n : Nat) : phiPoly (zeroPoly (d := d)) n = 0 := by
  unfold phiPoly zeroPoly
  have h : (fun k : Fin d => (0 : Int) * (choose n (k.val + 1) : Int)) = fun _ => 0 := by
    funext k; simp
  rw [h]
  exact sumFin_zero

theorem phiPoly_add {d : Nat} (p q : Fin d → Int) (n : Nat) :
    phiPoly (fun k => p k + q k) n = phiPoly p n + phiPoly q n := by
  unfold phiPoly
  rw [← sumFin_add]
  apply sumFin_congr; intro k
  exact Int.add_mul (p k) (q k) (choose n (k.val + 1) : Int)

theorem phiPoly_nonneg {d : Nat} (p : Fin d → Int) (hp : ∀ k, 0 ≤ p k) (n : Nat) :
    0 ≤ phiPoly p n := by
  unfold phiPoly
  apply sumFin_nonneg; intro k
  exact Int.mul_nonneg (hp k) (Int.natCast_nonneg _)

theorem phiPoly_mono_coeffs {d : Nat} (p q : Fin d → Int) (hle : ∀ k, p k ≤ q k) (n : Nat) :
    phiPoly p n ≤ phiPoly q n := by
  unfold phiPoly
  apply sumFin_le_sumFin; intro k
  exact Int.mul_le_mul_of_nonneg_right (hle k) (Int.natCast_nonneg _)

theorem phiPoly_mono_size {d : Nat} (p : Fin d → Int) (hp : ∀ k, 0 ≤ p k)
    {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) :
    phiPoly p n₁ ≤ phiPoly p n₂ := by
  unfold phiPoly
  apply sumFin_le_sumFin; intro k
  have hc : (choose n₁ (k.val + 1) : Int) ≤ (choose n₂ (k.val + 1) : Int) :=
    Int.ofNat_le.mpr (choose_mono_left (k.val + 1) hle)
  exact Int.mul_le_mul_of_nonneg_left hc (hp k)

private theorem sumFin_shift_telescope : ∀ (d : Nat) (p : Fin (d + 1) → Int) (n : Nat),
    sumFin (fun k : Fin (d + 1) => p k * (choose n k.val : Int)) =
    p ⟨0, Nat.zero_lt_succ d⟩ +
    sumFin (fun k : Fin (d + 1) =>
      (if h : k.val + 1 < d + 1 then p ⟨k.val + 1, h⟩ else 0) * (choose n (k.val + 1) : Int))
  | 0, p, n => by
    simp [sumFin, choose_zero_right]
  | d + 1, p, n => by
    have ih := sumFin_shift_telescope d (fun k : Fin (d + 1) => p k.castSucc) n
    -- Unfold outer `sumFin` ONCE on LHS and ONCE on RHS:
    have hL : sumFin (fun k : Fin (d + 1 + 1) => p k * (choose n k.val : Int)) =
        sumFin (fun k : Fin (d + 1) => p k.castSucc * (choose n k.val : Int)) +
        p ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ * (choose n (d + 1) : Int) := rfl
    have hR : sumFin (fun k : Fin (d + 1 + 1) =>
          (if h : k.val + 1 < d + 1 + 1 then p ⟨k.val + 1, h⟩ else 0) *
          (choose n (k.val + 1) : Int)) =
        sumFin (fun k : Fin (d + 1) =>
          (if h : k.val + 1 < d + 1 + 1 then p ⟨k.val + 1, h⟩ else 0) *
          (choose n (k.val + 1) : Int)) +
        (if h : d + 1 + 1 < d + 1 + 1 then p ⟨d + 1 + 1, h⟩ else 0) *
          (choose n (d + 1 + 1) : Int) := rfl
    rw [hL, hR]
    have hlast_false : ¬ (d + 1 + 1 < d + 1 + 1) := by omega
    simp only [hlast_false, ↓reduceDIte, Int.zero_mul, Int.add_zero]
    rw [ih]
    have hdiff :
        sumFin (fun k : Fin (d + 1) =>
          (if h : k.val + 1 < d + 1 + 1 then p ⟨k.val + 1, h⟩ else 0) *
          (choose n (k.val + 1) : Int)) =
        sumFin (fun k : Fin (d + 1) =>
          (if h : k.val + 1 < d + 1 then p (⟨k.val + 1, h⟩ : Fin (d + 1)).castSucc else 0) *
          (choose n (k.val + 1) : Int)) +
        p ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ * (choose n (d + 1) : Int) := by
      have hA : sumFin (fun k : Fin (d + 1) =>
            (if h : k.val + 1 < d + 1 + 1 then p ⟨k.val + 1, h⟩ else 0) *
            (choose n (k.val + 1) : Int)) =
          sumFin (fun k : Fin d =>
            (if h : k.val + 1 < d + 1 + 1 then p ⟨k.val + 1, h⟩ else 0) *
            (choose n (k.val + 1) : Int)) +
          (if h : d + 1 < d + 1 + 1 then p ⟨d + 1, h⟩ else 0) *
            (choose n (d + 1) : Int) := rfl
      have hB : sumFin (fun k : Fin (d + 1) =>
            (if h : k.val + 1 < d + 1 then p (⟨k.val + 1, h⟩ : Fin (d + 1)).castSucc else 0) *
            (choose n (k.val + 1) : Int)) =
          sumFin (fun k : Fin d =>
            (if h : k.val + 1 < d + 1 then p (⟨k.val + 1, h⟩ : Fin (d + 1)).castSucc else 0) *
            (choose n (k.val + 1) : Int)) +
          (if h : d + 1 < d + 1 then p (⟨d + 1, h⟩ : Fin (d + 1)).castSucc else 0) *
            (choose n (d + 1) : Int) := rfl
      rw [hA, hB]
      have hd_true : d + 1 < d + 1 + 1 := by omega
      have hd_false : ¬ (d + 1 < d + 1) := by omega
      simp only [hd_true, hd_false, ↓reduceDIte, Int.zero_mul, Int.add_zero]
      have hpref :
          sumFin (fun k : Fin d =>
            (if h : k.val + 1 < d + 1 + 1 then p ⟨k.val + 1, h⟩ else 0) *
            (choose n (k.val + 1) : Int)) =
          sumFin (fun k : Fin d =>
            (if h : k.val + 1 < d + 1 then p (⟨k.val + 1, h⟩ : Fin (d + 1)).castSucc else 0) *
            (choose n (k.val + 1) : Int)) := by
        apply sumFin_congr; intro k
        have hk1 : k.val + 1 < d + 1 := by have := k.isLt; omega
        have hk2 : k.val + 1 < d + 1 + 1 := by omega
        simp only [hk1, hk2, ↓reduceDIte]
        rfl
      rw [hpref]
    rw [hdiff]
    have h0eq : p (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).castSucc = p ⟨0, Nat.zero_lt_succ (d + 1)⟩ := rfl
    rw [h0eq]
    omega

/-- **Theorem 3.1 (Fundamental Polynomial AARA Shift Identity — Arbitrary Degree):**
    For ALL degrees `d ≥ 0`, ALL coefficient vectors `p : Fin (d + 1) → Int`, and ALL `n : Nat`:
    `Φ_p(n + 1) = p_0 + Φ_{shiftPoly p}(n)`.
    Every destructuring step `n + 1 → n` is an exact LINEAR transformation of the
    potential vector in the binomial basis! -/
theorem phiPoly_succ_exact {d : Nat} (p : Fin (d + 1) → Int) (n : Nat) :
    phiPoly p (n + 1) = p ⟨0, Nat.zero_lt_succ d⟩ + phiPoly (shiftPoly p) n := by
  unfold phiPoly
  have hsplit :
      sumFin (fun k : Fin (d + 1) => p k * (choose (n + 1) (k.val + 1) : Int)) =
      sumFin (fun k : Fin (d + 1) => p k * (choose n k.val : Int)) +
      sumFin (fun k : Fin (d + 1) => p k * (choose n (k.val + 1) : Int)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro k
    rw [choose_succ_succ, Int.natCast_add, Int.mul_add]
  rw [hsplit, sumFin_shift_telescope d p n]
  have hmerge :
      sumFin (fun k : Fin (d + 1) =>
        (if h : k.val + 1 < d + 1 then p ⟨k.val + 1, h⟩ else 0) * (choose n (k.val + 1) : Int)) +
      sumFin (fun k : Fin (d + 1) => p k * (choose n (k.val + 1) : Int)) =
      sumFin (fun k : Fin (d + 1) => shiftPoly p k * (choose n (k.val + 1) : Int)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro k
    unfold shiftPoly
    split
    · rw [Int.add_mul]; omega
    · simp
  omega

/-- Degree-2 specialized potential `p1 · n + p2 · C(n, 2)`. -/
def phiDeg2 (p1 p2 : Int) (n : Nat) : Int :=
  p1 * (n : Int) + p2 * (choose n 2 : Int)

/-- **Theorem 3.2 (Exact Degree-2 Binary Tree Node Decomposition):**
    For any node of size `1 + l + r`:
    `Φ_(p1,p2)(1 + l + r) = p1 + Φ_(p1+p2, p2)(l) + Φ_(p1+p2, p2)(r) + p2 · l · r`. -/
theorem phiDeg2_tree_node_exact (p1 p2 : Int) (l r : Nat) :
    phiDeg2 p1 p2 (1 + l + r) =
    p1 + phiDeg2 (p1 + p2) p2 l + phiDeg2 (p1 + p2) p2 r + p2 * ((l : Int) * (r : Int)) := by
  unfold phiDeg2
  have h1 : 1 + l + r = (l + r) + 1 := by omega
  have hstep : choose ((l + r) + 1) 2 = (l + r) + choose (l + r) 2 := by
    change choose ((l + r) + 1) (1 + 1) = (l + r) + choose (l + r) 2
    rw [choose_succ_succ, choose_one]
  rw [h1, hstep, choose_add_two]
  have hcast : (((l + r) + 1 : Nat) : Int) = (l : Int) + (r : Int) + 1 := by omega
  have hcast2 : (((l + r) + (choose l 2 + l * r + choose r 2) : Nat) : Int) =
      (l : Int) + (r : Int) + (choose l 2 : Int) + (l : Int) * (r : Int) + (choose r 2 : Int) := by
    simp [Int.natCast_add, Int.natCast_mul]; omega
  rw [hcast, hcast2]
  have e1 : p1 * ((l : Int) + (r : Int) + 1) = p1 * (l : Int) + p1 * (r : Int) + p1 := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one]
  have e2 : p2 * ((l : Int) + (r : Int) + (choose l 2 : Int) + (l : Int) * (r : Int) + (choose r 2 : Int)) =
            p2 * (l : Int) + p2 * (r : Int) + p2 * (choose l 2 : Int) +
            p2 * ((l : Int) * (r : Int)) + p2 * (choose r 2 : Int) := by
    repeat rw [Int.mul_add]
  have e3 : (p1 + p2) * (l : Int) = p1 * (l : Int) + p2 * (l : Int) := Int.add_mul p1 p2 (l : Int)
  have e4 : (p1 + p2) * (r : Int) = p1 * (r : Int) + p2 * (r : Int) := Int.add_mul p1 p2 (r : Int)
  omega

/-- Corollary: when `p2 ≥ 0`, the cross-term `p2 · l · r ≥ 0` may be safely dropped or spent. -/
theorem phiDeg2_tree_node_ge (p1 p2 : Int) (hp2 : 0 ≤ p2) (l r : Nat) :
    p1 + phiDeg2 (p1 + p2) p2 l + phiDeg2 (p1 + p2) p2 r ≤ phiDeg2 p1 p2 (1 + l + r) := by
  rw [phiDeg2_tree_node_exact]
  have hlr : 0 ≤ (l : Int) * (r : Int) := Int.mul_nonneg (Int.natCast_nonneg l) (Int.natCast_nonneg r)
  have hcross : 0 ≤ p2 * ((l : Int) * (r : Int)) := Int.mul_nonneg hp2 hlr
  omega

/-- Bivariate polynomial potential for graphs `Graph^{V, E}` (vertices `V`, edges `E`):
    `q0 + pV · V + pV2 · C(V, 2) + pE · E + pVE · V · E`. -/
def phiGraph (q0 pV pV2 pE pVE : Int) (V E : Nat) : Int :=
  q0 + pV * (V : Int) + pV2 * (choose V 2 : Int) + pE * (E : Int) + pVE * ((V : Int) * (E : Int))

theorem phiGraph_succ_V (q0 pV pV2 pE pVE : Int) (V E : Nat) :
    phiGraph q0 pV pV2 pE pVE (V + 1) E =
    phiGraph (q0 + pV) (pV + pV2) pV2 (pE + pVE) pVE V E := by
  unfold phiGraph
  have hstep : choose (V + 1) 2 = V + choose V 2 := by
    change choose (V + 1) (1 + 1) = V + choose V 2
    rw [choose_succ_succ, choose_one]
  rw [hstep]
  have hV : ((V + 1 : Nat) : Int) = (V : Int) + 1 := by omega
  have hC : ((V + choose V 2 : Nat) : Int) = (V : Int) + (choose V 2 : Int) := by
    simp [Int.natCast_add]
  rw [hV, hC]
  have e1 : pV * ((V : Int) + 1) = pV * (V : Int) + pV := by rw [Int.mul_add, Int.mul_one]
  have e2 : pV2 * ((V : Int) + (choose V 2 : Int)) = pV2 * (V : Int) + pV2 * (choose V 2 : Int) := Int.mul_add _ _ _
  have e3 : ((V : Int) + 1) * (E : Int) = (V : Int) * (E : Int) + (E : Int) := by rw [Int.add_mul, Int.one_mul]
  have e4 : pVE * (((V : Int) + 1) * (E : Int)) = pVE * ((V : Int) * (E : Int)) + pVE * (E : Int) := by
    rw [e3, Int.mul_add]
  have e5 : (pV + pV2) * (V : Int) = pV * (V : Int) + pV2 * (V : Int) := Int.add_mul _ _ _
  have e6 : (pE + pVE) * (E : Int) = pE * (E : Int) + pVE * (E : Int) := Int.add_mul _ _ _
  omega

theorem phiGraph_succ_E (q0 pV pV2 pE pVE : Int) (V E : Nat) :
    phiGraph q0 pV pV2 pE pVE V (E + 1) =
    phiGraph (q0 + pE) (pV + pVE) pV2 pE pVE V E := by
  unfold phiGraph
  have hE : ((E + 1 : Nat) : Int) = (E : Int) + 1 := by omega
  rw [hE]
  have e1 : pE * ((E : Int) + 1) = pE * (E : Int) + pE := by rw [Int.mul_add, Int.mul_one]
  have e2 : (V : Int) * ((E : Int) + 1) = (V : Int) * (E : Int) + (V : Int) := by rw [Int.mul_add, Int.mul_one]
  have e3 : pVE * ((V : Int) * ((E : Int) + 1)) = pVE * ((V : Int) * (E : Int)) + pVE * (V : Int) := by
    rw [e2, Int.mul_add]
  have e4 : (pV + pVE) * (V : Int) = pV * (V : Int) + pVE * (V : Int) := Int.add_mul _ _ _
  omega

theorem phiGraph_mono_size (q0 pV pV2 pE pVE : Int)
    (hpV : 0 ≤ pV) (hpV2 : 0 ≤ pV2) (hpE : 0 ≤ pE) (hpVE : 0 ≤ pVE)
    {V1 V2 E1 E2 : Nat} (hV : V1 ≤ V2) (hE : E1 ≤ E2) :
    phiGraph q0 pV pV2 pE pVE V1 E1 ≤ phiGraph q0 pV pV2 pE pVE V2 E2 := by
  unfold phiGraph
  have h1 : pV * (V1 : Int) ≤ pV * (V2 : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hV) hpV
  have h2 : pV2 * (choose V1 2 : Int) ≤ pV2 * (choose V2 2 : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (choose_mono_left 2 hV)) hpV2
  have h3 : pE * (E1 : Int) ≤ pE * (E2 : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hE) hpE
  have hVE_le : (V1 : Int) * (E1 : Int) ≤ (V2 : Int) * (E2 : Int) :=
    Int.mul_le_mul (Int.ofNat_le.mpr hV) (Int.ofNat_le.mpr hE) (Int.natCast_nonneg E1) (Int.natCast_nonneg V2)
  have h4 : pVE * ((V1 : Int) * (E1 : Int)) ≤ pVE * ((V2 : Int) * (E2 : Int)) :=
    Int.mul_le_mul_of_nonneg_left hVE_le hpVE
  omega

-- ============================================================================
-- SECTION 4: Sized Types, Subtyping & Balanced/General Tree Stack Depth Bounds
-- ============================================================================

/-- Sized types carrying static upper bounds on structural sizes and cursor capacities. -/
inductive SizedTy where
  | sUnit   : SizedTy
  | sList   : (maxLen : Nat) → SizedTy
  | sTree   : (maxNodes : Nat) → (maxHeight : Nat) → SizedTy
  | sGraph  : (maxVerts : Nat) → (maxEdges : Nat) → SizedTy
  | sCursor : (capBytes : Nat) → SizedTy
  deriving DecidableEq, Repr

/-- Sized-type subtyping: covariant in upper size bounds, contravariant in cursor capacity
    (a larger pre-reserved DPS cursor satisfies any smaller capacity demand). -/
inductive SizedSub : SizedTy → SizedTy → Prop where
  | refl    (τ : SizedTy) : SizedSub τ τ
  | list    {n₁ n₂ : Nat} (h : n₁ ≤ n₂) : SizedSub (.sList n₁) (.sList n₂)
  | tree    {n₁ n₂ h₁ h₂ : Nat} (hn : n₁ ≤ n₂) (hh : h₁ ≤ h₂) :
              SizedSub (.sTree n₁ h₁) (.sTree n₂ h₂)
  | graph   {v₁ v₂ e₁ e₂ : Nat} (hv : v₁ ≤ v₂) (he : e₁ ≤ e₂) :
              SizedSub (.sGraph v₁ e₁) (.sGraph v₂ e₂)
  | cursor  {c₁ c₂ : Nat} (h : c₂ ≤ c₁) : SizedSub (.sCursor c₁) (.sCursor c₂)

theorem sizedSub_trans {τ₁ τ₂ τ₃ : SizedTy} (h₁ : SizedSub τ₁ τ₂) (h₂ : SizedSub τ₂ τ₃) :
    SizedSub τ₁ τ₃ := by
  cases h₁ <;> cases h₂
  all_goals first
    | exact SizedSub.refl _
    | exact SizedSub.list (by omega)
    | exact SizedSub.tree (by omega) (by omega)
    | exact SizedSub.graph (by omega) (by omega)
    | exact SizedSub.cursor (by omega)

/-- Exact count of items kept by an arbitrary dynamic filter predicate `pred`. -/
def filterCount (pred : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => filterCount pred n + (if pred n then 1 else 0)

/-- **Theorem 4.1 (Dynamic Filter Sized-Type Preservation):**
    For ANY dynamic predicate `pred`, filtering `n` items yields `filterCount pred n ≤ n`,
    certifying `List^{filterCount pred n} <: List^n` and `Graph^{V', E'} <: Graph^{V, E}`! -/
theorem sized_filter_preserves_bound (pred : Nat → Bool) (n : Nat) :
    filterCount pred n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [filterCount]
    split <;> omega

/-- Binary tree shape (sized by `size` and `height`). -/
inductive BinTreeShape where
  | leaf : BinTreeShape
  | node : BinTreeShape → BinTreeShape → BinTreeShape
  deriving DecidableEq, Repr

def BinTreeShape.size : BinTreeShape → Nat
  | .leaf => 0
  | .node l r => 1 + l.size + r.size

def BinTreeShape.height : BinTreeShape → Nat
  | .leaf => 0
  | .node l r => 1 + max l.height r.height

theorem binTree_height_le_size (t : BinTreeShape) : t.height ≤ t.size := by
  induction t with
  | leaf => exact Nat.le_refl 0
  | node l r ihl ihr =>
    simp only [BinTreeShape.height, BinTreeShape.size]
    omega

/-- Exact stack resource trace of a recursive DPS tree traversal / builder
    (`frame` bytes per active call frame, `nodeBytes` written to caller DPS cursor). -/
def evalTreeDps (frame nodeBytes : Nat) : BinTreeShape → ResTrace
  | .leaf => ResTrace.empty
  | .node l r =>
    ResTrace.scoped frame
      ((ResTrace.alloc nodeBytes).seq
        ((evalTreeDps frame nodeBytes l).seq (evalTreeDps frame nodeBytes r)))

theorem evalTreeDps_wf (frame nodeBytes : Nat) (t : BinTreeShape) :
    (evalTreeDps frame nodeBytes t).wf := by
  induction t with
  | leaf => exact resTrace_empty_wf
  | node l r ihl ihr =>
    unfold evalTreeDps
    exact resTrace_scoped_wf frame _
      (resTrace_seq_wf _ _ (resTrace_alloc_wf nodeBytes) (resTrace_seq_wf _ _ ihl ihr))

/-- **Theorem 4.2 (Exact Binary Tree Stack High-Water-Mark & Left-Subtree Reclamation):**
    For ANY binary tree `t`, recursive DPS tree construction / traversal satisfies:
    1. `net = nodeBytes · size(t)` (exact caller-frame DPS output bytes),
    2. `hwm ≤ frame · height(t) + nodeBytes · size(t)` (left-subtree call frames are
       reclaimed before right-subtree recursion!). -/
theorem tree_rec_hwm_and_net_bound (frame nodeBytes : Nat) (t : BinTreeShape) :
    (evalTreeDps frame nodeBytes t).net = (nodeBytes : Int) * (t.size : Int) ∧
    (evalTreeDps frame nodeBytes t).hwm ≤
      (frame : Int) * (t.height : Int) + (nodeBytes : Int) * (t.size : Int) := by
  induction t with
  | leaf =>
    simp [evalTreeDps, ResTrace.empty, BinTreeShape.size, BinTreeShape.height]
  | node l r ihl ihr =>
    rcases ihl with ⟨hnl, hhl⟩
    rcases ihr with ⟨hnr, hhr⟩
    have hwf_l := evalTreeDps_wf frame nodeBytes l
    have hwf_r := evalTreeDps_wf frame nodeBytes r
    simp only [evalTreeDps, ResTrace.scoped, ResTrace.alloc, ResTrace.seq,
               BinTreeShape.size, BinTreeShape.height]
    constructor
    · rw [hnl, hnr]
      have hs : ((1 + l.size + r.size : Nat) : Int) = 1 + (l.size : Int) + (r.size : Int) := by omega
      rw [hs, Int.mul_add, Int.mul_add, Int.mul_one]
      omega
    · have hs : ((1 + l.size + r.size : Nat) : Int) = 1 + (l.size : Int) + (r.size : Int) := by omega
      have hh : ((1 + max l.height r.height : Nat) : Int) =
                1 + max (l.height : Int) (r.height : Int) := by omega
      rw [hs, hh]
      have hm1 : (nodeBytes : Int) * (1 + (l.size : Int) + (r.size : Int)) =
                 (nodeBytes : Int) + (nodeBytes : Int) * (l.size : Int) + (nodeBytes : Int) * (r.size : Int) := by
        rw [Int.mul_add, Int.mul_add, Int.mul_one]
      have hm2 : (frame : Int) * (1 + max (l.height : Int) (r.height : Int)) =
                 (frame : Int) + (frame : Int) * max (l.height : Int) (r.height : Int) := by
        rw [Int.mul_add, Int.mul_one]
      have hfl : (frame : Int) * (l.height : Int) ≤ (frame : Int) * max (l.height : Int) (r.height : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg frame)
      have hfr : (frame : Int) * (r.height : Int) ≤ (frame : Int) * max (l.height : Int) (r.height : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg frame)
      have hnb_l : 0 ≤ (nodeBytes : Int) * (l.size : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hnb_r : 0 ≤ (nodeBytes : Int) * (r.size : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hf0 : 0 ≤ (frame : Int) * max (l.height : Int) (r.height : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
      omega

/-- Structural `floor(log₂ n)` (with `log2Floor 0 = 0`). -/
def log2Floor (n : Nat) : Nat :=
  if _h : n < 2 then 0
  else 1 + log2Floor (n / 2)
termination_by n
decreasing_by omega

theorem log2Floor_mono {a b : Nat} (h : a ≤ b) : log2Floor a ≤ log2Floor b := by
  unfold log2Floor
  by_cases ha : a < 2
  · simp [ha]
  · have hb : ¬ (b < 2) := by omega
    simp only [ha, hb, ↓reduceDIte]
    have hsub : a / 2 ≤ b / 2 := Nat.div_le_div_right h
    have ih := log2Floor_mono hsub
    omega
termination_by b
decreasing_by omega

/-- Balanced binary tree builder splitting budget `n` into `(n - 1) / 2` and `n - 1 - (n - 1) / 2`. -/
def buildBalancedShape (n : Nat) : BinTreeShape :=
  if _h : n = 0 then .leaf
  else
    let rem := n - 1
    let nl := rem / 2
    let nr := rem - nl
    .node (buildBalancedShape nl) (buildBalancedShape nr)
termination_by n
decreasing_by all_goals omega

/-- **Theorem 4.3 (Sized Balanced Tree Exact Size & Logarithmic Stack Depth):**
    For ALL `n : Nat`, `buildBalancedShape n` has exact node count `n` and
    height `≤ log2Floor n + 1` (so recursive DPS construction uses only
    `O(log n)` call frames instead of `O(n)`!). -/
theorem buildBalancedShape_size_and_height (n : Nat) :
    (buildBalancedShape n).size = n ∧
    (n = 0 → (buildBalancedShape n).height = 0) ∧
    (0 < n → (buildBalancedShape n).height ≤ log2Floor n + 1) := by
  unfold buildBalancedShape
  by_cases hn : n = 0
  · simp [hn, BinTreeShape.size, BinTreeShape.height]
  · simp only [hn, ↓reduceDIte, BinTreeShape.size, BinTreeShape.height]
    have hlt_nl : (n - 1) / 2 < n := by omega
    have hlt_nr : n - 1 - (n - 1) / 2 < n := by omega
    have ihL := buildBalancedShape_size_and_height ((n - 1) / 2)
    have ihR := buildBalancedShape_size_and_height (n - 1 - (n - 1) / 2)
    refine ⟨by omega, fun h0 => False.elim h0, ?_⟩
    intro _hpos
    by_cases hlt2 : n < 2
    · have hnl0 : (n - 1) / 2 = 0 := by omega
      have hnr0 : n - 1 - (n - 1) / 2 = 0 := by omega
      have hL0 := ihL.2.1 hnl0
      have hR0 := ihR.2.1 hnr0
      omega
    · have hlog : log2Floor n = 1 + log2Floor (n / 2) := by
        conv => lhs; unfold log2Floor
        simp [hlt2]
      have hnl_le : (n - 1) / 2 ≤ n / 2 := by omega
      have hnr_le : n - 1 - (n - 1) / 2 ≤ n / 2 := by omega
      have hL_bound : (buildBalancedShape ((n - 1) / 2)).height ≤ log2Floor (n / 2) + 1 := by
        by_cases h0 : (n - 1) / 2 = 0
        · rw [ihL.2.1 h0]; omega
        · have h1 := ihL.2.2 (by omega)
          have h2 := log2Floor_mono hnl_le
          omega
      have hR_bound : (buildBalancedShape (n - 1 - (n - 1) / 2)).height ≤ log2Floor (n / 2) + 1 := by
        by_cases h0 : n - 1 - (n - 1) / 2 = 0
        · rw [ihR.2.1 h0]; omega
        · have h1 := ihR.2.2 (by omega)
          have h2 := log2Floor_mono hnr_le
          omega
      omega
termination_by n
decreasing_by all_goals omega

private theorem log2Floor_step {n : Nat} (h : 2 ≤ n) :
    log2Floor n = 1 + log2Floor (n / 2) := by
  conv => lhs; unfold log2Floor
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]

private theorem log2Floor_511 : log2Floor 511 = 8 := by
  rw [log2Floor_step (by omega : 2 ≤ 511)]
  rw [show (511 / 2 : Nat) = 255 from rfl, log2Floor_step (by omega : 2 ≤ 255)]
  rw [show (255 / 2 : Nat) = 127 from rfl, log2Floor_step (by omega : 2 ≤ 127)]
  rw [show (127 / 2 : Nat) = 63 from rfl, log2Floor_step (by omega : 2 ≤ 63)]
  rw [show (63 / 2 : Nat) = 31 from rfl, log2Floor_step (by omega : 2 ≤ 31)]
  rw [show (31 / 2 : Nat) = 15 from rfl, log2Floor_step (by omega : 2 ≤ 15)]
  rw [show (15 / 2 : Nat) = 7 from rfl, log2Floor_step (by omega : 2 ≤ 7)]
  rw [show (7 / 2 : Nat) = 3 from rfl, log2Floor_step (by omega : 2 ≤ 3)]
  rw [show (3 / 2 : Nat) = 1 from rfl]
  unfold log2Floor; simp

/-- Concrete Brique 1 + Brique 2 corollary: building the 511-node balanced tree
    (`frame = 24B`, `nodeBytes = 16B`) has peak stack `≤ 8392 B` (vs naive `20440 B`)
    and exact DPS output `8176 B`. -/
theorem balanced_tree_511_stack_bound :
    (evalTreeDps 24 16 (buildBalancedShape 511)).net = 8176 ∧
    (evalTreeDps 24 16 (buildBalancedShape 511)).hwm ≤ 8392 := by
  have h1 := tree_rec_hwm_and_net_bound 24 16 (buildBalancedShape 511)
  have h2 := buildBalancedShape_size_and_height 511
  have hlog : log2Floor 511 = 8 := log2Floor_511
  have hsz : (buildBalancedShape 511).size = 511 := h2.1
  have hht : (buildBalancedShape 511).height ≤ 9 := by
    have := h2.2.2 (by decide)
    omega
  rw [hsz] at h1
  exact ⟨h1.1, by omega⟩

-- ============================================================================
-- SECTION 5: Core AARA + Sized-Type Language (`AaraCmd`) & End-to-End Soundness
-- ============================================================================

/-- Core AARA imperative/recursive stack language with:
    - `nop`: zero-cost skip;
    - `dpsEmit k`: emit `k` retained bytes into caller's pre-reserved DPS cursor;
    - `scopedFrame k body`: LIFO scratch frame (push `k`, run `body`, pop `k`);
    - `seq c₁ c₂`: sequential composition;
    - `dynBranch id c₁ c₂`: runtime-dynamic branch decided by unknown `oracle`;
    - `foldList frame step`: structural recursion on sized list `n`:
      at `n = m + 1`, pushes `frame`, runs `step` with tail size `m`, recurses on `m`, pops `frame`. -/
inductive AaraCmd where
  | nop         : AaraCmd
  | dpsEmit     : (bytes : Nat) → AaraCmd
  | scopedFrame : (bytes : Nat) → (body : AaraCmd) → AaraCmd
  | seq         : (c₁ c₂ : AaraCmd) → AaraCmd
  | dynBranch   : (branchId : Nat) → (cThen cElse : AaraCmd) → AaraCmd
  | foldList    : (frameBytes : Nat) → (step : AaraCmd) → AaraCmd
  deriving DecidableEq, Repr

/-- Exact big-step operational stack resource semantics under an arbitrary dynamic oracle.
    Structurally recursive on `c` first (then on `n` for `foldList`) so kernel reduction
    evaluates concrete witnesses directly. -/
def evalFold (stepEval : Nat → ResTrace) (frame : Nat) : Nat → ResTrace
  | 0 => ResTrace.empty
  | m + 1 => ResTrace.scoped frame ((stepEval m).seq (evalFold stepEval frame m))

def evalCmd (oracle : Nat → Nat → Bool) : AaraCmd → Nat → ResTrace
  | .nop, _                 => ResTrace.empty
  | .dpsEmit k, _           => ResTrace.alloc k
  | .scopedFrame k b, n     => ResTrace.scoped k (evalCmd oracle b n)
  | .seq c₁ c₂, n           => (evalCmd oracle c₁ n).seq (evalCmd oracle c₂ n)
  | .dynBranch id c₁ c₂, n  =>
      if oracle id n then evalCmd oracle c₁ n else evalCmd oracle c₂ n
  | .foldList frame step, n => evalFold (evalCmd oracle step) frame n

theorem evalCmd_wf (oracle : Nat → Nat → Bool) (n : Nat) (c : AaraCmd) :
    (evalCmd oracle c n).wf := by
  induction c generalizing n with
  | nop => exact resTrace_empty_wf
  | dpsEmit k => exact resTrace_alloc_wf k
  | scopedFrame k b ih => exact resTrace_scoped_wf k _ (ih n)
  | seq c₁ c₂ ih₁ ih₂ => exact resTrace_seq_wf _ _ (ih₁ n) (ih₂ n)
  | dynBranch id c₁ c₂ ih₁ ih₂ =>
    simp only [evalCmd]
    split
    · exact ih₁ n
    · exact ih₂ n
  | foldList frame step ih =>
    simp only [evalCmd]
    induction n with
    | zero => exact resTrace_empty_wf
    | succ m ihm =>
      exact resTrace_scoped_wf frame _ (resTrace_seq_wf _ _ (ih m) ihm)

/-- Declarative polynomial AARA typing judgement `AaraTyped D d q p c q' p'`:
    With cleared denominator `D > 0` and degree `d + 1` potential vectors `p, p' : Fin (d + 1) → Int`,
    entering `c` with `q + Φ_p(n)` certifies peak stack `≤ (q + Φ_p(n)) / D` and exits with
    at least `q' + Φ_{p'}(n)` residual potential. -/
inductive AaraTyped (D : Int) {d : Nat} :
    Int → (Fin (d + 1) → Int) → AaraCmd → Int → (Fin (d + 1) → Int) → Prop where
  | tNop {q : Int} {p : Fin (d + 1) → Int}
      (hq : 0 ≤ q) (hp : ∀ k, 0 ≤ p k) :
      AaraTyped D q p .nop q p
  | tDpsEmit {q : Int} {p : Fin (d + 1) → Int} {k : Nat}
      (hq : D * (k : Int) ≤ q) (hp : ∀ j, 0 ≤ p j) :
      AaraTyped D q p (.dpsEmit k) (q - D * (k : Int)) p
  | tScopedFrame {q q' : Int} {p p' : Fin (d + 1) → Int} {k : Nat} {body : AaraCmd}
      (hBody : AaraTyped D q p body q' p') :
      AaraTyped D (D * (k : Int) + q) p (.scopedFrame k body) (D * (k : Int) + q') p'
  | tSeq {q qMid q' : Int} {p pMid p' : Fin (d + 1) → Int} {c₁ c₂ : AaraCmd}
      (h₁ : AaraTyped D q p c₁ qMid pMid)
      (h₂ : AaraTyped D qMid pMid c₂ q' p') :
      AaraTyped D q p (.seq c₁ c₂) q' p'
  | tDynBranch {q q' : Int} {p p' : Fin (d + 1) → Int} {id : Nat} {c₁ c₂ : AaraCmd}
      (h₁ : AaraTyped D q p c₁ q' p')
      (h₂ : AaraTyped D q p c₂ q' p') :
      AaraTyped D q p (.dynBranch id c₁ c₂) q' p'
  | tWeaken {q₁ q₂ q₁' q₂' : Int} {p₁ p₂ p₁' p₂' : Fin (d + 1) → Int} {c : AaraCmd}
      (h : AaraTyped D q₁ p₁ c q₁' p₁')
      (hqIn : q₁ ≤ q₂) (hpIn : ∀ k, p₁ k ≤ p₂ k)
      (hqOut : q₂' ≤ q₁') (hpOut : ∀ k, p₂' k ≤ p₁' k)
      (hqOutNN : 0 ≤ q₂') (hpOutNN : ∀ k, 0 ≤ p₂' k) :
      AaraTyped D q₂ p₂ c q₂' p₂'
  | tFramePoly {q q' : Int} {p p' r : Fin (d + 1) → Int} {c : AaraCmd}
      (h : AaraTyped D q p c q' p')
      (hr : ∀ k, 0 ≤ r k) :
      AaraTyped D q (fun k => p k + r k) c q' (fun k => p' k + r k)
  | tFoldList {q q' s : Int} {p pOut : Fin (d + 1) → Int} {frame : Nat} {step : AaraCmd}
      (hq0 : 0 ≤ q) (hq'NN : 0 ≤ q') (hq' : q' ≤ q) (hs : 0 ≤ s)
      (hFrame : D * (frame : Int) ≤ q + p ⟨0, Nat.zero_lt_succ d⟩)
      (hStep : AaraTyped D (q + p ⟨0, Nat.zero_lt_succ d⟩ - D * (frame : Int))
                 (shiftPoly p) step (q + s) p)
      (hpOutNN : ∀ k, 0 ≤ pOut k)
      (hpOut0 : pOut ⟨0, Nat.zero_lt_succ d⟩ ≤ D * (frame : Int) + s)
      (hpOutShift : ∀ k, shiftPoly pOut k ≤ pOut k) :
      AaraTyped D q p (.foldList frame step) q' pOut

/-- **Theorem 5.0 (Non-Negativity Invariant of Well-Typed AARA Potentials):**
    Every valid derivation `AaraTyped D q p c q' p'` (`0 < D`) preserves
    `0 ≤ q`, `0 ≤ p k`, `0 ≤ q'`, `0 ≤ p' k` (no forged negative output debt!). -/
theorem aaraTyped_nonneg {D : Int} (hD : 0 < D) {d : Nat}
    {q q' : Int} {p p' : Fin (d + 1) → Int} {c : AaraCmd}
    (hTy : AaraTyped D q p c q' p') :
    0 ≤ q ∧ (∀ k, 0 ≤ p k) ∧ 0 ≤ q' ∧ (∀ k, 0 ≤ p' k) := by
  induction hTy with
  | @tNop q p hq hp => exact ⟨hq, hp, hq, hp⟩
  | @tDpsEmit q p k hq hp =>
    have hdk : 0 ≤ D * (k : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg k)
    exact ⟨by omega, hp, by omega, hp⟩
  | @tScopedFrame q q' p p' k _ _ ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    have hdk : 0 ≤ D * (k : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg k)
    exact ⟨by omega, h2, by omega, h4⟩
  | tSeq _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1, ih₁.2.1, ih₂.2.2.1, ih₂.2.2.2⟩
  | tDynBranch _ _ ih₁ _ => exact ih₁
  | tWeaken _ hqIn hpIn _ _ hqOutNN hpOutNN ih =>
    exact ⟨by omega, fun k => by have := ih.2.1 k; have := hpIn k; omega, hqOutNN, hpOutNN⟩
  | tFramePoly _ hr ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun k => by dsimp only; have := h2 k; have := hr k; omega,
           h3, fun k => by dsimp only; have := h4 k; have := hr k; omega⟩
  | @tFoldList q q' _ p pOut _ _ hq0 hq'NN _ _ _ _ hpOutNN _ _ ihStep =>
    exact ⟨hq0, ihStep.2.2.2, hq'NN, hpOutNN⟩

/-- **Theorem 5.1 (End-to-End Polynomial AARA & Non-Monotone Stack Soundness):**
    For EVERY well-typed `AaraTyped D q p c q' p'` (`D > 0`), EVERY input size `n : Nat`,
    and EVERY dynamic branch oracle `oracle : Nat → Nat → Bool`:
    1. `D · (evalCmd oracle n c).hwm ≤ q + Φ_p(n)` (peak stack high-water-mark bound),
    2. `D · (evalCmd oracle n c).net + (q' + Φ_{p'}(n)) ≤ q + Φ_p(n)` (amortized conservation). -/
theorem aara_soundness {D : Int} (hD : 0 < D) {d : Nat}
    {q q' : Int} {p p' : Fin (d + 1) → Int} {c : AaraCmd}
    (hTy : AaraTyped D q p c q' p') :
    ∀ (oracle : Nat → Nat → Bool) (n : Nat),
      AmortizedOk D (q + phiPoly p n) (q' + phiPoly p' n) (evalCmd oracle c n) := by
  induction hTy with
  | @tNop q p hq hp =>
    intro oracle n
    have hp_nn := phiPoly_nonneg p hp n
    exact amortized_empty D (q + phiPoly p n) (q + phiPoly p n) (by omega) (by omega)
  | @tDpsEmit q p k hq hp =>
    intro oracle n
    have hp_nn := phiPoly_nonneg p hp n
    exact amortized_alloc D (q + phiPoly p n) (q - D * (k : Int) + phiPoly p n) k (by omega) (by omega)
  | @tScopedFrame q q' p p' k body _ ih =>
    intro oracle n
    have hb := ih oracle n
    have hs := amortized_scoped_sound D (q + phiPoly p n) (q' + phiPoly p' n) k (evalCmd oracle body n) hb
    exact amortized_weaken D _ _ _ _ _ hs (by omega) (by omega)
  | tSeq _ _ ih₁ ih₂ =>
    intro oracle n
    exact amortized_seq_sound D _ _ _ _ _ (ih₁ oracle n) (ih₂ oracle n) hD
  | tDynBranch _ _ ih₁ ih₂ =>
    intro oracle n
    simp only [evalCmd]
    split
    · exact ih₁ oracle n
    · exact ih₂ oracle n
  | tWeaken _ hqIn hpIn hqOut hpOut _ _ ih =>
    intro oracle n
    have h1 := phiPoly_mono_coeffs _ _ hpIn n
    have h2 := phiPoly_mono_coeffs _ _ hpOut n
    exact amortized_weaken D _ _ _ _ _ (ih oracle n) (by omega) (by omega)
  | tFramePoly _ hr ih =>
    intro oracle n
    have hbase := ih oracle n
    have hr_nn := phiPoly_nonneg _ hr n
    have hshift := amortized_shift_const D _ _ (phiPoly _ n) _ hbase hr_nn
    rw [phiPoly_add, phiPoly_add]
    exact amortized_weaken D _ _ _ _ _ hshift (by omega) (by omega)
  | @tFoldList q q' s p pOut frame step hq0 _ hq' hs hFrame _ _ hpOut0 hpOutShift ihStep =>
    intro oracle n
    simp only [evalCmd]
    induction n with
    | zero =>
      simp only [evalFold, phiPoly_zero_size, Int.add_zero]
      exact amortized_empty D q q' hq0 hq'
    | succ m ihm =>
      simp only [evalFold]
      have hStepM := ihStep oracle m
      have hRecShifted := amortized_shift_const D (q + phiPoly p m) (q' + phiPoly pOut m) s _ ihm hs
      have hRecAdj := amortized_weaken D
        (q + phiPoly p m + s) (q + s + phiPoly p m)
        (q' + phiPoly pOut m + s) (q' + s + phiPoly pOut m)
        _ hRecShifted (by omega) (by omega)
      have hBody := amortized_seq_sound D _ _ _ _ _ hStepM hRecAdj hD
      have hScoped := amortized_scoped_sound D _ _ frame _ hBody
      have hPhiIn := phiPoly_succ_exact p m
      have hPhiOut := phiPoly_succ_exact pOut m
      have hPhiOutShift := phiPoly_mono_coeffs _ _ hpOutShift m
      exact amortized_weaken D
        (D * (frame : Int) + (q + p ⟨0, Nat.zero_lt_succ d⟩ - D * (frame : Int) + phiPoly (shiftPoly p) m))
        (q + phiPoly p (m + 1))
        (D * (frame : Int) + (q' + s + phiPoly pOut m))
        (q' + phiPoly pOut (m + 1))
        _ hScoped (by omega) (by omega)

-- ============================================================================
-- SECTION 6: Concrete Certified Programs, Dual Optimality & Farkas Proofs
-- ============================================================================

/-- Helper: build a degree-2 potential vector `[p1, p2] : Fin 2 → Int`. -/
def vec2 (a b : Int) : Fin 2 → Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

theorem phiPoly_vec2 (a b : Int) (n : Nat) :
    phiPoly (vec2 a b) n = a * (n : Int) + b * (choose n 2 : Int) := by
  simp [phiPoly, sumFin, vec2, choose_one]

/-- Helper: build a degree-1 potential vector `[p1] : Fin 1 → Int`. -/
def vec1 (a : Int) : Fin 1 → Int
  | ⟨0, _⟩ => a

theorem phiPoly_vec1 (a : Int) (n : Nat) :
    phiPoly (vec1 a) n = a * (n : Int) := by
  simp [phiPoly, sumFin, vec1, choose_one]

private theorem fin1_all (P : Fin 1 → Prop) (h0 : P ⟨0, by omega⟩) : ∀ k : Fin 1, P k := by
  intro ⟨v, hv⟩
  have h : v = 0 := by omega
  subst h; exact h0

private theorem fin2_all (P : Fin 2 → Prop) (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) :
    ∀ k : Fin 2, P k := by
  intro ⟨v, hv⟩
  by_cases h : v = 0
  · subst h; exact h0
  · have h' : v = 1 := by omega
    subst h'; exact h1

-- ----------------------------------------------------------------------------
-- 6.1 Witness 1: Non-Monotone Sequential Scoped Frame Reuse (`128B` then `192B`)
-- ----------------------------------------------------------------------------

/-- Two sequential scoped frames of `128B` and `192B` (each doing `nop`). -/
def seqScopedReuseCmd : AaraCmd :=
  .seq (.scopedFrame 128 .nop) (.scopedFrame 192 .nop)

/-- **Theorem 6.1 (Sequential Scoped Frame Reuse Certified at `192B < 320B`):**
    Proved both via `AaraTyped` and directly on `evalCmd`: peak is `≤ 192B`,
    strictly beating monotone heap AARA's `128 + 192 = 320B`. -/
theorem seqScopedReuse_certified :
    AaraTyped 1 (d := 0) 192 (vec1 0) seqScopedReuseCmd 192 (vec1 0) ∧
    ∀ oracle n, (evalCmd oracle seqScopedReuseCmd n).hwm ≤ 192 ∧
                (evalCmd oracle seqScopedReuseCmd n).net = 0 := by
  have h1 : AaraTyped 1 (d := 0) 192 (vec1 0) (.scopedFrame 128 .nop) 192 (vec1 0) := by
    have h0 : AaraTyped 1 (d := 0) 64 (vec1 0) .nop 64 (vec1 0) :=
      AaraTyped.tNop (by omega) (fin1_all _ (by simp [vec1]))
    have hs := AaraTyped.tScopedFrame (k := 128) h0
    exact AaraTyped.tWeaken hs (by omega) (fun _ => Int.le_refl _) (by omega) (fun _ => Int.le_refl _)
      (by omega) (fin1_all _ (by simp [vec1]))
  have h2 : AaraTyped 1 (d := 0) 192 (vec1 0) (.scopedFrame 192 .nop) 192 (vec1 0) := by
    have h0 : AaraTyped 1 (d := 0) 0 (vec1 0) .nop 0 (vec1 0) :=
      AaraTyped.tNop (by omega) (fin1_all _ (by simp [vec1]))
    have hs := AaraTyped.tScopedFrame (k := 192) h0
    exact AaraTyped.tWeaken hs (by omega) (fun _ => Int.le_refl _) (by omega) (fun _ => Int.le_refl _)
      (by omega) (fin1_all _ (by simp [vec1]))
  have hTy : AaraTyped 1 (d := 0) 192 (vec1 0) seqScopedReuseCmd 192 (vec1 0) :=
    AaraTyped.tSeq h1 h2
  refine ⟨hTy, ?_⟩
  intro oracle n
  have hS := aara_soundness (by decide : (0 : Int) < 1) hTy oracle n
  rw [phiPoly_vec1] at hS
  rcases hS with ⟨hSh, _⟩
  refine ⟨by omega, ?_⟩
  simp [seqScopedReuseCmd, evalCmd, ResTrace.scoped, ResTrace.empty, ResTrace.seq]

-- ----------------------------------------------------------------------------
-- 6.2 Witness 2: Dynamic List Filter `filterList` (`List^n → List^n`)
--     Certified Bound `32 + 16 n` + Dual LP Optimality + Farkas Tightness
-- ----------------------------------------------------------------------------

/-- Dynamic list filter: outer `32B` scratch frame, then `foldList` with `0B` tail-iter frame
    and dynamic branch emitting `16B` (keep) or `0B` (drop) into caller's DPS cursor. -/
def filterListCmd : AaraCmd :=
  .seq (.scopedFrame 32 .nop)
       (.foldList 0 (.dynBranch 0 (.dpsEmit 16) .nop))

/-- **Theorem 6.2 (Dynamic `filterList` Static Stack Bound `32 + 16 n`):**
    Regardless of which elements pass the dynamic predicate `oracle`,
    peak stack `≤ 32 + 16 n` and retained DPS bytes `≤ 16 n`. -/
theorem filterList_certified :
    AaraTyped 1 (d := 0) 32 (vec1 16) filterListCmd 32 (vec1 0) ∧
    ∀ oracle n,
      (evalCmd oracle filterListCmd n).hwm ≤ 32 + 16 * (n : Int) ∧
      (evalCmd oracle filterListCmd n).net ≤ 16 * (n : Int) := by
  have hScratch : AaraTyped 1 (d := 0) 32 (vec1 16) (.scopedFrame 32 .nop) 32 (vec1 16) := by
    have h0 : AaraTyped 1 (d := 0) 0 (vec1 16) .nop 0 (vec1 16) :=
      AaraTyped.tNop (by omega) (fin1_all _ (by simp [vec1]))
    have hs := AaraTyped.tScopedFrame (k := 32) h0
    exact AaraTyped.tWeaken hs (by omega) (fun _ => Int.le_refl _) (by omega) (fun _ => Int.le_refl _)
      (by omega) (fin1_all _ (by simp [vec1]))
  have hKeep : AaraTyped 1 (d := 0) (32 + 16 - 1 * 0) (shiftPoly (vec1 16)) (.dpsEmit 16) (32 + 0) (vec1 16) := by
    have hE : AaraTyped 1 (d := 0) 48 (vec1 16) (.dpsEmit 16) (48 - 1 * 16) (vec1 16) :=
      AaraTyped.tDpsEmit (by omega) (fin1_all _ (by simp [vec1]))
    exact AaraTyped.tWeaken hE (by omega)
      (fin1_all _ (by simp [shiftPoly, vec1]))
      (by omega) (fun _ => Int.le_refl _)
      (by omega) (fin1_all _ (by simp [vec1]))
  have hDrop : AaraTyped 1 (d := 0) (32 + 16 - 1 * 0) (shiftPoly (vec1 16)) .nop (32 + 0) (vec1 16) := by
    have hN : AaraTyped 1 (d := 0) 48 (vec1 16) .nop 48 (vec1 16) :=
      AaraTyped.tNop (by omega) (fin1_all _ (by simp [vec1]))
    exact AaraTyped.tWeaken hN (by omega)
      (fin1_all _ (by simp [shiftPoly, vec1]))
      (by omega) (fun _ => Int.le_refl _)
      (by omega) (fin1_all _ (by simp [vec1]))
  have hStep : AaraTyped 1 (d := 0) (32 + vec1 16 ⟨0, Nat.zero_lt_succ 0⟩ - 1 * 0)
                 (shiftPoly (vec1 16)) (.dynBranch 0 (.dpsEmit 16) .nop) (32 + 0) (vec1 16) :=
    AaraTyped.tDynBranch hKeep hDrop
  have hLoop : AaraTyped 1 (d := 0) 32 (vec1 16)
                 (.foldList 0 (.dynBranch 0 (.dpsEmit 16) .nop)) 32 (vec1 0) :=
    AaraTyped.tFoldList (q := 32) (q' := 32) (s := 0) (p := vec1 16) (pOut := vec1 0)
      (by omega) (by omega) (by omega) (by omega) (by simp [vec1]) hStep
      (fin1_all _ (by simp [vec1]))
      (by simp [vec1]) (fin1_all _ (by simp [shiftPoly, vec1]))
  have hTy : AaraTyped 1 (d := 0) 32 (vec1 16) filterListCmd 32 (vec1 0) :=
    AaraTyped.tSeq hScratch hLoop
  refine ⟨hTy, ?_⟩
  intro oracle n
  have hS := aara_soundness (by decide : (0 : Int) < 1) hTy oracle n
  rw [phiPoly_vec1, phiPoly_vec1] at hS
  rcases hS with ⟨hSh, hSn⟩
  exact ⟨by omega, by omega⟩

-- LP matrix for `filterList` linear AARA constraints:
-- Variables `x = [q0, p1]` (`k = 2`), constraints (`m = 2`):
--   (0) scratch frame `q0 ≥ 32`
--   (1) keep branch   `p1 ≥ 16`
-- Objective: minimize `q0 + p1` (`c = [1, 1]`).
def filterListA : Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | _, _           => 0

def filterListB : Fin 2 → Int
  | ⟨0, _⟩ => 32
  | ⟨1, _⟩ => 16

def filterListC : Fin 2 → Int
  | _ => 1

def filterListPrimal : Fin 2 → Int
  | ⟨0, _⟩ => 32
  | ⟨1, _⟩ => 16

def filterListDual : Fin 2 → Int
  | _ => 1

/-- **Theorem 6.3 (`filterList` Exact Dual LP Optimality & Sub-Optimal Farkas Impossibility):**
    1. `(q0, p1) = (32, 16)` is globally optimal via `checkDualOptCert_sound`.
    2. No feasible linear potential can achieve `q0 + p1 ≤ 47`. -/
theorem filterList_lp_optimal_and_tight :
    IsOptimal filterListA filterListB filterListC 1 filterListPrimal ∧
    ¬ ∃ (D : Int) (x : Fin 2 → Int),
        PrimalFeasible filterListA filterListB D x ∧
        sumFin (fun j => filterListC j * x j) ≤ D * 47 := by
  constructor
  · exact checkDualOptCert_sound filterListA filterListB filterListC
      1 filterListPrimal 1 filterListDual (by decide)
  · have hD : DualFeasible filterListA filterListC 1 filterListDual :=
      ⟨by decide,
       fin2_all _ (by decide) (by decide),
       fin2_all _ (by decide) (by decide)⟩
    have h := lp_no_strictly_better_bound filterListA filterListB filterListC
                1 filterListDual hD 47 1 (by decide) (by decide)
    intro ⟨D, x, hP, hB⟩
    apply h
    refine ⟨D, x, hP, ?_⟩
    simpa using hB

-- ----------------------------------------------------------------------------
-- 6.3 Witness 3: Quadratic Nested Loop `allPairs` (`foldList 16 (foldList 8 (dpsEmit 8))`)
--     Exact Degree-2 Bound `16 n + 8 C(n, 2)` + Degree-1 Farkas Infeasibility
--     + Degree-2 Dual LP Optimality!
-- ----------------------------------------------------------------------------

/-- Quadratic nested DPS command: outer frame `16B`, inner loop over tail `m`
    with inner frame `8B` emitting `8B` per unordered pair `(i, j)`. -/
def allPairsCmd : AaraCmd :=
  .foldList 16 (.foldList 8 (.dpsEmit 8))

/-- **Theorem 6.4 (`allPairs` Exact Degree-2 Polynomial AARA Bound `16 n + 8 C(n, 2)`):**
    Certified via `AaraTyped` at degree 2: for ALL `n` and ALL oracles,
    peak stack `≤ 16 n + 8 C(n, 2)` and net DPS output `≤ 8 C(n, 2)` (bit-for-bit exact!). -/
theorem allPairs_degree2_certified :
    AaraTyped 1 (d := 1) 0 (vec2 16 8) allPairsCmd 0 (vec2 16 0) ∧
    ∀ oracle n,
      (evalCmd oracle allPairsCmd n).hwm ≤ 16 * (n : Int) + 8 * (choose n 2 : Int) ∧
      (evalCmd oracle allPairsCmd n).net ≤ 8 * (choose n 2 : Int) := by
  have hInnerEmit : AaraTyped 1 (d := 1) (0 + vec2 16 0 ⟨0, Nat.zero_lt_succ 1⟩ - 1 * 8)
                      (shiftPoly (vec2 16 0)) (.dpsEmit 8) (0 + 0) (vec2 16 0) := by
    have hE : AaraTyped 1 (d := 1) 8 (vec2 16 0) (.dpsEmit 8) (8 - 1 * 8) (vec2 16 0) :=
      AaraTyped.tDpsEmit (by omega) (fin2_all _ (by simp [vec2]) (by simp [vec2]))
    exact AaraTyped.tWeaken hE (by simp [vec2])
      (fin2_all _ (by simp [shiftPoly, vec2]) (by simp [shiftPoly, vec2]))
      (by omega) (fun _ => Int.le_refl _)
      (by omega) (fin2_all _ (by simp [vec2]) (by simp [vec2]))
  have hInnerBase : AaraTyped 1 (d := 1) 0 (vec2 16 0) (.foldList 8 (.dpsEmit 8)) 0 (vec2 8 0) :=
    AaraTyped.tFoldList (q := 0) (q' := 0) (s := 0) (p := vec2 16 0) (pOut := vec2 8 0)
      (by omega) (by omega) (by omega) (by omega) (by simp [vec2]) hInnerEmit
      (fin2_all _ (by simp [vec2]) (by simp [vec2]))
      (by simp [vec2]) (fin2_all _ (by simp [shiftPoly, vec2]) (by simp [shiftPoly, vec2]))
  have hInnerFramed : AaraTyped 1 (d := 1) 0 (fun k => vec2 16 0 k + vec2 8 8 k)
                        (.foldList 8 (.dpsEmit 8)) 0 (fun k => vec2 8 0 k + vec2 8 8 k) :=
    AaraTyped.tFramePoly hInnerBase (fin2_all _ (by simp [vec2]) (by simp [vec2]))
  have hOuterStep : AaraTyped 1 (d := 1) (0 + vec2 16 8 ⟨0, Nat.zero_lt_succ 1⟩ - 1 * 16)
                      (shiftPoly (vec2 16 8)) (.foldList 8 (.dpsEmit 8)) (0 + 0) (vec2 16 8) :=
    AaraTyped.tWeaken hInnerFramed (by simp [vec2])
      (fin2_all _ (by simp [shiftPoly, vec2]) (by simp [shiftPoly, vec2]))
      (by omega) (fin2_all _ (by simp [vec2]) (by simp [vec2]))
      (by omega) (fin2_all _ (by simp [vec2]) (by simp [vec2]))
  have hTy : AaraTyped 1 (d := 1) 0 (vec2 16 8) allPairsCmd 0 (vec2 16 0) :=
    AaraTyped.tFoldList (q := 0) (q' := 0) (s := 0) (p := vec2 16 8) (pOut := vec2 16 0)
      (by omega) (by omega) (by omega) (by omega) (by simp [vec2]) hOuterStep
      (fin2_all _ (by simp [vec2]) (by simp [vec2]))
      (by simp [vec2]) (fin2_all _ (by simp [shiftPoly, vec2]) (by simp [shiftPoly, vec2]))
  refine ⟨hTy, ?_⟩
  intro oracle n
  have hS := aara_soundness (by decide : (0 : Int) < 1) hTy oracle n
  rw [phiPoly_vec2, phiPoly_vec2] at hS
  rcases hS with ⟨hSh, hSn⟩
  exact ⟨by omega, by omega⟩

/-- Exact tightness verification at `n = 0, 1, 2, 3, 4`: `hwm(n) = 16 n + 8 C(n, 2)` and `net(n) = 8 C(n, 2)`! -/
theorem allPairs_exact_values_n0_to_4 :
    let o := fun (_ _ : Nat) => true
    evalCmd o allPairsCmd 0 = ⟨0, 0⟩ ∧
    evalCmd o allPairsCmd 1 = ⟨16, 0⟩ ∧
    evalCmd o allPairsCmd 2 = ⟨40, 8⟩ ∧
    evalCmd o allPairsCmd 3 = ⟨72, 24⟩ ∧
    evalCmd o allPairsCmd 4 = ⟨112, 48⟩ := by
  decide

-- Degree-1 LP system attempting to bound `allPairs` with `q0 + p1 * n` for `n = 0, 1, 2, 3`:
-- Wait: for `q0 + p1 * n ≥ hwm(n)`:
--   (0) `n = 1`: `q0 + 1 * p1 ≥ 16`
--   (1) `n = 2`: `q0 + 2 * p1 ≥ 40`
--   (2) `n = 3`: `q0 + 3 * p1 ≥ 72`
-- Still feasible for finitely many `n`, whereas the **uniform degree-1 AARA LP** requires:
--   - outer frame `p1 ≥ 16`
--   - inner step potential `p1_step = (shiftPoly [p1])_0 - p1 = 0 ≥ 16` (i.e., `0 * q0 + 0 * p1 ≥ 16`!)
--   OR even better: bounding `allPairs` with degree-1 `q0 + p1 * n` PLUS the AARA recurrence
--   inequality `(q0 + p1 * (m+1)) - (q0 + p1 * m) = p1 ≥ 16 + 8 * m` at `m = 0` AND a uniform
--   finite-variable LP where `p1 ≥ 16 + p2` with `p2 = 0` and `p2 ≥ 8`!
-- Let's formalize BOTH:
--   (A) Direct Farkas infeasibility of the degree-1 AARA LP system (rows: `p1 ≥ 16`, `p2 ≥ 8`, `-p2 ≥ 0`)
--   (B) Universal mathematical proof that NO rational linear function `(q0 + p1 * n) / D` can
--       bound `16 n + 8 C(n, 2)` for all `n : Nat`!

def allPairsDeg1A : Fin 3 → Fin 3 → Int
  -- variables x = [q0, p1, p2] with degree-1 restriction `p2 ≤ 0` (`-p2 ≥ 0`)
  | ⟨0, _⟩, ⟨1, _⟩ => 1    -- `p1 ≥ 16`
  | ⟨1, _⟩, ⟨2, _⟩ => 1    -- `p2 ≥ 8` (inner DPS pair cost)
  | ⟨2, _⟩, ⟨2, _⟩ => -1   -- `-p2 ≥ 0` (degree ≤ 1 constraint: `p2 = 0`)
  | _, _           => 0

def allPairsDeg1B : Fin 3 → Int
  | ⟨0, _⟩ => 16
  | ⟨1, _⟩ => 8
  | ⟨2, _⟩ => 0

def allPairsDeg1FarkasY : Fin 3 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- **Theorem 6.5 (Machine-Checked Farkas Infeasibility of Degree-1 AARA for `allPairs`):**
    1. Exact Farkas witness `y = (0, 1, 1)` certifies via `checkFarkasCert_sound` that the
       degree-1 AARA LP has NO rational solution.
    2. Moreover, NO rational linear function `(q0 + p1 · n) / D` can bound
       `16 n + 8 C(n, 2)` uniformly over all `n : Nat` (witnessed at `n = q0 + p1 + 5`). -/
theorem allPairs_degree1_farkas_infeasible :
    (¬ ∃ (D : Int) (x : Fin 3 → Int), PrimalFeasible allPairsDeg1A allPairsDeg1B D x) ∧
    (¬ ∃ (D q0 p1 : Int), 0 < D ∧ 0 ≤ q0 ∧ 0 ≤ p1 ∧
        ∀ n : Nat, D * (16 * (n : Int) + 8 * (choose n 2 : Int)) ≤ q0 + p1 * (n : Int)) := by
  constructor
  · exact checkFarkasCert_sound allPairsDeg1A allPairsDeg1B allPairsDeg1FarkasY (by decide)
  · rintro ⟨D, q0, p1, hD, hq0, hp1, hall⟩
    -- Pick `N = (q0 + p1).toNat + 5`, so `N ≥ 5`, `q0 ≤ N`, `p1 ≤ N`:
    let N : Nat := (q0 + p1).toNat + 5
    have hSpec := hall N
    have hC2 := choose_two_formula N
    have hNge : 5 ≤ N := by omega
    have hqN : q0 ≤ (N : Int) := by omega
    have hpN : p1 ≤ (N : Int) := by omega
    -- `8 * C(N, 2) = 4 * N * (N - 1)`, and since `D ≥ 1`:
    have h4 : 8 * (choose N 2 : Int) = 4 * ((N : Int) * ((N - 1 : Nat) : Int)) := by
      have hcast : (2 * choose N 2 : Int) = ((N * (N - 1) : Nat) : Int) := by
        have h0 := Int.ofNat_inj.mpr hC2
        simp [Int.natCast_mul] at h0 ⊢
        omega
      have hmul : ((N * (N - 1) : Nat) : Int) = (N : Int) * ((N - 1 : Nat) : Int) := Int.natCast_mul N (N - 1)
      omega
    have hNm1 : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by omega
    rw [h4, hNm1] at hSpec
    -- `16 * N + 4 * N * (N - 1) = 4 * N * N + 12 * N`
    have hL : 16 * (N : Int) + 4 * ((N : Int) * ((N : Int) - 1)) =
              4 * ((N : Int) * (N : Int)) + 12 * (N : Int) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_sub]
      omega
    rw [hL] at hSpec
    have hD1 : 4 * ((N : Int) * (N : Int)) + 12 * (N : Int) ≤
               D * (4 * ((N : Int) * (N : Int)) + 12 * (N : Int)) := by
      have hnn : 0 ≤ 4 * ((N : Int) * (N : Int)) + 12 * (N : Int) := by
        have hsq : 0 ≤ (N : Int) * (N : Int) := Int.mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg N)
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ D) hnn
      simpa using hmul
    have hpN_mul : p1 * (N : Int) ≤ (N : Int) * (N : Int) :=
      Int.mul_le_mul_of_nonneg_right hpN (Int.natCast_nonneg N)
    have hNsq : 5 * (N : Int) ≤ (N : Int) * (N : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega : (5 : Int) ≤ (N : Int)) (Int.natCast_nonneg N)
    omega

-- Degree-2 AARA LP for `allPairs`:
-- Variables `x = [q0, p1, p2]`:
--   (0) outer frame `q0 + p1 ≥ 16`
--   (1) inner peak  `p1 + p2 ≥ 16`
--   (2) inner net   `p2 ≥ 8`
-- Objective: minimize `q0 + p1 + p2` (or weighted `q0 + p1 + 2 p2` favoring degree-2 tightness).
-- Notice with `c = [1, 1, 2]`:
--   - `q0 + p1 ≥ 16` (dual `y_0 = 1`)
--   - `p2 ≥ 8`       (dual `y_2 = 2`)
--   - `y^T A = [1, 1, 2] = c`, `y^T b = 16 + 16 = 32`
--   - Primal `[0, 16, 8]` satisfies `q0 + p1 = 16`, `p1 + p2 = 24 ≥ 16`, `p2 = 8`, obj = `16 + 16 = 32`!
def allPairsDeg2A : Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | _, _           => 0

def allPairsDeg2B : Fin 3 → Int
  | ⟨0, _⟩ => 16
  | ⟨1, _⟩ => 16
  | ⟨2, _⟩ => 8

def allPairsDeg2C : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2

def allPairsDeg2Primal : Fin 3 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 16
  | ⟨2, _⟩ => 8

def allPairsDeg2Dual : Fin 3 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2

/-- **Theorem 6.6 (`allPairs` Degree-2 Exact Global LP Optimality Certificate):**
    `(q0, p1, p2) = (0, 16, 8)` is certified globally optimal via `checkDualOptCert_sound`. -/
theorem allPairs_degree2_lp_optimal :
    IsOptimal allPairsDeg2A allPairsDeg2B allPairsDeg2C 1 allPairsDeg2Primal :=
  checkDualOptCert_sound allPairsDeg2A allPairsDeg2B allPairsDeg2C
    1 allPairsDeg2Primal 1 allPairsDeg2Dual (by decide)

-- ----------------------------------------------------------------------------
-- 6.4 Witness 4: Bivariate Dynamic Graph Filter `filterGraph` (`Graph^{V,E} → Graph^{V,E}`)
--     Certified Bound `64 + 16 V + 8 E` + Sequential Scratch Reuse + Dual LP Optimality
-- ----------------------------------------------------------------------------

/-- Operational resource trace of a two-pass packed `#1/#2` graph filter:
    1. Emit `16B` packed graph header into caller's DPS cursor.
    2. Vertex pass (inside `48B` scratch frame, popped afterward!): for each of `V` vertices,
       dynamically keep (`16B` DPS) or drop (`0B`).
    3. Edge pass (inside `32B` scratch frame, popped afterward!): for each of `E` edges,
       dynamically keep (`8B` DPS) or drop (`0B`). -/
def evalFilterGraph (predV predE : Nat → Bool) (V E : Nat) : ResTrace :=
  let hdr := ResTrace.alloc 16
  let vPass := ResTrace.scoped 48
                 (evalCmd (fun _ i => predV i) (.foldList 0 (.dynBranch 0 (.dpsEmit 16) .nop)) V)
  let ePass := ResTrace.scoped 32
                 (evalCmd (fun _ i => predE i) (.foldList 0 (.dynBranch 0 (.dpsEmit 8) .nop)) E)
  hdr.seq (vPass.seq ePass)

private theorem fold_filter_exact_bound (elemBytes : Nat) (pred : Nat → Bool) (n : Nat) :
    (evalCmd (fun _ i => pred i) (.foldList 0 (.dynBranch 0 (.dpsEmit elemBytes) .nop)) n).hwm =
      (elemBytes : Int) * (filterCount pred n : Int) ∧
    (evalCmd (fun _ i => pred i) (.foldList 0 (.dynBranch 0 (.dpsEmit elemBytes) .nop)) n).net =
      (elemBytes : Int) * (filterCount pred n : Int) := by
  simp only [evalCmd]
  induction n with
  | zero =>
    simp [evalFold, ResTrace.empty, filterCount]
  | succ m ih =>
    rcases ih with ⟨ihh, ihn⟩
    simp only [evalFold, filterCount, ResTrace.scoped, ResTrace.seq]
    rw [ihh, ihn]
    split
    · -- keep (`dpsEmit elemBytes`)
      simp only [ResTrace.alloc]
      have hmul : (elemBytes : Int) * ((filterCount pred m + 1 : Nat) : Int) =
                  (elemBytes : Int) * (filterCount pred m : Int) + (elemBytes : Int) := by
        have hc : ((filterCount pred m + 1 : Nat) : Int) = (filterCount pred m : Int) + 1 := by omega
        rw [hc, Int.mul_add, Int.mul_one]
      have hnn : 0 ≤ (elemBytes : Int) * (filterCount pred m : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      exact ⟨by omega, by omega⟩
    · -- drop (`nop`)
      simp only [ResTrace.empty, Nat.add_zero]
      have hnn : 0 ≤ (elemBytes : Int) * (filterCount pred m : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      exact ⟨by omega, by omega⟩

/-- **Theorem 6.7 (`filterGraph` Bivariate AARA Bound & Sized-Type Preservation):**
    For ANY graph `(V, E)` and ANY dynamic vertex/edge predicates `predV, predE`:
    1. Output sizes satisfy `V' ≤ V` and `E' ≤ E` (`Graph^{V', E'} <: Graph^{V, E}`).
    2. Exact retained DPS bytes = `16 + 16 · V' + 8 · E' ≤ 16 + 16 · V + 8 · E`.
    3. Peak stack high-water-mark `≤ phiGraph 64 16 0 8 0 V E = 64 + 16 · V + 8 · E`
       (note `64 = 16 + max(48, 32)`, reusing vertex-pass scratch during edge pass!). -/
theorem filterGraph_bivariate_certified (predV predE : Nat → Bool) (V E : Nat) :
    filterCount predV V ≤ V ∧
    filterCount predE E ≤ E ∧
    (evalFilterGraph predV predE V E).net =
      16 + 16 * (filterCount predV V : Int) + 8 * (filterCount predE E : Int) ∧
    (evalFilterGraph predV predE V E).hwm ≤ phiGraph 64 16 0 8 0 V E := by
  have hV := sized_filter_preserves_bound predV V
  have hE := sized_filter_preserves_bound predE E
  have hv := fold_filter_exact_bound 16 predV V
  have he := fold_filter_exact_bound 8 predE E
  refine ⟨hV, hE, ?_, ?_⟩
  · simp only [evalFilterGraph, ResTrace.alloc, ResTrace.scoped, ResTrace.seq]
    rw [hv.2, he.2]
    omega
  · simp only [evalFilterGraph, ResTrace.alloc, ResTrace.scoped, ResTrace.seq, phiGraph]
    rw [hv.1, hv.2, he.1]
    have hV_le : (filterCount predV V : Int) ≤ (V : Int) := Int.ofNat_le.mpr hV
    have hE_le : (filterCount predE E : Int) ≤ (E : Int) := Int.ofNat_le.mpr hE
    omega

-- Bivariate LP optimality for `filterGraph`:
-- Variables `x = [q0, pV, pE]`, constraints:
--   (0) `q0 ≥ 16 + 48 = 64` (header + vertex scratch)
--   (1) `q0 ≥ 16 + 32 = 48` (header + edge scratch)
--   (2) `pV ≥ 16`
--   (3) `pE ≥ 8`
-- Objective: minimize `q0 + pV + pE`.
def filterGraphA : Fin 4 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | _, _           => 0

def filterGraphB : Fin 4 → Int
  | ⟨0, _⟩ => 64
  | ⟨1, _⟩ => 48
  | ⟨2, _⟩ => 16
  | ⟨3, _⟩ => 8

def filterGraphC : Fin 3 → Int
  | _ => 1

def filterGraphPrimal : Fin 3 → Int
  | ⟨0, _⟩ => 64
  | ⟨1, _⟩ => 16
  | ⟨2, _⟩ => 8

def filterGraphDual : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- **Theorem 6.8 (`filterGraph` Bivariate Dual LP Optimality Certificate):**
    `(q0, pV, pE) = (64, 16, 8)` is globally optimal via `checkDualOptCert_sound`. -/
theorem filterGraph_lp_optimal :
    IsOptimal filterGraphA filterGraphB filterGraphC 1 filterGraphPrimal :=
  checkDualOptCert_sound filterGraphA filterGraphB filterGraphC
    1 filterGraphPrimal 1 filterGraphDual (by decide)

-- ----------------------------------------------------------------------------
-- 6.5 Witness 5: Genuine Non-Unit Denominator (`D = 3`) Rational LP Optimality
--     Proving Rational AARA (`ℚ`) Strictly Beats Integer Potentials (`ℤ`)!
-- ----------------------------------------------------------------------------

-- System: `2 x0 + x1 ≥ 1`, `x0 + 2 x1 ≥ 1`, `x0, x1 ≥ 0`, minimize `x0 + x1`.
-- Unique rational optimum: `x0 = 1/3, x1 = 1/3`, objective = `2/3` (`Dp = 3, Dd = 3`).
-- Any integer feasible `(x0, x1) ∈ ℕ²` has `x0 + x1 ≥ 1 > 2/3`!
def fracLpA : Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 2

def fracLpB : Fin 2 → Int := fun _ => 1
def fracLpC : Fin 2 → Int := fun _ => 1
def fracLpPrimal : Fin 2 → Int := fun _ => 1   -- represents `(1/3, 1/3)` with `Dp = 3`
def fracLpDual   : Fin 2 → Int := fun _ => 1   -- represents `(1/3, 1/3)` with `Dd = 3`

/-- **Theorem 6.9 (Genuine Fractional `D = 3` LP Optimality Strictly Beating All Integer Solutions):**
    Certifies `x = (1/3, 1/3)` (`Dp = 3, Dd = 3`) as globally optimal over `ℚ` with objective `2/3`,
    and proves every integer feasible solution `(D = 1)` has objective `≥ 1 > 2/3`. -/
theorem fractional_lp_strictly_beats_integer :
    IsOptimal fracLpA fracLpB fracLpC 3 fracLpPrimal ∧
    ∀ (x : Fin 2 → Int), PrimalFeasible fracLpA fracLpB 1 x →
      1 ≤ sumFin (fun j => fracLpC j * x j) := by
  constructor
  · exact checkDualOptCert_sound fracLpA fracLpB fracLpC 3 fracLpPrimal 3 fracLpDual (by decide)
  · intro x ⟨_, hx_nn, hAx⟩
    have h0 := hAx ⟨0, by decide⟩
    have h1 := hAx ⟨1, by decide⟩
    have hx0 := hx_nn ⟨0, by decide⟩
    have hx1 := hx_nn ⟨1, by decide⟩
    simp only [fracLpA, fracLpB, fracLpC, sumFin, Fin.castSucc, Fin.castAdd, Fin.castLE] at h0 h1 ⊢
    omega

-- ----------------------------------------------------------------------------
-- 6.6 Computable Verified AARA Annotation Checker (`verifyAaraAnnot`) +
--     Degree-3 Cubic Nested Loop Witness (`allTriplesCmd`, `C(n, 3)`)
-- ----------------------------------------------------------------------------

/-- Proof-carrying annotated AARA derivation tree of degree `d + 1`.
    A compiler / external LP solver produces an `AaraAnnot d`; Lean's kernel
    verifies every linear inequality in `Bool` via `verifyAaraAnnot` and lifts it
    to `AaraTyped` + `aara_soundness` via `verifyAaraAnnot_sound`! -/
inductive AaraAnnot (d : Nat) where
  | aNop        : (q : Int) → (p : Fin (d + 1) → Int) → AaraAnnot d
  | aDpsEmit    : (q : Int) → (p : Fin (d + 1) → Int) → (k : Nat) → AaraAnnot d
  | aScoped     : (k : Nat) → (body : AaraAnnot d) → AaraAnnot d
  | aSeq        : (a₁ a₂ : AaraAnnot d) → AaraAnnot d
  | aDynBranch  : (id : Nat) → (a₁ a₂ : AaraAnnot d) → AaraAnnot d
  | aWeaken     : (q₂ : Int) → (p₂ : Fin (d + 1) → Int) → (a : AaraAnnot d) →
                  (q₂' : Int) → (p₂' : Fin (d + 1) → Int) → AaraAnnot d
  | aFrame      : (r : Fin (d + 1) → Int) → (a : AaraAnnot d) → AaraAnnot d
  | aFoldList   : (q q' s : Int) → (p pOut : Fin (d + 1) → Int) →
                  (frame : Nat) → (step : AaraAnnot d) → AaraAnnot d

def AaraAnnot.erase {d : Nat} : AaraAnnot d → AaraCmd
  | .aNop _ _               => .nop
  | .aDpsEmit _ _ k         => .dpsEmit k
  | .aScoped k b            => .scopedFrame k b.erase
  | .aSeq a₁ a₂             => .seq a₁.erase a₂.erase
  | .aDynBranch id a₁ a₂    => .dynBranch id a₁.erase a₂.erase
  | .aWeaken _ _ a _ _      => a.erase
  | .aFrame _ a             => a.erase
  | .aFoldList _ _ _ _ _ f st => .foldList f st.erase

def AaraAnnot.inQ {d : Nat} (D : Int) : AaraAnnot d → Int
  | .aNop q _               => q
  | .aDpsEmit q _ _         => q
  | .aScoped k b            => D * (k : Int) + b.inQ D
  | .aSeq a₁ _              => a₁.inQ D
  | .aDynBranch _ a₁ _      => a₁.inQ D
  | .aWeaken q₂ _ _ _ _     => q₂
  | .aFrame _ a             => a.inQ D
  | .aFoldList q _ _ _ _ _ _ => q

def AaraAnnot.inP {d : Nat} : AaraAnnot d → (Fin (d + 1) → Int)
  | .aNop _ p               => p
  | .aDpsEmit _ p _         => p
  | .aScoped _ b            => b.inP
  | .aSeq a₁ _              => a₁.inP
  | .aDynBranch _ a₁ _      => a₁.inP
  | .aWeaken _ p₂ _ _ _     => p₂
  | .aFrame r a             => fun k => a.inP k + r k
  | .aFoldList _ _ _ p _ _ _ => p

def AaraAnnot.outQ {d : Nat} (D : Int) : AaraAnnot d → Int
  | .aNop q _               => q
  | .aDpsEmit q _ k         => q - D * (k : Int)
  | .aScoped k b            => D * (k : Int) + b.outQ D
  | .aSeq _ a₂              => a₂.outQ D
  | .aDynBranch _ a₁ _      => a₁.outQ D
  | .aWeaken _ _ _ q₂' _    => q₂'
  | .aFrame _ a             => a.outQ D
  | .aFoldList _ q' _ _ _ _ _ => q'

def AaraAnnot.outP {d : Nat} : AaraAnnot d → (Fin (d + 1) → Int)
  | .aNop _ p               => p
  | .aDpsEmit _ p _         => p
  | .aScoped _ b            => b.outP
  | .aSeq _ a₂              => a₂.outP
  | .aDynBranch _ a₁ _      => a₁.outP
  | .aWeaken _ _ _ _ p₂'    => p₂'
  | .aFrame r a             => fun k => a.outP k + r k
  | .aFoldList _ _ _ _ pOut _ _ => pOut

/-- Computable `Bool` verifier for an annotated degree-`(d+1)` AARA derivation. -/
def verifyAaraAnnot {d : Nat} (D : Int) : AaraAnnot d → Bool
  | .aNop q p =>
      decide (0 ≤ q) && allFin (fun k => decide (0 ≤ p k))
  | .aDpsEmit q p k =>
      decide (D * (k : Int) ≤ q) && allFin (fun j => decide (0 ≤ p j))
  | .aScoped _ b =>
      verifyAaraAnnot D b
  | .aSeq a₁ a₂ =>
      verifyAaraAnnot D a₁ && verifyAaraAnnot D a₂ &&
      decide (a₁.outQ D = a₂.inQ D) &&
      allFin (fun k => decide (a₁.outP k = a₂.inP k))
  | .aDynBranch _ a₁ a₂ =>
      verifyAaraAnnot D a₁ && verifyAaraAnnot D a₂ &&
      decide (a₁.inQ D = a₂.inQ D) &&
      decide (a₁.outQ D = a₂.outQ D) &&
      allFin (fun k => decide (a₁.inP k = a₂.inP k)) &&
      allFin (fun k => decide (a₁.outP k = a₂.outP k))
  | .aWeaken q₂ p₂ a q₂' p₂' =>
      verifyAaraAnnot D a &&
      decide (a.inQ D ≤ q₂) &&
      allFin (fun k => decide (a.inP k ≤ p₂ k)) &&
      decide (q₂' ≤ a.outQ D) &&
      allFin (fun k => decide (p₂' k ≤ a.outP k)) &&
      decide (0 ≤ q₂') &&
      allFin (fun k => decide (0 ≤ p₂' k))
  | .aFrame r a =>
      verifyAaraAnnot D a && allFin (fun k => decide (0 ≤ r k))
  | .aFoldList q q' s p pOut frame step =>
      verifyAaraAnnot D step &&
      decide (0 ≤ q) && decide (0 ≤ q') && decide (q' ≤ q) && decide (0 ≤ s) &&
      decide (D * (frame : Int) ≤ q + p ⟨0, Nat.zero_lt_succ d⟩) &&
      decide (step.inQ D = q + p ⟨0, Nat.zero_lt_succ d⟩ - D * (frame : Int)) &&
      allFin (fun k => decide (step.inP k = shiftPoly p k)) &&
      decide (step.outQ D = q + s) &&
      allFin (fun k => decide (step.outP k = p k)) &&
      allFin (fun k => decide (0 ≤ pOut k)) &&
      decide (pOut ⟨0, Nat.zero_lt_succ d⟩ ≤ D * (frame : Int) + s) &&
      allFin (fun k => decide (shiftPoly pOut k ≤ pOut k))

/-- **Theorem 6.10 (Proof-Carrying AARA Verifier Soundness — Arbitrary Degree `d + 1`):**
    If `verifyAaraAnnot D a = true`, then `a.erase` is provably well-typed in `AaraTyped`
    (and hence satisfies `aara_soundness` for ALL input sizes `n` and ALL dynamic oracles)! -/
theorem verifyAaraAnnot_sound {d : Nat} (D : Int) (a : AaraAnnot d)
    (h : verifyAaraAnnot D a = true) :
    AaraTyped D (a.inQ D) a.inP a.erase (a.outQ D) a.outP := by
  induction a with
  | aNop q p =>
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
    exact AaraTyped.tNop h.1 h.2
  | aDpsEmit q p k =>
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
    exact AaraTyped.tDpsEmit h.1 h.2
  | aScoped k b ih =>
    exact AaraTyped.tScopedFrame (ih h)
  | aSeq a₁ a₂ ih₁ ih₂ =>
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
    have h₁ := ih₁ h.1.1.1
    have h₂ := ih₂ h.1.1.2
    have hq : a₁.outQ D = a₂.inQ D := h.1.2
    have hp : a₁.outP = a₂.inP := funext h.2
    rw [← hq, ← hp] at h₂
    exact AaraTyped.tSeq h₁ h₂
  | aDynBranch id a₁ a₂ ih₁ ih₂ =>
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
    have h₁ := ih₁ h.1.1.1.1.1
    have h₂ := ih₂ h.1.1.1.1.2
    have hqi : a₁.inQ D = a₂.inQ D := h.1.1.1.2
    have hqo : a₁.outQ D = a₂.outQ D := h.1.1.2
    have hpi : a₁.inP = a₂.inP := funext h.1.2
    have hpo : a₁.outP = a₂.outP := funext h.2
    rw [← hqi, ← hqo, ← hpi, ← hpo] at h₂
    exact AaraTyped.tDynBranch h₁ h₂
  | aWeaken q₂ p₂ a q₂' p₂' ih =>
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
    exact AaraTyped.tWeaken (ih h.1.1.1.1.1.1) h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  | aFrame r a ih =>
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
    exact AaraTyped.tFramePoly (ih h.1) h.2
  | aFoldList q q' s p pOut frame step ih =>
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
    have hSt := ih h.1.1.1.1.1.1.1.1.1.1.1.1
    have hq0 : 0 ≤ q := h.1.1.1.1.1.1.1.1.1.1.1.2
    have hq'NN : 0 ≤ q' := h.1.1.1.1.1.1.1.1.1.1.2
    have hq' : q' ≤ q := h.1.1.1.1.1.1.1.1.1.2
    have hs : 0 ≤ s := h.1.1.1.1.1.1.1.1.2
    have hFr : D * (frame : Int) ≤ q + p ⟨0, Nat.zero_lt_succ d⟩ := h.1.1.1.1.1.1.1.2
    have hSiQ : step.inQ D = q + p ⟨0, Nat.zero_lt_succ d⟩ - D * (frame : Int) := h.1.1.1.1.1.1.2
    have hSiP : step.inP = shiftPoly p := funext h.1.1.1.1.1.2
    have hSoQ : step.outQ D = q + s := h.1.1.1.1.2
    have hSoP : step.outP = p := funext h.1.1.1.2
    have hpONN : ∀ k, 0 ≤ pOut k := h.1.1.2
    have hpO0 : pOut ⟨0, Nat.zero_lt_succ d⟩ ≤ D * (frame : Int) + s := h.1.2
    have hpOS : ∀ k, shiftPoly pOut k ≤ pOut k := h.2
    rw [hSiQ, hSiP, hSoQ, hSoP] at hSt
    exact AaraTyped.tFoldList hq0 hq'NN hq' hs hFr hSt hpONN hpO0 hpOS

/-- **Theorem 6.10b (Proof-Carrying AARA Verifier Completeness):**
    Every well-typed `AaraTyped D q p c q' p'` reifies to an explicit `AaraAnnot d`
    accepted by `verifyAaraAnnot D` with identical erasure and potential boundaries. -/
theorem verifyAaraAnnot_complete {d : Nat} {D : Int}
    {q q' : Int} {p p' : Fin (d + 1) → Int} {c : AaraCmd}
    (hTy : AaraTyped D q p c q' p') :
    ∃ a : AaraAnnot d,
      a.erase = c ∧ a.inQ D = q ∧ a.inP = p ∧ a.outQ D = q' ∧ a.outP = p' ∧
      verifyAaraAnnot D a = true := by
  induction hTy with
  | @tNop q p hq hp =>
    refine ⟨.aNop q p, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff]
    exact ⟨hq, hp⟩
  | @tDpsEmit q p k hq hp =>
    refine ⟨.aDpsEmit q p k, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff]
    exact ⟨hq, hp⟩
  | @tScopedFrame _ _ _ _ k _ _ ih =>
    rcases ih with ⟨a, her, hiq, hip, hoq, hop, hv⟩
    refine ⟨.aScoped k a, ?_, ?_, ?_, ?_, ?_, hv⟩
    · simp [AaraAnnot.erase, her]
    · simp [AaraAnnot.inQ, hiq]
    · exact hip
    · simp [AaraAnnot.outQ, hoq]
    · exact hop
  | tSeq _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, her₁, hiq₁, hip₁, hoq₁, hop₁, hv₁⟩
    rcases ih₂ with ⟨a₂, her₂, hiq₂, hip₂, hoq₂, hop₂, hv₂⟩
    refine ⟨.aSeq a₁ a₂, ?_, hiq₁, hip₁, hoq₂, hop₂, ?_⟩
    · simp [AaraAnnot.erase, her₁, her₂]
    · simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff]
      exact ⟨⟨⟨hv₁, hv₂⟩, by rw [hoq₁, hiq₂]⟩, fun k => by rw [hop₁, hip₂]⟩
  | @tDynBranch _ _ _ _ id _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, her₁, hiq₁, hip₁, hoq₁, hop₁, hv₁⟩
    rcases ih₂ with ⟨a₂, her₂, hiq₂, hip₂, hoq₂, hop₂, hv₂⟩
    refine ⟨.aDynBranch id a₁ a₂, ?_, hiq₁, hip₁, hoq₁, hop₁, ?_⟩
    · simp [AaraAnnot.erase, her₁, her₂]
    · simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff]
      exact ⟨⟨⟨⟨⟨hv₁, hv₂⟩, by rw [hiq₁, hiq₂]⟩, by rw [hoq₁, hoq₂]⟩,
              fun k => by rw [hip₁, hip₂]⟩, fun k => by rw [hop₁, hop₂]⟩
  | @tWeaken _ q₂ _ q₂' _ p₂ _ p₂' _ _ hqIn hpIn hqOut hpOut hqOutNN hpOutNN ih =>
    rcases ih with ⟨a, her, hiq, hip, hoq, hop, hv⟩
    refine ⟨.aWeaken q₂ p₂ a q₂' p₂', her, rfl, rfl, rfl, rfl, ?_⟩
    simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff]
    refine ⟨⟨⟨⟨⟨⟨hv, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hqOutNN⟩, hpOutNN⟩
    · rw [hiq]; exact hqIn
    · intro k; rw [hip]; exact hpIn k
    · rw [hoq]; exact hqOut
    · intro k; rw [hop]; exact hpOut k
  | @tFramePoly _ _ _ _ r _ _ hr ih =>
    rcases ih with ⟨a, her, hiq, hip, hoq, hop, hv⟩
    refine ⟨.aFrame r a, her, hiq, ?_, hoq, ?_, ?_⟩
    · funext k; simp [AaraAnnot.inP, hip]
    · funext k; simp [AaraAnnot.outP, hop]
    · simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff]
      exact ⟨hv, hr⟩
  | @tFoldList q q' s p pOut frame _ hq0 hq'NN hq' hs hFrame _ hpOutNN hpOut0 hpOutShift ih =>
    rcases ih with ⟨a, her, hiq, hip, hoq, hop, hv⟩
    refine ⟨.aFoldList q q' s p pOut frame a, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · simp [AaraAnnot.erase, her]
    · simp only [verifyAaraAnnot, Bool.and_eq_true, decide_eq_true_eq, allFin_iff]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hq0⟩, hq'NN⟩, hq'⟩, hs⟩, hFrame⟩, hiq⟩,
              fun k => by rw [hip]⟩, hoq⟩, fun k => by rw [hop]⟩, hpOutNN⟩, hpOut0⟩, hpOutShift⟩

/-- Degree-3 potential vector `[p1, p2, p3] : Fin 3 → Int`. -/
def vec3 (a b c : Int) : Fin 3 → Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

theorem phiPoly_vec3 (a b c : Int) (n : Nat) :
    phiPoly (vec3 a b c) n = a * (n : Int) + b * (choose n 2 : Int) + c * (choose n 3 : Int) := by
  simp [phiPoly, sumFin, vec3, choose_one]

/-- Degree-3 cubic nested loop (`allTriples`): emits `4B` per unordered triple `C(n, 3)`
    with nested call frames `8B` / `8B` / `4B`. -/
def allTriplesCmd : AaraCmd :=
  .foldList 8 (.foldList 8 (.foldList 4 (.dpsEmit 4)))

/-- Proof-carrying degree-3 annotation for `allTriplesCmd`:
    - innermost `foldList 4 (dpsEmit 4)`: `[8, 0, 0] → [4, 0, 0]`
    - middle `foldList 8 (...)`:          `[8, 4, 0] → [8, 0, 0]` (shifted `[12, 4, 0] = [8, 0, 0] + [4, 4, 0]`)
    - outer `foldList 8 (...)`:           `[8, 4, 4] → [8, 0, 0]` (shifted `[12, 8, 4] = [8, 4, 0] + [4, 4, 4]`,
                                          wait: frame `[0, 0, 4]` on `[8, 4, 0] → [8, 0, 0]` maps `[8, 4, 4] → [8, 0, 4]`;
                                          even cleaner: middle `[12, 4, 0] → [8, 0, 0]` with `s = 4` and frame `[0, 4, 4]` maps
                                          `[12, 8, 4] → [8, 4, 4]`!!). -/
def allTriplesAnnot : AaraAnnot 2 :=
  -- Middle step: `shiftPoly [12, 4, 0] = [16, 4, 0]`; innerLoop framed by `[8, 4, 0]` maps `[16, 4, 0] → [12, 4, 0]`,
  -- with `qStepIn = 0 + 12 - 8 = 4`, `s = 4`, so `innerLoop` runs at `q = 4`:
  let innerEmitQ4 :=
    AaraAnnot.aWeaken 8 (shiftPoly (vec3 8 0 0))
      (AaraAnnot.aDpsEmit 8 (vec3 8 0 0) 4)
      4 (vec3 8 0 0)
  let innerLoopQ4 :=
    AaraAnnot.aFoldList 4 4 0 (vec3 8 0 0) (vec3 4 0 0) 4 innerEmitQ4
  let midStep :=
    AaraAnnot.aWeaken 4 (shiftPoly (vec3 12 4 0))
      (AaraAnnot.aFrame (vec3 8 4 0) innerLoopQ4)
      4 (vec3 12 4 0)
  let midLoop :=
    AaraAnnot.aFoldList 0 0 4 (vec3 12 4 0) (vec3 12 0 0) 8 midStep
  -- Outer step: `p = [8, 4, 4]`, `shiftPoly [8, 4, 4] = [12, 8, 4]`;
  -- `midLoop` framed by `[0, 4, 4]` maps `[12, 8, 4] → [12, 4, 4]`, weakened to `[8, 4, 4]`!
  let outerStep :=
    AaraAnnot.aWeaken 0 (shiftPoly (vec3 8 4 4))
      (AaraAnnot.aFrame (vec3 0 4 4) midLoop)
      0 (vec3 8 4 4)
  AaraAnnot.aFoldList 0 0 0 (vec3 8 4 4) (vec3 8 0 0) 8 outerStep

/-- **Theorem 6.11 (Degree-3 Cubic AARA Soundness Certified by Kernel `decide`):**
    For ALL `n : Nat` and ALL oracles, the 3-level nested loop `allTriplesCmd`
    satisfies `hwm ≤ 8 n + 4 C(n, 2) + 4 C(n, 3)` and `net ≤ 4 C(n, 2) + 4 C(n, 3)` —
    automatically certified by `verifyAaraAnnot_sound` + `by decide`! -/
theorem allTriples_degree3_certified :
    AaraTyped 1 (d := 2) 0 (vec3 8 4 4) allTriplesCmd 0 (vec3 8 0 0) ∧
    ∀ oracle n,
      (evalCmd oracle allTriplesCmd n).hwm ≤
        8 * (n : Int) + 4 * (choose n 2 : Int) + 4 * (choose n 3 : Int) ∧
      (evalCmd oracle allTriplesCmd n).net ≤
        4 * (choose n 2 : Int) + 4 * (choose n 3 : Int) := by
  have hTy : AaraTyped 1 (d := 2) 0 (vec3 8 4 4) allTriplesCmd 0 (vec3 8 0 0) :=
    verifyAaraAnnot_sound 1 allTriplesAnnot (by decide)
  refine ⟨hTy, ?_⟩
  intro oracle n
  have hS := aara_soundness (by decide : (0 : Int) < 1) hTy oracle n
  rw [phiPoly_vec3, phiPoly_vec3] at hS
  rcases hS with ⟨hSh, hSn⟩
  exact ⟨by omega, by omega⟩

-- ----------------------------------------------------------------------------
-- 6.7 Operational Fixed-Capacity LIFO Stack Machine & Sharp OOM-Freedom Theorem
--     (Operational Bridge to Brique 1 `ZcRegionStack` / `EvalRes.oom`)
-- ----------------------------------------------------------------------------

/-- Result of executing on a fixed-capacity LIFO stack (`cap` bytes total). -/
inductive StackRes where
  | ok  : (live : Nat) → StackRes
  | oom : StackRes
  deriving DecidableEq, Repr

/-- Non-negativity of net retained DPS bytes for every `AaraCmd`. -/
theorem evalCmd_net_nonneg (oracle : Nat → Nat → Bool) (c : AaraCmd) (n : Nat) :
    0 ≤ (evalCmd oracle c n).net := by
  induction c generalizing n with
  | nop => exact Int.le_refl 0
  | dpsEmit k => exact Int.natCast_nonneg k
  | scopedFrame _ _ ih => exact ih n
  | seq _ _ ih₁ ih₂ =>
    simp only [evalCmd, ResTrace.seq]
    have h1 := ih₁ n
    have h2 := ih₂ n
    omega
  | dynBranch _ _ _ ih₁ ih₂ =>
    simp only [evalCmd]
    split
    · exact ih₁ n
    · exact ih₂ n
  | foldList _ _ ih =>
    simp only [evalCmd]
    induction n with
    | zero => exact Int.le_refl 0
    | succ m ihm =>
      simp only [evalFold, ResTrace.scoped, ResTrace.seq]
      have h1 := ih m
      omega

/-- Concrete fixed-capacity LIFO stack evaluator for `foldList` (explicit OOM check on push). -/
def evalStackFold (stepExec : Nat → Nat → StackRes) (cap frame : Nat) : Nat → Nat → StackRes
  | 0, live => if live ≤ cap then .ok live else .oom
  | m + 1, live =>
    if live + frame ≤ cap then
      match stepExec m (live + frame) with
      | .oom => .oom
      | .ok live₁ =>
        match evalStackFold stepExec cap frame m live₁ with
        | .oom => .oom
        | .ok live₂ => .ok (live₂ - frame)
    else .oom

/-- Concrete fixed-capacity LIFO stack evaluator mirroring Brique 1's `ZcRegionStack`:
    every `dpsEmit k` and `scopedFrame k` explicitly checks `live + k ≤ cap`, returning
    `.oom` on overflow and reclaiming `k` bytes upon exiting `scopedFrame`. -/
def evalStack (cap : Nat) (oracle : Nat → Nat → Bool) : AaraCmd → Nat → Nat → StackRes
  | .nop, _, live => if live ≤ cap then .ok live else .oom
  | .dpsEmit k, _, live => if live + k ≤ cap then .ok (live + k) else .oom
  | .scopedFrame k body, n, live =>
    if live + k ≤ cap then
      match evalStack cap oracle body n (live + k) with
      | .oom => .oom
      | .ok live' => .ok (live' - k)
    else .oom
  | .seq c₁ c₂, n, live =>
    match evalStack cap oracle c₁ n live with
    | .oom => .oom
    | .ok live₁ => evalStack cap oracle c₂ n live₁
  | .dynBranch id c₁ c₂, n, live =>
    if oracle id n then evalStack cap oracle c₁ n live
    else evalStack cap oracle c₂ n live
  | .foldList frame step, n, live =>
    evalStackFold (fun m lv => evalStack cap oracle step m lv) cap frame n live

/-- **Theorem 6.12 (Exact Operational Characterization of Fixed-Capacity LIFO Stack Execution):**
    For EVERY command `c`, EVERY oracle, EVERY input size `n`, EVERY capacity `cap`,
    and EVERY initial stack depth `live`:
    1. If `live + hwm ≤ cap`, then `evalStack` NEVER returns `.oom` and exits with exact
       live bytes `live + net.toNat ≤ cap`.
    2. Conversely (exact sharpness!), if `cap < live + hwm`, then `evalStack` returns `.oom`. -/
theorem evalStack_iff_hwm (cap : Nat) (oracle : Nat → Nat → Bool) (c : AaraCmd) :
    ∀ (n live : Nat),
      ((live : Int) + (evalCmd oracle c n).hwm ≤ (cap : Int) →
        evalStack cap oracle c n live = .ok (live + (evalCmd oracle c n).net.toNat) ∧
        live + (evalCmd oracle c n).net.toNat ≤ cap) ∧
      ((cap : Int) < (live : Int) + (evalCmd oracle c n).hwm →
        evalStack cap oracle c n live = .oom) := by
  induction c with
  | nop =>
    intro n live
    simp only [evalCmd, ResTrace.empty, evalStack]
    constructor
    · intro hle
      have h : live ≤ cap := by omega
      simp [h]
    · intro hgt
      have h : ¬ (live ≤ cap) := by omega
      simp [h]
  | dpsEmit k =>
    intro n live
    simp only [evalCmd, ResTrace.alloc, evalStack]
    constructor
    · intro hle
      have h : live + k ≤ cap := by omega
      simp [h]
    · intro hgt
      have h : ¬ (live + k ≤ cap) := by omega
      simp [h]
  | scopedFrame k body ih =>
    intro n live
    have hwf := evalCmd_wf oracle n body
    have hnn := evalCmd_net_nonneg oracle body n
    have hsub := ih n (live + k)
    simp only [evalCmd, ResTrace.scoped, evalStack]
    constructor
    · intro hle
      have hk : live + k ≤ cap := by rcases hwf with ⟨h0, _⟩; omega
      simp only [hk, ↓reduceIte]
      have hbody := hsub.1 (by omega)
      rw [hbody.1]
      dsimp only
      refine ⟨by congr 1; omega, ?_⟩
      rcases hwf with ⟨_, hnh⟩
      omega
    · intro hgt
      by_cases hk : live + k ≤ cap
      · simp only [hk, ↓reduceIte]
        have hoom := hsub.2 (by omega)
        rw [hoom]
      · simp only [hk, ↓reduceIte]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro n live
    have hwf₁ := evalCmd_wf oracle n c₁
    have hwf₂ := evalCmd_wf oracle n c₂
    have hnn₁ := evalCmd_net_nonneg oracle c₁ n
    have hnn₂ := evalCmd_net_nonneg oracle c₂ n
    simp only [evalCmd, ResTrace.seq, evalStack]
    constructor
    · intro hle
      have h1 := (ih₁ n live).1 (by omega)
      rw [h1.1]
      dsimp only
      have h2 := (ih₂ n (live + (evalCmd oracle c₁ n).net.toNat)).1 (by omega)
      rw [h2.1]
      refine ⟨by congr 1; omega, ?_⟩
      omega
    · intro hgt
      by_cases h1le : (live : Int) + (evalCmd oracle c₁ n).hwm ≤ (cap : Int)
      · have h1 := (ih₁ n live).1 h1le
        rw [h1.1]
        dsimp only
        have h2 := (ih₂ n (live + (evalCmd oracle c₁ n).net.toNat)).2 (by omega)
        exact h2
      · have h1 := (ih₁ n live).2 (by omega)
        rw [h1]
  | dynBranch id c₁ c₂ ih₁ ih₂ =>
    intro n live
    simp only [evalCmd, evalStack]
    split
    · exact ih₁ n live
    · exact ih₂ n live
  | foldList frame step ihStep =>
    intro n
    induction n with
    | zero =>
      intro live
      simp only [evalCmd, evalFold, ResTrace.empty, evalStack, evalStackFold]
      constructor
      · intro hle
        have h : live ≤ cap := by omega
        simp [h]
      · intro hgt
        have h : ¬ (live ≤ cap) := by omega
        simp [h]
    | succ m ihm =>
      intro live
      have hwfS := evalCmd_wf oracle m step
      have hnnS := evalCmd_net_nonneg oracle step m
      have hwfR := evalCmd_wf oracle m (.foldList frame step)
      have hnnR := evalCmd_net_nonneg oracle (.foldList frame step) m
      simp only [evalCmd] at hwfR hnnR
      simp only [evalCmd, evalFold, ResTrace.scoped, ResTrace.seq, evalStack, evalStackFold]
      constructor
      · intro hle
        have hf : live + frame ≤ cap := by
          rcases hwfS with ⟨hs0, _⟩
          omega
        simp only [hf, ↓reduceIte]
        have hst := (ihStep m (live + frame)).1 (by omega)
        rw [hst.1]
        dsimp only
        have hihm := ihm (live + frame + (evalCmd oracle step m).net.toNat)
        simp only [evalCmd, evalStack] at hihm
        have hrec := hihm.1 (by omega)
        rw [hrec.1]
        dsimp only
        refine ⟨by congr 1; omega, ?_⟩
        rcases hwfS with ⟨_, hsn⟩
        rcases hwfR with ⟨_, hrn⟩
        omega
      · intro hgt
        by_cases hf : live + frame ≤ cap
        · simp only [hf, ↓reduceIte]
          by_cases hstLe : ((live + frame : Nat) : Int) + (evalCmd oracle step m).hwm ≤ (cap : Int)
          · have hst := (ihStep m (live + frame)).1 hstLe
            rw [hst.1]
            dsimp only
            have hihm := ihm (live + frame + (evalCmd oracle step m).net.toNat)
            simp only [evalCmd, evalStack] at hihm
            have hrec := hihm.2 (by omega)
            rw [hrec]
          · have hst := (ihStep m (live + frame)).2 (by omega)
            rw [hst]
        · simp only [hf, ↓reduceIte]

/-- **Theorem 6.13 (End-to-End Operational OOM-Freedom of AARA Static Pre-Reservation):**
    If `AaraTyped D q p c q' p'` (`0 < D`) and the Brique 1 caller pre-reserves `cap` bytes
    satisfying `q + Φ_p(n) ≤ D · cap`, then executing `c` on a fixed-capacity LIFO stack
    of capacity `cap` NEVER triggers `.oom` for ANY dynamic branch oracle `oracle`, and
    exits with exact retained DPS bytes `(evalCmd oracle c n).net.toNat ≤ cap`! -/
theorem aara_eliminates_stack_oom {D : Int} (hD : 0 < D) {d : Nat}
    {q q' : Int} {p p' : Fin (d + 1) → Int} {c : AaraCmd}
    (hTy : AaraTyped D q p c q' p') (n cap : Nat)
    (hCap : q + phiPoly p n ≤ D * (cap : Int)) :
    ∀ oracle,
      evalStack cap oracle c n 0 = .ok (evalCmd oracle c n).net.toNat ∧
      (evalCmd oracle c n).net.toNat ≤ cap := by
  intro oracle
  have hS := aara_soundness hD hTy oracle n
  have hNN := aaraTyped_nonneg hD hTy
  have hOutNN : 0 ≤ q' + phiPoly p' n := by
    have := phiPoly_nonneg p' hNN.2.2.2 n
    omega
  have hB := brique1_oom_free_of_aara_bound D (q + phiPoly p n) (q' + phiPoly p' n) cap
               (evalCmd oracle c n) hD hS hOutNN hCap
  have hExec := (evalStack_iff_hwm cap oracle c n 0).1 (by omega)
  simpa using hExec

/-- Operational degree-2 polynomial tree algorithm (all unordered pairs of tree nodes + per-node DPS):
    at each internal node `(l, r)`, emits `nodeBytes + pairBytes * (l.size + r.size + l.size * r.size)`
    bytes (root-to-descendant + cross-subtree pairs) inside a scoped `frame` call frame and recurses. -/
def evalTreeDeg2 (frame nodeBytes pairBytes : Nat) : BinTreeShape → ResTrace
  | .leaf => ResTrace.empty
  | .node l r =>
    ResTrace.scoped frame
      ((ResTrace.alloc (nodeBytes + pairBytes * (l.size + r.size + l.size * r.size))).seq
        ((evalTreeDeg2 frame nodeBytes pairBytes l).seq
         (evalTreeDeg2 frame nodeBytes pairBytes r)))

/-- **Theorem 6.14 (Degree-2 Polynomial AARA Bound for Binary Trees via `phiDeg2_tree_node_exact`):**
    For EVERY binary tree `t`, `evalTreeDeg2 frame nodeBytes pairBytes t` satisfies:
    1. `net = nodeBytes · size(t) + pairBytes · C(size(t), 2)` (exact!),
    2. `hwm ≤ frame · height(t) + nodeBytes · size(t) + pairBytes · C(size(t), 2)`,
    3. Uniform degree-2 polynomial AARA bound `hwm ≤ phiDeg2 (frame + nodeBytes) pairBytes t.size`! -/
theorem tree_deg2_poly_aara_sound (frame nodeBytes pairBytes : Nat) (t : BinTreeShape) :
    (evalTreeDeg2 frame nodeBytes pairBytes t).net =
      phiDeg2 (nodeBytes : Int) (pairBytes : Int) t.size ∧
    (evalTreeDeg2 frame nodeBytes pairBytes t).hwm ≤
      (frame : Int) * (t.height : Int) + phiDeg2 (nodeBytes : Int) (pairBytes : Int) t.size ∧
    (evalTreeDeg2 frame nodeBytes pairBytes t).hwm ≤
      phiDeg2 ((frame : Int) + (nodeBytes : Int)) (pairBytes : Int) t.size := by
  have hmain :
      (evalTreeDeg2 frame nodeBytes pairBytes t).net =
        phiDeg2 (nodeBytes : Int) (pairBytes : Int) t.size ∧
      (evalTreeDeg2 frame nodeBytes pairBytes t).hwm ≤
        (frame : Int) * (t.height : Int) + phiDeg2 (nodeBytes : Int) (pairBytes : Int) t.size := by
    induction t with
    | leaf =>
      simp [evalTreeDeg2, ResTrace.empty, phiDeg2, BinTreeShape.size, BinTreeShape.height, choose]
    | node l r ihl ihr =>
      rcases ihl with ⟨hnl, hhl⟩
      rcases ihr with ⟨hnr, hhr⟩
      simp only [evalTreeDeg2, ResTrace.scoped, ResTrace.alloc, ResTrace.seq,
                 BinTreeShape.size, BinTreeShape.height]
      have hdecomp := phiDeg2_tree_node_exact (nodeBytes : Int) (pairBytes : Int) l.size r.size
      have hshiftL : phiDeg2 ((nodeBytes : Int) + (pairBytes : Int)) (pairBytes : Int) l.size =
                     phiDeg2 (nodeBytes : Int) (pairBytes : Int) l.size + (pairBytes : Int) * (l.size : Int) := by
        unfold phiDeg2; rw [Int.add_mul]; omega
      have hshiftR : phiDeg2 ((nodeBytes : Int) + (pairBytes : Int)) (pairBytes : Int) r.size =
                     phiDeg2 (nodeBytes : Int) (pairBytes : Int) r.size + (pairBytes : Int) * (r.size : Int) := by
        unfold phiDeg2; rw [Int.add_mul]; omega
      have hcastNode : ((nodeBytes + pairBytes * (l.size + r.size + l.size * r.size) : Nat) : Int) =
                       (nodeBytes : Int) + (pairBytes : Int) * (l.size : Int) +
                       (pairBytes : Int) * (r.size : Int) +
                       (pairBytes : Int) * ((l.size : Int) * (r.size : Int)) := by
        simp [Int.natCast_add, Int.natCast_mul]
        repeat rw [Int.mul_add]
        omega
      have hphiL_nn : 0 ≤ phiDeg2 (nodeBytes : Int) (pairBytes : Int) l.size := by
        unfold phiDeg2
        have h1 : 0 ≤ (nodeBytes : Int) * (l.size : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have h2 : 0 ≤ (pairBytes : Int) * (choose l.size 2 : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        omega
      have hphiR_nn : 0 ≤ phiDeg2 (nodeBytes : Int) (pairBytes : Int) r.size := by
        unfold phiDeg2
        have h1 : 0 ≤ (nodeBytes : Int) * (r.size : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have h2 : 0 ≤ (pairBytes : Int) * (choose r.size 2 : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        omega
      have hh : ((1 + max l.height r.height : Nat) : Int) =
                1 + max (l.height : Int) (r.height : Int) := by omega
      have hm2 : (frame : Int) * (1 + max (l.height : Int) (r.height : Int)) =
                 (frame : Int) + (frame : Int) * max (l.height : Int) (r.height : Int) := by
        rw [Int.mul_add, Int.mul_one]
      have hfl : (frame : Int) * (l.height : Int) ≤ (frame : Int) * max (l.height : Int) (r.height : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg frame)
      have hfr : (frame : Int) * (r.height : Int) ≤ (frame : Int) * max (l.height : Int) (r.height : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg frame)
      have hf0 : 0 ≤ (frame : Int) * max (l.height : Int) (r.height : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
      rw [hnl, hnr, hcastNode, hh, hm2]
      rw [hshiftL, hshiftR] at hdecomp
      exact ⟨by omega, by omega⟩
  refine ⟨hmain.1, hmain.2, ?_⟩
  have hhs := binTree_height_le_size t
  have hfm : (frame : Int) * (t.height : Int) ≤ (frame : Int) * (t.size : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hhs) (Int.natCast_nonneg frame)
  unfold phiDeg2 at hmain ⊢
  rw [Int.add_mul]
  omega

-- ============================================================================
-- SECTION 7: Axiom Audit (All Public Theorems Strictly Within Standard Axioms)
-- ============================================================================

#print axioms sumFin_zero
#print axioms sumFin_add
#print axioms sumFin_mul_left
#print axioms sumFin_mul_right
#print axioms sumFin_nonneg
#print axioms sumFin_nonpos
#print axioms sumFin_le_sumFin
#print axioms sumFin_congr
#print axioms sumFin_swap
#print axioms farkas_infeasibility_sound
#print axioms lp_weak_duality
#print axioms lp_strong_duality_optimality
#print axioms lp_no_strictly_better_bound
#print axioms checkPrimalCert_sound
#print axioms checkFarkasCert_sound
#print axioms checkDualOptCert_sound
#print axioms resTrace_empty_wf
#print axioms resTrace_alloc_wf
#print axioms resTrace_free_wf
#print axioms resTrace_seq_wf
#print axioms resTrace_scoped_wf
#print axioms resTrace_scoped_eq_alloc_body_free
#print axioms resTrace_seq_assoc
#print axioms resTrace_seq_empty_left
#print axioms resTrace_seq_empty_right
#print axioms resTrace_scoped_seq_reuses_stack
#print axioms amortized_empty
#print axioms amortized_alloc
#print axioms amortized_weaken
#print axioms amortized_shift_const
#print axioms amortized_seq_sound
#print axioms amortized_scoped_sound
#print axioms brique1_oom_free_of_aara_bound
#print axioms choose_zero_right
#print axioms choose_zero_succ
#print axioms choose_succ_succ
#print axioms choose_one
#print axioms choose_two_formula
#print axioms choose_three_formula
#print axioms choose_mono_left
#print axioms choose_add_two
#print axioms choose_add_ge_sum
#print axioms phiPoly_zero_size
#print axioms phiPoly_zero_vec
#print axioms phiPoly_add
#print axioms phiPoly_nonneg
#print axioms phiPoly_mono_coeffs
#print axioms phiPoly_mono_size
#print axioms phiPoly_succ_exact
#print axioms phiDeg2_tree_node_exact
#print axioms phiDeg2_tree_node_ge
#print axioms phiGraph_succ_V
#print axioms phiGraph_succ_E
#print axioms phiGraph_mono_size
#print axioms sizedSub_trans
#print axioms sized_filter_preserves_bound
#print axioms binTree_height_le_size
#print axioms evalTreeDps_wf
#print axioms tree_rec_hwm_and_net_bound
#print axioms log2Floor_mono
#print axioms buildBalancedShape_size_and_height
#print axioms balanced_tree_511_stack_bound
#print axioms evalCmd_wf
#print axioms aara_soundness
#print axioms phiPoly_vec2
#print axioms phiPoly_vec1
#print axioms seqScopedReuse_certified
#print axioms filterList_certified
#print axioms filterList_lp_optimal_and_tight
#print axioms allPairs_degree2_certified
#print axioms allPairs_exact_values_n0_to_4
#print axioms allPairs_degree1_farkas_infeasible
#print axioms allPairs_degree2_lp_optimal
#print axioms filterGraph_bivariate_certified
#print axioms filterGraph_lp_optimal
#print axioms fractional_lp_strictly_beats_integer
#print axioms verifyAaraAnnot_sound
#print axioms verifyAaraAnnot_complete
#print axioms aaraTyped_nonneg
#print axioms phiPoly_vec3
#print axioms allTriples_degree3_certified
#print axioms evalCmd_net_nonneg
#print axioms evalStack_iff_hwm
#print axioms aara_eliminates_stack_oom
#print axioms tree_deg2_poly_aara_sound

end ZcvidAaraSizedStack
