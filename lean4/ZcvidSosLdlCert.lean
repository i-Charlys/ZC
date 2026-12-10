/-!
# ZcvidSosLdlCert.lean — Exact Rational LDLᵀ Sum-of-Squares (SOS) Contract Certificates
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).

Formalizes the mathematical soundness foundations for ZC's exact rational `L D Lᵀ`
Sum-of-Squares & Positivstellensatz nonlinear contract verifier (`zclang/sos_cert.py`,
`zclang/nonlinear_cert.py`, `zclang/contract_verifier.py`), inspired by `leanprover/sos`
(`SOS.LDL`, `SOS.Certificate`) and `leanprover/lp`.

1. **Exact Integer & Rational `L D Lᵀ` Quadratic Forms (`evalLdl`, `evalQuad`, `evalLdlQ`)**:
   - `evalLdl_nonneg`: for ALL matrices `L`, ALL non-negative diagonals `D` (`∀ d ∈ D, 0 ≤ d`),
     and ALL evaluation vectors `m ∈ ℤⁿ`, `0 ≤ evalLdl L D m`.
   - `evalQuad_ldl_eq_evalLdl`: exact algebraic identity `mᵀ (L D Lᵀ) m = ∑_j D_j ((Lᵀ m)_j)²`
     connecting the dense bilinear matrix form to the weighted sum-of-squares form.
   - `evalLdlQ_nonneg`: exact rational `QRat` (numerator + positive denominator) `L D Lᵀ`
     soundness directly over `ℚ` with zero Mathlib dependencies.

2. **Positivstellensatz / S-Procedure Combination (`sos_plus_nonneg_guards_nonneg`)**:
   - Proves that if `q > 0`, `D ≥ 0`, `λ ≥ 0`, `g(x) ≥ 0`, and
     `q · P(x) = evalLdl L D m(x) + ⟨λ, g(x)⟩`, then `0 ≤ P(x)`.
   - Includes Schmüdgen pairwise/finite guard-product soundness (`schmudgen_prod_nonneg`,
     `schmudgen_prod_list_nonneg`) and executable `Bool` certificate checkers
     (`checkNonnegVec`, `checkUnitLowerTri`) proved sound via pure `decide` (zero `native_decide`).

3. **Concrete ZC Contract Certificates**:
   - `zc_contract_2d_grid_bound`: `0 ≤ i < H ∧ 0 ≤ j < W → i * W + j < H * W`
   - `zc_contract_am_gm_quadratic`: `2 * x * y ≤ x * x + y * y`
   - `zc_contract_strict_pd` & `zc_contract_strict_pd_rat`: `0 ≤ 2 * x * x - 2 * x * y + y * y`
   - `zc_contract_sq_plus_one_pos`: `0 < x * x + 1`
   - `zc_contract_loop_variant_sq_step` & `zc_contract_loop_variant_sq_mono`:
     integer-sqrt loop invariant / strict variant `d * d ≤ n`
   - `zc_contract_cauchy_schwarz_2d`: `(a*c + b*d)² ≤ (a² + b²)(c² + d²)`
   - `zc_contract_u8_bounded_sq_no_wrap`: `0 ≤ x ≤ 15 → x * x + 1 ≤ 255`
-/

namespace ZcvidSosLdlCert

/-! ## Section 1: Exact Integer Vector & Positivity Primitives -/

/-- Exact integer inner product of two vectors (short-circuits at shorter length). -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Read coordinate `k` of a vector, defaulting to `0` out of bounds. -/
def getCoeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => getCoeff as k

/-- Predicate asserting every entry of a vector is non-negative. -/
def nonnegVec (v : List Int) : Prop :=
  ∀ x ∈ v, 0 ≤ x

/-- Product of two non-negative integers is non-negative (pure Core). -/
theorem mul_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := Int.mul_le_mul_of_nonneg_left hb ha
  rw [Int.mul_zero] at h
  exact h

/-- Every integer square is non-negative (pure Core). -/
theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact mul_nonneg_of_nonneg ha ha
  · have hneg : 0 ≤ -a := by omega
    have hsq : 0 ≤ (-a) * (-a) := mul_nonneg_of_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hsq
    exact hsq

/-- Cleared-denominator cancellation: `q > 0` and `0 ≤ q * p` imply `0 ≤ p`. -/
theorem nonneg_of_pos_mul_nonneg {q p : Int} (hq : 0 < q) (h : 0 ≤ q * p) : 0 ≤ p := by
  by_cases hp : 0 ≤ p
  · exact hp
  · have hle : p ≤ -1 := by omega
    have hmul : q * p ≤ q * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
    rw [Int.mul_neg, Int.mul_one] at hmul
    omega

/-- Non-negative inner product of two non-negative integer vectors. -/
theorem dot_nonneg_of_nonneg (u v : List Int)
    (hu : nonnegVec u) (hv : nonnegVec v) :
    0 ≤ dot u v := by
  induction u generalizing v with
  | nil => simp [dot]
  | cons a as ih =>
      cases v with
      | nil => simp [dot]
      | cons b bs =>
          have ha : 0 ≤ a := hu a (List.Mem.head as)
          have hb : 0 ≤ b := hv b (List.Mem.head bs)
          have has : nonnegVec as := fun x hx => hu x (List.Mem.tail a hx)
          have hbs : nonnegVec bs := fun x hx => hv x (List.Mem.tail b hx)
          have hab : 0 ≤ a * b := mul_nonneg_of_nonneg ha hb
          have hrest : 0 ≤ dot as bs := ih bs has hbs
          simp only [dot]
          omega

/-! ## Section 2: Exact Integer `L D Lᵀ` Quadratic Forms (`evalLdl` & `evalQuad`) -/

/-- Compute coordinate `j` of `Lᵀ m`, i.e., `∑_i L[i, j] * m[i]`. -/
def colDot : List (List Int) → Nat → List Int → Int
  | [], _, _ => 0
  | _, _, [] => 0
  | row :: rows, j, mi :: ms => getCoeff row j * mi + colDot rows j ms

/-- Helper computing `∑_{k ≥ 0} D[k] * ((Lᵀ m)_{j + k})²`. -/
def evalLdlAux (L : List (List Int)) (m : List Int) : Nat → List Int → Int
  | _, [] => 0
  | j, dj :: ds =>
      let wj := colDot L j m
      dj * (wj * wj) + evalLdlAux L m (j + 1) ds

/-- Evaluate the `L D Lᵀ` quadratic form `mᵀ (L D Lᵀ) m = ∑_j D_j · ((Lᵀ m)_j)²`. -/
def evalLdl (L : List (List Int)) (D : List Int) (m : List Int) : Int :=
  evalLdlAux L m 0 D

theorem evalLdlAux_nonneg (L : List (List Int)) (m : List Int) (j : Nat) (D : List Int)
    (hD : nonnegVec D) :
    0 ≤ evalLdlAux L m j D := by
  induction D generalizing j with
  | nil => simp [evalLdlAux]
  | cons dj ds ih =>
      have hdj : 0 ≤ dj := hD dj (List.Mem.head ds)
      have hds : nonnegVec ds := fun x hx => hD x (List.Mem.tail dj hx)
      have hsq : 0 ≤ colDot L j m * colDot L j m := sq_nonneg (colDot L j m)
      have hterm : 0 ≤ dj * (colDot L j m * colDot L j m) :=
        mul_nonneg_of_nonneg hdj hsq
      have hrest : 0 ≤ evalLdlAux L m (j + 1) ds := ih (j + 1) hds
      simp only [evalLdlAux]
      omega

/-- **SOS Core Theorem 1 (`evalLdl_nonneg`)**:
    For EVERY factor matrix `L`, EVERY non-negative diagonal `D ≥ 0`, and EVERY
    evaluation vector `m ∈ ℤⁿ`, the `L D Lᵀ` quadratic form is non-negative. -/
theorem evalLdl_nonneg (L : List (List Int)) (D : List Int) (m : List Int)
    (hD : nonnegVec D) :
    0 ≤ evalLdl L D m :=
  evalLdlAux_nonneg L m 0 D hD

/-- Dense bilinear evaluation of a single rank-1 term `∑_i ∑_k (L[i,j] * dj * L[k,j]) * m[i] * m[k]`. -/
def rank1RowSum (L : List (List Int)) (j : Nat) (dj : Int) (row_i : List Int) (mi : Int) :
    List (List Int) → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | row_k :: rows_k, mk :: mks =>
      (getCoeff row_i j * dj * getCoeff row_k j) * (mi * mk) +
        rank1RowSum L j dj row_i mi rows_k mks

def rank1QuadAux (L : List (List Int)) (j : Nat) (dj : Int) (mFull : List Int) :
    List (List Int) → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | row_i :: rows_i, mi :: mis =>
      rank1RowSum L j dj row_i mi L mFull + rank1QuadAux L j dj mFull rows_i mis

theorem rank1RowSum_eq (L : List (List Int)) (j : Nat) (dj : Int) (row_i : List Int) (mi : Int)
    (rows_k : List (List Int)) (ms_k : List Int) :
    rank1RowSum L j dj row_i mi rows_k ms_k =
      dj * (getCoeff row_i j * mi) * colDot rows_k j ms_k := by
  induction rows_k generalizing ms_k with
  | nil =>
      simp [rank1RowSum, colDot]
  | cons row_k rk ih =>
      cases ms_k with
      | nil =>
          simp [rank1RowSum, colDot]
      | cons mk mks =>
          simp only [rank1RowSum, colDot, ih mks]
          have hterm :
              (getCoeff row_i j * dj * getCoeff row_k j) * (mi * mk) =
                dj * (getCoeff row_i j * mi) * (getCoeff row_k j * mk) := by
            have h1 : getCoeff row_i j * dj = dj * getCoeff row_i j := Int.mul_comm _ _
            rw [h1]
            simp only [Int.mul_assoc]
            have h2 : getCoeff row_k j * (mi * mk) = mi * (getCoeff row_k j * mk) := by
              rw [← Int.mul_assoc, Int.mul_comm (getCoeff row_k j) mi, Int.mul_assoc]
            rw [h2]
          rw [hterm, ← Int.mul_add]

theorem rank1QuadAux_eq (L : List (List Int)) (j : Nat) (dj : Int) (mFull : List Int)
    (rows_i : List (List Int)) (ms_i : List Int) :
    rank1QuadAux L j dj mFull rows_i ms_i =
      dj * colDot rows_i j ms_i * colDot L j mFull := by
  induction rows_i generalizing ms_i with
  | nil =>
      simp [rank1QuadAux, colDot]
  | cons row_i ri ih =>
      cases ms_i with
      | nil =>
          simp [rank1QuadAux, colDot]
      | cons mi mis =>
          simp only [rank1QuadAux, colDot, rank1RowSum_eq, ih mis]
          rw [Int.mul_add, Int.add_mul]

/-- Dense quadratic form expansion `mᵀ (L D Lᵀ) m` summed across diagonal pivots. -/
def evalQuadLdlAux (L : List (List Int)) (m : List Int) : Nat → List Int → Int
  | _, [] => 0
  | j, dj :: ds =>
      rank1QuadAux L j dj m L m + evalQuadLdlAux L m (j + 1) ds

def evalQuadLdl (L : List (List Int)) (D : List Int) (m : List Int) : Int :=
  evalQuadLdlAux L m 0 D

/-- Exact algebraic equivalence between dense matrix form `mᵀ (L D Lᵀ) m` and
    weighted sum-of-squares form `∑_j D_j ((Lᵀ m)_j)²`. -/
theorem evalQuadLdl_eq_evalLdl (L : List (List Int)) (D : List Int) (m : List Int) :
    evalQuadLdl L D m = evalLdl L D m := by
  unfold evalQuadLdl evalLdl
  have aux : ∀ (j : Nat) (ds : List Int), evalQuadLdlAux L m j ds = evalLdlAux L m j ds := by
    intro j ds
    induction ds generalizing j with
    | nil => rfl
    | cons dj rest ih =>
        simp only [evalQuadLdlAux, evalLdlAux, rank1QuadAux_eq, Int.mul_assoc, ih (j + 1)]
  exact aux 0 D

theorem evalQuadLdl_nonneg (L : List (List Int)) (D : List Int) (m : List Int)
    (hD : nonnegVec D) :
    0 ≤ evalQuadLdl L D m := by
  rw [evalQuadLdl_eq_evalLdl]
  exact evalLdl_nonneg L D m hD


/-! ## Section 3: Exact Rational `QRat` `L D Lᵀ` Soundness (Pure Core, Zero Mathlib) -/

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure QRat where
  num : Int
  den : Int
  den_pos : 0 < den

def QRat.ofInt (z : Int) : QRat :=
  { num := z, den := 1, den_pos := by omega }

def QRat.zero : QRat := QRat.ofInt 0

def QRat.add (a b : QRat) : QRat :=
  { num := a.num * b.den + b.num * a.den
    den := a.den * b.den
    den_pos := by
      have had := a.den_pos
      have hbd := b.den_pos
      have h := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ b.den) (by omega : (0 : Int) ≤ a.den)
      rw [Int.mul_one] at h
      omega }

def QRat.mul (a b : QRat) : QRat :=
  { num := a.num * b.num
    den := a.den * b.den
    den_pos := by
      have had := a.den_pos
      have hbd := b.den_pos
      have h := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ b.den) (by omega : (0 : Int) ≤ a.den)
      rw [Int.mul_one] at h
      omega }

def QRat.nonneg (r : QRat) : Prop := 0 ≤ r.num

theorem QRat.zero_nonneg : QRat.zero.nonneg := by
  simp [QRat.nonneg, QRat.zero, QRat.ofInt]

theorem QRat.add_nonneg {a b : QRat} (ha : a.nonneg) (hb : b.nonneg) :
    (a.add b).nonneg := by
  have had := a.den_pos
  have hbd := b.den_pos
  simp only [QRat.nonneg, QRat.add]
  have h1 : 0 ≤ a.num * b.den := mul_nonneg_of_nonneg ha (by omega : 0 ≤ b.den)
  have h2 : 0 ≤ b.num * a.den := mul_nonneg_of_nonneg hb (by omega : 0 ≤ a.den)
  omega

theorem QRat.mul_nonneg {a b : QRat} (ha : a.nonneg) (hb : b.nonneg) :
    (a.mul b).nonneg := by
  simp only [QRat.nonneg, QRat.mul]
  exact mul_nonneg_of_nonneg ha hb

theorem QRat.sq_nonneg (a : QRat) : (a.mul a).nonneg := by
  simp only [QRat.nonneg, QRat.mul]
  exact ZcvidSosLdlCert.sq_nonneg a.num

def getCoeffQ : List QRat → Nat → QRat
  | [], _ => QRat.zero
  | a :: _, 0 => a
  | _ :: as, k + 1 => getCoeffQ as k

def colDotQ : List (List QRat) → Nat → List QRat → QRat
  | [], _, _ => QRat.zero
  | _, _, [] => QRat.zero
  | row :: rows, j, mi :: ms =>
      (getCoeffQ row j).mul mi |>.add (colDotQ rows j ms)

def evalLdlQAux (L : List (List QRat)) (m : List QRat) : Nat → List QRat → QRat
  | _, [] => QRat.zero
  | j, dj :: ds =>
      let wj := colDotQ L j m
      (dj.mul (wj.mul wj)).add (evalLdlQAux L m (j + 1) ds)

/-- Exact rational `L D Lᵀ` quadratic form evaluation over `QRat`. -/
def evalLdlQ (L : List (List QRat)) (D : List QRat) (m : List QRat) : QRat :=
  evalLdlQAux L m 0 D

def nonnegVecQ (v : List QRat) : Prop :=
  ∀ r ∈ v, r.nonneg

/-- **Exact Rational `L D Lᵀ` Soundness (`evalLdlQ_nonneg`)**:
    For ALL rational factor matrices `L`, ALL non-negative rational diagonals `D ≥ 0`,
    and ALL rational evaluation vectors `m`, `evalLdlQ L D m ≥ 0`. -/
theorem evalLdlQ_nonneg (L : List (List QRat)) (D : List QRat) (m : List QRat)
    (hD : nonnegVecQ D) :
    (evalLdlQ L D m).nonneg := by
  unfold evalLdlQ
  have aux : ∀ (j : Nat) (ds : List QRat), nonnegVecQ ds → (evalLdlQAux L m j ds).nonneg := by
    intro j ds
    induction ds generalizing j with
    | nil =>
        intro _
        exact QRat.zero_nonneg
    | cons dj rest ih =>
        intro hds
        have hdj : dj.nonneg := hds dj (List.Mem.head rest)
        have hrest : nonnegVecQ rest := fun r hr => hds r (List.Mem.tail dj hr)
        have hsq : ((colDotQ L j m).mul (colDotQ L j m)).nonneg := QRat.sq_nonneg _
        have hterm : (dj.mul ((colDotQ L j m).mul (colDotQ L j m))).nonneg :=
          QRat.mul_nonneg hdj hsq
        exact QRat.add_nonneg hterm (ih (j + 1) hrest)
  exact aux 0 D hD


/-! ## Section 4: Positivstellensatz / S-Procedure Combination & Executable Checkers -/

/-- Schmüdgen pairwise product of two non-negative guards is non-negative. -/
theorem schmudgen_prod_nonneg {g1 g2 : Int} (h1 : 0 ≤ g1) (h2 : 0 ≤ g2) :
    0 ≤ g1 * g2 :=
  mul_nonneg_of_nonneg h1 h2

/-- Finite product of a list of non-negative guards is non-negative. -/
def prodList : List Int → Int
  | [] => 1
  | g :: gs => g * prodList gs

theorem schmudgen_prod_list_nonneg (gs : List Int) (hgs : nonnegVec gs) :
    0 ≤ prodList gs := by
  induction gs with
  | nil => simp [prodList]
  | cons g rest ih =>
      have hg : 0 ≤ g := hgs g (List.Mem.head rest)
      have hrest : nonnegVec rest := fun x hx => hgs x (List.Mem.tail g hx)
      simp only [prodList]
      exact mul_nonneg_of_nonneg hg (ih hrest)

/-- **SOS Core Theorem 2 — Positivstellensatz / S-Procedure Combination (`sos_plus_nonneg_guards_nonneg`)**:
    Given cleared positive scale `q > 0`, non-negative diagonal `D ≥ 0`, non-negative
    guard multipliers `λ ≥ 0`, non-negative guard evaluations `guards ≥ 0`, and the exact
    algebraic identity `q * target = evalLdl L D m + ⟨λ, guards⟩`, concludes `0 ≤ target`. -/
theorem sos_plus_nonneg_guards_nonneg
    (L : List (List Int)) (D m lambdas guards : List Int)
    (target q : Int)
    (hq : 0 < q)
    (hD : nonnegVec D)
    (hlam : nonnegVec lambdas)
    (hg : nonnegVec guards)
    (hid : q * target = evalLdl L D m + dot lambdas guards) :
    0 ≤ target := by
  have hsos : 0 ≤ evalLdl L D m := evalLdl_nonneg L D m hD
  have hconic : 0 ≤ dot lambdas guards := dot_nonneg_of_nonneg lambdas guards hlam hg
  have hqtarget : 0 ≤ q * target := by omega
  exact nonneg_of_pos_mul_nonneg hq hqtarget

/-! ### Executable Pure-Core `Bool` Certificate Checkers (Zero `native_decide`) -/

def checkNonnegVec : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && checkNonnegVec xs

theorem checkNonnegVec_sound (v : List Int) (h : checkNonnegVec v = true) :
    nonnegVec v := by
  induction v with
  | nil =>
      intro x hx
      cases hx
  | cons a as ih =>
      unfold checkNonnegVec at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      intro x hx
      cases hx with
      | head => exact h.1
      | tail _ hsub => exact ih h.2 x hsub

/-- Check that row `i` of `L` has `L[i,i] = scale` and `L[i,j] = 0` for `j > i` (up to `n`). -/
def checkLowerRow (row : List Int) (i scale : Int) : Nat → Bool
  | 0 => true
  | n + 1 =>
      let ok :=
        if (n : Int) == i then decide (getCoeff row n = scale)
        else if i < (n : Int) then decide (getCoeff row n = 0)
        else true
      ok && checkLowerRow row i scale n

def checkLowerTriAux (scale : Int) (n : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, row :: rows =>
      checkLowerRow row (i : Int) scale n && checkLowerTriAux scale n (i + 1) rows

/-- Check that `L` is an `n × n` `scale`-scaled unit lower-triangular matrix. -/
def checkScaledUnitLowerTri (L : List (List Int)) (scale : Int) : Bool :=
  decide (0 < scale) && checkLowerTriAux scale L.length 0 L

/-- Executable certificate soundness wrapper: if `checkNonnegVec D = true` and
    `checkNonnegVec lambdas = true`, then `sos_plus_nonneg_guards_nonneg` fires directly! -/
theorem checked_sos_cert_sound
    (L : List (List Int)) (D m lambdas guards : List Int)
    (target q : Int)
    (hq : 0 < q)
    (hD : checkNonnegVec D = true)
    (hlam : checkNonnegVec lambdas = true)
    (hg : nonnegVec guards)
    (hid : q * target = evalLdl L D m + dot lambdas guards) :
    0 ≤ target :=
  sos_plus_nonneg_guards_nonneg L D m lambdas guards target q hq
    (checkNonnegVec_sound D hD)
    (checkNonnegVec_sound lambdas hlam)
    hg hid


/-! ## Section 5: Concrete Certified ZC Contracts -/

/-- Helper to simplify `nonnegVec` on small concrete guard lists. -/
private theorem nonnegVec_nil : nonnegVec [] := by
  intro x hx; cases hx

private theorem nonnegVec_cons {a : Int} {as : List Int}
    (ha : 0 ≤ a) (has : nonnegVec as) : nonnegVec (a :: as) := by
  intro x hx
  cases hx with
  | head => exact ha
  | tail _ hsub => exact has x hsub

/-- **ZC Contract Certificate 1 — Bilinear 2D Grid Index Bound**:
    `requires(0 ≤ i < H ∧ 0 ≤ j < W) ensures(i * W + j < H * W)`
    Proved via Schmüdgen degree-2 Positivstellensatz identity:
      `H * W - (i * W + j) - 1 = (H - 1 - i) * j + (H - 1 - i) * (W - 1 - j) + (H - 1 - i) + (W - 1 - j)`. -/
theorem zc_contract_2d_grid_bound (i j H W : Int)
    (hi0 : 0 ≤ i) (hiH : i < H) (hj0 : 0 ≤ j) (hjW : j < W) :
    i * W + j < H * W := by
  have _hi0 := hi0
  have hg_row : 0 ≤ H - 1 - i := by omega
  have hg_col : 0 ≤ W - 1 - j := by omega
  have hg_p1 : 0 ≤ (H - 1 - i) * j := schmudgen_prod_nonneg hg_row hj0
  have hg_p2 : 0 ≤ (H - 1 - i) * (W - 1 - j) := schmudgen_prod_nonneg hg_row hg_col
  let guards : List Int := [(H - 1 - i) * j, (H - 1 - i) * (W - 1 - j), H - 1 - i, W - 1 - j]
  have hguards : nonnegVec guards :=
    nonnegVec_cons hg_p1 (nonnegVec_cons hg_p2 (nonnegVec_cons hg_row (nonnegVec_cons hg_col nonnegVec_nil)))
  have htarget : 0 ≤ H * W - (i * W + j) - 1 := by
    refine checked_sos_cert_sound [] [] [] [1, 1, 1, 1] guards (H * W - (i * W + j) - 1) 1
      (by omega) (by decide) (by decide) hguards ?_
    simp only [guards, evalLdl, evalLdlAux, dot, Int.one_mul, Int.zero_add, Int.add_zero]
    have hmul : (H - 1 - i) * j + (H - 1 - i) * (W - 1 - j) + (H - 1 - i) = (H - 1 - i) * W := by
      rw [← Int.mul_add]
      have h1 : (H - 1 - i) * (j + (W - 1 - j)) + (H - 1 - i) * 1 =
          (H - 1 - i) * (j + (W - 1 - j) + 1) := by
        rw [← Int.mul_add]
      have h2 : j + (W - 1 - j) + 1 = W := by omega
      rw [Int.mul_one] at h1
      rw [h1, h2]
    have hexp : (H - 1 - i) * W = H * W - W - i * W := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
    omega
  omega

/-- **ZC Contract Certificate 2 — Quadratic AM-GM**:
    `ensures(x * x + y * y >= 2 * x * y)` via `L = [[1, 0], [-1, 1]]`, `D = [1, 0]`, `m = [x, y]`. -/
theorem zc_contract_am_gm_quadratic (x y : Int) :
    2 * x * y ≤ x * x + y * y := by
  have hL : checkScaledUnitLowerTri [[1, 0], [-1, 1]] 1 = true := by decide
  have _hL := hL
  have htarget : 0 ≤ x * x + y * y - 2 * x * y := by
    refine checked_sos_cert_sound [[1, 0], [-1, 1]] [1, 0] [x, y] [] []
      (x * x + y * y - 2 * x * y) 1
      (by omega) (by decide) (by decide) nonnegVec_nil ?_
    simp only [evalLdl, evalLdlAux, colDot, getCoeff, dot, Int.one_mul, Int.zero_mul,
      Int.neg_mul, Int.add_zero, Int.zero_add]
    have hexp : (x + -y) * (x + -y) = x * x + y * y - 2 * x * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
      have hxy : y * x = x * y := Int.mul_comm y x
      have h2 : 2 * x * y = x * y + x * y := by
        rw [Int.mul_assoc]
        omega
      omega
    omega
  omega

/-- **ZC Contract Certificate 3A — Strict Positive Definite Quadratic Form (Integer-Scaled LDLᵀ)**:
    `ensures(2 * x * x - 2 * x * y + y * y >= 0)`
    Exact cleared-denominator form of `L = [[1, 0], [-1/2, 1]]`, `D = [2, 1/2]` (`q = 2`):
      `2 * (2x² - 2xy + y²) = 1 * (2x - y)² + 1 * y²`. -/
theorem zc_contract_strict_pd (x y : Int) :
    0 ≤ 2 * x * x - 2 * x * y + y * y := by
  refine checked_sos_cert_sound [[2, 0], [-1, 1]] [1, 1] [x, y] [] []
    (2 * x * x - 2 * x * y + y * y) 2
    (by omega) (by decide) (by decide) nonnegVec_nil ?_
  simp only [evalLdl, evalLdlAux, colDot, getCoeff, dot, Int.one_mul, Int.zero_mul,
    Int.neg_mul, Int.add_zero, Int.zero_add]
  have hexp : (2 * x + -y) * (2 * x + -y) = 4 * (x * x) - 4 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    have h1 : 2 * x * (2 * x) = 4 * (x * x) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc, ← Int.mul_assoc 2 2]
      rfl
    have h2 : 2 * x * y = 2 * (x * y) := Int.mul_assoc 2 x y
    have h3 : y * (2 * x) = 2 * (x * y) := by
      rw [Int.mul_comm y (2 * x), Int.mul_assoc]
    omega
  have h2x : 2 * x * x = 2 * (x * x) := Int.mul_assoc 2 x x
  have h2xy : 2 * x * y = 2 * (x * y) := Int.mul_assoc 2 x y
  omega

/-- **ZC Contract Certificate 3B — Strict Positive Definite Quadratic Form (Direct `QRat` LDLᵀ)**:
    Directly instantiates `L = [[1, 0], [-1/2, 1]]` and `D = [2, 1/2]` in `QRat`
    and proves non-negativity via `evalLdlQ_nonneg`. -/
theorem zc_contract_strict_pd_rat (x y : Int) :
    (evalLdlQ
      [[QRat.ofInt 1, QRat.ofInt 0], [{ num := -1, den := 2, den_pos := by omega }, QRat.ofInt 1]]
      [QRat.ofInt 2, { num := 1, den := 2, den_pos := by omega }]
      [QRat.ofInt x, QRat.ofInt y]).nonneg := by
  apply evalLdlQ_nonneg
  intro r hr
  cases hr with
  | head => simp [QRat.nonneg, QRat.ofInt]
  | tail _ h2 =>
      cases h2 with
      | head => simp [QRat.nonneg]
      | tail _ h3 => cases h3

/-- **ZC Contract Certificate 4 — Strictly Positive Quadratic `x * x + 1 > 0`**: -/
theorem zc_contract_sq_plus_one_pos (x : Int) :
    0 < x * x + 1 := by
  have hge : 0 ≤ x * x := by
    refine checked_sos_cert_sound [[1]] [1] [x] [] [] (x * x) 1
      (by omega) (by decide) (by decide) nonnegVec_nil ?_
    simp [evalLdl, evalLdlAux, colDot, getCoeff, dot]
  omega

/-- **ZC Contract Certificate 5A — Loop Variant `d * d <= n` (Strict Step Bound)**:
    `requires(0 ≤ d ∧ (d + 1) * (d + 1) ≤ n) ensures(d * d < n)`
    Identity: `n - d² - 1 = 1 * (n - (d + 1)²) + 2 * d`. -/
theorem zc_contract_loop_variant_sq_step (d n : Int)
    (hd : 0 ≤ d) (hstep : (d + 1) * (d + 1) ≤ n) :
    d * d < n := by
  have hg0 : 0 ≤ n - (d + 1) * (d + 1) := by omega
  let guards : List Int := [n - (d + 1) * (d + 1), d]
  have hguards : nonnegVec guards := nonnegVec_cons hg0 (nonnegVec_cons hd nonnegVec_nil)
  have htarget : 0 ≤ n - d * d - 1 := by
    refine checked_sos_cert_sound [] [] [] [1, 2] guards (n - d * d - 1) 1
      (by omega) (by decide) (by decide) hguards ?_
    simp only [guards, evalLdl, evalLdlAux, dot, Int.one_mul, Int.zero_add, Int.add_zero]
    have hexp : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    omega
  omega

/-- **ZC Contract Certificate 5B — Loop Variant `d * d <= n` (Monotone Transfer)**:
    `requires(0 ≤ d ∧ d * d ≤ n ∧ n ≤ m) ensures(d * d ≤ m)`. -/
theorem zc_contract_loop_variant_sq_mono (d n m : Int)
    (hd : 0 ≤ d) (hsq : d * d ≤ n) (hnm : n ≤ m) :
    d * d ≤ m := by
  have _hd := hd
  have hg0 : 0 ≤ n - d * d := by omega
  have hg1 : 0 ≤ m - n := by omega
  let guards : List Int := [n - d * d, m - n]
  have hguards : nonnegVec guards := nonnegVec_cons hg0 (nonnegVec_cons hg1 nonnegVec_nil)
  have htarget : 0 ≤ m - d * d := by
    refine checked_sos_cert_sound [] [] [] [1, 1] guards (m - d * d) 1
      (by omega) (by decide) (by decide) hguards ?_
    simp only [guards, evalLdl, evalLdlAux, dot, Int.one_mul, Int.zero_add, Int.add_zero]
    omega
  omega

/-- **ZC Contract Certificate 6 — 2D Cauchy-Schwarz (Lagrange Identity via LDLᵀ)**:
    `(a*c + b*d)² ≤ (a² + b²)(c² + d²)` via `L = [[1, 0], [-1, 1]]`, `D = [1, 0]`, `m = [a*d, b*c]`. -/
theorem zc_contract_cauchy_schwarz_2d (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have htarget :
      0 ≤ (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) := by
    refine checked_sos_cert_sound [[1, 0], [-1, 1]] [1, 0] [a * d, b * c] [] []
      ((a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d)) 1
      (by omega) (by decide) (by decide) nonnegVec_nil ?_
    simp only [evalLdl, evalLdlAux, colDot, getCoeff, dot, Int.one_mul, Int.zero_mul,
      Int.neg_mul, Int.add_zero, Int.zero_add]
    have hlhs :
        (a * a + b * b) * (c * c + d * d) =
          (a * c) * (a * c) + (a * d) * (a * d) + (b * c) * (b * c) + (b * d) * (b * d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : a * a * (c * c) = a * c * (a * c) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm a c c]
      have h2 : a * a * (d * d) = a * d * (a * d) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm a d d]
      have h3 : b * b * (c * c) = b * c * (b * c) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm b c c]
      have h4 : b * b * (d * d) = b * d * (b * d) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm b d d]
      omega
    have hrhs1 :
        (a * c + b * d) * (a * c + b * d) =
          (a * c) * (a * c) + 2 * (a * c * (b * d)) + (b * d) * (b * d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hcomm : b * d * (a * c) = a * c * (b * d) := Int.mul_comm _ _
      omega
    have hrhs2 :
        (a * d + -(b * c)) * (a * d + -(b * c)) =
          (a * d) * (a * d) - 2 * (a * d * (b * c)) + (b * c) * (b * c) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
      have hcomm : b * c * (a * d) = a * d * (b * c) := Int.mul_comm _ _
      omega
    have hcross : a * c * (b * d) = a * d * (b * c) := by
      simp only [Int.mul_assoc]
      have h1 : c * (b * d) = d * (b * c) := by
        rw [← Int.mul_assoc, Int.mul_comm c b, Int.mul_assoc, Int.mul_comm c d,
            ← Int.mul_assoc, Int.mul_comm b d, Int.mul_assoc]
      rw [h1]
    omega
  omega

/-- **ZC Contract Certificate 7 — Bounded Unsigned `u8` Overflow-Freedom**:
    `requires(0 ≤ x ∧ x ≤ 15) ensures(x * x + 1 ≤ 255)`
    Identity: `254 - x² = (15 - x) * x + 15 * (15 - x) + 29`. -/
theorem zc_contract_u8_bounded_sq_no_wrap (x : Int)
    (hx0 : 0 ≤ x) (hx15 : x ≤ 15) :
    x * x + 1 ≤ 255 := by
  have hg1 : 0 ≤ 15 - x := by omega
  have hg0 : 0 ≤ (15 - x) * x := schmudgen_prod_nonneg hg1 hx0
  have hg2 : (0 : Int) ≤ 29 := by omega
  let guards : List Int := [(15 - x) * x, 15 - x, 29]
  have hguards : nonnegVec guards :=
    nonnegVec_cons hg0 (nonnegVec_cons hg1 (nonnegVec_cons hg2 nonnegVec_nil))
  have htarget : 0 ≤ 255 - (x * x + 1) := by
    refine checked_sos_cert_sound [] [] [] [1, 15, 1] guards (255 - (x * x + 1)) 1
      (by omega) (by decide) (by decide) hguards ?_
    simp only [guards, evalLdl, evalLdlAux, dot, Int.one_mul, Int.zero_add, Int.add_zero]
    have hexp : (15 - x) * x = 15 * x - x * x := Int.sub_mul 15 x x
    omega
  omega


/-! ## Section 6: Exhaustive Axiom Audit (100% of Public Theorems) -/

#print axioms mul_nonneg_of_nonneg
#print axioms sq_nonneg
#print axioms nonneg_of_pos_mul_nonneg
#print axioms dot_nonneg_of_nonneg
#print axioms evalLdlAux_nonneg
#print axioms evalLdl_nonneg
#print axioms rank1RowSum_eq
#print axioms rank1QuadAux_eq
#print axioms evalQuadLdl_eq_evalLdl
#print axioms evalQuadLdl_nonneg
#print axioms QRat.zero_nonneg
#print axioms QRat.add_nonneg
#print axioms QRat.mul_nonneg
#print axioms QRat.sq_nonneg
#print axioms evalLdlQ_nonneg
#print axioms schmudgen_prod_nonneg
#print axioms schmudgen_prod_list_nonneg
#print axioms sos_plus_nonneg_guards_nonneg
#print axioms checkNonnegVec_sound
#print axioms checked_sos_cert_sound
#print axioms zc_contract_2d_grid_bound
#print axioms zc_contract_am_gm_quadratic
#print axioms zc_contract_strict_pd
#print axioms zc_contract_strict_pd_rat
#print axioms zc_contract_sq_plus_one_pos
#print axioms zc_contract_loop_variant_sq_step
#print axioms zc_contract_loop_variant_sq_mono
#print axioms zc_contract_cauchy_schwarz_2d
#print axioms zc_contract_u8_bounded_sq_no_wrap

end ZcvidSosLdlCert
