/-!
# ZC Fractional Permissions (`iris_lean:Qp`), Walsh–Hadamard / Clifford (Bridge 02) & Delsarte–Gegenbauer Kissing-Number Certificates (Bridge 03)

Pure Lean 4.36.0 Core (`0` imports, `0` Mathlib, `0` `sorry`/`sorryAx`, `0` `native_decide`,
`-DwarningAsError=true`, `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`).

## Trust Boundary (Honest Separation)
- **Mechanically proved in this Lean 4.36.0 Core file**:
  1. **Section 1 — Fractional Permission Separation Algebra (`Qp`, GPU Bridge #5 / `iris_lean`)**:
     exact positive rationals, split conservation (`qp_split_sum`), `qp_lt_iff_exists_add`,
     exclusive write disjointness (`qp_exclusive_disjoint`, `qp_shared_read_not_write`,
     formalizing ZC's `mut T[]` vs `const T[]` Law of Exclusivity `E2012`), and `P`-way equal
     `par for` partition conservation (`qp_par_for_partition`).
  2. **Section 2 — Boolean Hypercube Walsh–Hadamard & Clifford Anticommutation (Bridge 02)**:
     universal Walsh character orthogonality (`walsh_orthogonality`), elementary and arbitrary-length
     butterfly Parseval doubling (`fwht_parseval_step`), universal FWHT Parseval identity
     (`walsh_parseval`) plus concrete `n = 2, 3` specializations (`walsh_parseval_n2`,
     `walsh_parseval_n3`), universal FWHT involution (`fwht_involution`), universal
     integer-scaled Clifford anticommutator tradeoff (`clifford_anticomm_tradeoff`:
     `⟨v, Av⟩² + ⟨v, Bv⟩² ≤ s² ‖v‖⁴`), and commuting counterexample guardrail.
  3. **Section 3 — Exact Delsarte–Gegenbauer Kissing-Number Dual Soundness (Bridge 03)**:
     universal spherical-code LP bound (`delsarte_spherical_code_bound`: `|C| * c_0 ≤ ∑ c_k`),
     exact rational normalized zonal Gegenbauer basis `P_k^{(d)}(t)`, concrete integer `E₈`
     witness `[6, 48, 150, 312, 399, 360, 165]` with universal nonpositivity on `[-1, 1/2]`
     and exact bound `|C| ≤ 240` (`e8_kissing_le_240`), plus Leech `Λ₂₄` (`≤ 196560`) witness
     and negative-coefficient anti-illusion guardrail.
- **Tested separately in C11 (`csrc/zcvid_walsh_delsarte.h`, `csrc/test_walsh_delsarte.c`)**:
  The C11 header is NOT CompCert-extracted from Lean; it is an independent, strict ISO C11,
  zero-malloc, zero-float implementation verified by CTest, UBSan, and `-Wl,--wrap=malloc`.
-/

namespace ZcvidIrisFracWalshCert

/-! ## Common Finite Sum Helpers -/

def finIntSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finIntSum (fun i => f i.succ)

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg

theorem finIntSum_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finIntSum f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finIntSum]
    have h0 := hf 0
    have h1 := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

theorem finIntSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finIntSum f = finIntSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finIntSum, h 0, ih (fun i => h i.succ)]

theorem finIntSum_add {n : Nat} (f g : Fin n → Int) :
    finIntSum (fun i => f i + g i) = finIntSum f + finIntSum g := by
  induction n with
  | zero => simp [finIntSum]
  | succ n ih =>
    simp only [finIntSum, ih]
    omega

theorem finIntSum_sub {n : Nat} (f g : Fin n → Int) :
    finIntSum (fun i => f i - g i) = finIntSum f - finIntSum g := by
  induction n with
  | zero => simp [finIntSum]
  | succ n ih =>
    simp only [finIntSum, ih]
    omega

theorem finIntSum_zero {n : Nat} : finIntSum (fun (_ : Fin n) => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finIntSum, ih]

theorem finIntSum_const {n : Nat} (v : Int) :
    finIntSum (fun (_ : Fin n) => v) = (n : Int) * v := by
  induction n with
  | zero => simp [finIntSum]
  | succ n ih =>
    change v + finIntSum (fun (_ : Fin n) => v) = ((n + 1 : Nat) : Int) * v
    rw [ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem finIntSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    c * finIntSum f = finIntSum (fun i => c * f i) := by
  induction n with
  | zero => simp [finIntSum]
  | succ n ih => simp [finIntSum, Int.mul_add, ih]

theorem finIntSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finIntSum f * c = finIntSum (fun i => f i * c) := by
  induction n with
  | zero => simp [finIntSum]
  | succ n ih => simp [finIntSum, Int.add_mul, ih]

theorem finIntSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finIntSum f ≤ finIntSum g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finIntSum]
    have h0 := h 0
    have h1 := ih (fun i => h i.succ)
    omega

theorem finIntSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finIntSum (fun i => finIntSum (fun j => f i j)) =
    finIntSum (fun j => finIntSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finIntSum]
    exact finIntSum_zero.symm
  | succ m ih =>
    simp only [finIntSum, ih]
    exact (finIntSum_add (fun j => f 0 j) (fun j => finIntSum (fun i => f i.succ j))).symm

theorem finIntSum_delta {n : Nat} (a : Fin n) (V : Int) :
    finIntSum (fun y : Fin n => if a = y then V else 0) = V := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases ?_ ?_ a
    · simp only [finIntSum, ite_true]
      have hz : finIntSum (fun j : Fin n => if (0 : Fin (n + 1)) = j.succ then V else 0) = 0 := by
        rw [finIntSum_congr (g := fun _ => 0) (fun j => by
          have hne : (0 : Fin (n + 1)) ≠ j.succ := fun h => by
            have := congrArg Fin.val h; simp at this
          simp [hne])]
        exact finIntSum_zero
      rw [hz, Int.add_zero]
    · intro j
      simp only [finIntSum]
      have hne0 : j.succ ≠ (0 : Fin (n + 1)) := fun h => by
        have := congrArg Fin.val h; simp at this
      simp only [hne0, ite_false, Int.zero_add]
      rw [finIntSum_congr (g := fun y => if j = y then V else 0) (fun y => by
        by_cases hjy : j = y
        · subst hjy; simp
        · have hne : j.succ ≠ y.succ := fun h => hjy (Fin.succ_inj.mp h)
          simp [hjy, hne])]
      exact ih j

/-! ============================================================================
## Section 1: Fractional Permission Separation Algebra (`Qp` / `iris_lean` GPU Bridge #5)
============================================================================ -/

/-- Exact positive rational number `num / den > 0` (`iris_lean` `Qp` model). -/
structure Qp where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace Qp

def one : Qp := ⟨1, 1, by omega, by omega⟩

def eq (a b : Qp) : Prop := a.num * b.den = b.num * a.den

def le (a b : Qp) : Prop := a.num * b.den ≤ b.num * a.den

def lt (a b : Qp) : Prop := a.num * b.den < b.num * a.den

/-- Valid fractional permission in `(0, 1]`. -/
def valid (q : Qp) : Prop := le q one

/-- Shared read permission (`const T[]`): any valid positive fraction `q ∈ (0, 1]`. -/
def canRead (q : Qp) : Prop := valid q

/-- Exclusive write permission (`mut T[]`): full ownership `q = 1`. -/
def canWrite (q : Qp) : Prop := eq q one

def add (a b : Qp) : Qp :=
  ⟨a.num * b.den + b.num * a.den,
   a.den * b.den,
   by
     have h1 : 0 < a.num * b.den := Nat.mul_pos a.num_pos b.den_pos
     omega,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Split permission `p` according to positive weights `a : b`. -/
def split (p : Qp) (a b : Nat) (ha : 0 < a) (hb : 0 < b) : Qp × Qp :=
  (⟨p.num * a, p.den * (a + b),
    Nat.mul_pos p.num_pos ha, Nat.mul_pos p.den_pos (by omega)⟩,
   ⟨p.num * b, p.den * (a + b),
    Nat.mul_pos p.num_pos hb, Nat.mul_pos p.den_pos (by omega)⟩)

/-- Equal share `1 / P` for `P`-way `par for`. -/
def unitShare (P : Nat) (hP : 0 < P) : Qp :=
  ⟨1, P, by omega, hP⟩

/-- Sum of `k + 1` equal copies of `q`. -/
def repeatAdd : Nat → Qp → Qp
  | 0, q => q
  | k + 1, q => add q (repeatAdd k q)

theorem eq_refl (a : Qp) : eq a a := rfl

theorem eq_symm {a b : Qp} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Qp} (hab : eq a b) (hbc : eq b c) : eq a c := by
  unfold eq at *
  have h1 : a.num * c.den * b.den = b.num * a.den * c.den := by
    calc a.num * c.den * b.den
        = a.num * b.den * c.den := by rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _ = b.num * a.den * c.den := by rw [hab]
  have h2 : b.num * a.den * c.den = c.num * a.den * b.den := by
    calc b.num * a.den * c.den
        = b.num * c.den * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _ = c.num * b.den * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right b.den_pos (h1.trans h2)

theorem add_comm (a b : Qp) : eq (add a b) (add b a) := by
  unfold eq add
  simp only
  rw [Nat.add_comm (a.num * b.den) (b.num * a.den), Nat.mul_comm a.den b.den]

theorem add_congr {a1 a2 b1 b2 : Qp} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (add a1 b1) (add a2 b2) := by
  unfold eq add at *
  simp only
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm b1.den a2.den b2.den, ← Nat.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
          rw [Nat.mul_assoc, Nat.mul_comm b1.den b2.den, Nat.mul_left_comm a1.den b2.den b1.den,
              ← Nat.mul_assoc]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
          rw [Nat.mul_assoc, Nat.mul_comm a2.den b2.den, Nat.mul_left_comm a1.den b2.den a2.den,
              ← Nat.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
          rw [Nat.mul_assoc, Nat.mul_comm a1.den a2.den, Nat.mul_left_comm b1.den a2.den a1.den,
              ← Nat.mul_assoc, Nat.mul_comm b1.den a1.den]
  rw [h1, h2]

/-- **Theorem 1.1 (`qp_split_sum`)**: Splitting `p` in any positive ratio `a : b`
    strictly conserves total permission: `(split p a b).1 + (split p a b).2 = p`. -/
theorem qp_split_sum (p : Qp) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    eq (add (split p a b ha hb).1 (split p a b ha hb).2) p := by
  unfold eq add split
  simp only
  have hfact : p.num * a * (p.den * (a + b)) + p.num * b * (p.den * (a + b))
             = (p.num * (a + b)) * (p.den * (a + b)) := by
    rw [← Nat.add_mul, ← Nat.mul_add]
  rw [hfact]
  calc p.num * (a + b) * (p.den * (a + b)) * p.den
      = p.num * ((a + b) * (p.den * (a + b)) * p.den) := by
        rw [Nat.mul_assoc p.num (a + b) (p.den * (a + b)),
            Nat.mul_assoc p.num ((a + b) * (p.den * (a + b))) p.den]
    _ = p.num * (p.den * (a + b) * (p.den * (a + b))) := by
        congr 1
        calc (a + b) * (p.den * (a + b)) * p.den
            = (a + b) * p.den * (p.den * (a + b)) := by
              rw [Nat.mul_assoc, Nat.mul_comm (p.den * (a + b)) p.den, ← Nat.mul_assoc]
          _ = p.den * (a + b) * (p.den * (a + b)) := by
              rw [Nat.mul_comm (a + b) p.den]

/-- **Theorem 1.2 (`qp_split_strict_lt`)**: Each split piece is strictly smaller than `p`. -/
theorem qp_split_strict_lt (p : Qp) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    lt (split p a b ha hb).1 p ∧ lt (split p a b ha hb).2 p := by
  unfold lt split
  simp only
  have hpd : 0 < p.num * p.den := Nat.mul_pos p.num_pos p.den_pos
  constructor
  · have hlhs : p.num * a * p.den = (p.num * p.den) * a := by
      rw [Nat.mul_assoc, Nat.mul_comm a p.den, ← Nat.mul_assoc]
    have hrhs : p.num * (p.den * (a + b)) = (p.num * p.den) * (a + b) := by
      rw [Nat.mul_assoc]
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpd
  · have hlhs : p.num * b * p.den = (p.num * p.den) * b := by
      rw [Nat.mul_assoc, Nat.mul_comm b p.den, ← Nat.mul_assoc]
    have hrhs : p.num * (p.den * (a + b)) = (p.num * p.den) * (a + b) := by
      rw [Nat.mul_assoc]
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpd

/-- **Theorem 1.3 (`qp_lt_iff_exists_add`, `iris_lean:Frac.Qp.lt_iff_exists_add`)**:
    `a < b` if and only if there exists a positive fractional permission `c` with `a + c = b`. -/
theorem qp_lt_iff_exists_add (a b : Qp) :
    lt a b ↔ ∃ c : Qp, eq (add a c) b := by
  constructor
  · intro hlt
    unfold lt at hlt
    let diffNum : Nat := b.num * a.den - a.num * b.den
    have hdiff_pos : 0 < diffNum := by omega
    let c : Qp := ⟨diffNum, a.den * b.den, hdiff_pos, Nat.mul_pos a.den_pos b.den_pos⟩
    refine ⟨c, ?_⟩
    unfold eq add
    simp only [c]
    have hsub : a.num * b.den + diffNum = b.num * a.den := by omega
    have h1 : a.num * (a.den * b.den) + diffNum * a.den = (a.num * b.den + diffNum) * a.den := by
      rw [Nat.add_mul]
      congr 1
      rw [Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
    rw [h1, hsub]
    calc b.num * a.den * a.den * b.den
        = b.num * (a.den * a.den * b.den) := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      _ = b.num * (a.den * (a.den * b.den)) := by rw [Nat.mul_assoc a.den a.den b.den]
  · intro ⟨c, hceq⟩
    unfold eq add at hceq
    simp only at hceq
    unfold lt
    have hc_pos : 0 < c.num * a.den * b.den :=
      Nat.mul_pos (Nat.mul_pos c.num_pos a.den_pos) b.den_pos
    have h1 : a.num * b.den * c.den + c.num * a.den * b.den = b.num * a.den * c.den := by
      calc a.num * b.den * c.den + c.num * a.den * b.den
          = a.num * c.den * b.den + c.num * a.den * b.den := by
            congr 1; rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
        _ = (a.num * c.den + c.num * a.den) * b.den := (Nat.add_mul _ _ _).symm
        _ = b.num * (a.den * c.den) := hceq
        _ = b.num * a.den * c.den := (Nat.mul_assoc _ _ _).symm
    have hlt_mul : a.num * b.den * c.den < b.num * a.den * c.den := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt_mul

/-- **Theorem 1.4 (`qp_exclusive_disjoint`, ZC Law of Exclusivity `E2012`)**:
    If `p` holds exclusive write permission (`mut T[]`, `p = 1`), then NO other positive
    permission `q` (neither a `const T[]` reader nor a second `mut T[]` writer) can
    validly coexist with `p`: `¬ valid (p + q)`. -/
theorem qp_exclusive_disjoint (p q : Qp) (hw : canWrite p) : ¬ valid (add p q) := by
  intro hv
  unfold canWrite eq one at hw
  unfold valid le add one at hv
  simp only [Nat.mul_one, Nat.one_mul] at hw hv
  have hqpos : 0 < q.num * p.den := Nat.mul_pos q.num_pos p.den_pos
  rw [hw] at hv
  omega

/-- **Theorem 1.5 (`qp_shared_read_not_write`)**:
    Whenever two permissions `a, b` coexist validly (`a + b ≤ 1`), neither holds
    exclusive write permission (`¬ canWrite a ∧ ¬ canWrite b`). -/
theorem qp_shared_read_not_write (a b : Qp) (hv : valid (add a b)) :
    ¬ canWrite a ∧ ¬ canWrite b := by
  constructor
  · intro hwa
    exact qp_exclusive_disjoint a b hwa hv
  · intro hwb
    have hv' : valid (add b a) := by
      unfold valid le add one at hv ⊢
      simp only [Nat.mul_one, Nat.one_mul] at hv ⊢
      rw [Nat.add_comm (b.num * a.den) (a.num * b.den), Nat.mul_comm b.den a.den]
      exact hv
    exact qp_exclusive_disjoint b a hwb hv'

private theorem repeatAdd_formula (k : Nat) (q : Qp) :
    eq (repeatAdd k q) ⟨(k + 1) * q.num, q.den, Nat.mul_pos (by omega) q.num_pos, q.den_pos⟩ := by
  induction k with
  | zero =>
    unfold repeatAdd eq
    simp only [Nat.zero_add, Nat.one_mul]
  | succ k ih =>
    have hstep : eq (add q (repeatAdd k q))
        (add q ⟨(k + 1) * q.num, q.den, Nat.mul_pos (by omega) q.num_pos, q.den_pos⟩) :=
      add_congr (eq_refl q) ih
    refine eq_trans hstep ?_
    unfold eq add
    simp only
    have h1 : q.num * q.den + (k + 1) * q.num * q.den = (k + 2) * q.num * q.den := by
      rw [← Nat.add_mul]
      congr 1
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    rw [h1]
    rw [Nat.mul_assoc ((k + 2) * q.num) q.den q.den]

/-- **Theorem 1.6 (`qp_par_for_partition`)**:
    For ANY `P ≥ 1` parallel workers in a `par for` loop, partitioning `1` into `P`
    equal shares `1 / P` guarantees:
    1. Every worker holds a valid shared read permission `canRead (1 / P)`.
    2. For `P ≥ 2`, no worker can mutate (`¬ canWrite (1 / P)`).
    3. Recombining all `P` shares restores full exclusive write permission `canWrite (∑ 1/P)`. -/
theorem qp_par_for_partition (P : Nat) (hP : 0 < P) :
    canRead (unitShare P hP) ∧
    (2 ≤ P → ¬ canWrite (unitShare P hP)) ∧
    canWrite (repeatAdd (P - 1) (unitShare P hP)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold canRead valid le unitShare one
    simp only [Nat.mul_one, Nat.one_mul]
    omega
  · intro hP2 hw
    unfold canWrite eq unitShare one at hw
    simp only [Nat.mul_one, Nat.one_mul] at hw
    omega
  · unfold canWrite
    have hrep := repeatAdd_formula (P - 1) (unitShare P hP)
    refine eq_trans hrep ?_
    unfold eq unitShare one
    simp only [Nat.mul_one, Nat.one_mul]
    omega

end Qp

/-! ============================================================================
## Section 2: Boolean Hypercube Walsh–Hadamard & Clifford Anticommutation (Bridge 02)
============================================================================ -/

abbrev Vec (n : Nat) := Fin n → Bool

def decEqVec : {n : Nat} → (x y : Vec n) → Decidable (x = y)
  | 0, _, _ => isTrue (by funext i; exact Fin.elim0 i)
  | _ + 1, x, y =>
    match inferInstanceAs (Decidable (x 0 = y 0)),
          decEqVec (fun i => x i.succ) (fun i => y i.succ) with
    | isTrue h0, isTrue ht =>
      isTrue (by funext i; refine Fin.cases h0 (fun j => congrFun ht j) i)
    | isFalse h0, _ => isFalse (fun h => h0 (congrFun h 0))
    | _, isFalse ht => isFalse (fun h => ht (by funext j; exact congrFun h j.succ))

instance instDecidableEqVec {n : Nat} : DecidableEq (Vec n) :=
  fun x y => decEqVec x y

def consVec {n : Nat} (b : Bool) (x : Vec n) : Vec (n + 1) := Fin.cases b x

def tailVec {n : Nat} (x : Vec (n + 1)) : Vec n := fun i => x i.succ

theorem consVec_zero {n : Nat} (b : Bool) (x : Vec n) : consVec b x 0 = b := rfl

theorem tailVec_consVec {n : Nat} (b : Bool) (x : Vec n) : tailVec (consVec b x) = x := rfl

theorem consVec_eta {n : Nat} (x : Vec (n + 1)) : consVec (x 0) (tailVec x) = x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

/-- Exact sum over the entire `n`-dimensional Boolean hypercube `{0, 1}^n`. -/
def cubeSum : {n : Nat} → (Vec n → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | _ + 1, f => cubeSum (fun x => f (consVec false x)) + cubeSum (fun x => f (consVec true x))

theorem cubeSum_congr {n : Nat} {f g : Vec n → Int} (h : ∀ x, f x = g x) :
    cubeSum f = cubeSum g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [cubeSum]
    rw [ih (fun x => h (consVec false x)), ih (fun x => h (consVec true x))]

theorem cubeSum_add {n : Nat} (f g : Vec n → Int) :
    cubeSum (fun x => f x + g x) = cubeSum f + cubeSum g := by
  induction n with
  | zero => simp [cubeSum]
  | succ n ih =>
    simp only [cubeSum, ih]
    omega

theorem cubeSum_zero {n : Nat} : cubeSum (fun (_ : Vec n) => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cubeSum, ih]

theorem cubeSum_const {n : Nat} (c : Int) :
    cubeSum (fun (_ : Vec n) => c) = (2 ^ n : Int) * c := by
  induction n with
  | zero => simp [cubeSum]
  | succ n ih =>
    simp only [cubeSum, ih]
    have hpow : ((2 : Int) ^ (n + 1)) = (2 : Int) ^ n + (2 : Int) ^ n := by
      rw [Int.pow_succ]; omega
    rw [hpow, Int.add_mul]

theorem cubeSum_mul_left {n : Nat} (c : Int) (f : Vec n → Int) :
    c * cubeSum f = cubeSum (fun x => c * f x) := by
  induction n with
  | zero => simp [cubeSum]
  | succ n ih => simp [cubeSum, Int.mul_add, ih]

theorem cubeSum_swap {m n : Nat} (f : Vec m → Vec n → Int) :
    cubeSum (fun x => cubeSum (fun y => f x y)) =
    cubeSum (fun y => cubeSum (fun x => f x y)) := by
  induction m with
  | zero =>
    simp only [cubeSum]
  | succ m ih =>
    simp only [cubeSum, ih]
    exact (cubeSum_add (fun y => cubeSum (fun x => f (consVec false x) y))
                       (fun y => cubeSum (fun x => f (consVec true x) y))).symm

/-- Sign factor `(-1)^{a ∧ b}` as a non-dependent `Bool → Bool → Int` function. -/
def bitSign (a b : Bool) : Int := if a && b then -1 else 1

theorem bitSign_comm (a b : Bool) : bitSign a b = bitSign b a := by
  cases a <;> cases b <;> rfl

theorem bitSign_sq (a b : Bool) : bitSign a b * bitSign a b = 1 := by
  cases a <;> cases b <;> rfl

/-- Walsh character `χ_s(x) = (-1)^{⟨s, x⟩}` on `(ℤ/2ℤ)^n`. -/
def walshChar : {n : Nat} → Vec n → Vec n → Int
  | 0, _, _ => 1
  | _ + 1, s, x => bitSign (s 0) (x 0) * walshChar (tailVec s) (tailVec x)

theorem walshChar_symm {n : Nat} (s x : Vec n) : walshChar s x = walshChar x s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [walshChar, bitSign_comm (s 0) (x 0), ih]

theorem walshChar_sq {n : Nat} (s x : Vec n) : walshChar s x * walshChar s x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [walshChar]
    have hrearr : ∀ a b : Int, (a * b) * (a * b) = (a * a) * (b * b) := by
      intro a b
      rw [Int.mul_assoc a b (a * b), Int.mul_comm b (a * b), Int.mul_assoc a b b,
          ← Int.mul_assoc a a (b * b)]
    rw [hrearr, bitSign_sq, ih]; rfl

/-- **Theorem 2.1 (`walsh_orthogonality`)**:
    Universal orthogonality of Walsh characters on `(ℤ/2ℤ)^n` for ALL `n`:
      `∑_{x ∈ {0,1}^n} χ_s(x) · χ_t(x) = if s = t then 2^n else 0`. -/
theorem walsh_orthogonality {n : Nat} (s t : Vec n) :
    cubeSum (fun x => walshChar s x * walshChar t x) = if s = t then (2 ^ n : Int) else 0 := by
  induction n with
  | zero =>
    have hst : s = t := by funext i; exact Fin.elim0 i
    simp [cubeSum, walshChar, hst]
  | succ n ih =>
    simp only [cubeSum, walshChar, consVec_zero, tailVec_consVec]
    have hsplit : ∀ b : Bool,
        cubeSum (fun x =>
          (bitSign (s 0) b * walshChar (tailVec s) x) *
          (bitSign (t 0) b * walshChar (tailVec t) x)) =
        (bitSign (s 0) b * bitSign (t 0) b) *
        cubeSum (fun x => walshChar (tailVec s) x * walshChar (tailVec t) x) := by
      intro b
      rw [cubeSum_mul_left]
      apply cubeSum_congr; intro x
      have hrearr : ∀ a c u v : Int, (a * u) * (c * v) = (a * c) * (u * v) := by
        intro a c u v
        rw [Int.mul_assoc a u (c * v), ← Int.mul_assoc u c v, Int.mul_comm u c,
            Int.mul_assoc c u v, ← Int.mul_assoc a c (u * v)]
      exact hrearr _ _ _ _
    rw [hsplit false, hsplit true, ih (tailVec s) (tailVec t)]
    by_cases hhead : s 0 = t 0
    · by_cases htail : tailVec s = tailVec t
      · have hst : s = t := by
          funext i; refine Fin.cases hhead (fun j => congrFun htail j) i
        simp only [hst, ite_true, bitSign_sq, Int.one_mul, Int.pow_succ]
        omega
      · have hne : s ≠ t := fun h => htail (by funext j; exact congrFun h j.succ)
        simp [htail, hne]
    · have hne : s ≠ t := fun h => hhead (congrFun h 0)
      have hcancel : bitSign (s 0) false * bitSign (t 0) false +
                     bitSign (s 0) true * bitSign (t 0) true = 0 := by
        cases hs0 : s 0 <;> cases ht0 : t 0 <;> simp_all [bitSign]
      rw [← Int.add_mul, hcancel, Int.zero_mul]
      simp [hne]

/-- Recursive butterfly Fast Walsh–Hadamard Transform (`fwht`), matching `zc_fwht_i64`. -/
def fwht : {n : Nat} → (Vec n → Int) → (Vec n → Int)
  | 0, f => f
  | _ + 1, f =>
    let f0 := fwht (fun x => f (consVec false x))
    let f1 := fwht (fun x => f (consVec true x))
    fun s => if s 0 then f0 (tailVec s) - f1 (tailVec s)
             else f0 (tailVec s) + f1 (tailVec s)

/-- Direct Walsh–Hadamard transform `f̂(s) = ∑_x χ_s(x) f(x)`. -/
def walshTransform {n : Nat} (f : Vec n → Int) (s : Vec n) : Int :=
  cubeSum (fun x => walshChar s x * f x)

/-- **Theorem 2.2 (`fwht_eq_walshTransform`)**:
    The recursive butterfly `fwht` computes the exact Walsh–Hadamard transform for ALL `n`. -/
theorem fwht_eq_walshTransform {n : Nat} (f : Vec n → Int) (s : Vec n) :
    fwht f s = walshTransform f s := by
  induction n with
  | zero =>
    have heq : s = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    subst heq
    simp [fwht, walshTransform, cubeSum, walshChar]
  | succ n ih =>
    simp only [fwht, walshTransform, cubeSum, walshChar, consVec_zero, tailVec_consVec]
    have h0 := ih (fun x => f (consVec false x)) (tailVec s)
    have h1 := ih (fun x => f (consVec true x)) (tailVec s)
    rw [h0, h1]
    unfold walshTransform
    cases hs0 : s 0
    · simp only [bitSign, Bool.false_and, Bool.false_eq_true, ite_false, Int.one_mul]
    · simp only [bitSign, Bool.true_and, Bool.and_false, Bool.false_eq_true, ite_true, ite_false,
                 Int.one_mul, Int.neg_mul]
      have hneg : cubeSum (fun x => -(walshChar (tailVec s) x * f (consVec true x)))
                = - cubeSum (fun x => walshChar (tailVec s) x * f (consVec true x)) := by
        have hmul := cubeSum_mul_left (-1) (fun x => walshChar (tailVec s) x * f (consVec true x))
        rw [cubeSum_congr (g := fun x => (-1) * (walshChar (tailVec s) x * f (consVec true x)))
              (fun _ => by omega)]
        rw [← hmul]; omega
      rw [hneg]; omega

/-- **Theorem 2.3 (`fwht_parseval_step`)**:
    General recursive butterfly doubling identity for arbitrary half-length `k`:
      `∑_i ((u_i + v_i)² + (u_i - v_i)²) = 2 · (∑_i u_i² + ∑_i v_i²)`. -/
theorem fwht_parseval_step {k : Nat} (u v : Fin k → Int) :
    finIntSum (fun i => (u i + v i) * (u i + v i) + (u i - v i) * (u i - v i)) =
    2 * (finIntSum (fun i => u i * u i) + finIntSum (fun i => v i * v i)) := by
  have helem : ∀ a b : Int, (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
    intro a b
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm b a]
    omega
  rw [finIntSum_congr (fun i => helem (u i) (v i)), ← finIntSum_mul_left, finIntSum_add]

/-- **Theorem 2.4 (`walsh_parseval`)**:
    Universal Parseval identity for `fwht` on `(ℤ/2ℤ)^n` for ALL `n`:
      `∑_s (fwht f s)² = 2^n · ∑_x (f x)²`. -/
theorem walsh_parseval {n : Nat} (f : Vec n → Int) :
    cubeSum (fun s => fwht f s * fwht f s) = (2 ^ n : Int) * cubeSum (fun x => f x * f x) := by
  induction n with
  | zero =>
    simp [cubeSum, fwht]
  | succ n ih =>
    let f0 := fun x : Vec n => f (consVec false x)
    let f1 := fun x : Vec n => f (consVec true x)
    have hsplit : cubeSum (fun s : Vec (n + 1) => fwht f s * fwht f s) =
        cubeSum (fun t : Vec n =>
          (fwht f0 t + fwht f1 t) * (fwht f0 t + fwht f1 t) +
          (fwht f0 t - fwht f1 t) * (fwht f0 t - fwht f1 t)) := by
      simp only [cubeSum, fwht, consVec]
      rw [← cubeSum_add]
      rfl
    have helem : ∀ a b : Int, (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
      intro a b
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.mul_comm b a]
      omega
    rw [hsplit, cubeSum_congr (fun t => helem (fwht f0 t) (fwht f1 t)),
        ← cubeSum_mul_left, cubeSum_add, ih f0, ih f1]
    simp only [cubeSum, f0, f1]
    rw [← Int.mul_add, ← Int.mul_assoc, Int.pow_succ, Int.mul_comm ((2 : Int) ^ n) 2]

/-- Concrete Parseval specialization for `n = 2` (`4`-point FWHT). -/
theorem walsh_parseval_n2 (f : Vec 2 → Int) :
    cubeSum (fun s => fwht f s * fwht f s) = 4 * cubeSum (fun x => f x * f x) :=
  walsh_parseval f

/-- Concrete Parseval specialization for `n = 3` (`8`-point FWHT). -/
theorem walsh_parseval_n3 (f : Vec 3 → Int) :
    cubeSum (fun s => fwht f s * fwht f s) = 8 * cubeSum (fun x => f x * f x) :=
  walsh_parseval f

/-- **Theorem 2.5 (`fwht_involution`)**:
    Universal exact involution `FWHT(FWHT(f))(x) = 2^n · f(x)` for ALL `n`. -/
theorem fwht_involution {n : Nat} (f : Vec n → Int) (x : Vec n) :
    fwht (fwht f) x = (2 ^ n : Int) * f x := by
  rw [fwht_eq_walshTransform]
  unfold walshTransform
  have hexp : cubeSum (fun s => walshChar x s * fwht f s) =
      cubeSum (fun s => cubeSum (fun y => walshChar x s * (walshChar s y * f y))) := by
    apply cubeSum_congr; intro s
    rw [fwht_eq_walshTransform]
    unfold walshTransform
    exact cubeSum_mul_left (walshChar x s) _
  rw [hexp, cubeSum_swap]
  have hinner : ∀ y : Vec n,
      cubeSum (fun s => walshChar x s * (walshChar s y * f y)) =
      (if x = y then (2 ^ n : Int) else 0) * f y := by
    intro y
    have hrearr : ∀ s : Vec n,
        walshChar x s * (walshChar s y * f y) = (walshChar x s * walshChar y s) * f y := by
      intro s
      rw [walshChar_symm s y, Int.mul_assoc]
    rw [cubeSum_congr hrearr]
    have hpull : cubeSum (fun s => (walshChar x s * walshChar y s) * f y) =
        cubeSum (fun s => walshChar x s * walshChar y s) * f y := by
      rw [Int.mul_comm, cubeSum_mul_left]
      exact cubeSum_congr (fun s => Int.mul_comm _ _)
    rw [hpull, walsh_orthogonality x y]
  rw [cubeSum_congr hinner]
  -- Evaluate ∑_y (if x = y then 2^n else 0) * f y = 2^n * f x
  have hdelta : ∀ {m : Nat} (a : Vec m) (g : Vec m → Int),
      cubeSum (fun y => if a = y then g y else 0) = g a := by
    intro m
    induction m with
    | zero =>
      intro a g
      have ha : a = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      simp [cubeSum, ha]
    | succ m ihm =>
      intro a g
      simp only [cubeSum]
      cases ha0 : a 0
      · have htrue : cubeSum (fun y => if a = consVec true y then g (consVec true y) else 0) = 0 := by
          rw [cubeSum_congr (g := fun _ => 0) (fun y => by
            have hne : a ≠ consVec true y := fun h => by
              have h0 := congrFun h 0; simp [consVec, ha0] at h0
            simp [hne])]
          exact cubeSum_zero
        rw [htrue, Int.add_zero]
        rw [cubeSum_congr (g := fun y => if tailVec a = y then g (consVec false y) else 0) (fun y => by
          by_cases hty : tailVec a = y
          · have haeq : a = consVec false y := by
              rw [← hty, ← ha0]; exact (consVec_eta a).symm
            simp [haeq, tailVec_consVec]
          · have hne : a ≠ consVec false y := fun h => hty (by
              funext j; have := congrFun h j.succ; exact this)
            simp [hty, hne])]
        rw [ihm (tailVec a) (fun y => g (consVec false y)), ← ha0, consVec_eta]
      · have hfalse : cubeSum (fun y => if a = consVec false y then g (consVec false y) else 0) = 0 := by
          rw [cubeSum_congr (g := fun _ => 0) (fun y => by
            have hne : a ≠ consVec false y := fun h => by
              have h0 := congrFun h 0; simp [consVec, ha0] at h0
            simp [hne])]
          exact cubeSum_zero
        rw [hfalse, Int.zero_add]
        rw [cubeSum_congr (g := fun y => if tailVec a = y then g (consVec true y) else 0) (fun y => by
          by_cases hty : tailVec a = y
          · have haeq : a = consVec true y := by
              rw [← hty, ← ha0]; exact (consVec_eta a).symm
            simp [haeq, tailVec_consVec]
          · have hne : a ≠ consVec true y := fun h => hty (by
              funext j; have := congrFun h j.succ; exact this)
            simp [hty, hne])]
        rw [ihm (tailVec a) (fun y => g (consVec true y)), ← ha0, consVec_eta]
  rw [cubeSum_congr (g := fun y => if x = y then (2 ^ n : Int) * f y else 0) (fun y => by
    by_cases hxy : x = y <;> simp [hxy])]
  exact hdelta x (fun y => (2 ^ n : Int) * f y)

/-! ### Universal Integer Cauchy–Schwarz & Clifford Anticommutator Tradeoff -/

def dotInt {n : Nat} (u v : Fin n → Int) : Int :=
  finIntSum (fun i => u i * v i)

def matVec {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) : Int :=
  finIntSum (fun j => A i j * v j)

def matMul {n : Nat} (A B : Fin n → Fin n → Int) (i j : Fin n) : Int :=
  finIntSum (fun k => A i k * B k j)

def quadForm {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n → Int) : Int :=
  dotInt v (matVec A v)

/-- **Theorem 2.6 (`int_cauchy_schwarz`)**:
    Universal Cauchy–Schwarz over `ℤ^n`: `⟨u, v⟩² ≤ ‖u‖² · ‖v‖²` (Lagrange identity). -/
theorem int_cauchy_schwarz {n : Nat} (u v : Fin n → Int) :
    dotInt u v * dotInt u v ≤ dotInt u u * dotInt v v := by
  -- 0 ≤ ∑_{i,j} (u_i v_j - u_j v_i)^2 = 2 (‖u‖² ‖v‖² - ⟨u, v⟩²)
  have hlagrange :
      finIntSum (fun i => finIntSum (fun j =>
        (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      2 * (dotInt u u * dotInt v v - dotInt u v * dotInt u v) := by
    have hexpand : ∀ i j : Fin n,
        (u i * v j - u j * v i) * (u i * v j - u j * v i) =
        (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) -
        2 * ((u i * v i) * (u j * v j)) := by
      intro i j
      have hp1 : (u i * v j) * (u i * v j) = (u i * u i) * (v j * v j) := by
        rw [Int.mul_assoc (u i) (v j), Int.mul_comm (v j) (u i * v j),
            Int.mul_assoc (u i) (v j) (v j), ← Int.mul_assoc (u i) (u i)]
      have hp2 : (u j * v i) * (u j * v i) = (u j * u j) * (v i * v i) := by
        rw [Int.mul_assoc (u j) (v i), Int.mul_comm (v i) (u j * v i),
            Int.mul_assoc (u j) (v i) (v i), ← Int.mul_assoc (u j) (u j)]
      have hp3 : (u i * v j) * (u j * v i) = (u i * v i) * (u j * v j) := by
        rw [Int.mul_assoc (u i) (v j), Int.mul_comm (v j) (u j * v i),
            Int.mul_assoc (u j) (v i) (v j), Int.mul_comm (u j) (v i * v j),
            Int.mul_assoc (v i) (v j) (u j), ← Int.mul_assoc (u i) (v i),
            Int.mul_comm (v j) (u j)]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hp1, hp2, hp3,
          Int.mul_comm (u j * v i) (u i * v j), hp3]
      omega
    rw [finIntSum_congr (fun i => finIntSum_congr (fun j => hexpand i j))]
    rw [finIntSum_congr (fun i => finIntSum_sub _ _), finIntSum_sub]
    rw [finIntSum_congr (fun i => finIntSum_add _ _), finIntSum_add]
    have hterm1 : finIntSum (fun i => finIntSum (fun j => (u i * u i) * (v j * v j))) =
        dotInt u u * dotInt v v := by
      unfold dotInt
      rw [finIntSum_mul_right]
      exact finIntSum_congr (fun i => (finIntSum_mul_left (u i * u i) _).symm)
    have hterm2 : finIntSum (fun i => finIntSum (fun j => (u j * u j) * (v i * v i))) =
        dotInt u u * dotInt v v := by
      rw [finIntSum_swap]
      exact hterm1
    have hterm3 : finIntSum (fun i => finIntSum (fun j => 2 * ((u i * v i) * (u j * v j)))) =
        2 * (dotInt u v * dotInt u v) := by
      rw [finIntSum_congr (fun i => (finIntSum_mul_left 2 _).symm), ← finIntSum_mul_left]
      congr 1
      unfold dotInt
      rw [finIntSum_mul_right]
      exact finIntSum_congr (fun i => (finIntSum_mul_left (u i * v i) _).symm)
    rw [hterm1, hterm2, hterm3]
    omega
  have hnn : 0 ≤ finIntSum (fun i => finIntSum (fun j =>
      (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    finIntSum_nonneg _ (fun i => finIntSum_nonneg _ (fun j => int_sq_nonneg _))
  rw [hlagrange] at hnn
  omega

private theorem dot_matVec_symm {n : Nat} (A B : Fin n → Fin n → Int)
    (hAsym : ∀ i j, A i j = A j i) (v : Fin n → Int) :
    dotInt (matVec A v) (matVec B v) = quadForm (matMul A B) v := by
  dsimp only [dotInt, quadForm, matVec, matMul]
  have hlhs : finIntSum (fun k => finIntSum (fun i => A k i * v i) * finIntSum (fun j => B k j * v j)) =
      finIntSum (fun k => finIntSum (fun i => finIntSum (fun j => (A i k * v i) * (B k j * v j)))) := by
    apply finIntSum_congr; intro k
    rw [finIntSum_mul_right]
    apply finIntSum_congr; intro i
    rw [hAsym k i, finIntSum_mul_left]
  have hrhs : finIntSum (fun i => v i * finIntSum (fun j => finIntSum (fun k => A i k * B k j) * v j)) =
      finIntSum (fun i => finIntSum (fun j => finIntSum (fun k => (A i k * v i) * (B k j * v j)))) := by
    apply finIntSum_congr; intro i
    rw [finIntSum_mul_left]
    apply finIntSum_congr; intro j
    rw [finIntSum_mul_right, finIntSum_mul_left]
    apply finIntSum_congr; intro k
    rw [← Int.mul_assoc (v i) (A i k * B k j) (v j), ← Int.mul_assoc (v i) (A i k) (B k j),
        Int.mul_comm (v i) (A i k), Int.mul_assoc (A i k * v i) (B k j) (v j)]
  rw [hlhs, hrhs]
  calc finIntSum (fun k => finIntSum (fun i => finIntSum (fun j => (A i k * v i) * (B k j * v j))))
      = finIntSum (fun i => finIntSum (fun k => finIntSum (fun j => (A i k * v i) * (B k j * v j)))) :=
        finIntSum_swap _
    _ = finIntSum (fun i => finIntSum (fun j => finIntSum (fun k => (A i k * v i) * (B k j * v j)))) :=
        finIntSum_congr (fun i => finIntSum_swap _)

/-- **Theorem 2.7 (`clifford_anticomm_tradeoff`, Bridge 02 — Universal Integer-Scaled)**:
    For ANY dimension `n`, integer scale `s`, symmetric matrices `A, B` satisfying
    `A² = s² I`, `B² = s² I`, and `AB + BA = 0`, and ANY integer vector `v`:
      `⟨v, Av⟩² + ⟨v, Bv⟩² ≤ s² · ‖v‖⁴`. -/
theorem clifford_anticomm_tradeoff {n : Nat} (s : Int) (A B : Fin n → Fin n → Int)
    (hAsym : ∀ i j, A i j = A j i) (hBsym : ∀ i j, B i j = B j i)
    (hA2 : ∀ i j, matMul A A i j = if i = j then s * s else 0)
    (hB2 : ∀ i j, matMul B B i j = if i = j then s * s else 0)
    (hAnti : ∀ i j, matMul A B i j + matMul B A i j = 0)
    (v : Fin n → Int) :
    quadForm A v * quadForm A v + quadForm B v * quadForm B v ≤
    (s * s) * (dotInt v v * dotInt v v) := by
  let a : Int := quadForm A v
  let b : Int := quadForm B v
  let y : Fin n → Int := fun i => a * matVec A v i + b * matVec B v i
  -- Step 1: ⟨v, y⟩ = a² + b²
  have hvy : dotInt v y = a * a + b * b := by
    unfold dotInt y
    rw [finIntSum_congr (fun i => by rw [Int.mul_add]), finIntSum_add]
    have h1 : finIntSum (fun i => v i * (a * matVec A v i)) = a * a := by
      rw [finIntSum_congr (fun i => by rw [← Int.mul_assoc, Int.mul_comm (v i) a, Int.mul_assoc]),
          ← finIntSum_mul_left]
      rfl
    have h2 : finIntSum (fun i => v i * (b * matVec B v i)) = b * b := by
      rw [finIntSum_congr (fun i => by rw [← Int.mul_assoc, Int.mul_comm (v i) b, Int.mul_assoc]),
          ← finIntSum_mul_left]
      rfl
    rw [h1, h2]
  -- Step 2: ‖y‖² = (a² + b²) * s² * ‖v‖²
  have hqA2 : quadForm (matMul A A) v = (s * s) * dotInt v v := by
    dsimp only [quadForm, dotInt, matVec]
    rw [finIntSum_mul_left]
    apply finIntSum_congr; intro i
    have hinner : finIntSum (fun j => matMul A A i j * v j) = (s * s) * v i := by
      rw [finIntSum_congr (g := fun j => if i = j then (s * s) * v i else 0) (fun j => by
        rw [hA2 i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij])]
      exact finIntSum_delta i ((s * s) * v i)
    rw [hinner, ← Int.mul_assoc, Int.mul_comm (v i) (s * s), Int.mul_assoc]
  have hqB2 : quadForm (matMul B B) v = (s * s) * dotInt v v := by
    dsimp only [quadForm, dotInt, matVec]
    rw [finIntSum_mul_left]
    apply finIntSum_congr; intro i
    have hinner : finIntSum (fun j => matMul B B i j * v j) = (s * s) * v i := by
      rw [finIntSum_congr (g := fun j => if i = j then (s * s) * v i else 0) (fun j => by
        rw [hB2 i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij])]
      exact finIntSum_delta i ((s * s) * v i)
    rw [hinner, ← Int.mul_assoc, Int.mul_comm (v i) (s * s), Int.mul_assoc]
  have hqAnti : quadForm (matMul A B) v + quadForm (matMul B A) v = 0 := by
    dsimp only [quadForm, dotInt, matVec]
    rw [← finIntSum_add]
    rw [finIntSum_congr (g := fun _ => 0) (fun i => by
      rw [← Int.mul_add, ← finIntSum_add]
      rw [finIntSum_congr (g := fun _ => 0) (fun j => by
        rw [← Int.add_mul, hAnti i j, Int.zero_mul])]
      rw [finIntSum_zero, Int.mul_zero])]
    exact finIntSum_zero
  have hyy : dotInt y y = (a * a + b * b) * ((s * s) * dotInt v v) := by
    dsimp only [dotInt, y]
    have hexp : ∀ i : Fin n,
        (a * matVec A v i + b * matVec B v i) * (a * matVec A v i + b * matVec B v i) =
        (a * a) * (matVec A v i * matVec A v i) +
        (b * b) * (matVec B v i * matVec B v i) +
        (a * b) * (matVec A v i * matVec B v i + matVec B v i * matVec A v i) := by
      intro i
      let xA := matVec A v i
      let xB := matVec B v i
      change (a * xA + b * xB) * (a * xA + b * xB) =
             (a * a) * (xA * xA) + (b * b) * (xB * xB) + (a * b) * (xA * xB + xB * xA)
      have h1 : (a * xA) * (a * xA) = (a * a) * (xA * xA) := by
        rw [Int.mul_assoc a xA, Int.mul_comm xA (a * xA), Int.mul_assoc a xA xA, ← Int.mul_assoc a a]
      have h2 : (b * xB) * (b * xB) = (b * b) * (xB * xB) := by
        rw [Int.mul_assoc b xB, Int.mul_comm xB (b * xB), Int.mul_assoc b xB xB, ← Int.mul_assoc b b]
      have h3 : (a * xA) * (b * xB) = (a * b) * (xA * xB) := by
        rw [Int.mul_assoc a xA, ← Int.mul_assoc xA b xB, Int.mul_comm xA b,
            Int.mul_assoc b xA xB, ← Int.mul_assoc a b]
      have h4 : (b * xB) * (a * xA) = (a * b) * (xB * xA) := by
        rw [Int.mul_assoc b xB, ← Int.mul_assoc xB a xA, Int.mul_comm xB a,
            Int.mul_assoc a xB xA, ← Int.mul_assoc b a, Int.mul_comm b a]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3, h4, Int.mul_add]
      omega
    rw [finIntSum_congr hexp, finIntSum_add, finIntSum_add,
        ← finIntSum_mul_left, ← finIntSum_mul_left, ← finIntSum_mul_left, finIntSum_add]
    change (a * a) * dotInt (matVec A v) (matVec A v) +
           (b * b) * dotInt (matVec B v) (matVec B v) +
           (a * b) * (dotInt (matVec A v) (matVec B v) + dotInt (matVec B v) (matVec A v)) =
           (a * a + b * b) * ((s * s) * dotInt v v)
    rw [dot_matVec_symm A A hAsym v, dot_matVec_symm B B hBsym v,
        dot_matVec_symm A B hAsym v, dot_matVec_symm B A hBsym v,
        hqA2, hqB2, hqAnti, Int.mul_zero, Int.add_zero, ← Int.add_mul]
  -- Step 3: Apply Cauchy–Schwarz to v and y: (a²+b²)² ≤ ‖v‖² · (a²+b²) s² ‖v‖²
  have hcs := int_cauchy_schwarz v y
  rw [hvy, hyy] at hcs
  have hnn_ab : 0 ≤ a * a + b * b := by
    have ha2 := int_sq_nonneg a; have hb2 := int_sq_nonneg b; omega
  by_cases hab0 : a * a + b * b = 0
  · rw [hab0]
    exact Int.mul_nonneg (int_sq_nonneg s) (int_sq_nonneg (dotInt v v))
  · have hab_pos : 0 < a * a + b * b := by omega
    have hrhs : dotInt v v * ((a * a + b * b) * ((s * s) * dotInt v v)) =
        (a * a + b * b) * ((s * s) * (dotInt v v * dotInt v v)) := by
      rw [← Int.mul_assoc (dotInt v v) (a * a + b * b),
          Int.mul_comm (dotInt v v) (a * a + b * b),
          Int.mul_assoc (a * a + b * b),
          Int.mul_comm (dotInt v v) ((s * s) * dotInt v v),
          Int.mul_assoc (s * s) (dotInt v v) (dotInt v v)]
    rw [hrhs] at hcs
    by_cases hle : a * a + b * b ≤ (s * s) * (dotInt v v * dotInt v v)
    · exact hle
    · exfalso
      have hdiff : (s * s) * (dotInt v v * dotInt v v) - (a * a + b * b) < 0 := by omega
      have hneg := Int.mul_neg_of_pos_of_neg hab_pos hdiff
      rw [Int.mul_sub] at hneg
      omega

/-- **Anti-Illusion Guardrail (`commuting_involutions_break_tradeoff`)**:
    When `A` and `B` commute (`A = B = Z`, `A² = B² = I`), the tradeoff `a² + b² ≤ ‖v‖⁴`
    is strictly violated: `⟨v, Av⟩² + ⟨v, Bv⟩² = 2 > 1 = ‖v‖⁴`. -/
theorem commuting_involutions_break_tradeoff :
    let Z : Fin 2 → Fin 2 → Int := fun i j => if i = j then (if i.val = 0 then 1 else -1) else 0
    let v : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
    quadForm Z v * quadForm Z v + quadForm Z v * quadForm Z v = 2 ∧
    dotInt v v * dotInt v v = 1 := by
  decide

/-! ============================================================================
## Section 3: Exact Delsarte–Gegenbauer Kissing-Number Dual Soundness (Bridge 03)
============================================================================ -/

/-- **Theorem 3.1 (`delsarte_spherical_code_bound`, Bridge 03 — Universal over `ℤ`)**:
    Given ANY finite spherical code `C` of size `N` (`Fin N`), an integer-scaled
    Gegenbauer expansion `f(t) = ∑_{k=0}^{m} c_k P_k(t)` with:
    1. `c_0 > 0` and `c_k ≥ 0` for all `k`,
    2. `P_0(x, y) = D` (`D > 0`), `P_k(x, x) = D` for all `k, x`,
    3. PSD Gram kernels `∑_{x,y} P_k(x, y) ≥ 0` for all `k`,
    4. `f(x, y) ≤ 0` for all distinct `x ≠ y`,
    then `|C| * c_0 ≤ ∑_{k=0}^{m} c_k` (i.e. `|C| ≤ F(1) / c_0`). -/
theorem delsarte_spherical_code_bound {N m : Nat} (D : Int) (hD : 0 < D)
    (c : Fin (m + 1) → Int) (_hc0 : 0 < c 0) (hc : ∀ k : Fin (m + 1), 0 ≤ c k)
    (P : Fin (m + 1) → Fin N → Fin N → Int)
    (hP0 : ∀ x y : Fin N, P 0 x y = D)
    (hPdiag : ∀ k (x : Fin N), P k x x = D)
    (hPpsd : ∀ k : Fin (m + 1), 0 ≤ finIntSum (fun x => finIntSum (fun y => P k x y)))
    (hoff : ∀ x y : Fin N, x ≠ y → finIntSum (fun k => c k * P k x y) ≤ 0) :
    (N : Int) * c 0 ≤ finIntSum c := by
  let f : Fin N → Fin N → Int := fun x y => finIntSum (fun k => c k * P k x y)
  let S : Int := finIntSum (fun x => finIntSum (fun y => f x y))
  -- Lower bound: S = ∑_k c_k ∑_{x,y} P_k(x,y) ≥ c_0 * N^2 * D
  have hS_lower : ((N : Int) * (N : Int)) * D * c 0 ≤ S := by
    have hswap1 : S = finIntSum (fun k => c k * finIntSum (fun x => finIntSum (fun y => P k x y))) := by
      calc S
          = finIntSum (fun x => finIntSum (fun k => finIntSum (fun y => c k * P k x y))) :=
            finIntSum_congr (fun x => finIntSum_swap _)
        _ = finIntSum (fun k => finIntSum (fun x => finIntSum (fun y => c k * P k x y))) :=
            finIntSum_swap _
        _ = finIntSum (fun k => c k * finIntSum (fun x => finIntSum (fun y => P k x y))) := by
            apply finIntSum_congr; intro k
            rw [finIntSum_mul_left]
            exact finIntSum_congr (fun x => (finIntSum_mul_left (c k) _).symm)
    rw [hswap1]
    simp only [finIntSum]
    have hrest : 0 ≤ finIntSum (fun j : Fin m =>
        c j.succ * finIntSum (fun x => finIntSum (fun y => P j.succ x y))) :=
      finIntSum_nonneg _ (fun j => Int.mul_nonneg (hc j.succ) (hPpsd j.succ))
    have h0eq : finIntSum (fun x : Fin N => finIntSum (fun y : Fin N => P 0 x y)) =
                ((N : Int) * (N : Int)) * D := by
      rw [finIntSum_congr (fun x => finIntSum_congr (fun y => hP0 x y))]
      rw [finIntSum_congr (fun _ => finIntSum_const D), finIntSum_const, Int.mul_assoc]
    rw [h0eq, Int.mul_comm (c 0)]
    omega
  -- Upper bound: S = ∑_x f(x, x) + ∑_{x ≠ y} f(x, y) ≤ N * D * ∑ c_k
  have hS_upper : S ≤ ((N : Int) * D) * finIntSum c := by
    have hrow : ∀ x : Fin N, finIntSum (fun y => f x y) ≤ D * finIntSum c := by
      intro x
      have hle_pt : ∀ y : Fin N, f x y ≤ if x = y then D * finIntSum c else 0 := by
        intro y
        by_cases hxy : x = y
        · subst hxy
          simp only [ite_true, f]
          have hdiag_f : finIntSum (fun k => c k * P k x x) = D * finIntSum c := by
            rw [finIntSum_congr (fun k => by rw [hPdiag k x, Int.mul_comm]), ← finIntSum_mul_left]
          rw [hdiag_f]; exact Int.le_refl _
        · simp only [hxy, ite_false]
          exact hoff x y hxy
      have h1 := finIntSum_le hle_pt
      rw [finIntSum_delta x (D * finIntSum c)] at h1
      exact h1
    have htot := finIntSum_le hrow
    rw [finIntSum_const, ← Int.mul_assoc] at htot
    exact htot
  have hcomb : ((N : Int) * (N : Int)) * D * c 0 ≤ ((N : Int) * D) * finIntSum c :=
    Int.le_trans hS_lower hS_upper
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Int.ofNat_zero, Int.zero_mul]
    exact finIntSum_nonneg c hc
  · have hNDpos : (0 : Int) < (N : Int) * D := Int.mul_pos (by omega) hD
    have hlhs : ((N : Int) * (N : Int)) * D * c 0 = ((N : Int) * D) * ((N : Int) * c 0) := by
      rw [Int.mul_assoc (N : Int) (N : Int) D, Int.mul_comm (N : Int) D,
          ← Int.mul_assoc (N : Int) D (N : Int), Int.mul_assoc, Int.mul_comm D (N : Int)]
    rw [hlhs] at hcomb
    by_cases hle : (N : Int) * c 0 ≤ finIntSum c
    · exact hle
    · exfalso
      have hdiff : finIntSum c - (N : Int) * c 0 < 0 := by omega
      have hneg := Int.mul_neg_of_pos_of_neg hNDpos hdiff
      rw [Int.mul_sub] at hneg
      omega

/-! ### Exact Rational Arithmetic (`RatQ`) & Normalized Zonal Gegenbauer Basis -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace RatQ

def norm (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  if n = 0 then ⟨0, 1, by omega⟩
  else
    let g := Nat.gcd n.natAbs d
    have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
    have hd' : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg
    ⟨n / (g : Int), d / g, hd'⟩

def ofInt (n : Int) : RatQ := ⟨n, 1, by omega⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1
def frac (n : Int) (d : Nat) (hd : 0 < d := by omega) : RatQ := norm n d hd
def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩
def add (a b : RatQ) : RatQ :=
  norm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
def sub (a b : RatQ) : RatQ := add a (neg b)
def mul (a b : RatQ) : RatQ :=
  norm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
def inv (a : RatQ) : RatQ :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else zero
def div (a b : RatQ) : RatQ := mul a (inv b)

def req (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def rle (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def rlt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel req := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance : DecidableRel rle := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance : DecidableRel rlt := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem norm_req (n : Int) (d : Nat) (hd : 0 < d) :
    req (norm n d hd) ⟨n, d, hd⟩ := by
  unfold norm req
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false]
    let g := Nat.gcd n.natAbs d
    have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
    have hgd_nat : g ∣ d := Nat.gcd_dvd_right n.natAbs d
    have hgn_nat : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
    have hgd : (g : Int) ∣ (d : Int) := Int.ofNat_dvd.mpr hgd_nat
    have hgn : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr hgn_nat
    have h1 : (n / (g : Int)) * (g : Int) = n := Int.ediv_mul_cancel hgn
    have h2 : ((d / g : Nat) : Int) * (g : Int) = (d : Int) := by
      have : (d / g) * g = d := Nat.div_mul_cancel hgd_nat
      have := congrArg (fun k : Nat => (k : Int)) this
      simpa [Int.natCast_mul] using this
    have hmul : ((n / (g : Int)) * (d : Int)) * (g : Int) = (n * ((d / g : Nat) : Int)) * (g : Int) := by
      calc ((n / (g : Int)) * (d : Int)) * (g : Int)
          = ((n / (g : Int)) * (g : Int)) * (d : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (d : Int) (g : Int), ← Int.mul_assoc]
        _ = n * (d : Int) := by rw [h1]
        _ = n * (((d / g : Nat) : Int) * (g : Int)) := by rw [h2]
        _ = (n * ((d / g : Nat) : Int)) * (g : Int) := by rw [Int.mul_assoc]
    have hgne : (g : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_right hgne hmul

theorem req_refl (a : RatQ) : req a a := rfl
theorem req_symm {a b : RatQ} (h : req a b) : req b a := h.symm

theorem req_trans {a b c : RatQ} (hab : req a b) (hbc : req b c) : req a c := by
  unfold req at *
  have hbne : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbne hmul

theorem add_req_raw (a b : RatQ) :
    req (add a b) ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
      Nat.mul_pos a.den_pos b.den_pos⟩ :=
  norm_req _ _ _

theorem mul_req_raw (a b : RatQ) :
    req (mul a b) ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ :=
  norm_req _ _ _

private theorem rle_cancel_pos {k x y : Int} (hk : 0 < k) (h : x * k ≤ y * k) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have hlt : y - x < 0 := by omega
    have hneg := Int.mul_neg_of_neg_of_pos hlt hk
    rw [Int.sub_mul] at hneg
    omega

theorem rle_of_req_left {a b c : RatQ} (hab : req a b) (hbc : rle b c) : rle a c := by
  unfold req at hab; unfold rle at hbc ⊢
  have hbpos : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    have hl : (a.num * (c.den : Int)) * (b.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
      calc (a.num * (c.den : Int)) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
        _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
        _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have hr : (c.num * (a.den : Int)) * (b.den : Int) = (c.num * (b.den : Int)) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega)
  exact rle_cancel_pos hbpos h1

theorem rle_of_req_right {a b c : RatQ} (hbc : req b c) (hab : rle a b) : rle a c := by
  unfold req at hbc; unfold rle at hab ⊢
  have hbpos : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    have hl : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : (c.num * (a.den : Int)) * (b.den : Int) = (b.num * (a.den : Int)) * (c.den : Int) := by
      calc (c.num * (a.den : Int)) * (b.den : Int)
          = (c.num * (b.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
        _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [hbc]
        _ = (b.num * (a.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (a.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega)
  exact rle_cancel_pos hbpos h1

theorem sq_nonneg (a : RatQ) : rle zero (mul a a) := by
  refine rle_of_req_right (req_symm (mul_req_raw a a)) ?_
  unfold rle zero ofInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact int_sq_nonneg a.num

theorem mul_nonneg {a b : RatQ} (ha : rle zero a) (hb : rle zero b) : rle zero (mul a b) := by
  refine rle_of_req_right (req_symm (mul_req_raw a b)) ?_
  unfold rle zero ofInt at ha hb ⊢
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_nonpos_of_nonneg_of_nonpos {a b : RatQ} (ha : rle zero a) (hb : rle b zero) :
    rle (mul a b) zero := by
  refine rle_of_req_left (mul_req_raw a b) ?_
  unfold rle zero ofInt at ha hb ⊢
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha hb ⊢
  have hnb : 0 ≤ -b.num := by omega
  have hmul := Int.mul_nonneg ha hnb
  rw [Int.mul_neg] at hmul
  omega

theorem add_congr {a1 a2 b1 b2 : RatQ} (ha : req a1 a2) (hb : req b1 b2) :
    req (add a1 b1) (add a2 b2) := by
  refine req_trans (add_req_raw a1 b1) (req_trans ?_ (req_symm (add_req_raw a2 b2)))
  unfold req at ha hb ⊢
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
          rw [Int.mul_assoc a1.num, ← Int.mul_assoc (b1.den : Int) (a2.den : Int),
              Int.mul_comm (b1.den : Int) (a2.den : Int),
              Int.mul_assoc (a2.den : Int) (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc a2.num, Int.mul_comm (b1.den : Int) (b2.den : Int),
              ← Int.mul_assoc (a1.den : Int) (b2.den : Int),
              Int.mul_comm (a1.den : Int) (b2.den : Int),
              Int.mul_assoc (b2.den : Int) (a1.den : Int), ← Int.mul_assoc]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          rw [Int.mul_assoc b1.num, Int.mul_comm (a2.den : Int) (b2.den : Int),
              ← Int.mul_assoc (a1.den : Int) (b2.den : Int),
              Int.mul_comm (a1.den : Int) (b2.den : Int),
              Int.mul_assoc (b2.den : Int) (a1.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc b2.num, Int.mul_comm (a1.den : Int) (a2.den : Int),
              ← Int.mul_assoc (b1.den : Int) (a2.den : Int),
              Int.mul_comm (b1.den : Int) (a2.den : Int),
              Int.mul_assoc (a2.den : Int) (b1.den : Int), ← Int.mul_assoc,
              Int.mul_comm (b1.den : Int) (a1.den : Int)]
  rw [h1, h2]

theorem mul_congr {a1 a2 b1 b2 : RatQ} (ha : req a1 a2) (hb : req b1 b2) :
    req (mul a1 b1) (mul a2 b2) := by
  refine req_trans (mul_req_raw a1 b1) (req_trans ?_ (req_symm (mul_req_raw a2 b2)))
  unfold req at ha hb ⊢
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
        rw [Int.mul_assoc a1.num, ← Int.mul_assoc b1.num (a2.den : Int),
            Int.mul_comm b1.num (a2.den : Int), Int.mul_assoc (a2.den : Int) b1.num,
            ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
        rw [Int.mul_assoc a2.num, ← Int.mul_assoc (a1.den : Int) b2.num,
            Int.mul_comm (a1.den : Int) b2.num, Int.mul_assoc b2.num (a1.den : Int),
            ← Int.mul_assoc]

theorem add_comm_req (a b : RatQ) : req (add a b) (add b a) := by
  refine req_trans (add_req_raw a b) (req_trans ?_ (req_symm (add_req_raw b a)))
  unfold req; simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)) (b.num * (a.den : Int)),
      Int.mul_comm (a.den : Int) (b.den : Int)]

theorem add_assoc_req (a b c : RatQ) : req (add (add a b) c) (add a (add b c)) := by
  have hL := add_congr (add_req_raw a b) (req_refl c)
  have hR := add_congr (req_refl a) (add_req_raw b c)
  refine req_trans hL (req_trans (add_req_raw _ c)
    (req_trans ?_ (req_symm (req_trans hR (add_req_raw a _)))))
  unfold req; simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) :=
    Int.mul_assoc _ _ _
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e4 : (a.den : Int) * (b.den : Int) * (c.den : Int) =
            (a.den : Int) * ((b.den : Int) * (c.den : Int)) := Int.mul_assoc _ _ _
  rw [e1, e2, e3, e4]; omega

theorem mul_comm_req (a b : RatQ) : req (mul a b) (mul b a) := by
  refine req_trans (mul_req_raw a b) (req_trans ?_ (req_symm (mul_req_raw b a)))
  unfold req; simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem mul_assoc_req (a b c : RatQ) : req (mul (mul a b) c) (mul a (mul b c)) := by
  have hL := mul_congr (mul_req_raw a b) (req_refl c)
  have hR := mul_congr (req_refl a) (mul_req_raw b c)
  refine req_trans hL (req_trans (mul_req_raw _ c)
    (req_trans ?_ (req_symm (req_trans hR (mul_req_raw a _)))))
  unfold req; simp only [Int.natCast_mul]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem add_zero_req (a : RatQ) : req (add a zero) a := by
  refine req_trans (add_req_raw a zero) ?_
  unfold req zero ofInt; simp

theorem zero_add_req (a : RatQ) : req (add zero a) a :=
  req_trans (add_comm_req zero a) (add_zero_req a)

theorem mul_one_req (a : RatQ) : req (mul a one) a := by
  refine req_trans (mul_req_raw a one) ?_
  unfold req one ofInt; simp

theorem mul_zero_req (a : RatQ) : req (mul a zero) zero := by
  refine req_trans (mul_req_raw a zero) ?_
  unfold req zero ofInt; simp

theorem zero_mul_req (a : RatQ) : req (mul zero a) zero :=
  req_trans (mul_comm_req zero a) (mul_zero_req a)

theorem left_distrib_req (a b c : RatQ) : req (mul a (add b c)) (add (mul a b) (mul a c)) := by
  have hL := req_trans (mul_congr (req_refl a) (add_req_raw b c)) (mul_req_raw a _)
  have hR := req_trans (add_congr (mul_req_raw a b) (mul_req_raw a c)) (add_req_raw _ _)
  refine req_trans hL (req_trans ?_ (req_symm hR))
  unfold req; simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have e1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    have hD : (c.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
              ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
      have hswap : ∀ x y z w : Int, z * (x * y * (x * z)) = (x * z) * (x * (y * z)) := by
        intro x y z w
        calc z * (x * y * (x * z))
            = (x * z) * (z * (x * y)) := by
              rw [Int.mul_comm (x * y) (x * z), ← Int.mul_assoc z (x * z), Int.mul_comm z (x * z),
                  Int.mul_assoc (x * z) z (x * y)]
          _ = (x * z) * (x * (y * z)) := by
              congr 1; rw [Int.mul_comm z (x * y), Int.mul_assoc x y z]
      exact hswap (a.den : Int) (b.den : Int) (c.den : Int) 0
    rw [← Int.mul_assoc a.num b.num (c.den : Int), Int.mul_assoc (a.num * b.num), hD,
        ← Int.mul_assoc (a.num * b.num)]
  have e2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    have hD : (b.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
              ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
      rw [← Int.mul_assoc (b.den : Int),
          Int.mul_comm (b.den : Int) ((a.den : Int) * (b.den : Int)),
          Int.mul_assoc ((a.den : Int) * (b.den : Int)) (b.den : Int),
          ← Int.mul_assoc (b.den : Int) (a.den : Int) (c.den : Int),
          Int.mul_comm (b.den : Int) (a.den : Int),
          Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
    rw [← Int.mul_assoc a.num c.num (b.den : Int), Int.mul_assoc (a.num * c.num), hD,
        ← Int.mul_assoc (a.num * c.num)]
  rw [e1, e2]

theorem right_distrib_req (a b c : RatQ) : req (mul (add a b) c) (add (mul a c) (mul b c)) :=
  req_trans (mul_comm_req _ _)
    (req_trans (left_distrib_req c a b) (add_congr (mul_comm_req c a) (mul_comm_req c b)))

end RatQ

abbrev QPoly := List RatQ

namespace QPoly

def pAdd : QPoly → QPoly → QPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => RatQ.add a b :: pAdd as bs

def pScale (c : RatQ) (p : QPoly) : QPoly := p.map (fun a => RatQ.mul c a)
def pShiftX (p : QPoly) : QPoly := RatQ.zero :: p

def pMul : QPoly → QPoly → QPoly
  | [], _ => []
  | a :: as, q => pAdd (pScale a q) (pShiftX (pMul as q))

def pEval : QPoly → RatQ → RatQ
  | [], _ => RatQ.zero
  | a :: as, t => RatQ.add a (RatQ.mul t (pEval as t))

def pCoeff : QPoly → Nat → RatQ
  | [], _ => RatQ.zero
  | a :: _, 0 => a
  | _ :: as, k + 1 => pCoeff as k

def pEq (p q : QPoly) : Bool :=
  let n := max p.length q.length
  (List.range n).all (fun i => decide (RatQ.req (pCoeff p i) (pCoeff q i)))

/-- Unified normalized zonal spherical polynomial step (valid for all `d ≥ 2`,
    matching `zc_delsarte_zonal_eval_all` in `csrc/zcvid_walsh_delsarte.h`):
      `(k + d - 3) P_k^{(d)}(t) = (2k + d - 4) t P_{k-1}^{(d)}(t) - (k - 1) P_{k-2}^{(d)}(t)`. -/
def zonalStep (d k : Nat) (pPrev pPrev2 : QPoly) : QPoly :=
  let den := k + d - 3
  if hden : 0 < den then
    let c1 := RatQ.frac ((2 * k + d - 4 : Nat) : Int) den hden
    let c2 := RatQ.frac ((k - 1 : Nat) : Int) den hden
    pAdd (pScale c1 (pShiftX pPrev)) (pScale (RatQ.neg c2) pPrev2)
  else []

def zonalListAux (d k : Nat) : Nat → QPoly → QPoly → List QPoly
  | 0, _, _ => []
  | r + 1, pPrev, pPrev2 =>
    let next := zonalStep d k pPrev pPrev2
    next :: zonalListAux d (k + 1) r next pPrev

def zonalList (d : Nat) : Nat → List QPoly
  | 0 => [[RatQ.one]]
  | 1 => [[RatQ.one], [RatQ.zero, RatQ.one]]
  | m + 2 =>
    let p0 := [RatQ.one]
    let p1 := [RatQ.zero, RatQ.one]
    p0 :: p1 :: zonalListAux d 2 (m + 1) p1 p0

def linearComb : List RatQ → List QPoly → QPoly
  | [], _ => []
  | _, [] => []
  | c :: cs, p :: ps => pAdd (pScale c p) (linearComb cs ps)

def fromZonalCoeffs (d : Nat) (cs : List RatQ) : QPoly :=
  linearComb cs (zonalList d (cs.length - 1))

theorem pEval_pAdd (p q : QPoly) (t : RatQ) :
    RatQ.req (pEval (pAdd p q) t) (RatQ.add (pEval p t) (pEval q t)) := by
  induction p generalizing q with
  | nil =>
    simp only [pAdd, pEval]; exact RatQ.req_symm (RatQ.zero_add_req _)
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [pAdd, pEval]; exact RatQ.req_symm (RatQ.add_zero_req _)
    | cons b bs =>
      simp only [pAdd, pEval]
      have h1 : RatQ.req (RatQ.add (RatQ.add a b) (RatQ.mul t (pEval (pAdd as bs) t)))
          (RatQ.add (RatQ.add a b) (RatQ.add (RatQ.mul t (pEval as t)) (RatQ.mul t (pEval bs t)))) :=
        RatQ.add_congr (RatQ.req_refl _)
          (RatQ.req_trans (RatQ.mul_congr (RatQ.req_refl t) (ih bs)) (RatQ.left_distrib_req t _ _))
      have hrearr : ∀ u v w z : RatQ,
          RatQ.req (RatQ.add (RatQ.add u v) (RatQ.add w z)) (RatQ.add (RatQ.add u w) (RatQ.add v z)) := by
        intro u v w z
        exact RatQ.req_trans (RatQ.add_assoc_req u v (RatQ.add w z))
          (RatQ.req_trans
            (RatQ.add_congr (RatQ.req_refl u)
              (RatQ.req_trans (RatQ.req_symm (RatQ.add_assoc_req v w z))
                (RatQ.req_trans (RatQ.add_congr (RatQ.add_comm_req v w) (RatQ.req_refl z))
                  (RatQ.add_assoc_req w v z))))
            (RatQ.req_symm (RatQ.add_assoc_req u w (RatQ.add v z))))
      exact RatQ.req_trans h1 (hrearr a b (RatQ.mul t (pEval as t)) (RatQ.mul t (pEval bs t)))

theorem pEval_pScale (c : RatQ) (p : QPoly) (t : RatQ) :
    RatQ.req (pEval (pScale c p) t) (RatQ.mul c (pEval p t)) := by
  induction p with
  | nil =>
    simp only [pScale, List.map_nil, pEval]; exact RatQ.req_symm (RatQ.mul_zero_req c)
  | cons a as ih =>
    simp only [pScale, List.map_cons, pEval]
    have h1 := RatQ.add_congr (RatQ.req_refl (RatQ.mul c a))
      (RatQ.req_trans (RatQ.mul_congr (RatQ.req_refl t) ih)
        (RatQ.req_trans (RatQ.req_symm (RatQ.mul_assoc_req t c _))
          (RatQ.req_trans (RatQ.mul_congr (RatQ.mul_comm_req t c) (RatQ.req_refl _))
            (RatQ.mul_assoc_req c t _))))
    exact RatQ.req_trans h1 (RatQ.req_symm (RatQ.left_distrib_req c a _))

theorem pEval_pMul (p q : QPoly) (t : RatQ) :
    RatQ.req (pEval (pMul p q) t) (RatQ.mul (pEval p t) (pEval q t)) := by
  induction p with
  | nil =>
    simp only [pMul, pEval]; exact RatQ.req_symm (RatQ.zero_mul_req _)
  | cons a as ih =>
    simp only [pMul, pEval]
    have hshift : RatQ.req (pEval (pShiftX (pMul as q)) t) (RatQ.mul t (pEval (pMul as q) t)) :=
      RatQ.zero_add_req _
    have h1 := pEval_pAdd (pScale a q) (pShiftX (pMul as q)) t
    have h2 := RatQ.add_congr (pEval_pScale a q t)
      (RatQ.req_trans hshift
        (RatQ.req_trans (RatQ.mul_congr (RatQ.req_refl t) ih)
          (RatQ.req_symm (RatQ.mul_assoc_req t (pEval as t) (pEval q t)))))
    exact RatQ.req_trans h1 (RatQ.req_trans h2 (RatQ.req_symm (RatQ.right_distrib_req a _ _)))

private theorem pEval_zero_of_all_zero (p : QPoly) (hz : ∀ i, RatQ.req (pCoeff p i) RatQ.zero) (t : RatQ) :
    RatQ.req (pEval p t) RatQ.zero := by
  induction p with
  | nil => exact RatQ.req_refl _
  | cons a as ih =>
    simp only [pEval]
    exact RatQ.req_trans
      (RatQ.add_congr (hz 0)
        (RatQ.req_trans (RatQ.mul_congr (RatQ.req_refl t) (ih (fun i => hz (i + 1))))
          (RatQ.mul_zero_req t)))
      (RatQ.zero_add_req RatQ.zero)

theorem pEq_sound (p q : QPoly) (h : pEq p q = true) (t : RatQ) :
    RatQ.req (pEval p t) (pEval q t) := by
  have hall : ∀ i, RatQ.req (pCoeff p i) (pCoeff q i) := by
    intro i
    by_cases hilt : i < max p.length q.length
    · simp only [pEq, List.all_eq_true, decide_eq_true_eq] at h
      exact h i (List.mem_range.mpr hilt)
    · have hzero : ∀ (r : QPoly) (k : Nat), r.length ≤ k → pCoeff r k = RatQ.zero := by
        intro r; induction r with
        | nil => intro _ _; rfl
        | cons _ rs ihr =>
          intro k hk; cases k with
          | zero => simp at hk
          | succ k => exact ihr k (by simp at hk; omega)
      rw [hzero p i (by omega), hzero q i (by omega)]
      exact RatQ.req_refl _
  have haux : ∀ (a b : QPoly), (∀ i, RatQ.req (pCoeff a i) (pCoeff b i)) →
      RatQ.req (pEval a t) (pEval b t) := by
    intro a; induction a with
    | nil => intro b hb; exact RatQ.req_symm (pEval_zero_of_all_zero b (fun i => RatQ.req_symm (hb i)) t)
    | cons x xs ih =>
      intro b hb; cases b with
      | nil => exact pEval_zero_of_all_zero (x :: xs) hb t
      | cons y ys =>
        simp only [pEval]
        exact RatQ.add_congr (hb 0) (RatQ.mul_congr (RatQ.req_refl t) (ih ys (fun i => hb (i + 1))))
  exact haux p q hall

end QPoly

/-! ### Concrete Exact Integer `E₈ ≤ 240` & Leech `Λ₂₄ ≤ 196560` Delsarte Certificates -/

/-- Exact factor polynomial `f₂(t) = (t + 1)(t + 1/2)²(t - 1/2)`. -/
def f2Poly : QPoly :=
  let tPlus1 := [RatQ.one, RatQ.one]
  let tPlusHalf := [RatQ.frac 1 2, RatQ.one]
  let tMinusHalf := [RatQ.frac (-1) 2, RatQ.one]
  QPoly.pMul (QPoly.pMul tPlus1 (QPoly.pMul tPlusHalf tPlusHalf)) tMinusHalf

/-- Exact integer-scaled `E₈` witness `F₈(t) = 640 · t² · (t + 1)(t + 1/2)²(t - 1/2)`
    (bit-for-bit identical to `e8_int_coeffs` in `csrc/zcvid_walsh_delsarte.h`). -/
def f8IntPoly : QPoly :=
  QPoly.pScale (RatQ.ofInt 640) (QPoly.pMul f2Poly [RatQ.zero, RatQ.zero, RatQ.one])

def e8IntCoeffsRat : List RatQ :=
  [RatQ.ofInt 6, RatQ.ofInt 48, RatQ.ofInt 150, RatQ.ofInt 312,
   RatQ.ofInt 399, RatQ.ofInt 360, RatQ.ofInt 165]

def e8IntCoeffsVec : Fin 7 → Int
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 48
  | ⟨2, _⟩ => 150
  | ⟨3, _⟩ => 312
  | ⟨4, _⟩ => 399
  | ⟨5, _⟩ => 360
  | ⟨6, _⟩ => 165

/-- Exact Leech `Λ₂₄` factor polynomial `f₂₄(t) = (t+1/4)²(t-1/4)² t² (t+1)(t+1/2)²(t-1/2)`. -/
def f24Poly : QPoly :=
  let tPlusQ := [RatQ.frac 1 4, RatQ.one]
  let tMinusQ := [RatQ.frac (-1) 4, RatQ.one]
  QPoly.pMul (QPoly.pMul f2Poly [RatQ.zero, RatQ.zero, RatQ.one])
    (QPoly.pMul (QPoly.pMul tPlusQ tPlusQ) (QPoly.pMul tMinusQ tMinusQ))

def d24CoeffsRat : List RatQ :=
  [⟨15, 1490944, by omega⟩, ⟨45, 186368, by omega⟩, ⟨3795, 1949696, by omega⟩,
   ⟨10005, 905216, by omega⟩, ⟨3983025, 101384192, by omega⟩, ⟨56235, 487424, by omega⟩,
   ⟨2040905, 8716288, by omega⟩, ⟨270135, 661504, by omega⟩, ⟨16675, 34816, by omega⟩,
   ⟨150075, 330752, by omega⟩, ⟨310155, 1323008, by omega⟩]

/-- **Theorem 3.2 (`e8_delsarte_poly_cert`)**:
    Exact polynomial identity `640 t²(t+1)(t+1/2)²(t-1/2) == ∑_{k=0}^6 e8IntCoeffs[k] P_k^{(8)}(t)`,
    all coefficients strictly positive, `F₈(1) = 1440`, `c_0 = 6`, `F₈(1) / c_0 = 240`. -/
theorem e8_delsarte_poly_cert :
    QPoly.pEq f8IntPoly (QPoly.fromZonalCoeffs 8 e8IntCoeffsRat) = true ∧
    e8IntCoeffsRat.all (fun c => decide (RatQ.rlt RatQ.zero c)) = true ∧
    RatQ.req (QPoly.pEval f8IntPoly RatQ.one) (RatQ.ofInt 1440) ∧
    RatQ.req (RatQ.div (QPoly.pEval f8IntPoly RatQ.one) (RatQ.ofInt 6)) (RatQ.ofInt 240) := by
  decide

set_option maxRecDepth 4096 in
/-- **Theorem 3.3 (`leech_delsarte_poly_cert`)**:
    Exact Leech `Λ₂₄` degree-10 Gegenbauer polynomial identity, all `c_k > 0`,
    and exact kissing bound `f₂₄(1) / c_0 = 196560`. -/
theorem leech_delsarte_poly_cert :
    QPoly.pEq f24Poly (QPoly.fromZonalCoeffs 24 d24CoeffsRat) = true ∧
    d24CoeffsRat.all (fun c => decide (RatQ.rlt RatQ.zero c)) = true ∧
    RatQ.req (RatQ.div (QPoly.pEval f24Poly RatQ.one) ⟨15, 1490944, by omega⟩) (RatQ.ofInt 196560) := by
  decide

private theorem pEval_lin1 (c t : RatQ) :
    RatQ.req (QPoly.pEval [c, RatQ.one] t) (RatQ.add t c) := by
  simp only [QPoly.pEval]
  have h1 := RatQ.add_congr (RatQ.req_refl c)
    (RatQ.req_trans (RatQ.mul_congr (RatQ.req_refl t)
      (RatQ.req_trans (RatQ.add_congr (RatQ.req_refl RatQ.one) (RatQ.mul_zero_req t))
        (RatQ.add_zero_req RatQ.one)))
      (RatQ.mul_one_req t))
  exact RatQ.req_trans h1 (RatQ.add_comm_req c t)

private theorem pEval_tSq (t : RatQ) :
    RatQ.req (QPoly.pEval [RatQ.zero, RatQ.zero, RatQ.one] t) (RatQ.mul t t) := by
  simp only [QPoly.pEval]
  have h0 := RatQ.req_trans (RatQ.add_congr (RatQ.req_refl RatQ.one) (RatQ.mul_zero_req t))
    (RatQ.add_zero_req RatQ.one)
  have h1 := RatQ.req_trans (RatQ.add_congr (RatQ.req_refl RatQ.zero)
    (RatQ.req_trans (RatQ.mul_congr (RatQ.req_refl t) h0) (RatQ.mul_one_req t))) (RatQ.zero_add_req t)
  exact RatQ.req_trans (RatQ.add_congr (RatQ.req_refl RatQ.zero) (RatQ.mul_congr (RatQ.req_refl t) h1))
    (RatQ.zero_add_req (RatQ.mul t t))

private theorem f2_eval_nonpos (t : RatQ)
    (hlo : RatQ.rle (RatQ.ofInt (-1)) t) (hhi : RatQ.rle t (RatQ.frac 1 2)) :
    RatQ.rle (QPoly.pEval f2Poly t) RatQ.zero := by
  have h1 : RatQ.rle RatQ.zero (RatQ.add t RatQ.one) := by
    refine RatQ.rle_of_req_right (RatQ.req_symm (RatQ.add_req_raw t RatQ.one)) ?_
    simp only [RatQ.rle, RatQ.zero, RatQ.one, RatQ.ofInt, Int.zero_mul, Int.natCast_one,
               Int.mul_one, Int.one_mul] at hlo ⊢
    omega
  have hneg : RatQ.rle (RatQ.sub t (RatQ.frac 1 2)) RatQ.zero := by
    refine RatQ.rle_of_req_left (RatQ.add_req_raw t (RatQ.neg (RatQ.frac 1 2))) ?_
    have hhalf : RatQ.frac 1 2 = ⟨1, 2, by omega⟩ := rfl
    rw [hhalf] at hhi ⊢
    simp only [RatQ.rle, RatQ.zero, RatQ.ofInt, RatQ.neg, Int.zero_mul, Int.natCast_one,
               Int.mul_one] at hhi ⊢
    omega
  have hfac : RatQ.rle
      (RatQ.mul (RatQ.mul (RatQ.add t RatQ.one)
        (RatQ.mul (RatQ.add t (RatQ.frac 1 2)) (RatQ.add t (RatQ.frac 1 2))))
        (RatQ.sub t (RatQ.frac 1 2))) RatQ.zero :=
    RatQ.mul_nonpos_of_nonneg_of_nonpos
      (RatQ.mul_nonneg h1 (RatQ.sq_nonneg _)) hneg
  have hsub : RatQ.req (RatQ.add t (RatQ.frac (-1) 2)) (RatQ.sub t (RatQ.frac 1 2)) := by
    simp [RatQ.req, RatQ.add, RatQ.sub, RatQ.neg, RatQ.frac, RatQ.norm]
  have heval : RatQ.req (QPoly.pEval f2Poly t)
      (RatQ.mul (RatQ.mul (RatQ.add t RatQ.one)
        (RatQ.mul (RatQ.add t (RatQ.frac 1 2)) (RatQ.add t (RatQ.frac 1 2))))
        (RatQ.sub t (RatQ.frac 1 2))) := by
    unfold f2Poly
    exact RatQ.req_trans (QPoly.pEval_pMul _ _ t)
      (RatQ.mul_congr
        (RatQ.req_trans (QPoly.pEval_pMul _ _ t)
          (RatQ.mul_congr (pEval_lin1 RatQ.one t)
            (RatQ.req_trans (QPoly.pEval_pMul _ _ t)
              (RatQ.mul_congr (pEval_lin1 (RatQ.frac 1 2) t) (pEval_lin1 (RatQ.frac 1 2) t)))))
        (RatQ.req_trans (pEval_lin1 (RatQ.frac (-1) 2) t) hsub))
  exact RatQ.rle_of_req_left heval hfac

/-- **Theorem 3.4 (`e8_delsarte_nonpos_universal`)**:
    For EVERY rational `t ∈ [-1, 1/2]`, the exact integer `E₈` Gegenbauer polynomial
    `∑_{k=0}^6 e8IntCoeffs[k] P_k^{(8)}(t) ≤ 0`. -/
theorem e8_delsarte_nonpos_universal (t : RatQ)
    (hlo : RatQ.rle (RatQ.ofInt (-1)) t) (hhi : RatQ.rle t (RatQ.frac 1 2)) :
    RatQ.rle (QPoly.pEval (QPoly.fromZonalCoeffs 8 e8IntCoeffsRat) t) RatQ.zero := by
  have hf2 := f2_eval_nonpos t hlo hhi
  have hf8_base : RatQ.rle (QPoly.pEval (QPoly.pMul f2Poly [RatQ.zero, RatQ.zero, RatQ.one]) t) RatQ.zero := by
    have heq := RatQ.req_trans (QPoly.pEval_pMul f2Poly _ t)
      (RatQ.req_trans (RatQ.mul_congr (RatQ.req_refl _) (pEval_tSq t)) (RatQ.mul_comm_req _ _))
    exact RatQ.rle_of_req_left heq (RatQ.mul_nonpos_of_nonneg_of_nonpos (RatQ.sq_nonneg t) hf2)
  have hf8_scaled : RatQ.rle (QPoly.pEval f8IntPoly t) RatQ.zero := by
    unfold f8IntPoly
    have hc640 : RatQ.rle RatQ.zero (RatQ.ofInt 640) := by decide
    exact RatQ.rle_of_req_left (QPoly.pEval_pScale (RatQ.ofInt 640) _ t)
      (RatQ.mul_nonpos_of_nonneg_of_nonpos hc640 hf8_base)
  exact RatQ.rle_of_req_left (RatQ.req_symm (QPoly.pEq_sound _ _ e8_delsarte_poly_cert.1 t)) hf8_scaled

/-- **Theorem 3.5 (`e8_kissing_le_240`)**:
    End-to-end concrete `E₈` kissing-number upper bound `|C| ≤ 240`, instantiated from
    `delsarte_spherical_code_bound` with the exact integer witness `[6, 48, 150, 312, 399, 360, 165]`. -/
theorem e8_kissing_le_240 {N : Nat} (D : Int) (hD : 0 < D)
    (P : Fin 7 → Fin N → Fin N → Int)
    (hP0 : ∀ x y : Fin N, P 0 x y = D)
    (hPdiag : ∀ k (x : Fin N), P k x x = D)
    (hPpsd : ∀ k : Fin 7, 0 ≤ finIntSum (fun x => finIntSum (fun y => P k x y)))
    (hoff : ∀ x y : Fin N, x ≠ y → finIntSum (fun k => e8IntCoeffsVec k * P k x y) ≤ 0) :
    N ≤ 240 := by
  have hc0 : 0 < e8IntCoeffsVec 0 := by decide
  have hc : ∀ k : Fin 7, 0 ≤ e8IntCoeffsVec k := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [e8IntCoeffsVec]
  have hbound := delsarte_spherical_code_bound D hD e8IntCoeffsVec hc0 hc P hP0 hPdiag hPpsd hoff
  have hsum : finIntSum e8IntCoeffsVec = 1440 := by decide
  have h0val : e8IntCoeffsVec 0 = 6 := rfl
  rw [hsum, h0val] at hbound
  omega

/-- **Theorem 3.6 (`leech_delsarte_nonpos_universal`)**:
    For EVERY rational `t ∈ [-1, 1/2]`, the exact Leech `Λ₂₄` degree-10 Gegenbauer
    polynomial `∑_{k=0}^{10} d24Coeffs[k] P_k^{(24)}(t) ≤ 0`. -/
theorem leech_delsarte_nonpos_universal (t : RatQ)
    (hlo : RatQ.rle (RatQ.ofInt (-1)) t) (hhi : RatQ.rle t (RatQ.frac 1 2)) :
    RatQ.rle (QPoly.pEval (QPoly.fromZonalCoeffs 24 d24CoeffsRat) t) RatQ.zero := by
  have hf2 := f2_eval_nonpos t hlo hhi
  have hf8 : RatQ.rle (QPoly.pEval (QPoly.pMul f2Poly [RatQ.zero, RatQ.zero, RatQ.one]) t) RatQ.zero := by
    have heq := RatQ.req_trans (QPoly.pEval_pMul f2Poly _ t)
      (RatQ.req_trans (RatQ.mul_congr (RatQ.req_refl _) (pEval_tSq t)) (RatQ.mul_comm_req _ _))
    exact RatQ.rle_of_req_left heq (RatQ.mul_nonpos_of_nonneg_of_nonpos (RatQ.sq_nonneg t) hf2)
  have hqnn : RatQ.rle RatQ.zero
      (QPoly.pEval (QPoly.pMul
        (QPoly.pMul [RatQ.frac 1 4, RatQ.one] [RatQ.frac 1 4, RatQ.one])
        (QPoly.pMul [RatQ.frac (-1) 4, RatQ.one] [RatQ.frac (-1) 4, RatQ.one])) t) := by
    have h1 := QPoly.pEval_pMul
      (QPoly.pMul [RatQ.frac 1 4, RatQ.one] [RatQ.frac 1 4, RatQ.one])
      (QPoly.pMul [RatQ.frac (-1) 4, RatQ.one] [RatQ.frac (-1) 4, RatQ.one]) t
    have hsq1 : RatQ.rle RatQ.zero
        (QPoly.pEval (QPoly.pMul [RatQ.frac 1 4, RatQ.one] [RatQ.frac 1 4, RatQ.one]) t) :=
      RatQ.rle_of_req_right (RatQ.req_symm (QPoly.pEval_pMul _ _ t)) (RatQ.sq_nonneg _)
    have hsq2 : RatQ.rle RatQ.zero
        (QPoly.pEval (QPoly.pMul [RatQ.frac (-1) 4, RatQ.one] [RatQ.frac (-1) 4, RatQ.one]) t) :=
      RatQ.rle_of_req_right (RatQ.req_symm (QPoly.pEval_pMul _ _ t)) (RatQ.sq_nonneg _)
    exact RatQ.rle_of_req_right (RatQ.req_symm h1) (RatQ.mul_nonneg hsq1 hsq2)
  have hf24 : RatQ.rle (QPoly.pEval f24Poly t) RatQ.zero := by
    unfold f24Poly
    let pA := QPoly.pMul f2Poly [RatQ.zero, RatQ.zero, RatQ.one]
    let pB := QPoly.pMul
      (QPoly.pMul [RatQ.frac 1 4, RatQ.one] [RatQ.frac 1 4, RatQ.one])
      (QPoly.pMul [RatQ.frac (-1) 4, RatQ.one] [RatQ.frac (-1) 4, RatQ.one])
    have heq : RatQ.req (QPoly.pEval (QPoly.pMul pA pB) t)
        (RatQ.mul (QPoly.pEval pB t) (QPoly.pEval pA t)) :=
      RatQ.req_trans (QPoly.pEval_pMul pA pB t) (RatQ.mul_comm_req _ _)
    exact RatQ.rle_of_req_left heq (RatQ.mul_nonpos_of_nonneg_of_nonpos hqnn hf8)
  exact RatQ.rle_of_req_left (RatQ.req_symm (QPoly.pEq_sound _ _ leech_delsarte_poly_cert.1 t)) hf24

/-- **Anti-Illusion Guardrail (`delsarte_neg_coeff_false_bound`)**:
    Negative higher Gegenbauer coefficients (`c_5 = -1/16, c_6 = -1/64`) yield
    `g(1) / c_0 = 72/13 < 6 = τ₂`, proving `c_k ≥ 0` is indispensable. -/
theorem delsarte_neg_coeff_false_bound :
    let badCoeffs : List RatQ :=
      [RatQ.frac 13 64, RatQ.frac 7 16, RatQ.frac 3 8, RatQ.frac 3 16,
       RatQ.zero, RatQ.frac (-1) 16, RatQ.frac (-1) 64]
    let g := QPoly.fromZonalCoeffs 2 badCoeffs
    RatQ.rlt (RatQ.frac (-1) 64) RatQ.zero ∧
    RatQ.req (QPoly.pEval g RatQ.one) (RatQ.frac 9 8) ∧
    RatQ.rlt (RatQ.div (QPoly.pEval g RatQ.one) (RatQ.frac 13 64)) (RatQ.ofInt 6) := by
  decide

/-! ## Axiom Audits (strictly within `{propext, Classical.choice, Quot.sound}`) -/

#print axioms Qp.qp_split_sum
#print axioms Qp.qp_split_strict_lt
#print axioms Qp.qp_lt_iff_exists_add
#print axioms Qp.qp_exclusive_disjoint
#print axioms Qp.qp_shared_read_not_write
#print axioms Qp.qp_par_for_partition
#print axioms walsh_orthogonality
#print axioms fwht_eq_walshTransform
#print axioms fwht_parseval_step
#print axioms walsh_parseval
#print axioms walsh_parseval_n2
#print axioms walsh_parseval_n3
#print axioms fwht_involution
#print axioms int_cauchy_schwarz
#print axioms clifford_anticomm_tradeoff
#print axioms commuting_involutions_break_tradeoff
#print axioms delsarte_spherical_code_bound
#print axioms e8_delsarte_poly_cert
#print axioms leech_delsarte_poly_cert
#print axioms e8_delsarte_nonpos_universal
#print axioms e8_kissing_le_240
#print axioms leech_delsarte_nonpos_universal
#print axioms delsarte_neg_coeff_false_bound

end ZcvidIrisFracWalshCert
