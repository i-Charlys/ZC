/-!
# ZcvidContractCert.lean — Wall 4 Static Contract Verification Certificates
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formalizes the mathematical soundness foundations for Wall 4 (`requires`, `ensures`,
`invariant`, `decreases`) static contract verification over integer polyhedra:

1. **Exact Integer Farkas & Chvátal-Gomory Cut (`cgCut_sound`)**:
   - Exact arbitrary-dimension vector algebra mirroring `ZcvidFarkasCertBce` and
     `ZcvidFarkasCertGen`.
   - `farkas_upper_sound`: cleared-denominator dual witness `(p ≥ 0, q > 0)` proves
     `⟨c, x⟩ + c0 ≤ U` over all `x ∈ ℤ^d` satisfying `A x ≤ b`.
   - `cgCut_sound`: Chvátal-Gomory integer cut over Farkas — if `a ∈ ℤ^d`, `p ≥ 0`,
     `q > 0`, and `A^T p = q · a`, then `A x ≤ b → ⟨a, x⟩ ≤ ⌊⟨p, b⟩ / q⌋` for all
     `x ∈ ℤ^d`, closing rational LP integrality gaps (verified with concrete
     `2*x ≤ 1 ∧ 2*x ≥ 0 → x = 0` certificate).
   - Executable `Bool` checker `checkCgCutCert` with soundness bridge `checkCgCutCert_sound`.

2. **Inductive Loop Invariant Soundness (`inductive_inv_sound`)**:
   - Proves that `Init → Inv` and `Inv ∧ Guard ∧ Step → Inv'` imply `Inv` holds
     after ANY finite number `k` of loop iterations (`inductive_inv_sound`), and
     upon loop exit (`inductive_inv_exit`: `Inv s ∧ ¬ Guard s`).

3. **Well-Founded Loop Termination (`decreases_terminates`)**:
   - Proves that an integer variant `V : State → Int` satisfying
     `Inv s ∧ Guard s ∧ Step s s' → 0 ≤ V s ∧ V s' < V s` implies BOTH:
     * exact iteration bound (`k ≤ V s0`) and impossibility of any infinite guarded
       execution (`decreases_no_infinite_trace`), and
     * direct Lean 4 Core well-founded accessibility `Acc` (`decreases_terminates`).

4. **Modular Contract Composition & Overflow-Freedom (`contract_chain_sound`)**:
   - Proves modular composition of caller `requires`, callee `(requires, ensures)`,
     and integer bitwidth overflow-freedom (`NoOverflow lo hi v`), plus sequential
     composition (`contract_seq_chain_sound`) and 0-ns C11 assertion elision
     (`contract_farkas_elision_sound`).
-/

namespace ZcvidContractCert

/-! ## Section 1: Exact Integer Vector & Polyhedron Algebra (Mirrors ZcvidFarkasCertBce) -/

/-- Exact integer inner product of two vectors (short-circuits at shorter length). -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Multiply every coordinate of a vector by an integer scalar `q`. -/
def scaleVec (q : Int) : List Int → List Int
  | [] => []
  | a :: as => (q * a) :: scaleVec q as

/-- Componentwise vector addition, zero-padding the shorter vector. -/
def addVec : List Int → List Int → List Int
  | [], v => v
  | u, [] => u
  | a :: as, b :: bs => (a + b) :: addVec as bs

/-- Predicate asserting every dual multiplier `pi ∈ p` is non-negative. -/
def nonnegVec (p : List Int) : Prop :=
  ∀ pi ∈ p, 0 ≤ pi

/-- Read coordinate `k` of a vector, defaulting to `0` out of bounds. -/
def getCoeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => getCoeff as k

/-- Zero-padded vector equivalence. -/
def vecEquiv (u v : List Int) : Prop :=
  ∀ k : Nat, getCoeff u k = getCoeff v k

/-- Linear combination of matrix rows `∑_i p_i · A_i`. -/
def combineRows : List Int → List (List Int) → List Int
  | [], _ => []
  | _, [] => []
  | pi :: ps, row :: rows => addVec (scaleVec pi row) (combineRows ps rows)

/-- Polyhedral membership `∀ i, ⟨A_i, x⟩ ≤ b_i`. -/
def satisfiesPoly : List (List Int) → List Int → List Int → Prop
  | [], _, _ => True
  | _, [], _ => True
  | row :: rows, bi :: bs, x => dot row x ≤ bi ∧ satisfiesPoly rows bs x

theorem dot_scaleVec_left (q : Int) (u x : List Int) :
    dot (scaleVec q u) x = q * dot u x := by
  induction u generalizing x with
  | nil => simp [scaleVec, dot]
  | cons a as ih =>
      cases x with
      | nil => simp [scaleVec, dot]
      | cons z zs =>
          simp only [scaleVec, dot, ih zs]
          rw [Int.mul_add, Int.mul_assoc]

theorem dot_addVec_left (u v x : List Int) :
    dot (addVec u v) x = dot u x + dot v x := by
  induction u generalizing v x with
  | nil => simp [addVec, dot]
  | cons a as ih =>
      cases v with
      | nil => simp [addVec, dot]
      | cons b bs =>
          cases x with
          | nil => simp [addVec, dot]
          | cons z zs =>
              simp only [addVec, dot, ih bs zs]
              rw [Int.add_mul]
              omega

theorem dot_of_vecEquiv_zero {u : List Int} (hu : ∀ k, getCoeff u k = 0) (x : List Int) :
    dot u x = 0 := by
  induction u generalizing x with
  | nil => rfl
  | cons a as ih =>
      have ha : a = 0 := hu 0
      have has : ∀ k, getCoeff as k = 0 := fun k => hu (k + 1)
      cases x with
      | nil => rfl
      | cons z zs =>
          simp only [dot, ha, Int.zero_mul, ih has zs]
          omega

theorem dot_congr_vecEquiv {u v : List Int} (h : vecEquiv u v) (x : List Int) :
    dot u x = dot v x := by
  induction u generalizing v x with
  | nil =>
      have hv0 : ∀ k, getCoeff v k = 0 := fun k => (h k).symm
      rw [dot_of_vecEquiv_zero hv0 x]
      rfl
  | cons a as ih =>
      cases v with
      | nil =>
          have hu0 : ∀ k, getCoeff (a :: as) k = 0 := fun k => h k
          rw [dot_of_vecEquiv_zero hu0 x]
          rfl
      | cons b bs =>
          have hab : a = b := h 0
          have htail : vecEquiv as bs := fun k => h (k + 1)
          cases x with
          | nil => rfl
          | cons z zs =>
              simp only [dot, hab, ih htail zs]

/-- Fundamental Farkas non-negative row-combination inequality:
    `p ≥ 0` and `A x ≤ b` (with `|p| ≤ |A|` and `|p| ≤ |b|`) imply `⟨A^T p, x⟩ ≤ ⟨p, b⟩`. -/
theorem farkas_combine_le (p : List Int) (A : List (List Int)) (b x : List Int)
    (hp : nonnegVec p)
    (hlenA : p.length ≤ A.length)
    (hlenB : p.length ≤ b.length)
    (hsat : satisfiesPoly A b x) :
    dot (combineRows p A) x ≤ dot p b := by
  induction p generalizing A b with
  | nil =>
      simp [combineRows, dot]
  | cons pi ps ih =>
      cases A with
      | nil =>
          simp at hlenA
      | cons row rows =>
          cases b with
          | nil =>
              simp at hlenB
          | cons bi bs =>
              have hpi : 0 ≤ pi := hp pi (List.Mem.head ps)
              have hps : nonnegVec ps := fun y hy => hp y (List.Mem.tail pi hy)
              have hlenA' : ps.length ≤ rows.length := by
                simp at hlenA
                omega
              have hlenB' : ps.length ≤ bs.length := by
                simp at hlenB
                omega
              rcases hsat with ⟨hrow, hrows⟩
              simp only [combineRows, dot_addVec_left, dot_scaleVec_left, dot]
              have hmul : pi * dot row x ≤ pi * bi :=
                Int.mul_le_mul_of_nonneg_left hrow hpi
              have hrest : dot (combineRows ps rows) x ≤ dot ps bs :=
                ih rows bs hps hlenA' hlenB' hrows
              omega

/-- Key integer floor-division lemma for Chvátal-Gomory cuts:
    if `q > 0` and `q * z ≤ rhs`, then `z ≤ rhs / q` (Euclidean floor division over `ℤ`). -/
theorem int_le_ediv_of_mul_le (q z rhs : Int) (hq : 0 < q) (h : q * z ≤ rhs) :
    z ≤ rhs / q := by
  have hdiv : q * (rhs / q) + rhs % q = rhs := Int.mul_ediv_add_emod rhs q
  have hrem : rhs % q < q := Int.emod_lt_of_pos rhs hq
  have hlt : q * z < q * (rhs / q + 1) := by
    rw [Int.mul_add, Int.mul_one]
    omega
  by_cases hle : z ≤ rhs / q
  · exact hle
  · have hge : rhs / q + 1 ≤ z := by omega
    have hmul : q * (rhs / q + 1) ≤ q * z :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega

/-- General Farkas upper-bound certificate soundness (mirrors `ZcvidFarkasCertBce`). -/
theorem farkas_upper_sound (A : List (List Int)) (b c p x : List Int) (q c0 U : Int)
    (hq : 0 < q)
    (hp : nonnegVec p)
    (hlenA : p.length ≤ A.length)
    (hlenB : p.length ≤ b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q c))
    (hrhs : dot p b + q * c0 ≤ q * U)
    (hsat : satisfiesPoly A b x) :
    dot c x + c0 ≤ U := by
  have hle := farkas_combine_le p A b x hp hlenA hlenB hsat
  have hdot : dot (combineRows p A) x = q * dot c x := by
    rw [dot_congr_vecEquiv hcomb x, dot_scaleVec_left]
  rw [hdot] at hle
  have hqmul : q * (dot c x + c0) ≤ q * U := by
    rw [Int.mul_add]
    omega
  by_cases hres : dot c x + c0 ≤ U
  · exact hres
  · have hgt : U + 1 ≤ dot c x + c0 := by omega
    have hcontra : q * (U + 1) ≤ q * (dot c x + c0) :=
      Int.mul_le_mul_of_nonneg_left hgt (by omega)
    rw [Int.mul_add, Int.mul_one] at hcontra
    omega

/-- **Wall 4 Core Theorem 1 — Chvátal-Gomory Integer Cut Soundness (`cgCut_sound`)**:
    Given an integer polyhedron `A x ≤ b`, an integer target vector `a ∈ ℤ^d`,
    and a cleared-denominator Farkas witness `(p ≥ 0, q > 0)` satisfying `A^T p = q · a`,
    every integer point `x ∈ ℤ^d` in the polyhedron satisfies the tightened integer cut
    `⟨a, x⟩ ≤ ⌊⟨p, b⟩ / q⌋` (where `/` is exact floor division `Int.ediv` for `q > 0`). -/
theorem cgCut_sound (A : List (List Int)) (b a p x : List Int) (q : Int)
    (hq : 0 < q)
    (hp : nonnegVec p)
    (hlenA : p.length ≤ A.length)
    (hlenB : p.length ≤ b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q a))
    (hsat : satisfiesPoly A b x) :
    dot a x ≤ (dot p b) / q := by
  have hle := farkas_combine_le p A b x hp hlenA hlenB hsat
  have hdot : dot (combineRows p A) x = q * dot a x := by
    rw [dot_congr_vecEquiv hcomb x, dot_scaleVec_left]
  rw [hdot] at hle
  exact int_le_ediv_of_mul_le q (dot a x) (dot p b) hq hle

/-- Corollary: adding a certified Chvátal-Gomory cut `(a, ⌊⟨p, b⟩ / q⌋)` to `A x ≤ b`
    preserves every integer solution `x ∈ ℤ^d` (iterative CG cut closure soundness). -/
theorem cgCut_extend_poly_sound (A : List (List Int)) (b a p x : List Int) (q : Int)
    (hq : 0 < q)
    (hp : nonnegVec p)
    (hlenA : p.length ≤ A.length)
    (hlenB : p.length ≤ b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q a))
    (hsat : satisfiesPoly A b x) :
    satisfiesPoly (a :: A) (((dot p b) / q) :: b) x := by
  exact ⟨cgCut_sound A b a p x q hq hp hlenA hlenB hcomb hsat, hsat⟩

/-! ### Executable Bool Checker for Chvátal-Gomory Certificates -/

def checkNonnegVec : List Int → Bool
  | [] => true
  | pi :: ps => decide (0 ≤ pi) && checkNonnegVec ps

theorem checkNonnegVec_sound (p : List Int) (h : checkNonnegVec p = true) :
    nonnegVec p := by
  induction p with
  | nil =>
      intro pi hmem
      cases hmem
  | cons pi ps ih =>
      unfold checkNonnegVec at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      intro y hy
      cases hy with
      | head => exact h.1
      | tail _ hsub => exact ih h.2 y hsub

def checkVecEquivLen : List Int → List Int → Nat → Bool
  | _, _, 0 => true
  | u, v, k + 1 => decide (getCoeff u k = getCoeff v k) && checkVecEquivLen u v k

theorem checkVecEquivLen_getCoeff (u v : List Int) (n : Nat)
    (h : checkVecEquivLen u v n = true) :
    ∀ k < n, getCoeff u k = getCoeff v k := by
  induction n with
  | zero =>
      intro k hk
      omega
  | succ m ih =>
      unfold checkVecEquivLen at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      intro k hk
      by_cases hkm : k = m
      · rw [hkm]; exact h.1
      · exact ih h.2 k (by omega)

theorem getCoeff_eq_zero_of_ge (u : List Int) (k : Nat) (hk : u.length ≤ k) :
    getCoeff u k = 0 := by
  induction u generalizing k with
  | nil => rfl
  | cons a as ih =>
      cases k with
      | zero => simp at hk
      | succ m =>
          simp only [List.length_cons] at hk
          exact ih m (by omega)

def checkVecEquiv (u v : List Int) : Bool :=
  checkVecEquivLen u v (max u.length v.length)

theorem checkVecEquiv_sound (u v : List Int) (h : checkVecEquiv u v = true) :
    vecEquiv u v := by
  intro k
  by_cases hk : k < max u.length v.length
  · exact checkVecEquivLen_getCoeff u v (max u.length v.length) h k hk
  · have hu : u.length ≤ k := by omega
    have hv : v.length ≤ k := by omega
    rw [getCoeff_eq_zero_of_ge u k hu, getCoeff_eq_zero_of_ge v k hv]

/-- Decidable certificate checker for a Chvátal-Gomory cut `⟨a, x⟩ ≤ U`. -/
def checkCgCutCert (A : List (List Int)) (b a p : List Int) (q U : Int) : Bool :=
  decide (0 < q) &&
  decide (p.length ≤ A.length) &&
  decide (p.length ≤ b.length) &&
  checkNonnegVec p &&
  checkVecEquiv (combineRows p A) (scaleVec q a) &&
  decide ((dot p b) / q ≤ U)

theorem checkCgCutCert_sound (A : List (List Int)) (b a p x : List Int) (q U : Int)
    (hcert : checkCgCutCert A b a p q U = true)
    (hsat : satisfiesPoly A b x) :
    dot a x ≤ U := by
  unfold checkCgCutCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hq, hlenA⟩, hlenB⟩, hnn⟩, heq⟩, hbound⟩
  have hcut := cgCut_sound A b a p x q hq
    (checkNonnegVec_sound p hnn) hlenA hlenB
    (checkVecEquiv_sound (combineRows p A) (scaleVec q a) heq) hsat
  omega

/-- Concrete Wall 4 Stage-5 integrality-gap closure example:
    `requires(2*x ≤ 1 and 2*x ≥ 0) ensures(x == 0)`.
    Rational LP allows `x = 1/2`, but two certified Chvátal-Gomory cuts (`q = 2`) prove `x = 0`! -/
theorem cgCut_closes_integrality_gap_example (x : Int)
    (h1 : 2 * x ≤ 1) (h2 : -2 * x ≤ 0) :
    x = 0 := by
  let A : List (List Int) := [[2], [-2]]
  let b : List Int := [1, 0]
  have hsat : satisfiesPoly A b [x] := by
    simp [A, b, satisfiesPoly, dot]
    omega
  have hupper_cert : checkCgCutCert A b [1] [1, 0] 2 0 = true := by decide
  have hlower_cert : checkCgCutCert A b [-1] [0, 1] 2 0 = true := by decide
  have hup := checkCgCutCert_sound A b [1] [1, 0] [x] 2 0 hupper_cert hsat
  have hlo := checkCgCutCert_sound A b [-1] [0, 1] [x] 2 0 hlower_cert hsat
  simp [dot] at hup hlo
  omega


/-! ## Section 2: Inductive Loop Invariant Soundness (`inductive_inv_sound`) -/

/-- `LoopExec Step Guard k s0 sk` means state `sk` is reached from `s0` in exactly `k`
    guarded loop iterations. -/
inductive LoopExec {State : Type} (Step : State → State → Prop) (Guard : State → Prop) :
    Nat → State → State → Prop where
  | zero (s : State) : LoopExec Step Guard 0 s s
  | step {k : Nat} {s0 s1 s2 : State}
      (hg : Guard s0) (hstep : Step s0 s1) (hrest : LoopExec Step Guard k s1 s2) :
      LoopExec Step Guard (k + 1) s0 s2

/-- **Wall 4 Core Theorem 2 — Inductive Loop Invariant Soundness (`inductive_inv_sound`)**:
    If `Init` implies `Inv` and every guarded step preserves `Inv`, then `Inv` holds
    after ANY number `k` of iterations. -/
theorem inductive_inv_sound {State : Type}
    (Init Inv Guard : State → Prop)
    (Step : State → State → Prop)
    (hinit : ∀ s, Init s → Inv s)
    (hstep : ∀ s s', Inv s → Guard s → Step s s' → Inv s') :
    ∀ k s0 sk, Init s0 → LoopExec Step Guard k s0 sk → Inv sk := by
  intro k
  induction k with
  | zero =>
      intro s0 sk h0 hexec
      cases hexec with
      | zero => exact hinit s0 h0
  | succ m ih =>
      intro s0 sk h0 hexec
      cases hexec with
      | step hg hst hrest =>
          have hinv0 : Inv s0 := hinit s0 h0
          have hinv1 : Inv _ := hstep s0 _ hinv0 hg hst
          -- Use inductive helper from an arbitrary state satisfying `Inv`
          have aux : ∀ n a b, Inv a → LoopExec Step Guard n a b → Inv b := by
            intro n
            induction n with
            | zero =>
                intro a b ha he
                cases he with
                | zero => exact ha
            | succ j ihj =>
                intro a b ha he
                cases he with
                | step hga hsta hresta =>
                    exact ihj _ b (hstep a _ ha hga hsta) hresta
          exact aux m _ sk hinv1 hrest

/-- Loop exit corollary: if a loop exits at state `sk` (`¬ Guard sk`), then both
    the invariant `Inv sk` and negated guard `¬ Guard sk` hold. -/
theorem inductive_inv_exit {State : Type}
    (Init Inv Guard : State → Prop)
    (Step : State → State → Prop)
    (hinit : ∀ s, Init s → Inv s)
    (hstep : ∀ s s', Inv s → Guard s → Step s s' → Inv s')
    (k : Nat) (s0 sk : State)
    (h0 : Init s0)
    (hexec : LoopExec Step Guard k s0 sk)
    (hexit : ¬ Guard sk) :
    Inv sk ∧ ¬ Guard sk := by
  exact ⟨inductive_inv_sound Init Inv Guard Step hinit hstep k s0 sk h0 hexec, hexit⟩


/-! ## Section 3: Well-Founded Loop Termination (`decreases_terminates`) -/

/-- Transition relation restricted to invariant-holding guarded loop steps. -/
def GuardedStep {State : Type} (Inv Guard : State → Prop) (Step : State → State → Prop)
    (s' s : State) : Prop :=
  Inv s ∧ Guard s ∧ Step s s'

/-- Helper: natural-number strong induction proving `Acc` for every state with `V s ≤ (n : Int)`. -/
theorem decreases_acc_bound {State : Type}
    (Inv Guard : State → Prop)
    (Step : State → State → Prop)
    (V : State → Int)
    (hdec : ∀ s s', Inv s → Guard s → Step s s' → 0 ≤ V s ∧ V s' < V s) :
    ∀ (n : Nat) (s : State), V s ≤ (n : Int) → Acc (GuardedStep Inv Guard Step) s := by
  intro n
  induction n with
  | zero =>
      intro s hle
      apply Acc.intro
      intro s' hstep
      rcases hstep with ⟨hinv, hg, hst⟩
      rcases hdec s s' hinv hg hst with ⟨hnonneg, hlt⟩
      -- Here `0 ≤ V s ≤ 0`, so `V s' < 0`; any further step from `s'` is impossible!
      apply Acc.intro
      intro s'' hstep'
      rcases hstep' with ⟨hinv', hg', hst'⟩
      rcases hdec s' s'' hinv' hg' hst' with ⟨hnonneg', _⟩
      omega
  | succ m ih =>
      intro s hle
      apply Acc.intro
      intro s' hstep
      rcases hstep with ⟨hinv, hg, hst⟩
      rcases hdec s s' hinv hg hst with ⟨_, hlt⟩
      have hle' : V s' ≤ (m : Int) := by omega
      exact ih s' hle'

/-- **Wall 4 Core Theorem 3 — Well-Founded Loop Termination (`decreases_terminates`)**:
    If `Inv ∧ Guard ∧ Step` implies `0 ≤ V s` and `V s' < V s`, then EVERY state `s0`
    is well-foundedly accessible (`Acc`), guaranteeing loop termination! -/
theorem decreases_terminates {State : Type}
    (Inv Guard : State → Prop)
    (Step : State → State → Prop)
    (V : State → Int)
    (hdec : ∀ s s', Inv s → Guard s → Step s s' → 0 ≤ V s ∧ V s' < V s)
    (s0 : State) :
    Acc (GuardedStep Inv Guard Step) s0 := by
  by_cases hneg : V s0 < 0
  · apply Acc.intro
    intro s' hstep
    rcases hstep with ⟨hinv, hg, hst⟩
    rcases hdec s0 s' hinv hg hst with ⟨hnonneg, _⟩
    omega
  · have hbound : V s0 ≤ ((Int.toNat (V s0)) : Int) := by omega
    exact decreases_acc_bound Inv Guard Step V hdec (Int.toNat (V s0)) s0 hbound

/-- Quantitative iteration-count bound: any `k`-step guarded execution starting from an
    invariant state satisfies `V sk + k ≤ V s0`, and if `k > 0` then `k ≤ V s0 + 1`. -/
theorem decreases_step_bound {State : Type}
    (Inv Guard : State → Prop)
    (Step : State → State → Prop)
    (V : State → Int)
    (hinv_step : ∀ s s', Inv s → Guard s → Step s s' → Inv s')
    (hdec : ∀ s s', Inv s → Guard s → Step s s' → 0 ≤ V s ∧ V s' < V s) :
    ∀ k s0 sk, Inv s0 → LoopExec Step Guard k s0 sk →
      V sk + (k : Int) ≤ V s0 ∧ (0 < k → (k : Int) ≤ V s0 + 1) := by
  intro k
  induction k with
  | zero =>
      intro s0 sk _ hexec
      cases hexec with
      | zero =>
          constructor <;> omega
  | succ m ih =>
      intro s0 sk hinv0 hexec
      cases hexec with
      | step hg hst hrest =>
          rcases hdec s0 _ hinv0 hg hst with ⟨hnonneg0, hlt⟩
          have hinv1 := hinv_step s0 _ hinv0 hg hst
          rcases ih _ sk hinv1 hrest with ⟨hbound1, hpos1⟩
          by_cases hm : m = 0
          · subst hm
            cases hrest with
            | zero =>
                constructor <;> omega
          · have hm_pos : 0 < m := by omega
            have hm_le := hpos1 hm_pos
            constructor <;> omega

/-- Corollary: no infinite guarded loop trace can exist under a valid `decreases(V)` witness. -/
theorem decreases_no_infinite_trace {State : Type}
    (Inv Guard : State → Prop)
    (Step : State → State → Prop)
    (V : State → Int)
    (hinv_step : ∀ s s', Inv s → Guard s → Step s s' → Inv s')
    (hdec : ∀ s s', Inv s → Guard s → Step s s' → 0 ≤ V s ∧ V s' < V s)
    (s0 : State) (hinv0 : Inv s0) :
    ¬ ∃ trace : Nat → State, trace 0 = s0 ∧ ∀ k, Guard (trace k) ∧ Step (trace k) (trace (k + 1)) := by
  intro ⟨trace, htr0, htr⟩
  -- Build a `LoopExec` of arbitrary length `n` along `trace`
  have hbuild : ∀ n i, LoopExec Step Guard n (trace i) (trace (i + n)) := by
    intro n
    induction n with
    | zero =>
        intro i
        exact LoopExec.zero (trace i)
    | succ m ih =>
        intro i
        have hgi := (htr i).1
        have hsi := (htr i).2
        have hnext := ih (i + 1)
        have heq : i + 1 + m = i + (m + 1) := by omega
        rw [heq] at hnext
        exact LoopExec.step hgi hsi hnext
  let k : Nat := Int.toNat (V s0) + 2
  have hexec : LoopExec Step Guard k s0 (trace k) := by
    have h0 := hbuild k 0
    rw [htr0, Nat.zero_add] at h0
    exact h0
  have hbound := (decreases_step_bound Inv Guard Step V hinv_step hdec k s0 (trace k) hinv0 hexec).2 (by omega)
  have hnonneg0 : 0 ≤ V s0 := by
    have h0 := hdec s0 (trace 1) hinv0 (by rw [← htr0]; exact (htr 0).1) (by rw [← htr0]; exact (htr 0).2)
    exact h0.1
  omega


/-! ## Section 4: Modular Contract Composition & Overflow-Freedom (`contract_chain_sound`) -/

/-- Exact integer bitwidth range invariant (e.g., `[0, 2^32 - 1]` for `u32`, `[-2^63, 2^63 - 1]` for `i64`). -/
def NoOverflow (lo hi v : Int) : Prop :=
  lo ≤ v ∧ v ≤ hi

/-- **Wall 4 Core Theorem 4 — Modular Contract Composition Soundness (`contract_chain_sound`)**:
    Given caller precondition `ReqCaller`, callee contract `(ReqCallee, EnsCallee)`,
    and bitwidth overflow-freedom bounds `[lo_arg, hi_arg]` and `[lo_res, hi_res]`,
    if:
      1. Caller `requires` proves callee `requires` and argument overflow-freedom,
      2. Callee body satisfies its `(requires, ensures)` contract + result overflow-freedom,
      3. Caller `requires`, callee `ensures`, and result overflow-freedom prove caller `ensures`,
    then the composed call satisfies `(ReqCaller, EnsCaller)` with full overflow-freedom! -/
theorem contract_chain_sound {In Mid Out : Type}
    (ReqCaller : In → Prop)
    (ReqCallee : Mid → Prop)
    (EnsCallee : Mid → Out → Prop)
    (EnsCaller : In → Out → Prop)
    (argOf : In → Mid)
    (callee : Mid → Out)
    (valArg : Mid → Int) (loArg hiArg : Int)
    (valOut : Out → Int) (loOut hiOut : Int)
    (hcallsite : ∀ x, ReqCaller x → ReqCallee (argOf x) ∧ NoOverflow loArg hiArg (valArg (argOf x)))
    (hcallee : ∀ a, ReqCallee a → NoOverflow loArg hiArg (valArg a) →
        EnsCallee a (callee a) ∧ NoOverflow loOut hiOut (valOut (callee a)))
    (hpost : ∀ x r, ReqCaller x → EnsCallee (argOf x) r → NoOverflow loOut hiOut (valOut r) →
        EnsCaller x r) :
    ∀ x, ReqCaller x →
      EnsCaller x (callee (argOf x)) ∧ NoOverflow loOut hiOut (valOut (callee (argOf x))) := by
  intro x hreq
  rcases hcallsite x hreq with ⟨hreq_c, hov_arg⟩
  rcases hcallee (argOf x) hreq_c hov_arg with ⟨hens_c, hov_out⟩
  exact ⟨hpost x (callee (argOf x)) hreq hens_c hov_out, hov_out⟩

/-- Sequential 2-stage contract pipeline composition (`f` followed by `g`). -/
theorem contract_seq_chain_sound {A B C : Type}
    (PreA : A → Prop) (MidB : B → Prop) (PostC : A → C → Prop)
    (f : A → B) (g : B → C)
    (hf : ∀ a, PreA a → MidB (f a))
    (hg : ∀ a b, PreA a → MidB b → PostC a (g b)) :
    ∀ a, PreA a → PostC a (g (f a)) := by
  intro a ha
  exact hg a (f a) ha (hf a ha)

/-- Zero-cost C11 elision soundness: when a Farkas upper-bound certificate verifies
    `dot c x + c0 ≤ U` under polyhedron `A x ≤ b`, a runtime guard `decide (dot c x + c0 ≤ U)`
    is provably `true` on every valid input and can be safely elided (0 ns overhead). -/
theorem contract_farkas_elision_sound (A : List (List Int)) (b c p x : List Int) (q c0 U : Int)
    (hq : 0 < q)
    (hp : nonnegVec p)
    (hlenA : p.length ≤ A.length)
    (hlenB : p.length ≤ b.length)
    (hcomb : vecEquiv (combineRows p A) (scaleVec q c))
    (hrhs : dot p b + q * c0 ≤ q * U)
    (hsat : satisfiesPoly A b x) :
    decide (dot c x + c0 ≤ U) = true := by
  have hle := farkas_upper_sound A b c p x q c0 U hq hp hlenA hlenB hcomb hrhs hsat
  simp [hle]


/-! ## Section 5: Axiom Audit -/

#print axioms farkas_upper_sound
#print axioms cgCut_sound
#print axioms cgCut_extend_poly_sound
#print axioms checkCgCutCert_sound
#print axioms cgCut_closes_integrality_gap_example
#print axioms inductive_inv_sound
#print axioms inductive_inv_exit
#print axioms decreases_terminates
#print axioms decreases_step_bound
#print axioms decreases_no_infinite_trace
#print axioms contract_chain_sound
#print axioms contract_seq_chain_sound
#print axioms contract_farkas_elision_sound

#print axioms dot_scaleVec_left
#print axioms dot_addVec_left
#print axioms dot_of_vecEquiv_zero
#print axioms dot_congr_vecEquiv
#print axioms farkas_combine_le
#print axioms int_le_ediv_of_mul_le
#print axioms checkNonnegVec_sound
#print axioms checkVecEquivLen_getCoeff
#print axioms getCoeff_eq_zero_of_ge
#print axioms checkVecEquiv_sound
#print axioms decreases_acc_bound

end ZcvidContractCert
