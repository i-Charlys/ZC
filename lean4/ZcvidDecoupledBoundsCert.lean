/-!
# ZcvidDecoupledBoundsCert.lean — Decoupled Asymmetric Bounds & Multi-Branch Ranking Certificates
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).

Formalizes the mathematical soundness foundations for transferring **Decoupled Asymmetric
Sub/Super-Additive Bounds** into ZC's static verifiers (`zclang/aara_verifier.py` and
`zclang/contract_verifier.py`):

1. **Exact Integer Linear Potential & Farkas Lower-Bound Algebra** (`dot_combineGe_ge`):
   - Cleared-denominator nonnegative multipliers `μ ≥ 0` on guard inequalities `G x ≥ g`
     certify `Phi(x) = ⟨G^T μ, x⟩ ≥ ⟨μ, g⟩ = L` over all `x ∈ ℤ^k`.

2. **Decoupled Asymmetric One-Sided Synchronization Theorem**:
   - `decoupled_pair_bounds_trace`: Two completely independent potentials `Phi_sup`
     (non-increasing on all transitions) and `Phi_inf` (non-decreasing on all transitions)
     jointly certify arbitrary `k`-step upper AND lower bounds WITHOUT any conserved equality.
   - `decoupled_guarded_exit_bounds`: Joint exit postcondition certification combining
     `Phi_sup`, `Phi_inf`, an inductive boundary invariant `Inv`, and loop exit `¬ Guard`.
   - `decoupled_strict_slack_beats_conserved`: Exact algebraic separation proving that
     asymmetric 2-branch updates `(-2, +1)` and `(-1, +2)` admit ZERO non-trivial conserved
     linear quantities, yet the decoupled pair `Phi_sup = 2a + b` and `Phi_inf = a + 2b`
     certifies tight two-sided bounds with strict slack (`-3` and `+3`).

3. **Asymmetric Multi-Branch Weighted Ranking Termination Theorem**:
   - `asymmetric_ranking_step_bound`, `asymmetric_ranking_terminates_bounded`, and
     `asymmetric_ranking_acc`: If `Guard s → L ≤ Phi s` and EVERY branch satisfies
     `Phi s' + 1 ≤ Phi s`, then the loop executes at most `Phi s0 - L + 1` iterations,
     admits no infinite guarded trace, and is well-founded (`Acc`).
   - `farkas_weighted_ranking_sound`: Direct bridge from cleared-denominator LP/Farkas
     integer certificates `(μ, w, L)` to bounded termination.

4. **Soundness Negative Controls**:
   - `single_bad_branch_breaks_termination`: Concrete counterexample proving that if even
     ONE branch violates `Δ Phi ≤ -1`, an infinite guarded trace exists.
   - `unsigned_wrap_breaks_ranking`: Concrete mod-256 counterexample proving unguarded
     unsigned subtraction wraps and increases `Phi`, justifying fail-closed rejection.

5. **Concrete ZC Dual-Counter & Token-Bucket Certificates**:
   - `zc_dual_counter_3a_b_cert` (`asym_dual`: `3a + b` terminates where `a + b` fails),
   - `zc_trade_tokens_decoupled_bounds` (`trade_tokens`: `b ≤ 2n ∧ n ≤ 2b` with no conservation),
   - `zc_bucket3_no_conserved_linear`, `zc_bucket3_decoupled_bounds` (3-variable token bucket).
-/

namespace ZcvidDecoupledBoundsCert

/-! ## Section 1: Exact Integer Vector & Farkas Lower-Bound Algebra -/

/-- Exact integer inner product of two vectors. -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Multiply every coordinate of a vector by an integer scalar `q`. -/
def scaleVec (q : Int) : List Int → List Int
  | [] => []
  | a :: as => (q * a) :: scaleVec q as

/-- Componentwise vector addition (zero-padding shorter vector). -/
def addVec : List Int → List Int → List Int
  | [], v => v
  | u, [] => u
  | a :: as, b :: bs => (a + b) :: addVec as bs

/-- Predicate asserting every dual multiplier `μ_i` is non-negative. -/
def nonnegVec (mu : List Int) : Prop :=
  ∀ m ∈ mu, 0 ≤ m

/-- Linear combination of guard rows `G^T μ = ∑_i μ_i · G_i`. -/
def combineGe : List Int → List (List Int) → List Int
  | [], _ => []
  | _, [] => []
  | m :: ms, row :: rows => addVec (scaleVec m row) (combineGe ms rows)

/-- Guard polyhedron membership `∀ i, ⟨G_i, x⟩ ≥ g_i`. -/
def satisfiesGe : List (List Int) → List Int → List Int → Prop
  | [], _, _ => True
  | _, [], _ => True
  | row :: rows, gi :: gs, x => gi ≤ dot row x ∧ satisfiesGe rows gs x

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

theorem dot_addVec_right (w x d : List Int) :
    dot w (addVec x d) = dot w x + dot w d := by
  induction w generalizing x d with
  | nil => simp [dot]
  | cons a as ih =>
      cases x with
      | nil =>
          cases d with
          | nil => simp [addVec, dot]
          | cons b bs => simp [addVec, dot]
      | cons y ys =>
          cases d with
          | nil => simp [addVec, dot]
          | cons b bs =>
              simp only [addVec, dot, ih ys bs]
              rw [Int.mul_add]
              omega

private theorem mul_le_mul_of_nonneg_left_int {m a b : Int}
    (hm : 0 ≤ m) (hab : a ≤ b) : m * a ≤ m * b := by
  have hdiff : 0 ≤ b - a := by omega
  have hprod : 0 ≤ m * (b - a) := Int.mul_nonneg hm hdiff
  rw [Int.mul_sub] at hprod
  omega

/-- Exact Farkas lower-bound soundness:
    if `μ ≥ 0` and `G x ≥ g`, then `⟨G^T μ, x⟩ ≥ ⟨μ, g⟩`. -/
theorem dot_combineGe_ge (mu : List Int) (G : List (List Int)) (g x : List Int)
    (hlen : G.length = g.length)
    (hmu : nonnegVec mu)
    (hsat : satisfiesGe G g x) :
    dot mu g ≤ dot (combineGe mu G) x := by
  induction mu generalizing G g with
  | nil =>
      simp [combineGe, dot]
  | cons m ms ih =>
      cases G with
      | nil =>
          cases g with
          | nil => simp [combineGe, dot]
          | cons _ _ => simp at hlen
      | cons row rows =>
          cases g with
          | nil => simp at hlen
          | cons gi gs =>
              have hm : 0 ≤ m := hmu m (by simp)
              have hms : nonnegVec ms := fun y hy => hmu y (by simp [hy])
              have hlen' : rows.length = gs.length := by simpa using hlen
              rcases hsat with ⟨hrow, hrest⟩
              have hhead : m * gi ≤ m * dot row x := mul_le_mul_of_nonneg_left_int hm hrow
              have htail : dot ms gs ≤ dot (combineGe ms rows) x := ih rows gs hlen' hms hrest
              simp only [combineGe, dot]
              rw [dot_addVec_left, dot_scaleVec_left]
              omega

/-! ## Section 2: Decoupled Asymmetric One-Sided Synchronization Theorem -/

/-- Exact `k`-step transition trace for a relation `Step`. -/
inductive StepTrace {S : Type} (Step : S → S → Prop) : Nat → S → S → Prop where
  | refl (s : S) : StepTrace Step 0 s s
  | step {k : Nat} {s s' s'' : S} :
      Step s s' → StepTrace Step k s' s'' → StepTrace Step (k + 1) s s''

/-- Exact `k`-step guarded loop trace where `Guard` holds before every step. -/
inductive GuardedTrace {S : Type} (Guard : S → Prop) (Step : S → S → Prop) :
    Nat → S → S → Prop where
  | refl (s : S) : GuardedTrace Guard Step 0 s s
  | step {k : Nat} {s s' s'' : S} :
      Guard s → Step s s' → GuardedTrace Guard Step k s' s'' →
      GuardedTrace Guard Step (k + 1) s s''

/-- A non-increasing potential `Phi_sup` yields an upper bound across any `k`-step trace. -/
theorem phi_sup_nonincreasing_trace {S : Type} {Step : S → S → Prop}
    (Phi_sup : S → Int)
    (hdec : ∀ s s', Step s s' → Phi_sup s' ≤ Phi_sup s)
    {k : Nat} {s0 sk : S} (htr : StepTrace Step k s0 sk) :
    Phi_sup sk ≤ Phi_sup s0 := by
  induction htr with
  | refl _ => exact Int.le_refl _
  | step hstep _ ih =>
      have h1 := hdec _ _ hstep
      omega

/-- A non-decreasing potential `Phi_inf` yields a lower bound across any `k`-step trace. -/
theorem phi_inf_nondecreasing_trace {S : Type} {Step : S → S → Prop}
    (Phi_inf : S → Int)
    (hinc : ∀ s s', Step s s' → Phi_inf s ≤ Phi_inf s')
    {k : Nat} {s0 sk : S} (htr : StepTrace Step k s0 sk) :
    Phi_inf s0 ≤ Phi_inf sk := by
  induction htr with
  | refl _ => exact Int.le_refl _
  | step hstep _ ih =>
      have h1 := hinc _ _ hstep
      omega

/-- **Decoupled Asymmetric One-Sided Synchronization Theorem**:
    Two completely independent potentials `Phi_sup` (non-increasing) and `Phi_inf`
    (non-decreasing) jointly certify arbitrary `k`-step upper and lower bounds
    WITHOUT requiring any conserved equality `Phi(s') = Phi(s)`. -/
theorem decoupled_pair_bounds_trace {S : Type} {Step : S → S → Prop}
    (Phi_sup Phi_inf : S → Int)
    (hsup : ∀ s s', Step s s' → Phi_sup s' ≤ Phi_sup s)
    (hinf : ∀ s s', Step s s' → Phi_inf s ≤ Phi_inf s')
    {k : Nat} {s0 sk : S} (htr : StepTrace Step k s0 sk) :
    Phi_sup sk ≤ Phi_sup s0 ∧ Phi_inf s0 ≤ Phi_inf sk :=
  ⟨phi_sup_nonincreasing_trace Phi_sup hsup htr,
   phi_inf_nondecreasing_trace Phi_inf hinf htr⟩

/-- Guarded loop induction combining decoupled `(Phi_sup, Phi_inf)` with an inductive
    boundary invariant `Inv` and loop-exit condition `¬ Guard sk`. -/
theorem decoupled_guarded_exit_bounds {S : Type}
    (Guard Inv : S → Prop) (Step : S → S → Prop)
    (Phi_sup Phi_inf : S → Int)
    (hinv_step : ∀ s s', Guard s → Inv s → Step s s' → Inv s')
    (hsup_step : ∀ s s', Guard s → Inv s → Step s s' → Phi_sup s' ≤ Phi_sup s)
    (hinf_step : ∀ s s', Guard s → Inv s → Step s s' → Phi_inf s ≤ Phi_inf s')
    {k : Nat} {s0 sk : S}
    (hinv0 : Inv s0)
    (htr : GuardedTrace Guard Step k s0 sk)
    (hexit : ¬ Guard sk) :
    Phi_sup sk ≤ Phi_sup s0 ∧ Phi_inf s0 ≤ Phi_inf sk ∧ Inv sk ∧ ¬ Guard sk := by
  induction htr with
  | refl s =>
      exact ⟨Int.le_refl _, Int.le_refl _, hinv0, hexit⟩
  | step hg hstep _ ih =>
      have hinv1 : Inv _ := hinv_step _ _ hg hinv0 hstep
      have hsup1 : Phi_sup _ ≤ Phi_sup _ := hsup_step _ _ hg hinv0 hstep
      have hinf1 : Phi_inf _ ≤ Phi_inf _ := hinf_step _ _ hg hinv0 hstep
      rcases ih hinv1 hexit with ⟨hsup_rest, hinf_rest, hinv_end, hex_end⟩
      exact ⟨by omega, by omega, hinv_end, hex_end⟩

/-- Core guarded induction lemma proving `Phi_sup`, `Phi_inf`, and `Inv` across any
    `GuardedTrace` without extra hypotheses. -/
theorem decoupled_guarded_trace_inv {S : Type}
    (Guard Inv : S → Prop) (Step : S → S → Prop)
    (Phi_sup Phi_inf : S → Int)
    (hinv_step : ∀ s s', Guard s → Inv s → Step s s' → Inv s')
    (hsup_step : ∀ s s', Guard s → Inv s → Step s s' → Phi_sup s' ≤ Phi_sup s)
    (hinf_step : ∀ s s', Guard s → Inv s → Step s s' → Phi_inf s ≤ Phi_inf s')
    {k : Nat} {s0 sk : S}
    (hinv0 : Inv s0)
    (htr : GuardedTrace Guard Step k s0 sk) :
    Phi_sup sk ≤ Phi_sup s0 ∧ Phi_inf s0 ≤ Phi_inf sk ∧ Inv sk := by
  induction htr with
  | refl s =>
      exact ⟨Int.le_refl _, Int.le_refl _, hinv0⟩
  | step hg hstep _ ih =>
      have hinv1 : Inv _ := hinv_step _ _ hg hinv0 hstep
      have hsup1 : Phi_sup _ ≤ Phi_sup _ := hsup_step _ _ hg hinv0 hstep
      have hinf1 : Phi_inf _ ≤ Phi_inf _ := hinf_step _ _ hg hinv0 hstep
      rcases ih hinv1 with ⟨hsup_rest, hinf_rest, hinv_end⟩
      exact ⟨by omega, by omega, hinv_end⟩

/-- Asymmetric 2-branch trade transition: `(-2, +1)` or `(-1, +2)`. -/
def AsymTradeStep (s s' : Int × Int) : Prop :=
  (s'.1 = s.1 - 2 ∧ s'.2 = s.2 + 1) ∨
  (s'.1 = s.1 - 1 ∧ s'.2 = s.2 + 2)

/-- **Exact Separation Theorem (`decoupled_strict_slack_beats_conserved`)**:
    For the asymmetric 2-branch transition `(-2, +1)` vs `(-1, +2)`:
      (1) NO non-trivial linear potential `w1*a + w2*b` is conserved across both branches;
      (2) Yet decoupled `Phi_sup(a, b) = 2*a + b` (strict slack `-3` on branch 1) and
          `Phi_inf(a, b) = a + 2*b` (strict slack `+3` on branch 2) certify exact two-sided
          bounds across ALL `k`-step traces! -/
theorem decoupled_strict_slack_beats_conserved :
    (∀ w1 w2 : Int, (-2 * w1 + w2 = 0) → (-w1 + 2 * w2 = 0) → w1 = 0 ∧ w2 = 0) ∧
    (∀ (k : Nat) (s0 sk : Int × Int), StepTrace AsymTradeStep k s0 sk →
      2 * sk.1 + sk.2 ≤ 2 * s0.1 + s0.2 ∧ s0.1 + 2 * s0.2 ≤ sk.1 + 2 * sk.2) := by
  constructor
  · intro w1 w2 h1 h2
    omega
  · intro k s0 sk htr
    have hsup : ∀ s s' : Int × Int, AsymTradeStep s s' →
        2 * s'.1 + s'.2 ≤ 2 * s.1 + s.2 := by
      intro s s' hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hinf : ∀ s s' : Int × Int, AsymTradeStep s s' →
        s.1 + 2 * s.2 ≤ s'.1 + 2 * s'.2 := by
      intro s s' hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    exact decoupled_pair_bounds_trace
      (fun s : Int × Int => 2 * s.1 + s.2)
      (fun s : Int × Int => s.1 + 2 * s.2)
      hsup hinf htr

/-! ## Section 3: Asymmetric Multi-Branch Weighted Ranking Termination Theorem -/

/-- Disjunction of a finite list of loop-body branch transition relations. -/
def MultiBranchStep {S : Type} (branches : List (S → S → Prop)) (s s' : S) : Prop :=
  ∃ R ∈ branches, R s s'

/-- Every `k`-step guarded trace under a strictly decreasing potential `Phi` drops
    `Phi` by at least `k`. -/
theorem asymmetric_ranking_step_bound {S : Type}
    (Guard : S → Prop) (branches : List (S → S → Prop)) (Phi : S → Int)
    (hdrop : ∀ R ∈ branches, ∀ s s', Guard s → R s s' → Phi s' + 1 ≤ Phi s)
    {k : Nat} {s0 sk : S}
    (htr : GuardedTrace Guard (MultiBranchStep branches) k s0 sk) :
    Phi sk + (k : Int) ≤ Phi s0 := by
  induction htr with
  | refl _ => omega
  | step hg hmb _ ih =>
      rcases hmb with ⟨R, hRmem, hRstep⟩
      have h1 : Phi _ + 1 ≤ Phi _ := hdrop R hRmem _ _ hg hRstep
      omega

/-- **Asymmetric Multi-Branch Weighted Ranking Termination Theorem**:
    If `Guard s → L ≤ Phi s` and EVERY branch `R ∈ branches` satisfies
    `Guard s → R s s' → Phi s' + 1 ≤ Phi s`, then:
      1. Any `k`-step guarded trace whose final state `sk` still satisfies `Guard sk`
         obeys `(k : Int) ≤ Phi s0 - L` (so the loop runs at most `Phi s0 - L + 1` steps), AND
      2. No infinite guarded execution trace exists! -/
theorem asymmetric_ranking_terminates_bounded {S : Type}
    (Guard : S → Prop) (branches : List (S → S → Prop)) (Phi : S → Int) (L : Int)
    (hlb : ∀ s, Guard s → L ≤ Phi s)
    (hdrop : ∀ R ∈ branches, ∀ s s', Guard s → R s s' → Phi s' + 1 ≤ Phi s) :
    (∀ (k : Nat) (s0 sk : S),
      GuardedTrace Guard (MultiBranchStep branches) k s0 sk →
      Guard sk → (k : Int) ≤ Phi s0 - L) ∧
    (∀ f : Nat → S,
      ¬ (∀ t : Nat, Guard (f t) ∧ MultiBranchStep branches (f t) (f (t + 1)))) := by
  constructor
  · intro k s0 sk htr hgk
    have h1 := asymmetric_ranking_step_bound Guard branches Phi hdrop htr
    have h2 := hlb sk hgk
    omega
  · intro f hinf
    have htr_fn : ∀ k : Nat, GuardedTrace Guard (MultiBranchStep branches) k (f 0) (f k) := by
      intro k
      induction k with
      | zero => exact GuardedTrace.refl (f 0)
      | succ m ihm =>
          -- Build (m + 1)-step trace from the front via helper lemma
          have hcat : ∀ {a b c : S} {p : Nat},
              GuardedTrace Guard (MultiBranchStep branches) p a b →
              Guard b → MultiBranchStep branches b c →
              GuardedTrace Guard (MultiBranchStep branches) (p + 1) a c := by
            intro a b c p hp hgb hbc
            induction hp with
            | refl _ => exact GuardedTrace.step hgb hbc (GuardedTrace.refl _)
            | step hg1 hs1 _ ihp => exact GuardedTrace.step hg1 hs1 (ihp hgb hbc)
          exact hcat ihm (hinf m).1 (hinf m).2
    let boundNat : Nat := Int.toNat (Phi (f 0) - L) + 1
    have htrB := htr_fn boundNat
    have hstep := asymmetric_ranking_step_bound Guard branches Phi hdrop htrB
    have hlbB := hlb (f boundNat) (hinf boundNat).1
    have htoNat : Phi (f 0) - L ≤ (Int.toNat (Phi (f 0) - L) : Int) := by
      omega
    have hcast : (boundNat : Int) = (Int.toNat (Phi (f 0) - L) : Int) + 1 := by
      simp [boundNat]
    omega

/-- Direct Lean 4 Core well-founded accessibility `Acc` for multi-branch weighted ranking. -/
theorem asymmetric_ranking_acc {S : Type}
    (Guard : S → Prop) (branches : List (S → S → Prop)) (Phi : S → Int) (L : Int)
    (hlb : ∀ s, Guard s → L ≤ Phi s)
    (hdrop : ∀ R ∈ branches, ∀ s s', Guard s → R s s' → Phi s' + 1 ≤ Phi s)
    (s0 : S) :
    Acc (fun s' s => Guard s ∧ MultiBranchStep branches s s') s0 := by
  have haux : ∀ (n : Nat) (s : S),
      Phi s - L ≤ (n : Int) →
      Acc (fun s' s => Guard s ∧ MultiBranchStep branches s s') s := by
    intro n
    induction n with
    | zero =>
        intro s hle
        apply Acc.intro
        intro s' ⟨hg, hmb⟩
        rcases hmb with ⟨R, hRmem, hRstep⟩
        have hd := hdrop R hRmem s s' hg hRstep
        have hls := hlb s hg
        apply Acc.intro
        intro s'' ⟨hg', _⟩
        have hls' := hlb s' hg'
        omega
    | succ m ih =>
        intro s hle
        apply Acc.intro
        intro s' ⟨hg, hmb⟩
        rcases hmb with ⟨R, hRmem, hRstep⟩
        have hd := hdrop R hRmem s s' hg hRstep
        exact ih s' (by omega)
  exact haux (Int.toNat (Phi s0 - L)) s0 (by omega)

/-- Shift-branch transition relation `x' = x + d` for `d ∈ deltas`. -/
def ShiftBranch (d : List Int) (x x' : List Int) : Prop :=
  x' = addVec x d

/-- **Farkas-Certified Weighted Ranking Soundness Bridge**:
    Directly connects `zclang/aara_verifier.py`'s cleared-denominator integer certificate
    `(μ ≥ 0, w = G^T μ, L = ⟨μ, g⟩, ∀ d ∈ deltas, ⟨w, d⟩ ≤ -1)` to exact bounded
    termination over `ℤ^k`. -/
theorem farkas_weighted_ranking_sound
    (G : List (List Int)) (g mu : List Int) (deltas : List (List Int))
    (hlen : G.length = g.length)
    (hmu : nonnegVec mu)
    (hdec : ∀ d ∈ deltas, dot (combineGe mu G) d ≤ -1) :
    let w := combineGe mu G
    let L := dot mu g
    let Guard : List Int → Prop := satisfiesGe G g
    let branches := deltas.map ShiftBranch
    (∀ (k : Nat) (x0 xk : List Int),
      GuardedTrace Guard (MultiBranchStep branches) k x0 xk →
      Guard xk → (k : Int) ≤ dot w x0 - L) ∧
    (∀ f : Nat → List Int,
      ¬ (∀ t : Nat, Guard (f t) ∧ MultiBranchStep branches (f t) (f (t + 1)))) := by
  dsimp only
  apply asymmetric_ranking_terminates_bounded
    (satisfiesGe G g) (deltas.map ShiftBranch) (fun x => dot (combineGe mu G) x) (dot mu g)
  · intro x hgx
    exact dot_combineGe_ge mu G g x hlen hmu hgx
  · intro R hRmem x x' _ hRstep
    have hex : ∃ d ∈ deltas, ShiftBranch d = R := by
      clear hRstep
      induction deltas with
      | nil => simp at hRmem
      | cons d0 ds ih =>
          simp only [List.map, List.mem_cons] at hRmem
          rcases hRmem with hEq | hTail
          · exact ⟨d0, by simp, hEq.symm⟩
          · rcases ih (fun d hd => hdec d (by simp [hd])) hTail with ⟨d, hd, hdeq⟩
            exact ⟨d, by simp [hd], hdeq⟩
    rcases hex with ⟨d, hdmem, hdeq⟩
    subst hdeq
    unfold ShiftBranch at hRstep
    rw [hRstep, dot_addVec_right]
    have hdle := hdec d hdmem
    omega

/-! ## Section 4: Negative Controls (Violating Branch & Unsigned Wraparound) -/

/-- Guard `a > 0 ∧ b > 0` for 2-counter counterexamples. -/
def DualPosGuard (s : Int × Int) : Prop :=
  0 < s.1 ∧ 0 < s.2

/-- 3-branch system where branches 1 & 2 strictly decrease `2*a + b`, but branch 3
    violates `Δ ≤ -1` via `(a + 1, b)`. -/
def BadBranchStep (s s' : Int × Int) : Prop :=
  (s'.1 = s.1 - 2 ∧ s'.2 = s.2 + 1) ∨
  (s'.1 = s.1 + 1 ∧ s'.2 = s.2 - 3) ∨
  (s'.1 = s.1 + 1 ∧ s'.2 = s.2)

/-- **Soundness Counterexample (`single_bad_branch_breaks_termination`)**:
    If even ONE branch fails `Δ Phi ≤ -1`, termination fails — there exists a concrete
    infinite guarded trace `f t = (1 + t, 1)` staying in `a > 0 ∧ b > 0` forever! -/
theorem single_bad_branch_breaks_termination :
    ∃ f : Nat → Int × Int,
      ∀ t : Nat, DualPosGuard (f t) ∧ BadBranchStep (f t) (f (t + 1)) := by
  refine ⟨fun t => (1 + (t : Int), 1), ?_⟩
  intro t
  constructor
  · unfold DualPosGuard
    dsimp only
    omega
  · unfold BadBranchStep
    right
    right
    dsimp only
    omega

/-- **Unsigned Wraparound Counterexample (`unsigned_wrap_breaks_ranking`)**:
    Under 8-bit unsigned arithmetic (`mod 256`), starting at `(a, b) = (1, 1)` with
    `a > 0 ∧ b > 0`, taking `a' = (a - 2) mod 256 = 255` and `b' = (b + 1) mod 256 = 2`
    causes `Phi(a, b) = 2*a + b` to JUMP from `3` to `512` (violating descent!). -/
theorem unsigned_wrap_breaks_ranking :
    let a : Int := 1
    let b : Int := 1
    let a' : Int := (a - 2) % 256
    let b' : Int := (b + 1) % 256
    0 < a ∧ 0 < b ∧ (2 * a + b = 3) ∧ (2 * a' + b' = 512) ∧ (2 * a + b < 2 * a' + b') := by
  decide

/-! ## Section 5: Concrete ZC Dual-Counter & Token-Bucket Certificates -/

/-- Transition relation for ZC `asym_dual`: `(-1, +2)` vs `(+1, -4)`. -/
def AsymDualBranches : List (Int × Int → Int × Int → Prop) :=
  [ fun s s' => s'.1 = s.1 - 1 ∧ s'.2 = s.2 + 2,
    fun s s' => s'.1 = s.1 + 1 ∧ s'.2 = s.2 - 4 ]

/-- **Concrete ZC Dual-Counter Certificate (`zc_dual_counter_3a_b_cert`)**:
    1. Unweighted sum `a + b` INCREASES (`+1 > 0`) on branch 1 `(-1, +2)`, so naïve
       unweighted ranking fails;
    2. Asymmetric weighted potential `Phi(a, b) = 3*a + b` has guard lower bound `L = 4`
       under `a > 0 ∧ b > 0` and decreases by `-1` on BOTH branches, certifying
       termination in at most `3*a0 + b0 - 3` iterations! -/
theorem zc_dual_counter_3a_b_cert :
    (((-1 : Int) + 2) > 0) ∧
    (∀ (k : Nat) (s0 sk : Int × Int),
      GuardedTrace DualPosGuard (MultiBranchStep AsymDualBranches) k s0 sk →
      DualPosGuard sk → (k : Int) ≤ (3 * s0.1 + s0.2) - 4) ∧
    (∀ f : Nat → Int × Int,
      ¬ (∀ t : Nat,
        DualPosGuard (f t) ∧ MultiBranchStep AsymDualBranches (f t) (f (t + 1)))) := by
  have hterm := asymmetric_ranking_terminates_bounded
    DualPosGuard AsymDualBranches (fun s : Int × Int => 3 * s.1 + s.2) 4
    (by
      intro s hs
      unfold DualPosGuard at hs
      omega)
    (by
      intro R hRmem s s' _ hRstep
      simp only [AsymDualBranches, List.mem_cons, List.not_mem_nil, or_false] at hRmem
      rcases hRmem with rfl | rfl
      · rcases hRstep with ⟨h1, h2⟩; omega
      · rcases hRstep with ⟨h1, h2⟩; omega)
  exact ⟨by decide, hterm.1, hterm.2⟩

/-- Guarded step relation for ZC `trade_tokens`:
    if `a ≥ 2` then `(a - 2, b + 1)` else `(a - 1, b + 2)`. -/
def TradeTokensStep (s s' : Int × Int) : Prop :=
  (s.1 ≥ 2 ∧ s'.1 = s.1 - 2 ∧ s'.2 = s.2 + 1) ∨
  (s.1 < 2 ∧ s'.1 = s.1 - 1 ∧ s'.2 = s.2 + 2)

/-- **Concrete ZC Token-Trade Certificate (`zc_trade_tokens_decoupled_bounds`)**:
    Starting from `(a, b) = (n, 0)` with `n ≥ 0` under `while a > 0`, the decoupled pair
    `Phi_sup = 2*a + b` and `Phi_inf = a + 2*b` together with boundary `a ≥ 0` certifies
    BOTH `b ≤ 2 * n` AND `n ≤ 2 * b` on loop exit `a ≤ 0`! -/
theorem zc_trade_tokens_decoupled_bounds (n : Int) (hn : 0 ≤ n)
    (k : Nat) (sk : Int × Int)
    (htr : GuardedTrace (fun s : Int × Int => 0 < s.1) TradeTokensStep k (n, 0) sk)
    (hexit : ¬ (0 < sk.1)) :
    sk.1 = 0 ∧ sk.2 ≤ 2 * n ∧ n ≤ 2 * sk.2 := by
  have hres := decoupled_guarded_trace_inv
    (fun s : Int × Int => 0 < s.1)
    (fun s : Int × Int => 0 ≤ s.1)
    TradeTokensStep
    (fun s : Int × Int => 2 * s.1 + s.2)
    (fun s : Int × Int => s.1 + 2 * s.2)
    (by
      intro s s' hg _ hstep
      rcases hstep with ⟨hge, h1, _⟩ | ⟨hlt, h1, _⟩ <;> omega)
    (by
      intro s s' _ _ hstep
      rcases hstep with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega)
    (by
      intro s s' _ _ hstep
      rcases hstep with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega)
    hn htr
  rcases hres with ⟨hsup, hinf, hge0⟩
  dsimp only at hsup hinf hge0
  omega

/-- 3-variable state `(a, b, c)` for ZC `bucket3`. -/
structure Bucket3 where
  a : Int
  b : Int
  c : Int

/-- Guarded 3-branch transition for ZC `bucket3`. -/
def Bucket3Step (s s' : Bucket3) : Prop :=
  (s.a ≥ 2 ∧ s'.a = s.a - 2 ∧ s'.b = s.b + 1 ∧ s'.c = s.c) ∨
  (s.b ≥ 1 ∧ s'.a = s.a ∧ s'.b = s.b - 1 ∧ s'.c = s.c + 1) ∨
  (s'.a = s.a - 1 ∧ s'.b = s.b ∧ s'.c = s.c + 2)

/-- **3-Variable Conservation Impossibility (`zc_bucket3_no_conserved_linear`)**:
    The 3-branch matrix `[[-2, 1, 0], [0, -1, 1], [-1, 0, 2]]` has non-zero determinant
    (`-3`), so NO non-zero linear combination `wa*a + wb*b + wc*c` is conserved! -/
theorem zc_bucket3_no_conserved_linear (wa wb wc : Int)
    (h1 : -2 * wa + wb = 0)
    (h2 : -wb + wc = 0)
    (h3 : -wa + 2 * wc = 0) :
    wa = 0 ∧ wb = 0 ∧ wc = 0 := by
  omega

/-- **Concrete ZC 3-Variable Token-Bucket Certificate (`zc_bucket3_decoupled_bounds`)**:
    Starting from `(n, 0, 0)` with `n ≥ 0` under `while a > 0 ∧ b ≥ 0`:
      1. `Phi_rank(a, b, c) = 2*a + b` strictly decreases on ALL 3 branches (`-3, -1, -2`),
         proving termination in `≤ 2*n - 1` steps;
      2. Decoupled `Phi_sup = 2*a + b + c` (non-increasing) and `Phi_inf = a + 2*b + 2*c`
         (non-decreasing) with boundary `a ≥ 0 ∧ b ≥ 0` certify `b + c ≤ 2*n ∧ n ≤ 2*(b + c)`
         upon loop exit! -/
theorem zc_bucket3_decoupled_bounds (n : Int) (hn : 0 ≤ n)
    (k : Nat) (sk : Bucket3)
    (htr : GuardedTrace (fun s : Bucket3 => 0 < s.a ∧ 0 ≤ s.b) Bucket3Step k ⟨n, 0, 0⟩ sk)
    (hexit : ¬ (0 < sk.a ∧ 0 ≤ sk.b)) :
    sk.a = 0 ∧ 0 ≤ sk.b ∧ sk.b + sk.c ≤ 2 * n ∧ n ≤ 2 * (sk.b + sk.c) := by
  have hres := decoupled_guarded_trace_inv
    (fun s : Bucket3 => 0 < s.a ∧ 0 ≤ s.b)
    (fun s : Bucket3 => 0 ≤ s.a ∧ 0 ≤ s.b)
    Bucket3Step
    (fun s : Bucket3 => 2 * s.a + s.b + s.c)
    (fun s : Bucket3 => s.a + 2 * s.b + 2 * s.c)
    (by
      intro s s' hg hinv hstep
      rcases hstep with ⟨hge, ha, hb, _⟩ | ⟨hge, ha, hb, _⟩ | ⟨ha, hb, _⟩ <;> omega)
    (by
      intro s s' _ _ hstep
      rcases hstep with ⟨_, ha, hb, hc⟩ | ⟨_, ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> omega)
    (by
      intro s s' _ _ hstep
      rcases hstep with ⟨_, ha, hb, hc⟩ | ⟨_, ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> omega)
    ⟨hn, Int.le_refl 0⟩ htr
  rcases hres with ⟨hsup, hinf, ⟨ha0, hb0⟩⟩
  dsimp only at hsup hinf ha0 hb0
  have ha_eq : sk.a = 0 := by
    by_cases hpos : 0 < sk.a
    · exact False.elim (hexit ⟨hpos, hb0⟩)
    · omega
  omega

/-- Termination certificate for `bucket3` via `Phi_rank(a, b, c) = 2*a + b` (`L = 2`). -/
theorem zc_bucket3_ranking_terminates :
    let Guard : Bucket3 → Prop := fun s => 0 < s.a ∧ 0 ≤ s.b
    let branches : List (Bucket3 → Bucket3 → Prop) :=
      [ fun s s' => s.a ≥ 2 ∧ s'.a = s.a - 2 ∧ s'.b = s.b + 1 ∧ s'.c = s.c,
        fun s s' => s.b ≥ 1 ∧ s'.a = s.a ∧ s'.b = s.b - 1 ∧ s'.c = s.c + 1,
        fun s s' => s'.a = s.a - 1 ∧ s'.b = s.b ∧ s'.c = s.c + 2 ]
    (∀ (k : Nat) (s0 sk : Bucket3),
      GuardedTrace Guard (MultiBranchStep branches) k s0 sk →
      Guard sk → (k : Int) ≤ (2 * s0.a + s0.b) - 2) ∧
    (∀ f : Nat → Bucket3,
      ¬ (∀ t : Nat, Guard (f t) ∧ MultiBranchStep branches (f t) (f (t + 1)))) := by
  dsimp only
  apply asymmetric_ranking_terminates_bounded
    (fun s : Bucket3 => 0 < s.a ∧ 0 ≤ s.b)
    [ fun s s' => s.a ≥ 2 ∧ s'.a = s.a - 2 ∧ s'.b = s.b + 1 ∧ s'.c = s.c,
      fun s s' => s.b ≥ 1 ∧ s'.a = s.a ∧ s'.b = s.b - 1 ∧ s'.c = s.c + 1,
      fun s s' => s'.a = s.a - 1 ∧ s'.b = s.b ∧ s'.c = s.c + 2 ]
    (fun s : Bucket3 => 2 * s.a + s.b) 2
  · intro s ⟨ha, hb⟩; omega
  · intro R hRmem s s' _ hRstep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRmem
    rcases hRmem with rfl | rfl | rfl
    · rcases hRstep with ⟨_, ha, hb, _⟩; omega
    · rcases hRstep with ⟨_, ha, hb, _⟩; omega
    · rcases hRstep with ⟨ha, hb, _⟩; omega

end ZcvidDecoupledBoundsCert

-- 100% Axiom Audit (strictly within {propext, Classical.choice, Quot.sound})
#print axioms ZcvidDecoupledBoundsCert.dot_scaleVec_left
#print axioms ZcvidDecoupledBoundsCert.dot_addVec_left
#print axioms ZcvidDecoupledBoundsCert.dot_addVec_right
#print axioms ZcvidDecoupledBoundsCert.dot_combineGe_ge
#print axioms ZcvidDecoupledBoundsCert.phi_sup_nonincreasing_trace
#print axioms ZcvidDecoupledBoundsCert.phi_inf_nondecreasing_trace
#print axioms ZcvidDecoupledBoundsCert.decoupled_pair_bounds_trace
#print axioms ZcvidDecoupledBoundsCert.decoupled_guarded_exit_bounds
#print axioms ZcvidDecoupledBoundsCert.decoupled_guarded_trace_inv
#print axioms ZcvidDecoupledBoundsCert.decoupled_strict_slack_beats_conserved
#print axioms ZcvidDecoupledBoundsCert.asymmetric_ranking_step_bound
#print axioms ZcvidDecoupledBoundsCert.asymmetric_ranking_terminates_bounded
#print axioms ZcvidDecoupledBoundsCert.asymmetric_ranking_acc
#print axioms ZcvidDecoupledBoundsCert.farkas_weighted_ranking_sound
#print axioms ZcvidDecoupledBoundsCert.single_bad_branch_breaks_termination
#print axioms ZcvidDecoupledBoundsCert.unsigned_wrap_breaks_ranking
#print axioms ZcvidDecoupledBoundsCert.zc_dual_counter_3a_b_cert
#print axioms ZcvidDecoupledBoundsCert.zc_trade_tokens_decoupled_bounds
#print axioms ZcvidDecoupledBoundsCert.zc_bucket3_no_conserved_linear
#print axioms ZcvidDecoupledBoundsCert.zc_bucket3_decoupled_bounds
#print axioms ZcvidDecoupledBoundsCert.zc_bucket3_ranking_terminates
