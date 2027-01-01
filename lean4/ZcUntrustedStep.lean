/-!
A loop body nobody has proved and C nobody has read are the same thing for a
host: an untrusted step. This module states what the host keeps when it runs
one under a budget, checks the answer, and falls back on its own step.

For every guest, including one that never answers and one that changes its
behaviour at each round: the invariant holds after every round, and the host is
done after at most `meas s` rounds. The guest can only change how fast.

The shape is not new: recovery blocks (Randell 1975), the Simplex architecture
(Sha 2001) and verified monitors with a fallback controller (VeriPhy, PLDI 2018)
rest on the same argument.

Assumed, not proved here:
* isolation: the guest is a value of type `Guest α`, which cannot name the host
  state. Real C needs a sandbox (WebAssembly, a separate process) for this;
* preemption: `runFrom` counts the guest's steps. Real code needs metering or a
  timer that can abandon the guest;
* the guest has no other effect (no I/O, no memory shared with the host);
* `done`, `ok`, `apply` and `fallback` themselves end and do not trap.
-/

namespace ZcUntrustedStep

/-- An arbitrary guest: any private state, any transition, maybe no answer. -/
structure Guest (α : Type) where
  State : Type
  init : State
  step : State → State ⊕ α

variable {α σ : Type}

/-- Run a guest for at most `budget` steps. -/
def runFrom (g : Guest α) : Nat → g.State → Option α
  | 0, _ => none
  | n + 1, t =>
    match g.step t with
    | .inl t' => runFrom g n t'
    | .inr a => some a

/-- What the host trusts: its own check, its own fallback, and their proofs. -/
structure Host (σ α : Type) where
  done : σ → Bool
  ok : σ → α → Bool
  apply : σ → α → σ
  fallback : σ → σ
  inv : σ → Prop
  meas : σ → Nat
  ok_sound : ∀ s a, inv s → done s = false → ok s a = true →
    inv (apply s a) ∧ meas (apply s a) < meas s
  fallback_sound : ∀ s, inv s → done s = false →
    inv (fallback s) ∧ meas (fallback s) < meas s

/-- One round: ask the guest, keep its answer only if the check accepts it. -/
def round (h : Host σ α) (budget : Nat) (g : Guest α) (s : σ) : σ :=
  if h.done s then s
  else match runFrom g budget g.init with
    | some a => if h.ok s a then h.apply s a else h.fallback s
    | none => h.fallback s

/-- `n` rounds against an adversary that picks a new guest each time. -/
def rounds (h : Host σ α) (budget : Nat) : (Nat → σ → Guest α) → Nat → σ → σ
  | _, 0, s => s
  | adv, n + 1, s => rounds h budget (fun k => adv (k + 1)) n (round h budget (adv 0 s) s)

theorem round_done (h : Host σ α) (budget : Nat) (g : Guest α) (s : σ)
    (hd : h.done s = true) : round h budget g s = s := by
  simp [round, hd]

/-- A round that is not a no-op keeps the invariant and lowers the measure. -/
theorem round_step (h : Host σ α) (budget : Nat) (g : Guest α) (s : σ)
    (hi : h.inv s) (hd : h.done s = false) :
    h.inv (round h budget g s) ∧ h.meas (round h budget g s) < h.meas s := by
  unfold round
  simp only [hd, Bool.false_eq_true, ite_false]
  split
  · split
    · rename_i a _ hok
      exact h.ok_sound s a hi hd hok
    · exact h.fallback_sound s hi hd
  · exact h.fallback_sound s hi hd

theorem round_inv (h : Host σ α) (budget : Nat) (g : Guest α) (s : σ) (hi : h.inv s) :
    h.inv (round h budget g s) := by
  cases hd : h.done s with
  | true => rw [round_done h budget g s hd]; exact hi
  | false => exact (round_step h budget g s hi hd).1

/-- Safety: whatever the guest does, the invariant holds after any number of rounds. -/
theorem rounds_inv (h : Host σ α) (budget : Nat) (adv : Nat → σ → Guest α) (n : Nat) (s : σ)
    (hi : h.inv s) : h.inv (rounds h budget adv n s) := by
  induction n generalizing adv s with
  | zero => exact hi
  | succ n ih => exact ih _ _ (round_inv h budget _ s hi)

theorem rounds_done (h : Host σ α) (budget : Nat) (adv : Nat → σ → Guest α) (n : Nat) (s : σ)
    (hd : h.done s = true) : rounds h budget adv n s = s := by
  induction n generalizing adv with
  | zero => rfl
  | succ n ih => simp [rounds, round_done h budget _ s hd, ih]

/-- Progress: whatever the guest does, `meas s` rounds are enough to finish. -/
theorem rounds_finish (h : Host σ α) (budget : Nat) (adv : Nat → σ → Guest α) (n : Nat) (s : σ)
    (hi : h.inv s) (hn : h.meas s ≤ n) : h.done (rounds h budget adv n s) = true := by
  induction n generalizing adv s with
  | zero =>
    cases hd : h.done s with
    | true => exact hd
    | false =>
      have := (h.fallback_sound s hi hd).2
      omega
  | succ n ih =>
    cases hd : h.done s with
    | true => rw [rounds_done h budget adv _ s hd]; exact hd
    | false =>
      have step := round_step h budget (adv 0 s) s hi hd
      exact ih _ _ step.1 (by omega)

theorem host_correct (h : Host σ α) (budget : Nat) (adv : Nat → σ → Guest α) (s : σ)
    (hi : h.inv s) :
    h.inv (rounds h budget adv (h.meas s) s) ∧
      h.done (rounds h budget adv (h.meas s) s) = true :=
  ⟨rounds_inv h budget adv _ s hi, rounds_finish h budget adv _ s hi (Nat.le_refl _)⟩

/-! ## An instance: integer square root with untrusted hints -/

/-- Keep `lo * lo ≤ n < hi * hi` and move one bound to the hint. -/
def narrow (n : Nat) (s : Nat × Nat) (a : Nat) : Nat × Nat :=
  if a * a ≤ n then (a, s.2) else (s.1, a)

def sqrtInv (n : Nat) (s : Nat × Nat) : Prop :=
  s.1 * s.1 ≤ n ∧ n < s.2 * s.2 ∧ s.1 < s.2

theorem narrow_sound (n : Nat) (s : Nat × Nat) (a : Nat) (hi : sqrtInv n s)
    (hl : s.1 < a) (hr : a < s.2) :
    sqrtInv n (narrow n s a) ∧ (narrow n s a).2 - (narrow n s a).1 < s.2 - s.1 := by
  obtain ⟨h1, h2, h3⟩ := hi
  unfold narrow sqrtInv
  split
  · rename_i h
    exact ⟨⟨h, h2, hr⟩, by simp only; omega⟩
  · rename_i h
    exact ⟨⟨h1, by simp only; omega, hl⟩, by simp only; omega⟩

def sqrtHost (n : Nat) : Host (Nat × Nat) Nat where
  done s := decide (s.2 - s.1 ≤ 1)
  ok s a := decide (s.1 < a ∧ a < s.2)
  apply := narrow n
  fallback s := narrow n s (s.1 + 1)
  inv := sqrtInv n
  meas s := s.2 - s.1
  ok_sound s a hi _ hok := by
    have h := of_decide_eq_true hok
    exact narrow_sound n s a hi h.1 h.2
  fallback_sound s hi hd := by
    have h : ¬ s.2 - s.1 ≤ 1 := of_decide_eq_false hd
    exact narrow_sound n s (s.1 + 1) hi (by omega) (by omega)

/-- Any guest, any budget: the host ends on the integer square root of `n`. -/
theorem sqrt_correct (n budget : Nat) (adv : Nat → Nat × Nat → Guest Nat) :
    let r := (rounds (sqrtHost n) budget adv (n + 1) (0, n + 1)).1
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  have start : sqrtInv n (0, n + 1) := by
    refine ⟨by simp, ?_, by simp⟩
    show n < (n + 1) * (n + 1)
    have : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have inv := rounds_inv (sqrtHost n) budget adv (n + 1) (0, n + 1) start
  have fin := rounds_finish (sqrtHost n) budget adv (n + 1) (0, n + 1) start
    (by simp [sqrtHost])
  generalize rounds (sqrtHost n) budget adv (n + 1) (0, n + 1) = s at inv fin ⊢
  obtain ⟨h1, h2, h3⟩ : sqrtInv n s := inv
  have hd : s.2 - s.1 ≤ 1 := of_decide_eq_true fin
  have : s.2 = s.1 + 1 := by omega
  exact ⟨h1, by rw [this] at h2; exact h2⟩

end ZcUntrustedStep

#print axioms ZcUntrustedStep.host_correct
#print axioms ZcUntrustedStep.sqrt_correct
