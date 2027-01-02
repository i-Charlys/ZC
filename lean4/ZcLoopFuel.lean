/-!
A loop over finitely many states can be stopped without ever refusing a correct run.

A loop is a function `step : σ → Option σ`: `some s'` runs one more iteration,
`none` means the condition is false. If the states can be numbered below `N`,
then `N` iterations of fuel are enough: every run that ends, ends within them,
and a run that uses them all never ends. No `decreases` clause is needed.

ZC has no heap, so every loop's state is finite. The bound is only usable when
`N` is small (an index into a static pool, a state machine, a byte).
-/

namespace ZcLoopFuel

variable {σ : Type}

/-- The state after `n` iterations, or `none` if the loop ended before. -/
def iter (step : σ → Option σ) : Nat → σ → Option σ
  | 0, s => some s
  | n + 1, s => (step s).bind (iter step n)

/-- The loop started in `s` ends. -/
def Halts (step : σ → Option σ) (s : σ) : Prop := ∃ n, iter step n s = none

/-- The guarded loop: the final state, or `none` when the fuel runs out. -/
def run (step : σ → Option σ) : Nat → σ → Option σ
  | 0, _ => none
  | fuel + 1, s =>
    match step s with
    | none => some s
    | some s' => run step fuel s'

theorem iter_add (step : σ → Option σ) (a b : Nat) (s : σ) :
    iter step (a + b) s = (iter step a s).bind (iter step b) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this]
    cases h : step s with
    | none => simp [iter, h]
    | some s' => simpa [iter, h] using ih s'

/-- Seeing the same state twice proves the loop never ends. -/
theorem not_halts_of_repeat (step : σ → Option σ) (s t : σ) (i p : Nat)
    (hp : 0 < p) (hi : iter step i s = some t) (hj : iter step (i + p) s = some t) :
    ¬ Halts step s := by
  have hcycle : iter step p t = some t := by
    have := iter_add step i p s
    rw [hj, hi] at this
    simpa using this.symm
  have hmany : ∀ k, iter step (i + k * p) s = some t := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      have : i + (k + 1) * p = (i + k * p) + p := by rw [Nat.succ_mul]; omega
      rw [this, iter_add, ih]
      simpa using hcycle
  intro ⟨n, hn⟩
  have hle : n ≤ i + n * p := by
    have : n * 1 ≤ n * p := Nat.mul_le_mul_left n hp
    omega
  have hafter : iter step (n + (i + n * p - n)) s = none := by
    rw [iter_add, hn]; rfl
  rw [show n + (i + n * p - n) = i + n * p by omega, hmany n] at hafter
  cases hafter

/-- At most `n` distinct numbers are below `n`. -/
theorem length_le_of_nodup : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x (List.mem_cons_self ..)) (Nat.not_lt_zero x)
  | n + 1, l, hl, h => by
    have hsmall : ∀ x ∈ l.erase n, x < n := by
      intro x hx
      have hx' := (List.Nodup.mem_erase_iff hl).mp hx
      have := h x hx'.2
      have := hx'.1
      omega
    have ih := length_le_of_nodup n (l.erase n) (hl.erase n) hsmall
    rw [List.length_erase] at ih
    split at ih <;> omega

/-- A run that is still going after `N` iterations never ends. -/
theorem not_halts_of_long {N : Nat} (step : σ → Option σ) (code : σ → Nat)
    (hbound : ∀ s, code s < N) (hinj : ∀ a b, code a = code b → a = b)
    (s : σ) (hlong : iter step N s ≠ none) : ¬ Halts step s := by
  have hsome : ∀ i, i ≤ N → ∃ t, iter step i s = some t := by
    intro i hi
    cases h : iter step i s with
    | some t => exact ⟨t, rfl⟩
    | none =>
      have : iter step (i + (N - i)) s = none := by rw [iter_add, h]; rfl
      rw [show i + (N - i) = N by omega] at this
      exact absurd this hlong
  intro hhalt
  let key : Nat → Nat := fun i => ((iter step i s).map code).getD 0
  have hdistinct : ((List.range (N + 1)).map key).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j hi hj hij heq
    obtain ⟨a, ha⟩ := hsome i (by have := List.mem_range.mp hi; omega)
    obtain ⟨b, hb⟩ := hsome j (by have := List.mem_range.mp hj; omega)
    have hab : a = b := hinj a b (by simpa [key, ha, hb] using heq)
    subst hab
    refine not_halts_of_repeat step s a i (j - i) (by omega) ha ?_ hhalt
    rw [show i + (j - i) = j by omega]; exact hb
  have hrange : ∀ x ∈ (List.range (N + 1)).map key, x < N := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, ht⟩ := hsome i (by have := List.mem_range.mp hi; omega)
    simpa [key, ht] using hbound t
  have := length_le_of_nodup N _ hdistinct hrange
  simp at this
  omega

theorem run_eq_none_iff (step : σ → Option σ) (fuel : Nat) (s : σ) :
    run step fuel s = none ↔ iter step fuel s ≠ none := by
  induction fuel generalizing s with
  | zero => simp [run, iter]
  | succ n ih =>
    cases h : step s with
    | none => simp [run, iter, h]
    | some s' => simpa [run, iter, h] using ih s'

/-- The guard is exact: it gives up if and only if the loop never ends. -/
theorem run_gives_up_iff_diverges {N : Nat} (step : σ → Option σ) (code : σ → Nat)
    (hbound : ∀ s, code s < N) (hinj : ∀ a b, code a = code b → a = b) (s : σ) :
    run step N s = none ↔ ¬ Halts step s := by
  rw [run_eq_none_iff]
  constructor
  · exact not_halts_of_long step code hbound hinj s
  · intro h hnone
    exact h ⟨N, hnone⟩

#print axioms not_halts_of_repeat
#print axioms run_gives_up_iff_diverges

end ZcLoopFuel
