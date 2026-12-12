/-!
# Structured Zero-Malloc I/O Ring & Batched Vectorized UDP Syscall Cost Formalization

Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms).
Compiles with exit code 0 and 0 warnings; every public theorem is audited via
`#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.

## Contents
1. Fixed-capacity `N`-slot zero-malloc I/O ring (`SlotState`, `IoRing N`, `RingInv`)
2. Legal linear transitions (`stage`, `submitBatch`, `completeOne`, `completeAll`,
   `rollbackOne`, `postRx`, `cancelRx`, `reclaim`, `closeRegion`) and multi-step
   closure `LegalSteps`
3. Core Safety Theorems:
   - `inFlight_count_invariant` (and `inFlight_count_invariant_star`)
   - `no_userspace_write_while_inflight`
   - `structured_region_exit_safe` (and `closeRegion_exit_safe`,
     `reachable_closed_implies_safe`)
4. Core Batched Syscall Cost Theorems:
   - `batch_syscall_reduction_exact` (and `ceilDiv_minimal`)
   - `amortized_syscall_cost_bound` (and `amortized_syscall_cost_strict`)
5. Complete `#print axioms` audit
-/

namespace ZcvidStructuredIoRing

-- ============================================================================
-- SECTION 1: Slot Linear State Machine & Fixed-Capacity Zero-Malloc I/O Ring
-- ============================================================================

/-- Linear ownership state of a single statically allocated I/O buffer slot. -/
inductive SlotState where
  | Idle
  | Staged
  | InFlight
  | Completed
  deriving DecidableEq, Repr

/-- Exact count of `InFlight` slots across indices `0 .. N - 1`. -/
def countInFlight : (N : Nat) → (Fin N → SlotState) → Nat
  | 0, _ => 0
  | n + 1, f =>
      (if f ⟨n, Nat.lt_succ_self n⟩ = .InFlight then 1 else 0) +
      countInFlight n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Exact count of `Staged` slots across indices `0 .. N - 1`. -/
def countStaged : (N : Nat) → (Fin N → SlotState) → Nat
  | 0, _ => 0
  | n + 1, f =>
      (if f ⟨n, Nat.lt_succ_self n⟩ = .Staged then 1 else 0) +
      countStaged n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Point update on a fixed-capacity slot array. -/
def updateSlot {N : Nat} (slots : Fin N → SlotState) (idx : Fin N) (s : SlotState) :
    Fin N → SlotState :=
  fun i => if i = idx then s else slots i

/-- Per-slot batch submission transition: `Staged ↦ InFlight`, all others unchanged. -/
def submitSlot : SlotState → SlotState
  | .Staged => .InFlight
  | s => s

/-- Per-slot batch completion transition: `InFlight ↦ Completed`, all others unchanged. -/
def completeSlot : SlotState → SlotState
  | .InFlight => .Completed
  | s => s

/-- Fixed-capacity zero-malloc I/O ring bound to a lexical region. -/
structure IoRing (N : Nat) where
  slots : Fin N → SlotState
  inFlightCount : Nat
  regionOpen : Bool

/-- Initial open I/O ring with all `N` slots `Idle` and `0` in-flight buffers. -/
def IoRing.init (N : Nat) : IoRing N where
  slots := fun _ => .Idle
  inFlightCount := 0
  regionOpen := true

/-- Core counting invariant linking cached `inFlightCount` to the true slot map. -/
def RingInv {N : Nat} (r : IoRing N) : Prop :=
  r.inFlightCount = countInFlight N r.slots

/-- Userspace write/reclaim guard: slot must be owned by userspace (`Idle` or `Completed`). -/
def UserspaceWritable (s : SlotState) : Prop :=
  s = .Idle ∨ s = .Completed

-- ============================================================================
-- SECTION 2: Counting Lemmas
-- ============================================================================

private theorem countInFlight_all_idle :
    ∀ (N : Nat), countInFlight N (fun _ => .Idle) = 0
  | 0 => rfl
  | n + 1 => by
      simp [countInFlight, countInFlight_all_idle n]

theorem init_ringInv (N : Nat) : RingInv (IoRing.init N) := by
  unfold RingInv IoRing.init
  exact (countInFlight_all_idle N).symm

private theorem countInFlight_update_nonInFlight :
    ∀ {N : Nat} (f : Fin N → SlotState) (idx : Fin N) (s : SlotState),
      f idx ≠ .InFlight →
      s ≠ .InFlight →
      countInFlight N (updateSlot f idx s) = countInFlight N f
  | 0, _, idx, _, _, _ => Fin.elim0 idx
  | n + 1, f, idx, s, hfold, hs => by
      unfold countInFlight
      by_cases htop : idx.val = n
      · have hidx : idx = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext htop
        subst hidx
        have hhead : updateSlot f ⟨n, Nat.lt_succ_self n⟩ s ⟨n, Nat.lt_succ_self n⟩ = s := by
          simp [updateSlot]
        have htail :
            (fun i : Fin n => updateSlot f ⟨n, Nat.lt_succ_self n⟩ s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
          funext i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have hval : i.val = n := congrArg Fin.val heq
            omega
          simp [updateSlot, hne]
        rw [hhead, htail]
        simp [hs, hfold]
      · have hlt : idx.val < n := by omega
        have hne_top : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ idx := by
          intro heq
          have hval : n = idx.val := congrArg Fin.val heq
          omega
        have hhead : updateSlot f idx s ⟨n, Nat.lt_succ_self n⟩ = f ⟨n, Nat.lt_succ_self n⟩ := by
          simp [updateSlot, hne_top]
        let f' : Fin n → SlotState := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let idx' : Fin n := ⟨idx.val, hlt⟩
        have htail_eq :
            (fun i : Fin n => updateSlot f idx s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            updateSlot f' idx' s := by
          funext i
          unfold updateSlot
          by_cases hi : i.val = idx.val
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = idx := Fin.ext hi
            have h2 : i = idx' := Fin.ext hi
            rw [h1, h2]
            simp
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ idx := by
              intro heq
              exact hi (congrArg Fin.val heq)
            have h2 : i ≠ idx' := by
              intro heq
              exact hi (congrArg Fin.val heq)
            simp [h1, h2, f']
        have hfold' : f' idx' ≠ .InFlight := by
          have heq : (⟨idx'.val, Nat.lt_succ_of_lt idx'.isLt⟩ : Fin (n + 1)) = idx := Fin.ext rfl
          simpa [f', heq] using hfold
        rw [hhead, htail_eq]
        rw [countInFlight_update_nonInFlight f' idx' s hfold' hs]

private theorem countInFlight_update_inFlight_to_nonInFlight :
    ∀ {N : Nat} (f : Fin N → SlotState) (idx : Fin N) (s : SlotState),
      f idx = .InFlight →
      s ≠ .InFlight →
      countInFlight N (updateSlot f idx s) + 1 = countInFlight N f
  | 0, _, idx, _, _, _ => Fin.elim0 idx
  | n + 1, f, idx, s, hfold, hs => by
      unfold countInFlight
      by_cases htop : idx.val = n
      · have hidx : idx = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext htop
        subst hidx
        have hhead : updateSlot f ⟨n, Nat.lt_succ_self n⟩ s ⟨n, Nat.lt_succ_self n⟩ = s := by
          simp [updateSlot]
        have htail :
            (fun i : Fin n => updateSlot f ⟨n, Nat.lt_succ_self n⟩ s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
          funext i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have hval : i.val = n := congrArg Fin.val heq
            omega
          simp [updateSlot, hne]
        rw [hhead, htail, hfold]
        simp [hs]
        omega
      · have hlt : idx.val < n := by omega
        have hne_top : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ idx := by
          intro heq
          have hval : n = idx.val := congrArg Fin.val heq
          omega
        have hhead : updateSlot f idx s ⟨n, Nat.lt_succ_self n⟩ = f ⟨n, Nat.lt_succ_self n⟩ := by
          simp [updateSlot, hne_top]
        let f' : Fin n → SlotState := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let idx' : Fin n := ⟨idx.val, hlt⟩
        have htail_eq :
            (fun i : Fin n => updateSlot f idx s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            updateSlot f' idx' s := by
          funext i
          unfold updateSlot
          by_cases hi : i.val = idx.val
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = idx := Fin.ext hi
            have h2 : i = idx' := Fin.ext hi
            rw [h1, h2]
            simp
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ idx := by
              intro heq
              exact hi (congrArg Fin.val heq)
            have h2 : i ≠ idx' := by
              intro heq
              exact hi (congrArg Fin.val heq)
            simp [h1, h2, f']
        have hfold' : f' idx' = .InFlight := by
          have heq : (⟨idx'.val, Nat.lt_succ_of_lt idx'.isLt⟩ : Fin (n + 1)) = idx := Fin.ext rfl
          simpa [f', heq] using hfold
        rw [hhead, htail_eq]
        have ih : countInFlight n (updateSlot f' idx' s) + 1 =
            countInFlight n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
          countInFlight_update_inFlight_to_nonInFlight f' idx' s hfold' hs
        omega

private theorem countInFlight_update_nonInFlight_to_inFlight :
    ∀ {N : Nat} (f : Fin N → SlotState) (idx : Fin N),
      f idx ≠ .InFlight →
      countInFlight N (updateSlot f idx .InFlight) = countInFlight N f + 1
  | 0, _, idx, _ => Fin.elim0 idx
  | n + 1, f, idx, hfold => by
      unfold countInFlight
      by_cases htop : idx.val = n
      · have hidx : idx = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext htop
        subst hidx
        have hhead : updateSlot f ⟨n, Nat.lt_succ_self n⟩ .InFlight ⟨n, Nat.lt_succ_self n⟩ = .InFlight := by
          simp [updateSlot]
        have htail :
            (fun i : Fin n => updateSlot f ⟨n, Nat.lt_succ_self n⟩ .InFlight ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
          funext i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have hval : i.val = n := congrArg Fin.val heq
            omega
          simp [updateSlot, hne]
        rw [hhead, htail]
        simp [hfold]
        omega
      · have hlt : idx.val < n := by omega
        have hne_top : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ idx := by
          intro heq
          have hval : n = idx.val := congrArg Fin.val heq
          omega
        have hhead : updateSlot f idx .InFlight ⟨n, Nat.lt_succ_self n⟩ = f ⟨n, Nat.lt_succ_self n⟩ := by
          simp [updateSlot, hne_top]
        let f' : Fin n → SlotState := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let idx' : Fin n := ⟨idx.val, hlt⟩
        have htail_eq :
            (fun i : Fin n => updateSlot f idx .InFlight ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            updateSlot f' idx' .InFlight := by
          funext i
          unfold updateSlot
          by_cases hi : i.val = idx.val
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = idx := Fin.ext hi
            have h2 : i = idx' := Fin.ext hi
            rw [h1, h2]
            simp
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ idx := by
              intro heq
              exact hi (congrArg Fin.val heq)
            have h2 : i ≠ idx' := by
              intro heq
              exact hi (congrArg Fin.val heq)
            simp [h1, h2, f']
        have hfold' : f' idx' ≠ .InFlight := by
          have heq : (⟨idx'.val, Nat.lt_succ_of_lt idx'.isLt⟩ : Fin (n + 1)) = idx := Fin.ext rfl
          simpa [f', heq] using hfold
        rw [hhead, htail_eq]
        have ih : countInFlight n (updateSlot f' idx' .InFlight) =
            countInFlight n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 1 :=
          countInFlight_update_nonInFlight_to_inFlight f' idx' hfold'
        omega

private theorem countInFlight_submitBatch :
    ∀ (N : Nat) (f : Fin N → SlotState),
      countInFlight N (fun i => submitSlot (f i)) = countInFlight N f + countStaged N f
  | 0, _ => rfl
  | n + 1, f => by
      unfold countInFlight countStaged
      rw [countInFlight_submitBatch n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      cases h : f ⟨n, Nat.lt_succ_self n⟩ <;> simp [h, submitSlot] <;> omega

private theorem countInFlight_completeAll :
    ∀ (N : Nat) (f : Fin N → SlotState),
      countInFlight N (fun i => completeSlot (f i)) = 0
  | 0, _ => rfl
  | n + 1, f => by
      unfold countInFlight
      rw [countInFlight_completeAll n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      cases h : f ⟨n, Nat.lt_succ_self n⟩ <;> simp [h, completeSlot]

private theorem countInFlight_zero_implies_none :
    ∀ {N : Nat} (f : Fin N → SlotState),
      countInFlight N f = 0 →
      ∀ i : Fin N, f i ≠ .InFlight
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, hzero, i => by
      unfold countInFlight at hzero
      have hhead0 : (if f ⟨n, Nat.lt_succ_self n⟩ = .InFlight then 1 else 0) = 0 := by omega
      have htail0 : countInFlight n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by omega
      by_cases htop : i.val = n
      · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext htop
        subst hi
        intro hcontra
        simp [hcontra] at hhead0
      · have hlt : i.val < n := by omega
        have hrec :=
          countInFlight_zero_implies_none
            (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            htail0
            ⟨i.val, hlt⟩
        have hi : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = i := Fin.ext rfl
        simpa [hi] using hrec

-- ============================================================================
-- SECTION 3: Legal Ring Transitions & Core Safety Theorems (1–3)
-- ============================================================================

/-- Legal single-step transitions of the structured zero-malloc I/O ring. -/
inductive LegalStep {N : Nat} : IoRing N → IoRing N → Prop where
  /-- Userspace writes payload into an `Idle` or `Completed` slot and marks it `Staged`. -/
  | stage (r : IoRing N) (i : Fin N)
      (hopen : r.regionOpen = true)
      (hguard : UserspaceWritable (r.slots i)) :
      LegalStep r
        { slots := updateSlot r.slots i .Staged
          inFlightCount := r.inFlightCount
          regionOpen := r.regionOpen }
  /-- Batched syscall hands all `Staged` slots to the kernel (`Staged ↦ InFlight`). -/
  | submitBatch (r : IoRing N)
      (hopen : r.regionOpen = true) :
      LegalStep r
        { slots := fun i => submitSlot (r.slots i)
          inFlightCount := r.inFlightCount + countStaged N r.slots
          regionOpen := r.regionOpen }
  /-- Kernel completes a single `InFlight` slot (`InFlight ↦ Completed`). -/
  | completeOne (r : IoRing N) (i : Fin N)
      (hopen : r.regionOpen = true)
      (hfl : r.slots i = .InFlight) :
      LegalStep r
        { slots := updateSlot r.slots i .Completed
          inFlightCount := r.inFlightCount - 1
          regionOpen := r.regionOpen }
  /-- Synchronous batch completion drains all `InFlight` slots (`InFlight ↦ Completed`). -/
  | completeAll (r : IoRing N)
      (hopen : r.regionOpen = true) :
      LegalStep r
        { slots := fun i => completeSlot (r.slots i)
          inFlightCount := 0
          regionOpen := r.regionOpen }
  /-- Partial TX syscall failure rolls an unsent `InFlight` slot back to `Staged`. -/
  | rollbackOne (r : IoRing N) (i : Fin N)
      (hopen : r.regionOpen = true)
      (hfl : r.slots i = .InFlight) :
      LegalStep r
        { slots := updateSlot r.slots i .Staged
          inFlightCount := r.inFlightCount - 1
          regionOpen := r.regionOpen }
  /-- RX batch submission hands a userspace-owned (`Idle` or `Completed`) slot to the kernel. -/
  | postRx (r : IoRing N) (i : Fin N)
      (hopen : r.regionOpen = true)
      (hguard : UserspaceWritable (r.slots i)) :
      LegalStep r
        { slots := updateSlot r.slots i .InFlight
          inFlightCount := r.inFlightCount + 1
          regionOpen := r.regionOpen }
  /-- Unused RX `InFlight` slot returns cleanly to `Idle` after `recvmmsg`. -/
  | cancelRx (r : IoRing N) (i : Fin N)
      (hopen : r.regionOpen = true)
      (hfl : r.slots i = .InFlight) :
      LegalStep r
        { slots := updateSlot r.slots i .Idle
          inFlightCount := r.inFlightCount - 1
          regionOpen := r.regionOpen }
  /-- Userspace reclaims an `Idle` or `Completed` slot back to `Idle`. -/
  | reclaim (r : IoRing N) (i : Fin N)
      (hopen : r.regionOpen = true)
      (hguard : UserspaceWritable (r.slots i)) :
      LegalStep r
        { slots := updateSlot r.slots i .Idle
          inFlightCount := r.inFlightCount
          regionOpen := r.regionOpen }
  /-- Structured lexical region close: statically requires `inFlightCount = 0`. -/
  | closeRegion (r : IoRing N)
      (hopen : r.regionOpen = true)
      (hzero : r.inFlightCount = 0) :
      LegalStep r
        { slots := r.slots
          inFlightCount := r.inFlightCount
          regionOpen := false }

/-- Reflexive-transitive closure of `LegalStep`. -/
inductive LegalSteps {N : Nat} : IoRing N → IoRing N → Prop where
  | refl (r : IoRing N) : LegalSteps r r
  | step {r₁ r₂ r₃ : IoRing N} : LegalStep r₁ r₂ → LegalSteps r₂ r₃ → LegalSteps r₁ r₃

/-- **Theorem 2 (`no_userspace_write_while_inflight`):**
    Any write/reclaim guard requiring `slots i = Idle ∨ slots i = Completed` is
    statically disjoint from `slots i = InFlight` (zero kernel/userspace data race). -/
theorem no_userspace_write_while_inflight {N : Nat} (r : IoRing N) (i : Fin N)
    (hguard : r.slots i = .Idle ∨ r.slots i = .Completed) :
    r.slots i ≠ .InFlight := by
  cases hguard with
  | inl hidle =>
      rw [hidle]
      decide
  | inr hcomp =>
      rw [hcomp]
      decide

/-- **Theorem 1 (`inFlight_count_invariant`):**
    Every legal transition (`stage`, `submitBatch`, `completeOne`, `completeAll`,
    `reclaim`, `closeRegion`) preserves `inFlightCount = countInFlight slots`. -/
theorem inFlight_count_invariant {N : Nat} {r r' : IoRing N}
    (hinv : RingInv r) (hstep : LegalStep r r') :
    RingInv r' := by
  unfold RingInv at hinv ⊢
  cases hstep with
  | stage i _hopen hguard =>
      have hnotfl : r.slots i ≠ .InFlight :=
        no_userspace_write_while_inflight r i hguard
      have hst : SlotState.Staged ≠ .InFlight := by decide
      rw [countInFlight_update_nonInFlight r.slots i .Staged hnotfl hst]
      exact hinv
  | submitBatch _hopen =>
      rw [countInFlight_submitBatch N r.slots, hinv]
  | completeOne i _hopen hfl =>
      have hcomp : SlotState.Completed ≠ .InFlight := by decide
      have hdec := countInFlight_update_inFlight_to_nonInFlight r.slots i .Completed hfl hcomp
      dsimp only
      omega
  | completeAll _hopen =>
      rw [countInFlight_completeAll N r.slots]
  | rollbackOne i _hopen hfl =>
      have hst : SlotState.Staged ≠ .InFlight := by decide
      have hdec := countInFlight_update_inFlight_to_nonInFlight r.slots i .Staged hfl hst
      dsimp only
      omega
  | postRx i _hopen hguard =>
      have hnotfl : r.slots i ≠ .InFlight :=
        no_userspace_write_while_inflight r i hguard
      rw [countInFlight_update_nonInFlight_to_inFlight r.slots i hnotfl, hinv]
  | cancelRx i _hopen hfl =>
      have hidle : SlotState.Idle ≠ .InFlight := by decide
      have hdec := countInFlight_update_inFlight_to_nonInFlight r.slots i .Idle hfl hidle
      dsimp only
      omega
  | reclaim i _hopen hguard =>
      have hnotfl : r.slots i ≠ .InFlight :=
        no_userspace_write_while_inflight r i hguard
      have hidle : SlotState.Idle ≠ .InFlight := by decide
      rw [countInFlight_update_nonInFlight r.slots i .Idle hnotfl hidle]
      exact hinv
  | closeRegion _hopen _hzero =>
      exact hinv

/-- Multi-step preservation of `RingInv` along any reachable execution from `r`. -/
theorem inFlight_count_invariant_star {N : Nat} {r r' : IoRing N}
    (hinv : RingInv r) (hsteps : LegalSteps r r') :
    RingInv r' := by
  induction hsteps with
  | refl _ => exact hinv
  | step hstep _ ih => exact ih (inFlight_count_invariant hinv hstep)

/-- **Theorem 3 (`structured_region_exit_safe`):**
    Closing an `io_region` requires `inFlightCount = 0`, which under `RingInv`
    implies `∀ i, slots i ≠ InFlight` (zero kernel use-after-free on stack-allocated
    buffers without heap `Box`/`Pin`). -/
theorem structured_region_exit_safe {N : Nat} (r : IoRing N)
    (hinv : RingInv r) (hzero : r.inFlightCount = 0) :
    ∀ i : Fin N, r.slots i ≠ .InFlight := by
  unfold RingInv at hinv
  have hcnt : countInFlight N r.slots = 0 := by omega
  exact countInFlight_zero_implies_none r.slots hcnt

/-- End-to-end corollary: any state reached from `IoRing.init N` that legally closes
    its region leaves zero slots `InFlight`. -/
theorem closeRegion_exit_safe {N : Nat} {r : IoRing N}
    (hreach : LegalSteps (IoRing.init N) r)
    (hzero : r.inFlightCount = 0) :
    ∀ i : Fin N, r.slots i ≠ .InFlight :=
  structured_region_exit_safe r
    (inFlight_count_invariant_star (init_ringInv N) hreach)
    hzero

private theorem closed_implies_zero_step {N : Nat} {r r' : IoRing N}
    (hstep : LegalStep r r') :
    r'.regionOpen = false → r'.inFlightCount = 0 := by
  intro hclosed
  cases hstep with
  | stage _ hopen _ => dsimp only at hclosed; rw [hopen] at hclosed; cases hclosed
  | submitBatch hopen => dsimp only at hclosed; rw [hopen] at hclosed; cases hclosed
  | completeOne _ hopen _ => dsimp only at hclosed; rw [hopen] at hclosed; cases hclosed
  | completeAll _hopen => rfl
  | rollbackOne _ hopen _ => dsimp only at hclosed; rw [hopen] at hclosed; cases hclosed
  | postRx _ hopen _ => dsimp only at hclosed; rw [hopen] at hclosed; cases hclosed
  | cancelRx _ hopen _ => dsimp only at hclosed; rw [hopen] at hclosed; cases hclosed
  | reclaim _ hopen _ => dsimp only at hclosed; rw [hopen] at hclosed; cases hclosed
  | closeRegion _hopen hzero => exact hzero

private theorem closed_implies_zero_star {N : Nat} {r r' : IoRing N}
    (hprev : r.regionOpen = false → r.inFlightCount = 0)
    (hsteps : LegalSteps r r') :
    r'.regionOpen = false → r'.inFlightCount = 0 := by
  induction hsteps with
  | refl _ => exact hprev
  | step hstep _ ih => exact ih (closed_implies_zero_step hstep)

/-- Strong end-to-end reachability safety: ANY reachable state whose lexical region
    is closed (`regionOpen = false`) automatically has `inFlightCount = 0` and zero
    `InFlight` slots (without assuming `inFlightCount = 0` externally). -/
theorem reachable_closed_implies_safe {N : Nat} {r : IoRing N}
    (hreach : LegalSteps (IoRing.init N) r)
    (hclosed : r.regionOpen = false) :
    r.inFlightCount = 0 ∧ ∀ i : Fin N, r.slots i ≠ .InFlight := by
  have hinit_closed : (IoRing.init N).regionOpen = false → (IoRing.init N).inFlightCount = 0 := by
    intro h; cases h
  have hzero : r.inFlightCount = 0 := closed_implies_zero_star hinit_closed hreach hclosed
  exact ⟨hzero, closeRegion_exit_safe hreach hzero⟩

/-- Once a structured I/O region is closed (`regionOpen = false`), no further legal
    transition can touch or submit its buffers. -/
theorem closed_region_terminal {N : Nat} (r : IoRing N) (hclosed : r.regionOpen = false) :
    ∀ r' : IoRing N, ¬ LegalStep r r' := by
  intro r' hstep
  cases hstep with
  | stage _ hopen _ => rw [hclosed] at hopen; cases hopen
  | submitBatch hopen => rw [hclosed] at hopen; cases hopen
  | completeOne _ hopen _ => rw [hclosed] at hopen; cases hopen
  | completeAll hopen => rw [hclosed] at hopen; cases hopen
  | rollbackOne _ hopen _ => rw [hclosed] at hopen; cases hopen
  | postRx _ hopen _ => rw [hclosed] at hopen; cases hopen
  | cancelRx _ hopen _ => rw [hclosed] at hopen; cases hopen
  | reclaim _ hopen _ => rw [hclosed] at hopen; cases hopen
  | closeRegion hopen _ => rw [hclosed] at hopen; cases hopen

-- ============================================================================
-- SECTION 4: Batched Syscall Reduction & Amortized Cost Theorems (4–5)
-- ============================================================================

/-- Ceiling division `(total + B - 1) / B`: exact number of batches of capacity `B`
    needed to send `total` packets. -/
def ceilDiv (total B : Nat) : Nat :=
  (total + B - 1) / B

/-- Unbatched total cost: 1 syscall plus 1 packet copy/compute per packet. -/
def unbatchedCost (total cSys cPkt : Nat) : Nat :=
  total * (cSys + cPkt)

/-- Batched total cost: `ceilDiv total B` syscalls plus `total` packet copies/computes. -/
def batchedCost (total B cSys cPkt : Nat) : Nat :=
  ceilDiv total B * cSys + total * cPkt

/-- `ceilDiv total B` batches of size `B` cover all `total` packets. -/
theorem ceilDiv_mul_ge (total B : Nat) (hB : 1 ≤ B) :
    total ≤ ceilDiv total B * B := by
  unfold ceilDiv
  have hpos : 0 < B := by omega
  have hdiv := Nat.div_add_mod (total + B - 1) B
  have hmod := Nat.mod_lt (total + B - 1) hpos
  have hcomm : B * ((total + B - 1) / B) = ((total + B - 1) / B) * B := Nat.mul_comm _ _
  omega

/-- `ceilDiv total B` is the *exact* minimal batch count covering `total` packets. -/
theorem ceilDiv_minimal (total B k : Nat) (hB : 1 ≤ B) (hcov : total ≤ k * B) :
    ceilDiv total B ≤ k := by
  unfold ceilDiv
  have hpos : 0 < B := by omega
  have hlt : total + B - 1 < (k + 1) * B := by
    have hmul : (k + 1) * B = k * B + B := Nat.succ_mul k B
    omega
  have hdiv_lt : (total + B - 1) / B < k + 1 :=
    (Nat.div_lt_iff_lt_mul hpos).2 hlt
  omega

/-- Batching never increases the syscall count (`ceilDiv total B ≤ total` for `B ≥ 1`). -/
theorem ceilDiv_le_total (total B : Nat) (hB : 1 ≤ B) :
    ceilDiv total B ≤ total := by
  apply ceilDiv_minimal total B total hB
  have h1 : total * 1 ≤ total * B := Nat.mul_le_mul_left total hB
  omega

/-- Strict syscall reduction whenever `B ≥ 2` and `total ≥ 2`. -/
theorem ceilDiv_strict_lt (total B : Nat) (hB : 2 ≤ B) (htot : 2 ≤ total) :
    ceilDiv total B < total := by
  unfold ceilDiv
  have hpos : 0 < B := by omega
  have hBsplit : B = 2 + (B - 2) := by omega
  have hTsplit : total = 2 + (total - 2) := by omega
  have hmul_eq : total * B = total * 2 + 2 * (B - 2) + (total - 2) * (B - 2) := by
    calc
      total * B = total * (2 + (B - 2)) := by rw [← hBsplit]
      _ = total * 2 + total * (B - 2) := Nat.mul_add total 2 (B - 2)
      _ = total * 2 + (2 + (total - 2)) * (B - 2) := by rw [← hTsplit]
      _ = total * 2 + (2 * (B - 2) + (total - 2) * (B - 2)) := by
            rw [Nat.add_mul 2 (total - 2) (B - 2)]
      _ = total * 2 + 2 * (B - 2) + (total - 2) * (B - 2) := by omega
  have hlt : total + B - 1 < total * B := by omega
  exact (Nat.div_lt_iff_lt_mul hpos).2 hlt

/-- **Theorem 4 (`batch_syscall_reduction_exact`):**
    Sending `total` packets in batches of `B ≥ 1` takes exactly `ceilDiv total B` syscalls,
    covers `total` (`ceilDiv total B * B ≥ total`), never exceeds `total`, and achieves
    strict syscall reduction (`ceilDiv total B < total`) whenever `B ≥ 2` and `total ≥ 2`. -/
theorem batch_syscall_reduction_exact (total B : Nat) (hB : 1 ≤ B) :
    total ≤ ceilDiv total B * B ∧
    ceilDiv total B ≤ total ∧
    (2 ≤ B → 2 ≤ total → ceilDiv total B < total) :=
  ⟨ceilDiv_mul_ge total B hB,
   ceilDiv_le_total total B hB,
   fun hB2 htot2 => ceilDiv_strict_lt total B hB2 htot2⟩

/-- **Theorem 5 (`amortized_syscall_cost_bound`):**
    With per-syscall overhead `cSys` and per-packet work `cPkt`, batched cost is bounded by
    unbatched cost with exact savings `(total - ceilDiv total B) * cSys`. -/
theorem amortized_syscall_cost_bound (total B cSys cPkt : Nat) (hB : 1 ≤ B) :
    batchedCost total B cSys cPkt ≤ unbatchedCost total cSys cPkt ∧
    batchedCost total B cSys cPkt + (total - ceilDiv total B) * cSys =
      unbatchedCost total cSys cPkt := by
  unfold batchedCost unbatchedCost
  have hle : ceilDiv total B ≤ total := ceilDiv_le_total total B hB
  have hadd : ceilDiv total B + (total - ceilDiv total B) = total := Nat.add_sub_of_le hle
  have hdist :
      ceilDiv total B * cSys + (total - ceilDiv total B) * cSys = total * cSys := by
    calc
      ceilDiv total B * cSys + (total - ceilDiv total B) * cSys
          = (ceilDiv total B + (total - ceilDiv total B)) * cSys :=
            (Nat.add_mul (ceilDiv total B) (total - ceilDiv total B) cSys).symm
      _ = total * cSys := by rw [hadd]
  have hunbatch : total * (cSys + cPkt) = total * cSys + total * cPkt :=
    Nat.mul_add total cSys cPkt
  constructor
  · omega
  · omega

/-- Strict amortized cost reduction when `B ≥ 2`, `total ≥ 2`, and `cSys ≥ 1`. -/
theorem amortized_syscall_cost_strict (total B cSys cPkt : Nat)
    (hB : 2 ≤ B) (htot : 2 ≤ total) (hsys : 1 ≤ cSys) :
    batchedCost total B cSys cPkt < unbatchedCost total cSys cPkt := by
  have hbound := (amortized_syscall_cost_bound total B cSys cPkt (by omega)).2
  have hlt := ceilDiv_strict_lt total B hB htot
  have hpos_diff : 1 ≤ total - ceilDiv total B := by omega
  have hpos_sav : 1 ≤ (total - ceilDiv total B) * cSys := by
    have hmul := Nat.mul_le_mul hpos_diff hsys
    omega
  omega

-- ============================================================================
-- SECTION 5: Concrete `by decide` Witnesses (Zero `native_decide`)
-- ============================================================================

theorem witness_batch_64 : ceilDiv 64 64 = 1 := by decide
theorem witness_batch_65 : ceilDiv 65 64 = 2 := by decide
theorem witness_batch_0 : ceilDiv 0 64 = 0 := by decide
theorem witness_bench_12800_64 : ceilDiv 12800 64 = 200 := by decide
theorem witness_bench_12800_32 : ceilDiv 12800 32 = 400 := by decide

-- ============================================================================
-- SECTION 6: Complete `#print axioms` Audit
-- ============================================================================

#print axioms init_ringInv
#print axioms no_userspace_write_while_inflight
#print axioms inFlight_count_invariant
#print axioms inFlight_count_invariant_star
#print axioms structured_region_exit_safe
#print axioms closeRegion_exit_safe
#print axioms reachable_closed_implies_safe
#print axioms closed_region_terminal
#print axioms ceilDiv_mul_ge
#print axioms ceilDiv_minimal
#print axioms ceilDiv_le_total
#print axioms ceilDiv_strict_lt
#print axioms batch_syscall_reduction_exact
#print axioms amortized_syscall_cost_bound
#print axioms amortized_syscall_cost_strict
#print axioms witness_batch_64
#print axioms witness_batch_65
#print axioms witness_batch_0
#print axioms witness_bench_12800_64
#print axioms witness_bench_12800_32

end ZcvidStructuredIoRing
