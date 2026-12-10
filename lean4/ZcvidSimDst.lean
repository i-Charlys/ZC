/-!
# ZcvidSimDst.lean — Wall 3 Deterministic Simulation Engine (DST) Formal Foundations
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formally proves the core determinism, scheduling, and crash-durability invariants
mirroring `csrc/zcvid_sim_dst.h`:

1. **Lexicographic `(deliver_ns, seq_id)` Strict Total Order & Unique Next-Event Determinism**:
   - `keyLt_irrefl`, `keyLt_trans`, `keyLt_asym`, `keyLt_trichotomy`.
   - `keyLe_refl`, `keyLe_trans`, `keyLe_antisymm`, `keyLe_total`.
   - `min_event_unique`: any two minimal events in any finite queue are equal,
     guaranteeing zero platform/heap tie-breaking divergence.
   - `heap_extract_min_determinism`: computable minimum extraction agrees with
     every valid min-heap implementation.

2. **Virtual Clock Monotonicity & Idle-Jump Soundness**:
   - `schedule_preserves_clock_inv`: enqueuing an event with `delay_ns ≥ 0`
     and monotonically increasing `next_seq` preserves the clock and unique-seq invariants.
   - `virtual_clock_monotone` & `virtual_clock_monotone_trace`: virtual clock `now_ns`
     never decreases across arbitrary sequences of `schedule` and `popMin` idle-jump steps.
   - `idle_jump_preserves_clock_inv` & `idle_jump_no_missed_events`: jumping directly
     from `now_ns` to `min.deliver_ns` skips strictly idle time without missing any event.

3. **Pure Seed Determinism & Trace Digest**:
   - `sim_run_deterministic` & `trace_digest_deterministic`: identical seeds yield
     identical final simulation states and identical incremental trace digests.

4. **Sector-Epoch Virtual Disk & Fsync Crash-Durability Invariant**:
   - Models volatile `dirty` write queue vs `durable` sector map, `diskFsync`,
     and adversarial `diskCrash` where every un-fsynced write independently drops,
     commits whole, or tears to an arbitrary corrupted sector value.
   - `fsync_durability_across_crash`: after `diskFsync`, EVERY sector survives any
     subsequent torn-write crash unchanged.
   - `crash_preserves_clean_sectors` & `fsync_then_unfsynced_other_sector_survives`:
     even with pending dirty writes on other sectors, every previously fsynced clean
     sector is 100% immune to torn writes and drops during a crash.
-/

namespace ZcvidSimDst

/-! ## Section 1: Lexicographic `(deliver_ns, seq_id)` Strict Total Order -/

/-- Event priority key matching `ZcSimEvent` `(deliver_ns, seq_id)` in `zcvid_sim_dst.h`. -/
structure EventKey where
  deliver_ns : Nat
  seq_id : Nat
  deriving DecidableEq, Repr

/-- Strict lexicographic ordering on `(deliver_ns, seq_id)`. -/
def keyLt (a b : EventKey) : Prop :=
  a.deliver_ns < b.deliver_ns ∨ (a.deliver_ns = b.deliver_ns ∧ a.seq_id < b.seq_id)

/-- Non-strict lexicographic ordering on `(deliver_ns, seq_id)`. -/
def keyLe (a b : EventKey) : Prop :=
  keyLt a b ∨ a = b

/-- Decidable boolean comparator matching `zc_sim_event_less` in `zcvid_sim_dst.h`. -/
def keyLtBool (a b : EventKey) : Bool :=
  (a.deliver_ns < b.deliver_ns) || (a.deliver_ns == b.deliver_ns && a.seq_id < b.seq_id)

theorem keyLtBool_true_iff (a b : EventKey) :
    keyLtBool a b = true ↔ keyLt a b := by
  unfold keyLtBool keyLt
  cases a with
  | mk da sa =>
    cases b with
    | mk db sb =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem keyLt_irrefl (a : EventKey) : ¬ keyLt a a := by
  unfold keyLt
  omega

theorem keyLt_trans {a b c : EventKey} (hab : keyLt a b) (hbc : keyLt b c) :
    keyLt a c := by
  unfold keyLt at *
  omega

theorem keyLt_asym {a b : EventKey} (hab : keyLt a b) : ¬ keyLt b a := by
  unfold keyLt at *
  omega

theorem keyLt_trichotomy (a b : EventKey) :
    keyLt a b ∨ a = b ∨ keyLt b a := by
  cases a with
  | mk da sa =>
    cases b with
    | mk db sb =>
      by_cases h1 : da < db
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : db < da
        · exact Or.inr (Or.inr (Or.inl h2))
        · have hd : da = db := by omega
          by_cases hs1 : sa < sb
          · exact Or.inl (Or.inr ⟨hd, hs1⟩)
          · by_cases hs2 : sb < sa
            · exact Or.inr (Or.inr (Or.inr ⟨hd.symm, hs2⟩))
            · have hs : sa = sb := by omega
              exact Or.inr (Or.inl (by cases hd; cases hs; rfl))

theorem keyLe_refl (a : EventKey) : keyLe a a :=
  Or.inr rfl

theorem keyLe_trans {a b c : EventKey} (hab : keyLe a b) (hbc : keyLe b c) :
    keyLe a c := by
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · exact Or.inl (keyLt_trans h1 h2)
    · exact Or.inl h1
  · exact hbc

theorem keyLe_antisymm {a b : EventKey} (hab : keyLe a b) (hba : keyLe b a) :
    a = b := by
  rcases hab with h1 | rfl
  · rcases hba with h2 | rfl
    · exact False.elim (keyLt_asym h1 h2)
    · rfl
  · rfl

theorem keyLe_total (a b : EventKey) : keyLe a b ∨ keyLe b a := by
  rcases keyLt_trichotomy a b with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem keyLe_deliver_ns {a b : EventKey} (h : keyLe a b) :
    a.deliver_ns ≤ b.deliver_ns := by
  rcases h with hlt | heq
  · unfold keyLt at hlt
    omega
  · rw [heq]
    exact Nat.le_refl _

/-- Any two events with distinct `seq_id` are strictly ordered. -/
theorem distinct_seq_strict_order (a b : EventKey) (hne : a.seq_id ≠ b.seq_id) :
    keyLt a b ∨ keyLt b a := by
  rcases keyLt_trichotomy a b with h | heq | h
  · exact Or.inl h
  · rw [heq] at hne
    exact False.elim (hne rfl)
  · exact Or.inr h

/-- Unique next-event determinism: any two minimal elements of an event queue `Q`
    under `(deliver_ns, seq_id)` MUST be identical. -/
theorem min_event_unique (Q : List EventKey) (e1 e2 : EventKey)
    (h1_mem : e1 ∈ Q) (h2_mem : e2 ∈ Q)
    (h1_min : ∀ e ∈ Q, keyLe e1 e)
    (h2_min : ∀ e ∈ Q, keyLe e2 e) :
    e1 = e2 := by
  exact keyLe_antisymm (h1_min e2 h2_mem) (h2_min e1 h1_mem)

/-- Computable minimum event selector for a non-empty queue. -/
def minEventAux (cur : EventKey) : List EventKey → EventKey
  | [] => cur
  | x :: xs =>
      if keyLtBool x cur then minEventAux x xs else minEventAux cur xs

theorem minEventAux_mem (cur : EventKey) (xs : List EventKey) :
    minEventAux cur xs = cur ∨ minEventAux cur xs ∈ xs := by
  induction xs generalizing cur with
  | nil =>
      exact Or.inl rfl
  | cons x rest ih =>
      unfold minEventAux
      by_cases hlt : keyLtBool x cur = true
      · simp only [hlt, ↓reduceIte]
        rcases ih x with h | h
        · exact Or.inr (by rw [h]; exact List.Mem.head rest)
        · exact Or.inr (List.Mem.tail x h)
      · simp only [hlt]
        rcases ih cur with h | h
        · exact Or.inl h
        · exact Or.inr (List.Mem.tail x h)

theorem minEventAux_le (cur : EventKey) (xs : List EventKey) :
    keyLe (minEventAux cur xs) cur ∧ ∀ e ∈ xs, keyLe (minEventAux cur xs) e := by
  induction xs generalizing cur with
  | nil =>
      refine ⟨keyLe_refl cur, ?_⟩
      intro e he
      cases he
  | cons x rest ih =>
      unfold minEventAux
      by_cases hlt : keyLtBool x cur = true
      · simp only [hlt, ↓reduceIte]
        have hxcur : keyLt x cur := (keyLtBool_true_iff x cur).mp hlt
        rcases ih x with ⟨hle_x, hle_rest⟩
        refine ⟨keyLe_trans hle_x (Or.inl hxcur), ?_⟩
        intro e he
        cases he with
        | head => exact hle_x
        | tail _ hmem => exact hle_rest e hmem
      · simp only [hlt]
        have hnotlt : ¬ keyLt x cur := fun h => hlt ((keyLtBool_true_iff x cur).mpr h)
        have hcur_le_x : keyLe cur x := by
          rcases keyLe_total cur x with h | h
          · exact h
          · rcases h with hlt' | heq
            · exact False.elim (hnotlt hlt')
            · exact Or.inr heq.symm
        rcases ih cur with ⟨hle_cur, hle_rest⟩
        refine ⟨hle_cur, ?_⟩
        intro e he
        cases he with
        | head => exact keyLe_trans hle_cur hcur_le_x
        | tail _ hmem => exact hle_rest e hmem

/-- Computable min-event extraction agrees identically with ANY valid min-heap implementation. -/
theorem heap_extract_min_determinism (head : EventKey) (tail : List EventKey)
    (heapMin : EventKey)
    (hmem : heapMin ∈ head :: tail)
    (hmin : ∀ e ∈ head :: tail, keyLe heapMin e) :
    heapMin = minEventAux head tail := by
  have hm_mem : minEventAux head tail ∈ head :: tail := by
    rcases minEventAux_mem head tail with h | h
    · rw [h]; exact List.Mem.head tail
    · exact List.Mem.tail head h
  have hm_min : ∀ e ∈ head :: tail, keyLe (minEventAux head tail) e := by
    rcases minEventAux_le head tail with ⟨hhead, htail⟩
    intro e he
    cases he with
    | head => exact hhead
    | tail _ hsub => exact htail e hsub
  exact min_event_unique (head :: tail) heapMin (minEventAux head tail) hmem hm_mem hmin hm_min


/-! ## Section 2: Virtual Clock Monotonicity & Idle-Jump Soundness -/

/-- Remove the first occurrence of `target` from a queue. -/
def removeFirst (target : EventKey) : List EventKey → List EventKey
  | [] => []
  | x :: xs => if x = target then xs else x :: removeFirst target xs

theorem mem_removeFirst_imp_mem {target e : EventKey} {xs : List EventKey}
    (h : e ∈ removeFirst target xs) : e ∈ xs := by
  induction xs with
  | nil =>
      cases h
  | cons x rest ih =>
      unfold removeFirst at h
      by_cases hx : x = target
      · simp only [hx, ↓reduceIte] at h
        exact List.Mem.tail x h
      · simp only [hx, ↓reduceIte] at h
        cases h with
        | head => exact List.Mem.head rest
        | tail _ hsub => exact List.Mem.tail x (ih hsub)

/-- Abstract virtual-clock scheduler state matching `ZcSimWorld` clock + heap. -/
structure SimClockState where
  now_ns : Nat
  next_seq : Nat
  queue : List EventKey
  deriving Repr

/-- Clock well-formedness invariant: every queued event lies at or after `now_ns`
    and carries a `seq_id` strictly below `next_seq`. -/
def ClockInv (st : SimClockState) : Prop :=
  (∀ e ∈ st.queue, st.now_ns ≤ e.deliver_ns) ∧
  (∀ e ∈ st.queue, e.seq_id < st.next_seq)

/-- Enqueue a new event at `now_ns + delay_ns` with fresh monotonic `seq_id`. -/
def scheduleEvent (st : SimClockState) (delay_ns : Nat) : SimClockState :=
  let ev : EventKey := { deliver_ns := st.now_ns + delay_ns, seq_id := st.next_seq }
  { now_ns := st.now_ns, next_seq := st.next_seq + 1, queue := ev :: st.queue }

/-- Pop the unique minimum event and idle-jump `now_ns` directly to `min.deliver_ns`. -/
def popMinStep (st : SimClockState) : SimClockState :=
  match st.queue with
  | [] => st
  | x :: xs =>
      let m := minEventAux x xs
      { now_ns := m.deliver_ns
      , next_seq := st.next_seq
      , queue := removeFirst m (x :: xs) }

theorem schedule_preserves_clock_inv (st : SimClockState) (delay_ns : Nat)
    (hinv : ClockInv st) :
    ClockInv (scheduleEvent st delay_ns) := by
  rcases hinv with ⟨htime, hseq⟩
  constructor
  · intro e he
    cases he with
    | head =>
        change st.now_ns ≤ st.now_ns + delay_ns
        omega
    | tail _ hmem =>
        exact htime e hmem
  · intro e he
    cases he with
    | head =>
        change st.next_seq < st.next_seq + 1
        omega
    | tail _ hmem =>
        have hlt := hseq e hmem
        change e.seq_id < st.next_seq + 1
        omega

/-- Virtual clock monotonicity for a single idle-jump pop step. -/
theorem virtual_clock_monotone (st : SimClockState) (hinv : ClockInv st) :
    st.now_ns ≤ (popMinStep st).now_ns := by
  rcases hinv with ⟨htime, _⟩
  cases hq : st.queue with
  | nil =>
      simp [popMinStep, hq]
  | cons x xs =>
      simp only [popMinStep, hq]
      have hmem : minEventAux x xs ∈ x :: xs := by
        rcases minEventAux_mem x xs with h | h
        · rw [h]; exact List.Mem.head xs
        · exact List.Mem.tail x h
      rw [← hq] at hmem
      exact htime (minEventAux x xs) hmem

/-- Idle-jump pop preserves `ClockInv` (all remaining events lie at or after the new `now_ns`). -/
theorem idle_jump_preserves_clock_inv (st : SimClockState) (hinv : ClockInv st) :
    ClockInv (popMinStep st) := by
  rcases hinv with ⟨htime, hseq⟩
  cases hq : st.queue with
  | nil =>
      simp only [popMinStep, hq]
      exact ⟨htime, hseq⟩
  | cons x xs =>
      simp only [popMinStep, hq]
      rcases minEventAux_le x xs with ⟨hhead, htail⟩
      constructor
      · intro e he
        have hmem_orig : e ∈ x :: xs := mem_removeFirst_imp_mem he
        have hle : keyLe (minEventAux x xs) e := by
          cases hmem_orig with
          | head => exact hhead
          | tail _ hsub => exact htail e hsub
        exact keyLe_deliver_ns hle
      · intro e he
        have hmem_orig : e ∈ x :: xs := mem_removeFirst_imp_mem he
        rw [← hq] at hmem_orig
        exact hseq e hmem_orig

/-- Idle-jump skips strictly idle intervals: no queued event lies strictly before `min.deliver_ns`. -/
theorem idle_jump_no_missed_events (st : SimClockState) (x : EventKey) (xs : List EventKey)
    (hq : st.queue = x :: xs) :
    ∀ e ∈ st.queue, (popMinStep st).now_ns ≤ e.deliver_ns := by
  intro e he
  rw [hq] at he
  simp only [popMinStep, hq]
  rcases minEventAux_le x xs with ⟨hhead, htail⟩
  have hle : keyLe (minEventAux x xs) e := by
    cases he with
    | head => exact hhead
    | tail _ hsub => exact htail e hsub
  exact keyLe_deliver_ns hle

/-- Simulation clock operations: schedule an event or pop/idle-jump the next event. -/
inductive ClockOp where
  | schedule (delay_ns : Nat)
  | popMin

def applyClockOp (st : SimClockState) : ClockOp → SimClockState
  | .schedule d => scheduleEvent st d
  | .popMin => popMinStep st

def runClockOps : SimClockState → List ClockOp → SimClockState
  | st, [] => st
  | st, op :: rest => runClockOps (applyClockOp st op) rest

/-- Inductive virtual clock monotonicity across ANY sequence of schedule and pop operations. -/
theorem virtual_clock_monotone_trace (ops : List ClockOp) (st : SimClockState)
    (hinv : ClockInv st) :
    st.now_ns ≤ (runClockOps st ops).now_ns ∧ ClockInv (runClockOps st ops) := by
  induction ops generalizing st with
  | nil =>
      exact ⟨Nat.le_refl _, hinv⟩
  | cons op rest ih =>
      cases op with
      | schedule d =>
          have hinv' : ClockInv (scheduleEvent st d) := schedule_preserves_clock_inv st d hinv
          rcases ih (scheduleEvent st d) hinv' with ⟨hmono, hinv_end⟩
          exact ⟨hmono, hinv_end⟩
      | popMin =>
          have hstep : st.now_ns ≤ (popMinStep st).now_ns := virtual_clock_monotone st hinv
          have hinv' : ClockInv (popMinStep st) := idle_jump_preserves_clock_inv st hinv
          rcases ih (popMinStep st) hinv' with ⟨hmono, hinv_end⟩
          exact ⟨Nat.le_trans hstep hmono, hinv_end⟩


/-! ## Section 3: Pure Seed Determinism & Trace Digest -/

/-- Run `n` deterministic simulation steps from a seed-initialized state. -/
def simRun {S : Type} (init : Nat → S) (step : S → S) (seed : Nat) : Nat → S
  | 0 => init seed
  | n + 1 => step (simRun init step seed n)

theorem sim_run_deterministic {S : Type} (init : Nat → S) (step : S → S)
    (seed1 seed2 n : Nat) (h : seed1 = seed2) :
    simRun init step seed1 n = simRun init step seed2 n := by
  rw [h]

/-- Incremental trace digest fold (models FNV-1a trace hashing across simulation events). -/
def foldDigest (mix : Nat → Nat → Nat) (initDigest : Nat) : List Nat → Nat
  | [] => initDigest
  | w :: ws => foldDigest mix (mix initDigest w) ws

theorem trace_digest_deterministic (mix : Nat → Nat → Nat) (initDigest : Nat)
    (t1 t2 : List Nat) (h : t1 = t2) :
    foldDigest mix initDigest t1 = foldDigest mix initDigest t2 := by
  rw [h]


/-! ## Section 4: Sector-Epoch Virtual Disk & Fsync Crash-Durability Invariant -/

/-- Pending volatile disk write targeting `sector` with payload `val`. -/
structure DirtyWrite where
  sector : Nat
  val : Nat
  deriving DecidableEq, Repr

/-- TigerBeetle-style virtual disk separating durable sectors from volatile dirty queue. -/
structure DiskState where
  durable : Nat → Nat
  dirty : List DirtyWrite

/-- Point-update of durable sector map at `sec`. -/
def updateSector (m : Nat → Nat) (sec val : Nat) : Nat → Nat :=
  fun s => if s = sec then val else m s

theorem updateSector_eq (m : Nat → Nat) (sec val : Nat) :
    updateSector m sec val sec = val := by
  simp [updateSector]

theorem updateSector_ne (m : Nat → Nat) (sec val s : Nat) (hne : s ≠ sec) :
    updateSector m sec val s = m s := by
  simp [updateSector, hne]

/-- Append a volatile write to the dirty queue (durable sectors untouched until fsync). -/
def diskWrite (d : DiskState) (sec val : Nat) : DiskState :=
  { durable := d.durable, dirty := d.dirty ++ [{ sector := sec, val := val }] }

/-- Fold a list of dirty writes into the durable sector map in order. -/
def applyDirtyWrites (m : Nat → Nat) : List DirtyWrite → (Nat → Nat)
  | [] => m
  | w :: ws => applyDirtyWrites (updateSector m w.sector w.val) ws

/-- `fsync`: flush all volatile dirty writes to durable storage and clear the dirty queue. -/
def diskFsync (d : DiskState) : DiskState :=
  { durable := applyDirtyWrites d.durable d.dirty, dirty := [] }

/-- Adversarial crash outcome per pending dirty write: drop, commit whole, or torn write. -/
inductive CrashOutcome where
  | drop
  | commitWhole
  | tear (tornVal : Nat)
  deriving DecidableEq, Repr

/-- Apply adversarial crash outcomes to pending dirty writes over `durable`. -/
def applyCrash (m : Nat → Nat) : List DirtyWrite → List CrashOutcome → (Nat → Nat)
  | [], _ => m
  | _ :: ws, [] => applyCrash m ws []
  | w :: ws, o :: os =>
      let m' :=
        match o with
        | .drop => m
        | .commitWhole => updateSector m w.sector w.val
        | .tear tv => updateSector m w.sector tv
      applyCrash m' ws os

/-- Crash a node's virtual disk: volatile dirty queue suffers arbitrary drop/commit/tear
    outcomes and is cleared; previously durable sectors without dirty writes are untouched. -/
def diskCrash (d : DiskState) (outcomes : List CrashOutcome) : DiskState :=
  { durable := applyCrash d.durable d.dirty outcomes, dirty := [] }

theorem fsync_clears_dirty (d : DiskState) :
    (diskFsync d).dirty = [] := rfl

/-- Core Fsync Crash-Durability Invariant: after `diskFsync`, EVERY sector in the disk
    survives ANY adversarial torn-write crash completely intact. -/
theorem fsync_durability_across_crash (d : DiskState) (outcomes : List CrashOutcome) :
    (diskCrash (diskFsync d) outcomes).durable = (diskFsync d).durable := by
  rfl

/-- Clean-sector crash isolation: even when `d.dirty` is non-empty and crashes with
    arbitrary torn writes, any sector `s` not targeted by a pending dirty write
    retains its exact durable value! -/
theorem applyCrash_preserves_clean (m : Nat → Nat) (ws : List DirtyWrite)
    (outcomes : List CrashOutcome) (s : Nat)
    (hclean : ∀ w ∈ ws, w.sector ≠ s) :
    applyCrash m ws outcomes s = m s := by
  induction ws generalizing m outcomes with
  | nil =>
      rfl
  | cons w rest ih =>
      have hw : w.sector ≠ s := hclean w (List.Mem.head rest)
      have hrest : ∀ w' ∈ rest, w'.sector ≠ s :=
        fun w' hm => hclean w' (List.Mem.tail w hm)
      cases outcomes with
      | nil =>
          exact ih m [] hrest
      | cons o os =>
          cases o with
          | drop =>
              exact ih m os hrest
          | commitWhole =>
              simp only [applyCrash]
              have hstep := ih (updateSector m w.sector w.val) os hrest
              rw [hstep]
              exact updateSector_ne m w.sector w.val s (Ne.symm hw)
          | tear tv =>
              simp only [applyCrash]
              have hstep := ih (updateSector m w.sector tv) os hrest
              rw [hstep]
              exact updateSector_ne m w.sector tv s (Ne.symm hw)

theorem crash_preserves_clean_sectors (d : DiskState) (outcomes : List CrashOutcome) (s : Nat)
    (hclean : ∀ w ∈ d.dirty, w.sector ≠ s) :
    (diskCrash d outcomes).durable s = d.durable s := by
  exact applyCrash_preserves_clean d.durable d.dirty outcomes s hclean

/-- End-to-end durability theorem: write `(sec, val)` -> `fsync` -> later un-fsynced
    write to a different sector `other ≠ sec` -> adversarial torn-write `crash` ->
    sector `sec` still reads `val`! -/
theorem fsync_then_unfsynced_other_sector_survives
    (d : DiskState) (sec val other otherVal : Nat)
    (hdirty_empty : d.dirty = [])
    (hne : other ≠ sec)
    (outcomes : List CrashOutcome) :
    let d1 := diskFsync (diskWrite d sec val)
    let d2 := diskWrite d1 other otherVal
    (diskCrash d2 outcomes).durable sec = val := by
  dsimp only
  have hclean : ∀ w ∈ (diskWrite (diskFsync (diskWrite d sec val)) other otherVal).dirty,
      w.sector ≠ sec := by
    intro w hw
    simp [diskWrite, diskFsync] at hw
    rw [hw]
    exact hne
  have hpres := crash_preserves_clean_sectors
    (diskWrite (diskFsync (diskWrite d sec val)) other otherVal) outcomes sec hclean
  rw [hpres]
  simp [diskWrite, diskFsync, hdirty_empty, applyDirtyWrites, updateSector]


/-! ## Section 5: Axiom Audit -/

#print axioms keyLt_irrefl
#print axioms keyLt_trans
#print axioms keyLt_trichotomy
#print axioms keyLe_antisymm
#print axioms min_event_unique
#print axioms heap_extract_min_determinism
#print axioms schedule_preserves_clock_inv
#print axioms virtual_clock_monotone
#print axioms idle_jump_preserves_clock_inv
#print axioms idle_jump_no_missed_events
#print axioms virtual_clock_monotone_trace
#print axioms sim_run_deterministic
#print axioms trace_digest_deterministic
#print axioms fsync_durability_across_crash
#print axioms crash_preserves_clean_sectors
#print axioms fsync_then_unfsynced_other_sector_survives

#print axioms keyLtBool_true_iff
#print axioms keyLt_asym
#print axioms keyLe_refl
#print axioms keyLe_trans
#print axioms keyLe_total
#print axioms keyLe_deliver_ns
#print axioms distinct_seq_strict_order
#print axioms minEventAux_mem
#print axioms minEventAux_le
#print axioms mem_removeFirst_imp_mem
#print axioms updateSector_eq
#print axioms updateSector_ne
#print axioms fsync_clears_dirty
#print axioms applyCrash_preserves_clean

end ZcvidSimDst
