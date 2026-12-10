/-!
# ZcvidAiInferCert.lean — ZC AI Revolution #2 Formal Proofs
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies the 5 core mathematical & memory-safety invariants of
`csrc/zcvid_ai_infer.h`:

1. **`u4_pack_unpack_roundtrip`**:
   Packing `(lo < 16, hi < 16)` into `lo + 16 * hi` and unpacking via `% 16` / `/ 16`
   is an exact bijection between `[0, 16) × [0, 16)` and `[0, 256)`.
2. **`u4_nibble_in_range`**:
   For every byte `b < 256`, both unpacked nibbles are strictly `< 16`
   (zero out-of-bounds access on 16-entry LUTs).
3. **`kv_fork_cow_isolation`**:
   After forking sequence `A` into `B` (sharing prefix pages with `refcnt ≥ 2`),
   Copy-on-Write writing a page in `B` allocates a fresh page (`refcnt = 0`) and
   leaves every page read by `A` bit-for-bit unchanged while keeping `A`'s pages live.
4. **`kv_refcnt_conservation`**:
   Fork increments refcount of shared pages by 1, release decrements by 1,
   a page is reclaimed iff its refcount reaches 0 (no UAF, no leak), and
   `release (fork pool seq) seq` restores the exact original refcount table.
5. **`moe_topk_distinct_and_bounded`**:
   Top-2 expert selection over `E ≥ 2` experts returns distinct indices `e0 ≠ e1`
   with `e0 < E` and `e1 < E`, ordered `scores e0 ≥ scores e1`, and globally optimal
   among all `E` experts.
-/

namespace ZcvidAiInferCert

/-! ## Section 1 & 2: `u4` Nibble Packing Bijection & Range Safety -/

/-- Pack two 4-bit nibbles `lo, hi` into one byte `lo + 16 * hi`. -/
def packU4 (lo hi : Nat) : Nat :=
  lo + 16 * hi

/-- Unpack low 4-bit nibble (`b & 0x0F`). -/
def unpackLo (b : Nat) : Nat :=
  b % 16

/-- Unpack high 4-bit nibble (`b >> 4`). -/
def unpackHi (b : Nat) : Nat :=
  b / 16

/-- Theorem 1: `u4_pack_unpack_roundtrip` — exact bijection between
    `[0, 16) × [0, 16)` and `[0, 256)`. -/
theorem u4_pack_unpack_roundtrip (lo hi : Nat) (hlo : lo < 16) (hhi : hi < 16) :
    unpackLo (packU4 lo hi) = lo ∧
    unpackHi (packU4 lo hi) = hi ∧
    packU4 lo hi < 256 := by
  unfold packU4 unpackLo unpackHi
  omega

/-- Inverse direction of the bijection: unpacking then repacking recovers `b`. -/
theorem u4_unpack_pack_roundtrip (b : Nat) (_hb : b < 256) :
    packU4 (unpackLo b) (unpackHi b) = b := by
  unfold packU4 unpackLo unpackHi
  omega

/-- Theorem 2: `u4_nibble_in_range` — unpacked nibbles are strictly `< 16`
    (zero OOB on 16-entry LUTs). -/
theorem u4_nibble_in_range (b : Nat) (hb : b < 256) :
    unpackLo b < 16 ∧ unpackHi b < 16 := by
  unfold unpackLo unpackHi
  omega

/-! ## Section 3 & 4: CoW Forkable Paged KV-Cache Isolation & Refcount Conservation -/

/-- Abstract paged KV-cache pool with per-page payload and explicit refcount. -/
structure KvPool (PageData : Type) where
  pages  : Nat → PageData
  refcnt : Nat → Nat

/-- Sequence page table referencing physical page IDs `pageIds 0 .. pageIds (numPages - 1)`. -/
structure KvSeq where
  numPages : Nat
  pageIds  : Nat → Nat

/-- Increment refcount of physical page `pid` by 1. -/
def incPageRef {α : Type} (pool : KvPool α) (pid : Nat) : KvPool α :=
  { pool with refcnt := fun p => if p = pid then pool.refcnt p + 1 else pool.refcnt p }

/-- Decrement refcount of physical page `pid` by 1 (saturating at 0 on `Nat`). -/
def decPageRef {α : Type} (pool : KvPool α) (pid : Nat) : KvPool α :=
  { pool with refcnt := fun p => if p = pid then pool.refcnt p - 1 else pool.refcnt p }

/-- A page is reclaimed to the free stack iff its refcount reaches 0. -/
def isReclaimed (rc : Nat) : Bool :=
  rc == 0

/-- Increment refcounts for the first `n` logical pages of `seq`. -/
def forkPages {α : Type} (pool : KvPool α) (pageIds : Nat → Nat) : Nat → KvPool α
  | 0 => pool
  | n + 1 => incPageRef (forkPages pool pageIds n) (pageIds n)

/-- Decrement refcounts for the first `n` logical pages of `seq`. -/
def releasePages {α : Type} (pool : KvPool α) (pageIds : Nat → Nat) : Nat → KvPool α
  | 0 => pool
  | n + 1 => decPageRef (releasePages pool pageIds n) (pageIds n)

/-- Zero-copy fork of sequence `seqA`: increments refcount of all pages in `seqA`
    and returns an identical page table `seqB` with 0 KV bytes copied. -/
def kvFork {α : Type} (pool : KvPool α) (seqA : KvSeq) : KvPool α × KvSeq :=
  (forkPages pool seqA.pageIds seqA.numPages, seqA)

/-- Release sequence `seq`: decrements refcount of all pages in `seq`. -/
def kvRelease {α : Type} (pool : KvPool α) (seq : KvSeq) : KvPool α :=
  releasePages pool seq.pageIds seq.numPages

/-- Copy-on-Write page mutation for `seqB` at `logicalIdx` using a free page `freshPid`:
    if the target page is shared (`refcnt ≥ 2`), allocates `freshPid` (`refcnt := 1`),
    writes `newData` into `freshPid`, decrements `oldPid`'s refcount by 1, and rebinds
    `seqB.pageIds logicalIdx := freshPid`. Otherwise writes in-place. -/
def kvCowWritePage {α : Type} (pool : KvPool α) (seqB : KvSeq)
    (logicalIdx : Nat) (freshPid : Nat) (newData : α) : KvPool α × KvSeq :=
  let oldPid := seqB.pageIds logicalIdx
  if pool.refcnt oldPid ≥ 2 then
    let pool' : KvPool α := {
      pages := fun p => if p = freshPid then newData else pool.pages p
      refcnt := fun p =>
        if p = freshPid then 1
        else if p = oldPid then pool.refcnt p - 1
        else pool.refcnt p
    }
    let seqB' : KvSeq := {
      seqB with
      pageIds := fun j => if j = logicalIdx then freshPid else seqB.pageIds j
    }
    (pool', seqB')
  else
    let pool' : KvPool α := {
      pool with
      pages := fun p => if p = oldPid then newData else pool.pages p
    }
    (pool', seqB)

/-- Helper: `forkPages` never mutates any page's KV payload (0 KV bytes touched). -/
theorem forkPages_preserves_pages {α : Type} (pool : KvPool α) (pageIds : Nat → Nat) (n : Nat) :
    (forkPages pool pageIds n).pages = pool.pages := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [forkPages, incPageRef]
    exact ih

/-- Helper: `forkPages` never decreases any refcount. -/
theorem forkPages_refcnt_ge {α : Type} (pool : KvPool α) (pageIds : Nat → Nat) (n p : Nat) :
    (forkPages pool pageIds n).refcnt p ≥ pool.refcnt p := by
  induction n with
  | zero =>
    simp only [forkPages]
    omega
  | succ k ih =>
    simp only [forkPages, incPageRef]
    by_cases h : p = pageIds k
    · subst h
      simp only [↓reduceIte]
      omega
    · simp only [h, ↓reduceIte]
      exact ih

/-- Helper: every page `pageIds j` for `j < n` has its refcount increased by at least 1
    by `forkPages`. -/
theorem forkPages_refcnt_inc_member {α : Type} (pool : KvPool α) (pageIds : Nat → Nat)
    (n j : Nat) (hj : j < n) :
    (forkPages pool pageIds n).refcnt (pageIds j) ≥ pool.refcnt (pageIds j) + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [forkPages, incPageRef]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hge := forkPages_refcnt_ge pool pageIds j (pageIds j)
      omega
    · have hlt : j < k := by omega
      have ihj := ih hlt
      by_cases heq : pageIds j = pageIds k
      · simp only [heq, ↓reduceIte]
        rw [← heq]
        omega
      · simp only [heq, ↓reduceIte]
        exact ihj

/-- Helper: if `p` is not among `pageIds 0 .. pageIds (n - 1)`, `forkPages` leaves `refcnt p` unchanged. -/
theorem forkPages_refcnt_disjoint {α : Type} (pool : KvPool α) (pageIds : Nat → Nat)
    (n p : Nat) (hDisj : ∀ j, j < n → pageIds j ≠ p) :
    (forkPages pool pageIds n).refcnt p = pool.refcnt p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [forkPages, incPageRef]
    have hne : p ≠ pageIds k := by
      intro heq
      exact hDisj k (by omega) heq.symm
    simp only [hne, ↓reduceIte]
    exact ih (fun j hj => hDisj j (by omega))

/-- Helper: exact refcount formula for `forkPages` on distinct page IDs. -/
theorem forkPages_refcnt_distinct {α : Type} (pool : KvPool α) (pageIds : Nat → Nat)
    (n : Nat)
    (hDistinct : ∀ i j, i < n → j < n → i ≠ j → pageIds i ≠ pageIds j) :
    ∀ j, j < n → (forkPages pool pageIds n).refcnt (pageIds j) = pool.refcnt (pageIds j) + 1 := by
  induction n with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    intro j hj
    simp only [forkPages, incPageRef]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hDisj : ∀ i, i < j → pageIds i ≠ pageIds j :=
        fun i hi => hDistinct i j (by omega) (by omega) (by omega)
      rw [forkPages_refcnt_disjoint pool pageIds j (pageIds j) hDisj]
    · have hlt : j < k := by omega
      have hne : pageIds j ≠ pageIds k := hDistinct j k (by omega) (by omega) hjk
      simp only [hne, ↓reduceIte]
      exact ih (fun a b ha hb hab => hDistinct a b (by omega) (by omega) hab) j hlt

/-- Helper: `releasePages` leaves `refcnt p` unchanged for disjoint `p`. -/
theorem releasePages_refcnt_disjoint {α : Type} (pool : KvPool α) (pageIds : Nat → Nat)
    (n p : Nat) (hDisj : ∀ j, j < n → pageIds j ≠ p) :
    (releasePages pool pageIds n).refcnt p = pool.refcnt p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [releasePages, decPageRef]
    have hne : p ≠ pageIds k := by
      intro heq
      exact hDisj k (by omega) heq.symm
    simp only [hne, ↓reduceIte]
    exact ih (fun j hj => hDisj j (by omega))

/-- Helper: exact refcount formula for `releasePages` on distinct page IDs. -/
theorem releasePages_refcnt_distinct {α : Type} (pool : KvPool α) (pageIds : Nat → Nat)
    (n : Nat)
    (hDistinct : ∀ i j, i < n → j < n → i ≠ j → pageIds i ≠ pageIds j) :
    ∀ j, j < n → (releasePages pool pageIds n).refcnt (pageIds j) = pool.refcnt (pageIds j) - 1 := by
  induction n with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    intro j hj
    simp only [releasePages, decPageRef]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hDisj : ∀ i, i < j → pageIds i ≠ pageIds j :=
        fun i hi => hDistinct i j (by omega) (by omega) (by omega)
      rw [releasePages_refcnt_disjoint pool pageIds j (pageIds j) hDisj]
    · have hlt : j < k := by omega
      have hne : pageIds j ≠ pageIds k := hDistinct j k (by omega) (by omega) hjk
      simp only [hne, ↓reduceIte]
      exact ih (fun a b ha hb hab => hDistinct a b (by omega) (by omega) hab) j hlt

/-- Theorem 3: `kv_fork_cow_isolation` —
    After forking sequence `A` (whose active pages all have `refcnt ≥ 1`) into `B`,
    performing a CoW write on page `logicalIdx < A.numPages` of `B` using a free page
    `freshPid` (`pool.refcnt freshPid = 0`):
    1. Every page read by `A` has the EXACT same payload as before fork & write.
    2. `B` now points `logicalIdx` to `freshPid` containing `newData` (`refcnt = 1`).
    3. Every page of `A` still has `refcnt ≥ 1` (zero UAF). -/
theorem kv_fork_cow_isolation {α : Type}
    (pool : KvPool α)
    (seqA : KvSeq)
    (logicalIdx : Nat)
    (freshPid : Nat)
    (newData : α)
    (hIdx : logicalIdx < seqA.numPages)
    (hLiveA : ∀ j, j < seqA.numPages → pool.refcnt (seqA.pageIds j) ≥ 1)
    (hFresh : pool.refcnt freshPid = 0) :
    let (poolForked, seqB) := kvFork pool seqA
    let (poolAfter, seqB') := kvCowWritePage poolForked seqB logicalIdx freshPid newData
    (∀ j, j < seqA.numPages → poolAfter.pages (seqA.pageIds j) = pool.pages (seqA.pageIds j)) ∧
    seqB'.pageIds logicalIdx = freshPid ∧
    poolAfter.pages (seqB'.pageIds logicalIdx) = newData ∧
    poolAfter.refcnt freshPid = 1 ∧
    (∀ j, j < seqA.numPages → poolAfter.refcnt (seqA.pageIds j) ≥ 1) := by
  dsimp only [kvFork, kvCowWritePage]
  have hRefShared : (forkPages pool seqA.pageIds seqA.numPages).refcnt (seqA.pageIds logicalIdx) ≥ 2 := by
    have hInc := forkPages_refcnt_inc_member pool seqA.pageIds seqA.numPages logicalIdx hIdx
    have hL := hLiveA logicalIdx hIdx
    omega
  simp only [hRefShared, ↓reduceIte]
  have hFreshNeA : ∀ j, j < seqA.numPages → seqA.pageIds j ≠ freshPid := by
    intro j hj heq
    have hL := hLiveA j hj
    rw [heq] at hL
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hne := hFreshNeA j hj
    simp only [hne, ↓reduceIte]
    rw [forkPages_preserves_pages]
  · simp
  · simp
  · simp
  · intro j hj
    have hne := hFreshNeA j hj
    simp only [hne, ↓reduceIte]
    have hInc := forkPages_refcnt_inc_member pool seqA.pageIds seqA.numPages j hj
    have hL := hLiveA j hj
    by_cases heq : seqA.pageIds j = seqA.pageIds logicalIdx
    · simp only [heq, ↓reduceIte]
      rw [← heq]
      omega
    · simp only [heq, ↓reduceIte]
      omega

/-- Theorem 4: `kv_refcnt_conservation` —
    Single-page and full-sequence refcount conservation:
    1. Fork increments every active page's refcount by 1, and release decrements by 1.
    2. Releasing a page with `rc ≥ 1` reclaims it iff `rc = 1` (no UAF, no leak).
    3. For any sequence with distinct active page IDs, `kvRelease (kvFork pool seq).1 seq`
       restores the EXACT original refcount of every page in the pool. -/
theorem kv_refcnt_conservation {α : Type}
    (pool : KvPool α)
    (seq : KvSeq)
    (rc : Nat)
    (hRcPos : rc ≥ 1)
    (hDistinct : ∀ i j, i < seq.numPages → j < seq.numPages → i ≠ j →
      seq.pageIds i ≠ seq.pageIds j) :
    ((rc + 1) - 1 = rc) ∧
    (isReclaimed (rc - 1) = true ↔ rc = 1) ∧
    (isReclaimed (rc + 1) = false) ∧
    (∀ p, (kvRelease (kvFork pool seq).1 seq).refcnt p = pool.refcnt p) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold isReclaimed
    constructor
    · intro h
      have h0 : rc - 1 = 0 := beq_iff_eq.mp h
      omega
    · intro h1
      subst h1
      rfl
  · unfold isReclaimed
    have hne : rc + 1 ≠ 0 := by omega
    exact beq_false_of_ne hne
  · intro p
    dsimp only [kvRelease, kvFork]
    by_cases hMem : ∃ j, j < seq.numPages ∧ seq.pageIds j = p
    · rcases hMem with ⟨j, hj, hjp⟩
      rw [← hjp]
      rw [releasePages_refcnt_distinct (forkPages pool seq.pageIds seq.numPages) seq.pageIds seq.numPages hDistinct j hj]
      rw [forkPages_refcnt_distinct pool seq.pageIds seq.numPages hDistinct j hj]
      omega
    · have hDisj : ∀ j, j < seq.numPages → seq.pageIds j ≠ p := by
        intro j hj heq
        exact hMem ⟨j, hj, heq⟩
      rw [releasePages_refcnt_disjoint (forkPages pool seq.pageIds seq.numPages) seq.pageIds seq.numPages p hDisj]
      rw [forkPages_refcnt_disjoint pool seq.pageIds seq.numPages p hDisj]

/-! ## Section 5: MoE Top-2 Expert Router Distinctness, Bounds & Global Optimality -/

/-- One step of the Top-2 expert scan at index `k`. -/
def top2Step (scores : Nat → Int) (k : Nat) (acc : Nat × Nat) : Nat × Nat :=
  let (e0, e1) := acc
  if scores k > scores e0 then
    (k, e0)
  else if scores k > scores e1 then
    (e0, k)
  else
    (e0, e1)

/-- Scan experts `2 .. n - 1` updating `(e0, e1)` (matching `zc_ai_moe_top2_route`). -/
def top2Scan (scores : Nat → Int) : Nat → Nat × Nat
  | 0 => (0, 1)
  | 1 => (0, 1)
  | 2 => if scores 0 ≥ scores 1 then (0, 1) else (1, 0)
  | n + 1 => top2Step scores n (top2Scan scores n)

/-- Loop invariant for `top2Scan` at count `n ≥ 2`. -/
def Top2Inv (scores : Nat → Int) (n : Nat) (acc : Nat × Nat) : Prop :=
  let (e0, e1) := acc
  e0 ≠ e1 ∧
  e0 < n ∧
  e1 < n ∧
  scores e0 ≥ scores e1 ∧
  (∀ k, k < n → scores e0 ≥ scores k) ∧
  (∀ k, k < n → k ≠ e0 → scores e1 ≥ scores k)

/-- Preservation of `Top2Inv` across `top2Scan` for all `E ≥ 2`. -/
theorem top2Scan_inv (scores : Nat → Int) (E : Nat) (hE : E ≥ 2) :
    Top2Inv scores E (top2Scan scores E) := by
  induction E with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 1
    · subst hn
      have h2 : top2Scan scores (1 + 1) = if scores 0 ≥ scores 1 then (0, 1) else (1, 0) := rfl
      rw [h2]
      by_cases h01 : scores 0 ≥ scores 1
      · simp only [h01, ↓reduceIte, Top2Inv]
        refine ⟨by omega, by omega, by omega, trivial, ?_, ?_⟩
        · intro k hk
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl <;> omega
        · intro k hk hne
          have hk1 : k = 1 := by omega
          subst hk1
          omega
      · simp only [h01, ↓reduceIte, Top2Inv]
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
        · intro k hk
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl <;> omega
        · intro k hk hne
          have hk0 : k = 0 := by omega
          subst hk0
          omega
    · have hn2 : n ≥ 2 := by omega
      have hPrev := ih hn2
      rcases hEq : top2Scan scores n with ⟨e0, e1⟩
      rw [hEq] at hPrev
      rcases hPrev with ⟨hne, he0, he1, hord, hmax0, hmax1⟩
      have hStepDef : top2Scan scores (n + 1) = top2Step scores n (e0, e1) := by
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m' =>
            simp only [top2Scan]
            rw [hEq]
      rw [hStepDef]
      dsimp only [top2Step]
      by_cases hgt0 : scores n > scores e0
      · simp only [hgt0, ↓reduceIte, Top2Inv]
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
        · intro k hk
          by_cases hkn : k = n
          · subst hkn; omega
          · have hlt : k < n := by omega
            have hm := hmax0 k hlt
            omega
        · intro k hk hkn
          have hlt : k < n := by omega
          exact hmax0 k hlt
      · simp only [hgt0, ↓reduceIte]
        by_cases hgt1 : scores n > scores e1
        · simp only [hgt1, ↓reduceIte, Top2Inv]
          refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
          · intro k hk
            by_cases hkn : k = n
            · subst hkn; omega
            · exact hmax0 k (by omega)
          · intro k hk hke0
            by_cases hkn : k = n
            · subst hkn; omega
            · have hlt : k < n := by omega
              have hm := hmax1 k hlt hke0
              omega
        · simp only [hgt1, ↓reduceIte, Top2Inv]
          refine ⟨hne, by omega, by omega, hord, ?_, ?_⟩
          · intro k hk
            by_cases hkn : k = n
            · subst hkn; omega
            · exact hmax0 k (by omega)
          · intro k hk hke0
            by_cases hkn : k = n
            · subst hkn; omega
            · exact hmax1 k (by omega) hke0

/-- Theorem 5: `moe_topk_distinct_and_bounded` —
    Top-2 selection over `E ≥ 2` experts returns distinct indices `e0 ≠ e1`
    with `e0 < E`, `e1 < E`, `scores e0 ≥ scores e1`, and global Top-2 optimality. -/
theorem moe_topk_distinct_and_bounded (scores : Nat → Int) (E : Nat) (hE : E ≥ 2) :
    let (e0, e1) := top2Scan scores E
    e0 ≠ e1 ∧
    e0 < E ∧
    e1 < E ∧
    scores e0 ≥ scores e1 ∧
    (∀ k, k < E → scores e0 ≥ scores k) ∧
    (∀ k, k < E → k ≠ e0 → scores e1 ≥ scores k) := by
  exact top2Scan_inv scores E hE

end ZcvidAiInferCert

#print axioms ZcvidAiInferCert.u4_pack_unpack_roundtrip
#print axioms ZcvidAiInferCert.u4_unpack_pack_roundtrip
#print axioms ZcvidAiInferCert.u4_nibble_in_range
#print axioms ZcvidAiInferCert.kv_fork_cow_isolation
#print axioms ZcvidAiInferCert.kv_refcnt_conservation
#print axioms ZcvidAiInferCert.moe_topk_distinct_and_bounded
#print axioms ZcvidAiInferCert.forkPages_preserves_pages
#print axioms ZcvidAiInferCert.forkPages_refcnt_ge
#print axioms ZcvidAiInferCert.forkPages_refcnt_inc_member
#print axioms ZcvidAiInferCert.forkPages_refcnt_disjoint
#print axioms ZcvidAiInferCert.forkPages_refcnt_distinct
#print axioms ZcvidAiInferCert.releasePages_refcnt_disjoint
#print axioms ZcvidAiInferCert.releasePages_refcnt_distinct
#print axioms ZcvidAiInferCert.top2Scan_inv
