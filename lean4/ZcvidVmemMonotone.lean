/-
  ZcvidVmemMonotone.lean - Pure Lean 4.36.0 Core Proofs for ZC 4.0 MMU Virtual-Reservation
  Memory Engine and Pointerless Flat/Succinct Structures.

  Zero Mathlib, zero sorry, zero native_decide, zero warnings.
  All axioms strictly within {propext, Classical.choice, Quot.sound}.
-/

namespace ZcvidVmemMonotone

/- =========================================================================
   1. Virtual-Reservation Region: Monotone Commit & Exact Address Stability
   ========================================================================= -/

/-- Specification of a 64-bit virtual-reservation typed element region. -/
structure VmemRegionSpec where
  base      : Nat
  elemSize  : Nat
  len       : Nat
  committed : Nat
  reserved  : Nat

/-- Byte address of element `i` inside virtual region `r`. -/
def elemAddr (r : VmemRegionSpec) (i : Nat) : Nat :=
  r.base + i * r.elemSize

/--
  Theorem 1 (`vmem_address_stability`):
  Under monotone virtual-reservation growth (`base` and `elemSize` unchanged,
  `r.len ≤ r'.len`, `r'.len ≤ r'.committed`, `r.committed ≤ r'.committed ≤ r'.reserved`),
  every previously existing index `i < r.len` has:
    1. Identical virtual byte address before and after growth (`elemAddr r' i = elemAddr r i`),
    2. Full element byte span `[elemAddr r i, elemAddr r i + elemSize)` contained within
       the committed prefix `[base, base + committed' * elemSize)`,
    3. Strict upper bound `elemAddr r i < base + committed' * elemSize`,
    4. Containment within the total virtual reservation `[base, base + reserved' * elemSize)`.
  This formally guarantees zero pointer/slice invalidation and zero realloc copy on growth.
-/
theorem vmem_address_stability
    (r r' : VmemRegionSpec)
    (hBase : r'.base = r.base)
    (hElem : r'.elemSize = r.elemSize)
    (hElemPos : 0 < r.elemSize)
    (hLenGrow : r.len ≤ r'.len)
    (hLen'Comm' : r'.len ≤ r'.committed)
    (_hCommGrow : r.committed ≤ r'.committed)
    (hComm'Res : r'.committed ≤ r'.reserved)
    (i : Nat) (hi : i < r.len) :
    elemAddr r' i = elemAddr r i ∧
    elemAddr r i + r.elemSize ≤ r'.base + r'.committed * r'.elemSize ∧
    elemAddr r i < r'.base + r'.committed * r'.elemSize ∧
    elemAddr r i + r.elemSize ≤ r'.base + r'.reserved * r'.elemSize := by
  have hAddrEq : elemAddr r' i = elemAddr r i := by
    unfold elemAddr
    rw [hBase, hElem]
  have hiSuccComm : i + 1 ≤ r'.committed := by
    omega
  have hSpanMulComm : (i + 1) * r.elemSize ≤ r'.committed * r.elemSize :=
    Nat.mul_le_mul_right r.elemSize hiSuccComm
  have hSpanExpand : i * r.elemSize + r.elemSize = (i + 1) * r.elemSize := by
    rw [Nat.succ_mul]
  have hCommSpan : elemAddr r i + r.elemSize ≤ r'.base + r'.committed * r'.elemSize := by
    unfold elemAddr
    rw [hBase, hElem]
    omega
  have hCommStrict : elemAddr r i < r'.base + r'.committed * r'.elemSize := by
    omega
  have hCommResMul : r'.committed * r.elemSize ≤ r'.reserved * r.elemSize :=
    Nat.mul_le_mul_right r.elemSize hComm'Res
  have hResSpan : elemAddr r i + r.elemSize ≤ r'.base + r'.reserved * r'.elemSize := by
    unfold elemAddr
    rw [hBase, hElem]
    omega
  exact ⟨hAddrEq, hCommSpan, hCommStrict, hResSpan⟩

/-- Corollary: distinct indices `i ≠ j` have pairwise disjoint byte spans. -/
theorem vmem_disjoint_elem_spans
    (r : VmemRegionSpec)
    (i j : Nat) (hNe : i ≠ j) :
    elemAddr r i + r.elemSize ≤ elemAddr r j ∨
    elemAddr r j + r.elemSize ≤ elemAddr r i := by
  unfold elemAddr
  by_cases hLt : i < j
  · left
    have hStep : i + 1 ≤ j := by omega
    have hMul : (i + 1) * r.elemSize ≤ j * r.elemSize :=
      Nat.mul_le_mul_right r.elemSize hStep
    have hSucc : i * r.elemSize + r.elemSize = (i + 1) * r.elemSize := by
      rw [Nat.succ_mul]
    omega
  · right
    have hStep : j + 1 ≤ i := by omega
    have hMul : (j + 1) * r.elemSize ≤ i * r.elemSize :=
      Nat.mul_le_mul_right r.elemSize hStep
    have hSucc : j * r.elemSize + r.elemSize = (j + 1) * r.elemSize := by
      rw [Nat.succ_mul]
    omega

/- =========================================================================
   2. Page-Aligned Commit Rounding: Sufficiency, Tightness & Divisibility
   ========================================================================= -/

/-- Ceiling alignment of `need` bytes up to the next multiple of `page`. -/
def ceilAlign (need page : Nat) : Nat :=
  ((need + page - 1) / page) * page

/--
  Theorem 2 (`vmem_commit_page_round_sufficient`):
  For any positive OS page / commit granularity `page > 0`, `ceilAlign need page`
  is sufficient (`need ≤ ceilAlign need page`), tight (`ceilAlign need page < need + page`),
  and exact page-aligned (`ceilAlign need page % page = 0`).
-/
theorem vmem_commit_page_round_sufficient (need page : Nat) (hPage : 0 < page) :
    need ≤ ceilAlign need page ∧
    ceilAlign need page < need + page ∧
    ceilAlign need page % page = 0 := by
  unfold ceilAlign
  let m := need + page - 1
  have hDivMod : page * (m / page) + m % page = m := Nat.div_add_mod m page
  have hMulComm : (m / page) * page = page * (m / page) := Nat.mul_comm (m / page) page
  have hModLt : m % page < page := Nat.mod_lt m hPage
  have hModZero : ((m / page) * page) % page = 0 := Nat.mul_mod_left (m / page) page
  have hLe : need ≤ (m / page) * page := by
    omega
  have hLt : (m / page) * page < need + page := by
    omega
  exact ⟨hLe, hLt, hModZero⟩

/-- Monotonicity of page-aligned commit rounding: larger demand never shrinks commit size. -/
theorem vmem_commit_page_round_monotone
    (need₁ need₂ page : Nat) (_hPage : 0 < page) (hLe : need₁ ≤ need₂) :
    ceilAlign need₁ page ≤ ceilAlign need₂ page := by
  unfold ceilAlign
  have hArg : need₁ + page - 1 ≤ need₂ + page - 1 := by omega
  have hDiv : (need₁ + page - 1) / page ≤ (need₂ + page - 1) / page :=
    Nat.div_le_div_right hArg
  exact Nat.mul_le_mul_right page hDiv

/-- Idempotence: already page-aligned sizes remain fixed under `ceilAlign`. -/
theorem vmem_commit_page_round_idempotent (need page : Nat) (hPage : 0 < page) :
    ceilAlign (ceilAlign need page) page = ceilAlign need page := by
  have h1 := vmem_commit_page_round_sufficient need page hPage
  have h2 := vmem_commit_page_round_sufficient (ceilAlign need page) page hPage
  let x := ceilAlign need page
  let y := ceilAlign x page
  have hxMod : x % page = 0 := h1.2.2
  have hyMod : y % page = 0 := h2.2.2
  have hxyLe : x ≤ y := h2.1
  have hxyLt : y < x + page := h2.2.1
  have hxDiv : page * (x / page) + x % page = x := Nat.div_add_mod x page
  have hyDiv : page * (y / page) + y % page = y := Nat.div_add_mod y page
  have hqLe : x / page ≤ y / page := Nat.div_le_div_right hxyLe
  change y = x
  by_cases hEq : x / page = y / page
  · have hMulEq : page * (x / page) = page * (y / page) := congrArg (page * ·) hEq
    omega
  · have hqStep : x / page + 1 ≤ y / page := by omega
    have hStepMul : page * (x / page + 1) ≤ page * (y / page) :=
      Nat.mul_le_mul_left page hqStep
    have hDist : page * (x / page + 1) = page * (x / page) + page :=
      Nat.mul_succ page (x / page)
    omega

/- =========================================================================
   3. Flat Pointerless Tape: O(1) Subtree Skip Bounds & Termination
   ========================================================================= -/

/--
  Theorem 3 (`tape_subtree_skip_inbounds`):
  In a flat pointerless tape of length `n`, if node `i < n` has closing/skip
  target `j` satisfying `i < j ∧ j ≤ n`, then advancing directly to `j` strictly
  progresses (`i < j`), never overflows (`j ≤ n`), and strictly decreases the
  remaining suffix length (`n - j < n - i`).
-/
theorem tape_subtree_skip_inbounds
    (n i j : Nat)
    (_hi : i < n)
    (hProgress : i < j)
    (hBound : j ≤ n) :
    i < j ∧ j ≤ n ∧ n - j < n - i := by
  omega

/-- Fuel-bounded traversal over a flat tape using O(1) skip links. -/
def tapeWalk (skip : Nat → Nat) (n : Nat) : Nat → Nat → Nat
  | 0, cursor => cursor
  | fuel + 1, cursor =>
      if cursor < n then
        tapeWalk skip n fuel (skip cursor)
      else
        cursor

/--
  Global termination theorem: if every in-bounds node `k < n` has a valid
  forward skip link `k < skip k ∧ skip k ≤ n`, then starting at any `cursor ≤ n`,
  `tapeWalk` reaches `n` in at most `n - cursor` steps (so at most `n` steps from 0).
-/
theorem tape_skip_traversal_terminates
    (skip : Nat → Nat) (n : Nat)
    (hValid : ∀ k, k < n → k < skip k ∧ skip k ≤ n) :
    ∀ fuel cursor, cursor ≤ n → n - cursor ≤ fuel → tapeWalk skip n fuel cursor = n := by
  intro fuel
  induction fuel with
  | zero =>
      intro cursor hLe hFuel
      unfold tapeWalk
      omega
  | succ f ih =>
      intro cursor hLe hFuel
      unfold tapeWalk
      by_cases hLt : cursor < n
      · simp [hLt]
        have hStep := hValid cursor hLt
        have hNextLe : skip cursor ≤ n := hStep.2
        have hRem : n - skip cursor ≤ f := by omega
        exact ih (skip cursor) hNextLe hRem
      · simp [hLt]
        omega

/-- Corollary: full tape traversal from index 0 terminates at `n` in at most `n` steps. -/
theorem tape_skip_from_zero_terminates
    (skip : Nat → Nat) (n : Nat)
    (hValid : ∀ k, k < n → k < skip k ∧ skip k ≤ n) :
    tapeWalk skip n n 0 = n := by
  exact tape_skip_traversal_terminates skip n hValid n 0 (Nat.zero_le n) (by omega)

/- =========================================================================
   4. Pointerless CSR Graph: Edge Slice Bounds & Tropical (min, +) Soundness
   ========================================================================= -/

/-- Adjacent monotonicity of `rowOffsets` implies global monotonicity on `[0, numVerts]`. -/
theorem csr_offsets_monotone
    (rowOffsets : Nat → Nat) (numVerts : Nat)
    (hStep : ∀ v, v < numVerts → rowOffsets v ≤ rowOffsets (v + 1)) :
    ∀ a b, a ≤ b → b ≤ numVerts → rowOffsets a ≤ rowOffsets b := by
  intro a b
  induction b with
  | zero =>
      intro hLe _
      have hZero : a = 0 := by omega
      rw [hZero]
      exact Nat.le_refl _
  | succ k ih =>
      intro hLe hBound
      by_cases hEq : a = k + 1
      · rw [hEq]
        exact Nat.le_refl _
      · have haLe : a ≤ k := by omega
        have hkLt : k < numVerts := by omega
        have hkBound : k ≤ numVerts := by omega
        have h1 : rowOffsets a ≤ rowOffsets k := ih haLe hkBound
        have h2 : rowOffsets k ≤ rowOffsets (k + 1) := hStep k hkLt
        exact Nat.le_trans h1 h2

/--
  Theorem 4 (`csr_edge_slice_bounded`):
  In a pointerless Compressed Sparse Row (CSR) graph with `numVerts` vertices,
  `numEdges` edges, monotone `rowOffsets` (`∀ v < numVerts, rowOffsets v ≤ rowOffsets (v + 1)`),
  and sentinel bound `rowOffsets numVerts ≤ numEdges`, every edge index `e` in vertex `u`'s
  neighborhood `[rowOffsets u, rowOffsets (u + 1))` strictly satisfies `e < numEdges`.
-/
theorem csr_edge_slice_bounded
    (rowOffsets : Nat → Nat) (numVerts numEdges u e : Nat)
    (hStep : ∀ v, v < numVerts → rowOffsets v ≤ rowOffsets (v + 1))
    (hSentinel : rowOffsets numVerts ≤ numEdges)
    (hu : u < numVerts)
    (heLo : rowOffsets u ≤ e)
    (heHi : e < rowOffsets (u + 1)) :
    e < numEdges ∧ e - rowOffsets u < rowOffsets (u + 1) - rowOffsets u := by
  have hEndLeSentinel : rowOffsets (u + 1) ≤ rowOffsets numVerts :=
    csr_offsets_monotone rowOffsets numVerts hStep (u + 1) numVerts (by omega) (Nat.le_refl numVerts)
  omega

/-- Local-slice form of `csr_edge_slice_bounded` directly matching C11 per-vertex loop guards. -/
theorem csr_edge_slice_bounded_local
    (rowStart rowEnd numEdges e : Nat)
    (_hMono : rowStart ≤ rowEnd)
    (hEndLe : rowEnd ≤ numEdges)
    (heLo : rowStart ≤ e)
    (heHi : e < rowEnd) :
    e < numEdges ∧ e - rowStart < rowEnd - rowStart := by
  omega

/-- Tropical `(min, +)` relaxation step soundness: output never exceeds previous estimate or `du + w`. -/
def tropicalRelax (cur du w : Nat) : Nat :=
  if du + w < cur then du + w else cur

theorem csr_tropical_relax_sound (cur du w : Nat) :
    tropicalRelax cur du w ≤ cur ∧ tropicalRelax cur du w ≤ du + w := by
  unfold tropicalRelax
  by_cases h : du + w < cur
  · simp [h]
    omega
  · simp [h]
    omega

end ZcvidVmemMonotone

#print axioms ZcvidVmemMonotone.vmem_address_stability
#print axioms ZcvidVmemMonotone.vmem_disjoint_elem_spans
#print axioms ZcvidVmemMonotone.vmem_commit_page_round_sufficient
#print axioms ZcvidVmemMonotone.vmem_commit_page_round_monotone
#print axioms ZcvidVmemMonotone.vmem_commit_page_round_idempotent
#print axioms ZcvidVmemMonotone.tape_subtree_skip_inbounds
#print axioms ZcvidVmemMonotone.tape_skip_traversal_terminates
#print axioms ZcvidVmemMonotone.tape_skip_from_zero_terminates
#print axioms ZcvidVmemMonotone.csr_offsets_monotone
#print axioms ZcvidVmemMonotone.csr_edge_slice_bounded
#print axioms ZcvidVmemMonotone.csr_edge_slice_bounded_local
#print axioms ZcvidVmemMonotone.csr_tropical_relax_sound
