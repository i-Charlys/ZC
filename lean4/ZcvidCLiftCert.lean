/-!
# ZC Zero-`raw{}` C-to-ZC Lifting Soundness Certificate (`ZcvidCLiftCert.lean`)

Pure Lean 4.36.0 Core formalization (0 imports, 0 Mathlib, `-DwarningAsError=true`,
0 `sorry`/`sorryAx`, 0 `native_decide`, 100% `#print axioms` audit on every theorem
strictly within `{propext, Classical.choice, Quot.sound}`).

## Honest Abstraction-Scope Boundary
This module formally proves the **mathematical semantics** of ZC's five core
Zero-`raw{}` C-to-ZC lifting passes:
1. **Section 1 — Affine Pointer Cursor Lifting (`*dst++ = *src++` → `(slice, sub_iv)`)**:
   - Models flat memory arrays with advancing pointer cursors `(base, ptr)` at arbitrary
     stride `step : Nat` over arbitrary iteration count `n : Nat`.
   - Proves exact state & value equivalence (`cursor_copy_eq_slice_copy`), non-overlap
     disjointness preservation (`cursor_disjoint_of_nonoverlap`), Farkas in-bounds safety
     (`cursor_step_in_bounds`, `cursor_window_in_bounds`), pointwise frame preservation
     under disjointness (`sliceCopy_pointwise_disjoint`), and a concrete overlap
     counterexample (`overlap_clobbers_src_without_disjointness`).
2. **Section 2 — Unaligned Wire Cast Lifting (`read_u32_le` / `write_u32_le` round-trip)**:
   - Proves byte extraction bounds (`< 256`), exact equivalence between little-endian
     shift-OR reconstruction and base-256 polynomial evaluation
     `b0 + 256*b1 + 65536*b2 + 16777216*b3`, full round-trip
     `readU32LE (writeU32LE v) = v % 2^32` for ALL `v : Nat`, inverse bijection
     `writeU32LE (readU32LE bs) = bs` for valid bytes, and unaligned flat-buffer wire
     decoding (eliminating C strict-aliasing & alignment UB).
3. **Section 3 — Pointer-Graph `malloc` → Typed `NodeId (u32, 0 = None)` Poolization Isomorphism**:
   - Models inductive finite binary trees (`Tree`) vs a flat `Pool` of `PoolNode` with
     `0` as the `None` niche and valid nodes at `1 .. nextId - 1` (`nextId ≤ cap`).
   - Defines `poolWellFormed` (bounded strictly-increasing DAG pointers `< nextId`),
     `poolTreeDisjoint` (non-aliasing left/right subtrees), fuel-indexed `poolDecode`,
     `poolLookup`, and `poolInsert`.
   - Proves fuel independence (`poolDecode_fuel_indep`, `poolLookup_fuel_indep`), exact
     BST lookup preservation (`poolLookup_eq_treeLookup`, `poolLookupRoot_eq_treeLookup`),
     invariant preservation & zero-null/zero-OOB access safety (`poolInsert_preserves_wellFormed`,
     `poolInsert_no_oob`, `poolLookup_no_oob`, `poolInsert_preserves_disjoint`), exact
     tree-insert isomorphism (`poolInsert_decode_eq_treeInsert`), and self-lookup soundness
     (`poolInsert_lookup_self`).
4. **Section 4 — Tagged Union → Safe `enum` Lifting & `goto cleanup` Equivalence**:
   - Models a single shared 64-bit backing word (`UInt64`) for C tagged unions (`imm`,
     packed 2×32-bit `bin`, 32-bit `unary`) vs a safe algebraic `SafeExpr` enum; proves
     exact lifting/lowering round-trips, evaluator agreement on all valid `(tag, payload)`
     states, and fail-closed rejection of invalid discriminants.
   - Models a multi-stage C `goto cleanup` control-flow state machine vs structured
     early-return + cleanup execution; proves exact state/return equivalence on arbitrary
     stage lists, guaranteed cleanup execution on both normal and error paths, and
     resource-release soundness.
5. **Section 5 — Unsigned Modular Wraparound Preservation (C `uint32_t`/`uint64_t` ↔ ZC `+%`/`-%`/`*%`)**:
   - Proves exact modular ring congruences, additive inverse cancellations, and
     distributivity modulo $2^{32}$ and $2^{64}$, exact refinement to Lean's native
     `UInt32`/`UInt64` machine arithmetic, and exact 32-bit ChaCha20 rotation
     invertibility (`rotl32_rotl32_inv`: `rotl32 (rotl32 x r) (32 - r) = x % 2^32` for
     all `x : Nat` and `0 < r < 32`) plus ChaCha20 ARX step bijectivity.

**Outside this Lean proof boundary** (verified separately by ZC's Python parser/lifter
tests, differential C-vs-ZC test corpus, GCC/Clang UBSan, and `--wrap=malloc` linker
traps): C11 lexing/parsing/preprocessing, Python AST transformations in `zclang/`,
emitted ZC syntax formatting, and downstream C compiler code generation.
-/

namespace ZcvidCLiftCert

/-! ============================================================================
## Section 1: Affine Pointer Cursor Lifting (`*dst++ = *src++` → `(slice, sub_iv)`)
============================================================================ -/

section AffineCursorLifting

/-- Functional flat memory update at address `addr`. -/
def memWrite {α : Type} (mem : Nat → α) (addr : Nat) (v : α) : Nat → α :=
  fun a => if a = addr then v else mem a

/-- Pointer cursor tracking its allocation `base` and current byte/element address `ptr`. -/
structure PtrCursor where
  base : Nat
  ptr  : Nat
  deriving Repr, DecidableEq

/-- Advance a pointer cursor `k` times by `step` (`ptr += step` per iteration). -/
def cursorAdvance (c : PtrCursor) (step : Nat) : Nat → PtrCursor
  | 0 => c
  | k + 1 =>
    let c' := cursorAdvance c step k
    { base := c'.base, ptr := c'.ptr + step }

/-- Two half-open address intervals `[a, a + aLen)` and `[b, b + bLen)` are disjoint. -/
def RegionsDisjoint (a aLen b bLen : Nat) : Prop :=
  a + aLen ≤ b ∨ b + bLen ≤ a

/-- Idiomatic C pointer-cursor copy loop (`*dst = *src; dst += step; src += step;`). -/
def cursorCopyLoop {α : Type} (step : Nat) :
    Nat → PtrCursor → PtrCursor → (Nat → α) → PtrCursor × PtrCursor × (Nat → α)
  | 0, dst, src, mem => (dst, src, mem)
  | k + 1, dst, src, mem =>
    let mem' := memWrite mem dst.ptr (mem src.ptr)
    cursorCopyLoop step k
      { dst with ptr := dst.ptr + step }
      { src with ptr := src.ptr + step }
      mem'

/-- Lifted ZC indexed slice copy loop starting at sub-induction variable `i` for `rem` steps. -/
def sliceCopyFrom {α : Type} (dstBase srcBase step : Nat) :
    Nat → Nat → (Nat → α) → (Nat → α)
  | _, 0, mem => mem
  | i, rem + 1, mem =>
    let mem' := memWrite mem (dstBase + i * step) (mem (srcBase + i * step))
    sliceCopyFrom dstBase srcBase step (i + 1) rem mem'

/-- Top-level lifted ZC slice copy (`for i in 0..n { dst[i*step] = src[i*step] }`). -/
def sliceCopy {α : Type} (dstBase srcBase step n : Nat) (mem : Nat → α) : Nat → α :=
  sliceCopyFrom dstBase srcBase step 0 n mem

theorem cursorAdvance_closed_form (c : PtrCursor) (step k : Nat) :
    (cursorAdvance c step k).base = c.base ∧
    (cursorAdvance c step k).ptr = c.ptr + k * step := by
  induction k with
  | zero =>
    simp [cursorAdvance]
  | succ k ih =>
    rcases ih with ⟨hBase, hPtr⟩
    refine ⟨?_, ?_⟩
    · simpa [cursorAdvance] using hBase
    · simp only [cursorAdvance, hPtr, Nat.succ_mul]
      omega

/-- Farkas in-bounds safety for affine pointer cursor stepping at arbitrary stride `step ≥ 1`. -/
theorem cursor_step_in_bounds (base off step n cap k : Nat)
    (hStep : 1 ≤ step)
    (hFarkas : off + n * step ≤ cap)
    (hk : k < n) :
    let c : PtrCursor := { base := base, ptr := base + off }
    base ≤ (cursorAdvance c step k).ptr ∧
    (cursorAdvance c step k).ptr < base + cap := by
  intro c
  have hcf := cursorAdvance_closed_form c step k
  have hk1 : k + 1 ≤ n := hk
  have hmul : (k + 1) * step ≤ n * step := Nat.mul_le_mul_right step hk1
  have hstep_pos : k * step + 1 ≤ (k + 1) * step := by
    rw [Nat.succ_mul]
    omega
  rw [hcf.2]
  dsimp [c]
  omega

/-- Multi-element window in-bounds safety for strided cursor accesses of width `w ≤ step`. -/
theorem cursor_window_in_bounds (base off step n cap k w j : Nat)
    (hw : w ≤ step)
    (hFarkas : off + n * step ≤ cap)
    (hk : k < n)
    (hj : j < w) :
    let c : PtrCursor := { base := base, ptr := base + off }
    base ≤ (cursorAdvance c step k).ptr + j ∧
    (cursorAdvance c step k).ptr + j < base + cap := by
  intro c
  have hcf := cursorAdvance_closed_form c step k
  have hmul : (k + 1) * step ≤ n * step := Nat.mul_le_mul_right step hk
  have hbound : k * step + j < (k + 1) * step := by
    rw [Nat.succ_mul]
    omega
  rw [hcf.2]
  dsimp [c]
  omega

/-- Disjointness preservation: non-overlapping intervals guarantee every dst cursor position
    is strictly distinct from every src cursor position. -/
theorem cursor_disjoint_of_nonoverlap (dstBase srcBase step n i j : Nat)
    (hStep : 1 ≤ step)
    (hDisj : RegionsDisjoint dstBase (n * step) srcBase (n * step))
    (hi : i < n)
    (hj : j < n) :
    (cursorAdvance { base := dstBase, ptr := dstBase } step i).ptr ≠
    (cursorAdvance { base := srcBase, ptr := srcBase } step j).ptr := by
  have hd := (cursorAdvance_closed_form { base := dstBase, ptr := dstBase } step i).2
  have hs := (cursorAdvance_closed_form { base := srcBase, ptr := srcBase } step j).2
  rw [hd, hs]
  dsimp
  have himul : (i + 1) * step ≤ n * step := Nat.mul_le_mul_right step hi
  have hjmul : (j + 1) * step ≤ n * step := Nat.mul_le_mul_right step hj
  have hi_lt : i * step < n * step := by
    rw [Nat.succ_mul] at himul
    omega
  have hj_lt : j * step < n * step := by
    rw [Nat.succ_mul] at hjmul
    omega
  rcases hDisj with hLeft | hRight
  · omega
  · omega

/-- Generalized inductive equivalence linking `cursorCopyLoop` and `sliceCopyFrom` from
    arbitrary offset `i` and remaining trip count `rem`. -/
theorem cursorCopyLoop_eq_sliceCopyFrom {α : Type}
    (dstBase srcBase step i rem : Nat) (mem : Nat → α) :
    let res := cursorCopyLoop step rem
      { base := dstBase, ptr := dstBase + i * step }
      { base := srcBase, ptr := srcBase + i * step }
      mem
    res.1 = { base := dstBase, ptr := dstBase + (i + rem) * step } ∧
    res.2.1 = { base := srcBase, ptr := srcBase + (i + rem) * step } ∧
    res.2.2 = sliceCopyFrom dstBase srcBase step i rem mem := by
  induction rem generalizing i mem with
  | zero =>
    simp [cursorCopyLoop, sliceCopyFrom]
  | succ rem ih =>
    simp only [cursorCopyLoop, sliceCopyFrom]
    have hNextDst : dstBase + i * step + step = dstBase + (i + 1) * step := by
      rw [Nat.succ_mul]
      omega
    have hNextSrc : srcBase + i * step + step = srcBase + (i + 1) * step := by
      rw [Nat.succ_mul]
      omega
    rw [hNextDst, hNextSrc]
    have hRec := ih (i + 1) (memWrite mem (dstBase + i * step) (mem (srcBase + i * step)))
    have hIdx : i + 1 + rem = i + (rem + 1) := by omega
    rw [hIdx] at hRec
    exact hRec

/-- Flagship Section 1 theorem: `*dst++ = *src++` pointer-cursor copy produces the exact
    same memory state and final cursor positions as lifted ZC indexed slice copy. -/
theorem cursor_copy_eq_slice_copy {α : Type}
    (dstBase srcBase step n : Nat) (mem : Nat → α) :
    let res := cursorCopyLoop step n
      { base := dstBase, ptr := dstBase }
      { base := srcBase, ptr := srcBase }
      mem
    res.1 = { base := dstBase, ptr := dstBase + n * step } ∧
    res.2.1 = { base := srcBase, ptr := srcBase + n * step } ∧
    res.2.2 = sliceCopy dstBase srcBase step n mem := by
  have h := cursorCopyLoop_eq_sliceCopyFrom dstBase srcBase step 0 n mem
  simpa [sliceCopy] using h

theorem sliceCopyFrom_preserves_outside {α : Type}
    (dstBase srcBase step i rem a : Nat) (mem : Nat → α)
    (hOut : ∀ k, i ≤ k → k < i + rem → a ≠ dstBase + k * step) :
    sliceCopyFrom dstBase srcBase step i rem mem a = mem a := by
  induction rem generalizing i mem with
  | zero =>
    simp [sliceCopyFrom]
  | succ rem ih =>
    simp only [sliceCopyFrom]
    have hNeq : a ≠ dstBase + i * step := hOut i (Nat.le_refl i) (by omega)
    have hNextOut : ∀ k, i + 1 ≤ k → k < (i + 1) + rem → a ≠ dstBase + k * step := by
      intro k hk1 hk2
      exact hOut k (by omega) (by omega)
    rw [ih (i + 1) (memWrite mem (dstBase + i * step) (mem (srcBase + i * step))) hNextOut]
    simp [memWrite, hNeq]

theorem sliceCopyFrom_pointwise_disjoint {α : Type}
    (dstBase srcBase step i rem : Nat) (mem : Nat → α)
    (hStep : 1 ≤ step)
    (hDisj : RegionsDisjoint dstBase ((i + rem) * step) srcBase ((i + rem) * step)) :
    ∀ k, i ≤ k → k < i + rem →
      sliceCopyFrom dstBase srcBase step i rem mem (dstBase + k * step) =
      mem (srcBase + k * step) := by
  induction rem generalizing i mem with
  | zero =>
    intro k hk1 hk2
    omega
  | succ rem ih =>
    intro k hk1 hk2
    simp only [sliceCopyFrom]
    by_cases hkEq : k = i
    · rw [hkEq]
      have hOutLater : ∀ j, i + 1 ≤ j → j < (i + 1) + rem →
          dstBase + i * step ≠ dstBase + j * step := by
        intro j hj1 _
        have hlt : i * step < j * step := by
          have h1 : (i + 1) * step ≤ j * step := Nat.mul_le_mul_right step hj1
          rw [Nat.succ_mul] at h1
          omega
        omega
      rw [sliceCopyFrom_preserves_outside dstBase srcBase step (i + 1) rem (dstBase + i * step) _ hOutLater]
      simp [memWrite]
    · have hkNext : i + 1 ≤ k := by omega
      have hSum : (i + 1) + rem = i + (rem + 1) := by omega
      have hDisj' : RegionsDisjoint dstBase (((i + 1) + rem) * step) srcBase (((i + 1) + rem) * step) := by
        simpa [hSum] using hDisj
      have hRec := ih (i + 1) (memWrite mem (dstBase + i * step) (mem (srcBase + i * step))) hDisj' k hkNext (by omega)
      rw [hRec]
      have hSrcNeDst : srcBase + k * step ≠ dstBase + i * step := by
        have hTot := cursor_disjoint_of_nonoverlap dstBase srcBase step (i + (rem + 1)) i k hStep hDisj (by omega) (by omega)
        have hd := (cursorAdvance_closed_form { base := dstBase, ptr := dstBase } step i).2
        have hs := (cursorAdvance_closed_form { base := srcBase, ptr := srcBase } step k).2
        rw [hd, hs] at hTot
        dsimp at hTot
        exact Ne.symm hTot
      simp [memWrite, hSrcNeDst]

/-- Under non-overlapping regions, `sliceCopy` (and thus `cursorCopyLoop`) writes the exact
    original `src` snapshot to every `dst` slot and leaves all non-`dst` memory untouched. -/
theorem sliceCopy_pointwise_disjoint {α : Type}
    (dstBase srcBase step n : Nat) (mem : Nat → α)
    (hStep : 1 ≤ step)
    (hDisj : RegionsDisjoint dstBase (n * step) srcBase (n * step)) :
    (∀ k, k < n → sliceCopy dstBase srcBase step n mem (dstBase + k * step) = mem (srcBase + k * step)) ∧
    (∀ a, (∀ k, k < n → a ≠ dstBase + k * step) → sliceCopy dstBase srcBase step n mem a = mem a) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have hDisj0 : RegionsDisjoint dstBase ((0 + n) * step) srcBase ((0 + n) * step) := by
      simpa using hDisj
    exact sliceCopyFrom_pointwise_disjoint dstBase srcBase step 0 n mem hStep hDisj0 k (Nat.zero_le k) (by omega)
  · intro a hOut
    exact sliceCopyFrom_preserves_outside dstBase srcBase step 0 n a mem (fun k _ hk => hOut k (by omega))

/-- Negative counterexample: without `RegionsDisjoint`, forward copy with `dst = src + 1`
    clobbers `src + 1` before reading it, differing from the original snapshot `mem (src + 1)`. -/
theorem overlap_clobbers_src_without_disjointness :
    let mem : Nat → Nat := fun a => if a = 0 then 42 else if a = 1 then 99 else 0
    sliceCopy 1 0 1 2 mem 2 = 42 ∧ mem 1 = 99 := by
  decide

end AffineCursorLifting


/-! ============================================================================
## Section 2: Unaligned Wire Cast Lifting (`read_u32_le` / `write_u32_le` round-trip)
============================================================================ -/

section UnalignedWireCast

/-- Four little-endian bytes representing an unaligned 32-bit wire word. -/
structure Bytes4 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  deriving Repr, DecidableEq

/-- Predicate that all four fields are valid bytes (`< 256`). -/
def Bytes4Valid (bs : Bytes4) : Prop :=
  bs.b0 < 256 ∧ bs.b1 < 256 ∧ bs.b2 < 256 ∧ bs.b3 < 256

/-- Extract four little-endian bytes from a natural number via shift + `& 255`. -/
def writeU32LE (v : Nat) : Bytes4 :=
  { b0 := (v >>> 0) &&& 255
    b1 := (v >>> 8) &&& 255
    b2 := (v >>> 16) &&& 255
    b3 := (v >>> 24) &&& 255 }

/-- Reconstruct a 32-bit unsigned integer via little-endian shift-OR. -/
def readU32LE (bs : Bytes4) : Nat :=
  bs.b0 ||| (bs.b1 <<< 8) ||| (bs.b2 <<< 16) ||| (bs.b3 <<< 24)

/-- Base-256 polynomial evaluation of four little-endian bytes. -/
def polyU32LE (bs : Bytes4) : Nat :=
  bs.b0 + 256 * bs.b1 + 65536 * bs.b2 + 16777216 * bs.b3

/-- Read an unaligned little-endian `u32` from an arbitrary offset `off` in a flat byte array. -/
def readU32LEBuf (buf : Nat → Nat) (off : Nat) : Nat :=
  readU32LE { b0 := buf off, b1 := buf (off + 1), b2 := buf (off + 2), b3 := buf (off + 3) }

/-- Fundamental bitwise-to-arithmetic bridge: for disjoint bit regions (`a < 2^k`),
    bitwise OR with a left shift equals addition `a + b * 2^k`. -/
theorem nat_lor_shiftLeft_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hFalse : ¬ (k ≤ i) := by omega
    simp only [decide_eq_false hFalse, Bool.false_and, Bool.or_false]
    have hDiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      have hPow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hPow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc]
      exact Nat.add_mul_div_left a (b * 2 ^ (k - i)) (Nat.two_pow_pos i)
    have hEven : (b * 2 ^ (k - i)) % 2 = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
      rw [hm, Nat.pow_succ, ← Nat.mul_assoc]
      omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hDiv, Nat.one_and_eq_mod_two]
    have hMod : (a / 2 ^ i + b * 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [hMod]
  · have hGe : k ≤ i := by omega
    have hATest : a.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have hPowLe : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hGe
      omega
    simp only [hATest, Bool.false_or, decide_eq_true hGe, Bool.true_and]
    have hDiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      have hSplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have hStep1 : (a + b * 2 ^ k) / 2 ^ k = b := by
        rw [Nat.add_mul_div_right a b (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
      rw [hSplit, ← Nat.div_div_eq_div_mul, hStep1]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hDiv]

theorem nat_and_255_eq_mod_256 (x : Nat) : x &&& 255 = x % 256 := by
  have h := Nat.and_two_pow_sub_one_eq_mod x 8
  simpa using h

/-- Exact division-modulo characterization of `writeU32LE` byte extraction. -/
theorem writeU32LE_eq_div_mod (v : Nat) :
    (writeU32LE v).b0 = v % 256 ∧
    (writeU32LE v).b1 = (v / 256) % 256 ∧
    (writeU32LE v).b2 = (v / 65536) % 256 ∧
    (writeU32LE v).b3 = (v / 16777216) % 256 := by
  simp [writeU32LE, nat_and_255_eq_mod_256, Nat.shiftRight_eq_div_pow]

/-- All four extracted bytes of `writeU32LE v` are strictly `< 256` for every `v : Nat`. -/
theorem writeU32LE_bytes_lt_256 (v : Nat) : Bytes4Valid (writeU32LE v) := by
  have h := writeU32LE_eq_div_mod v
  rcases h with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Little-endian shift-OR reconstruction equals base-256 polynomial evaluation
    `b0 + 256*b1 + 65536*b2 + 16777216*b3` for all valid bytes (`< 256`). -/
theorem readU32LE_eq_polyU32LE (bs : Bytes4) (hValid : Bytes4Valid bs) :
    readU32LE bs = polyU32LE bs := by
  rcases hValid with ⟨h0, h1, h2, h3⟩
  unfold readU32LE polyU32LE
  have step1 : bs.b0 ||| (bs.b1 <<< 8) = bs.b0 + bs.b1 * 2 ^ 8 :=
    nat_lor_shiftLeft_eq_add bs.b0 bs.b1 8 (by omega)
  have hBound1 : bs.b0 + bs.b1 * 2 ^ 8 < 2 ^ 16 := by omega
  have step2 : (bs.b0 + bs.b1 * 2 ^ 8) ||| (bs.b2 <<< 16) =
      (bs.b0 + bs.b1 * 2 ^ 8) + bs.b2 * 2 ^ 16 :=
    nat_lor_shiftLeft_eq_add _ bs.b2 16 hBound1
  have hBound2 : (bs.b0 + bs.b1 * 2 ^ 8) + bs.b2 * 2 ^ 16 < 2 ^ 24 := by omega
  have step3 : ((bs.b0 + bs.b1 * 2 ^ 8) + bs.b2 * 2 ^ 16) ||| (bs.b3 <<< 24) =
      ((bs.b0 + bs.b1 * 2 ^ 8) + bs.b2 * 2 ^ 16) + bs.b3 * 2 ^ 24 :=
    nat_lor_shiftLeft_eq_add _ bs.b3 24 hBound2
  rw [step1, step2, step3]
  omega

/-- Range bound: `readU32LE bs < 2^32` for all valid 4-byte tuples. -/
theorem readU32LE_lt_pow32 (bs : Bytes4) (hValid : Bytes4Valid bs) :
    readU32LE bs < 2 ^ 32 := by
  rw [readU32LE_eq_polyU32LE bs hValid]
  rcases hValid with ⟨h0, h1, h2, h3⟩
  unfold polyU32LE
  omega

/-- Flagship Section 2 theorem: exact byte-level round-trip `readU32LE (writeU32LE v) = v % 2^32`
    for ALL `v : Nat`. -/
theorem readU32LE_writeU32LE_roundtrip (v : Nat) :
    readU32LE (writeU32LE v) = v % 2 ^ 32 := by
  have hValid := writeU32LE_bytes_lt_256 v
  rw [readU32LE_eq_polyU32LE _ hValid]
  rcases writeU32LE_eq_div_mod v with ⟨h0, h1, h2, h3⟩
  unfold polyU32LE
  rw [h0, h1, h2, h3]
  omega

/-- Inverse round-trip: `writeU32LE (readU32LE bs) = bs` for all valid 4-byte tuples
    (proving an exact bijection between `Bytes4Valid` and `0 .. 2^32 - 1`). -/
theorem writeU32LE_readU32LE_roundtrip (bs : Bytes4) (hValid : Bytes4Valid bs) :
    writeU32LE (readU32LE bs) = bs := by
  rw [readU32LE_eq_polyU32LE bs hValid]
  rcases hValid with ⟨h0, h1, h2, h3⟩
  have hDivMod := writeU32LE_eq_div_mod (polyU32LE bs)
  rcases hDivMod with ⟨d0, d1, d2, d3⟩
  cases bs with
  | mk b0 b1 b2 b3 =>
    unfold polyU32LE at d0 d1 d2 d3 ⊢
    dsimp at h0 h1 h2 h3 d0 d1 d2 d3
    cases hw : writeU32LE (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) with
    | mk w0 w1 w2 w3 =>
      rw [hw] at d0 d1 d2 d3
      dsimp at d0 d1 d2 d3
      have e0 : w0 = b0 := by omega
      have e1 : w1 = b1 := by omega
      have e2 : w2 = b2 := by omega
      have e3 : w3 = b3 := by omega
      rw [e0, e1, e2, e3]

/-- Unaligned wire-cast lifting soundness: reading 4 consecutive bytes at ANY unaligned
    byte offset `off` from a flat byte array equals the base-256 polynomial without
    any alignment requirement or strict-aliasing pointer cast. -/
theorem readU32LEBuf_unaligned_eq_poly (buf : Nat → Nat) (off : Nat)
    (hBytes : ∀ i, buf i < 256) :
    readU32LEBuf buf off =
    buf off + 256 * buf (off + 1) + 65536 * buf (off + 2) + 16777216 * buf (off + 3) := by
  unfold readU32LEBuf
  exact readU32LE_eq_polyU32LE _ ⟨hBytes off, hBytes (off + 1), hBytes (off + 2), hBytes (off + 3)⟩

end UnalignedWireCast


/-! ============================================================================
## Section 3: Pointer-Graph `malloc` → Typed `NodeId (u32, 0 = None)` Poolization Isomorphism
============================================================================ -/

section PoolizationIsomorphism

/-- Inductive finite binary tree specification (pointer-graph BST semantics). -/
inductive Tree where
  | empty : Tree
  | node  : Int → Int → Tree → Tree → Tree
  deriving Repr, DecidableEq

/-- Functional BST lookup on inductive `Tree`. -/
def treeLookup : Tree → Int → Option Int
  | .empty, _ => none
  | .node k v l r, target =>
    if target = k then some v
    else if target < k then treeLookup l target
    else treeLookup r target

/-- Functional BST insert/update on inductive `Tree`. -/
def treeInsert : Tree → Int → Int → Tree
  | .empty, k, v => .node k v .empty .empty
  | .node nk nv l r, k, v =>
    if k = nk then .node nk v l r
    else if k < nk then .node nk nv (treeInsert l k v) r
    else .node nk nv l (treeInsert r k v)

/-- Flat arena pool node where `0` is the `None` niche and valid `NodeId`s sit at `1..nextId-1`. -/
structure PoolNode where
  key   : Int
  val   : Int
  left  : Nat
  right : Nat
  deriving Repr, DecidableEq

/-- Fixed-capacity flat node pool (`cap` total slots, slot `0` reserved as `None` niche). -/
structure Pool where
  cap    : Nat
  nextId : Nat
  root   : Nat
  nodes  : Nat → PoolNode

/-- Empty pool with reserved `0` niche (`nextId = 1`, `root = 0`). -/
def poolEmpty (cap : Nat) : Pool :=
  { cap := cap
    nextId := 1
    root := 0
    nodes := fun _ => { key := 0, val := 0, left := 0, right := 0 } }

/-- Structural well-formedness: `1 ≤ nextId ≤ cap`, `root < nextId`, and every valid node's
    non-zero children strictly increase `NodeId` while staying `< nextId` (guaranteeing
    acyclicity, zero dangling pointers, and zero out-of-bounds indices). -/
def poolWellFormed (p : Pool) : Prop :=
  1 ≤ p.nextId ∧
  p.nextId ≤ p.cap ∧
  p.root < p.nextId ∧
  ∀ id, 1 ≤ id → id < p.nextId →
    ((p.nodes id).left = 0 ∨ (id < (p.nodes id).left ∧ (p.nodes id).left < p.nextId)) ∧
    ((p.nodes id).right = 0 ∨ (id < (p.nodes id).right ∧ (p.nodes id).right < p.nextId))

/-- Fuel-indexed decoding of a flat `Pool` rooted at `id` into an inductive `Tree`. -/
def poolDecode (p : Pool) : Nat → Nat → Tree
  | 0, _ => .empty
  | _, 0 => .empty
  | fuel + 1, id =>
    let nd := p.nodes id
    .node nd.key nd.val (poolDecode p fuel nd.left) (poolDecode p fuel nd.right)

/-- Canonical root decoding using fuel `p.nextId`. -/
def poolDecodeRoot (p : Pool) : Tree :=
  poolDecode p p.nextId p.root

/-- Fuel-indexed BST lookup directly in the flat `Pool`. -/
def poolLookup (p : Pool) : Nat → Nat → Int → Option Int
  | 0, _, _ => none
  | _, 0, _ => none
  | fuel + 1, id, target =>
    let nd := p.nodes id
    if target = nd.key then some nd.val
    else if target < nd.key then poolLookup p fuel nd.left target
    else poolLookup p fuel nd.right target

/-- Canonical root lookup using fuel `p.nextId`. -/
def poolLookupRoot (p : Pool) (target : Int) : Option Int :=
  poolLookup p p.nextId p.root target

/-- Reachability predicate (decidable Bool) within `fuel` steps from `root` in pool `p`. -/
def inSubtree (p : Pool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | _, 0, _ => false
  | fuel + 1, root, target =>
    if root = target then true
    else
      let nd := p.nodes root
      inSubtree p fuel nd.left target || inSubtree p fuel nd.right target

/-- Tree-disjointness invariant: no node is shared between the left and right subtrees of any
    allocated pool node (rules out DAG aliasing so mutations stay localized to one subtree). -/
def poolTreeDisjoint (p : Pool) : Prop :=
  ∀ id, 1 ≤ id → id < p.nextId →
    ∀ x, inSubtree p p.nextId (p.nodes id).left x = true →
         inSubtree p p.nextId (p.nodes id).right x = true → False

/-- Overwrite a single slot in the pool's backing array. -/
def poolSetNode (p : Pool) (idx : Nat) (nd : PoolNode) : Pool :=
  { p with nodes := fun i => if i = idx then nd else p.nodes i }

/-- Allocate a new leaf node at `p.nextId` (`left = 0, right = 0`). -/
def poolAllocLeaf (p : Pool) (k v : Int) : Pool × Nat :=
  let newId := p.nextId
  let leaf : PoolNode := { key := k, val := v, left := 0, right := 0 }
  ({ cap := p.cap
     nextId := p.nextId + 1
     root := p.root
     nodes := fun i => if i = newId then leaf else p.nodes i }, newId)

/-- Fuel-indexed BST insert/update into a pool rooted at `id`. -/
def poolInsertAt (p : Pool) : Nat → Nat → Int → Int → Pool × Nat
  | _, 0, k, v => poolAllocLeaf p k v
  | 0, id, _, _ => (p, id)
  | fuel + 1, id, k, v =>
    let nd := p.nodes id
    if k = nd.key then
      (poolSetNode p id { nd with val := v }, id)
    else if k < nd.key then
      if nd.left = 0 then
        let res := poolAllocLeaf p k v
        (poolSetNode res.1 id { nd with left := res.2 }, id)
      else
        let res := poolInsertAt p fuel nd.left k v
        (res.1, id)
    else
      if nd.right = 0 then
        let res := poolAllocLeaf p k v
        (poolSetNode res.1 id { nd with right := res.2 }, id)
      else
        let res := poolInsertAt p fuel nd.right k v
        (res.1, id)

/-- Top-level BST insert into pool `p`. -/
def poolInsert (p : Pool) (k v : Int) : Pool :=
  let res := poolInsertAt p p.nextId p.root k v
  { res.1 with root := res.2 }

/-- Exact list of array slot indices dereferenced during `poolLookup`. -/
def poolLookupTrace (p : Pool) : Nat → Nat → Int → List Nat
  | 0, _, _ => []
  | _, 0, _ => []
  | fuel + 1, id, target =>
    let nd := p.nodes id
    if target = nd.key then [id]
    else if target < nd.key then id :: poolLookupTrace p fuel nd.left target
    else id :: poolLookupTrace p fuel nd.right target

/-- Exact list of array slot indices read or written during `poolInsertAt`. -/
def poolInsertTrace (p : Pool) : Nat → Nat → Int → List Nat
  | _, 0, _ => [p.nextId]
  | 0, _, _ => []
  | fuel + 1, id, k =>
    let nd := p.nodes id
    if k = nd.key then [id]
    else if k < nd.key then
      if nd.left = 0 then [id, p.nextId]
      else id :: poolInsertTrace p fuel nd.left k
    else
      if nd.right = 0 then [id, p.nextId]
      else id :: poolInsertTrace p fuel nd.right k

theorem poolEmpty_wellFormed (cap : Nat) (hCap : 1 ≤ cap) :
    poolWellFormed (poolEmpty cap) := by
  refine ⟨by simp [poolEmpty], by simpa [poolEmpty] using hCap, by simp [poolEmpty], ?_⟩
  intro id _ h2
  simp [poolEmpty] at h2
  omega

theorem poolEmpty_disjoint (cap : Nat) :
    poolTreeDisjoint (poolEmpty cap) := by
  intro id _ h2
  simp [poolEmpty] at h2
  omega

/-- Exact semantic preservation of BST lookup at any fuel and starting node ID. -/
theorem poolLookup_eq_treeLookup (p : Pool) (fuel id : Nat) (target : Int) :
    poolLookup p fuel id target = treeLookup (poolDecode p fuel id) target := by
  induction fuel generalizing id with
  | zero =>
    simp [poolLookup, poolDecode, treeLookup]
  | succ fuel ih =>
    cases id with
    | zero =>
      simp [poolLookup, poolDecode, treeLookup]
    | succ id' =>
      simp only [poolLookup, poolDecode, treeLookup]
      split
      · rfl
      · split
        · exact ih (p.nodes (id' + 1)).left
        · exact ih (p.nodes (id' + 1)).right

/-- Fuel independence of `poolDecode`: for any well-formed pool, all fuels `≥ p.nextId - id`
    decode the exact same `Tree` (proving `p.nextId` fuel never truncates any valid tree). -/
theorem poolDecode_fuel_indep (p : Pool) (hWF : poolWellFormed p) :
    ∀ f1 f2 id, id < p.nextId → p.nextId - id ≤ f1 → p.nextId - id ≤ f2 →
      poolDecode p f1 id = poolDecode p f2 id := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 id hid hf1 _
    omega
  | succ f1 ih =>
    intro f2 id hid hf1 hf2
    cases id with
    | zero =>
      cases f2 with
      | zero => rfl
      | succ f2' => simp [poolDecode]
    | succ id' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [poolDecode]
        have hNode := hWF.2.2.2 (id' + 1) (by omega) hid
        rcases hNode with ⟨hL, hR⟩
        have hEqL : poolDecode p f1 (p.nodes (id' + 1)).left =
            poolDecode p f2' (p.nodes (id' + 1)).left := by
          rcases hL with hL0 | ⟨hLgt, hLlt⟩
          · rw [hL0]
            cases f1 <;> cases f2' <;> simp [poolDecode]
          · exact ih f2' _ hLlt (by omega) (by omega)
        have hEqR : poolDecode p f1 (p.nodes (id' + 1)).right =
            poolDecode p f2' (p.nodes (id' + 1)).right := by
          rcases hR with hR0 | ⟨hRgt, hRlt⟩
          · rw [hR0]
            cases f1 <;> cases f2' <;> simp [poolDecode]
          · exact ih f2' _ hRlt (by omega) (by omega)
        rw [hEqL, hEqR]

/-- Fuel independence of `poolLookup` for all fuels `≥ p.nextId - id`. -/
theorem poolLookup_fuel_indep (p : Pool) (hWF : poolWellFormed p)
    (f1 f2 id : Nat) (target : Int)
    (hid : id < p.nextId) (hf1 : p.nextId - id ≤ f1) (hf2 : p.nextId - id ≤ f2) :
    poolLookup p f1 id target = poolLookup p f2 id target := by
  rw [poolLookup_eq_treeLookup, poolLookup_eq_treeLookup]
  rw [poolDecode_fuel_indep p hWF f1 f2 id hid hf1 hf2]

/-- Root-level exact BST lookup equivalence between flat `Pool` and inductive `Tree`. -/
theorem poolLookupRoot_eq_treeLookup (p : Pool) (target : Int) :
    poolLookupRoot p target = treeLookup (poolDecodeRoot p) target :=
  poolLookup_eq_treeLookup p p.nextId p.root target

/-- Fuel independence of `inSubtree` for well-formed pools. -/
theorem inSubtree_fuel_indep (p : Pool) (hWF : poolWellFormed p) :
    ∀ f1 f2 id x, id < p.nextId → p.nextId - id ≤ f1 → p.nextId - id ≤ f2 →
      inSubtree p f1 id x = inSubtree p f2 id x := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 id x hid hf1 _
    omega
  | succ f1 ih =>
    intro f2 id x hid hf1 hf2
    cases id with
    | zero =>
      cases f2 with
      | zero => rfl
      | succ f2' => simp [inSubtree]
    | succ id' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [inSubtree]
        split
        · rfl
        · have hNode := hWF.2.2.2 (id' + 1) (by omega) hid
          rcases hNode with ⟨hL, hR⟩
          have hEqL : inSubtree p f1 (p.nodes (id' + 1)).left x =
              inSubtree p f2' (p.nodes (id' + 1)).left x := by
            rcases hL with hL0 | ⟨hLgt, hLlt⟩
            · rw [hL0]
              cases f1 <;> cases f2' <;> simp [inSubtree]
            · exact ih f2' _ x hLlt (by omega) (by omega)
          have hEqR : inSubtree p f1 (p.nodes (id' + 1)).right x =
              inSubtree p f2' (p.nodes (id' + 1)).right x := by
            rcases hR with hR0 | ⟨hRgt, hRlt⟩
            · rw [hR0]
              cases f1 <;> cases f2' <;> simp [inSubtree]
            · exact ih f2' _ x hRlt (by omega) (by omega)
          rw [hEqL, hEqR]

/-- Any node `x` reachable from `id` satisfies `id ≤ x < p.nextId`. -/
theorem inSubtree_bounds (p : Pool) (hWF : poolWellFormed p) :
    ∀ fuel id x, id < p.nextId → inSubtree p fuel id x = true → id ≤ x ∧ x < p.nextId := by
  intro fuel
  induction fuel with
  | zero =>
    intro id x _ h
    simp [inSubtree] at h
  | succ fuel ih =>
    intro id x hid h
    cases id with
    | zero =>
      simp [inSubtree] at h
    | succ id' =>
      simp only [inSubtree] at h
      split at h
      · rename_i hEq
        subst hEq
        exact ⟨Nat.le_refl _, hid⟩
      · have hNode := hWF.2.2.2 (id' + 1) (by omega) hid
        rcases hNode with ⟨hL, hR⟩
        cases hOr : inSubtree p fuel (p.nodes (id' + 1)).left x with
        | true =>
          rcases hL with hL0 | ⟨hLgt, hLlt⟩
          · rw [hL0] at hOr
            cases fuel <;> simp [inSubtree] at hOr
          · have hb := ih _ x hLlt hOr
            omega
        | false =>
          rw [hOr, Bool.false_or] at h
          rcases hR with hR0 | ⟨hRgt, hRlt⟩
          · rw [hR0] at h
            cases fuel <;> simp [inSubtree] at h
          · have hb := ih _ x hRlt h
            omega

/-- Structural properties of `poolInsertAt`: preserves `poolWellFormed`, grows `nextId` by at
    most 1, preserves `cap`, never alters nodes outside `inSubtree ∪ {p.nextId}`,
    and returns `id` unchanged when `id ≠ 0` (or `p.nextId` when `id = 0`). -/
theorem poolInsertAt_props (p : Pool) (fuel id : Nat) (k v : Int)
    (hWF : poolWellFormed p)
    (_hCap : p.nextId < p.cap)
    (hid : id < p.nextId)
    (hFuel : p.nextId - id ≤ fuel) :
    let res := poolInsertAt p fuel id k v
    let p' := res.1
    let rId := res.2
    p'.cap = p.cap ∧
    (p'.nextId = p.nextId ∨ p'.nextId = p.nextId + 1) ∧
    (id = 0 → rId = p.nextId ∧ p'.nextId = p.nextId + 1) ∧
    (id ≠ 0 → rId = id) ∧
    (∀ j, j < p.nextId → inSubtree p fuel id j = false → p'.nodes j = p.nodes j) ∧
    (∀ j, 1 ≤ j → j < p'.nextId →
      ((p'.nodes j).left = 0 ∨ (j < (p'.nodes j).left ∧ (p'.nodes j).left < p'.nextId)) ∧
      ((p'.nodes j).right = 0 ∨ (j < (p'.nodes j).right ∧ (p'.nodes j).right < p'.nextId))) := by
  induction fuel generalizing id with
  | zero =>
    omega
  | succ fuel ih =>
    cases id with
    | zero =>
      simp only [poolInsertAt, poolAllocLeaf]
      refine ⟨by trivial, Or.inr (by trivial), fun _ => ⟨by trivial, by trivial⟩, fun h => absurd rfl h, ?_, ?_⟩
      · intro j hj _
        have hNe : j ≠ p.nextId := by omega
        simp [hNe]
      · intro j hj1 hj2
        by_cases hjEq : j = p.nextId
        · subst hjEq
          simp
        · have hjLt : j < p.nextId := by omega
          have hOrig := hWF.2.2.2 j hj1 hjLt
          simp only [hjEq, ↓reduceIte]
          rcases hOrig with ⟨hL, hR⟩
          refine ⟨?_, ?_⟩
          · rcases hL with hL0 | ⟨hL1, hL2⟩
            · exact Or.inl hL0
            · exact Or.inr ⟨hL1, by omega⟩
          · rcases hR with hR0 | ⟨hR1, hR2⟩
            · exact Or.inl hR0
            · exact Or.inr ⟨hR1, by omega⟩
    | succ id' =>
      simp only [poolInsertAt]
      by_cases hEqK : k = (p.nodes (id' + 1)).key
      · simp only [hEqK, ↓reduceIte, poolSetNode]
        refine ⟨by trivial, Or.inl (by trivial), fun h => absurd h (by omega), fun _ => by trivial, ?_, ?_⟩
        · intro j _ hNotIn
          have hNe : j ≠ id' + 1 := by
            intro hJ
            subst hJ
            simp [inSubtree] at hNotIn
          simp [hNe]
        · intro j hj1 hj2
          by_cases hjEq : j = id' + 1
          · subst hjEq
            simp only [↓reduceIte]
            exact hWF.2.2.2 (id' + 1) hj1 hj2
          · simp only [hjEq, ↓reduceIte]
            exact hWF.2.2.2 j hj1 hj2
      · simp only [hEqK, ↓reduceIte]
        by_cases hLtK : k < (p.nodes (id' + 1)).key
        · simp only [hLtK, ↓reduceIte]
          by_cases hL0 : (p.nodes (id' + 1)).left = 0
          · simp only [hL0, ↓reduceIte, poolAllocLeaf, poolSetNode]
            refine ⟨by trivial, Or.inr (by trivial), fun h => absurd h (by omega), fun _ => by trivial, ?_, ?_⟩
            · intro j hjLt hNotIn
              have hNe1 : j ≠ id' + 1 := by
                intro hJ
                subst hJ
                simp [inSubtree] at hNotIn
              have hNe2 : j ≠ p.nextId := by omega
              simp [hNe1, hNe2]
            · intro j hj1 hj2
              by_cases hjEq : j = id' + 1
              · subst hjEq
                simp only [↓reduceIte]
                have hOrigR := (hWF.2.2.2 (id' + 1) (by omega) hid).2
                refine ⟨Or.inr ⟨by omega, by omega⟩, ?_⟩
                rcases hOrigR with hR0 | ⟨hR1, hR2⟩
                · exact Or.inl hR0
                · exact Or.inr ⟨hR1, by omega⟩
              · by_cases hjNew : j = p.nextId
                · subst hjNew
                  simp [hjEq]
                · have hjLt : j < p.nextId := by omega
                  have hOrig := hWF.2.2.2 j hj1 hjLt
                  simp only [hjEq, hjNew, ↓reduceIte]
                  rcases hOrig with ⟨hOL, hOR⟩
                  refine ⟨?_, ?_⟩
                  · rcases hOL with h0 | ⟨h1, h2⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨h1, by omega⟩
                  · rcases hOR with h0 | ⟨h1, h2⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨h1, by omega⟩
          · simp only [hL0, ↓reduceIte]
            have hLBounds : id' + 1 < (p.nodes (id' + 1)).left ∧ (p.nodes (id' + 1)).left < p.nextId := by
              rcases (hWF.2.2.2 (id' + 1) (by omega) hid).1 with hZ | hB
              · exact absurd hZ hL0
              · exact hB
            have hRec := ih (p.nodes (id' + 1)).left hLBounds.2 (by omega)
            rcases hRec with ⟨hCap', hNext', _, _, hFrame', hNodes'⟩
            refine ⟨hCap', hNext', fun h => absurd h (by omega), fun _ => by trivial, ?_, hNodes'⟩
            intro j hjLt hNotIn
            have hNotInL : inSubtree p fuel (p.nodes (id' + 1)).left j = false := by
              simp only [inSubtree] at hNotIn
              split at hNotIn
              · cases hNotIn
              · cases hL : inSubtree p fuel (p.nodes (id' + 1)).left j
                · rfl
                · rw [hL] at hNotIn
                  simp at hNotIn
            exact hFrame' j hjLt hNotInL
        · simp only [hLtK, ↓reduceIte]
          by_cases hR0 : (p.nodes (id' + 1)).right = 0
          · simp only [hR0, ↓reduceIte, poolAllocLeaf, poolSetNode]
            refine ⟨by trivial, Or.inr (by trivial), fun h => absurd h (by omega), fun _ => by trivial, ?_, ?_⟩
            · intro j hjLt hNotIn
              have hNe1 : j ≠ id' + 1 := by
                intro hJ
                subst hJ
                simp [inSubtree] at hNotIn
              have hNe2 : j ≠ p.nextId := by omega
              simp [hNe1, hNe2]
            · intro j hj1 hj2
              by_cases hjEq : j = id' + 1
              · subst hjEq
                simp only [↓reduceIte]
                have hOrigL := (hWF.2.2.2 (id' + 1) (by omega) hid).1
                refine ⟨?_, Or.inr ⟨by omega, by omega⟩⟩
                rcases hOrigL with hL0 | ⟨hL1, hL2⟩
                · exact Or.inl hL0
                · exact Or.inr ⟨hL1, by omega⟩
              · by_cases hjNew : j = p.nextId
                · subst hjNew
                  simp [hjEq]
                · have hjLt : j < p.nextId := by omega
                  have hOrig := hWF.2.2.2 j hj1 hjLt
                  simp only [hjEq, hjNew, ↓reduceIte]
                  rcases hOrig with ⟨hOL, hOR⟩
                  refine ⟨?_, ?_⟩
                  · rcases hOL with h0 | ⟨h1, h2⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨h1, by omega⟩
                  · rcases hOR with h0 | ⟨h1, h2⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨h1, by omega⟩
          · simp only [hR0, ↓reduceIte]
            have hRBounds : id' + 1 < (p.nodes (id' + 1)).right ∧ (p.nodes (id' + 1)).right < p.nextId := by
              rcases (hWF.2.2.2 (id' + 1) (by omega) hid).2 with hZ | hB
              · exact absurd hZ hR0
              · exact hB
            have hRec := ih (p.nodes (id' + 1)).right hRBounds.2 (by omega)
            rcases hRec with ⟨hCap', hNext', _, _, hFrame', hNodes'⟩
            refine ⟨hCap', hNext', fun h => absurd h (by omega), fun _ => by trivial, ?_, hNodes'⟩
            intro j hjLt hNotIn
            have hNotInR : inSubtree p fuel (p.nodes (id' + 1)).right j = false := by
              simp only [inSubtree] at hNotIn
              split at hNotIn
              · cases hNotIn
              · cases hR : inSubtree p fuel (p.nodes (id' + 1)).right j
                · rfl
                · rw [hR] at hNotIn
                  simp at hNotIn
            exact hFrame' j hjLt hNotInR

/-- Flagship Section 3(b) theorem: `poolInsert` strictly preserves `poolWellFormed`
    whenever `p.nextId < p.cap`. -/
theorem poolInsert_preserves_wellFormed (p : Pool) (k v : Int)
    (hWF : poolWellFormed p) (hCap : p.nextId < p.cap) :
    poolWellFormed (poolInsert p k v) := by
  have hProps := poolInsertAt_props p p.nextId p.root k v hWF hCap hWF.2.2.1 (by omega)
  rcases hProps with ⟨hCap', hNext', hRoot0, hRootNZ, _, hNodes'⟩
  unfold poolInsert poolWellFormed
  dsimp
  refine ⟨?_, ?_, ?_, hNodes'⟩
  · have h1 := hWF.1
    rcases hNext' with hE | hS <;> omega
  · rw [hCap']
    rcases hNext' with hE | hS <;> omega
  · by_cases hr0 : p.root = 0
    · rcases hRoot0 hr0 with ⟨hR, hN⟩
      omega
    · have hR := hRootNZ hr0
      have hRt := hWF.2.2.1
      rcases hNext' with hE | hS <;> omega

/-- Every array index accessed by `poolLookupTrace` is strictly in-bounds (`1 ≤ idx < p.nextId ≤ p.cap`,
    zero null `0` dereferences and zero OOB accesses). -/
theorem poolLookup_no_oob (p : Pool) (hWF : poolWellFormed p) :
    ∀ fuel id target idx, id < p.nextId →
      idx ∈ poolLookupTrace p fuel id target →
      1 ≤ idx ∧ idx < p.nextId ∧ idx < p.cap := by
  intro fuel
  induction fuel with
  | zero =>
    intro id target idx _ hMem
    simp [poolLookupTrace] at hMem
  | succ fuel ih =>
    intro id target idx hid hMem
    cases id with
    | zero =>
      simp [poolLookupTrace] at hMem
    | succ id' =>
      simp only [poolLookupTrace] at hMem
      have hCapLe := hWF.2.1
      split at hMem
      · simp at hMem
        subst hMem
        omega
      · split at hMem
        · simp only [List.mem_cons] at hMem
          rcases hMem with rfl | hTail
          · omega
          · have hL := (hWF.2.2.2 (id' + 1) (by omega) hid).1
            have hLlt : (p.nodes (id' + 1)).left < p.nextId := by
              rcases hL with h0 | ⟨_, h2⟩ <;> omega
            exact ih _ target idx hLlt hTail
        · simp only [List.mem_cons] at hMem
          rcases hMem with rfl | hTail
          · omega
          · have hR := (hWF.2.2.2 (id' + 1) (by omega) hid).2
            have hRlt : (p.nodes (id' + 1)).right < p.nextId := by
              rcases hR with h0 | ⟨_, h2⟩ <;> omega
            exact ih _ target idx hRlt hTail

/-- Flagship Section 3(b) theorem: every array slot read or written during `poolInsert`
    satisfies `1 ≤ idx ∧ idx < p.cap` (zero null `0` dereference, zero OOB access). -/
theorem poolInsert_no_oob (p : Pool) (k : Int)
    (hWF : poolWellFormed p) (hCap : p.nextId < p.cap) :
    ∀ idx, idx ∈ poolInsertTrace p p.nextId p.root k → 1 ≤ idx ∧ idx < p.cap := by
  suffices hGen : ∀ fuel id idx, id < p.nextId →
      idx ∈ poolInsertTrace p fuel id k → 1 ≤ idx ∧ idx < p.cap by
    intro idx hMem
    exact hGen p.nextId p.root idx hWF.2.2.1 hMem
  intro fuel
  induction fuel with
  | zero =>
    intro id idx _ hMem
    cases id with
    | zero =>
      simp [poolInsertTrace] at hMem
      subst hMem
      exact ⟨hWF.1, hCap⟩
    | succ _ =>
      simp [poolInsertTrace] at hMem
  | succ fuel ih =>
    intro id idx hid hMem
    cases id with
    | zero =>
      simp [poolInsertTrace] at hMem
      subst hMem
      exact ⟨hWF.1, hCap⟩
    | succ id' =>
      simp only [poolInsertTrace] at hMem
      split at hMem
      · simp at hMem
        subst hMem
        omega
      · split at hMem
        · split at hMem
          · simp at hMem
            rcases hMem with rfl | rfl
            · omega
            · exact ⟨hWF.1, hCap⟩
          · simp only [List.mem_cons] at hMem
            rcases hMem with rfl | hTail
            · omega
            · have hL := (hWF.2.2.2 (id' + 1) (by omega) hid).1
              have hLlt : (p.nodes (id' + 1)).left < p.nextId := by
                rcases hL with h0 | ⟨_, h2⟩ <;> omega
              exact ih _ idx hLlt hTail
        · split at hMem
          · simp at hMem
            rcases hMem with rfl | rfl
            · omega
            · exact ⟨hWF.1, hCap⟩
          · simp only [List.mem_cons] at hMem
            rcases hMem with rfl | hTail
            · omega
            · have hR := (hWF.2.2.2 (id' + 1) (by omega) hid).2
              have hRlt : (p.nodes (id' + 1)).right < p.nextId := by
                rcases hR with h0 | ⟨_, h2⟩ <;> omega
              exact ih _ idx hRlt hTail

theorem inSubtree_false_of_lt (p : Pool) (hWF : poolWellFormed p)
    (fuel root target : Nat) (hRoot : root < p.nextId) (hLt : target < root) :
    inSubtree p fuel root target = false := by
  cases hB : inSubtree p fuel root target with
  | false => rfl
  | true =>
    have hb := inSubtree_bounds p hWF fuel root target hRoot hB
    omega

/-- Flagship Section 3(c) theorem (generalized): after `poolInsertAt`, looking up the inserted
    key `k` from the returned node ID ALWAYS yields `some v`. -/
theorem poolInsertAt_lookup_self (p : Pool) (fuel id : Nat) (k v : Int)
    (hWF : poolWellFormed p)
    (hCap : p.nextId < p.cap)
    (hid : id < p.nextId)
    (hFuel : p.nextId - id ≤ fuel) :
    let res := poolInsertAt p fuel id k v
    poolLookup res.1 (fuel + 1) res.2 k = some v := by
  induction fuel generalizing id with
  | zero =>
    omega
  | succ fuel ih =>
    cases id with
    | zero =>
      simp only [poolInsertAt, poolAllocLeaf]
      have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
      cases hN : p.nextId with
      | zero => exact absurd hN hNZ
      | succ m =>
        simp [poolLookup]
    | succ id' =>
      simp only [poolInsertAt]
      by_cases hEqK : k = (p.nodes (id' + 1)).key
      · simp only [hEqK, ↓reduceIte, poolSetNode, poolLookup]
      · simp only [hEqK, ↓reduceIte]
        by_cases hLtK : k < (p.nodes (id' + 1)).key
        · simp only [hLtK, ↓reduceIte]
          by_cases hL0 : (p.nodes (id' + 1)).left = 0
          · simp only [hL0, ↓reduceIte, poolAllocLeaf, poolSetNode]
            simp only [poolLookup, ↓reduceIte, hEqK, hLtK]
            have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
            cases hN : p.nextId with
            | zero => exact absurd hN hNZ
            | succ m =>
              have hNeM : m ≠ id' := by omega
              simp [poolLookup, hNeM]
          · simp only [hL0, ↓reduceIte]
            have hLBounds : id' + 1 < (p.nodes (id' + 1)).left ∧ (p.nodes (id' + 1)).left < p.nextId := by
              rcases (hWF.2.2.2 (id' + 1) (by omega) hid).1 with hZ | hB
              · exact absurd hZ hL0
              · exact hB
            have hProps := poolInsertAt_props p fuel (p.nodes (id' + 1)).left k v hWF hCap hLBounds.2 (by omega)
            rcases hProps with ⟨_, _, _, hRetNZ, hFrame, _⟩
            have hNotIn : inSubtree p fuel (p.nodes (id' + 1)).left (id' + 1) = false :=
              inSubtree_false_of_lt p hWF fuel (p.nodes (id' + 1)).left (id' + 1) hLBounds.2 hLBounds.1
            have hNodeUnch := hFrame (id' + 1) hid hNotIn
            have hRetEq : (poolInsertAt p fuel (p.nodes (id' + 1)).left k v).2 = (p.nodes (id' + 1)).left :=
              hRetNZ hL0
            have hRec := ih (p.nodes (id' + 1)).left hLBounds.2 (by omega)
            dsimp at hRec
            rw [hRetEq] at hRec
            rw [poolLookup]
            · simp only [hNodeUnch, hEqK, ↓reduceIte, hLtK]
              exact hRec
            · intro hZ; omega
        · simp only [hLtK, ↓reduceIte]
          by_cases hR0 : (p.nodes (id' + 1)).right = 0
          · simp only [hR0, ↓reduceIte, poolAllocLeaf, poolSetNode]
            simp only [poolLookup, ↓reduceIte, hEqK, hLtK]
            have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
            cases hN : p.nextId with
            | zero => exact absurd hN hNZ
            | succ m =>
              have hNeM : m ≠ id' := by omega
              simp [poolLookup, hNeM]
          · simp only [hR0, ↓reduceIte]
            have hRBounds : id' + 1 < (p.nodes (id' + 1)).right ∧ (p.nodes (id' + 1)).right < p.nextId := by
              rcases (hWF.2.2.2 (id' + 1) (by omega) hid).2 with hZ | hB
              · exact absurd hZ hR0
              · exact hB
            have hProps := poolInsertAt_props p fuel (p.nodes (id' + 1)).right k v hWF hCap hRBounds.2 (by omega)
            rcases hProps with ⟨_, _, _, hRetNZ, hFrame, _⟩
            have hNotIn : inSubtree p fuel (p.nodes (id' + 1)).right (id' + 1) = false :=
              inSubtree_false_of_lt p hWF fuel (p.nodes (id' + 1)).right (id' + 1) hRBounds.2 hRBounds.1
            have hNodeUnch := hFrame (id' + 1) hid hNotIn
            have hRetEq : (poolInsertAt p fuel (p.nodes (id' + 1)).right k v).2 = (p.nodes (id' + 1)).right :=
              hRetNZ hR0
            have hRec := ih (p.nodes (id' + 1)).right hRBounds.2 (by omega)
            dsimp at hRec
            rw [hRetEq] at hRec
            rw [poolLookup]
            · simp only [hNodeUnch, hEqK, ↓reduceIte, hLtK]
              exact hRec
            · intro hZ; omega

/-- Flagship Section 3(c) theorem: after `poolInsert p k v`, looking up `k` from the root
    ALWAYS returns `some v`. -/
theorem poolInsert_lookup_self (p : Pool) (k v : Int)
    (hWF : poolWellFormed p) (hCap : p.nextId < p.cap) :
    poolLookupRoot (poolInsert p k v) k = some v := by
  have hWF' := poolInsert_preserves_wellFormed p k v hWF hCap
  have hProps := poolInsertAt_props p p.nextId p.root k v hWF hCap hWF.2.2.1 (by omega)
  have hSelf := poolInsertAt_lookup_self p p.nextId p.root k v hWF hCap hWF.2.2.1 (by omega)
  dsimp at hSelf
  have hNextLe : (poolInsert p k v).nextId ≤ p.nextId + 1 := by
    change (poolInsertAt p p.nextId p.root k v).1.nextId ≤ p.nextId + 1
    rcases hProps.2.1 with hE | hS <;> omega
  have hRootLt : (poolInsert p k v).root < (poolInsert p k v).nextId := hWF'.2.2.1
  unfold poolLookupRoot
  rw [poolLookup_fuel_indep (poolInsert p k v) hWF' (poolInsert p k v).nextId (p.nextId + 1) (poolInsert p k v).root k
      hRootLt (by omega) (by omega)]
  have hIgnoreRoot : ∀ f id,
      poolLookup (poolInsert p k v) f id k =
      poolLookup (poolInsertAt p p.nextId p.root k v).1 f id k := by
    intro f
    induction f with
    | zero => intro id; simp [poolLookup]
    | succ f ihf =>
      intro id
      cases id with
      | zero => simp [poolLookup]
      | succ id' =>
        simp only [poolLookup, poolInsert]
        split
        · rfl
        · split
          · exact ihf _
          · exact ihf _
  rw [hIgnoreRoot]
  exact hSelf

/-- Frame lemma: if two pools agree on every node reachable from `id`, they decode identically. -/
theorem poolDecode_congr_on_subtree (p1 p2 : Pool) :
    ∀ fuel id,
      (∀ x, inSubtree p1 fuel id x = true → p2.nodes x = p1.nodes x) →
      poolDecode p2 fuel id = poolDecode p1 fuel id := by
  intro fuel
  induction fuel with
  | zero =>
    intro id _
    simp [poolDecode]
  | succ fuel ih =>
    intro id hAgree
    cases id with
    | zero =>
      simp [poolDecode]
    | succ id' =>
      have hHere : p2.nodes (id' + 1) = p1.nodes (id' + 1) := by
        apply hAgree (id' + 1)
        simp [inSubtree]
      simp only [poolDecode, hHere]
      congr 1
      · apply ih
        intro x hx
        apply hAgree x
        simp only [inSubtree]
        split
        · rfl
        · rw [hx]; rfl
      · apply ih
        intro x hx
        apply hAgree x
        simp only [inSubtree]
        split
        · rfl
        · rw [hx]; simp

/-- Exact atomic topology shape of `poolInsertAt`: either all child links of `< p.nextId` are
    unchanged (value update or empty-tree root alloc), OR a single existing node `u` links one
    previously-zero child pointer to the fresh leaf `p.nextId`. -/
theorem poolInsertAt_topo_shape (p : Pool) (fuel id : Nat) (k v : Int)
    (hWF : poolWellFormed p)
    (hid : id < p.nextId)
    (hFuel : p.nextId - id ≤ fuel) :
    let p' := (poolInsertAt p fuel id k v).1
    (p'.nextId = p.nextId ∧ ∀ j, j < p.nextId →
        (p'.nodes j).left = (p.nodes j).left ∧ (p'.nodes j).right = (p.nodes j).right) ∨
    (p'.nextId = p.nextId + 1 ∧
      (p'.nodes p.nextId).left = 0 ∧ (p'.nodes p.nextId).right = 0 ∧
      ((∀ j, j < p.nextId → p'.nodes j = p.nodes j) ∨
       (∃ u, 1 ≤ u ∧ u < p.nextId ∧
         (∀ j, j < p.nextId → j ≠ u → p'.nodes j = p.nodes j) ∧
         (((p.nodes u).left = 0 ∧ (p'.nodes u).left = p.nextId ∧ (p'.nodes u).right = (p.nodes u).right) ∨
          ((p.nodes u).right = 0 ∧ (p'.nodes u).right = p.nextId ∧ (p'.nodes u).left = (p.nodes u).left))))) := by
  induction fuel generalizing id with
  | zero => omega
  | succ fuel ih =>
    cases id with
    | zero =>
      right
      simp only [poolInsertAt, poolAllocLeaf]
      refine ⟨by trivial, by simp, by simp, Or.inl ?_⟩
      intro j hj
      have hNe : j ≠ p.nextId := by omega
      simp [hNe]
    | succ id' =>
      simp only [poolInsertAt]
      by_cases hEqK : k = (p.nodes (id' + 1)).key
      · left
        simp only [hEqK, ↓reduceIte, poolSetNode]
        refine ⟨by trivial, ?_⟩
        intro j _
        by_cases hj : j = id' + 1 <;> simp [hj]
      · simp only [hEqK, ↓reduceIte]
        by_cases hLtK : k < (p.nodes (id' + 1)).key
        · simp only [hLtK, ↓reduceIte]
          by_cases hL0 : (p.nodes (id' + 1)).left = 0
          · right
            simp only [hL0, ↓reduceIte, poolAllocLeaf, poolSetNode]
            have hNeNew : p.nextId ≠ id' + 1 := by omega
            refine ⟨by trivial, by simp [hNeNew], by simp [hNeNew], Or.inr ⟨id' + 1, by omega, hid, ?_, ?_⟩⟩
            · intro j hj hNe
              have hNe2 : j ≠ p.nextId := by omega
              simp [hNe, hNe2]
            · left
              simp [hL0]
          · simp only [hL0, ↓reduceIte]
            have hLBounds : id' + 1 < (p.nodes (id' + 1)).left ∧ (p.nodes (id' + 1)).left < p.nextId := by
              rcases (hWF.2.2.2 (id' + 1) (by omega) hid).1 with hZ | hB
              · exact absurd hZ hL0
              · exact hB
            exact ih (p.nodes (id' + 1)).left hLBounds.2 (by omega)
        · simp only [hLtK, ↓reduceIte]
          by_cases hR0 : (p.nodes (id' + 1)).right = 0
          · right
            simp only [hR0, ↓reduceIte, poolAllocLeaf, poolSetNode]
            have hNeNew : p.nextId ≠ id' + 1 := by omega
            refine ⟨by trivial, by simp [hNeNew], by simp [hNeNew], Or.inr ⟨id' + 1, by omega, hid, ?_, ?_⟩⟩
            · intro j hj hNe
              have hNe2 : j ≠ p.nextId := by omega
              simp [hNe, hNe2]
            · right
              simp [hR0]
          · simp only [hR0, ↓reduceIte]
            have hRBounds : id' + 1 < (p.nodes (id' + 1)).right ∧ (p.nodes (id' + 1)).right < p.nextId := by
              rcases (hWF.2.2.2 (id' + 1) (by omega) hid).2 with hZ | hB
              · exact absurd hZ hR0
              · exact hB
            exact ih (p.nodes (id' + 1)).right hRBounds.2 (by omega)

/-- Helper: if two pools have identical child links on `< p.nextId`, `inSubtree` is identical. -/
theorem inSubtree_eq_of_same_links (p p' : Pool) (hWF : poolWellFormed p)
    (hSame : ∀ j, j < p.nextId → (p'.nodes j).left = (p.nodes j).left ∧ (p'.nodes j).right = (p.nodes j).right) :
    ∀ fuel id x, id < p.nextId → inSubtree p' fuel id x = inSubtree p fuel id x := by
  intro fuel
  induction fuel with
  | zero => intro id x _; simp [inSubtree]
  | succ fuel ih =>
    intro id x hid
    cases id with
    | zero => simp [inSubtree]
    | succ id' =>
      have hLink := hSame (id' + 1) hid
      simp only [inSubtree, hLink.1, hLink.2]
      split
      · rfl
      · have hN := hWF.2.2.2 (id' + 1) (by omega) hid
        have hLlt : (p.nodes (id' + 1)).left < p.nextId := by rcases hN.1 with h0 | ⟨_, h2⟩ <;> omega
        have hRlt : (p.nodes (id' + 1)).right < p.nextId := by rcases hN.2 with h0 | ⟨_, h2⟩ <;> omega
        rw [ih _ x hLlt, ih _ x hRlt]

/-- Helper for single-leaf attachment at node `u`: reaching any `x < p.nextId` in `p'` implies
    reaching `x` in `p`, and reaching `p.nextId` from any `id < p.nextId` implies reaching `u` in `p`. -/
theorem inSubtree_after_single_leaf (p p' : Pool) (u : Nat)
    (hWF : poolWellFormed p)
    (hLeafL : (p'.nodes p.nextId).left = 0)
    (hLeafR : (p'.nodes p.nextId).right = 0)
    (hOther : ∀ j, j < p.nextId → j ≠ u → p'.nodes j = p.nodes j)
    (hAtU : (((p.nodes u).left = 0 ∧ (p'.nodes u).left = p.nextId ∧ (p'.nodes u).right = (p.nodes u).right) ∨
             ((p.nodes u).right = 0 ∧ (p'.nodes u).right = p.nextId ∧ (p'.nodes u).left = (p.nodes u).left))) :
    ∀ fuel id x, id < p.nextId → inSubtree p' fuel id x = true →
      (x < p.nextId → inSubtree p fuel id x = true) ∧
      (x = p.nextId → inSubtree p fuel id u = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro id x _ h
    simp [inSubtree] at h
  | succ fuel ih =>
    intro id x hid h
    cases id with
    | zero => simp [inSubtree] at h
    | succ id' =>
      have hLeafOnly : ∀ f y, inSubtree p' f p.nextId y = true → y = p.nextId := by
        intro f y hy
        cases f with
        | zero => simp [inSubtree] at hy
        | succ f' =>
          have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
          cases hN : p.nextId with
          | zero => exact absurd hN hNZ
          | succ m =>
            rw [hN] at hy hLeafL hLeafR
            simp only [inSubtree] at hy
            split at hy
            · rename_i hEq; omega
            · rw [hLeafL, hLeafR] at hy
              cases f' <;> simp [inSubtree] at hy
      simp only [inSubtree] at h
      by_cases hEqX : id' + 1 = x
      · subst hEqX
        refine ⟨fun _ => by simp [inSubtree], fun hBad => by omega⟩
      · simp only [hEqX, ↓reduceIte] at h
        have hN := hWF.2.2.2 (id' + 1) (by omega) hid
        have hLlt : (p.nodes (id' + 1)).left < p.nextId := by rcases hN.1 with h0 | ⟨_, h2⟩ <;> omega
        have hRlt : (p.nodes (id' + 1)).right < p.nextId := by rcases hN.2 with h0 | ⟨_, h2⟩ <;> omega
        by_cases hIsU : id' + 1 = u
        · subst hIsU
          rcases hAtU with ⟨_, hUL', hUR'⟩ | ⟨_, hUR', hUL'⟩
          · rw [hUL', hUR'] at h
            cases hNew : inSubtree p' fuel p.nextId x with
            | true =>
              have hxEq : x = p.nextId := hLeafOnly fuel x hNew
              exact ⟨fun hLt => by omega, fun _ => by simp [inSubtree]⟩
            | false =>
              rw [hNew, Bool.false_or] at h
              have hRec := ih _ x hRlt h
              refine ⟨fun hxLt => ?_, fun _ => by simp [inSubtree]⟩
              simp only [inSubtree, hEqX, ↓reduceIte, hRec.1 hxLt, Bool.or_true]
          · rw [hUL', hUR'] at h
            cases hOldL : inSubtree p' fuel (p.nodes (id' + 1)).left x with
            | true =>
              have hRec := ih _ x hLlt hOldL
              refine ⟨fun hxLt => ?_, fun _ => by simp [inSubtree]⟩
              simp only [inSubtree, hEqX, ↓reduceIte, hRec.1 hxLt, Bool.true_or]
            | false =>
              rw [hOldL, Bool.false_or] at h
              have hxEq : x = p.nextId := hLeafOnly fuel x h
              exact ⟨fun hLt => by omega, fun _ => by simp [inSubtree]⟩
        · have hUnch := hOther (id' + 1) hid hIsU
          rw [hUnch] at h
          cases hInL : inSubtree p' fuel (p.nodes (id' + 1)).left x with
          | true =>
            have hRec := ih _ x hLlt hInL
            refine ⟨fun hxLt => ?_, fun hxNew => ?_⟩
            · simp only [inSubtree, hEqX, ↓reduceIte, hRec.1 hxLt, Bool.true_or]
            · simp only [inSubtree, hIsU, ↓reduceIte, hRec.2 hxNew, Bool.true_or]
          | false =>
            rw [hInL, Bool.false_or] at h
            have hRec := ih _ x hRlt h
            refine ⟨fun hxLt => ?_, fun hxNew => ?_⟩
            · simp only [inSubtree, hEqX, ↓reduceIte, hRec.1 hxLt, Bool.or_true]
            · simp only [inSubtree, hIsU, ↓reduceIte, hRec.2 hxNew, Bool.or_true]

/-- `poolInsert` strictly preserves `poolTreeDisjoint` (zero aliasing / shared subtrees). -/
theorem poolInsert_preserves_disjoint (p : Pool) (k v : Int)
    (hWF : poolWellFormed p) (hDisj : poolTreeDisjoint p) (hCap : p.nextId < p.cap) :
    poolTreeDisjoint (poolInsert p k v) := by
  have hWF' := poolInsert_preserves_wellFormed p k v hWF hCap
  have hShape := poolInsertAt_topo_shape p p.nextId p.root k v hWF hWF.2.2.1 (by omega)
  let p' : Pool := poolInsert p k v
  have hNodesEq : p'.nodes = (poolInsertAt p p.nextId p.root k v).1.nodes := rfl
  have hNextEq : p'.nextId = (poolInsertAt p p.nextId p.root k v).1.nextId := rfl
  intro j hj1 hj2 x hInL hInR
  dsimp at hShape
  rcases hShape with ⟨hNextSame, hSameLinks⟩ | ⟨hNextInc, hLeafL, hLeafR, hAllUnch | ⟨u, hu1, hu2, hOther, hAtU⟩⟩
  · have hjLt : j < p.nextId := by change j < p'.nextId at hj2; omega
    have hLink := hSameLinks j hjLt
    have hLlt : (p.nodes j).left < p.nextId := by
      rcases (hWF.2.2.2 j hj1 hjLt).1 with h0 | ⟨_, h2⟩ <;> omega
    have hRlt : (p.nodes j).right < p.nextId := by
      rcases (hWF.2.2.2 j hj1 hjLt).2 with h0 | ⟨_, h2⟩ <;> omega
    have hSameP' : ∀ i, i < p.nextId → (p'.nodes i).left = (p.nodes i).left ∧ (p'.nodes i).right = (p.nodes i).right :=
      hSameLinks
    change inSubtree p' p'.nextId (p'.nodes j).left x = true at hInL
    change inSubtree p' p'.nextId (p'.nodes j).right x = true at hInR
    rw [hNextEq, hNextSame, hNodesEq, hLink.1] at hInL
    rw [hNextEq, hNextSame, hNodesEq, hLink.2] at hInR
    rw [inSubtree_eq_of_same_links p p' hWF hSameP' p.nextId _ x hLlt] at hInL
    rw [inSubtree_eq_of_same_links p p' hWF hSameP' p.nextId _ x hRlt] at hInR
    exact hDisj j hj1 hjLt x hInL hInR
  · change inSubtree p' p'.nextId (p'.nodes j).left x = true at hInL
    change inSubtree p' p'.nextId (p'.nodes j).right x = true at hInR
    change j < p'.nextId at hj2
    by_cases hjNew : j = p.nextId
    · subst hjNew
      rw [hNodesEq, hLeafL] at hInL
      cases hN : p'.nextId <;> rw [hN] at hInL <;> simp [inSubtree] at hInL
    · have hjLt : j < p.nextId := by omega
      have hUnch := hAllUnch j hjLt
      have hSame : ∀ i, i < p.nextId → (p'.nodes i).left = (p.nodes i).left ∧ (p'.nodes i).right = (p.nodes i).right := by
        intro i hi; rw [hNodesEq, hAllUnch i hi]; exact ⟨rfl, rfl⟩
      have hLlt : (p.nodes j).left < p.nextId := by
        rcases (hWF.2.2.2 j hj1 hjLt).1 with h0 | ⟨_, h2⟩ <;> omega
      have hRlt : (p.nodes j).right < p.nextId := by
        rcases (hWF.2.2.2 j hj1 hjLt).2 with h0 | ⟨_, h2⟩ <;> omega
      rw [hNodesEq, hUnch] at hInL hInR
      rw [inSubtree_eq_of_same_links p p' hWF hSame p'.nextId _ x hLlt] at hInL
      rw [inSubtree_eq_of_same_links p p' hWF hSame p'.nextId _ x hRlt] at hInR
      rw [inSubtree_fuel_indep p hWF p'.nextId p.nextId _ x hLlt (by omega) (by omega)] at hInL
      rw [inSubtree_fuel_indep p hWF p'.nextId p.nextId _ x hRlt (by omega) (by omega)] at hInR
      exact hDisj j hj1 hjLt x hInL hInR
  · change inSubtree p' p'.nextId (p'.nodes j).left x = true at hInL
    change inSubtree p' p'.nextId (p'.nodes j).right x = true at hInR
    change j < p'.nextId at hj2
    by_cases hjNew : j = p.nextId
    · subst hjNew
      rw [hNodesEq, hLeafL] at hInL
      cases hN : p'.nextId <;> rw [hN] at hInL <;> simp [inSubtree] at hInL
    · have hjLt : j < p.nextId := by omega
      have hAfter := inSubtree_after_single_leaf p p' u hWF hLeafL hLeafR hOther hAtU
      have hNodeJ := hWF.2.2.2 j hj1 hjLt
      have hLlt : (p.nodes j).left < p.nextId := by rcases hNodeJ.1 with h0 | ⟨_, h2⟩ <;> omega
      have hRlt : (p.nodes j).right < p.nextId := by rcases hNodeJ.2 with h0 | ⟨_, h2⟩ <;> omega
      by_cases hjU : j = u
      · subst hjU
        rcases hAtU with ⟨_, hUL', hUR'⟩ | ⟨_, hUR', hUL'⟩
        · rw [hNodesEq, hUL'] at hInL
          rw [hNodesEq, hUR'] at hInR
          have hxNew : x = p.nextId := by
            have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
            cases hF : p'.nextId with
            | zero => rw [hF] at hInL; simp [inSubtree] at hInL
            | succ f' =>
              rw [hF] at hInL
              cases hN : p.nextId with
              | zero => exact absurd hN hNZ
              | succ m =>
                rw [hN] at hInL
                simp only [inSubtree] at hInL
                split at hInL
                · rename_i hEq; omega
                · rw [hNodesEq, ← hN, hLeafL, hLeafR] at hInL
                  cases f' <;> simp [inSubtree] at hInL
          have hReachU := (hAfter p'.nextId (p.nodes j).right x hRlt hInR).2 hxNew
          rcases hNodeJ.2 with hR0 | ⟨hRgt, _⟩
          · rw [hR0] at hReachU; cases hF : p'.nextId <;> rw [hF] at hReachU <;> simp [inSubtree] at hReachU
          · have hb := inSubtree_bounds p hWF p'.nextId _ j hRlt hReachU
            omega
        · rw [hNodesEq, hUL'] at hInL
          rw [hNodesEq, hUR'] at hInR
          have hxNew : x = p.nextId := by
            have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
            cases hF : p'.nextId with
            | zero => rw [hF] at hInR; simp [inSubtree] at hInR
            | succ f' =>
              rw [hF] at hInR
              cases hN : p.nextId with
              | zero => exact absurd hN hNZ
              | succ m =>
                rw [hN] at hInR
                simp only [inSubtree] at hInR
                split at hInR
                · rename_i hEq; omega
                · rw [hNodesEq, ← hN, hLeafL, hLeafR] at hInR
                  cases f' <;> simp [inSubtree] at hInR
          have hReachU := (hAfter p'.nextId (p.nodes j).left x hLlt hInL).2 hxNew
          rcases hNodeJ.1 with hL0 | ⟨hLgt, _⟩
          · rw [hL0] at hReachU; cases hF : p'.nextId <;> rw [hF] at hReachU <;> simp [inSubtree] at hReachU
          · have hb := inSubtree_bounds p hWF p'.nextId _ j hLlt hReachU
            omega
      · have hUnch := hOther j hjLt hjU
        rw [hNodesEq, hUnch] at hInL hInR
        have hBndL := inSubtree_bounds p' hWF' p'.nextId (p.nodes j).left x (by omega) hInL
        by_cases hxLt : x < p.nextId
        · have hOldL := (hAfter p'.nextId _ x hLlt hInL).1 hxLt
          have hOldR := (hAfter p'.nextId _ x hRlt hInR).1 hxLt
          rw [inSubtree_fuel_indep p hWF p'.nextId p.nextId _ x hLlt (by omega) (by omega)] at hOldL
          rw [inSubtree_fuel_indep p hWF p'.nextId p.nextId _ x hRlt (by omega) (by omega)] at hOldR
          exact hDisj j hj1 hjLt x hOldL hOldR
        · have hxEq : x = p.nextId := by omega
          have hUL := (hAfter p'.nextId _ x hLlt hInL).2 hxEq
          have hUR := (hAfter p'.nextId _ x hRlt hInR).2 hxEq
          rw [inSubtree_fuel_indep p hWF p'.nextId p.nextId _ u hLlt (by omega) (by omega)] at hUL
          rw [inSubtree_fuel_indep p hWF p'.nextId p.nextId _ u hRlt (by omega) (by omega)] at hUR
          exact hDisj j hj1 hjLt u hUL hUR

/-- Helper: `poolInsertAt` never changes the `.root` field of its returned pool. -/
theorem poolInsertAt_root_unchanged (p : Pool) (fuel id : Nat) (k v : Int) :
    (poolInsertAt p fuel id k v).1.root = p.root := by
  induction fuel generalizing id with
  | zero =>
    cases id <;> simp [poolInsertAt, poolAllocLeaf]
  | succ fuel ih =>
    cases id with
    | zero => simp [poolInsertAt, poolAllocLeaf]
    | succ id' =>
      simp only [poolInsertAt]
      split
      · simp [poolSetNode]
      · split
        · split
          · simp [poolSetNode, poolAllocLeaf]
          · exact ih _
        · split
          · simp [poolSetNode, poolAllocLeaf]
          · exact ih _

/-- Exact tree-insert isomorphism for `poolInsertAt`: decoding the pool after inserting `(k, v)`
    equals `treeInsert` on the decoded inductive `Tree`. -/
theorem poolInsertAt_decode_eq_treeInsert (p : Pool) (fuel id : Nat) (k v : Int)
    (hWF : poolWellFormed p)
    (hDisj : poolTreeDisjoint p)
    (hCap : p.nextId < p.cap)
    (hid : id < p.nextId)
    (hFuel : p.nextId - id ≤ fuel) :
    let res := poolInsertAt p fuel id k v
    poolDecode res.1 (fuel + 1) res.2 = treeInsert (poolDecode p fuel id) k v := by
  induction fuel generalizing id with
  | zero => omega
  | succ fuel ih =>
    cases id with
    | zero =>
      simp only [poolInsertAt, poolAllocLeaf, poolDecode, treeInsert]
      have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
      cases hN : p.nextId with
      | zero => exact absurd hN hNZ
      | succ m =>
        simp only [poolDecode, ↓reduceIte]
    | succ id' =>
      have hNode := hWF.2.2.2 (id' + 1) (by omega) hid
      simp only [poolInsertAt, poolDecode, treeInsert]
      by_cases hEqK : k = (p.nodes (id' + 1)).key
      · simp only [hEqK, ↓reduceIte, poolSetNode]
        let p1 : Pool := poolSetNode p (id' + 1) { p.nodes (id' + 1) with val := v }
        have hEqL : poolDecode p1 (fuel + 1) (p.nodes (id' + 1)).left =
            poolDecode p fuel (p.nodes (id' + 1)).left := by
          rcases hNode.1 with h0 | ⟨h1, h2⟩
          · rw [h0]; cases fuel <;> simp [poolDecode]
          · rw [poolDecode_congr_on_subtree p p1 (fuel + 1) _ (fun x hx => by
              have hb := inSubtree_bounds p hWF (fuel + 1) _ x h2 hx
              have hNe : x ≠ id' + 1 := by omega
              simp [p1, poolSetNode, hNe])]
            exact poolDecode_fuel_indep p hWF (fuel + 1) fuel _ h2 (by omega) (by omega)
        have hEqR : poolDecode p1 (fuel + 1) (p.nodes (id' + 1)).right =
            poolDecode p fuel (p.nodes (id' + 1)).right := by
          rcases hNode.2 with h0 | ⟨h1, h2⟩
          · rw [h0]; cases fuel <;> simp [poolDecode]
          · rw [poolDecode_congr_on_subtree p p1 (fuel + 1) _ (fun x hx => by
              have hb := inSubtree_bounds p hWF (fuel + 1) _ x h2 hx
              have hNe : x ≠ id' + 1 := by omega
              simp [p1, poolSetNode, hNe])]
            exact poolDecode_fuel_indep p hWF (fuel + 1) fuel _ h2 (by omega) (by omega)
        change poolDecode p1 (fuel + 1 + 1) (id' + 1) = _
        simp only [poolDecode, p1, poolSetNode, ↓reduceIte]
        exact congr (congrArg (Tree.node (p.nodes (id' + 1)).key v) hEqL) hEqR
      · simp only [hEqK, ↓reduceIte]
        by_cases hLtK : k < (p.nodes (id' + 1)).key
        · simp only [hLtK, ↓reduceIte]
          by_cases hL0 : (p.nodes (id' + 1)).left = 0
          · simp only [hL0, ↓reduceIte, poolAllocLeaf, poolSetNode]
            let p1 : Pool := Pool.mk p.cap (p.nextId + 1) p.root
              (fun i => if i = id' + 1 then { p.nodes (id' + 1) with left := p.nextId }
                else if i = p.nextId then { key := k, val := v, left := 0, right := 0 }
                else p.nodes i)
            have hNewLeaf : poolDecode p1 (fuel + 1) p.nextId = Tree.node k v .empty .empty := by
              have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
              cases hN : p.nextId with
              | zero => exact absurd hN hNZ
              | succ m =>
                have hNeSucc : m + 1 ≠ id' + 1 := by omega
                simp only [poolDecode, p1, hN, hNeSucc, ↓reduceIte]
                cases fuel <;> simp [poolDecode]
            have hEqR : poolDecode p1 (fuel + 1) (p.nodes (id' + 1)).right =
                poolDecode p fuel (p.nodes (id' + 1)).right := by
              rcases hNode.2 with h0 | ⟨h1, h2⟩
              · rw [h0]; cases fuel <;> simp [poolDecode]
              · rw [poolDecode_congr_on_subtree p p1 (fuel + 1) _ (fun x hx => by
                  have hb := inSubtree_bounds p hWF (fuel + 1) _ x h2 hx
                  have hNe1 : x ≠ id' + 1 := by omega
                  have hNe2 : x ≠ p.nextId := by omega
                  simp [p1, hNe1, hNe2])]
                exact poolDecode_fuel_indep p hWF (fuel + 1) fuel _ h2 (by omega) (by omega)
            have hEmptyL : poolDecode p fuel 0 = .empty := by cases fuel <;> simp [poolDecode]
            change poolDecode p1 (fuel + 1 + 1) (id' + 1) =
              Tree.node (p.nodes (id' + 1)).key (p.nodes (id' + 1)).val
                (treeInsert (poolDecode p fuel 0) k v)
                (poolDecode p fuel (p.nodes (id' + 1)).right)
            simp only [poolDecode, p1, ↓reduceIte]
            change Tree.node (p.nodes (id' + 1)).key (p.nodes (id' + 1)).val
                (poolDecode p1 (fuel + 1) p.nextId)
                (poolDecode p1 (fuel + 1) (p.nodes (id' + 1)).right) = _
            rw [hNewLeaf, hEqR, hEmptyL]
            rfl
          · simp only [hL0, ↓reduceIte]
            have hLBounds : id' + 1 < (p.nodes (id' + 1)).left ∧ (p.nodes (id' + 1)).left < p.nextId := by
              rcases hNode.1 with hZ | hB
              · exact absurd hZ hL0
              · exact hB
            have hProps := poolInsertAt_props p fuel (p.nodes (id' + 1)).left k v hWF hCap hLBounds.2 (by omega)
            rcases hProps with ⟨_, _, _, hRetNZ, hFrame, _⟩
            have hNodeUnch : (poolInsertAt p fuel (p.nodes (id' + 1)).left k v).1.nodes (id' + 1) = p.nodes (id' + 1) :=
              hFrame (id' + 1) hid (inSubtree_false_of_lt p hWF fuel _ (id' + 1) hLBounds.2 hLBounds.1)
            have hRec := ih (p.nodes (id' + 1)).left hLBounds.2 (by omega)
            dsimp at hRec
            rw [hRetNZ hL0] at hRec
            have hEqR : poolDecode (poolInsertAt p fuel (p.nodes (id' + 1)).left k v).1 (fuel + 1) (p.nodes (id' + 1)).right =
                poolDecode p fuel (p.nodes (id' + 1)).right := by
              rcases hNode.2 with h0 | ⟨h1, h2⟩
              · rw [h0]; cases fuel <;> simp [poolDecode]
              · rw [poolDecode_congr_on_subtree p _ (fuel + 1) _ (fun x hx => by
                  have hb := inSubtree_bounds p hWF (fuel + 1) _ x h2 hx
                  apply hFrame x hb.2
                  cases hL : inSubtree p fuel (p.nodes (id' + 1)).left x with
                  | false => rfl
                  | true =>
                    have hLBig : inSubtree p p.nextId (p.nodes (id' + 1)).left x = true := by
                      rw [inSubtree_fuel_indep p hWF p.nextId fuel _ x hLBounds.2 (by omega) (by omega)]
                      exact hL
                    have hRBig : inSubtree p p.nextId (p.nodes (id' + 1)).right x = true := by
                      rw [inSubtree_fuel_indep p hWF p.nextId (fuel + 1) _ x h2 (by omega) (by omega)]
                      exact hx
                    exact False.elim (hDisj (id' + 1) (by omega) hid x hLBig hRBig))]
                exact poolDecode_fuel_indep p hWF (fuel + 1) fuel _ h2 (by omega) (by omega)
            simp only [poolDecode, hNodeUnch, hRec, hEqR]
        · simp only [hLtK, ↓reduceIte]
          by_cases hR0 : (p.nodes (id' + 1)).right = 0
          · simp only [hR0, ↓reduceIte, poolAllocLeaf, poolSetNode]
            let p1 : Pool := Pool.mk p.cap (p.nextId + 1) p.root
              (fun i => if i = id' + 1 then { p.nodes (id' + 1) with right := p.nextId }
                else if i = p.nextId then { key := k, val := v, left := 0, right := 0 }
                else p.nodes i)
            have hNewLeaf : poolDecode p1 (fuel + 1) p.nextId = Tree.node k v .empty .empty := by
              have hNZ : p.nextId ≠ 0 := by have := hWF.1; omega
              cases hN : p.nextId with
              | zero => exact absurd hN hNZ
              | succ m =>
                have hNeSucc : m + 1 ≠ id' + 1 := by omega
                simp only [poolDecode, p1, hN, hNeSucc, ↓reduceIte]
                cases fuel <;> simp [poolDecode]
            have hEqL : poolDecode p1 (fuel + 1) (p.nodes (id' + 1)).left =
                poolDecode p fuel (p.nodes (id' + 1)).left := by
              rcases hNode.1 with h0 | ⟨h1, h2⟩
              · rw [h0]; cases fuel <;> simp [poolDecode]
              · rw [poolDecode_congr_on_subtree p p1 (fuel + 1) _ (fun x hx => by
                  have hb := inSubtree_bounds p hWF (fuel + 1) _ x h2 hx
                  have hNe1 : x ≠ id' + 1 := by omega
                  have hNe2 : x ≠ p.nextId := by omega
                  simp [p1, hNe1, hNe2])]
                exact poolDecode_fuel_indep p hWF (fuel + 1) fuel _ h2 (by omega) (by omega)
            have hEmptyR : poolDecode p fuel 0 = .empty := by cases fuel <;> simp [poolDecode]
            change poolDecode p1 (fuel + 1 + 1) (id' + 1) =
              Tree.node (p.nodes (id' + 1)).key (p.nodes (id' + 1)).val
                (poolDecode p fuel (p.nodes (id' + 1)).left)
                (treeInsert (poolDecode p fuel 0) k v)
            simp only [poolDecode, p1, ↓reduceIte]
            change Tree.node (p.nodes (id' + 1)).key (p.nodes (id' + 1)).val
                (poolDecode p1 (fuel + 1) (p.nodes (id' + 1)).left)
                (poolDecode p1 (fuel + 1) p.nextId) = _
            rw [hNewLeaf, hEqL, hEmptyR]
            rfl
          · simp only [hR0, ↓reduceIte]
            have hRBounds : id' + 1 < (p.nodes (id' + 1)).right ∧ (p.nodes (id' + 1)).right < p.nextId := by
              rcases hNode.2 with hZ | hB
              · exact absurd hZ hR0
              · exact hB
            have hProps := poolInsertAt_props p fuel (p.nodes (id' + 1)).right k v hWF hCap hRBounds.2 (by omega)
            rcases hProps with ⟨_, _, _, hRetNZ, hFrame, _⟩
            have hNodeUnch : (poolInsertAt p fuel (p.nodes (id' + 1)).right k v).1.nodes (id' + 1) = p.nodes (id' + 1) :=
              hFrame (id' + 1) hid (inSubtree_false_of_lt p hWF fuel _ (id' + 1) hRBounds.2 hRBounds.1)
            have hRec := ih (p.nodes (id' + 1)).right hRBounds.2 (by omega)
            dsimp at hRec
            rw [hRetNZ hR0] at hRec
            have hEqL : poolDecode (poolInsertAt p fuel (p.nodes (id' + 1)).right k v).1 (fuel + 1) (p.nodes (id' + 1)).left =
                poolDecode p fuel (p.nodes (id' + 1)).left := by
              rcases hNode.1 with h0 | ⟨h1, h2⟩
              · rw [h0]; cases fuel <;> simp [poolDecode]
              · rw [poolDecode_congr_on_subtree p _ (fuel + 1) _ (fun x hx => by
                  have hb := inSubtree_bounds p hWF (fuel + 1) _ x h2 hx
                  apply hFrame x hb.2
                  cases hR : inSubtree p fuel (p.nodes (id' + 1)).right x with
                  | false => rfl
                  | true =>
                    have hLBig : inSubtree p p.nextId (p.nodes (id' + 1)).left x = true := by
                      rw [inSubtree_fuel_indep p hWF p.nextId (fuel + 1) _ x h2 (by omega) (by omega)]
                      exact hx
                    have hRBig : inSubtree p p.nextId (p.nodes (id' + 1)).right x = true := by
                      rw [inSubtree_fuel_indep p hWF p.nextId fuel _ x hRBounds.2 (by omega) (by omega)]
                      exact hR
                    exact False.elim (hDisj (id' + 1) (by omega) hid x hLBig hRBig))]
                exact poolDecode_fuel_indep p hWF (fuel + 1) fuel _ h2 (by omega) (by omega)
            simp only [poolDecode, hNodeUnch, hRec, hEqL]

/-- Full poolization isomorphism theorem: `poolDecodeRoot (poolInsert p k v) = treeInsert (poolDecodeRoot p) k v`. -/
theorem poolInsert_decode_eq_treeInsert (p : Pool) (k v : Int)
    (hWF : poolWellFormed p) (hDisj : poolTreeDisjoint p) (hCap : p.nextId < p.cap) :
    poolDecodeRoot (poolInsert p k v) = treeInsert (poolDecodeRoot p) k v := by
  have hWF' := poolInsert_preserves_wellFormed p k v hWF hCap
  have hProps := poolInsertAt_props p p.nextId p.root k v hWF hCap hWF.2.2.1 (by omega)
  have hDec := poolInsertAt_decode_eq_treeInsert p p.nextId p.root k v hWF hDisj hCap hWF.2.2.1 (by omega)
  dsimp at hDec
  have hNextLe : (poolInsert p k v).nextId ≤ p.nextId + 1 := by
    change (poolInsertAt p p.nextId p.root k v).1.nextId ≤ p.nextId + 1
    rcases hProps.2.1 with h | h <;> omega
  have hRootLt : (poolInsert p k v).root < (poolInsert p k v).nextId := hWF'.2.2.1
  unfold poolDecodeRoot
  rw [poolDecode_fuel_indep (poolInsert p k v) hWF' (poolInsert p k v).nextId (p.nextId + 1) (poolInsert p k v).root
      hRootLt (by omega) (by omega)]
  have hIgnoreRoot : ∀ f id,
      poolDecode (poolInsert p k v) f id =
      poolDecode (poolInsertAt p p.nextId p.root k v).1 f id := by
    intro f
    induction f with
    | zero => intro id; simp [poolDecode]
    | succ f ihf =>
      intro id
      cases id with
      | zero => simp [poolDecode]
      | succ id' =>
        simp only [poolDecode]
        rw [ihf, ihf]
        rfl
  rw [hIgnoreRoot]
  exact hDec

/-- Looking up a different key `k' ≠ k` on an inductive `Tree` is unaffected by `treeInsert t k v`. -/
theorem treeLookup_treeInsert_ne (t : Tree) (k k' v : Int) (hNe : k' ≠ k) :
    treeLookup (treeInsert t k v) k' = treeLookup t k' := by
  induction t with
  | empty =>
    simp [treeInsert, treeLookup, hNe]
  | node nk nv l r ihl ihr =>
    simp only [treeInsert]
    by_cases hEq : k = nk
    · subst hEq
      simp only [↓reduceIte, treeLookup, hNe]
    · simp only [hEq, ↓reduceIte]
      by_cases hLt : k < nk
      · simp only [hLt, ↓reduceIte, treeLookup]
        split
        · rfl
        · split
          · exact ihl
          · rfl
      · simp only [hLt, ↓reduceIte, treeLookup]
        split
        · rfl
        · split
          · rfl
          · exact ihr

/-- Inserting `(k, v)` into a well-formed disjoint pool leaves lookup of every other key
    `k' ≠ k` completely unchanged (proving zero corruption of sibling/ancestor keys). -/
theorem poolInsert_lookup_other (p : Pool) (k k' v : Int)
    (hWF : poolWellFormed p) (hDisj : poolTreeDisjoint p) (hCap : p.nextId < p.cap)
    (hNe : k' ≠ k) :
    poolLookupRoot (poolInsert p k v) k' = poolLookupRoot p k' := by
  rw [poolLookupRoot_eq_treeLookup, poolLookupRoot_eq_treeLookup]
  rw [poolInsert_decode_eq_treeInsert p k v hWF hDisj hCap]
  exact treeLookup_treeInsert_ne (poolDecodeRoot p) k k' v hNe

end PoolizationIsomorphism


/-! ============================================================================
## Section 4: Tagged Union → Safe `enum` Lifting & `goto cleanup` Equivalence
============================================================================ -/

section TaggedUnionAndGotoCleanup

/-- Lifted ZC safe algebraic `enum` replacing a C discriminant + untagged `union`. -/
inductive SafeExpr where
  | imm   (val : UInt64) : SafeExpr
  | bin   (lhs rhs : UInt32) : SafeExpr
  | unary (child : UInt32) : SafeExpr
  deriving Repr, DecidableEq

/-- C raw tagged union backed by a single shared 64-bit payload slot (`uint64_t`). -/
structure RawTaggedUnion where
  tag     : Nat
  payload : UInt64
  deriving Repr, DecidableEq

/-- C constructors writing each union variant into the shared 64-bit word. -/
def lowerSafeExpr : SafeExpr → RawTaggedUnion
  | .imm v     => { tag := 0, payload := v }
  | .bin l r   => { tag := 1, payload := l.toUInt64 ||| (r.toUInt64 <<< 32) }
  | .unary c   => { tag := 2, payload := c.toUInt64 }

/-- Valid C tagged-union invariant (canonical high-bit zeroing for 32-bit `unary` payload). -/
def ValidTaggedUnion (u : RawTaggedUnion) : Prop :=
  u.tag = 0 ∨ u.tag = 1 ∨ (u.tag = 2 ∧ u.payload.toNat < 2 ^ 32)

/-- Discriminant-guarded lifting from C raw tagged union to safe ZC `enum`. -/
def liftTaggedUnion (u : RawTaggedUnion) : Option SafeExpr :=
  match u.tag with
  | 0 => some (.imm u.payload)
  | 1 => some (.bin u.payload.toUInt32 (u.payload >>> 32).toUInt32)
  | 2 => some (.unary u.payload.toUInt32)
  | _ => none

/-- C discriminant-guarded `switch (u.tag)` projection & evaluation. -/
def evalRawUnion {α : Type}
    (fImm : UInt64 → α) (fBin : UInt32 → UInt32 → α) (fUn : UInt32 → α) (fallback : α)
    (u : RawTaggedUnion) : α :=
  match u.tag with
  | 0 => fImm u.payload
  | 1 => fBin u.payload.toUInt32 (u.payload >>> 32).toUInt32
  | 2 => fUn u.payload.toUInt32
  | _ => fallback

/-- Safe ZC `switch`/`match` evaluation over `SafeExpr`. -/
def evalSafeExpr {α : Type}
    (fImm : UInt64 → α) (fBin : UInt32 → UInt32 → α) (fUn : UInt32 → α) :
    SafeExpr → α
  | .imm v   => fImm v
  | .bin l r => fBin l r
  | .unary c => fUn c

/-- Exact arithmetic value of packing two `UInt32` lanes into a shared `UInt64` union word. -/
theorem u64_pack_u32_pair_toNat (l r : UInt32) :
    (l.toUInt64 ||| (r.toUInt64 <<< 32)).toNat = l.toNat + r.toNat * 2 ^ 32 := by
  have hl : l.toNat < 2 ^ 32 := l.toBitVec.isLt
  have hr : r.toNat < 2 ^ 32 := r.toBitVec.isLt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  have hShiftMod : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [hShiftMod]
  have hl64 : l.toUInt64.toNat = l.toNat := UInt32.toNat_toUInt64 l
  have hr64 : r.toUInt64.toNat = r.toNat := UInt32.toNat_toUInt64 r
  rw [hl64, hr64]
  have hShLt : r.toNat <<< 32 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have hPow : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hPow]
    have hMul : (r.toNat + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right (2 ^ 32) hr
    rw [Nat.succ_mul] at hMul
    omega
  rw [Nat.mod_eq_of_lt hShLt]
  exact nat_lor_shiftLeft_eq_add l.toNat r.toNat 32 hl

/-- Exact bit-packing round-trip for `bin (l, r)` in the shared 64-bit union word:
    low 32 bits recover `l`, high 32 bits recover `r`. -/
theorem u64_pack_u32_pair_low (l r : UInt32) :
    (l.toUInt64 ||| (r.toUInt64 <<< 32)).toUInt32 = l := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (l.toUInt64 ||| (r.toUInt64 <<< 32)).toUInt32.toNat = l.toNat
  rw [UInt64.toNat_toUInt32, u64_pack_u32_pair_toNat]
  have hl : l.toNat < 2 ^ 32 := l.toBitVec.isLt
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

theorem u64_pack_u32_pair_high (l r : UInt32) :
    ((l.toUInt64 ||| (r.toUInt64 <<< 32)) >>> 32).toUInt32 = r := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((l.toUInt64 ||| (r.toUInt64 <<< 32)) >>> 32).toUInt32.toNat = r.toNat
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have hShiftMod : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [hShiftMod, u64_pack_u32_pair_toNat, Nat.shiftRight_eq_div_pow]
  have hl : l.toNat < 2 ^ 32 := l.toBitVec.isLt
  have hr : r.toNat < 2 ^ 32 := r.toBitVec.isLt
  rw [Nat.add_mul_div_right l.toNat r.toNat (Nat.two_pow_pos 32), Nat.div_eq_of_lt hl, Nat.zero_add,
      Nat.mod_eq_of_lt hr]

theorem u64_reconstruct_from_halves (w : UInt64) :
    w.toUInt32.toUInt64 ||| ((w >>> 32).toUInt32.toUInt64 <<< 32) = w := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (w.toUInt32.toUInt64 ||| ((w >>> 32).toUInt32.toUInt64 <<< 32)).toNat = w.toNat
  rw [u64_pack_u32_pair_toNat, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have hShiftMod : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [hShiftMod, Nat.shiftRight_eq_div_pow]
  have hw : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hHiLt : w.toNat / 2 ^ 32 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)]
    have hPow : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    rw [hPow]
    exact hw
  rw [Nat.mod_eq_of_lt hHiLt, Nat.mul_comm (w.toNat / 2 ^ 32) (2 ^ 32), Nat.add_comm]
  exact Nat.div_add_mod w.toNat (2 ^ 32)

/-- Lifting a lowered `SafeExpr` recovers the exact original enum value. -/
theorem lift_lower_tagged_union_roundtrip (e : SafeExpr) :
    liftTaggedUnion (lowerSafeExpr e) = some e := by
  cases e with
  | imm v =>
    rfl
  | bin l r =>
    unfold lowerSafeExpr liftTaggedUnion
    dsimp
    rw [u64_pack_u32_pair_low, u64_pack_u32_pair_high]
    rfl
  | unary c =>
    unfold lowerSafeExpr liftTaggedUnion
    dsimp
    have hc : c.toUInt64.toUInt32 = c := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change c.toUInt64.toUInt32.toNat = c.toNat
      have hcLt : c.toNat < 2 ^ 32 := c.toBitVec.isLt
      rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt hcLt]
    rw [hc]
    rfl

/-- Lowering a lifted valid `RawTaggedUnion` recovers the exact shared 64-bit union word. -/
theorem lower_lift_tagged_union_roundtrip (u : RawTaggedUnion) (hVal : ValidTaggedUnion u) :
    ∀ e, liftTaggedUnion u = some e → lowerSafeExpr e = u := by
  intro e hLift
  cases u with
  | mk tag payload =>
    dsimp [ValidTaggedUnion] at hVal
    rcases hVal with h0 | h1 | ⟨h2, hLt⟩
    · subst h0
      simp only [liftTaggedUnion, Option.some.injEq] at hLift
      subst hLift
      rfl
    · subst h1
      simp only [liftTaggedUnion, Option.some.injEq] at hLift
      subst hLift
      unfold lowerSafeExpr
      dsimp
      rw [u64_reconstruct_from_halves]
    · subst h2
      simp only [liftTaggedUnion, Option.some.injEq] at hLift
      subst hLift
      have hBack : payload.toUInt32.toUInt64 = payload := by
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        change payload.toUInt32.toUInt64.toNat = payload.toNat
        rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hLt]
      unfold lowerSafeExpr
      dsimp
      rw [hBack]

/-- Flagship Section 4A theorem: discriminant-guarded C union projection agrees identically
    with safe ZC algebraic `enum` `match` on all valid `(tag, payload)` states. -/
theorem tagged_union_eval_eq_safe_enum {α : Type}
    (fImm : UInt64 → α) (fBin : UInt32 → UInt32 → α) (fUn : UInt32 → α) (fallback : α)
    (u : RawTaggedUnion) (hVal : ValidTaggedUnion u) :
    ∃ e, liftTaggedUnion u = some e ∧
         evalRawUnion fImm fBin fUn fallback u = evalSafeExpr fImm fBin fUn e := by
  cases u with
  | mk tag payload =>
    dsimp [ValidTaggedUnion] at hVal
    rcases hVal with h0 | h1 | ⟨h2, _⟩
    · subst h0
      exact ⟨.imm payload, rfl, rfl⟩
    · subst h1
      exact ⟨.bin payload.toUInt32 (payload >>> 32).toUInt32, rfl, rfl⟩
    · subst h2
      exact ⟨.unary payload.toUInt32, rfl, rfl⟩

/-- Lowering a safe `SafeExpr` into a shared 64-bit C union word and evaluating via
    discriminant-guarded C switch yields the exact same result as safe ZC `match`. -/
theorem evalRawUnion_lowerSafeExpr_eq_evalSafeExpr {α : Type}
    (fImm : UInt64 → α) (fBin : UInt32 → UInt32 → α) (fUn : UInt32 → α) (fallback : α)
    (e : SafeExpr) :
    evalRawUnion fImm fBin fUn fallback (lowerSafeExpr e) = evalSafeExpr fImm fBin fUn e := by
  cases e with
  | imm v => rfl
  | bin l r =>
    unfold lowerSafeExpr evalRawUnion evalSafeExpr
    dsimp
    rw [u64_pack_u32_pair_low, u64_pack_u32_pair_high]
    rfl
  | unary c =>
    unfold lowerSafeExpr evalRawUnion evalSafeExpr
    dsimp
    have hc : c.toUInt64.toUInt32 = c := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change c.toUInt64.toUInt32.toNat = c.toNat
      have hcLt : c.toNat < 2 ^ 32 := c.toBitVec.isLt
      rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt hcLt]
    rw [hc]
    rfl

/-- Fail-closed safety: any invalid discriminant (`tag ≥ 3`) is rejected with `none`. -/
theorem tagged_union_invalid_tag_rejected (u : RawTaggedUnion) (hBad : 3 ≤ u.tag) :
    liftTaggedUnion u = none := by
  cases u with
  | mk tag payload =>
    dsimp at hBad
    match tag with
    | 0 | 1 | 2 => omega
    | _ + 3 => rfl

/-! ### Part 4B: `goto cleanup` Early-Exit CFG State Machine ↔ Structured Early-Return + Cleanup -/

/-- Control-flow graph labels for a C function using `goto cleanup;`. -/
inductive CfgLabel where
  | stage (idx : Nat) : CfgLabel
  | cleanup           : CfgLabel
  | done              : CfgLabel
  deriving Repr, DecidableEq

/-- Execution state of the `goto cleanup` CFG machine. -/
structure CfgState (S R : Type) where
  pc         : CfgLabel
  st         : S
  ret        : Option R
  cleanupRan : Bool
  deriving Repr, DecidableEq

/-- Single-step operational semantics of C `goto cleanup`:
    - On stage `idx < stages.length`:
      - `Sum.inl s'` → proceed to `stage (idx + 1)`
      - `Sum.inr (s', e)` → record `errVal e` and `goto cleanup`!
    - On `idx ≥ stages.length`: all stages succeeded → record `okVal st` and fall through to `cleanup`.
    - On `cleanup`: run `cleanupFn`, mark `cleanupRan := true`, transition to `done`. -/
def cfgStep {S E R : Type}
    (stages : List (S → Sum S (S × E)))
    (cleanupFn : S → S) (okVal : S → R) (errVal : E → R)
    (cs : CfgState S R) : CfgState S R :=
  match cs.pc with
  | .stage idx =>
    match stages[idx]? with
    | some fn =>
      match fn cs.st with
      | Sum.inl s'      => { cs with pc := .stage (idx + 1), st := s' }
      | Sum.inr (s', e) => { cs with pc := .cleanup, st := s', ret := some (errVal e) }
    | none =>
      { cs with pc := .cleanup, ret := some (okVal cs.st) }
  | .cleanup =>
    { cs with pc := .done, st := cleanupFn cs.st, cleanupRan := true }
  | .done => cs

/-- Run the `goto cleanup` CFG state machine for `fuel` steps. -/
def cfgRun {S E R : Type}
    (stages : List (S → Sum S (S × E)))
    (cleanupFn : S → S) (okVal : S → R) (errVal : E → R) :
    Nat → CfgState S R → CfgState S R
  | 0, cs => cs
  | fuel + 1, cs => cfgRun stages cleanupFn okVal errVal fuel (cfgStep stages cleanupFn okVal errVal cs)

/-- Lifted ZC structured stage pipeline with short-circuiting early-return. -/
def runStages {S E : Type} : List (S → Sum S (S × E)) → S → Sum S (S × E)
  | [], s => Sum.inl s
  | fn :: rest, s =>
    match fn s with
    | Sum.inl s'      => runStages rest s'
    | Sum.inr (s', e) => Sum.inr (s', e)

/-- Lifted ZC structured function with guaranteed cleanup (`defer` / post-match cleanup). -/
def structuredExec {S E R : Type}
    (stages : List (S → Sum S (S × E)))
    (cleanupFn : S → S) (okVal : S → R) (errVal : E → R)
    (s0 : S) : S × R :=
  match runStages stages s0 with
  | Sum.inl sEnd    => (cleanupFn sEnd, okVal sEnd)
  | Sum.inr (sErr, e) => (cleanupFn sErr, errVal e)

theorem cfgRun_done_fixed {S E R : Type}
    (stages : List (S → Sum S (S × E)))
    (cleanupFn : S → S) (okVal : S → R) (errVal : E → R)
    (fuel : Nat) (s : S) (r : Option R) (c : Bool) :
    cfgRun stages cleanupFn okVal errVal fuel { pc := .done, st := s, ret := r, cleanupRan := c } =
    { pc := .done, st := s, ret := r, cleanupRan := c } := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simpa [cfgRun, cfgStep] using ih

theorem cfgRun_from_cleanup {S E R : Type}
    (stages : List (S → Sum S (S × E)))
    (cleanupFn : S → S) (okVal : S → R) (errVal : E → R)
    (fuel : Nat) (hFuel : 1 ≤ fuel) (s : S) (r : Option R) (c : Bool) :
    cfgRun stages cleanupFn okVal errVal fuel { pc := .cleanup, st := s, ret := r, cleanupRan := c } =
    { pc := .done, st := cleanupFn s, ret := r, cleanupRan := true } := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
    simp only [cfgRun, cfgStep]
    exact cfgRun_done_fixed stages cleanupFn okVal errVal fuel' (cleanupFn s) r true

/-- Generalized suffix simulation: starting the CFG machine at `stage (prefixLen)` over
    `pfx ++ suffix` yields the exact same final state, return value, and `cleanupRan = true`
    as `structuredExec suffix`. -/
theorem goto_cleanup_suffix_eq_structured {S E R : Type}
    (pfx suffix : List (S → Sum S (S × E)))
    (cleanupFn : S → S) (okVal : S → R) (errVal : E → R) :
    ∀ fuel s0, suffix.length + 2 ≤ fuel →
      cfgRun (pfx ++ suffix) cleanupFn okVal errVal fuel
        { pc := .stage pfx.length, st := s0, ret := none, cleanupRan := false } =
      let res := structuredExec suffix cleanupFn okVal errVal s0
      { pc := .done, st := res.1, ret := some res.2, cleanupRan := true } := by
  induction suffix generalizing pfx with
  | nil =>
    intro fuel s0 hFuel
    cases fuel with
    | zero => omega
    | succ fuel1 =>
      have hNone : (pfx ++ ([] : List (S → Sum S (S × E))))[pfx.length]? = none := by
        simp
      simp only [cfgRun, cfgStep, hNone, structuredExec, runStages]
      exact cfgRun_from_cleanup (pfx ++ []) cleanupFn okVal errVal fuel1 (by omega) s0 (some (okVal s0)) false
  | cons fn rest ih =>
    intro fuel s0 hFuel
    cases fuel with
    | zero => omega
    | succ fuel1 =>
      have hLookup : (pfx ++ fn :: rest)[pfx.length]? = some fn := by
        simp
      simp only [cfgRun, cfgStep, hLookup, structuredExec, runStages]
      cases hStep : fn s0 with
      | inl s1 =>
        have hAssoc : pfx ++ fn :: rest = (pfx ++ [fn]) ++ rest := by simp
        have hLen : pfx.length + 1 = (pfx ++ [fn]).length := by simp
        rw [hAssoc, hLen]
        have hRec := ih (pfx ++ [fn]) fuel1 s1 (by simp at hFuel; omega)
        simpa [structuredExec] using hRec
      | inr pErr =>
        rcases pErr with ⟨sErr, e⟩
        exact cfgRun_from_cleanup (pfx ++ fn :: rest) cleanupFn okVal errVal fuel1 (by omega) sErr (some (errVal e)) false

/-- Flagship Section 4B theorem: full `goto cleanup` CFG execution equals structured
    early-return + cleanup execution on ALL stage lists and NEVER skips cleanup on either
    normal or error exit paths. -/
theorem goto_cleanup_eq_structured {S E R : Type}
    (stages : List (S → Sum S (S × E)))
    (cleanupFn : S → S) (okVal : S → R) (errVal : E → R)
    (s0 : S) (fuel : Nat) (hFuel : stages.length + 2 ≤ fuel) :
    let final := cfgRun stages cleanupFn okVal errVal fuel
      { pc := .stage 0, st := s0, ret := none, cleanupRan := false }
    let res := structuredExec stages cleanupFn okVal errVal s0
    final.pc = .done ∧
    final.cleanupRan = true ∧
    final.st = res.1 ∧
    final.ret = some res.2 := by
  have h := goto_cleanup_suffix_eq_structured [] stages cleanupFn okVal errVal fuel s0 hFuel
  simp only [List.nil_append, List.length_nil] at h
  dsimp
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Resource-release corollary: if `cleanupFn` releases a held resource (`acquired := false`),
    then on EVERY path (normal completion or early `goto cleanup` error at any stage),
    the resource is guaranteed released (`acquired = false`) upon return. -/
theorem goto_cleanup_releases_resource {E R : Type}
    (stages : List (Bool → Sum Bool (Bool × E)))
    (okVal : Bool → R) (errVal : E → R) (initHeld : Bool) :
    let final := cfgRun stages (fun _ => false) okVal errVal (stages.length + 2)
      { pc := .stage 0, st := initHeld, ret := none, cleanupRan := false }
    final.st = false ∧ final.cleanupRan = true := by
  have h := goto_cleanup_eq_structured stages (fun _ => false) okVal errVal initHeld (stages.length + 2) (Nat.le_refl _)
  rcases h with ⟨_, hClean, hSt, _⟩
  refine ⟨?_, hClean⟩
  rw [hSt]
  unfold structuredExec
  cases runStages stages initHeld <;> rfl

/-- Early-exit short-circuiting: when stage `0` fails (`fn s0 = Sum.inr (sErr, e)`), `goto cleanup`
    skips ALL remaining stages `rest` and finishes in exactly 2 steps with `cleanupFn sErr`. -/
theorem goto_cleanup_early_exit_short_circuits {S E R : Type}
    (fn : S → Sum S (S × E)) (rest : List (S → Sum S (S × E)))
    (cleanupFn : S → S) (okVal : S → R) (errVal : E → R)
    (s0 sErr : S) (e : E) (hFail : fn s0 = Sum.inr (sErr, e)) :
    cfgRun (fn :: rest) cleanupFn okVal errVal 2
      { pc := .stage 0, st := s0, ret := none, cleanupRan := false } =
    { pc := .done, st := cleanupFn sErr, ret := some (errVal e), cleanupRan := true } := by
  simp [cfgRun, cfgStep, hFail]

end TaggedUnionAndGotoCleanup


/-! ============================================================================
## Section 5: Unsigned Modular Wraparound Preservation (C `uint32_t`/`uint64_t` ↔ ZC `+%`/`-%`/`*%`)
============================================================================ -/

section UnsignedModularWraparound

def U32_MOD : Nat := 2 ^ 32
def U64_MOD : Nat := 2 ^ 64

/-- ZC wrapping 32-bit unsigned arithmetic (`+%`, `-%`, `*%`). -/
def u32Add (a b : Nat) : Nat := (a + b) % U32_MOD
def u32Sub (a b : Nat) : Nat := (a % U32_MOD + (U32_MOD - b % U32_MOD)) % U32_MOD
def u32Mul (a b : Nat) : Nat := (a * b) % U32_MOD

/-- ZC wrapping 64-bit unsigned arithmetic (`+%`, `-%`, `*%`). -/
def u64Add (a b : Nat) : Nat := (a + b) % U64_MOD
def u64Sub (a b : Nat) : Nat := (a % U64_MOD + (U64_MOD - b % U64_MOD)) % U64_MOD
def u64Mul (a b : Nat) : Nat := (a * b) % U64_MOD

/-- 32-bit left rotation (`(x << r) | (x >> (32 - r))` on `u32`, used in ChaCha20 ARX). -/
def rotl32 (x r : Nat) : Nat :=
  let x32 := x % U32_MOD
  ((x32 <<< r) % U32_MOD) ||| (x32 >>> (32 - r))

/-! ### Part 5A: Modulo-2^32 Ring Congruence & Machine `UInt32` Refinement -/

theorem u32Add_congr (a a' b b' : Nat)
    (ha : a % U32_MOD = a' % U32_MOD) (hb : b % U32_MOD = b' % U32_MOD) :
    u32Add a b = u32Add a' b' := by
  unfold u32Add
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem u32Sub_congr (a a' b b' : Nat)
    (ha : a % U32_MOD = a' % U32_MOD) (hb : b % U32_MOD = b' % U32_MOD) :
    u32Sub a b = u32Sub a' b' := by
  unfold u32Sub
  rw [ha, hb]

theorem u32Mul_congr (a a' b b' : Nat)
    (ha : a % U32_MOD = a' % U32_MOD) (hb : b % U32_MOD = b' % U32_MOD) :
    u32Mul a b = u32Mul a' b' := by
  unfold u32Mul
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

theorem u32Add_sub_cancel (a b : Nat) :
    u32Sub (u32Add a b) b = a % U32_MOD := by
  unfold u32Sub u32Add U32_MOD
  omega

theorem u32Sub_add_cancel (a b : Nat) :
    u32Add (u32Sub a b) b = a % U32_MOD := by
  unfold u32Add u32Sub U32_MOD
  omega

theorem u32_ring_dist (a b c : Nat) :
    u32Mul a (u32Add b c) = u32Add (u32Mul a b) (u32Mul a c) := by
  unfold u32Mul u32Add
  rw [Nat.mul_mod a ((b + c) % U32_MOD) U32_MOD, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_add]
  rw [Nat.add_mod (a * b % U32_MOD) (a * c % U32_MOD) U32_MOD, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

theorem u32Add_eq_uint32 (a b : UInt32) :
    (a + b).toNat = u32Add a.toNat b.toNat := by
  unfold u32Add U32_MOD
  exact UInt32.toNat_add a b

theorem u32Sub_eq_uint32 (a b : UInt32) :
    (a - b).toNat = u32Sub a.toNat b.toNat := by
  unfold u32Sub U32_MOD
  have hSub := UInt32.toNat_sub a b
  have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  rw [hSub]
  omega

theorem u32Mul_eq_uint32 (a b : UInt32) :
    (a * b).toNat = u32Mul a.toNat b.toNat := by
  unfold u32Mul U32_MOD
  exact UInt32.toNat_mul a b

/-! ### Part 5B: Modulo-2^64 Ring Congruence & Machine `UInt64` Refinement -/

theorem u64Add_congr (a a' b b' : Nat)
    (ha : a % U64_MOD = a' % U64_MOD) (hb : b % U64_MOD = b' % U64_MOD) :
    u64Add a b = u64Add a' b' := by
  unfold u64Add
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem u64Sub_congr (a a' b b' : Nat)
    (ha : a % U64_MOD = a' % U64_MOD) (hb : b % U64_MOD = b' % U64_MOD) :
    u64Sub a b = u64Sub a' b' := by
  unfold u64Sub
  rw [ha, hb]

theorem u64Mul_congr (a a' b b' : Nat)
    (ha : a % U64_MOD = a' % U64_MOD) (hb : b % U64_MOD = b' % U64_MOD) :
    u64Mul a b = u64Mul a' b' := by
  unfold u64Mul
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

theorem u64Add_sub_cancel (a b : Nat) :
    u64Sub (u64Add a b) b = a % U64_MOD := by
  unfold u64Sub u64Add U64_MOD
  omega

theorem u64Sub_add_cancel (a b : Nat) :
    u64Add (u64Sub a b) b = a % U64_MOD := by
  unfold u64Add u64Sub U64_MOD
  omega

theorem u64_ring_dist (a b c : Nat) :
    u64Mul a (u64Add b c) = u64Add (u64Mul a b) (u64Mul a c) := by
  unfold u64Mul u64Add
  rw [Nat.mul_mod a ((b + c) % U64_MOD) U64_MOD, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_add]
  rw [Nat.add_mod (a * b % U64_MOD) (a * c % U64_MOD) U64_MOD, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

theorem u64Add_eq_uint64 (a b : UInt64) :
    (a + b).toNat = u64Add a.toNat b.toNat := by
  unfold u64Add U64_MOD
  exact UInt64.toNat_add a b

theorem u64Sub_eq_uint64 (a b : UInt64) :
    (a - b).toNat = u64Sub a.toNat b.toNat := by
  unfold u64Sub U64_MOD
  have hSub := UInt64.toNat_sub a b
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  rw [hSub]
  omega

theorem u64Mul_eq_uint64 (a b : UInt64) :
    (a * b).toNat = u64Mul a.toNat b.toNat := by
  unfold u64Mul U64_MOD
  exact UInt64.toNat_mul a b

/-! ### Part 5C: 32-Bit ChaCha20 Rotation (`rotl32`) Arithmetic & Invertibility -/

/-- Exact arithmetic decomposition of `rotl32 x r` for all `0 < r < 32`:
    splitting `x % 2^32 = hi * 2^(32 - r) + lo` yields `rotl32 x r = lo * 2^r + hi`. -/
theorem rotl32_eq_add (x r : Nat) (_hr1 : 0 < r) (hr2 : r < 32) :
    rotl32 x r = ((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r + (x % U32_MOD) / 2 ^ (32 - r) := by
  unfold rotl32
  dsimp
  have hx32 : x % U32_MOD < 2 ^ 32 := Nat.mod_lt x (Nat.two_pow_pos 32)
  have hPow32 : U32_MOD = 2 ^ (32 - r) * 2 ^ r := by
    unfold U32_MOD
    rw [← Nat.pow_add]
    congr 1
    omega
  have hLeft : ((x % U32_MOD) <<< r) % U32_MOD = ((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r := by
    rw [Nat.shiftLeft_eq, hPow32, Nat.mul_mod_mul_right]
  have hRight : (x % U32_MOD) >>> (32 - r) = (x % U32_MOD) / 2 ^ (32 - r) :=
    Nat.shiftRight_eq_div_pow (x % U32_MOD) (32 - r)
  have hRightLt : (x % U32_MOD) / 2 ^ (32 - r) < 2 ^ r := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (32 - r))]
    rw [Nat.mul_comm, ← hPow32]
    exact hx32
  rw [hLeft, hRight, Nat.or_comm]
  have hShift : ((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r = ((x % U32_MOD) % 2 ^ (32 - r)) <<< r :=
    (Nat.shiftLeft_eq _ _).symm
  calc
    (x % U32_MOD) / 2 ^ (32 - r) ||| ((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r
      = (x % U32_MOD) / 2 ^ (32 - r) ||| ((x % U32_MOD) % 2 ^ (32 - r)) <<< r := by rw [hShift]
    _ = (x % U32_MOD) / 2 ^ (32 - r) + ((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r :=
        nat_lor_shiftLeft_eq_add _ _ r hRightLt
    _ = ((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r + (x % U32_MOD) / 2 ^ (32 - r) := Nat.add_comm _ _

/-- Range bound: `rotl32 x r < 2^32` for all `x` and `0 < r < 32`. -/
theorem rotl32_lt_pow32 (x r : Nat) (hr1 : 0 < r) (hr2 : r < 32) :
    rotl32 x r < U32_MOD := by
  rw [rotl32_eq_add x r hr1 hr2]
  have hx32 : x % U32_MOD < 2 ^ 32 := Nat.mod_lt x (Nat.two_pow_pos 32)
  have hPow32 : U32_MOD = 2 ^ (32 - r) * 2 ^ r := by
    unfold U32_MOD
    rw [← Nat.pow_add]
    congr 1
    omega
  have hLo : (x % U32_MOD) % 2 ^ (32 - r) < 2 ^ (32 - r) :=
    Nat.mod_lt (x % U32_MOD) (Nat.two_pow_pos (32 - r))
  have hHi : (x % U32_MOD) / 2 ^ (32 - r) < 2 ^ r := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (32 - r))]
    rw [Nat.mul_comm, ← hPow32]
    exact hx32
  have hMulLe : ((x % U32_MOD) % 2 ^ (32 - r) + 1) * 2 ^ r ≤ 2 ^ (32 - r) * 2 ^ r :=
    Nat.mul_le_mul_right (2 ^ r) hLo
  rw [Nat.succ_mul] at hMulLe
  have hLtProd : ((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r + (x % U32_MOD) / 2 ^ (32 - r) < 2 ^ (32 - r) * 2 ^ r := by
    omega
  calc
    ((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r + (x % U32_MOD) / 2 ^ (32 - r)
      < 2 ^ (32 - r) * 2 ^ r := hLtProd
    _ = U32_MOD := hPow32.symm

/-- Flagship Section 5 theorem: 32-bit ChaCha20 rotation is strictly invertible for ALL
    `x : Nat` and ALL `0 < r < 32`: `rotl32 (rotl32 x r) (32 - r) = x % 2^32`. -/
theorem rotl32_rotl32_inv (x r : Nat) (hr1 : 0 < r) (hr2 : r < 32) :
    rotl32 (rotl32 x r) (32 - r) = x % 2 ^ 32 := by
  have hr1' : 0 < 32 - r := by omega
  have hr2' : 32 - r < 32 := by omega
  have hLt := rotl32_lt_pow32 x r hr1 hr2
  rw [rotl32_eq_add (rotl32 x r) (32 - r) hr1' hr2']
  have hModSelf : rotl32 x r % U32_MOD = rotl32 x r := Nat.mod_eq_of_lt hLt
  have hSub : 32 - (32 - r) = r := by omega
  rw [hModSelf, hSub, rotl32_eq_add x r hr1 hr2]
  have hx32 : x % U32_MOD < 2 ^ 32 := Nat.mod_lt x (Nat.two_pow_pos 32)
  have hPow32 : U32_MOD = 2 ^ (32 - r) * 2 ^ r := by
    unfold U32_MOD
    rw [← Nat.pow_add]
    congr 1
    omega
  have hHiLt : (x % U32_MOD) / 2 ^ (32 - r) < 2 ^ r := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (32 - r))]
    rw [Nat.mul_comm, ← hPow32]
    exact hx32
  have hModR : (((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r + (x % U32_MOD) / 2 ^ (32 - r)) % 2 ^ r =
      (x % U32_MOD) / 2 ^ (32 - r) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hHiLt]
  have hDivR : (((x % U32_MOD) % 2 ^ (32 - r)) * 2 ^ r + (x % U32_MOD) / 2 ^ (32 - r)) / 2 ^ r =
      (x % U32_MOD) % 2 ^ (32 - r) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hHiLt, Nat.zero_add]
  rw [hModR, hDivR]
  have hRecon : 2 ^ (32 - r) * ((x % U32_MOD) / 2 ^ (32 - r)) + (x % U32_MOD) % 2 ^ (32 - r) = x % U32_MOD :=
    Nat.div_add_mod (x % U32_MOD) (2 ^ (32 - r))
  rw [Nat.mul_comm ((x % U32_MOD) / 2 ^ (32 - r)) (2 ^ (32 - r)), hRecon]
  rfl

/-- Exact refinement between arithmetic `rotl32` and Lean's machine `UInt32` ChaCha20 rotation. -/
theorem rotl32_eq_uint32 (x : UInt32) (r : Nat) (_hr1 : 0 < r) (hr2 : r < 32) :
    rotl32 x.toNat r = ((x <<< UInt32.ofNat r) ||| (x >>> UInt32.ofNat (32 - r))).toNat := by
  unfold rotl32 U32_MOD
  dsimp
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  rw [Nat.mod_eq_of_lt hx]
  have hOfR : (UInt32.ofNat r).toNat = r := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : r < 2 ^ 32)]
  have hOfSR : (UInt32.ofNat (32 - r)).toNat = 32 - r := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 32 - r < 2 ^ 32)]
  have hr32 : r % 32 = r := Nat.mod_eq_of_lt hr2
  have hsr32 : (32 - r) % 32 = 32 - r := Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, hOfR, hOfSR, hr32, hsr32]

/-- ChaCha20 ARX step (`a' = a +% b; d' = rotl32(d ^^^ a', r)`) is strictly invertible
    over machine `UInt32` for every ChaCha20 shift `0 < r < 32` (covering `16, 12, 8, 7`). -/
theorem chacha_arx_step_invertible (a b d : UInt32) (r : Nat) (hr1 : 0 < r) (hr2 : r < 32) :
    let a' := a + b
    let d' := (d ^^^ a') <<< UInt32.ofNat r ||| (d ^^^ a') >>> UInt32.ofNat (32 - r)
    let dBack := ((d' <<< UInt32.ofNat (32 - r) ||| d' >>> UInt32.ofNat r) ^^^ a')
    a' - b = a ∧ dBack = d := by
  intro a' d' dBack
  refine ⟨?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (a + b - b).toNat = a.toNat
    rw [u32Sub_eq_uint32, u32Add_eq_uint32, u32Add_sub_cancel]
    exact Nat.mod_eq_of_lt a.toBitVec.isLt
  · apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have hRot1 : d'.toNat = rotl32 (d ^^^ a').toNat r :=
      (rotl32_eq_uint32 (d ^^^ a') r hr1 hr2).symm
    have hr1' : 0 < 32 - r := by omega
    have hr2' : 32 - r < 32 := by omega
    have hSub : 32 - (32 - r) = r := by omega
    have hRot2 : (d' <<< UInt32.ofNat (32 - r) ||| d' >>> UInt32.ofNat r).toNat =
        rotl32 d'.toNat (32 - r) := by
      have h := rotl32_eq_uint32 d' (32 - r) hr1' hr2'
      rw [hSub] at h
      exact h.symm
    have hUnrot : (d' <<< UInt32.ofNat (32 - r) ||| d' >>> UInt32.ofNat r) = d ^^^ a' := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (d' <<< UInt32.ofNat (32 - r) ||| d' >>> UInt32.ofNat r).toNat = (d ^^^ a').toNat
      have hdaLt : (d ^^^ a').toNat < 2 ^ 32 := (d ^^^ a').toBitVec.isLt
      rw [hRot2, hRot1, rotl32_rotl32_inv _ r hr1 hr2, Nat.mod_eq_of_lt hdaLt]
    change (((d' <<< UInt32.ofNat (32 - r) ||| d' >>> UInt32.ofNat r) ^^^ a')).toNat = d.toNat
    rw [hUnrot]
    have hXor : (d ^^^ a') ^^^ a' = d := by
      apply UInt32.eq_of_toBitVec_eq
      simp only [UInt32.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hXor]

end UnsignedModularWraparound

end ZcvidCLiftCert

/-! ============================================================================
## 100% `#print axioms` Audit Across EVERY Declared Theorem
============================================================================ -/

-- Section 1: Affine Pointer Cursor Lifting
#print axioms ZcvidCLiftCert.cursorAdvance_closed_form
#print axioms ZcvidCLiftCert.cursor_step_in_bounds
#print axioms ZcvidCLiftCert.cursor_window_in_bounds
#print axioms ZcvidCLiftCert.cursor_disjoint_of_nonoverlap
#print axioms ZcvidCLiftCert.cursorCopyLoop_eq_sliceCopyFrom
#print axioms ZcvidCLiftCert.cursor_copy_eq_slice_copy
#print axioms ZcvidCLiftCert.sliceCopyFrom_preserves_outside
#print axioms ZcvidCLiftCert.sliceCopyFrom_pointwise_disjoint
#print axioms ZcvidCLiftCert.sliceCopy_pointwise_disjoint
#print axioms ZcvidCLiftCert.overlap_clobbers_src_without_disjointness

-- Section 2: Unaligned Wire Cast Lifting
#print axioms ZcvidCLiftCert.nat_lor_shiftLeft_eq_add
#print axioms ZcvidCLiftCert.nat_and_255_eq_mod_256
#print axioms ZcvidCLiftCert.writeU32LE_eq_div_mod
#print axioms ZcvidCLiftCert.writeU32LE_bytes_lt_256
#print axioms ZcvidCLiftCert.readU32LE_eq_polyU32LE
#print axioms ZcvidCLiftCert.readU32LE_lt_pow32
#print axioms ZcvidCLiftCert.readU32LE_writeU32LE_roundtrip
#print axioms ZcvidCLiftCert.writeU32LE_readU32LE_roundtrip
#print axioms ZcvidCLiftCert.readU32LEBuf_unaligned_eq_poly

-- Section 3: Pointer-Graph `malloc` -> Typed `NodeId` Poolization Isomorphism
#print axioms ZcvidCLiftCert.poolEmpty_wellFormed
#print axioms ZcvidCLiftCert.poolEmpty_disjoint
#print axioms ZcvidCLiftCert.poolLookup_eq_treeLookup
#print axioms ZcvidCLiftCert.poolDecode_fuel_indep
#print axioms ZcvidCLiftCert.poolLookup_fuel_indep
#print axioms ZcvidCLiftCert.poolLookupRoot_eq_treeLookup
#print axioms ZcvidCLiftCert.inSubtree_fuel_indep
#print axioms ZcvidCLiftCert.inSubtree_bounds
#print axioms ZcvidCLiftCert.poolInsertAt_props
#print axioms ZcvidCLiftCert.poolInsert_preserves_wellFormed
#print axioms ZcvidCLiftCert.poolLookup_no_oob
#print axioms ZcvidCLiftCert.poolInsert_no_oob
#print axioms ZcvidCLiftCert.inSubtree_false_of_lt
#print axioms ZcvidCLiftCert.poolInsertAt_lookup_self
#print axioms ZcvidCLiftCert.poolInsert_lookup_self
#print axioms ZcvidCLiftCert.poolDecode_congr_on_subtree
#print axioms ZcvidCLiftCert.poolInsertAt_topo_shape
#print axioms ZcvidCLiftCert.inSubtree_eq_of_same_links
#print axioms ZcvidCLiftCert.inSubtree_after_single_leaf
#print axioms ZcvidCLiftCert.poolInsert_preserves_disjoint
#print axioms ZcvidCLiftCert.poolInsertAt_root_unchanged
#print axioms ZcvidCLiftCert.poolInsertAt_decode_eq_treeInsert
#print axioms ZcvidCLiftCert.poolInsert_decode_eq_treeInsert
#print axioms ZcvidCLiftCert.treeLookup_treeInsert_ne
#print axioms ZcvidCLiftCert.poolInsert_lookup_other

-- Section 4: Tagged Union -> Safe `enum` Lifting & `goto cleanup` Equivalence
#print axioms ZcvidCLiftCert.u64_pack_u32_pair_toNat
#print axioms ZcvidCLiftCert.u64_pack_u32_pair_low
#print axioms ZcvidCLiftCert.u64_pack_u32_pair_high
#print axioms ZcvidCLiftCert.u64_reconstruct_from_halves
#print axioms ZcvidCLiftCert.lift_lower_tagged_union_roundtrip
#print axioms ZcvidCLiftCert.lower_lift_tagged_union_roundtrip
#print axioms ZcvidCLiftCert.tagged_union_eval_eq_safe_enum
#print axioms ZcvidCLiftCert.evalRawUnion_lowerSafeExpr_eq_evalSafeExpr
#print axioms ZcvidCLiftCert.tagged_union_invalid_tag_rejected
#print axioms ZcvidCLiftCert.cfgRun_done_fixed
#print axioms ZcvidCLiftCert.cfgRun_from_cleanup
#print axioms ZcvidCLiftCert.goto_cleanup_suffix_eq_structured
#print axioms ZcvidCLiftCert.goto_cleanup_eq_structured
#print axioms ZcvidCLiftCert.goto_cleanup_releases_resource
#print axioms ZcvidCLiftCert.goto_cleanup_early_exit_short_circuits

-- Section 5: Unsigned Modular Wraparound Preservation & ChaCha20 Rotation
#print axioms ZcvidCLiftCert.u32Add_congr
#print axioms ZcvidCLiftCert.u32Sub_congr
#print axioms ZcvidCLiftCert.u32Mul_congr
#print axioms ZcvidCLiftCert.u32Add_sub_cancel
#print axioms ZcvidCLiftCert.u32Sub_add_cancel
#print axioms ZcvidCLiftCert.u32_ring_dist
#print axioms ZcvidCLiftCert.u32Add_eq_uint32
#print axioms ZcvidCLiftCert.u32Sub_eq_uint32
#print axioms ZcvidCLiftCert.u32Mul_eq_uint32
#print axioms ZcvidCLiftCert.u64Add_congr
#print axioms ZcvidCLiftCert.u64Sub_congr
#print axioms ZcvidCLiftCert.u64Mul_congr
#print axioms ZcvidCLiftCert.u64Add_sub_cancel
#print axioms ZcvidCLiftCert.u64Sub_add_cancel
#print axioms ZcvidCLiftCert.u64_ring_dist
#print axioms ZcvidCLiftCert.u64Add_eq_uint64
#print axioms ZcvidCLiftCert.u64Sub_eq_uint64
#print axioms ZcvidCLiftCert.u64Mul_eq_uint64
#print axioms ZcvidCLiftCert.rotl32_eq_add
#print axioms ZcvidCLiftCert.rotl32_lt_pow32
#print axioms ZcvidCLiftCert.rotl32_rotl32_inv
#print axioms ZcvidCLiftCert.rotl32_eq_uint32
#print axioms ZcvidCLiftCert.chacha_arx_step_invertible
