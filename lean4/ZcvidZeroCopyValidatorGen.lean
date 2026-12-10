/-!
# Formally Certified Lean 4 → C11 Generator of Single-Pass O(N) Zero-Copy Validators

Problem #7 (Category 3 — Verification & Maths) in pure Lean 4.36.0 Core
(ZERO Mathlib dependencies, ZERO custom axioms):

1. **Declarative Schema AST (`Schema`)**:
   - Packed structs with explicit byte alignment (`align` power of two),
   - Variable-size tagged variants (`VariantSpec` with fixed fields, optional inline
     variable-length DAG reference arrays `varDagRefs`, and optional inline
     variable-length aligned payloads `varBytes`),
   - Typed relative offset references (`dagRef` with `(rel_off : i32, target_idx : u32)`),
   - Nonlinear DAG links (arbitrary fan-in / diamond sharing, variable fan-out),
   - Cross-pool references (`crossRef` with `(rel_off : i32, aux_idx : u32)`) into
     a secondary typed variable-size pool (`auxPool`) with tag bitmask enforcement.

2. **Formal Byte-Buffer Validity Semantics (`ValidBuffer`)**:
   - (a) Zero out-of-bounds reads/offsets (`0 ≤ off` and `off + size ≤ buf.size`,
         plus overflow-free 64-bit widened relative offset arithmetic),
   - (b) Alignment constraints on every directory, pool, record, and field,
   - (c) Zero interval overlap / variant type aliasing (disjoint buffer sections +
         monotonic cursor partitioning ⇒ pairwise disjoint spans, unique byte ownership,
         and target tag bitmask enforcement),
   - (d) Strict DAG acyclicity (strict topological rank `target_idx < parent_idx` and
         strict post-order byte separation `target.endOff ≤ parent.start`, ruling out
         self-loops and multi-hop cycles of arbitrary length),
   - (e) Cross-pool bounds, alignment, canonical-start, and tag consistency.

3. **Executable Single-Pass O(N) Validator & Machine-Checked Theorems**:
   - `alignUp_ge`, `alignUp_mod_zero`, `alignUp_mono`
   - `int64_rel_add_no_overflow`
   - `monotonic_spans_ordered`, `monotonic_spans_pairwise_disjoint`, `monotonic_spans_unique_owner`
   - `strict_rank_acyclic`, `postorder_offset_acyclic`
   - `checkSchemaWF_sound`, `zcvidDagSchema_wf`
   - `validateBuffer_sound` (executable validator ⇒ `ValidBuffer`)
   - `validBuffer_no_oob`, `validBuffer_no_overlap_no_aliasing`, `validBuffer_dag_acyclic`,
     `validBuffer_cross_pool_consistent`
   - `validateBufferSteps_linear_bound` (unconditional worst-case O(N) linear step bound
     for BOTH valid and hostile buffers, proving total termination and DoS resistance).

4. **Deterministic Lean 4 → C11 Code Generator (`emitC11Validator : Schema → String`)**:
   - Generates a standalone, strict-aliasing-safe C11 header (`memcpy` little-endian loads,
     opaque typed handles & relative offset structs, zero raw struct pointer casts,
     zero dynamic allocation, single-pass O(N) validator + typed zero-copy accessors).
   - CLI entry point:
     `lean.exe --run lean4/ZcvidZeroCopyValidatorGen.lean --out csrc/zcvid_zerocopy_validator_gen.h`
-/

namespace ZcvidZeroCopyValidatorGen

-- ============================================================================
-- 1. Core Constants, Alignment Arithmetic & Overflow-Safe Relative Offsets
-- ============================================================================

/-- Sentinel index for nullable DAG / cross-pool references (must pair with `rel_off = 0`). -/
def ZC_NULL_IDX : Nat := 4294967295  -- 0xFFFFFFFF

/-- Maximum supported buffer length (`INT32_MAX = 2^31 - 1`), ensuring every byte offset
    difference fits in `int32_t` and `int64_t` widening never overflows. -/
def ZC_MAX_BUF_LEN : Nat := 2147483647  -- 0x7FFFFFFF

/-- Standard 48-byte aligned header size. -/
def ZC_HEADER_SIZE : Nat := 48

/-- Round `x` up to the next multiple of `a` (for `a > 0`). -/
def alignUp (x a : Nat) : Nat :=
  if a == 0 then x else ((x + a - 1) / a) * a

/-- Check whether `tag` is permitted by a 32-bit bitmask. -/
def tagAllowed (mask tag : Nat) : Bool :=
  tag < 32 && (((mask >>> tag) &&& 1) == 1)

/-- Convert unsigned 32-bit value `u < 2^32` to signed two's-complement `Int`. -/
def u32ToI32 (u : Nat) : Int :=
  if u < 2147483648 then (u : Int) else (u : Int) - 4294967296

theorem alignUp_ge (x a : Nat) (ha : 0 < a) : x ≤ alignUp x a := by
  unfold alignUp
  have hne : (a == 0) = false := by
    cases a with
    | zero => omega
    | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hdiv := Nat.div_add_mod (x + a - 1) a
  have hmod := Nat.mod_lt (x + a - 1) ha
  have hcomm : a * ((x + a - 1) / a) = ((x + a - 1) / a) * a := Nat.mul_comm _ _
  omega

theorem alignUp_mod_zero (x a : Nat) (ha : 0 < a) : alignUp x a % a = 0 := by
  unfold alignUp
  have hne : (a == 0) = false := by
    cases a with
    | zero => omega
    | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.mul_mod_left ((x + a - 1) / a) a

theorem alignUp_mono (x y a : Nat) (ha : 0 < a) (hxy : x ≤ y) : alignUp x a ≤ alignUp y a := by
  unfold alignUp
  have hne : (a == 0) = false := by
    cases a with
    | zero => omega
    | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hd : (x + a - 1) / a ≤ (y + a - 1) / a := Nat.div_le_div_right (by omega)
  exact Nat.mul_le_mul_right a hd

/-- Widening a `uint32_t` base offset and an `int32_t` relative offset to `int64_t`
    can never overflow signed 64-bit arithmetic, even at `INT32_MIN` or `INT32_MAX`. -/
theorem int64_rel_add_no_overflow (base : Nat) (rel : Int)
    (hb : base < 4294967296)
    (hr1 : -2147483648 ≤ rel) (hr2 : rel < 2147483648) :
    (-9223372036854775808 : Int) ≤ (base : Int) + rel ∧
    (base : Int) + rel < (9223372036854775808 : Int) := by
  omega

theorem u32ToI32_bounds (u : Nat) (hu : u < 4294967296) :
    (-2147483648 : Int) ≤ u32ToI32 u ∧ u32ToI32 u < 2147483648 := by
  unfold u32ToI32
  split <;> omega

-- ============================================================================
-- 2. Half-Open Byte Spans, Monotonic Partitioning & Non-Aliasing Algebra
-- ============================================================================

/-- Half-open byte span `[start, start + len)`. -/
structure Span where
  start : Nat
  len : Nat
deriving Repr, DecidableEq

/-- Exclusive end byte offset of a span. -/
def Span.endOff (sp : Span) : Nat := sp.start + sp.len

/-- A byte offset `p` belongs to span `sp`. -/
def Span.contains (sp : Span) (p : Nat) : Prop :=
  sp.start ≤ p ∧ p < sp.endOff

/-- Two half-open byte spans do not overlap. -/
def Span.disjoint (a b : Span) : Prop :=
  a.endOff ≤ b.start ∨ b.endOff ≤ a.start

/-- Span lies completely within `[lo, hi)`. -/
def Span.within (sp : Span) (lo hi : Nat) : Prop :=
  lo ≤ sp.start ∧ sp.endOff ≤ hi

/-- Span start is aligned to `a`. -/
def Span.aligned (sp : Span) (a : Nat) : Prop :=
  sp.start % a = 0

/-- Monotonic cursor ordering propagates transitively to every pair `i < j`. -/
theorem monotonic_spans_ordered (n : Nat) (spans : Nat → Span)
    (hpos : ∀ i, i < n → 0 < (spans i).len)
    (hstep : ∀ i, i + 1 < n → (spans i).endOff ≤ (spans (i + 1)).start) :
    ∀ i j, i < j → j < n → (spans i).endOff ≤ (spans j).start := by
  intro i j hij hjn
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hEq : i = k
    · subst hEq
      exact hstep i hjn
    · have hik : i < k := by omega
      have hkn : k < n := by omega
      have h1 : (spans i).endOff ≤ (spans k).start := ih hik hkn
      have h2 : (spans k).start < (spans k).endOff := by
        unfold Span.endOff
        have := hpos k hkn
        omega
      have h3 : (spans k).endOff ≤ (spans (k + 1)).start := hstep k hjn
      omega

/-- Any monotonic sequence of positive-length spans is pairwise disjoint (zero overlap). -/
theorem monotonic_spans_pairwise_disjoint (n : Nat) (spans : Nat → Span)
    (hpos : ∀ i, i < n → 0 < (spans i).len)
    (hstep : ∀ i, i + 1 < n → (spans i).endOff ≤ (spans (i + 1)).start) :
    ∀ i j, i < n → j < n → i ≠ j → Span.disjoint (spans i) (spans j) := by
  intro i j hin hjn hne
  by_cases hlt : i < j
  · exact Or.inl (monotonic_spans_ordered n spans hpos hstep i j hlt hjn)
  · have hgt : j < i := by omega
    exact Or.inr (monotonic_spans_ordered n spans hpos hstep j i hgt hin)

/-- Unique byte ownership: no byte offset can belong to two distinct monotonic spans,
    ruling out mid-record pointer aliasing and incompatible variant type aliasing. -/
theorem monotonic_spans_unique_owner (n : Nat) (spans : Nat → Span)
    (hpos : ∀ i, i < n → 0 < (spans i).len)
    (hstep : ∀ i, i + 1 < n → (spans i).endOff ≤ (spans (i + 1)).start) :
    ∀ i j p, i < n → j < n →
      (spans i).contains p → (spans j).contains p → i = j := by
  intro i j p hin hjn hpi hpj
  by_cases hEq : i = j
  · exact hEq
  · exfalso
    have hdisj := monotonic_spans_pairwise_disjoint n spans hpos hstep i j hin hjn hEq
    unfold Span.contains at hpi hpj
    unfold Span.disjoint at hdisj
    cases hdisj with
    | inl h => omega
    | inr h => omega

/-- Strictly increasing start offsets along a monotonic sequence of positive-length spans. -/
theorem monotonic_spans_strict_start_lt (n : Nat) (spans : Nat → Span)
    (hpos : ∀ i, i < n → 0 < (spans i).len)
    (hstep : ∀ i, i + 1 < n → (spans i).endOff ≤ (spans (i + 1)).start) :
    ∀ i j, i < j → j < n → (spans i).start < (spans j).start := by
  intro i j hij hjn
  have hord := monotonic_spans_ordered n spans hpos hstep i j hij hjn
  have hp := hpos i (by omega)
  unfold Span.endOff at hord
  omega

-- ============================================================================
-- 3. Strict DAG Acyclicity (Arbitrary-Length Directed Paths)
-- ============================================================================

/-- Non-empty directed path reachability in a graph `E : Nat → Nat → Prop`. -/
inductive Reachable (E : Nat → Nat → Prop) : Nat → Nat → Prop where
  | single {u v : Nat} : E u v → Reachable E u v
  | step {u w v : Nat} : E u w → Reachable E w v → Reachable E u v

/-- Any strictly decreasing node rank implies reachability strictly decreases rank. -/
theorem strict_rank_reachable_lt (E : Nat → Nat → Prop) (rank : Nat → Nat)
    (hdec : ∀ u v, E u v → rank v < rank u) :
    ∀ u v, Reachable E u v → rank v < rank u := by
  intro u v hreach
  induction hreach with
  | single h => exact hdec _ _ h
  | step h _ ih => exact Nat.lt_trans ih (hdec _ _ h)

/-- Strict topological rank prevents ALL cycles (self-loops, 2-cycles, and k-cycles). -/
theorem strict_rank_acyclic (E : Nat → Nat → Prop) (rank : Nat → Nat)
    (hdec : ∀ u v, E u v → rank v < rank u) :
    ∀ u, ¬ Reachable E u u := by
  intro u hcyc
  have hlt := strict_rank_reachable_lt E rank hdec u u hcyc
  exact Nat.lt_irrefl (rank u) hlt

/-- Corollary: post-order byte separation (`target.endOff ≤ parent.start` with positive
    lengths) strictly implies DAG acyclicity on byte offsets. -/
theorem postorder_offset_acyclic (E : Nat → Nat → Prop) (spans : Nat → Span)
    (hpos : ∀ u, 0 < (spans u).len)
    (hsep : ∀ u v, E u v → (spans v).endOff ≤ (spans u).start) :
    ∀ u, ¬ Reachable E u u := by
  apply strict_rank_acyclic E (fun u => (spans u).start)
  intro u v huv
  have hs := hsep u v huv
  have hp := hpos v
  unfold Span.endOff at hs
  omega

-- ============================================================================
-- 4. Declarative Zero-Copy Schema AST & Well-Formedness
-- ============================================================================

/-- Primitive fixed-width scalar types. -/
inductive PrimType where
  | u8 | u16 | u32 | u64 | i32 | i64
deriving Repr, DecidableEq

/-- Byte width of a primitive scalar type. -/
def PrimType.byteSize : PrimType → Nat
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8
  | .i32 => 4
  | .i64 => 8

/-- Natural alignment of a primitive scalar type. -/
def PrimType.alignOf : PrimType → Nat
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8
  | .i32 => 4
  | .i64 => 8

/-- Fixed-position field kinds within a packed record. -/
inductive FieldKind where
  | scalar (ty : PrimType)
  | dagRef (allowedTagMask : Nat) (nullable : Bool)
  | crossRef (allowedAuxMask : Nat) (nullable : Bool)
deriving Repr, DecidableEq

/-- Byte size of a fixed field (`dagRef` and `crossRef` are 8-byte `(i32 rel_off, u32 idx)`). -/
def FieldKind.byteSize : FieldKind → Nat
  | .scalar ty => ty.byteSize
  | .dagRef _ _ => 8
  | .crossRef _ _ => 8

/-- Required alignment of a fixed field. -/
def FieldKind.alignOf : FieldKind → Nat
  | .scalar ty => ty.alignOf
  | .dagRef _ _ => 4
  | .crossRef _ _ => 4

/-- Specification of one fixed field inside a variant. -/
structure FieldSpec where
  name : String
  offset : Nat
  kind : FieldKind
deriving Repr, DecidableEq

/-- Specification of a variable-length inline array of `ZcDagRef` elements immediately
    following the fixed struct header of a variant. -/
structure VarDagArraySpec where
  name : String
  countFieldName : String
  countOffset : Nat
  allowedTagMask : Nat
  maxCount : Nat
deriving Repr, DecidableEq

/-- Specification of a variable-length inline payload array (bytes or aligned scalars)
    immediately following the fixed header and any `VarDagArraySpec`. -/
structure VarBytesSpec where
  name : String
  countFieldName : String
  countOffset : Nat
  elemSize : Nat
  elemAlign : Nat
  maxCount : Nat
deriving Repr, DecidableEq

/-- Specification of one tagged variant within a pool. -/
structure VariantSpec where
  tag : Nat
  name : String
  cStructName : String
  fixedSize : Nat
  align : Nat
  fixedFields : List FieldSpec
  varDagRefs : Option VarDagArraySpec
  varBytes : Option VarBytesSpec
deriving Repr, DecidableEq

/-- Specification of a pool of monotonically packed tagged variants. -/
structure PoolSpec where
  name : String
  align : Nat
  variants : List VariantSpec
deriving Repr, DecidableEq

/-- Complete declarative schema for a two-pool nonlinear DAG + variable-size variant buffer. -/
structure Schema where
  name : String
  cPrefix : String
  cMacroPrefix : String
  cTypePrefix : String
  magic : Nat
  version : Nat
  auxPool : PoolSpec
  primaryPool : PoolSpec
  rootAllowedTagMask : Nat
deriving Repr, DecidableEq

/-- Lookup variant by numeric tag. -/
def findVariant : List VariantSpec → Nat → Option VariantSpec
  | [], _ => none
  | v :: vs, t => if v.tag == t then some v else findVariant vs t

/-- Maximum number of fixed fields across all variants of a pool (schema constant). -/
def maxPoolFixedFields : List VariantSpec → Nat
  | [] => 0
  | v :: vs => Nat.max v.fixedFields.length (maxPoolFixedFields vs)

/-- Schema-constant upper bound on fixed fields in the primary pool. -/
def maxPrimaryFixedFields (s : Schema) : Nat :=
  maxPoolFixedFields s.primaryPool.variants

/-- Check pairwise non-overlap of fixed fields in a variant. -/
def fieldsDisjoint : List FieldSpec → Bool
  | [] => true
  | f :: fs =>
    fs.all (fun g =>
      f.offset + f.kind.byteSize ≤ g.offset || g.offset + g.kind.byteSize ≤ f.offset) &&
    fieldsDisjoint fs

/-- Check distinct variant tags (`< 32`). -/
def variantTagsUnique : List VariantSpec → Bool
  | [] => true
  | v :: vs =>
    v.tag < 32 && vs.all (fun w => w.tag != v.tag) && variantTagsUnique vs

/-- Decidable well-formedness check for a single variant within a pool of alignment `poolAlign`. -/
def checkVariantWF (poolAlign : Nat) (allowLinks : Bool) (v : VariantSpec) : Bool :=
  let baseOk :=
    v.tag < 32 &&
    8 ≤ v.fixedSize &&
    0 < v.align &&
    poolAlign % v.align == 0 &&
    v.fixedFields.all (fun f =>
      f.offset + f.kind.byteSize ≤ v.fixedSize &&
      f.offset % f.kind.alignOf == 0 &&
      poolAlign % f.kind.alignOf == 0 &&
      (allowLinks || match f.kind with | .scalar _ => true | _ => false)) &&
    fieldsDisjoint v.fixedFields
  let vdaOk :=
    match v.varDagRefs with
    | none => true
    | some vda =>
      allowLinks &&
      vda.countOffset + 4 ≤ v.fixedSize &&
      vda.countOffset % 4 == 0 &&
      v.fixedSize % 4 == 0 &&
      vda.maxCount ≤ 65536
  let vbOk :=
    match v.varBytes with
    | none => true
    | some vb =>
      vb.countOffset + 4 ≤ v.fixedSize &&
      vb.countOffset % 4 == 0 &&
      0 < vb.elemSize &&
      0 < vb.elemAlign &&
      vb.elemSize ≤ 64 &&
      v.fixedSize % vb.elemAlign == 0 &&
      (match v.varDagRefs with | none => true | some _ => 8 % vb.elemAlign == 0) &&
      vb.maxCount ≤ 1048576
  baseOk && vdaOk && vbOk

/-- Decidable schema well-formedness checker. -/
def checkSchemaWF (s : Schema) : Bool :=
  0 < s.auxPool.align &&
  0 < s.primaryPool.align &&
  s.auxPool.align % 4 == 0 &&
  s.primaryPool.align % 4 == 0 &&
  s.auxPool.align ≤ 64 &&
  s.primaryPool.align ≤ 64 &&
  variantTagsUnique s.auxPool.variants &&
  variantTagsUnique s.primaryPool.variants &&
  s.auxPool.variants.all (checkVariantWF s.auxPool.align false) &&
  s.primaryPool.variants.all (checkVariantWF s.primaryPool.align true)

/-- Propositional schema well-formedness specification. -/
structure SchemaWellFormed (s : Schema) : Prop where
  auxAlignPos : 0 < s.auxPool.align
  primAlignPos : 0 < s.primaryPool.align
  auxVariantsFixedGe8 : ∀ v, v ∈ s.auxPool.variants → 8 ≤ v.fixedSize
  primVariantsFixedGe8 : ∀ v, v ∈ s.primaryPool.variants → 8 ≤ v.fixedSize
  primVariantsFieldsInBounds : ∀ v, v ∈ s.primaryPool.variants →
    ∀ f, f ∈ v.fixedFields →
      f.offset + f.kind.byteSize ≤ v.fixedSize ∧
      f.offset % f.kind.alignOf = 0 ∧
      s.primaryPool.align % f.kind.alignOf = 0
  primVariantsVdaOk : ∀ v vda, v ∈ s.primaryPool.variants → v.varDagRefs = some vda →
    vda.countOffset + 4 ≤ v.fixedSize
  primVariantsVbOk : ∀ v vb, v ∈ s.primaryPool.variants → v.varBytes = some vb →
    vb.countOffset + 4 ≤ v.fixedSize ∧ 0 < vb.elemSize
  auxVariantsVbOk : ∀ v vb, v ∈ s.auxPool.variants → v.varBytes = some vb →
    vb.countOffset + 4 ≤ v.fixedSize ∧ 0 < vb.elemSize
  auxVariantsNoVda : ∀ v, v ∈ s.auxPool.variants → v.varDagRefs = none

private theorem all_mem_of_list_all {α : Type} {p : α → Bool} {xs : List α}
    (h : xs.all p = true) : ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact ih h.2 x hmem

private theorem findVariant_mem {vs : List VariantSpec} {t : Nat} {v : VariantSpec}
    (h : findVariant vs t = some v) : v ∈ vs ∧ v.tag = t := by
  induction vs with
  | nil => simp [findVariant] at h
  | cons a rest ih =>
    simp only [findVariant] at h
    cases hEq : (a.tag == t)
    · rw [hEq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hmem, htag⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hmem, htag⟩
    · rw [hEq] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, by simpa using hEq⟩

private theorem maxPoolFixedFields_ge {vs : List VariantSpec} {v : VariantSpec}
    (hmem : v ∈ vs) : v.fixedFields.length ≤ maxPoolFixedFields vs := by
  induction vs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [maxPoolFixedFields]
    cases hmem with
    | head => exact Nat.le_max_left _ _
    | tail _ hrest => exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

/-- Soundness of the decidable schema checker `checkSchemaWF`. -/
theorem checkSchemaWF_sound (s : Schema) (h : checkSchemaWF s = true) : SchemaWellFormed s := by
  unfold checkSchemaWF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hAuxPos, hPrimPos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hAuxAll⟩, hPrimAll⟩ := h
  have hAuxMem := all_mem_of_list_all hAuxAll
  have hPrimMem := all_mem_of_list_all hPrimAll
  refine ⟨hAuxPos, hPrimPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hwf := hAuxMem v hv
    unfold checkVariantWF at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1.1.1.1.1.2
  · intro v hv
    have hwf := hPrimMem v hv
    unfold checkVariantWF at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1.1.1.1.1.2
  · intro v hv f hf
    have hwf := hPrimMem v hv
    unfold checkVariantWF at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hfa := all_mem_of_list_all hwf.1.1.1.2 f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfa
    exact ⟨hfa.1.1.1, hfa.1.1.2, hfa.1.2⟩
  · intro v vda hv hvda
    have hwf := hPrimMem v hv
    unfold checkVariantWF at hwf
    rw [hvda] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.2.1.1.1.2
  · intro v vb hv hvb
    have hwf := hPrimMem v hv
    unfold checkVariantWF at hwf
    rw [hvb] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact ⟨hwf.2.1.1.1.1.1.1.1, hwf.2.1.1.1.1.1.2⟩
  · intro v vb hv hvb
    have hwf := hAuxMem v hv
    unfold checkVariantWF at hwf
    rw [hvb] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact ⟨hwf.2.1.1.1.1.1.1.1, hwf.2.1.1.1.1.1.2⟩
  · intro v hv
    have hwf := hAuxMem v hv
    unfold checkVariantWF at hwf
    cases hvda : v.varDagRefs with
    | none => rfl
    | some vda =>
      rw [hvda] at hwf
      simp only [Bool.false_and, Bool.and_false] at hwf
      cases hwf

-- ============================================================================
-- 5. Concrete Schema: Nonlinear DAG + Variable-Size Variants + Cross-Pool Refs
-- ============================================================================

/-- Concrete production schema emitted to `csrc/zcvid_zerocopy_validator_gen.h`:
    - Auxiliary Pool (8-byte aligned): `AUX_SYMBOL` (UTF-8/byte blob) and `AUX_WEIGHT_VEC` (`int64_t[]`).
    - Primary DAG Pool (8-byte aligned):
      * `NODE_LEAF` (tag 0): 64-bit scalar + required cross-pool ref to `AUX_SYMBOL`.
      * `NODE_UNARY` (tag 1): DAG child link + optional cross-pool ref to `AUX_WEIGHT_VEC`.
      * `NODE_BINARY` (tag 2): two DAG links `lhs`, `rhs` (supporting nonlinear diamond sharing).
      * `NODE_AGGREGATE` (tag 3): variable-size variant with inline `ZcDagRef children[arity]`
        AND inline `uint8_t extra[extra_len]` AND optional cross-pool ref to `AUX_SYMBOL`.
      * `NODE_BIND` (tag 4): strictly typed variant requiring `leaf_ref ∈ {NODE_LEAF}` and
        `expr_ref ∈ {NODE_UNARY, NODE_BINARY, NODE_AGGREGATE}` (enforcing intra-pool tag safety). -/
def zcvidDagSchema : Schema := {
  name := "ZcvidNonlinearDag"
  cPrefix := "zc_zcv"
  cMacroPrefix := "ZC_ZCV"
  cTypePrefix := "ZcZcv"
  magic := 0x5A435637    -- "ZCV7"
  version := 1
  auxPool := {
    name := "AuxPool"
    align := 8
    variants := [
      { tag := 0
        name := "AUX_SYMBOL"
        cStructName := "AuxSymbol"
        fixedSize := 8
        align := 8
        fixedFields := [
          { name := "tag", offset := 0, kind := .scalar .u8 },
          { name := "flags", offset := 1, kind := .scalar .u8 },
          { name := "reserved", offset := 2, kind := .scalar .u16 },
          { name := "byte_len", offset := 4, kind := .scalar .u32 }
        ]
        varDagRefs := none
        varBytes := some {
          name := "bytes"
          countFieldName := "byte_len"
          countOffset := 4
          elemSize := 1
          elemAlign := 1
          maxCount := 65536
        }
      },
      { tag := 1
        name := "AUX_WEIGHT_VEC"
        cStructName := "AuxWeightVec"
        fixedSize := 8
        align := 8
        fixedFields := [
          { name := "tag", offset := 0, kind := .scalar .u8 },
          { name := "flags", offset := 1, kind := .scalar .u8 },
          { name := "reserved", offset := 2, kind := .scalar .u16 },
          { name := "elem_count", offset := 4, kind := .scalar .u32 }
        ]
        varDagRefs := none
        varBytes := some {
          name := "weights"
          countFieldName := "elem_count"
          countOffset := 4
          elemSize := 8
          elemAlign := 8
          maxCount := 16384
        }
      }
    ]
  }
  primaryPool := {
    name := "PrimaryDagPool"
    align := 8
    variants := [
      { tag := 0
        name := "NODE_LEAF"
        cStructName := "NodeLeaf"
        fixedSize := 24
        align := 8
        fixedFields := [
          { name := "tag", offset := 0, kind := .scalar .u8 },
          { name := "flags", offset := 1, kind := .scalar .u8 },
          { name := "kind_id", offset := 2, kind := .scalar .u16 },
          { name := "reserved", offset := 4, kind := .scalar .u32 },
          { name := "value", offset := 8, kind := .scalar .i64 },
          { name := "label_ref", offset := 16, kind := .crossRef 0x01 false }
        ]
        varDagRefs := none
        varBytes := none
      },
      { tag := 1
        name := "NODE_UNARY"
        cStructName := "NodeUnary"
        fixedSize := 24
        align := 8
        fixedFields := [
          { name := "tag", offset := 0, kind := .scalar .u8 },
          { name := "flags", offset := 1, kind := .scalar .u8 },
          { name := "op_code", offset := 2, kind := .scalar .u16 },
          { name := "reserved", offset := 4, kind := .scalar .u32 },
          { name := "child", offset := 8, kind := .dagRef 0x1F false },
          { name := "weights_ref", offset := 16, kind := .crossRef 0x02 true }
        ]
        varDagRefs := none
        varBytes := none
      },
      { tag := 2
        name := "NODE_BINARY"
        cStructName := "NodeBinary"
        fixedSize := 24
        align := 8
        fixedFields := [
          { name := "tag", offset := 0, kind := .scalar .u8 },
          { name := "flags", offset := 1, kind := .scalar .u8 },
          { name := "op_code", offset := 2, kind := .scalar .u16 },
          { name := "reserved", offset := 4, kind := .scalar .u32 },
          { name := "lhs", offset := 8, kind := .dagRef 0x1F false },
          { name := "rhs", offset := 16, kind := .dagRef 0x1F false }
        ]
        varDagRefs := none
        varBytes := none
      },
      { tag := 3
        name := "NODE_AGGREGATE"
        cStructName := "NodeAggregate"
        fixedSize := 24
        align := 8
        fixedFields := [
          { name := "tag", offset := 0, kind := .scalar .u8 },
          { name := "flags", offset := 1, kind := .scalar .u8 },
          { name := "op_code", offset := 2, kind := .scalar .u16 },
          { name := "arity", offset := 4, kind := .scalar .u32 },
          { name := "extra_len", offset := 8, kind := .scalar .u32 },
          { name := "reserved", offset := 12, kind := .scalar .u32 },
          { name := "meta_ref", offset := 16, kind := .crossRef 0x01 true }
        ]
        varDagRefs := some {
          name := "children"
          countFieldName := "arity"
          countOffset := 4
          allowedTagMask := 0x1F
          maxCount := 4096
        }
        varBytes := some {
          name := "extra"
          countFieldName := "extra_len"
          countOffset := 8
          elemSize := 1
          elemAlign := 1
          maxCount := 65536
        }
      },
      { tag := 4
        name := "NODE_BIND"
        cStructName := "NodeBind"
        fixedSize := 24
        align := 8
        fixedFields := [
          { name := "tag", offset := 0, kind := .scalar .u8 },
          { name := "flags", offset := 1, kind := .scalar .u8 },
          { name := "bind_kind", offset := 2, kind := .scalar .u16 },
          { name := "reserved", offset := 4, kind := .scalar .u32 },
          { name := "leaf_ref", offset := 8, kind := .dagRef 0x01 false },
          { name := "expr_ref", offset := 16, kind := .dagRef 0x0E false }
        ]
        varDagRefs := none
        varBytes := none
      }
    ]
  }
  rootAllowedTagMask := 0x1F
}

/-- Machine-checked proof that `zcvidDagSchema` satisfies `SchemaWellFormed`. -/
theorem zcvidDagSchema_wf : SchemaWellFormed zcvidDagSchema :=
  checkSchemaWF_sound zcvidDagSchema (by decide)

-- ============================================================================
-- 6. Safe Little-Endian Byte-Buffer Readers
-- ============================================================================

/-- Bounds-checked single-byte load. -/
def readU8 (buf : Array UInt8) (off : Nat) : Option Nat :=
  if h : off < buf.size then some (buf[off].toNat) else none

/-- Bounds-checked little-endian 32-bit unsigned load. -/
def readU32LE (buf : Array UInt8) (off : Nat) : Option Nat :=
  if h : off + 4 ≤ buf.size then
    let b0 := buf[off].toNat
    let b1 := buf[off + 1].toNat
    let b2 := buf[off + 2].toNat
    let b3 := buf[off + 3].toNat
    some (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216)
  else none

/-- Bounds-checked little-endian 32-bit signed two's-complement load. -/
def readI32LE (buf : Array UInt8) (off : Nat) : Option Int :=
  match readU32LE buf off with
  | none => none
  | some u => some (u32ToI32 u)

theorem readU8_bounds {buf : Array UInt8} {off v : Nat} (h : readU8 buf off = some v) :
    off < buf.size ∧ v < 256 := by
  unfold readU8 at h
  split at h
  · rename_i hlt
    injection h with hEq
    subst hEq
    exact ⟨hlt, buf[off].toNat_lt⟩
  · cases h

theorem readU32LE_bounds {buf : Array UInt8} {off v : Nat} (h : readU32LE buf off = some v) :
    off + 4 ≤ buf.size ∧ v < 4294967296 := by
  unfold readU32LE at h
  split at h
  · rename_i hle
    injection h with hEq
    subst hEq
    have h0 := buf[off].toNat_lt
    have h1 := buf[off + 1].toNat_lt
    have h2 := buf[off + 2].toNat_lt
    have h3 := buf[off + 3].toNat_lt
    exact ⟨hle, by omega⟩
  · cases h

theorem readI32LE_bounds {buf : Array UInt8} {off : Nat} {v : Int}
    (h : readI32LE buf off = some v) :
    off + 4 ≤ buf.size ∧ (-2147483648 : Int) ≤ v ∧ v < 2147483648 := by
  unfold readI32LE at h
  cases hu : readU32LE buf off with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu] at h
    injection h with hEq
    subst hEq
    have ⟨hle, hult⟩ := readU32LE_bounds hu
    have ⟨hlo, hhi⟩ := u32ToI32_bounds u hult
    exact ⟨hle, hlo, hhi⟩

-- ============================================================================
-- 7. Parsed Header & Executable Single-Pass O(N) Validator
-- ============================================================================

/-- Parsed 48-byte zero-copy file header. -/
structure ParsedHeader where
  auxCount : Nat
  auxDirOff : Nat
  auxDataOff : Nat
  auxDataEnd : Nat
  primCount : Nat
  primDirOff : Nat
  primDataOff : Nat
  primDataEnd : Nat
  rootIdx : Nat
  rootOff : Nat
deriving Repr, DecidableEq

/-- Single-pass header parser and disjoint-section layout verifier. -/
def parseHeader (s : Schema) (buf : Array UInt8) : Option ParsedHeader :=
  if buf.size < ZC_HEADER_SIZE || buf.size > ZC_MAX_BUF_LEN then none
  else
    match readU32LE buf 0, readU32LE buf 4, readU32LE buf 8, readU32LE buf 12,
          readU32LE buf 16, readU32LE buf 20, readU32LE buf 24, readU32LE buf 28,
          readU32LE buf 32, readU32LE buf 36, readU32LE buf 40, readU32LE buf 44 with
    | some magic, some ver, some auxCount, some auxDirOff,
      some auxDataOff, some auxDataEnd, some primCount, some primDirOff,
      some primDataOff, some primDataEnd, some rootIdx, some rootOff =>
      let layoutOk :=
        magic == s.magic &&
        ver == s.version &&
        ZC_HEADER_SIZE ≤ auxDirOff &&
        auxDirOff % 4 == 0 &&
        auxDirOff + auxCount * 4 ≤ auxDataOff &&
        auxDataOff % s.auxPool.align == 0 &&
        auxDataOff ≤ auxDataEnd &&
        auxDataEnd ≤ primDirOff &&
        primDirOff % 4 == 0 &&
        primDirOff + primCount * 4 ≤ primDataOff &&
        primDataOff % s.primaryPool.align == 0 &&
        primDataOff ≤ primDataEnd &&
        primDataEnd == buf.size &&
        (auxCount > 0 || auxDataOff == auxDataEnd) &&
        (primCount > 0 || (primDataOff == primDataEnd && rootIdx == ZC_NULL_IDX && rootOff == 0))
      if layoutOk then
        some {
          auxCount := auxCount, auxDirOff := auxDirOff,
          auxDataOff := auxDataOff, auxDataEnd := auxDataEnd,
          primCount := primCount, primDirOff := primDirOff,
          primDataOff := primDataOff, primDataEnd := primDataEnd,
          rootIdx := rootIdx, rootOff := rootOff
        }
      else none
    | _, _, _, _, _, _, _, _, _, _, _, _ => none

/-- Compute exact variable record byte length (checking schema `maxCount` caps). -/
def computeVarSize (buf : Array UInt8) (cursor : Nat) (v : VariantSpec) : Option (Nat × Nat) :=
  match v.varDagRefs with
  | none =>
    match v.varBytes with
    | none => some (v.fixedSize, 0)
    | some vb =>
      match readU32LE buf (cursor + vb.countOffset) with
      | none => none
      | some cnt =>
        if cnt ≤ vb.maxCount then some (v.fixedSize + cnt * vb.elemSize, 0) else none
  | some vda =>
    match readU32LE buf (cursor + vda.countOffset) with
    | none => none
    | some arity =>
      if arity ≤ vda.maxCount then
        match v.varBytes with
        | none => some (v.fixedSize + arity * 8, arity)
        | some vb =>
          match readU32LE buf (cursor + vb.countOffset) with
          | none => none
          | some extraCnt =>
            if extraCnt ≤ vb.maxCount then
              some (v.fixedSize + arity * 8 + extraCnt * vb.elemSize, arity)
            else none
      else none

/-- Validate one auxiliary pool record at `idx` and monotonic `cursor`, returning next aligned cursor. -/
def validateAuxRecord (s : Schema) (buf : Array UInt8) (H : ParsedHeader)
    (idx cursor : Nat) : Option Nat :=
  match readU32LE buf (H.auxDirOff + idx * 4) with
  | none => none
  | some dirOff =>
    if dirOff == cursor && cursor % s.auxPool.align == 0 then
      match readU8 buf cursor with
      | none => none
      | some tag =>
        match findVariant s.auxPool.variants tag with
        | none => none
        | some v =>
          if cursor + v.fixedSize ≤ H.auxDataEnd then
            match computeVarSize buf cursor v with
            | none => none
            | some (recSize, _) =>
              let nextCursor := alignUp (cursor + recSize) s.auxPool.align
              if cursor + recSize ≤ H.auxDataEnd && nextCursor ≤ H.auxDataEnd then
                some nextCursor
              else none
          else none
    else none

/-- Single-pass monotonic scan over all `auxCount` auxiliary records. -/
def validateAuxLoop (s : Schema) (buf : Array UInt8) (H : ParsedHeader) :
    Nat → Nat → Option Nat
  | 0, cursor => if cursor == H.auxDataEnd then some cursor else none
  | rem + 1, cursor =>
    match validateAuxRecord s buf H (H.auxCount - (rem + 1)) cursor with
    | none => none
    | some nextCursor => validateAuxLoop s buf H rem nextCursor

/-- Validate one typed DAG link `(rel_off : i32, target_idx : u32)` at `fieldOff` inside node `idx`. -/
def validateDagRefAt (buf : Array UInt8) (H : ParsedHeader) (idx cursor fieldOff : Nat)
    (allowedMask : Nat) (nullable : Bool) : Bool :=
  match readI32LE buf fieldOff, readU32LE buf (fieldOff + 4) with
  | some relOff, some targetIdx =>
    if targetIdx == ZC_NULL_IDX then
      nullable && (relOff == 0)
    else if targetIdx < idx && relOff < 0 then
      match readU32LE buf (H.primDirOff + targetIdx * 4) with
      | none => false
      | some targetOff =>
        if (cursor : Int) + relOff == (targetOff : Int) then
          match readU8 buf targetOff with
          | none => false
          | some targetTag => tagAllowed allowedMask targetTag
        else false
    else false
  | _, _ => false

/-- Validate one typed cross-pool link `(rel_off : i32, aux_idx : u32)` at `fieldOff`. -/
def validateCrossRefAt (buf : Array UInt8) (H : ParsedHeader) (cursor fieldOff : Nat)
    (allowedAuxMask : Nat) (nullable : Bool) : Bool :=
  match readI32LE buf fieldOff, readU32LE buf (fieldOff + 4) with
  | some relOff, some auxIdx =>
    if auxIdx == ZC_NULL_IDX then
      nullable && (relOff == 0)
    else if auxIdx < H.auxCount then
      match readU32LE buf (H.auxDirOff + auxIdx * 4) with
      | none => false
      | some auxOff =>
        if (cursor : Int) + relOff == (auxOff : Int) then
          match readU8 buf auxOff with
          | none => false
          | some auxTag => tagAllowed allowedAuxMask auxTag
        else false
    else false
  | _, _ => false

/-- Validate all fixed fields of a primary node. -/
def validateFixedFields (buf : Array UInt8) (H : ParsedHeader) (idx cursor : Nat) :
    List FieldSpec → Bool
  | [] => true
  | f :: fs =>
    let ok :=
      match f.kind with
      | .scalar _ => true
      | .dagRef mask nullable =>
        validateDagRefAt buf H idx cursor (cursor + f.offset) mask nullable
      | .crossRef mask nullable =>
        validateCrossRefAt buf H cursor (cursor + f.offset) mask nullable
    ok && validateFixedFields buf H idx cursor fs

/-- Validate inline variable-length array of `count` non-null `ZcDagRef` elements. -/
def validateVarDagRefs (buf : Array UInt8) (H : ParsedHeader) (idx cursor baseOff allowedMask : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, k =>
    validateDagRefAt buf H idx cursor (baseOff + k * 8) allowedMask false &&
    validateVarDagRefs buf H idx cursor baseOff allowedMask rem (k + 1)

/-- Validate one primary DAG node at `idx` and monotonic `cursor`, returning next aligned cursor. -/
def validatePrimRecord (s : Schema) (buf : Array UInt8) (H : ParsedHeader)
    (idx cursor : Nat) : Option Nat :=
  match readU32LE buf (H.primDirOff + idx * 4) with
  | none => none
  | some dirOff =>
    if dirOff == cursor && cursor % s.primaryPool.align == 0 then
      match readU8 buf cursor with
      | none => none
      | some tag =>
        match findVariant s.primaryPool.variants tag with
        | none => none
        | some v =>
          if cursor + v.fixedSize ≤ H.primDataEnd then
            match computeVarSize buf cursor v with
            | none => none
            | some (recSize, arity) =>
              let nextCursor := alignUp (cursor + recSize) s.primaryPool.align
              if cursor + recSize ≤ H.primDataEnd && nextCursor ≤ H.primDataEnd then
                if validateFixedFields buf H idx cursor v.fixedFields then
                  let varOk :=
                    match v.varDagRefs with
                    | none => true
                    | some vda =>
                      validateVarDagRefs buf H idx cursor (cursor + v.fixedSize)
                        vda.allowedTagMask arity 0
                  if varOk then some nextCursor else none
                else none
              else none
          else none
    else none

/-- Single-pass monotonic scan over all `primCount` primary DAG nodes. -/
def validatePrimLoop (s : Schema) (buf : Array UInt8) (H : ParsedHeader) :
    Nat → Nat → Option Nat
  | 0, cursor => if cursor == H.primDataEnd then some cursor else none
  | rem + 1, cursor =>
    match validatePrimRecord s buf H (H.primCount - (rem + 1)) cursor with
    | none => none
    | some nextCursor => validatePrimLoop s buf H rem nextCursor

/-- Validate root node handle consistency. -/
def validateRoot (s : Schema) (buf : Array UInt8) (H : ParsedHeader) : Bool :=
  if H.primCount == 0 then
    H.rootIdx == ZC_NULL_IDX && H.rootOff == 0
  else if H.rootIdx < H.primCount then
    match readU32LE buf (H.primDirOff + H.rootIdx * 4) with
    | none => false
    | some rOff =>
      if rOff == H.rootOff then
        match readU8 buf rOff with
        | none => false
        | some rTag => tagAllowed s.rootAllowedTagMask rTag
      else false
  else false

/-- Complete executable single-pass O(N) zero-copy validator. -/
def validateBuffer (s : Schema) (buf : Array UInt8) : Option ParsedHeader :=
  match parseHeader s buf with
  | none => none
  | some H =>
    match validateAuxLoop s buf H H.auxCount H.auxDataOff with
    | none => none
    | some _ =>
      match validatePrimLoop s buf H H.primCount H.primDataOff with
      | none => none
      | some _ =>
        if validateRoot s buf H then some H else none

-- ============================================================================
-- 8. Formal Byte-Buffer Validity Semantics (`ValidBuffer`)
-- ============================================================================

/-- Header & disjoint section validity specification. -/
structure HeaderValid (s : Schema) (buf : Array UInt8) (H : ParsedHeader) : Prop where
  sizeLo : ZC_HEADER_SIZE ≤ buf.size
  sizeHi : buf.size ≤ ZC_MAX_BUF_LEN
  magicOk : readU32LE buf 0 = some s.magic
  verOk : readU32LE buf 4 = some s.version
  hdrToAuxDir : ZC_HEADER_SIZE ≤ H.auxDirOff
  auxDirAligned : H.auxDirOff % 4 = 0
  auxDirToData : H.auxDirOff + H.auxCount * 4 ≤ H.auxDataOff
  auxDataAligned : H.auxDataOff % s.auxPool.align = 0
  auxDataOrder : H.auxDataOff ≤ H.auxDataEnd
  auxToPrimDir : H.auxDataEnd ≤ H.primDirOff
  primDirAligned : H.primDirOff % 4 = 0
  primDirToData : H.primDirOff + H.primCount * 4 ≤ H.primDataOff
  primDataAligned : H.primDataOff % s.primaryPool.align = 0
  primDataOrder : H.primDataOff ≤ H.primDataEnd
  primDataEndEq : H.primDataEnd = buf.size

/-- Semantic validity of one typed DAG link against the committed primary spans and tags. -/
def DagLinkValid (buf : Array UInt8) (primSpan : Nat → Span) (primTag : Nat → Nat)
    (u fieldOff allowedMask : Nat) (nullable : Bool) : Prop :=
  ∃ relOff targetIdx,
    readI32LE buf fieldOff = some relOff ∧
    readU32LE buf (fieldOff + 4) = some targetIdx ∧
    ((targetIdx = ZC_NULL_IDX ∧ nullable = true ∧ relOff = 0) ∨
     (targetIdx < u ∧
      relOff < 0 ∧
      ((primSpan u).start : Int) + relOff = ((primSpan targetIdx).start : Int) ∧
      (primSpan targetIdx).endOff ≤ (primSpan u).start ∧
      tagAllowed allowedMask (primTag targetIdx) = true))

/-- Semantic validity of one typed cross-pool link against the committed aux spans and tags. -/
def CrossLinkValid (buf : Array UInt8) (H : ParsedHeader)
    (auxSpan : Nat → Span) (auxTag : Nat → Nat)
    (nodeStart fieldOff allowedAuxMask : Nat) (nullable : Bool) : Prop :=
  ∃ relOff auxIdx,
    readI32LE buf fieldOff = some relOff ∧
    readU32LE buf (fieldOff + 4) = some auxIdx ∧
    ((auxIdx = ZC_NULL_IDX ∧ nullable = true ∧ relOff = 0) ∨
     (auxIdx < H.auxCount ∧
      (nodeStart : Int) + relOff = ((auxSpan auxIdx).start : Int) ∧
      tagAllowed allowedAuxMask (auxTag auxIdx) = true))

/-- Induced directed DAG edge relation extracted directly from validated byte fields of node `u`. -/
def ValidDagEdge (s : Schema) (buf : Array UInt8) (H : ParsedHeader)
    (primSpan : Nat → Span) (primTag : Nat → Nat) (u w : Nat) : Prop :=
  u < H.primCount ∧
  ∃ v, v ∈ s.primaryPool.variants ∧ v.tag = primTag u ∧
    ((∃ f mask nullable relOff,
        f ∈ v.fixedFields ∧ f.kind = .dagRef mask nullable ∧
        readI32LE buf ((primSpan u).start + f.offset) = some relOff ∧
        readU32LE buf ((primSpan u).start + f.offset + 4) = some w ∧
        w ≠ ZC_NULL_IDX) ∨
     (∃ vda arity k relOff,
        v.varDagRefs = some vda ∧
        readU32LE buf ((primSpan u).start + vda.countOffset) = some arity ∧
        k < arity ∧
        readI32LE buf ((primSpan u).start + v.fixedSize + k * 8) = some relOff ∧
        readU32LE buf ((primSpan u).start + v.fixedSize + k * 8 + 4) = some w ∧
        w ≠ ZC_NULL_IDX))

/-- Constructive certificate witnessing all five formal validity invariants on `buf`. -/
structure BufferCert (s : Schema) (buf : Array UInt8) where
  hdr : ParsedHeader
  hdrValid : HeaderValid s buf hdr
  auxSpan : Nat → Span
  auxTag : Nat → Nat
  auxDirMatch : ∀ a, a < hdr.auxCount →
    readU32LE buf (hdr.auxDirOff + a * 4) = some (auxSpan a).start
  auxInBounds : ∀ a, a < hdr.auxCount →
    (auxSpan a).within hdr.auxDataOff hdr.auxDataEnd
  auxAligned : ∀ a, a < hdr.auxCount → (auxSpan a).aligned s.auxPool.align
  auxLenGe8 : ∀ a, a < hdr.auxCount → 8 ≤ (auxSpan a).len
  auxMonotonic : ∀ a, a + 1 < hdr.auxCount → (auxSpan a).endOff ≤ (auxSpan (a + 1)).start
  auxTagValid : ∀ a, a < hdr.auxCount →
    readU8 buf (auxSpan a).start = some (auxTag a) ∧
    ∃ v, v ∈ s.auxPool.variants ∧ v.tag = auxTag a ∧ v.fixedSize ≤ (auxSpan a).len
  primSpan : Nat → Span
  primTag : Nat → Nat
  primDirMatch : ∀ i, i < hdr.primCount →
    readU32LE buf (hdr.primDirOff + i * 4) = some (primSpan i).start
  primInBounds : ∀ i, i < hdr.primCount →
    (primSpan i).within hdr.primDataOff hdr.primDataEnd
  primAligned : ∀ i, i < hdr.primCount → (primSpan i).aligned s.primaryPool.align
  primLenGe8 : ∀ i, i < hdr.primCount → 8 ≤ (primSpan i).len
  primMonotonic : ∀ i, i + 1 < hdr.primCount → (primSpan i).endOff ≤ (primSpan (i + 1)).start
  primNodeValid : ∀ i, i < hdr.primCount →
    readU8 buf (primSpan i).start = some (primTag i) ∧
    ∃ v, v ∈ s.primaryPool.variants ∧ v.tag = primTag i ∧
      v.fixedSize ≤ (primSpan i).len ∧
      (∀ f mask nullable, f ∈ v.fixedFields → f.kind = .dagRef mask nullable →
        DagLinkValid buf primSpan primTag i ((primSpan i).start + f.offset) mask nullable) ∧
      (∀ f mask nullable, f ∈ v.fixedFields → f.kind = .crossRef mask nullable →
        CrossLinkValid buf hdr auxSpan auxTag (primSpan i).start ((primSpan i).start + f.offset) mask nullable) ∧
      (∀ vda, v.varDagRefs = some vda →
        ∃ arity,
          readU32LE buf ((primSpan i).start + vda.countOffset) = some arity ∧
          arity ≤ vda.maxCount ∧
          v.fixedSize + arity * 8 ≤ (primSpan i).len ∧
          ∀ k, k < arity →
            DagLinkValid buf primSpan primTag i ((primSpan i).start + v.fixedSize + k * 8)
              vda.allowedTagMask false)
  rootValid :
    (hdr.primCount = 0 ∧ hdr.rootIdx = ZC_NULL_IDX ∧ hdr.rootOff = 0) ∨
    (hdr.rootIdx < hdr.primCount ∧
     hdr.rootOff = (primSpan hdr.rootIdx).start ∧
     tagAllowed s.rootAllowedTagMask (primTag hdr.rootIdx) = true)

/-- Propositional formal validity semantics for a zero-copy byte buffer under schema `s`. -/
def ValidBuffer (s : Schema) (buf : Array UInt8) : Prop :=
  Nonempty (BufferCert s buf)

-- ============================================================================
-- 9. Machine-Checked Soundness & Safety Proofs
-- ============================================================================

/-- Header parser soundness. -/
theorem parseHeader_sound (s : Schema) (buf : Array UInt8) (H : ParsedHeader)
    (h : parseHeader s buf = some H) : HeaderValid s buf H := by
  unfold parseHeader at h
  split at h
  · cases h
  · rename_i hSize
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hSize
    obtain ⟨hSizeLo, hSizeHi⟩ := hSize
    cases h0 : readU32LE buf 0 <;> rw [h0] at h <;> try cases h
    cases h4 : readU32LE buf 4 <;> rw [h4] at h <;> try cases h
    cases h8 : readU32LE buf 8 <;> rw [h8] at h <;> try cases h
    cases h12 : readU32LE buf 12 <;> rw [h12] at h <;> try cases h
    cases h16 : readU32LE buf 16 <;> rw [h16] at h <;> try cases h
    cases h20 : readU32LE buf 20 <;> rw [h20] at h <;> try cases h
    cases h24 : readU32LE buf 24 <;> rw [h24] at h <;> try cases h
    cases h28 : readU32LE buf 28 <;> rw [h28] at h <;> try cases h
    cases h32 : readU32LE buf 32 <;> rw [h32] at h <;> try cases h
    cases h36 : readU32LE buf 36 <;> rw [h36] at h <;> try cases h
    cases h40 : readU32LE buf 40 <;> rw [h40] at h <;> try cases h
    cases h44 : readU32LE buf 44 <;> rw [h44] at h <;> try cases h
    dsimp only at h
    split at h
    · rename_i hok
      injection h with hEq
      subst hEq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMag, hVer⟩, hHdr⟩, hAdAl⟩, hAdToD⟩, hADAl⟩, hADOrd⟩,
        hAToP⟩, hPdAl⟩, hPdToD⟩, hPDAl⟩, hPDOrd⟩, hPDEnd⟩, _⟩, _⟩ := hok
      subst hMag hVer
      exact ⟨hSizeLo, hSizeHi, h0, h4, hHdr, hAdAl, hAdToD, hADAl, hADOrd,
             hAToP, hPdAl, hPdToD, hPDAl, hPDOrd, hPDEnd⟩
    · cases h

private theorem computeVarSize_ge (buf : Array UInt8) (cursor : Nat) (v : VariantSpec)
    (recSize arity : Nat) (h : computeVarSize buf cursor v = some (recSize, arity)) :
    v.fixedSize + arity * 8 ≤ recSize ∧
    (∀ vda, v.varDagRefs = some vda →
      readU32LE buf (cursor + vda.countOffset) = some arity ∧ arity ≤ vda.maxCount) ∧
    (v.varDagRefs = none → arity = 0) := by
  unfold computeVarSize at h
  cases hvda : v.varDagRefs with
  | none =>
    rw [hvda] at h; dsimp only at h
    cases hvb : v.varBytes with
    | none =>
      rw [hvb] at h; dsimp only at h
      injection h with hPair
      injection hPair with h1 h2
      subst h1 h2
      exact ⟨by omega, (fun _ hc => by cases hc), fun _ => rfl⟩
    | some vb =>
      rw [hvb] at h; dsimp only at h
      cases hcnt : readU32LE buf (cursor + vb.countOffset) with
      | none => rw [hcnt] at h; cases h
      | some cnt =>
        rw [hcnt] at h; dsimp only at h
        split at h
        · injection h with hPair
          injection hPair with h1 h2
          subst h1 h2
          exact ⟨by omega, (fun _ hc => by cases hc), fun _ => rfl⟩
        · cases h
  | some vda =>
    rw [hvda] at h; dsimp only at h
    cases har : readU32LE buf (cursor + vda.countOffset) with
    | none => rw [har] at h; cases h
    | some ar =>
      rw [har] at h; dsimp only at h
      split at h
      · rename_i harLe
        cases hvb : v.varBytes with
        | none =>
          rw [hvb] at h; dsimp only at h
          injection h with hPair
          injection hPair with h1 h2
          subst h1 h2
          refine ⟨by omega, ?_, fun hc => by cases hc⟩
          intro vda' hEq
          injection hEq with hEq'
          subst hEq'
          exact ⟨har, harLe⟩
        | some vb =>
          rw [hvb] at h; dsimp only at h
          cases hex : readU32LE buf (cursor + vb.countOffset) with
          | none => rw [hex] at h; cases h
          | some ex =>
            rw [hex] at h; dsimp only at h
            split at h
            · injection h with hPair
              injection hPair with h1 h2
              subst h1 h2
              refine ⟨by omega, ?_, fun hc => by cases hc⟩
              intro vda' hEq
              injection hEq with hEq'
              subst hEq'
              exact ⟨har, harLe⟩
            · cases h
      · cases h

private theorem validateAuxRecord_sound (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (H : ParsedHeader) (idx cursor nextCursor : Nat)
    (h : validateAuxRecord s buf H idx cursor = some nextCursor) :
    readU32LE buf (H.auxDirOff + idx * 4) = some cursor ∧
    cursor % s.auxPool.align = 0 ∧
    ∃ v recSize,
      v ∈ s.auxPool.variants ∧
      readU8 buf cursor = some v.tag ∧
      8 ≤ recSize ∧
      v.fixedSize ≤ recSize ∧
      cursor + recSize ≤ nextCursor ∧
      nextCursor ≤ H.auxDataEnd := by
  unfold validateAuxRecord at h
  cases hdir : readU32LE buf (H.auxDirOff + idx * 4) with
  | none => rw [hdir] at h; cases h
  | some dirOff =>
    rw [hdir] at h; dsimp only at h
    split at h
    · rename_i hDirAl
      simp only [Bool.and_eq_true, beq_iff_eq] at hDirAl
      obtain ⟨hEqDir, hAl⟩ := hDirAl
      rw [hEqDir] at hdir
      cases htag : readU8 buf cursor with
      | none => rw [htag] at h; cases h
      | some tag =>
        rw [htag] at h; dsimp only at h
        cases hvar : findVariant s.auxPool.variants tag with
        | none => rw [hvar] at h; cases h
        | some v =>
          rw [hvar] at h; dsimp only at h
          split at h
          · cases hvs : computeVarSize buf cursor v with
            | none => rw [hvs] at h; cases h
            | some pair =>
              rw [hvs] at h
              obtain ⟨recSize, arity⟩ := pair
              dsimp only at h
              split at h
              · rename_i hBounds
                injection h with hNext
                subst hNext
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds
                have ⟨hmem, hvtag⟩ := findVariant_mem hvar
                have hv8 := hs.auxVariantsFixedGe8 v hmem
                have ⟨hge, _, _⟩ := computeVarSize_ge buf cursor v recSize arity hvs
                have halGe := alignUp_ge (cursor + recSize) s.auxPool.align hs.auxAlignPos
                subst hvtag
                exact ⟨congrArg some hEqDir, hAl, v, recSize, hmem, rfl, by omega, by omega, halGe, hBounds.2⟩
              · cases h
          · cases h
    · cases h

/-- Inductive soundness of the single-pass auxiliary pool loop. -/
private theorem validateAuxLoop_sound (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (H : ParsedHeader) :
    ∀ rem cursor finalCursor,
      rem ≤ H.auxCount →
      H.auxDataOff ≤ cursor →
      validateAuxLoop s buf H rem cursor = some finalCursor →
      ∃ (auxSpan : Nat → Span) (auxTag : Nat → Nat),
        let base := H.auxCount - rem
        (∀ a, base ≤ a → a < H.auxCount →
          readU32LE buf (H.auxDirOff + a * 4) = some (auxSpan a).start ∧
          cursor ≤ (auxSpan a).start ∧
          (auxSpan a).within H.auxDataOff H.auxDataEnd ∧
          (auxSpan a).aligned s.auxPool.align ∧
          8 ≤ (auxSpan a).len ∧
          readU8 buf (auxSpan a).start = some (auxTag a) ∧
          ∃ v, v ∈ s.auxPool.variants ∧ v.tag = auxTag a ∧ v.fixedSize ≤ (auxSpan a).len) ∧
        (∀ a, base ≤ a → a + 1 < H.auxCount → (auxSpan a).endOff ≤ (auxSpan (a + 1)).start) := by
  intro rem
  induction rem with
  | zero =>
    intro cursor finalCursor _ _ _
    refine ⟨fun _ => ⟨0, 0⟩, fun _ => 0, ?_, ?_⟩
    · intro a ha1 ha2; omega
    · intro a ha1 ha2; omega
  | succ r ih =>
    intro cursor finalCursor hrem hlo hloop
    unfold validateAuxLoop at hloop
    cases hrec : validateAuxRecord s buf H (H.auxCount - (r + 1)) cursor with
    | none => rw [hrec] at hloop; cases hloop
    | some nextCursor =>
      rw [hrec] at hloop; dsimp only at hloop
      have ⟨hdir, hAl, v, recSize, hmem, htag, h8, hfv, hNextGe, hNextLe⟩ :=
        validateAuxRecord_sound s hs buf H (H.auxCount - (r + 1)) cursor nextCursor hrec
      have hloNext : H.auxDataOff ≤ nextCursor := by omega
      have ⟨fSpan, fTag, hAll, hMono⟩ := ih nextCursor finalCursor (by omega) hloNext hloop
      let idx := H.auxCount - (r + 1)
      let span' : Nat → Span := fun a => if a = idx then ⟨cursor, recSize⟩ else fSpan a
      let tag' : Nat → Nat := fun a => if a = idx then v.tag else fTag a
      refine ⟨span', tag', ?_, ?_⟩
      · intro a ha1 ha2
        by_cases hEq : a = idx
        · subst hEq
          simp only [span', tag', ↓reduceIte]
          refine ⟨hdir, Nat.le_refl _, ⟨hlo, by unfold Span.endOff; dsimp only; omega⟩, hAl, h8, htag,
                  v, hmem, rfl, hfv⟩
        · have hge : H.auxCount - r ≤ a := by omega
          simp only [span', tag', hEq, ↓reduceIte]
          have ⟨hd, hc, hw, hal, hl8, ht, hv⟩ := hAll a hge ha2
          exact ⟨hd, by omega, hw, hal, hl8, ht, hv⟩
      · intro a ha1 ha2
        by_cases hEq : a = idx
        · subst hEq
          have hne : idx + 1 ≠ idx := by omega
          simp only [span', ↓reduceIte, hne]
          have hnextIdx : H.auxCount - r ≤ idx + 1 := by omega
          have ⟨_, hc, _, _, _, _, _⟩ := hAll (idx + 1) hnextIdx ha2
          unfold Span.endOff
          dsimp only
          omega
        · have hge : H.auxCount - r ≤ a := by omega
          have hne1 : a ≠ idx := hEq
          have hne2 : a + 1 ≠ idx := by omega
          simp only [span', hne1, hne2, ↓reduceIte]
          exact hMono a hge ha2

/-- Raw buffer-level DAG link validity (before resolving directory entries to `primSpan`). -/
private def RawDagLinkValid (buf : Array UInt8) (H : ParsedHeader)
    (idx cursor fieldOff allowedMask : Nat) (nullable : Bool) : Prop :=
  ∃ relOff targetIdx,
    readI32LE buf fieldOff = some relOff ∧
    readU32LE buf (fieldOff + 4) = some targetIdx ∧
    ((targetIdx = ZC_NULL_IDX ∧ nullable = true ∧ relOff = 0) ∨
     (targetIdx < idx ∧
      relOff < 0 ∧
      ∃ targetOff targetTag,
        readU32LE buf (H.primDirOff + targetIdx * 4) = some targetOff ∧
        (cursor : Int) + relOff = (targetOff : Int) ∧
        readU8 buf targetOff = some targetTag ∧
        tagAllowed allowedMask targetTag = true))

/-- Raw buffer-level cross-pool link validity (before resolving directory entries to `auxSpan`). -/
private def RawCrossLinkValid (buf : Array UInt8) (H : ParsedHeader)
    (cursor fieldOff allowedAuxMask : Nat) (nullable : Bool) : Prop :=
  ∃ relOff auxIdx,
    readI32LE buf fieldOff = some relOff ∧
    readU32LE buf (fieldOff + 4) = some auxIdx ∧
    ((auxIdx = ZC_NULL_IDX ∧ nullable = true ∧ relOff = 0) ∨
     (auxIdx < H.auxCount ∧
      ∃ auxOff auxTag,
        readU32LE buf (H.auxDirOff + auxIdx * 4) = some auxOff ∧
        (cursor : Int) + relOff = (auxOff : Int) ∧
        readU8 buf auxOff = some auxTag ∧
        tagAllowed allowedAuxMask auxTag = true))

private theorem validateDagRefAt_sound (buf : Array UInt8) (H : ParsedHeader)
    (idx cursor fieldOff allowedMask : Nat) (nullable : Bool)
    (h : validateDagRefAt buf H idx cursor fieldOff allowedMask nullable = true) :
    RawDagLinkValid buf H idx cursor fieldOff allowedMask nullable := by
  unfold validateDagRefAt at h
  cases hrel : readI32LE buf fieldOff with
  | none => rw [hrel] at h; cases h
  | some relOff =>
    rw [hrel] at h
    cases htidx : readU32LE buf (fieldOff + 4) with
    | none => rw [htidx] at h; cases h
    | some targetIdx =>
      rw [htidx] at h; dsimp only at h
      split at h
      · rename_i hNull
        simp only [beq_iff_eq] at hNull
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨relOff, targetIdx, hrel, htidx, Or.inl ⟨hNull, h.1, h.2⟩⟩
      · split at h
        · rename_i hRankNeg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hRankNeg
          cases htoff : readU32LE buf (H.primDirOff + targetIdx * 4) with
          | none => rw [htoff] at h; cases h
          | some targetOff =>
            rw [htoff] at h; dsimp only at h
            split at h
            · rename_i hMatch
              simp only [beq_iff_eq] at hMatch
              cases httag : readU8 buf targetOff with
              | none => rw [httag] at h; cases h
              | some targetTag =>
                rw [httag] at h; dsimp only at h
                exact ⟨relOff, targetIdx, hrel, htidx,
                  Or.inr ⟨hRankNeg.1, hRankNeg.2, targetOff, targetTag, htoff, hMatch, httag, h⟩⟩
            · cases h
        · cases h

private theorem validateCrossRefAt_sound (buf : Array UInt8) (H : ParsedHeader)
    (cursor fieldOff allowedAuxMask : Nat) (nullable : Bool)
    (h : validateCrossRefAt buf H cursor fieldOff allowedAuxMask nullable = true) :
    RawCrossLinkValid buf H cursor fieldOff allowedAuxMask nullable := by
  unfold validateCrossRefAt at h
  cases hrel : readI32LE buf fieldOff with
  | none => rw [hrel] at h; cases h
  | some relOff =>
    rw [hrel] at h
    cases haidx : readU32LE buf (fieldOff + 4) with
    | none => rw [haidx] at h; cases h
    | some auxIdx =>
      rw [haidx] at h; dsimp only at h
      split at h
      · rename_i hNull
        simp only [beq_iff_eq] at hNull
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨relOff, auxIdx, hrel, haidx, Or.inl ⟨hNull, h.1, h.2⟩⟩
      · split at h
        · rename_i hLt
          cases haoff : readU32LE buf (H.auxDirOff + auxIdx * 4) with
          | none => rw [haoff] at h; cases h
          | some auxOff =>
            rw [haoff] at h; dsimp only at h
            split at h
            · rename_i hMatch
              simp only [beq_iff_eq] at hMatch
              cases hatag : readU8 buf auxOff with
              | none => rw [hatag] at h; cases h
              | some auxTag =>
                rw [hatag] at h; dsimp only at h
                exact ⟨relOff, auxIdx, hrel, haidx,
                  Or.inr ⟨hLt, auxOff, auxTag, haoff, hMatch, hatag, h⟩⟩
            · cases h
        · cases h

private theorem validateFixedFields_sound (buf : Array UInt8) (H : ParsedHeader)
    (idx cursor : Nat) (fs : List FieldSpec)
    (h : validateFixedFields buf H idx cursor fs = true) :
    (∀ f mask nullable, f ∈ fs → f.kind = .dagRef mask nullable →
      RawDagLinkValid buf H idx cursor (cursor + f.offset) mask nullable) ∧
    (∀ f mask nullable, f ∈ fs → f.kind = .crossRef mask nullable →
      RawCrossLinkValid buf H cursor (cursor + f.offset) mask nullable) := by
  induction fs with
  | nil =>
    exact ⟨(fun _ _ _ hm _ => by cases hm), (fun _ _ _ hm _ => by cases hm)⟩
  | cons a rest ih =>
    unfold validateFixedFields at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hHead, hTail⟩ := h
    have ⟨ihDag, ihCross⟩ := ih hTail
    refine ⟨?_, ?_⟩
    · intro f mask nullable hmem hkind
      cases hmem with
      | head =>
        rw [hkind] at hHead
        exact validateDagRefAt_sound buf H idx cursor (cursor + a.offset) mask nullable hHead
      | tail _ hrest => exact ihDag f mask nullable hrest hkind
    · intro f mask nullable hmem hkind
      cases hmem with
      | head =>
        rw [hkind] at hHead
        exact validateCrossRefAt_sound buf H cursor (cursor + a.offset) mask nullable hHead
      | tail _ hrest => exact ihCross f mask nullable hrest hkind

private theorem validateVarDagRefs_sound (buf : Array UInt8) (H : ParsedHeader)
    (idx cursor baseOff allowedMask : Nat) :
    ∀ rem startK,
      validateVarDagRefs buf H idx cursor baseOff allowedMask rem startK = true →
      ∀ k, startK ≤ k → k < startK + rem →
        RawDagLinkValid buf H idx cursor (baseOff + k * 8) allowedMask false := by
  intro rem
  induction rem with
  | zero => intro startK _ k h1 h2; omega
  | succ r ih =>
    intro startK h k hk1 hk2
    unfold validateVarDagRefs at h
    simp only [Bool.and_eq_true] at h
    by_cases hEq : k = startK
    · subst hEq
      exact validateDagRefAt_sound buf H idx cursor (baseOff + k * 8) allowedMask false h.1
    · exact ih (startK + 1) h.2 k (by omega) (by omega)

private theorem validatePrimRecord_sound (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (H : ParsedHeader) (idx cursor nextCursor : Nat)
    (h : validatePrimRecord s buf H idx cursor = some nextCursor) :
    readU32LE buf (H.primDirOff + idx * 4) = some cursor ∧
    cursor % s.primaryPool.align = 0 ∧
    ∃ v recSize,
      v ∈ s.primaryPool.variants ∧
      readU8 buf cursor = some v.tag ∧
      8 ≤ recSize ∧
      v.fixedSize ≤ recSize ∧
      cursor + recSize ≤ nextCursor ∧
      nextCursor ≤ H.primDataEnd ∧
      (∀ f mask nullable, f ∈ v.fixedFields → f.kind = .dagRef mask nullable →
        RawDagLinkValid buf H idx cursor (cursor + f.offset) mask nullable) ∧
      (∀ f mask nullable, f ∈ v.fixedFields → f.kind = .crossRef mask nullable →
        RawCrossLinkValid buf H cursor (cursor + f.offset) mask nullable) ∧
      (∀ vda, v.varDagRefs = some vda →
        ∃ arity,
          readU32LE buf (cursor + vda.countOffset) = some arity ∧
          arity ≤ vda.maxCount ∧
          v.fixedSize + arity * 8 ≤ recSize ∧
          ∀ k, k < arity →
            RawDagLinkValid buf H idx cursor (cursor + v.fixedSize + k * 8) vda.allowedTagMask false) := by
  unfold validatePrimRecord at h
  cases hdir : readU32LE buf (H.primDirOff + idx * 4) with
  | none => rw [hdir] at h; cases h
  | some dirOff =>
    rw [hdir] at h; dsimp only at h
    split at h
    · rename_i hDirAl
      simp only [Bool.and_eq_true, beq_iff_eq] at hDirAl
      obtain ⟨hEqDir, hAl⟩ := hDirAl
      rw [hEqDir] at hdir
      cases htag : readU8 buf cursor with
      | none => rw [htag] at h; cases h
      | some tag =>
        rw [htag] at h; dsimp only at h
        cases hvar : findVariant s.primaryPool.variants tag with
        | none => rw [hvar] at h; cases h
        | some v =>
          rw [hvar] at h; dsimp only at h
          split at h
          · cases hvs : computeVarSize buf cursor v with
            | none => rw [hvs] at h; cases h
            | some pair =>
              rw [hvs] at h
              obtain ⟨recSize, arity⟩ := pair
              dsimp only at h
              split at h
              · rename_i hBounds
                split at h
                · rename_i hFields
                  have ⟨hmem, hvtag⟩ := findVariant_mem hvar
                  have hv8 := hs.primVariantsFixedGe8 v hmem
                  have ⟨hge, hVdaInfo, _⟩ := computeVarSize_ge buf cursor v recSize arity hvs
                  have halGe := alignUp_ge (cursor + recSize) s.primaryPool.align hs.primAlignPos
                  have ⟨hDagF, hCrossF⟩ := validateFixedFields_sound buf H idx cursor v.fixedFields hFields
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds
                  cases hvda0 : v.varDagRefs with
                  | none =>
                    rw [hvda0] at h
                    dsimp only at h
                    injection h with hNext
                    subst hNext hvtag
                    refine ⟨congrArg some hEqDir, hAl, v, recSize, hmem, rfl, by omega, by omega,
                            halGe, hBounds.2, hDagF, hCrossF, ?_⟩
                    intro vda hc; rw [hvda0] at hc; cases hc
                  | some vda0 =>
                    rw [hvda0] at h
                    dsimp only at h
                    split at h
                    · rename_i hVarOk
                      injection h with hNext
                      subst hNext hvtag
                      refine ⟨congrArg some hEqDir, hAl, v, recSize, hmem, rfl, by omega, by omega,
                              halGe, hBounds.2, hDagF, hCrossF, ?_⟩
                      intro vda hvda
                      rw [hvda0] at hvda
                      injection hvda with hvdaEq
                      subst hvdaEq
                      have ⟨harRead, harMax⟩ := hVdaInfo vda0 hvda0
                      have hVarSound := validateVarDagRefs_sound buf H idx cursor (cursor + v.fixedSize)
                        vda0.allowedTagMask arity 0 hVarOk
                      exact ⟨arity, harRead, harMax, hge, fun k hk => hVarSound k (Nat.zero_le _) (by omega)⟩
                    · cases h
                · cases h
              · cases h
          · cases h
    · cases h

/-- Inductive soundness of the single-pass primary DAG pool loop. -/
private theorem validatePrimLoop_sound (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (H : ParsedHeader) :
    ∀ rem cursor finalCursor,
      rem ≤ H.primCount →
      H.primDataOff ≤ cursor →
      validatePrimLoop s buf H rem cursor = some finalCursor →
      ∃ (primSpan : Nat → Span) (primTag : Nat → Nat),
        let base := H.primCount - rem
        (∀ i, base ≤ i → i < H.primCount →
          readU32LE buf (H.primDirOff + i * 4) = some (primSpan i).start ∧
          cursor ≤ (primSpan i).start ∧
          (primSpan i).within H.primDataOff H.primDataEnd ∧
          (primSpan i).aligned s.primaryPool.align ∧
          8 ≤ (primSpan i).len ∧
          readU8 buf (primSpan i).start = some (primTag i) ∧
          ∃ v, v ∈ s.primaryPool.variants ∧ v.tag = primTag i ∧
            v.fixedSize ≤ (primSpan i).len ∧
            (∀ f mask nullable, f ∈ v.fixedFields → f.kind = .dagRef mask nullable →
              RawDagLinkValid buf H i (primSpan i).start ((primSpan i).start + f.offset) mask nullable) ∧
            (∀ f mask nullable, f ∈ v.fixedFields → f.kind = .crossRef mask nullable →
              RawCrossLinkValid buf H (primSpan i).start ((primSpan i).start + f.offset) mask nullable) ∧
            (∀ vda, v.varDagRefs = some vda →
              ∃ arity,
                readU32LE buf ((primSpan i).start + vda.countOffset) = some arity ∧
                arity ≤ vda.maxCount ∧
                v.fixedSize + arity * 8 ≤ (primSpan i).len ∧
                ∀ k, k < arity →
                  RawDagLinkValid buf H i (primSpan i).start
                    ((primSpan i).start + v.fixedSize + k * 8) vda.allowedTagMask false)) ∧
        (∀ i, base ≤ i → i + 1 < H.primCount → (primSpan i).endOff ≤ (primSpan (i + 1)).start) := by
  intro rem
  induction rem with
  | zero =>
    intro cursor finalCursor _ _ _
    refine ⟨fun _ => ⟨0, 0⟩, fun _ => 0, ?_, ?_⟩
    · intro i hi1 hi2; omega
    · intro i hi1 hi2; omega
  | succ r ih =>
    intro cursor finalCursor hrem hlo hloop
    unfold validatePrimLoop at hloop
    cases hrec : validatePrimRecord s buf H (H.primCount - (r + 1)) cursor with
    | none => rw [hrec] at hloop; cases hloop
    | some nextCursor =>
      rw [hrec] at hloop; dsimp only at hloop
      have ⟨hdir, hAl, v, recSize, hmem, htag, h8, hfv, hNextGe, hNextLe, hDagF, hCrossF, hVda⟩ :=
        validatePrimRecord_sound s hs buf H (H.primCount - (r + 1)) cursor nextCursor hrec
      have hloNext : H.primDataOff ≤ nextCursor := by omega
      have ⟨fSpan, fTag, hAll, hMono⟩ := ih nextCursor finalCursor (by omega) hloNext hloop
      let idx := H.primCount - (r + 1)
      let span' : Nat → Span := fun i => if i = idx then ⟨cursor, recSize⟩ else fSpan i
      let tag' : Nat → Nat := fun i => if i = idx then v.tag else fTag i
      refine ⟨span', tag', ?_, ?_⟩
      · intro i hi1 hi2
        by_cases hEq : i = idx
        · subst hEq
          simp only [span', tag', ↓reduceIte]
          exact ⟨hdir, Nat.le_refl _, ⟨hlo, by unfold Span.endOff; dsimp only; omega⟩, hAl, h8, htag,
                 v, hmem, rfl, hfv, hDagF, hCrossF, hVda⟩
        · have hge : H.primCount - r ≤ i := by omega
          simp only [span', tag', hEq, ↓reduceIte]
          have ⟨hd, hc, hw, hal, hl8, ht, hv⟩ := hAll i hge hi2
          exact ⟨hd, by omega, hw, hal, hl8, ht, hv⟩
      · intro i hi1 hi2
        by_cases hEq : i = idx
        · subst hEq
          have hne : idx + 1 ≠ idx := by omega
          simp only [span', ↓reduceIte, hne]
          have hnextIdx : H.primCount - r ≤ idx + 1 := by omega
          have ⟨_, hc, _, _, _, _, _⟩ := hAll (idx + 1) hnextIdx hi2
          unfold Span.endOff
          dsimp only
          omega
        · have hge : H.primCount - r ≤ i := by omega
          have hne1 : i ≠ idx := hEq
          have hne2 : i + 1 ≠ idx := by omega
          simp only [span', hne1, hne2, ↓reduceIte]
          exact hMono i hge hi2

/-- Main Soundness Theorem: every buffer accepted by the single-pass executable validator
    strictly satisfies `ValidBuffer s buf` (bounds, alignment, disjoint spans, strict
    topological DAG rank & offset separation, zero variant aliasing, cross-pool consistency). -/
theorem validateBuffer_sound (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (H : ParsedHeader)
    (hval : validateBuffer s buf = some H) : ValidBuffer s buf := by
  unfold validateBuffer at hval
  cases hph : parseHeader s buf with
  | none => rw [hph] at hval; cases hval
  | some H0 =>
    rw [hph] at hval; dsimp only at hval
    cases haux : validateAuxLoop s buf H0 H0.auxCount H0.auxDataOff with
    | none => rw [haux] at hval; cases hval
    | some auxFin =>
      rw [haux] at hval; dsimp only at hval
      cases hprim : validatePrimLoop s buf H0 H0.primCount H0.primDataOff with
      | none => rw [hprim] at hval; cases hval
      | some primFin =>
        rw [hprim] at hval; dsimp only at hval
        split at hval
        · rename_i hRoot
          injection hval with hEqH
          subst hEqH
          have hHdr := parseHeader_sound s buf H0 hph
          have ⟨auxSpan, auxTag, hAuxAll, hAuxMono⟩ :=
            validateAuxLoop_sound s hs buf H0 H0.auxCount H0.auxDataOff auxFin
              (Nat.le_refl _) (Nat.le_refl _) haux
          have ⟨primSpan, primTag, hPrimAll, hPrimMono⟩ :=
            validatePrimLoop_sound s hs buf H0 H0.primCount H0.primDataOff primFin
              (Nat.le_refl _) (Nat.le_refl _) hprim
          have hPrimPos : ∀ i, i < H0.primCount → 0 < (primSpan i).len := by
            intro i hi
            have ⟨_, _, _, _, h8, _, _⟩ := hPrimAll i (by omega) hi
            omega
          have hPrimStep : ∀ i, i + 1 < H0.primCount → (primSpan i).endOff ≤ (primSpan (i + 1)).start := by
            intro i hi
            exact hPrimMono i (by omega) hi
          have liftDag : ∀ i fieldOff mask nullable, i < H0.primCount →
              RawDagLinkValid buf H0 i (primSpan i).start fieldOff mask nullable →
              DagLinkValid buf primSpan primTag i fieldOff mask nullable := by
            intro i fieldOff mask nullable hi ⟨relOff, targetIdx, hrel, htidx, hbody⟩
            refine ⟨relOff, targetIdx, hrel, htidx, ?_⟩
            cases hbody with
            | inl hNull => exact Or.inl hNull
            | inr hNonNull =>
              obtain ⟨hRank, hNeg, targetOff, targetTag, hDirRead, hAddEq, hTagRead, hMaskOk⟩ := hNonNull
              have htLt : targetIdx < H0.primCount := Nat.lt_trans hRank hi
              have ⟨hDirSpan, _, _, _, _, hTagSpan, _⟩ := hPrimAll targetIdx (by omega) htLt
              rw [hDirSpan] at hDirRead
              injection hDirRead with hOffEq
              subst hOffEq
              rw [hTagSpan] at hTagRead
              injection hTagRead with hTagEq
              subst hTagEq
              have hSep := monotonic_spans_ordered H0.primCount primSpan hPrimPos hPrimStep
                targetIdx i hRank hi
              exact Or.inr ⟨hRank, hNeg, hAddEq, hSep, hMaskOk⟩
          have liftCross : ∀ nodeStart fieldOff mask nullable,
              RawCrossLinkValid buf H0 nodeStart fieldOff mask nullable →
              CrossLinkValid buf H0 auxSpan auxTag nodeStart fieldOff mask nullable := by
            intro nodeStart fieldOff mask nullable ⟨relOff, auxIdx, hrel, haidx, hbody⟩
            refine ⟨relOff, auxIdx, hrel, haidx, ?_⟩
            cases hbody with
            | inl hNull => exact Or.inl hNull
            | inr hNonNull =>
              obtain ⟨hAuxLt, auxOff, auxTagR, hDirRead, hAddEq, hTagRead, hMaskOk⟩ := hNonNull
              have ⟨hDirSpan, _, _, _, _, hTagSpan, _⟩ := hAuxAll auxIdx (by omega) hAuxLt
              rw [hDirSpan] at hDirRead
              injection hDirRead with hOffEq
              subst hOffEq
              rw [hTagSpan] at hTagRead
              injection hTagRead with hTagEq
              subst hTagEq
              exact Or.inr ⟨hAuxLt, hAddEq, hMaskOk⟩
          have hRootValid :
              (H0.primCount = 0 ∧ H0.rootIdx = ZC_NULL_IDX ∧ H0.rootOff = 0) ∨
              (H0.rootIdx < H0.primCount ∧
               H0.rootOff = (primSpan H0.rootIdx).start ∧
               tagAllowed s.rootAllowedTagMask (primTag H0.rootIdx) = true) := by
            unfold validateRoot at hRoot
            split at hRoot
            · rename_i hZero
              simp only [beq_iff_eq] at hZero
              simp only [Bool.and_eq_true, beq_iff_eq] at hRoot
              exact Or.inl ⟨hZero, hRoot.1, hRoot.2⟩
            · split at hRoot
              · rename_i hRLt
                cases hrdir : readU32LE buf (H0.primDirOff + H0.rootIdx * 4) with
                | none => rw [hrdir] at hRoot; cases hRoot
                | some rOff =>
                  rw [hrdir] at hRoot; dsimp only at hRoot
                  split at hRoot
                  · rename_i hROffEq
                    simp only [beq_iff_eq] at hROffEq
                    cases hrtag : readU8 buf rOff with
                    | none => rw [hrtag] at hRoot; cases hRoot
                    | some rTag =>
                      rw [hrtag] at hRoot; dsimp only at hRoot
                      have ⟨hDirS, _, _, _, _, hTagS, _⟩ := hPrimAll H0.rootIdx (by omega) hRLt
                      rw [hDirS] at hrdir
                      injection hrdir with hEqOff
                      subst hEqOff
                      rw [hTagS] at hrtag
                      injection hrtag with hEqTag
                      subst hEqTag
                      exact Or.inr ⟨hRLt, hROffEq.symm, hRoot⟩
                  · cases hRoot
              · cases hRoot
          exact ⟨{
            hdr := H0
            hdrValid := hHdr
            auxSpan := auxSpan
            auxTag := auxTag
            auxDirMatch := fun a ha => (hAuxAll a (by omega) ha).1
            auxInBounds := fun a ha => (hAuxAll a (by omega) ha).2.2.1
            auxAligned := fun a ha => (hAuxAll a (by omega) ha).2.2.2.1
            auxLenGe8 := fun a ha => (hAuxAll a (by omega) ha).2.2.2.2.1
            auxMonotonic := fun a ha => hAuxMono a (by omega) ha
            auxTagValid := fun a ha =>
              ⟨(hAuxAll a (by omega) ha).2.2.2.2.2.1, (hAuxAll a (by omega) ha).2.2.2.2.2.2⟩
            primSpan := primSpan
            primTag := primTag
            primDirMatch := fun i hi => (hPrimAll i (by omega) hi).1
            primInBounds := fun i hi => (hPrimAll i (by omega) hi).2.2.1
            primAligned := fun i hi => (hPrimAll i (by omega) hi).2.2.2.1
            primLenGe8 := fun i hi => (hPrimAll i (by omega) hi).2.2.2.2.1
            primMonotonic := fun i hi => hPrimMono i (by omega) hi
            primNodeValid := fun i hi => by
              have ⟨_, _, _, _, _, hTag, v, hvMem, hvTag, hvFix, hDagRaw, hCrossRaw, hVdaRaw⟩ :=
                hPrimAll i (by omega) hi
              refine ⟨hTag, v, hvMem, hvTag, hvFix, ?_, ?_, ?_⟩
              · intro f mask nullable hf hkind
                exact liftDag i ((primSpan i).start + f.offset) mask nullable hi
                  (hDagRaw f mask nullable hf hkind)
              · intro f mask nullable hf hkind
                exact liftCross (primSpan i).start ((primSpan i).start + f.offset) mask nullable
                  (hCrossRaw f mask nullable hf hkind)
              · intro vda hvda
                obtain ⟨arity, harR, harM, harSz, hElemRaw⟩ := hVdaRaw vda hvda
                exact ⟨arity, harR, harM, harSz, fun k hk =>
                  liftDag i ((primSpan i).start + v.fixedSize + k * 8) vda.allowedTagMask false hi
                    (hElemRaw k hk)⟩
            rootValid := hRootValid
          }⟩
        · cases hval

-- ============================================================================
-- 10. Semantic Safety Corollaries: No-OOB, No-Overlap/Aliasing, DAG Acyclicity
-- ============================================================================

/-- (a) Zero Out-Of-Bounds Reads: every auxiliary record, primary node, and directory entry
    in a certified buffer lies strictly inside `[0, buf.size)`. -/
theorem validBuffer_no_oob (s : Schema) (buf : Array UInt8) (hv : BufferCert s buf) :
    (∀ a, a < hv.hdr.auxCount →
      (hv.auxSpan a).endOff ≤ buf.size ∧ hv.hdr.auxDirOff + a * 4 + 4 ≤ buf.size) ∧
    (∀ i, i < hv.hdr.primCount →
      (hv.primSpan i).endOff ≤ buf.size ∧ hv.hdr.primDirOff + i * 4 + 4 ≤ buf.size) := by
  have hh := hv.hdrValid
  refine ⟨?_, ?_⟩
  · intro a ha
    have ⟨_, hEnd⟩ := hv.auxInBounds a ha
    have h1 := hh.auxToPrimDir
    have h2 := hh.primDirToData
    have h3 := hh.primDataOrder
    have h4 := hh.primDataEndEq
    have h5 := hh.auxDirToData
    have h6 := hh.auxDataOrder
    exact ⟨by omega, by omega⟩
  · intro i hi
    have ⟨_, hEnd⟩ := hv.primInBounds i hi
    have h1 := hh.primDirToData
    have h2 := hh.primDataOrder
    have h3 := hh.primDataEndEq
    exact ⟨by omega, by omega⟩

private theorem add_mod_zero_of_dvd_mod {x y a b : Nat}
    (hx : x % a = 0) (hab : a % b = 0) (hy : y % b = 0) : (x + y) % b = 0 := by
  have hxEq : x = a * (x / a) := by
    have h := Nat.div_add_mod x a
    omega
  have haEq : a = b * (a / b) := by
    have h := Nat.div_add_mod a b
    omega
  have hxb : x % b = 0 := by
    rw [hxEq, haEq, Nat.mul_assoc]
    exact Nat.mul_mod_right b _
  rw [Nat.add_mod, hxb, hy]
  simp

/-- (b) Strict Alignment Guarantees:
    Every directory entry, aux record, primary node, and individual fixed field access
    `((primSpan i).start + f.offset)` is naturally aligned to its required alignment. -/
theorem validBuffer_aligned (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (hv : BufferCert s buf) :
    (hv.hdr.auxDirOff % 4 = 0 ∧ hv.hdr.primDirOff % 4 = 0) ∧
    (∀ a, a < hv.hdr.auxCount → (hv.auxSpan a).start % s.auxPool.align = 0) ∧
    (∀ i, i < hv.hdr.primCount →
      (hv.primSpan i).start % s.primaryPool.align = 0 ∧
      ∀ v, v ∈ s.primaryPool.variants →
        ∀ f, f ∈ v.fixedFields →
          ((hv.primSpan i).start + f.offset) % f.kind.alignOf = 0 ∧
          (hv.primSpan i).start + f.offset + f.kind.byteSize ≤ (hv.primSpan i).start + v.fixedSize) := by
  refine ⟨⟨hv.hdrValid.auxDirAligned, hv.hdrValid.primDirAligned⟩, hv.auxAligned, ?_⟩
  intro i hi
  have hPrimAl := hv.primAligned i hi
  refine ⟨hPrimAl, ?_⟩
  intro v hvMem f hfMem
  have ⟨hFIn, hFAl, hDvd⟩ := hs.primVariantsFieldsInBounds v hvMem f hfMem
  exact ⟨add_mod_zero_of_dvd_mod hPrimAl hDvd hFAl, by omega⟩

/-- (c) Zero Interval Overlap & Zero Variant Type Aliasing:
    - Aux pool and Primary pool spans are globally disjoint from each other,
    - Aux records are pairwise disjoint with unique byte ownership,
    - Primary nodes are pairwise disjoint with unique byte ownership. -/
theorem validBuffer_no_overlap_no_aliasing (s : Schema) (buf : Array UInt8)
    (hv : BufferCert s buf) :
    (∀ a b, a < hv.hdr.auxCount → b < hv.hdr.auxCount → a ≠ b →
      Span.disjoint (hv.auxSpan a) (hv.auxSpan b)) ∧
    (∀ i j, i < hv.hdr.primCount → j < hv.hdr.primCount → i ≠ j →
      Span.disjoint (hv.primSpan i) (hv.primSpan j)) ∧
    (∀ a i, a < hv.hdr.auxCount → i < hv.hdr.primCount →
      Span.disjoint (hv.auxSpan a) (hv.primSpan i)) ∧
    (∀ i j p, i < hv.hdr.primCount → j < hv.hdr.primCount →
      (hv.primSpan i).contains p → (hv.primSpan j).contains p → i = j) := by
  have hAuxPos : ∀ a, a < hv.hdr.auxCount → 0 < (hv.auxSpan a).len := by
    intro a ha; have := hv.auxLenGe8 a ha; omega
  have hPrimPos : ∀ i, i < hv.hdr.primCount → 0 < (hv.primSpan i).len := by
    intro i hi; have := hv.primLenGe8 i hi; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact monotonic_spans_pairwise_disjoint hv.hdr.auxCount hv.auxSpan hAuxPos hv.auxMonotonic
  · exact monotonic_spans_pairwise_disjoint hv.hdr.primCount hv.primSpan hPrimPos hv.primMonotonic
  · intro a i ha hi
    have ⟨_, hAEnd⟩ := hv.auxInBounds a ha
    have ⟨hPStart, _⟩ := hv.primInBounds i hi
    have h1 := hv.hdrValid.auxToPrimDir
    have h2 := hv.hdrValid.primDirToData
    exact Or.inl (by omega)
  · exact monotonic_spans_unique_owner hv.hdr.primCount hv.primSpan hPrimPos hv.primMonotonic

/-- (d) Strict DAG Acyclicity: EVERY directed edge in a certified buffer strictly decreases both
    topological index (`w < u`) and byte offset (`endOff w ≤ start u`), so NO cycle of ANY
    length (`1, 2, ..., k`) can exist in the validated buffer. -/
theorem validBuffer_dag_acyclic (s : Schema) (buf : Array UInt8) (hv : BufferCert s buf)
    (hUniqueTags : ∀ v1 v2, v1 ∈ s.primaryPool.variants → v2 ∈ s.primaryPool.variants →
      v1.tag = v2.tag → v1 = v2) :
    (∀ u w, ValidDagEdge s buf hv.hdr hv.primSpan hv.primTag u w →
      w < u ∧ (hv.primSpan w).endOff ≤ (hv.primSpan u).start) ∧
    (∀ u, ¬ Reachable (ValidDagEdge s buf hv.hdr hv.primSpan hv.primTag) u u) := by
  have hEdgeDec : ∀ u w, ValidDagEdge s buf hv.hdr hv.primSpan hv.primTag u w →
      w < u ∧ (hv.primSpan w).endOff ≤ (hv.primSpan u).start := by
    intro u w ⟨huLt, v, hvMem, hvTag, hCases⟩
    have ⟨_, v0, hv0Mem, hv0Tag, _, hFixDag, _, hVarDag⟩ := hv.primNodeValid u huLt
    have hvEq : v = v0 := hUniqueTags v v0 hvMem hv0Mem (by omega)
    subst hvEq
    cases hCases with
    | inl hFix =>
      obtain ⟨f, mask, nullable, relOff, hfMem, hfKind, _, hwRead, hwNeNull⟩ := hFix
      have ⟨relOff', targetIdx, _, htRead, hBody⟩ := hFixDag f mask nullable hfMem hfKind
      rw [hwRead] at htRead
      injection htRead with hIdxEq
      subst hIdxEq
      cases hBody with
      | inl hNull => exact False.elim (hwNeNull hNull.1)
      | inr hOk => exact ⟨hOk.1, hOk.2.2.2.1⟩
    | inr hVar =>
      obtain ⟨vda, arity, k, relOff, hvdaEq, harRead, hkLt, _, hwRead, hwNeNull⟩ := hVar
      have ⟨arity', harRead', _, _, hElemDag⟩ := hVarDag vda hvdaEq
      rw [harRead] at harRead'
      injection harRead' with hArEq
      subst hArEq
      have ⟨relOff', targetIdx, _, htRead, hBody⟩ := hElemDag k hkLt
      rw [hwRead] at htRead
      injection htRead with hIdxEq
      subst hIdxEq
      cases hBody with
      | inl hNull => exact False.elim (hwNeNull hNull.1)
      | inr hOk => exact ⟨hOk.1, hOk.2.2.2.1⟩
  refine ⟨hEdgeDec, ?_⟩
  exact strict_rank_acyclic (ValidDagEdge s buf hv.hdr hv.primSpan hv.primTag) (fun x => x)
    (fun u w h => (hEdgeDec u w h).1)

/-- Helper proving distinct tags in a schema with `variantTagsUnique = true`. -/
theorem variantTagsUnique_sound : ∀ vs, variantTagsUnique vs = true →
    ∀ v1 v2, v1 ∈ vs → v2 ∈ vs → v1.tag = v2.tag → v1 = v2 := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hm1 _ _; cases hm1
  | cons a rest ih =>
    intro hu v1 v2 hm1 hm2 htag
    unfold variantTagsUnique at hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    have hAllNe := all_mem_of_list_all hu.1.2
    cases hm1 with
    | head =>
      cases hm2 with
      | head => rfl
      | tail _ h2 =>
        have hne := hAllNe v2 h2
        simp only [bne_iff_ne, ne_eq] at hne
        exact False.elim (hne htag.symm)
    | tail _ h1 =>
      cases hm2 with
      | head =>
        have hne := hAllNe v1 h1
        simp only [bne_iff_ne, ne_eq] at hne
        exact False.elim (hne htag)
      | tail _ h2 => exact ih hu.2 v1 v2 h1 h2 htag

/-- (e) Cross-Pool Bounds, Alignment & Tag Consistency Corollary:
    Every non-null cross-pool reference inside any primary node resolves to an exact,
    aligned, in-bounds auxiliary record start whose tag satisfies the field's `allowedAuxMask`. -/
theorem validBuffer_cross_pool_consistent (s : Schema) (buf : Array UInt8)
    (hv : BufferCert s buf) (i : Nat) (hi : i < hv.hdr.primCount)
    (v : VariantSpec) (hvMem : v ∈ s.primaryPool.variants) (hvTag : v.tag = hv.primTag i)
    (hUniqueTags : ∀ v1 v2, v1 ∈ s.primaryPool.variants → v2 ∈ s.primaryPool.variants →
      v1.tag = v2.tag → v1 = v2)
    (f : FieldSpec) (mask : Nat) (nullable : Bool)
    (hfMem : f ∈ v.fixedFields) (hfKind : f.kind = .crossRef mask nullable)
    (relOff : Int) (auxIdx : Nat)
    (hRel : readI32LE buf ((hv.primSpan i).start + f.offset) = some relOff)
    (hIdx : readU32LE buf ((hv.primSpan i).start + f.offset + 4) = some auxIdx)
    (hNonNull : auxIdx ≠ ZC_NULL_IDX) :
    auxIdx < hv.hdr.auxCount ∧
    ((hv.primSpan i).start : Int) + relOff = ((hv.auxSpan auxIdx).start : Int) ∧
    (hv.auxSpan auxIdx).within hv.hdr.auxDataOff hv.hdr.auxDataEnd ∧
    (hv.auxSpan auxIdx).aligned s.auxPool.align ∧
    tagAllowed mask (hv.auxTag auxIdx) = true := by
  have ⟨_, v0, hv0Mem, hv0Tag, _, _, hCrossAll, _⟩ := hv.primNodeValid i hi
  have hvEq : v = v0 := hUniqueTags v v0 hvMem hv0Mem (by omega)
  subst hvEq
  have ⟨relOff', auxIdx', hRel', hIdx', hBody⟩ := hCrossAll f mask nullable hfMem hfKind
  rw [hRel] at hRel'; injection hRel' with hREq; subst hREq
  rw [hIdx] at hIdx'; injection hIdx' with hIEq; subst hIEq
  cases hBody with
  | inl hNull => exact False.elim (hNonNull hNull.1)
  | inr hOk =>
    obtain ⟨hLt, hAdd, hMask⟩ := hOk
    exact ⟨hLt, hAdd, hv.auxInBounds auxIdx hLt, hv.auxAligned auxIdx hLt, hMask⟩

-- ============================================================================
-- 11. Worst-Case O(N) Linear Step Bound & Unconditional Termination
-- ============================================================================

/-- Exact step counter for `validateAuxLoop` (1 step per record inspected). -/
def auxLoopSteps (s : Schema) (buf : Array UInt8) (H : ParsedHeader) : Nat → Nat → Nat
  | 0, _ => 1
  | rem + 1, cursor =>
    match validateAuxRecord s buf H (H.auxCount - (rem + 1)) cursor with
    | none => 1
    | some nextCursor => 1 + auxLoopSteps s buf H rem nextCursor

/-- Exact step counter for inspecting one primary record (fixed fields + bounded `varDagRefs`). -/
def primRecordSteps (s : Schema) (buf : Array UInt8) (H : ParsedHeader)
    (idx cursor : Nat) : Nat :=
  match readU32LE buf (H.primDirOff + idx * 4) with
  | none => 1
  | some dirOff =>
    if dirOff == cursor && cursor % s.primaryPool.align == 0 then
      match readU8 buf cursor with
      | none => 1
      | some tag =>
        match findVariant s.primaryPool.variants tag with
        | none => 1
        | some v =>
          if cursor + v.fixedSize ≤ H.primDataEnd then
            match computeVarSize buf cursor v with
            | none => 1
            | some (recSize, arity) =>
              let nextCursor := alignUp (cursor + recSize) s.primaryPool.align
              if cursor + recSize ≤ H.primDataEnd && nextCursor ≤ H.primDataEnd then
                1 + v.fixedFields.length +
                  (match v.varDagRefs with | none => 0 | some _ => arity)
              else 1
          else 1
    else 1

/-- Exact step counter for `validatePrimLoop`. -/
def primLoopSteps (s : Schema) (buf : Array UInt8) (H : ParsedHeader) : Nat → Nat → Nat
  | 0, _ => 1
  | rem + 1, cursor =>
    match validatePrimRecord s buf H (H.primCount - (rem + 1)) cursor with
    | none => primRecordSteps s buf H (H.primCount - (rem + 1)) cursor
    | some nextCursor =>
      primRecordSteps s buf H (H.primCount - (rem + 1)) cursor +
        primLoopSteps s buf H rem nextCursor

/-- Total validator steps executed on ANY buffer `buf` (valid OR adversarial/rejected). -/
def validateBufferSteps (s : Schema) (buf : Array UInt8) : Nat :=
  match parseHeader s buf with
  | none => 1
  | some H =>
    1 + auxLoopSteps s buf H H.auxCount H.auxDataOff +
      match validateAuxLoop s buf H H.auxCount H.auxDataOff with
      | none => 0
      | some _ => primLoopSteps s buf H H.primCount H.primDataOff

private theorem auxLoopSteps_linear (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (H : ParsedHeader) :
    ∀ rem cursor, cursor ≤ H.auxDataEnd →
      auxLoopSteps s buf H rem cursor ≤ (H.auxDataEnd - cursor) / 8 + 1 := by
  intro rem
  induction rem with
  | zero => intro cursor _; unfold auxLoopSteps; omega
  | succ r ih =>
    intro cursor hle
    unfold auxLoopSteps
    cases hrec : validateAuxRecord s buf H (H.auxCount - (r + 1)) cursor with
    | none => dsimp only; omega
    | some nextCursor =>
      dsimp only
      have ⟨_, _, _, recSize, _, _, h8, _, hNextGe, hNextLe⟩ :=
        validateAuxRecord_sound s hs buf H (H.auxCount - (r + 1)) cursor nextCursor hrec
      have hih := ih nextCursor hNextLe
      have hStepBytes : 8 ≤ nextCursor - cursor := by omega
      have hDiv : (H.auxDataEnd - nextCursor) / 8 + 1 ≤ (H.auxDataEnd - cursor) / 8 := by omega
      omega

private theorem primRecordSteps_bound (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (H : ParsedHeader) (idx cursor : Nat) (hle : cursor ≤ H.primDataEnd) :
    (primRecordSteps s buf H idx cursor ≤
      (1 + maxPrimaryFixedFields s) * ((H.primDataEnd - cursor) / 8) + (1 + maxPrimaryFixedFields s)) ∧
    (∀ nextCursor, validatePrimRecord s buf H idx cursor = some nextCursor →
      nextCursor ≤ H.primDataEnd ∧
      primRecordSteps s buf H idx cursor ≤ (1 + maxPrimaryFixedFields s) * ((nextCursor - cursor) / 8)) := by
  unfold primRecordSteps validatePrimRecord
  cases hdir : readU32LE buf (H.primDirOff + idx * 4) with
  | none =>
    dsimp only
    exact ⟨by omega, fun _ hc => by cases hc⟩
  | some dirOff =>
    dsimp only
    split
    · cases htag : readU8 buf cursor with
      | none =>
        dsimp only
        exact ⟨by omega, fun _ hc => by cases hc⟩
      | some tag =>
        dsimp only
        cases hvar : findVariant s.primaryPool.variants tag with
        | none =>
          dsimp only
          exact ⟨by omega, fun _ hc => by cases hc⟩
        | some v =>
          dsimp only
          split
          · cases hvs : computeVarSize buf cursor v with
            | none =>
              dsimp only
              exact ⟨by omega, fun _ hc => by cases hc⟩
            | some pair =>
              obtain ⟨recSize, arity⟩ := pair
              dsimp only
              split
              · rename_i hBounds
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds
                have ⟨hmem, _⟩ := findVariant_mem hvar
                have hv8 := hs.primVariantsFixedGe8 v hmem
                have hFlLe : v.fixedFields.length ≤ maxPrimaryFixedFields s :=
                  maxPoolFixedFields_ge hmem
                have ⟨hge, _, _⟩ := computeVarSize_ge buf cursor v recSize arity hvs
                have halGe := alignUp_ge (cursor + recSize) s.primaryPool.align hs.primAlignPos
                have hDiv1 : 1 + arity ≤ (H.primDataEnd - cursor) / 8 := by omega
                have hDiv2 : 1 + arity ≤ (alignUp (cursor + recSize) s.primaryPool.align - cursor) / 8 := by
                  omega
                have hStepLe : 1 + v.fixedFields.length +
                    (match v.varDagRefs with | none => 0 | some _ => arity) ≤
                    (1 + maxPrimaryFixedFields s) * (1 + arity) := by
                  cases hvda : v.varDagRefs with
                  | none =>
                    simp only
                    have hmul : (1 + maxPrimaryFixedFields s) * 1 ≤
                        (1 + maxPrimaryFixedFields s) * (1 + arity) :=
                      Nat.mul_le_mul_left _ (by omega)
                    omega
                  | some _ =>
                    simp only
                    have h2 : arity ≤ (1 + maxPrimaryFixedFields s) * arity :=
                      Nat.le_mul_of_pos_left arity (by omega)
                    have h3 : (1 + maxPrimaryFixedFields s) * (1 + arity) =
                        (1 + maxPrimaryFixedFields s) + (1 + maxPrimaryFixedFields s) * arity := by
                      rw [Nat.mul_add, Nat.mul_one]
                    omega
                refine ⟨?_, ?_⟩
                · have hmul := Nat.mul_le_mul_left (1 + maxPrimaryFixedFields s) hDiv1
                  omega
                · intro nextCursor hNext
                  split at hNext
                  · cases hvda0 : v.varDagRefs with
                    | none =>
                      rw [hvda0] at hNext
                      dsimp only at hNext
                      injection hNext with hEqN
                      subst hEqN
                      have hmul := Nat.mul_le_mul_left (1 + maxPrimaryFixedFields s) hDiv2
                      rw [hvda0] at hStepLe
                      dsimp only at hStepLe
                      exact ⟨hBounds.2, Nat.le_trans hStepLe hmul⟩
                    | some vda0 =>
                      rw [hvda0] at hNext
                      dsimp only at hNext
                      split at hNext
                      · injection hNext with hEqN
                        subst hEqN
                        have hmul := Nat.mul_le_mul_left (1 + maxPrimaryFixedFields s) hDiv2
                        rw [hvda0] at hStepLe
                        dsimp only at hStepLe
                        exact ⟨hBounds.2, Nat.le_trans hStepLe hmul⟩
                      · cases hNext
                  · cases hNext
              · exact ⟨by omega, fun _ hc => by cases hc⟩
          · exact ⟨by omega, fun _ hc => by cases hc⟩
    · exact ⟨by omega, fun _ hc => by cases hc⟩

private theorem primLoopSteps_linear (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) (H : ParsedHeader) :
    ∀ rem cursor, cursor ≤ H.primDataEnd →
      primLoopSteps s buf H rem cursor ≤
        (1 + maxPrimaryFixedFields s) * ((H.primDataEnd - cursor) / 8) + (1 + maxPrimaryFixedFields s) := by
  intro rem
  induction rem with
  | zero => intro cursor _; unfold primLoopSteps; omega
  | succ r ih =>
    intro cursor hle
    unfold primLoopSteps
    have ⟨hFailBnd, hSuccBnd⟩ :=
      primRecordSteps_bound s hs buf H (H.primCount - (r + 1)) cursor hle
    cases hrec : validatePrimRecord s buf H (H.primCount - (r + 1)) cursor with
    | none => dsimp only; exact hFailBnd
    | some nextCursor =>
      dsimp only
      have ⟨hNextLe, hRecLe⟩ := hSuccBnd nextCursor hrec
      have hih := ih nextCursor hNextLe
      have hNextGe : cursor ≤ nextCursor := by
        have ⟨_, _, _, _, _, _, h8, _, hng, _⟩ :=
          validatePrimRecord_sound s hs buf H (H.primCount - (r + 1)) cursor nextCursor hrec
        omega
      have hDivAdd :
          (nextCursor - cursor) / 8 + (H.primDataEnd - nextCursor) / 8 ≤
          (H.primDataEnd - cursor) / 8 := by omega
      have hMulAdd :
          (1 + maxPrimaryFixedFields s) * ((nextCursor - cursor) / 8) +
          (1 + maxPrimaryFixedFields s) * ((H.primDataEnd - nextCursor) / 8) ≤
          (1 + maxPrimaryFixedFields s) * ((H.primDataEnd - cursor) / 8) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (1 + maxPrimaryFixedFields s) hDivAdd
      omega

/-- Unconditional Worst-Case O(N) Linear Time Bound:
    For EVERY byte buffer `buf` (valid OR adversarial/truncated/cyclic/malformed),
    the validator terminates in strictly linear steps bounded by `O(buf.size)`:
    `validateBufferSteps s buf ≤ (1 + maxPrimaryFixedFields s) * (buf.size / 8) + (3 + maxPrimaryFixedFields s)`. -/
theorem validateBufferSteps_linear_bound (s : Schema) (hs : SchemaWellFormed s)
    (buf : Array UInt8) :
    validateBufferSteps s buf ≤
      (1 + maxPrimaryFixedFields s) * (buf.size / 8) + (3 + maxPrimaryFixedFields s) := by
  unfold validateBufferSteps
  cases hph : parseHeader s buf with
  | none => dsimp only; omega
  | some H =>
    dsimp only
    have hHdr := parseHeader_sound s buf H hph
    have hAuxBnd := auxLoopSteps_linear s hs buf H H.auxCount H.auxDataOff hHdr.auxDataOrder
    cases haux : validateAuxLoop s buf H H.auxCount H.auxDataOff with
    | none =>
      dsimp only
      have hSub : H.auxDataEnd - H.auxDataOff ≤ buf.size := by
        have h1 := hHdr.auxToPrimDir
        have h2 := hHdr.primDirToData
        have h3 := hHdr.primDataOrder
        have h4 := hHdr.primDataEndEq
        omega
      have hDiv : (H.auxDataEnd - H.auxDataOff) / 8 ≤ buf.size / 8 := Nat.div_le_div_right hSub
      have hMul : (H.auxDataEnd - H.auxDataOff) / 8 ≤ (1 + maxPrimaryFixedFields s) * (buf.size / 8) := by
        calc (H.auxDataEnd - H.auxDataOff) / 8 ≤ buf.size / 8 := hDiv
          _ = 1 * (buf.size / 8) := (Nat.one_mul _).symm
          _ ≤ (1 + maxPrimaryFixedFields s) * (buf.size / 8) :=
            Nat.mul_le_mul_right _ (by omega)
      omega
    | some _ =>
      dsimp only
      have hPrimBnd := primLoopSteps_linear s hs buf H H.primCount H.primDataOff hHdr.primDataOrder
      have hDisjBytes :
          (H.auxDataEnd - H.auxDataOff) + (H.primDataEnd - H.primDataOff) ≤ buf.size := by
        have h0 := hHdr.auxDataOrder
        have h1 := hHdr.auxToPrimDir
        have h2 := hHdr.primDirToData
        have h3 := hHdr.primDataOrder
        have h4 := hHdr.primDataEndEq
        omega
      have hDivSum :
          (H.auxDataEnd - H.auxDataOff) / 8 + (H.primDataEnd - H.primDataOff) / 8 ≤ buf.size / 8 := by
        omega
      have hAuxScaled : (H.auxDataEnd - H.auxDataOff) / 8 ≤
          (1 + maxPrimaryFixedFields s) * ((H.auxDataEnd - H.auxDataOff) / 8) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hCombined :
          (1 + maxPrimaryFixedFields s) * ((H.auxDataEnd - H.auxDataOff) / 8) +
          (1 + maxPrimaryFixedFields s) * ((H.primDataEnd - H.primDataOff) / 8) ≤
          (1 + maxPrimaryFixedFields s) * (buf.size / 8) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (1 + maxPrimaryFixedFields s) hDivSum
      omega

-- ============================================================================
-- 12. Deterministic Lean 4 → C11 Code Generator (`emitC11Validator`)
-- ============================================================================

private def cTypeOfPrim : PrimType → String
  | .u8 => "uint8_t"
  | .u16 => "uint16_t"
  | .u32 => "uint32_t"
  | .u64 => "uint64_t"
  | .i32 => "int32_t"
  | .i64 => "int64_t"

private def cLoaderOfPrim (pfx : String) : PrimType → String
  | .u8 => s!"{pfx}_load_u8"
  | .u16 => s!"{pfx}_load_u16_le"
  | .u32 => s!"{pfx}_load_u32_le"
  | .u64 => s!"{pfx}_load_u64_le"
  | .i32 => s!"{pfx}_load_i32_le"
  | .i64 => s!"{pfx}_load_i64_le"

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

private def toHex32 (n : Nat) : String :=
  let d7 := hexDigit ((n >>> 28) &&& 0xF)
  let d6 := hexDigit ((n >>> 24) &&& 0xF)
  let d5 := hexDigit ((n >>> 20) &&& 0xF)
  let d4 := hexDigit ((n >>> 16) &&& 0xF)
  let d3 := hexDigit ((n >>> 12) &&& 0xF)
  let d2 := hexDigit ((n >>> 8) &&& 0xF)
  let d1 := hexDigit ((n >>> 4) &&& 0xF)
  let d0 := hexDigit (n &&& 0xF)
  String.ofList ['0', 'x', d7, d6, d5, d4, d3, d2, d1, d0, 'u']

private def joinLines (ls : List String) : String :=
  String.intercalate "\n" ls

private def emitVariantEnums (mpfx : String) (vs : List VariantSpec) : String :=
  joinLines (vs.map (fun v => s!"    {mpfx}_{v.name} = {v.tag}u,"))

private def emitVariantStructField (tpfx : String) (f : FieldSpec) : String :=
  match f.kind with
  | .scalar ty => s!"    {cTypeOfPrim ty} {f.name};"
  | .dagRef _ _ => s!"    {tpfx}DagRef {f.name};"
  | .crossRef _ _ => s!"    {tpfx}AuxRef {f.name};"

private def emitVariantStruct (tpfx : String) (v : VariantSpec) : String :=
  let fields := v.fixedFields.map (emitVariantStructField tpfx)
  let extraVarInfo :=
    match v.varDagRefs, v.varBytes with
    | none, none => []
    | some _, none => [s!"    uint32_t children_byte_off;"]
    | none, some vb => [s!"    uint32_t {vb.name}_byte_off;"]
    | some _, some vb => [s!"    uint32_t children_byte_off;", s!"    uint32_t {vb.name}_byte_off;"]
  joinLines ([s!"typedef struct \{"] ++ fields ++ extraVarInfo ++ [s!"} {tpfx}{v.cStructName};"])

private def emitAuxSwitchCase (s : Schema) (v : VariantSpec) : String :=
  let p := s.cPrefix
  let m := s.cMacroPrefix
  let body :=
    match v.varBytes with
    | none =>
      [ s!"            rec_size = {v.fixedSize}ull;" ]
    | some vb =>
      [ s!"            if ((uint64_t)cursor + {v.fixedSize}ull > (uint64_t)hdr.aux_data_end) return {m}_ERR_OOB;",
        s!"            uint32_t cnt = {p}_load_u32_le(buf + cursor + {vb.countOffset}u);",
        s!"            if (cnt > {vb.maxCount}u) return {m}_ERR_ARITH_OVERFLOW;",
        s!"            rec_size = {v.fixedSize}ull + (uint64_t)cnt * {vb.elemSize}ull;" ]
  joinLines ([s!"        case {m}_{v.name}: \{"] ++ body ++ ["            break;", "        }"])

private def emitPrimFieldChecks (s : Schema) (v : VariantSpec) : List String :=
  let p := s.cPrefix
  let m := s.cMacroPrefix
  v.fixedFields.flatMap (fun f =>
    match f.kind with
    | .scalar _ => []
    | .dagRef mask nullable =>
      let nullFlag := if nullable then "true" else "false"
      [ s!"            st = {p}_check_dag_ref(buf, &hdr, i, cursor, cursor + {f.offset}u, {toHex32 mask}, {nullFlag});",
        s!"            if (st != {m}_OK) return st;" ]
    | .crossRef mask nullable =>
      let nullFlag := if nullable then "true" else "false"
      [ s!"            st = {p}_check_cross_ref(buf, &hdr, cursor, cursor + {f.offset}u, {toHex32 mask}, {nullFlag});",
        s!"            if (st != {m}_OK) return st;" ]
  )

private def emitPrimSwitchCase (s : Schema) (v : VariantSpec) : String :=
  let p := s.cPrefix
  let m := s.cMacroPrefix
  let szLines :=
    match v.varDagRefs, v.varBytes with
    | none, none =>
      [ s!"            if ((uint64_t)cursor + {v.fixedSize}ull > (uint64_t)hdr.prim_data_end) return {m}_ERR_OOB;",
        s!"            rec_size = {v.fixedSize}ull;" ]
    | some vda, none =>
      [ s!"            if ((uint64_t)cursor + {v.fixedSize}ull > (uint64_t)hdr.prim_data_end) return {m}_ERR_OOB;",
        s!"            arity = {p}_load_u32_le(buf + cursor + {vda.countOffset}u);",
        s!"            if (arity > {vda.maxCount}u) return {m}_ERR_ARITH_OVERFLOW;",
        s!"            rec_size = {v.fixedSize}ull + (uint64_t)arity * 8ull;" ]
    | none, some vb =>
      [ s!"            if ((uint64_t)cursor + {v.fixedSize}ull > (uint64_t)hdr.prim_data_end) return {m}_ERR_OOB;",
        s!"            uint32_t vb_cnt = {p}_load_u32_le(buf + cursor + {vb.countOffset}u);",
        s!"            if (vb_cnt > {vb.maxCount}u) return {m}_ERR_ARITH_OVERFLOW;",
        s!"            rec_size = {v.fixedSize}ull + (uint64_t)vb_cnt * {vb.elemSize}ull;" ]
    | some vda, some vb =>
      [ s!"            if ((uint64_t)cursor + {v.fixedSize}ull > (uint64_t)hdr.prim_data_end) return {m}_ERR_OOB;",
        s!"            arity = {p}_load_u32_le(buf + cursor + {vda.countOffset}u);",
        s!"            uint32_t vb_cnt = {p}_load_u32_le(buf + cursor + {vb.countOffset}u);",
        s!"            if (arity > {vda.maxCount}u || vb_cnt > {vb.maxCount}u) return {m}_ERR_ARITH_OVERFLOW;",
        s!"            rec_size = {v.fixedSize}ull + (uint64_t)arity * 8ull + (uint64_t)vb_cnt * {vb.elemSize}ull;" ]
  let boundsLines :=
    [ s!"            next_cursor = {p}_align_up_u64((uint64_t)cursor + rec_size, {m}_PRIM_ALIGN);",
      s!"            if ((uint64_t)cursor + rec_size > (uint64_t)hdr.prim_data_end || next_cursor > (uint64_t)hdr.prim_data_end) return {m}_ERR_OOB;",
      s!"            steps += 1ull + {v.fixedFields.length}ull;" ]
  let fieldLines := emitPrimFieldChecks s v
  let varLoopLines :=
    match v.varDagRefs with
    | none => []
    | some vda =>
      [ s!"            for (uint32_t k = 0u; k < arity; ++k) \{",
        s!"                st = {p}_check_dag_ref(buf, &hdr, i, cursor, cursor + {v.fixedSize}u + k * 8u, {toHex32 vda.allowedTagMask}, false);",
        s!"                if (st != {m}_OK) return st;",
        s!"                steps += 1ull;",
        s!"            }" ]
  joinLines ([s!"        case {m}_{v.name}: \{"] ++ szLines ++ boundsLines ++ fieldLines ++ varLoopLines ++ ["            break;", "        }"])

private def emitFieldReadLine (pfx : String) (f : FieldSpec) : String :=
  match f.kind with
  | .scalar ty => s!"    out->{f.name} = {cLoaderOfPrim pfx ty}(base + {f.offset}u);"
  | .dagRef _ _ => s!"    out->{f.name} = {pfx}_load_dag_ref(base + {f.offset}u);"
  | .crossRef _ _ => s!"    out->{f.name} = {pfx}_load_aux_ref(base + {f.offset}u);"

private def lowerAscii (str : String) : String :=
  String.ofList (str.toList.map Char.toLower)

private def emitPrimaryReader (s : Schema) (v : VariantSpec) : String :=
  let p := s.cPrefix
  let m := s.cMacroPrefix
  let t := s.cTypePrefix
  let fnName := s!"{p}_read_{lowerAscii v.name}"
  let fieldReads := v.fixedFields.map (emitFieldReadLine p)
  let varOffsets :=
    match v.varDagRefs, v.varBytes with
    | none, none => []
    | some _, none => [s!"    out->children_byte_off = h.byte_off + {v.fixedSize}u;"]
    | none, some vb => [s!"    out->{vb.name}_byte_off = h.byte_off + {v.fixedSize}u;"]
    | some vda, some vb =>
      [ s!"    out->children_byte_off = h.byte_off + {v.fixedSize}u;",
        s!"    out->{vb.name}_byte_off = h.byte_off + {v.fixedSize}u + out->{vda.countFieldName} * 8u;" ]
  let mainFn := joinLines (
    [ s!"static inline bool {fnName}(const {t}View *view, {t}NodeHandle h, {t}{v.cStructName} *out) \{",
      s!"    if (view == NULL || out == NULL || h.tag != (uint8_t){m}_{v.name}) return false;",
      s!"    const uint8_t *base = view->buf + h.byte_off;" ]
    ++ fieldReads ++ varOffsets ++
    [ "    return true;", "}" ]
  )
  let extraHelpers :=
    match v.varDagRefs with
    | none => []
    | some vda =>
      [ "",
        joinLines [
          s!"static inline bool {fnName}_child(const {t}View *view, const {t}{v.cStructName} *node, uint32_t k, {t}DagRef *out_ref) \{",
          s!"    if (view == NULL || node == NULL || out_ref == NULL || k >= node->{vda.countFieldName}) return false;",
          s!"    *out_ref = {p}_load_dag_ref(view->buf + (size_t)node->children_byte_off + (size_t)k * 8u);",
          s!"    return true;",
          "}"
        ] ]
  let bytesHelpers :=
    match v.varBytes with
    | none => []
    | some vb =>
      [ "",
        joinLines [
          s!"static inline const uint8_t *{fnName}_{vb.name}_ptr(const {t}View *view, const {t}{v.cStructName} *node) \{",
          s!"    if (view == NULL || node == NULL) return NULL;",
          s!"    return view->buf + node->{vb.name}_byte_off;",
          "}"
        ] ]
  joinLines ([mainFn] ++ extraHelpers ++ bytesHelpers)

private def emitAuxReader (s : Schema) (v : VariantSpec) : String :=
  let p := s.cPrefix
  let m := s.cMacroPrefix
  let t := s.cTypePrefix
  let fnName := s!"{p}_read_{lowerAscii v.name}"
  let fieldReads := v.fixedFields.map (emitFieldReadLine p)
  let varOffsets :=
    match v.varBytes with
    | none => []
    | some vb => [s!"    out->{vb.name}_byte_off = h.byte_off + {v.fixedSize}u;"]
  let mainFn := joinLines (
    [ s!"static inline bool {fnName}(const {t}View *view, {t}AuxHandle h, {t}{v.cStructName} *out) \{",
      s!"    if (view == NULL || out == NULL || h.tag != (uint8_t){m}_{v.name}) return false;",
      s!"    const uint8_t *base = view->buf + h.byte_off;" ]
    ++ fieldReads ++ varOffsets ++
    [ "    return true;", "}" ]
  )
  let payloadFn :=
    match v.varBytes with
    | none => []
    | some vb =>
      if vb.elemSize == 8 then
        [ "",
          joinLines [
            s!"static inline bool {fnName}_elem(const {t}View *view, const {t}{v.cStructName} *rec, uint32_t k, int64_t *out_val) \{",
            s!"    if (view == NULL || rec == NULL || out_val == NULL || k >= rec->{vb.countFieldName}) return false;",
            s!"    *out_val = {p}_load_i64_le(view->buf + (size_t)rec->{vb.name}_byte_off + (size_t)k * 8u);",
            s!"    return true;",
            "}"
          ] ]
      else
        [ "",
          joinLines [
            s!"static inline const uint8_t *{fnName}_data(const {t}View *view, const {t}{v.cStructName} *rec) \{",
            s!"    if (view == NULL || rec == NULL) return NULL;",
            s!"    return view->buf + rec->{vb.name}_byte_off;",
            "}"
          ] ]
  joinLines ([mainFn] ++ payloadFn)

/-- Deterministic Lean 4 → C11 header emitter parameterized by any declarative `Schema`. -/
def emitC11Validator (s : Schema) : String :=
  let p := s.cPrefix
  let m := s.cMacroPrefix
  let t := s.cTypePrefix
  let guard := s!"{m}_ZEROCOPY_VALIDATOR_GEN_H"
  let maxF := maxPrimaryFixedFields s
  let auxEnums := emitVariantEnums m s.auxPool.variants
  let primEnums := emitVariantEnums m s.primaryPool.variants
  let auxStructs := joinLines (s.auxPool.variants.map (fun v => emitVariantStruct t v ++ "\n"))
  let primStructs := joinLines (s.primaryPool.variants.map (fun v => emitVariantStruct t v ++ "\n"))
  let auxCases := joinLines (s.auxPool.variants.map (emitAuxSwitchCase s))
  let primCases := joinLines (s.primaryPool.variants.map (emitPrimSwitchCase s))
  let auxReaders := joinLines (s.auxPool.variants.map (fun v => emitAuxReader s v ++ "\n"))
  let primReaders := joinLines (s.primaryPool.variants.map (fun v => emitPrimaryReader s v ++ "\n"))
  joinLines [
    "/*",
    s!" * AUTO-GENERATED BY LEAN 4.36.0 — DO NOT EDIT MANUALLY",
    s!" * Schema: {s.name} (version {s.version}, magic {toHex32 s.magic})",
    " * Generator: lean4/ZcvidZeroCopyValidatorGen.lean (pure Lean 4.36.0 Core, zero axioms beyond standard core)",
    " *",
    " * Exact reproducibility command:",
    " *   lean.exe --run lean4/ZcvidZeroCopyValidatorGen.lean --out csrc/zcvid_zerocopy_validator_gen.h",
    " *",
    " * Machine-checked guarantees (proved in ZcvidZeroCopyValidatorGen):",
    " *   (a) Zero out-of-bounds reads/offsets & overflow-free int64 relative-offset arithmetic",
    " *   (b) Strict alignment on directories, pools, records, and fields",
    " *   (c) Disjoint sections + monotonic cursor partitioning => zero interval overlap & zero variant aliasing",
    " *   (d) Strict topological rank (target_idx < parent_idx) + post-order separation => zero DAG cycles",
    " *   (e) Cross-pool bounds, alignment, canonical start & tag bitmask consistency",
    s!" *   (f) Single-pass O(N) linear step bound: steps <= {1 + maxF} * (buf_len / 8) + {3 + maxF}, O(1) RAM",
    " */",
    "",
    s!"#ifndef {guard}",
    s!"#define {guard}",
    "",
    "#include <stdbool.h>",
    "#include <stddef.h>",
    "#include <stdint.h>",
    "#include <string.h>",
    "",
    "#ifdef __cplusplus",
    "extern \"C\" {",
    "#endif",
    "",
    s!"#define {m}_MAGIC             ({toHex32 s.magic})",
    s!"#define {m}_VERSION           ({s.version}u)",
    s!"#define {m}_HEADER_SIZE       ({ZC_HEADER_SIZE}u)",
    s!"#define {m}_AUX_ALIGN         ({s.auxPool.align}u)",
    s!"#define {m}_PRIM_ALIGN        ({s.primaryPool.align}u)",
    s!"#define {m}_NULL_IDX          (0xFFFFFFFFu)",
    s!"#define {m}_MAX_BUF_LEN       (0x7FFFFFFFu)",
    s!"#define {m}_ROOT_ALLOWED_MASK ({toHex32 s.rootAllowedTagMask})",
    s!"#define {m}_MAX_FIXED_FIELDS  ({maxF}u)",
    "",
    "/* Auxiliary pool variant tags */",
    "typedef enum {",
    auxEnums,
    s!"    {m}_AUX_TAG_SENTINEL = 255u",
    s!"} {t}AuxTag;",
    "",
    "/* Primary DAG pool variant tags */",
    "typedef enum {",
    primEnums,
    s!"    {m}_NODE_TAG_SENTINEL = 255u",
    s!"} {t}NodeTag;",
    "",
    "/* Validation status codes */",
    "typedef enum {",
    s!"    {m}_OK = 0,",
    s!"    {m}_ERR_NULL_BUF,",
    s!"    {m}_ERR_TRUNCATED_HEADER,",
    s!"    {m}_ERR_BUF_TOO_LARGE,",
    s!"    {m}_ERR_BAD_MAGIC,",
    s!"    {m}_ERR_BAD_VERSION,",
    s!"    {m}_ERR_BAD_LAYOUT,",
    s!"    {m}_ERR_UNALIGNED,",
    s!"    {m}_ERR_DIR_MISMATCH,",
    s!"    {m}_ERR_OOB,",
    s!"    {m}_ERR_BAD_TAG,",
    s!"    {m}_ERR_ARITH_OVERFLOW,",
    s!"    {m}_ERR_BAD_NULL_REF,",
    s!"    {m}_ERR_CYCLE_OR_RANK,",
    s!"    {m}_ERR_REL_OFF_MISMATCH,",
    s!"    {m}_ERR_TAG_ALIASING,",
    s!"    {m}_ERR_CROSS_POOL_OOB,",
    s!"    {m}_ERR_CROSS_POOL_TAG,",
    s!"    {m}_ERR_TRAILING_BYTES,",
    s!"    {m}_ERR_BAD_ROOT",
    s!"} {t}Status;",
    "",
    "/* Opaque typed relative-offset handles (zero raw pointers inside flat buffers) */",
    "typedef struct {",
    "    int32_t rel_off;",
    "    uint32_t target_idx;",
    s!"} {t}DagRef;",
    "",
    "typedef struct {",
    "    int32_t rel_off;",
    "    uint32_t aux_idx;",
    s!"} {t}AuxRef;",
    "",
    "typedef struct {",
    "    uint32_t byte_off;",
    "    uint32_t index;",
    "    uint8_t tag;",
    s!"} {t}NodeHandle;",
    "",
    "typedef struct {",
    "    uint32_t byte_off;",
    "    uint32_t index;",
    "    uint8_t tag;",
    s!"} {t}AuxHandle;",
    "",
    "typedef struct {",
    "    uint32_t aux_count;",
    "    uint32_t aux_dir_off;",
    "    uint32_t aux_data_off;",
    "    uint32_t aux_data_end;",
    "    uint32_t prim_count;",
    "    uint32_t prim_dir_off;",
    "    uint32_t prim_data_off;",
    "    uint32_t prim_data_end;",
    "    uint32_t root_idx;",
    "    uint32_t root_off;",
    s!"} {t}Header;",
    "",
    "typedef struct {",
    "    const uint8_t *buf;",
    "    size_t buf_len;",
    s!"    {t}Header hdr;",
    "    uint64_t steps_executed;",
    s!"} {t}View;",
    "",
    s!"_Static_assert(sizeof({t}DagRef) == 8u, \"DagRef must be 8 bytes\");",
    s!"_Static_assert(sizeof({t}AuxRef) == 8u, \"AuxRef must be 8 bytes\");",
    "",
    "/* Generated unpacked C11 value structs (strict-aliasing-safe memcpy targets) */",
    auxStructs,
    primStructs,
    "/* Strict-aliasing-safe, alignment-safe, endian-neutral memcpy load/store helpers */",
    s!"static inline uint8_t {p}_load_u8(const uint8_t *ptr) \{",
    "    uint8_t v = 0u;",
    "    memcpy(&v, ptr, 1u);",
    "    return v;",
    "}",
    "",
    s!"static inline uint16_t {p}_load_u16_le(const uint8_t *ptr) \{",
    "    uint8_t b[2];",
    "    memcpy(b, ptr, 2u);",
    "    return (uint16_t)((uint16_t)b[0] | ((uint16_t)b[1] << 8u));",
    "}",
    "",
    s!"static inline uint32_t {p}_load_u32_le(const uint8_t *ptr) \{",
    "    uint8_t b[4];",
    "    memcpy(b, ptr, 4u);",
    "    return ((uint32_t)b[0])",
    "         | ((uint32_t)b[1] << 8u)",
    "         | ((uint32_t)b[2] << 16u)",
    "         | ((uint32_t)b[3] << 24u);",
    "}",
    "",
    s!"static inline int32_t {p}_load_i32_le(const uint8_t *ptr) \{",
    s!"    uint32_t u = {p}_load_u32_le(ptr);",
    "    int32_t v = 0;",
    "    memcpy(&v, &u, sizeof(v));",
    "    return v;",
    "}",
    "",
    s!"static inline uint64_t {p}_load_u64_le(const uint8_t *ptr) \{",
    "    uint8_t b[8];",
    "    memcpy(b, ptr, 8u);",
    "    return ((uint64_t)b[0])",
    "         | ((uint64_t)b[1] << 8u)",
    "         | ((uint64_t)b[2] << 16u)",
    "         | ((uint64_t)b[3] << 24u)",
    "         | ((uint64_t)b[4] << 32u)",
    "         | ((uint64_t)b[5] << 40u)",
    "         | ((uint64_t)b[6] << 48u)",
    "         | ((uint64_t)b[7] << 56u);",
    "}",
    "",
    s!"static inline int64_t {p}_load_i64_le(const uint8_t *ptr) \{",
    s!"    uint64_t u = {p}_load_u64_le(ptr);",
    "    int64_t v = 0;",
    "    memcpy(&v, &u, sizeof(v));",
    "    return v;",
    "}",
    "",
    s!"static inline {t}DagRef {p}_load_dag_ref(const uint8_t *ptr) \{",
    s!"    {t}DagRef r;",
    s!"    r.rel_off = {p}_load_i32_le(ptr);",
    s!"    r.target_idx = {p}_load_u32_le(ptr + 4u);",
    "    return r;",
    "}",
    "",
    s!"static inline {t}AuxRef {p}_load_aux_ref(const uint8_t *ptr) \{",
    s!"    {t}AuxRef r;",
    s!"    r.rel_off = {p}_load_i32_le(ptr);",
    s!"    r.aux_idx = {p}_load_u32_le(ptr + 4u);",
    "    return r;",
    "}",
    "",
    s!"static inline void {p}_store_u8(uint8_t *ptr, uint8_t v) \{",
    "    memcpy(ptr, &v, 1u);",
    "}",
    "",
    s!"static inline void {p}_store_u16_le(uint8_t *ptr, uint16_t v) \{",
    "    uint8_t b[2];",
    "    b[0] = (uint8_t)(v & 0xFFu);",
    "    b[1] = (uint8_t)((v >> 8u) & 0xFFu);",
    "    memcpy(ptr, b, 2u);",
    "}",
    "",
    s!"static inline void {p}_store_u32_le(uint8_t *ptr, uint32_t v) \{",
    "    uint8_t b[4];",
    "    b[0] = (uint8_t)(v & 0xFFu);",
    "    b[1] = (uint8_t)((v >> 8u) & 0xFFu);",
    "    b[2] = (uint8_t)((v >> 16u) & 0xFFu);",
    "    b[3] = (uint8_t)((v >> 24u) & 0xFFu);",
    "    memcpy(ptr, b, 4u);",
    "}",
    "",
    s!"static inline void {p}_store_i32_le(uint8_t *ptr, int32_t v) \{",
    "    uint32_t u = 0u;",
    "    memcpy(&u, &v, sizeof(u));",
    s!"    {p}_store_u32_le(ptr, u);",
    "}",
    "",
    s!"static inline void {p}_store_u64_le(uint8_t *ptr, uint64_t v) \{",
    "    uint8_t b[8];",
    "    b[0] = (uint8_t)(v & 0xFFu);",
    "    b[1] = (uint8_t)((v >> 8u) & 0xFFu);",
    "    b[2] = (uint8_t)((v >> 16u) & 0xFFu);",
    "    b[3] = (uint8_t)((v >> 24u) & 0xFFu);",
    "    b[4] = (uint8_t)((v >> 32u) & 0xFFu);",
    "    b[5] = (uint8_t)((v >> 40u) & 0xFFu);",
    "    b[6] = (uint8_t)((v >> 48u) & 0xFFu);",
    "    b[7] = (uint8_t)((v >> 56u) & 0xFFu);",
    "    memcpy(ptr, b, 8u);",
    "}",
    "",
    s!"static inline void {p}_store_i64_le(uint8_t *ptr, int64_t v) \{",
    "    uint64_t u = 0u;",
    "    memcpy(&u, &v, sizeof(u));",
    s!"    {p}_store_u64_le(ptr, u);",
    "}",
    "",
    s!"static inline void {p}_store_dag_ref(uint8_t *ptr, {t}DagRef r) \{",
    s!"    {p}_store_i32_le(ptr, r.rel_off);",
    s!"    {p}_store_u32_le(ptr + 4u, r.target_idx);",
    "}",
    "",
    s!"static inline void {p}_store_aux_ref(uint8_t *ptr, {t}AuxRef r) \{",
    s!"    {p}_store_i32_le(ptr, r.rel_off);",
    s!"    {p}_store_u32_le(ptr + 4u, r.aux_idx);",
    "}",
    "",
    s!"static inline uint64_t {p}_align_up_u64(uint64_t x, uint64_t align) \{",
    "    return ((x + align - 1ull) / align) * align;",
    "}",
    "",
    s!"static inline bool {p}_tag_allowed(uint32_t mask, uint8_t tag) \{",
    "    return (tag < 32u) && (((mask >> tag) & 1u) == 1u);",
    "}",
    "",
    s!"static inline {t}Status {p}_check_dag_ref(",
    s!"    const uint8_t *buf, const {t}Header *hdr,",
    "    uint32_t parent_idx, uint32_t parent_off, uint32_t field_off,",
    "    uint32_t allowed_mask, bool nullable) {",
    s!"    {t}DagRef ref = {p}_load_dag_ref(buf + field_off);",
    s!"    if (ref.target_idx == {m}_NULL_IDX) \{",
    s!"        return (nullable && ref.rel_off == 0) ? {m}_OK : {m}_ERR_BAD_NULL_REF;",
    "    }",
    "    if (ref.target_idx >= parent_idx || ref.rel_off >= 0) {",
    s!"        return {m}_ERR_CYCLE_OR_RANK;",
    "    }",
    s!"    uint32_t target_off = {p}_load_u32_le(buf + hdr->prim_dir_off + (size_t)ref.target_idx * 4u);",
    "    int64_t resolved = (int64_t)(uint64_t)parent_off + (int64_t)ref.rel_off;",
    "    if (resolved != (int64_t)(uint64_t)target_off) {",
    s!"        return {m}_ERR_REL_OFF_MISMATCH;",
    "    }",
    s!"    uint8_t target_tag = {p}_load_u8(buf + target_off);",
    s!"    if (!{p}_tag_allowed(allowed_mask, target_tag)) \{",
    s!"        return {m}_ERR_TAG_ALIASING;",
    "    }",
    s!"    return {m}_OK;",
    "}",
    "",
    s!"static inline {t}Status {p}_check_cross_ref(",
    s!"    const uint8_t *buf, const {t}Header *hdr,",
    "    uint32_t parent_off, uint32_t field_off,",
    "    uint32_t allowed_aux_mask, bool nullable) {",
    s!"    {t}AuxRef ref = {p}_load_aux_ref(buf + field_off);",
    s!"    if (ref.aux_idx == {m}_NULL_IDX) \{",
    s!"        return (nullable && ref.rel_off == 0) ? {m}_OK : {m}_ERR_BAD_NULL_REF;",
    "    }",
    "    if (ref.aux_idx >= hdr->aux_count) {",
    s!"        return {m}_ERR_CROSS_POOL_OOB;",
    "    }",
    s!"    uint32_t aux_off = {p}_load_u32_le(buf + hdr->aux_dir_off + (size_t)ref.aux_idx * 4u);",
    "    int64_t resolved = (int64_t)(uint64_t)parent_off + (int64_t)ref.rel_off;",
    "    if (resolved != (int64_t)(uint64_t)aux_off) {",
    s!"        return {m}_ERR_REL_OFF_MISMATCH;",
    "    }",
    s!"    uint8_t aux_tag = {p}_load_u8(buf + aux_off);",
    s!"    if (!{p}_tag_allowed(allowed_aux_mask, aux_tag)) \{",
    s!"        return {m}_ERR_CROSS_POOL_TAG;",
    "    }",
    s!"    return {m}_OK;",
    "}",
    "",
    "/* Single-pass O(N) zero-copy validator (O(1) stack RAM, zero heap allocations) */",
    s!"static inline {t}Status {p}_validate(",
    s!"    const uint8_t *buf, size_t buf_len, {t}View *out_view) \{",
    s!"    if (buf == NULL) return {m}_ERR_NULL_BUF;",
    s!"    if (buf_len < (size_t){m}_HEADER_SIZE) return {m}_ERR_TRUNCATED_HEADER;",
    s!"    if (buf_len > (size_t){m}_MAX_BUF_LEN) return {m}_ERR_BUF_TOO_LARGE;",
    "",
    "    uint64_t steps = 1ull;",
    s!"    uint32_t magic = {p}_load_u32_le(buf + 0u);",
    s!"    uint32_t version = {p}_load_u32_le(buf + 4u);",
    s!"    if (magic != {m}_MAGIC) return {m}_ERR_BAD_MAGIC;",
    s!"    if (version != {m}_VERSION) return {m}_ERR_BAD_VERSION;",
    "",
    s!"    {t}Header hdr;",
    s!"    hdr.aux_count     = {p}_load_u32_le(buf + 8u);",
    s!"    hdr.aux_dir_off   = {p}_load_u32_le(buf + 12u);",
    s!"    hdr.aux_data_off  = {p}_load_u32_le(buf + 16u);",
    s!"    hdr.aux_data_end  = {p}_load_u32_le(buf + 20u);",
    s!"    hdr.prim_count    = {p}_load_u32_le(buf + 24u);",
    s!"    hdr.prim_dir_off  = {p}_load_u32_le(buf + 28u);",
    s!"    hdr.prim_data_off = {p}_load_u32_le(buf + 32u);",
    s!"    hdr.prim_data_end = {p}_load_u32_le(buf + 36u);",
    s!"    hdr.root_idx      = {p}_load_u32_le(buf + 40u);",
    s!"    hdr.root_off      = {p}_load_u32_le(buf + 44u);",
    "",
    s!"    if ((hdr.aux_dir_off % 4u) != 0u || (hdr.aux_data_off % {m}_AUX_ALIGN) != 0u ||",
    s!"        (hdr.prim_dir_off % 4u) != 0u || (hdr.prim_data_off % {m}_PRIM_ALIGN) != 0u) \{",
    s!"        return {m}_ERR_UNALIGNED;",
    "    }",
    "    uint64_t aux_dir_end  = (uint64_t)hdr.aux_dir_off  + (uint64_t)hdr.aux_count  * 4ull;",
    "    uint64_t prim_dir_end = (uint64_t)hdr.prim_dir_off + (uint64_t)hdr.prim_count * 4ull;",
    s!"    if ((uint64_t)hdr.aux_dir_off < (uint64_t){m}_HEADER_SIZE ||",
    "        aux_dir_end > (uint64_t)hdr.aux_data_off ||",
    "        hdr.aux_data_off > hdr.aux_data_end ||",
    "        hdr.aux_data_end > hdr.prim_dir_off ||",
    "        prim_dir_end > (uint64_t)hdr.prim_data_off ||",
    "        hdr.prim_data_off > hdr.prim_data_end) {",
    s!"        return {m}_ERR_BAD_LAYOUT;",
    "    }",
    "    if ((size_t)hdr.prim_data_end > buf_len) {",
    s!"        return {m}_ERR_OOB;",
    "    }",
    "    if ((size_t)hdr.prim_data_end != buf_len) {",
    s!"        return {m}_ERR_TRAILING_BYTES;",
    "    }",
    "    if (hdr.aux_count == 0u && hdr.aux_data_off != hdr.aux_data_end) {",
    s!"        return {m}_ERR_TRAILING_BYTES;",
    "    }",
    "    if (hdr.prim_count == 0u &&",
    s!"        (hdr.prim_data_off != hdr.prim_data_end || hdr.root_idx != {m}_NULL_IDX || hdr.root_off != 0u)) \{",
    s!"        return {m}_ERR_BAD_ROOT;",
    "    }",
    "",
    "    /* Single pass over Auxiliary Pool (monotonic cursor partitioning) */",
    "    uint32_t aux_cursor = hdr.aux_data_off;",
    "    for (uint32_t a = 0u; a < hdr.aux_count; ++a) {",
    "        uint32_t cursor = aux_cursor;",
    s!"        uint32_t dir_off = {p}_load_u32_le(buf + hdr.aux_dir_off + (size_t)a * 4u);",
    s!"        if (dir_off != cursor) return {m}_ERR_DIR_MISMATCH;",
    s!"        if ((cursor % {m}_AUX_ALIGN) != 0u) return {m}_ERR_UNALIGNED;",
    s!"        if (cursor >= hdr.aux_data_end) return {m}_ERR_OOB;",
    s!"        uint8_t tag = {p}_load_u8(buf + cursor);",
    "        uint64_t rec_size = 0ull;",
    "        switch (tag) {",
    auxCases,
    s!"        default: return {m}_ERR_BAD_TAG;",
    "        }",
    s!"        uint64_t next_cursor = {p}_align_up_u64((uint64_t)cursor + rec_size, {m}_AUX_ALIGN);",
    "        if ((uint64_t)cursor + rec_size > (uint64_t)hdr.aux_data_end ||",
    "            next_cursor > (uint64_t)hdr.aux_data_end) {",
    s!"            return {m}_ERR_OOB;",
    "        }",
    "        aux_cursor = (uint32_t)next_cursor;",
    "        steps += 1ull;",
    "    }",
    "    steps += 1ull;",
    s!"    if (aux_cursor != hdr.aux_data_end) return {m}_ERR_TRAILING_BYTES;",
    "",
    "    /* Single pass over Primary DAG Pool (monotonic cursor + strict rank + tag safety) */",
    "    uint32_t prim_cursor = hdr.prim_data_off;",
    "    for (uint32_t i = 0u; i < hdr.prim_count; ++i) {",
    "        uint32_t cursor = prim_cursor;",
    s!"        uint32_t dir_off = {p}_load_u32_le(buf + hdr.prim_dir_off + (size_t)i * 4u);",
    s!"        if (dir_off != cursor) return {m}_ERR_DIR_MISMATCH;",
    s!"        if ((cursor % {m}_PRIM_ALIGN) != 0u) return {m}_ERR_UNALIGNED;",
    s!"        if (cursor >= hdr.prim_data_end) return {m}_ERR_OOB;",
    s!"        uint8_t tag = {p}_load_u8(buf + cursor);",
    "        uint64_t rec_size = 0ull;",
    "        uint64_t next_cursor = 0ull;",
    "        uint32_t arity = 0u;",
    s!"        {t}Status st = {m}_OK;",
    "        (void)arity;",
    "        (void)st;",
    "        switch (tag) {",
    primCases,
    s!"        default: return {m}_ERR_BAD_TAG;",
    "        }",
    "        prim_cursor = (uint32_t)next_cursor;",
    "    }",
    "    steps += 1ull;",
    s!"    if (prim_cursor != hdr.prim_data_end) return {m}_ERR_TRAILING_BYTES;",
    "",
    "    /* Root consistency check */",
    "    if (hdr.prim_count > 0u) {",
    s!"        if (hdr.root_idx >= hdr.prim_count) return {m}_ERR_BAD_ROOT;",
    s!"        uint32_t r_off = {p}_load_u32_le(buf + hdr.prim_dir_off + (size_t)hdr.root_idx * 4u);",
    s!"        if (r_off != hdr.root_off) return {m}_ERR_BAD_ROOT;",
    s!"        uint8_t r_tag = {p}_load_u8(buf + r_off);",
    s!"        if (!{p}_tag_allowed({m}_ROOT_ALLOWED_MASK, r_tag)) return {m}_ERR_BAD_ROOT;",
    "    }",
    "",
    "    if (out_view != NULL) {",
    "        out_view->buf = buf;",
    "        out_view->buf_len = buf_len;",
    "        out_view->hdr = hdr;",
    "        out_view->steps_executed = steps;",
    "    }",
    s!"    return {m}_OK;",
    "}",
    "",
    "/* Certified O(1) zero-copy handle resolution & strict-aliasing-safe accessors */",
    s!"static inline bool {p}_root(const {t}View *view, {t}NodeHandle *out) \{",
    "    if (view == NULL || out == NULL || view->hdr.prim_count == 0u) return false;",
    "    out->byte_off = view->hdr.root_off;",
    "    out->index = view->hdr.root_idx;",
    s!"    out->tag = {p}_load_u8(view->buf + out->byte_off);",
    "    return true;",
    "}",
    "",
    s!"static inline bool {p}_node_at(const {t}View *view, uint32_t idx, {t}NodeHandle *out) \{",
    "    if (view == NULL || out == NULL || idx >= view->hdr.prim_count) return false;",
    s!"    uint32_t off = {p}_load_u32_le(view->buf + view->hdr.prim_dir_off + (size_t)idx * 4u);",
    "    out->byte_off = off;",
    "    out->index = idx;",
    s!"    out->tag = {p}_load_u8(view->buf + off);",
    "    return true;",
    "}",
    "",
    s!"static inline bool {p}_aux_at(const {t}View *view, uint32_t aux_idx, {t}AuxHandle *out) \{",
    "    if (view == NULL || out == NULL || aux_idx >= view->hdr.aux_count) return false;",
    s!"    uint32_t off = {p}_load_u32_le(view->buf + view->hdr.aux_dir_off + (size_t)aux_idx * 4u);",
    "    out->byte_off = off;",
    "    out->index = aux_idx;",
    s!"    out->tag = {p}_load_u8(view->buf + off);",
    "    return true;",
    "}",
    "",
    s!"static inline bool {p}_resolve_dag_ref(",
    s!"    const {t}View *view, {t}NodeHandle parent, {t}DagRef ref, {t}NodeHandle *out) \{",
    s!"    if (view == NULL || out == NULL || ref.target_idx == {m}_NULL_IDX) return false;",
    "    int64_t target = (int64_t)(uint64_t)parent.byte_off + (int64_t)ref.rel_off;",
    "    if (target < 0 || (uint64_t)target >= (uint64_t)view->buf_len) return false;",
    "    out->byte_off = (uint32_t)target;",
    "    out->index = ref.target_idx;",
    s!"    out->tag = {p}_load_u8(view->buf + out->byte_off);",
    "    return true;",
    "}",
    "",
    s!"static inline bool {p}_resolve_aux_ref(",
    s!"    const {t}View *view, {t}NodeHandle parent, {t}AuxRef ref, {t}AuxHandle *out) \{",
    s!"    if (view == NULL || out == NULL || ref.aux_idx == {m}_NULL_IDX) return false;",
    "    int64_t target = (int64_t)(uint64_t)parent.byte_off + (int64_t)ref.rel_off;",
    "    if (target < 0 || (uint64_t)target >= (uint64_t)view->buf_len) return false;",
    "    out->byte_off = (uint32_t)target;",
    "    out->index = ref.aux_idx;",
    s!"    out->tag = {p}_load_u8(view->buf + out->byte_off);",
    "    return true;",
    "}",
    "",
    auxReaders,
    primReaders,
    "#ifdef __cplusplus",
    "}",
    "#endif",
    "",
    s!"#endif /* {guard} */",
    ""
  ]

/-- Concrete specialization theorem: `zcvidDagSchema` has unique primary variant tags,
    so `validBuffer_dag_acyclic` applies directly to every validated buffer. -/
theorem zcvidDagSchema_primary_tags_unique :
    ∀ v1 v2, v1 ∈ zcvidDagSchema.primaryPool.variants →
      v2 ∈ zcvidDagSchema.primaryPool.variants → v1.tag = v2.tag → v1 = v2 :=
  variantTagsUnique_sound zcvidDagSchema.primaryPool.variants (by decide)

/-- End-to-end specialization theorem for `zcvidDagSchema`:
    any buffer accepted by `validateBuffer zcvidDagSchema` is guaranteed valid
    (`BufferCert`), out-of-bounds free, non-overlapping, non-aliasing, and strictly
    DAG-acyclic, while validation runs in at most `8 * (buf.size / 8) + 10` steps on ANY input. -/
theorem zcvidDagSchema_certified_pipeline (buf : Array UInt8) :
    (∀ H, validateBuffer zcvidDagSchema buf = some H →
      ∃ hv : BufferCert zcvidDagSchema buf,
        (∀ u, ¬ Reachable (ValidDagEdge zcvidDagSchema buf hv.hdr hv.primSpan hv.primTag) u u)) ∧
    validateBufferSteps zcvidDagSchema buf ≤ 8 * (buf.size / 8) + 10 := by
  refine ⟨?_, ?_⟩
  · intro H hval
    have ⟨hv⟩ := validateBuffer_sound zcvidDagSchema zcvidDagSchema_wf buf H hval
    have ⟨_, hAcyc⟩ := validBuffer_dag_acyclic zcvidDagSchema buf hv zcvidDagSchema_primary_tags_unique
    exact ⟨hv, hAcyc⟩
  · have hb := validateBufferSteps_linear_bound zcvidDagSchema zcvidDagSchema_wf buf
    have hm : maxPrimaryFixedFields zcvidDagSchema = 7 := rfl
    rw [hm] at hb
    exact hb

/-- Minimal valid nonlinear diamond DAG buffer (128 bytes):
    - Header `[0..48)`
    - AuxDir `[48..52)` + 4B pad `[52..56)` -> `aux_dir[0] = 56`
    - AuxData `[56..72)` -> `AUX_SYMBOL` (`"x0"`, len 2, padded to 16B)
    - PrimDir `[72..80)` -> `prim_dir[0] = 80`, `prim_dir[1] = 104`
    - PrimData `[80..128)`:
      * Node 0 (`@80`, 24B): `NODE_LEAF` (value=42, `label_ref=(-24, aux 0)`)
      * Node 1 (`@104`, 24B): `NODE_BINARY` (`lhs=(-24, idx 0)`, `rhs=(-24, idx 0)` — diamond!) -/
def sampleDiamondBuf : Array UInt8 := #[
  -- Header [0..48)
  0x37, 0x56, 0x43, 0x5A,  0x01, 0x00, 0x00, 0x00,
  0x01, 0x00, 0x00, 0x00,  0x30, 0x00, 0x00, 0x00,
  0x38, 0x00, 0x00, 0x00,  0x48, 0x00, 0x00, 0x00,
  0x02, 0x00, 0x00, 0x00,  0x48, 0x00, 0x00, 0x00,
  0x50, 0x00, 0x00, 0x00,  0x80, 0x00, 0x00, 0x00,
  0x01, 0x00, 0x00, 0x00,  0x68, 0x00, 0x00, 0x00,
  -- AuxDir [48..52) + 4B alignment pad [52..56)
  0x38, 0x00, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00,
  -- Aux 0 @56: AUX_SYMBOL ("x0", byte_len=2, padded to 16B)
  0x00, 0x00, 0x00, 0x00,  0x02, 0x00, 0x00, 0x00,
  0x78, 0x30, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00,
  -- PrimDir [72..80)
  0x50, 0x00, 0x00, 0x00,  0x68, 0x00, 0x00, 0x00,
  -- Node 0 @80: NODE_LEAF (tag=0, value=42, label_ref=(-24, aux 0))
  0x00, 0x00, 0x01, 0x00,  0x00, 0x00, 0x00, 0x00,
  0x2A, 0x00, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00,
  0xE8, 0xFF, 0xFF, 0xFF,  0x00, 0x00, 0x00, 0x00,
  -- Node 1 @104: NODE_BINARY (tag=2, lhs=(-24, idx 0), rhs=(-24, idx 0))
  0x02, 0x00, 0x07, 0x00,  0x00, 0x00, 0x00, 0x00,
  0xE8, 0xFF, 0xFF, 0xFF,  0x00, 0x00, 0x00, 0x00,
  0xE8, 0xFF, 0xFF, 0xFF,  0x00, 0x00, 0x00, 0x00
]

/-- Hostile self-cyclic mutation of `sampleDiamondBuf`: Node 1's `lhs` points to Node 1 itself
    (`rel_off = 0, target_idx = 1`). -/
def sampleSelfCycleBuf : Array UInt8 := #[
  -- Header [0..48)
  0x37, 0x56, 0x43, 0x5A,  0x01, 0x00, 0x00, 0x00,
  0x01, 0x00, 0x00, 0x00,  0x30, 0x00, 0x00, 0x00,
  0x38, 0x00, 0x00, 0x00,  0x48, 0x00, 0x00, 0x00,
  0x02, 0x00, 0x00, 0x00,  0x48, 0x00, 0x00, 0x00,
  0x50, 0x00, 0x00, 0x00,  0x80, 0x00, 0x00, 0x00,
  0x01, 0x00, 0x00, 0x00,  0x68, 0x00, 0x00, 0x00,
  -- AuxDir [48..52) + 4B alignment pad [52..56)
  0x38, 0x00, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00,
  -- Aux 0 @56: AUX_SYMBOL ("x0", byte_len=2, padded to 16B)
  0x00, 0x00, 0x00, 0x00,  0x02, 0x00, 0x00, 0x00,
  0x78, 0x30, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00,
  -- PrimDir [72..80)
  0x50, 0x00, 0x00, 0x00,  0x68, 0x00, 0x00, 0x00,
  -- Node 0 @80: NODE_LEAF (tag=0, value=42, label_ref=(-24, aux 0))
  0x00, 0x00, 0x01, 0x00,  0x00, 0x00, 0x00, 0x00,
  0x2A, 0x00, 0x00, 0x00,  0x00, 0x00, 0x00, 0x00,
  0xE8, 0xFF, 0xFF, 0xFF,  0x00, 0x00, 0x00, 0x00,
  -- Node 1 @104: NODE_BINARY (tag=2, lhs=(0, idx 1) SELF-CYCLE!, rhs=(-24, idx 0))
  0x02, 0x00, 0x07, 0x00,  0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00,  0x01, 0x00, 0x00, 0x00,
  0xE8, 0xFF, 0xFF, 0xFF,  0x00, 0x00, 0x00, 0x00
]

set_option maxRecDepth 2048 in
/-- Non-vacuity theorem: `sampleDiamondBuf` is accepted by the executable validator and hence
    satisfies `ValidBuffer zcvidDagSchema sampleDiamondBuf`. -/
theorem sampleDiamondBuf_valid : ValidBuffer zcvidDagSchema sampleDiamondBuf := by
  have h : validateBuffer zcvidDagSchema sampleDiamondBuf = some {
      auxCount := 1, auxDirOff := 48, auxDataOff := 56, auxDataEnd := 72,
      primCount := 2, primDirOff := 72, primDataOff := 80, primDataEnd := 128,
      rootIdx := 1, rootOff := 104 } := rfl
  exact validateBuffer_sound zcvidDagSchema zcvidDagSchema_wf sampleDiamondBuf _ h

set_option maxRecDepth 2048 in
/-- Hostile rejection theorem: `sampleSelfCycleBuf` is rejected by `validateBuffer`. -/
theorem sampleSelfCycleBuf_rejected : validateBuffer zcvidDagSchema sampleSelfCycleBuf = none :=
  rfl

-- ============================================================================
-- 13. Axiom Verification
-- ============================================================================

#print axioms alignUp_ge
#print axioms alignUp_mod_zero
#print axioms alignUp_mono
#print axioms int64_rel_add_no_overflow
#print axioms monotonic_spans_ordered
#print axioms monotonic_spans_pairwise_disjoint
#print axioms monotonic_spans_unique_owner
#print axioms strict_rank_acyclic
#print axioms postorder_offset_acyclic
#print axioms checkSchemaWF_sound
#print axioms zcvidDagSchema_wf
#print axioms parseHeader_sound
#print axioms validateBuffer_sound
#print axioms validBuffer_no_oob
#print axioms validBuffer_aligned
#print axioms validBuffer_no_overlap_no_aliasing
#print axioms validBuffer_dag_acyclic
#print axioms validBuffer_cross_pool_consistent
#print axioms validateBufferSteps_linear_bound
#print axioms zcvidDagSchema_certified_pipeline
#print axioms sampleDiamondBuf_valid
#print axioms sampleSelfCycleBuf_rejected

-- ============================================================================
-- 13b. WirePacketSchema AST, Soundness Proofs, O(N) Bounds & Target Emitters
-- ============================================================================

/-- Primitive wire field encodings (explicit endianness, strict-aliasing-safe C11). -/
inductive WirePrim where
  | u8 | u16le | u16be | u32le | u32be | u64le | u64be | bytes4Magic
deriving Repr, DecidableEq

/-- Byte width of a wire primitive. -/
def WirePrim.byteSize : WirePrim → Nat
  | .u8 => 1
  | .u16le => 2
  | .u16be => 2
  | .u32le => 4
  | .u32be => 4
  | .u64le => 8
  | .u64be => 8
  | .bytes4Magic => 4

/-- Declarative single-field validation predicate. -/
inductive WirePred where
  | any
  | eqConst (val : Nat)
  | inRange (lo hi : Nat)
  | maskSubset (validMask : Nat)
  | modEq (m r : Nat)
  | ltConst (bound : Nat)
deriving Repr, DecidableEq

/-- Specification of one fixed-offset header field inside a flat wire packet. -/
structure WireFieldSpec where
  name : String
  offset : Nat
  prim : WirePrim
  pred : WirePred
deriving Repr, DecidableEq

/-- Cross-field payload length and bounded loop contract. -/
inductive WirePayloadContract where
  | exactHeaderOnly
  | minHeader
  | exactScaled (countOffset : Nat) (countPrim : WirePrim) (elemBytes : Nat)
  | boundedVarLen (lenOffset : Nat) (lenPrim : WirePrim) (maxVal : Nat) (exact : Bool)
  | minScaled (countOffset : Nat) (countPrim : WirePrim) (elemBytes : Nat) (extraHdrBytes : Nat)
  | tagLenValLoop (lenOffset : Nat) (lenPrim : WirePrim) (attrHdrBytes : Nat) (alignBytes : Nat) (maxSteps : Nat)
deriving Repr, DecidableEq

/-- Complete declarative schema for one wire packet/header type. -/
structure WirePacketSpec where
  name : String
  fnSuffix : String
  hdrBytes : Nat
  maxPktBytes : Nat
  fields : List WireFieldSpec
  contract : WirePayloadContract
deriving Repr, DecidableEq

/-- Collection of wire packet specs emitted into a standalone repository header. -/
structure WireTargetSchema where
  targetName : String
  cPrefix : String
  cMacroPrefix : String
  cTypePrefix : String
  headerGuard : String
  packets : List WirePacketSpec
deriving Repr, DecidableEq

/-- Decidable well-formedness check for a `WirePred`. -/
def checkWirePredWF : WirePred → Bool
  | .any => true
  | .eqConst _ => true
  | .inRange lo hi => lo ≤ hi
  | .maskSubset _ => true
  | .modEq m r => 0 < m && r < m
  | .ltConst b => 0 < b

/-- Decidable well-formedness check for a `WireFieldSpec`. -/
def checkWireFieldWF (hdrBytes : Nat) (f : WireFieldSpec) : Bool :=
  f.offset + f.prim.byteSize ≤ hdrBytes && checkWirePredWF f.pred

/-- Decidable well-formedness check for a `WirePayloadContract`. -/
def checkWireContractWF (hdrBytes : Nat) : WirePayloadContract → Bool
  | .exactHeaderOnly => true
  | .minHeader => true
  | .exactScaled off prim elem =>
    off + prim.byteSize ≤ hdrBytes && 0 < elem
  | .boundedVarLen off prim _ _ =>
    off + prim.byteSize ≤ hdrBytes
  | .minScaled off prim elem _ =>
    off + prim.byteSize ≤ hdrBytes && 0 < elem
  | .tagLenValLoop off prim attrHdr align maxSteps =>
    off + prim.byteSize ≤ hdrBytes && 1 ≤ attrHdr && 1 ≤ align && 0 < maxSteps

/-- Decidable well-formedness check for a `WirePacketSpec`. -/
def checkWirePacketWF (p : WirePacketSpec) : Bool :=
  0 < p.hdrBytes &&
  p.hdrBytes ≤ ZC_MAX_BUF_LEN &&
  (p.maxPktBytes == 0 || (p.hdrBytes ≤ p.maxPktBytes && p.maxPktBytes ≤ ZC_MAX_BUF_LEN)) &&
  p.fields.all (checkWireFieldWF p.hdrBytes) &&
  checkWireContractWF p.hdrBytes p.contract

/-- Decidable well-formedness check for a `WireTargetSchema`. -/
def checkWireTargetWF (t : WireTargetSchema) : Bool :=
  t.packets.all checkWirePacketWF

/-- Propositional well-formedness for a `WirePayloadContract`. -/
def WireContractWellFormed (hdrBytes : Nat) : WirePayloadContract → Prop
  | .exactHeaderOnly => True
  | .minHeader => True
  | .exactScaled off prim elem => off + prim.byteSize ≤ hdrBytes ∧ 0 < elem
  | .boundedVarLen off prim _ _ => off + prim.byteSize ≤ hdrBytes
  | .minScaled off prim elem _ => off + prim.byteSize ≤ hdrBytes ∧ 0 < elem
  | .tagLenValLoop off prim attrHdr align maxSteps =>
    off + prim.byteSize ≤ hdrBytes ∧ 1 ≤ attrHdr ∧ 1 ≤ align ∧ 0 < maxSteps

/-- Propositional well-formedness for a `WirePacketSpec`. -/
structure WirePacketWellFormed (p : WirePacketSpec) : Prop where
  hdrPos : 0 < p.hdrBytes
  hdrFitsSize : p.hdrBytes ≤ ZC_MAX_BUF_LEN
  maxPktOk : p.maxPktBytes = 0 ∨ (p.hdrBytes ≤ p.maxPktBytes ∧ p.maxPktBytes ≤ ZC_MAX_BUF_LEN)
  fieldsInHeader : ∀ f, f ∈ p.fields → f.offset + f.prim.byteSize ≤ p.hdrBytes
  contractOk : WireContractWellFormed p.hdrBytes p.contract

/-- Propositional well-formedness for a `WireTargetSchema`. -/
def WireTargetWellFormed (t : WireTargetSchema) : Prop :=
  ∀ p, p ∈ t.packets → WirePacketWellFormed p

/-- Soundness of `checkWirePacketWF`: every field and contract offset lies within `[0, hdrBytes)`
    and `hdrBytes` fits in `size_t` / `int32_t` without overflow. -/
theorem wireSchemaWF_sound (p : WirePacketSpec) (h : checkWirePacketWF p = true) :
    WirePacketWellFormed p := by
  unfold checkWirePacketWF at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hPos, hMax⟩, hMaxPkt⟩, hFields⟩, hContract⟩ := h
  have hFieldsMem := all_mem_of_list_all hFields
  refine ⟨hPos, hMax, hMaxPkt, ?_, ?_⟩
  · intro f hf
    have hwf := hFieldsMem f hf
    unfold checkWireFieldWF at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1
  · cases hc : p.contract with
    | exactHeaderOnly => trivial
    | minHeader => trivial
    | exactScaled off prim elem =>
      rw [hc] at hContract
      unfold checkWireContractWF at hContract
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hContract
      exact hContract
    | boundedVarLen off prim mv ex =>
      rw [hc] at hContract
      unfold checkWireContractWF at hContract
      simp only [decide_eq_true_eq] at hContract
      exact hContract
    | minScaled off prim elem ex =>
      rw [hc] at hContract
      unfold checkWireContractWF at hContract
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hContract
      exact hContract
    | tagLenValLoop off prim attrHdr align maxSteps =>
      rw [hc] at hContract
      unfold checkWireContractWF at hContract
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hContract
      exact ⟨hContract.1.1.1, hContract.1.1.2, hContract.1.2, hContract.2⟩

/-- Soundness of `checkWireTargetWF`. -/
theorem wireTargetWF_sound (t : WireTargetSchema) (h : checkWireTargetWF t = true) :
    WireTargetWellFormed t := by
  intro p hp
  exact wireSchemaWF_sound p (all_mem_of_list_all h p hp)

/-- Bounds-checked wire primitive reader. -/
def readWirePrim (buf : Array UInt8) (off : Nat) : WirePrim → Option Nat
  | .u8 =>
    if h : off + 1 ≤ buf.size then some (buf[off].toNat) else none
  | .u16le =>
    if h : off + 2 ≤ buf.size then
      some (buf[off].toNat + buf[off + 1].toNat * 256)
    else none
  | .u16be =>
    if h : off + 2 ≤ buf.size then
      some (buf[off].toNat * 256 + buf[off + 1].toNat)
    else none
  | .u32le | .bytes4Magic =>
    if h : off + 4 ≤ buf.size then
      some (buf[off].toNat + buf[off + 1].toNat * 256 +
            buf[off + 2].toNat * 65536 + buf[off + 3].toNat * 16777216)
    else none
  | .u32be =>
    if h : off + 4 ≤ buf.size then
      some (buf[off].toNat * 16777216 + buf[off + 1].toNat * 65536 +
            buf[off + 2].toNat * 256 + buf[off + 3].toNat)
    else none
  | .u64le =>
    if h : off + 8 ≤ buf.size then
      some (buf[off].toNat + buf[off + 1].toNat * 256 +
            buf[off + 2].toNat * 65536 + buf[off + 3].toNat * 16777216 +
            buf[off + 4].toNat * 4294967296 + buf[off + 5].toNat * 1099511627776 +
            buf[off + 6].toNat * 281474976710656 + buf[off + 7].toNat * 72057594037927936)
    else none
  | .u64be =>
    if h : off + 8 ≤ buf.size then
      some (buf[off].toNat * 72057594037927936 + buf[off + 1].toNat * 281474976710656 +
            buf[off + 2].toNat * 1099511627776 + buf[off + 3].toNat * 4294967296 +
            buf[off + 4].toNat * 16777216 + buf[off + 5].toNat * 65536 +
            buf[off + 6].toNat * 256 + buf[off + 7].toNat)
    else none

theorem readWirePrim_bounds {buf : Array UInt8} {off v : Nat} {p : WirePrim}
    (h : readWirePrim buf off p = some v) :
    off + p.byteSize ≤ buf.size := by
  cases p with
  | u8 =>
    by_cases hle : off + 1 ≤ buf.size
    · exact hle
    · simp [readWirePrim, hle] at h
  | u16le =>
    by_cases hle : off + 2 ≤ buf.size
    · exact hle
    · simp [readWirePrim, hle] at h
  | u16be =>
    by_cases hle : off + 2 ≤ buf.size
    · exact hle
    · simp [readWirePrim, hle] at h
  | u32le =>
    by_cases hle : off + 4 ≤ buf.size
    · exact hle
    · simp [readWirePrim, hle] at h
  | u32be =>
    by_cases hle : off + 4 ≤ buf.size
    · exact hle
    · simp [readWirePrim, hle] at h
  | u64le =>
    by_cases hle : off + 8 ≤ buf.size
    · exact hle
    · simp [readWirePrim, hle] at h
  | u64be =>
    by_cases hle : off + 8 ≤ buf.size
    · exact hle
    · simp [readWirePrim, hle] at h
  | bytes4Magic =>
    by_cases hle : off + 4 ≤ buf.size
    · exact hle
    · simp [readWirePrim, hle] at h

/-- Evaluate a `WirePred` on a decoded unsigned field value. -/
def evalWirePred (pred : WirePred) (v : Nat) : Bool :=
  match pred with
  | .any => true
  | .eqConst c => v == c
  | .inRange lo hi => lo ≤ v && v ≤ hi
  | .maskSubset validMask => (v &&& validMask) == v
  | .modEq m r => 0 < m && v % m == r
  | .ltConst b => v < b

/-- Evaluate all header fields against a byte buffer. -/
def evalWireFields (buf : Array UInt8) : List WireFieldSpec → Bool
  | [] => true
  | f :: fs =>
    match readWirePrim buf f.offset f.prim with
    | none => false
    | some v => evalWirePred f.pred v && evalWireFields buf fs

private theorem evalWireFields_mem {buf : Array UInt8} {fs : List WireFieldSpec}
    (h : evalWireFields buf fs = true) :
    ∀ f, f ∈ fs → ∃ v, readWirePrim buf f.offset f.prim = some v ∧ evalWirePred f.pred v = true := by
  induction fs with
  | nil => intro f hf; cases hf
  | cons a rest ih =>
    unfold evalWireFields at h
    cases hr : readWirePrim buf a.offset a.prim with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h
      simp only [Bool.and_eq_true] at h
      intro f hf
      cases hf with
      | head => exact ⟨v, hr, h.1⟩
      | tail _ hmem => exact ih h.2 f hmem

/-- Bounded TLV walk over `[pos, endPos)` within `buf` (e.g., STUN attributes). -/
def evalTlvLoop (buf : Array UInt8) (pos endPos attrHdrBytes alignBytes : Nat) : Nat → Bool
  | 0 => pos == endPos
  | fuel + 1 =>
    if pos == endPos then true
    else if h : pos + attrHdrBytes ≤ endPos ∧ endPos ≤ buf.size then
      let attrLen :=
        if h2 : pos + 4 ≤ buf.size then
          buf[pos + 2].toNat * 256 + buf[pos + 3].toNat
        else 0
      if pos + attrHdrBytes + attrLen ≤ endPos then
        let step := attrHdrBytes + alignUp attrLen alignBytes
        let nextPos := if pos + step ≤ endPos then pos + step else endPos
        evalTlvLoop buf nextPos endPos attrHdrBytes alignBytes fuel
      else false
    else false

/-- Step counter for TLV walk (identical termination structure to `evalTlvLoop`). -/
def tlvLoopSteps (buf : Array UInt8) (pos endPos attrHdrBytes alignBytes : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if h : pos + attrHdrBytes ≤ endPos then
      let attrLen :=
        if h2 : pos + 4 ≤ buf.size then
          buf[pos + 2].toNat * 256 + buf[pos + 3].toNat
        else 0
      let step := attrHdrBytes + alignUp attrLen alignBytes
      let nextPos := if pos + step ≤ endPos then pos + step else endPos
      1 + tlvLoopSteps buf nextPos endPos attrHdrBytes alignBytes fuel
    else 0

theorem tlvLoopSteps_bound (buf : Array UInt8) (pos endPos attrHdrBytes alignBytes fuel : Nat)
    (ha : 1 ≤ attrHdrBytes) :
    tlvLoopSteps buf pos endPos attrHdrBytes alignBytes fuel ≤ (endPos - pos) / attrHdrBytes := by
  induction fuel generalizing pos with
  | zero =>
    unfold tlvLoopSteps
    exact Nat.zero_le _
  | succ k ih =>
    unfold tlvLoopSteps
    split
    · rename_i hle
      dsimp only
      let attrLen :=
        if h2 : pos + 4 ≤ buf.size then
          buf[pos + 2].toNat * 256 + buf[pos + 3].toNat
        else 0
      let step := attrHdrBytes + alignUp attrLen alignBytes
      let nextPos := if pos + step ≤ endPos then pos + step else endPos
      have hStepGe : attrHdrBytes ≤ step := Nat.le_add_right attrHdrBytes _
      have hNextGe : pos + attrHdrBytes ≤ nextPos := by
        by_cases hcs : pos + step ≤ endPos
        · simp only [nextPos, hcs, ↓reduceIte]; omega
        · simp only [nextPos, hcs, ↓reduceIte]; exact hle
      have hNextLe : nextPos ≤ endPos := by
        by_cases hcs : pos + step ≤ endPos
        · simp only [nextPos, hcs, ↓reduceIte]
        · simp only [nextPos, hcs, ↓reduceIte]; exact Nat.le_refl _
      have ihStep := ih nextPos
      have hRemLe : endPos - nextPos ≤ endPos - pos - attrHdrBytes := by omega
      have hDivMono : (endPos - nextPos) / attrHdrBytes ≤ (endPos - pos - attrHdrBytes) / attrHdrBytes :=
        Nat.div_le_div_right hRemLe
      have hSub : (endPos - pos - attrHdrBytes) + attrHdrBytes = endPos - pos := by omega
      have hPosA : 0 < attrHdrBytes := by omega
      have hDivEq : (endPos - pos) / attrHdrBytes = (endPos - pos - attrHdrBytes) / attrHdrBytes + 1 := by
        have h1 := Nat.add_div_right (endPos - pos - attrHdrBytes) hPosA
        rw [hSub] at h1
        exact h1
      change 1 + tlvLoopSteps buf nextPos endPos attrHdrBytes alignBytes k ≤ (endPos - pos) / attrHdrBytes
      omega
    · exact Nat.zero_le _

/-- Minimum byte consumption per step for a `WirePacketSpec`. -/
def WirePacketSpec.minStepBytes (p : WirePacketSpec) : Nat :=
  match p.contract with
  | .tagLenValLoop _ _ attrHdr _ _ => if attrHdr == 0 then 1 else attrHdr
  | _ => 1

theorem minStepBytes_pos (p : WirePacketSpec) : 1 ≤ p.minStepBytes := by
  unfold WirePacketSpec.minStepBytes
  cases p.contract with
  | exactHeaderOnly => dsimp only; omega
  | minHeader => dsimp only; omega
  | exactScaled _ _ _ => dsimp only; omega
  | boundedVarLen _ _ _ _ => dsimp only; omega
  | minScaled _ _ _ _ => dsimp only; omega
  | tagLenValLoop _ _ attrHdr _ _ =>
    dsimp only
    cases attrHdr <;> simp <;> omega

/-- Executable bounds-checked validator for any declarative `WirePacketSpec`. -/
def wireValidatePacket (p : WirePacketSpec) (buf : Array UInt8) : Option Nat :=
  if !(p.hdrBytes ≤ buf.size && buf.size ≤ ZC_MAX_BUF_LEN) then none
  else if !(p.maxPktBytes == 0 || buf.size ≤ p.maxPktBytes) then none
  else if !evalWireFields buf p.fields then none
  else
    match p.contract with
    | .exactHeaderOnly =>
      if buf.size == p.hdrBytes then some p.hdrBytes else none
    | .minHeader =>
      some p.hdrBytes
    | .exactScaled countOff countPrim elemBytes =>
      match readWirePrim buf countOff countPrim with
      | none => none
      | some cnt =>
        let tailEnd := p.hdrBytes + cnt * elemBytes
        if tailEnd == buf.size then some tailEnd else none
    | .minScaled countOff countPrim elemBytes extraHdr =>
      match readWirePrim buf countOff countPrim with
      | none => none
      | some cnt =>
        let tailEnd := p.hdrBytes + extraHdr + cnt * elemBytes
        if tailEnd ≤ buf.size then some tailEnd else none
    | .boundedVarLen lenOff lenPrim maxVal exact =>
      match readWirePrim buf lenOff lenPrim with
      | none => none
      | some lv =>
        if lv ≤ maxVal then
          let tailEnd := p.hdrBytes + lv
          if (if exact then tailEnd == buf.size else tailEnd ≤ buf.size) then some tailEnd else none
        else none
    | .tagLenValLoop lenOff lenPrim attrHdr align maxSteps =>
      match readWirePrim buf lenOff lenPrim with
      | none => none
      | some lv =>
        let tailEnd := p.hdrBytes + lv
        if tailEnd ≤ buf.size then
          let minStep := if attrHdr == 0 then 1 else attrHdr
          let fuel := Nat.min maxSteps (buf.size / minStep + 1)
          if evalTlvLoop buf p.hdrBytes tailEnd attrHdr align fuel then some tailEnd else none
        else none

/-- Total step count executed by `wireValidatePacket` (bounded linearly on ALL inputs). -/
def wireValidatePacketSteps (p : WirePacketSpec) (buf : Array UInt8) : Nat :=
  let base := 1 + p.fields.length
  match p.contract with
  | .tagLenValLoop lenOff lenPrim attrHdr align maxSteps =>
    match readWirePrim buf lenOff lenPrim with
    | none => base + 1
    | some lv =>
      let tailEnd := p.hdrBytes + lv
      if tailEnd ≤ buf.size then
        let minStep := if attrHdr == 0 then 1 else attrHdr
        let fuel := Nat.min maxSteps (buf.size / minStep + 1)
        base + 1 + tlvLoopSteps buf p.hdrBytes tailEnd attrHdr align fuel
      else base + 1
  | _ => base + 1

/-- Formal OOB-freedom certificate implied by `wireValidatePacket`. -/
def WireContractValid (hdrBytes : Nat) (c : WirePayloadContract) (buf : Array UInt8) (tailEnd : Nat) : Prop :=
  match c with
  | .exactHeaderOnly => tailEnd = hdrBytes ∧ buf.size = hdrBytes
  | .minHeader => tailEnd = hdrBytes ∧ hdrBytes ≤ buf.size
  | .exactScaled off prim elem =>
    ∃ cnt, readWirePrim buf off prim = some cnt ∧
      off + prim.byteSize ≤ buf.size ∧
      tailEnd = hdrBytes + cnt * elem ∧ tailEnd = buf.size
  | .minScaled off prim elem extra =>
    ∃ cnt, readWirePrim buf off prim = some cnt ∧
      off + prim.byteSize ≤ buf.size ∧
      tailEnd = hdrBytes + extra + cnt * elem ∧ tailEnd ≤ buf.size
  | .boundedVarLen off prim maxVal exact =>
    ∃ lv, readWirePrim buf off prim = some lv ∧
      off + prim.byteSize ≤ buf.size ∧
      lv ≤ maxVal ∧ tailEnd = hdrBytes + lv ∧
      (if exact then tailEnd = buf.size else tailEnd ≤ buf.size)
  | .tagLenValLoop off prim attrHdr align maxSteps =>
    ∃ lv, readWirePrim buf off prim = some lv ∧
      off + prim.byteSize ≤ buf.size ∧
      tailEnd = hdrBytes + lv ∧ tailEnd ≤ buf.size ∧
      evalTlvLoop buf hdrBytes tailEnd attrHdr align
        (Nat.min maxSteps (buf.size / (if attrHdr == 0 then 1 else attrHdr) + 1)) = true

structure WireValidCert (p : WirePacketSpec) (buf : Array UInt8) (tailEnd : Nat) : Prop where
  hdrInBounds : p.hdrBytes ≤ buf.size
  bufBounded : buf.size ≤ ZC_MAX_BUF_LEN
  spanInBounds : p.hdrBytes ≤ tailEnd ∧ tailEnd ≤ buf.size
  fieldsInBounds : ∀ f, f ∈ p.fields →
    f.offset + f.prim.byteSize ≤ buf.size ∧
    ∃ v, readWirePrim buf f.offset f.prim = some v ∧ evalWirePred f.pred v = true
  contractValid : WireContractValid p.hdrBytes p.contract buf tailEnd

/-- Required Theorem 2 (`wireValidate_no_oob`): acceptance implies `pkt_len ≥ hdrBytes`,
    all header fields lie strictly within `buf`, and every trailing span / element / TLV
    endpoint satisfies `hdrBytes ≤ tailEnd ≤ buf.size` with zero overflow or wraparound. -/
theorem wireValidate_no_oob (p : WirePacketSpec) (_hwf : WirePacketWellFormed p)
    (buf : Array UInt8) (tailEnd : Nat)
    (hval : wireValidatePacket p buf = some tailEnd) :
    WireValidCert p buf tailEnd := by
  unfold wireValidatePacket at hval
  split at hval
  · cases hval
  rename_i hHdrOk
  have hSizeGe : p.hdrBytes ≤ buf.size := by
    by_cases h1 : p.hdrBytes ≤ buf.size
    · exact h1
    · exfalso; simp [h1] at hHdrOk
  have hSizeLe : buf.size ≤ ZC_MAX_BUF_LEN := by
    by_cases h2 : buf.size ≤ ZC_MAX_BUF_LEN
    · exact h2
    · exfalso; simp [h2] at hHdrOk
  split at hval
  · cases hval
  split at hval
  · cases hval
  have hFieldsEval : evalWireFields buf p.fields = true := by
    cases hf : evalWireFields buf p.fields <;> simp_all
  have hFieldsMem := evalWireFields_mem hFieldsEval
  have hFldsCert : ∀ f, f ∈ p.fields →
      f.offset + f.prim.byteSize ≤ buf.size ∧
      ∃ v, readWirePrim buf f.offset f.prim = some v ∧ evalWirePred f.pred v = true := by
    intro f hf
    obtain ⟨v, hrv, hpred⟩ := hFieldsMem f hf
    exact ⟨readWirePrim_bounds hrv, v, hrv, hpred⟩
  cases hc : p.contract <;> rw [hc] at hval
  · dsimp only at hval
    split at hval
    · rename_i hEq
      simp only [beq_iff_eq] at hEq
      injection hval with hEnd
      subst hEnd
      refine ⟨hSizeGe, hSizeLe, ⟨Nat.le_refl _, hSizeGe⟩, hFldsCert, ?_⟩
      unfold WireContractValid; rw [hc]; exact ⟨rfl, hEq⟩
    · cases hval
  · dsimp only at hval
    injection hval with hEnd
    subst hEnd
    refine ⟨hSizeGe, hSizeLe, ⟨Nat.le_refl _, hSizeGe⟩, hFldsCert, ?_⟩
    unfold WireContractValid; rw [hc]; exact ⟨rfl, hSizeGe⟩
  · rename_i off prim elem
    dsimp only at hval
    cases hr : readWirePrim buf off prim with
    | none => rw [hr] at hval; cases hval
    | some cnt =>
      rw [hr] at hval
      dsimp only at hval
      split at hval
      · rename_i hEq
        simp only [beq_iff_eq] at hEq
        injection hval with hEnd
        subst hEnd
        have hBound : p.hdrBytes + cnt * elem ≤ buf.size := by omega
        refine ⟨hSizeGe, hSizeLe, ⟨Nat.le_add_right _ _, hBound⟩, hFldsCert, ?_⟩
        unfold WireContractValid; rw [hc]
        exact ⟨cnt, hr, readWirePrim_bounds hr, rfl, hEq⟩
      · cases hval
  · rename_i off prim maxVal exact
    dsimp only at hval
    cases hr : readWirePrim buf off prim with
    | none => rw [hr] at hval; cases hval
    | some lv =>
      rw [hr] at hval
      dsimp only at hval
      by_cases hLvMax : lv ≤ maxVal
      · simp only [hLvMax, ↓reduceIte] at hval
        cases exact
        · by_cases hChk : p.hdrBytes + lv ≤ buf.size
          · simp [hChk] at hval
            subst hval
            refine ⟨hSizeGe, hSizeLe, ⟨Nat.le_add_right _ _, hChk⟩, hFldsCert, ?_⟩
            unfold WireContractValid; rw [hc]
            exact ⟨lv, hr, readWirePrim_bounds hr, hLvMax, rfl, hChk⟩
          · simp [hChk] at hval
        · by_cases hChk : p.hdrBytes + lv = buf.size
          · have hBeq : (p.hdrBytes + lv == buf.size) = true := beq_iff_eq.mpr hChk
            simp only [hBeq, ↓reduceIte, Option.some.injEq] at hval
            subst hval
            have hBound : p.hdrBytes + lv ≤ buf.size := by omega
            refine ⟨hSizeGe, hSizeLe, ⟨Nat.le_add_right _ _, hBound⟩, hFldsCert, ?_⟩
            unfold WireContractValid; rw [hc]
            exact ⟨lv, hr, readWirePrim_bounds hr, hLvMax, rfl, hChk⟩
          · have hBeq : (p.hdrBytes + lv == buf.size) = false := beq_false_of_ne hChk
            simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hval; cases hval
      · simp only [hLvMax, ↓reduceIte] at hval; cases hval
  · rename_i off prim elem extra
    dsimp only at hval
    cases hr : readWirePrim buf off prim with
    | none => rw [hr] at hval; cases hval
    | some cnt =>
      rw [hr] at hval
      dsimp only at hval
      by_cases hLe : p.hdrBytes + extra + cnt * elem ≤ buf.size
      · simp only [hLe, ↓reduceIte, Option.some.injEq] at hval
        subst hval
        refine ⟨hSizeGe, hSizeLe, ⟨by omega, hLe⟩, hFldsCert, ?_⟩
        unfold WireContractValid; rw [hc]
        exact ⟨cnt, hr, readWirePrim_bounds hr, rfl, hLe⟩
      · simp only [hLe, ↓reduceIte] at hval; cases hval
  · rename_i off prim attrHdr align maxSteps
    dsimp only at hval
    cases hr : readWirePrim buf off prim with
    | none => rw [hr] at hval; cases hval
    | some lv =>
      rw [hr] at hval
      dsimp only at hval
      by_cases hLe : p.hdrBytes + lv ≤ buf.size
      · simp only [hLe, ↓reduceIte] at hval
        by_cases hLoop : evalTlvLoop buf p.hdrBytes (p.hdrBytes + lv) attrHdr align
            (Nat.min maxSteps (buf.size / (if attrHdr == 0 then 1 else attrHdr) + 1)) = true
        · simp only [hLoop, ↓reduceIte, Option.some.injEq] at hval
          subst hval
          refine ⟨hSizeGe, hSizeLe, ⟨Nat.le_add_right _ _, hLe⟩, hFldsCert, ?_⟩
          unfold WireContractValid; rw [hc]
          exact ⟨lv, hr, readWirePrim_bounds hr, rfl, hLe, hLoop⟩
        · simp only [hLoop, Bool.false_eq_true, ↓reduceIte] at hval; cases hval
      · simp only [hLe, ↓reduceIte] at hval; cases hval

/-- Required Theorem 3 (`wireValidate_linear_steps`): total validation steps (including any
    TLV/chunk loop) are unconditionally bounded by `p.fields.length + (buf.size / p.minStepBytes) + 2`
    where each TLV iteration consumes strictly `≥ attrHdrBytes ≥ 1` bytes. -/
theorem wireValidate_linear_steps (p : WirePacketSpec) (hwf : WirePacketWellFormed p)
    (buf : Array UInt8) :
    wireValidatePacketSteps p buf ≤ p.fields.length + (buf.size / p.minStepBytes) + 2 := by
  unfold wireValidatePacketSteps WirePacketSpec.minStepBytes
  have hcwf := hwf.contractOk
  cases hc : p.contract
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · rename_i off prim attrHdr align maxSteps
    rw [hc] at hcwf
    unfold WireContractWellFormed at hcwf
    have hAttrPos : 1 ≤ attrHdr := hcwf.2.1
    have hMinEq : (if attrHdr == 0 then 1 else attrHdr) = attrHdr := by
      cases attrHdr with
      | zero => omega
      | succ n => rfl
    dsimp only
    simp only [hMinEq]
    cases hr : readWirePrim buf off prim with
    | none =>
      dsimp only
      have h0 : 0 ≤ buf.size / attrHdr := Nat.zero_le _
      omega
    | some lv =>
      dsimp only
      by_cases hLe : p.hdrBytes + lv ≤ buf.size
      · simp only [hLe, ↓reduceIte]
        have hTlv := tlvLoopSteps_bound buf p.hdrBytes (p.hdrBytes + lv) attrHdr align
          (Nat.min maxSteps (buf.size / attrHdr + 1)) hAttrPos
        have hRemLe : (p.hdrBytes + lv - p.hdrBytes) / attrHdr ≤ buf.size / attrHdr :=
          Nat.div_le_div_right (by omega)
        omega
      · simp only [hLe, ↓reduceIte]
        have h0 : 0 ≤ buf.size / attrHdr := Nat.zero_le _
        omega

-- ============================================================================
-- 13c. Concrete Target Schemas: zcrudp, zpsync, zcvid, zcstream
-- ============================================================================

def zcrudpWireTarget : WireTargetSchema := {
  targetName := "zcrudp"
  cPrefix := "rudp_zcv"
  cMacroPrefix := "RUDP_ZCV"
  cTypePrefix := "RudpZcv"
  headerGuard := "RUDP_ZCV_VALIDATOR_H"
  packets := [
    { name := "RUDP_DATAGRAM"
      fnSuffix := "datagram_hdr"
      hdrBytes := 4
      maxPktBytes := 0
      fields := [
        { name := "ack", offset := 0, prim := .u16be, pred := .any },
        { name := "ack_channel", offset := 2, prim := .u8, pred := .ltConst 255 },
        { name := "count", offset := 3, prim := .u8, pred := .any }
      ]
      contract := .exactScaled 3 .u8 8 },
    { name := "RUDP_RECORD"
      fnSuffix := "record_hdr"
      hdrBytes := 8
      maxPktBytes := 0
      fields := [
        { name := "channel_id", offset := 0, prim := .u8, pred := .ltConst 255 },
        { name := "flags", offset := 1, prim := .u8, pred := .maskSubset 0xBF },
        { name := "seq_num", offset := 2, prim := .u16be, pred := .any },
        { name := "payload_type", offset := 4, prim := .u8, pred := .any },
        { name := "payload_flags", offset := 5, prim := .u8, pred := .any },
        { name := "payload_val", offset := 6, prim := .u16be, pred := .any }
      ]
      contract := .exactHeaderOnly },
    { name := "RUDP_NEXTGEN_MIN"
      fnSuffix := "nextgen_min"
      hdrBytes := 4
      maxPktBytes := 0
      fields := []
      contract := .minHeader }
  ]
}

def zpsyncWireTarget : WireTargetSchema := {
  targetName := "zpsync"
  cPrefix := "zpsync_zcv"
  cMacroPrefix := "ZPSYNC_ZCV"
  cTypePrefix := "ZpsyncZcv"
  headerGuard := "ZPSYNC_ZCV_VALIDATOR_H"
  packets := [
    { name := "ZPSYNC_STUN_BINDING_RESP"
      fnSuffix := "stun_hdr"
      hdrBytes := 20
      maxPktBytes := 0
      fields := [
        { name := "msg_type", offset := 0, prim := .u16be, pred := .eqConst 0x0101 },
        { name := "msg_len", offset := 2, prim := .u16be, pred := .any },
        { name := "magic_cookie", offset := 4, prim := .u32be, pred := .eqConst 0x2112A442 }
      ]
      contract := .tagLenValLoop 2 .u16be 4 4 16384 },
    { name := "ZPSYNC_CRUISE_PLAIN"
      fnSuffix := "cruise_plain_hdr"
      hdrBytes := 12
      maxPktBytes := 1192
      fields := [
        { name := "magic", offset := 0, prim := .u16be, pred := .eqConst 0x5A56 },
        { name := "flags", offset := 2, prim := .u8, pred := .any },
        { name := "tail_lo", offset := 3, prim := .u8, pred := .any },
        { name := "frame_id", offset := 4, prim := .u32be, pred := .any },
        { name := "frag_idx", offset := 8, prim := .u16be, pred := .any },
        { name := "total_frags", offset := 10, prim := .u16be, pred := .inRange 1 64 }
      ]
      contract := .minHeader },
    { name := "ZPSYNC_HS_WIRE"
      fnSuffix := "hs_wire_hdr"
      hdrBytes := 84
      maxPktBytes := 84
      fields := []
      contract := .exactHeaderOnly },
    { name := "ZPSYNC_HS_PLAIN"
      fnSuffix := "hs_plain_hdr"
      hdrBytes := 56
      maxPktBytes := 56
      fields := [
        { name := "magic", offset := 0, prim := .u32be, pred := .eqConst 0x5A504853 },
        { name := "msg_type", offset := 4, prim := .u8, pred := .inRange 1 3 }
      ]
      contract := .exactHeaderOnly },
    { name := "ZPSYNC_SENTINEL_PLAIN"
      fnSuffix := "sentinel_plain_hdr"
      hdrBytes := 24
      maxPktBytes := 24
      fields := [
        { name := "magic", offset := 0, prim := .u32be, pred := .eqConst 0x5A50534E }
      ]
      contract := .exactHeaderOnly },
    { name := "ZPSYNC_LAN_WIRE"
      fnSuffix := "lan_wire_hdr"
      hdrBytes := 52
      maxPktBytes := 52
      fields := []
      contract := .exactHeaderOnly },
    { name := "ZPSYNC_LAN_PLAIN"
      fnSuffix := "lan_plain_hdr"
      hdrBytes := 24
      maxPktBytes := 24
      fields := [
        { name := "magic", offset := 0, prim := .u32be, pred := .eqConst 0x5A504C4E },
        { name := "port", offset := 4, prim := .u16be, pred := .inRange 1 65535 }
      ]
      contract := .exactHeaderOnly },
    { name := "ZPSYNC_KRPC_MIN"
      fnSuffix := "krpc_min_hdr"
      hdrBytes := 2
      maxPktBytes := 1500
      fields := [
        { name := "dict_open", offset := 0, prim := .u8, pred := .eqConst 100 }
      ]
      contract := .minHeader }
  ]
}

def zcvidWireTarget : WireTargetSchema := {
  targetName := "zcvid"
  cPrefix := "zcvid_zcv"
  cMacroPrefix := "ZCVID_ZCV"
  cTypePrefix := "ZcvidZcv"
  headerGuard := "ZCVID_ZCV_VALIDATOR_H"
  packets := [
    { name := "ZCVID_PKT_HDR"
      fnSuffix := "pkt_hdr"
      hdrBytes := 12
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .u16le, pred := .eqConst 0x5456 },
        { name := "pixfmt", offset := 2, prim := .u8, pred := .any },
        { name := "plane", offset := 3, prim := .u8, pred := .inRange 0 2 },
        { name := "frame_id", offset := 4, prim := .u16le, pred := .any },
        { name := "start_block", offset := 6, prim := .u32le, pred := .any },
        { name := "num_tokens", offset := 10, prim := .u16le, pred := .any }
      ]
      contract := .minHeader },
    { name := "ZCVID_ZCLH"
      fnSuffix := "zclh_hdr"
      hdrBytes := 12
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x484C435A },
        { name := "w", offset := 4, prim := .u16le, pred := .modEq 8 0 },
        { name := "h", offset := 6, prim := .u16le, pred := .modEq 8 0 },
        { name := "codec", offset := 8, prim := .u8, pred := .ltConst 8 },
        { name := "qp", offset := 9, prim := .u8, pred := .inRange 0 51 },
        { name := "is_inter", offset := 10, prim := .u8, pred := .inRange 0 1 }
      ]
      contract := .minHeader },
    { name := "ZCVID_ZCLS"
      fnSuffix := "zcls_hdr"
      hdrBytes := 12
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x534C435A },
        { name := "w", offset := 4, prim := .u16le, pred := .modEq 8 0 },
        { name := "h", offset := 6, prim := .u16le, pred := .modEq 8 0 },
        { name := "codec", offset := 8, prim := .u8, pred := .ltConst 8 },
        { name := "qp", offset := 9, prim := .u8, pred := .inRange 0 51 },
        { name := "is_inter", offset := 10, prim := .u8, pred := .inRange 0 1 },
        { name := "nslices", offset := 11, prim := .u8, pred := .inRange 1 24 }
      ]
      contract := .minScaled 11 .u8 4 0 },
    { name := "ZCVID_ZCMV"
      fnSuffix := "zcmv_hdr"
      hdrBytes := 16
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x564D435A },
        { name := "w", offset := 4, prim := .u16le, pred := .modEq 32 0 },
        { name := "h", offset := 6, prim := .u16le, pred := .modEq 32 0 },
        { name := "qp", offset := 8, prim := .u8, pred := .inRange 0 51 },
        { name := "mv_mode", offset := 9, prim := .u8, pred := .inRange 0 2 },
        { name := "mv_bytes", offset := 12, prim := .u32le, pred := .inRange 1 0x7FFFFFFF }
      ]
      contract := .minScaled 12 .u32le 1 13 },
    { name := "ZCVID_ZCRB"
      fnSuffix := "zcrb_hdr"
      hdrBytes := 12
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x4252435A },
        { name := "w", offset := 4, prim := .u16le, pred := .modEq 8 0 },
        { name := "h", offset := 6, prim := .u16le, pred := .modEq 8 0 },
        { name := "qp", offset := 8, prim := .u8, pred := .inRange 0 51 },
        { name := "rdo_flag", offset := 9, prim := .u8, pred := .eqConst 1 }
      ]
      contract := .minHeader }
  ]
}

def zcstreamWireTarget : WireTargetSchema := {
  targetName := "zcstream"
  cPrefix := "zc_pkt_zcv"
  cMacroPrefix := "ZC_PKT_ZCV"
  cTypePrefix := "ZcPktZcv"
  headerGuard := "ZC_PKT_ZCV_VALIDATOR_H"
  packets := [
    { name := "ZC_VIDEO_HDR"
      fnSuffix := "video_hdr"
      hdrBytes := 16
      maxPktBytes := 1216
      fields := [
        { name := "magic", offset := 0, prim := .u16le, pred := .eqConst 0x5A56 },
        { name := "tail_len", offset := 2, prim := .u16le, pred := .inRange 1 1200 },
        { name := "frame_id", offset := 4, prim := .u32le, pred := .any },
        { name := "frag_idx", offset := 8, prim := .u16le, pred := .any },
        { name := "total_frags", offset := 10, prim := .u16le, pred := .inRange 1 16384 },
        { name := "payload_len", offset := 12, prim := .u16le, pred := .inRange 0 1200 },
        { name := "flags", offset := 14, prim := .u8, pred := .maskSubset 0x03 },
        { name := "parity_count", offset := 15, prim := .u8, pred := .inRange 0 4 }
      ]
      contract := .exactScaled 12 .u16le 1 },
    { name := "ZC_NACK_PKT"
      fnSuffix := "nack_hdr"
      hdrBytes := 10
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x4B4E435A },
        { name := "frame_id", offset := 4, prim := .u32le, pred := .any },
        { name := "count", offset := 8, prim := .u16le, pred := .inRange 0 512 }
      ]
      contract := .minScaled 8 .u16le 2 0 },
    { name := "ZC_INPUT_PKT"
      fnSuffix := "input_hdr"
      hdrBytes := 20
      maxPktBytes := 20
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x3149435A }
      ]
      contract := .exactHeaderOnly },
    { name := "ZC_GAMEPAD_PKT"
      fnSuffix := "gamepad_hdr"
      hdrBytes := 24
      maxPktBytes := 24
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x5047435A }
      ]
      contract := .exactHeaderOnly },
    { name := "ZC_AUDIO_PKT"
      fnSuffix := "audio_hdr"
      hdrBytes := 16
      maxPktBytes := 0
      fields := [
        { name := "channels", offset := 12, prim := .u8, pred := .inRange 1 2 },
        { name := "codec", offset := 13, prim := .u8, pred := .eqConst 1 },
        { name := "samples_per_ch", offset := 14, prim := .u16le, pred := .inRange 1 65535 }
      ]
      contract := .minHeader },
    { name := "ZC_CLIPBOARD_PKT"
      fnSuffix := "clipboard_hdr"
      hdrBytes := 10
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x4243435A },
        { name := "len", offset := 8, prim := .u16le, pred := .inRange 0 1024 }
      ]
      contract := .boundedVarLen 8 .u16le 1024 false },
    { name := "ZC_RUMBLE_PKT"
      fnSuffix := "rumble_hdr"
      hdrBytes := 8
      maxPktBytes := 8
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x4252435A },
        { name := "index", offset := 4, prim := .u8, pred := .inRange 0 3 }
      ]
      contract := .exactHeaderOnly },
    { name := "ZC_CURSOR_PKT"
      fnSuffix := "cursor_hdr"
      hdrBytes := 24
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x5243435A },
        { name := "data_len", offset := 22, prim := .u16le, pred := .inRange 0 1024 }
      ]
      contract := .boundedVarLen 22 .u16le 1024 false },
    { name := "ZC_CLIP_CHUNK_PKT"
      fnSuffix := "clip_chunk_hdr"
      hdrBytes := 16
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x3243435A },
        { name := "chunk_len", offset := 12, prim := .u16le, pred := .inRange 0 1024 }
      ]
      contract := .boundedVarLen 12 .u16le 1024 false },
    { name := "ZC_FILE_CHUNK_PKT"
      fnSuffix := "file_chunk_hdr"
      hdrBytes := 16
      maxPktBytes := 0
      fields := [
        { name := "magic", offset := 0, prim := .bytes4Magic, pred := .eqConst 0x5446435A },
        { name := "chunk_len", offset := 12, prim := .u16le, pred := .inRange 0 1024 }
      ]
      contract := .boundedVarLen 12 .u16le 1024 false }
  ]
}

theorem zcrudpWireTarget_wf : WireTargetWellFormed zcrudpWireTarget :=
  wireTargetWF_sound zcrudpWireTarget (by decide)

theorem zpsyncWireTarget_wf : WireTargetWellFormed zpsyncWireTarget :=
  wireTargetWF_sound zpsyncWireTarget (by decide)

theorem zcvidWireTarget_wf : WireTargetWellFormed zcvidWireTarget :=
  wireTargetWF_sound zcvidWireTarget (by decide)

theorem zcstreamWireTarget_wf : WireTargetWellFormed zcstreamWireTarget :=
  wireTargetWF_sound zcstreamWireTarget (by decide)

-- ============================================================================
-- 13d. Deterministic Lean 4 -> C11 Wire Target Header Emitter
-- ============================================================================

private def wireCType : WirePrim → String
  | .u8 => "uint8_t"
  | .u16le | .u16be => "uint16_t"
  | .u32le | .u32be | .bytes4Magic => "uint32_t"
  | .u64le | .u64be => "uint64_t"

private def wireCLoader (pfx : String) : WirePrim → String
  | .u8 => s!"{pfx}_load_u8"
  | .u16le => s!"{pfx}_load_u16_le"
  | .u16be => s!"{pfx}_load_u16_be"
  | .u32le | .bytes4Magic => s!"{pfx}_load_u32_le"
  | .u32be => s!"{pfx}_load_u32_be"
  | .u64le => s!"{pfx}_load_u64_le"
  | .u64be => s!"{pfx}_load_u64_be"

private def wireConstLit (prim : WirePrim) (v : Nat) : String :=
  match prim with
  | .u8 | .u16le | .u16be | .u32le | .u32be | .bytes4Magic => toHex32 v
  | .u64le | .u64be => s!"{v}ull"

private def emitWireFieldCheck (p m : String) (f : WireFieldSpec) : List String :=
  let ty := wireCType f.prim
  let ld := wireCLoader p f.prim
  let vname := s!"f_{f.name}"
  let decl := s!"    {ty} {vname} = {ld}(buf + {f.offset}u);"
  let isMagic := f.name == "magic" || f.name == "magic_cookie" || f.prim == .bytes4Magic
  let errCode := if isMagic then s!"{m}_ERR_BAD_MAGIC" else s!"{m}_ERR_BAD_FIELD"
  let chk :=
    match f.pred with
    | .any => [s!"    (void){vname};"]
    | .eqConst c => [s!"    if ({vname} != {wireConstLit f.prim c}) return {errCode};"]
    | .inRange lo hi =>
      if lo == 0 then
        [s!"    if ((uint64_t){vname} > {hi}ull) return {m}_ERR_BAD_FIELD;"]
      else
        [s!"    if ((uint64_t){vname} < {lo}ull || (uint64_t){vname} > {hi}ull) return {m}_ERR_BAD_FIELD;"]
    | .maskSubset mask =>
      [s!"    if (({vname} & ~{wireConstLit f.prim mask}) != 0u) return {m}_ERR_BAD_FIELD;"]
    | .modEq modv remv =>
      [s!"    if (({vname} % {modv}u) != {remv}u) return {m}_ERR_BAD_FIELD;"]
    | .ltConst b =>
      [s!"    if ((uint64_t){vname} >= {b}ull) return {m}_ERR_BAD_FIELD;"]
  [decl] ++ chk

private def emitWireContractCheck (p m : String) (pkt : WirePacketSpec) : List String :=
  match pkt.contract with
  | .exactHeaderOnly =>
    [ s!"    if (len != {pkt.hdrBytes}u) return {m}_ERR_LENGTH_MISMATCH;" ]
  | .minHeader =>
    []
  | .exactScaled off prim elem =>
    [ s!"    uint64_t c_cnt = (uint64_t){wireCLoader p prim}(buf + {off}u);",
      s!"    if (c_cnt > (UINT64_MAX - {pkt.hdrBytes}ull) / {elem}ull) return {m}_ERR_OVERFLOW;",
      s!"    uint64_t need = {pkt.hdrBytes}ull + c_cnt * {elem}ull;",
      s!"    if ((uint64_t)len < need) return {m}_ERR_TRUNCATED;",
      s!"    if ((uint64_t)len != need) return {m}_ERR_LENGTH_MISMATCH;" ]
  | .minScaled off prim elem extra =>
    [ s!"    uint64_t c_cnt = (uint64_t){wireCLoader p prim}(buf + {off}u);",
      s!"    if (c_cnt > (UINT64_MAX - {pkt.hdrBytes + extra}ull) / {elem}ull) return {m}_ERR_OVERFLOW;",
      s!"    uint64_t need = {pkt.hdrBytes + extra}ull + c_cnt * {elem}ull;",
      s!"    if ((uint64_t)len < need) return {m}_ERR_TRUNCATED;" ]
  | .boundedVarLen off prim maxVal exact =>
    let eqChk := if exact then [s!"    if ((uint64_t)len != need) return {m}_ERR_LENGTH_MISMATCH;"] else []
    [ s!"    uint64_t c_len = (uint64_t){wireCLoader p prim}(buf + {off}u);",
      s!"    if (c_len > {maxVal}ull) return {m}_ERR_BAD_FIELD;",
      s!"    if (c_len > UINT64_MAX - {pkt.hdrBytes}ull) return {m}_ERR_OVERFLOW;",
      s!"    uint64_t need = {pkt.hdrBytes}ull + c_len;",
      s!"    if ((uint64_t)len < need) return {m}_ERR_TRUNCATED;" ] ++ eqChk
  | .tagLenValLoop off prim attrHdr align maxSteps =>
    [ s!"    uint64_t tlv_len = (uint64_t){wireCLoader p prim}(buf + {off}u);",
      s!"    if (tlv_len > UINT64_MAX - {pkt.hdrBytes}ull) return {m}_ERR_OVERFLOW;",
      s!"    uint64_t tlv_end_u64 = {pkt.hdrBytes}ull + tlv_len;",
      s!"    if (tlv_end_u64 > (uint64_t)len) return {m}_ERR_TRUNCATED;",
      s!"    size_t pos = {pkt.hdrBytes}u;",
      s!"    size_t end = (size_t)tlv_end_u64;",
      s!"    for (size_t step_i = 0u; step_i < {maxSteps}u && pos < end; ++step_i) \{",
      s!"        if (end - pos < {attrHdr}u) return {m}_ERR_TRUNCATED;",
      s!"        uint16_t attr_len = {p}_load_u16_be(buf + pos + 2u);",
      s!"        if ((size_t)attr_len > end - pos - {attrHdr}u) return {m}_ERR_TRUNCATED;",
      s!"        size_t padded = ((size_t)attr_len + ({align}u - 1u)) & ~((size_t){align}u - 1u);",
      s!"        size_t step = {attrHdr}u + padded;",
      s!"        pos = (step <= end - pos) ? (pos + step) : end;",
      "    }",
      s!"    if (pos != end) return {m}_ERR_OVERFLOW;" ]

private def emitWirePacketSchemaFn (t : WireTargetSchema) (pkt : WirePacketSpec) : String :=
  let p := t.cPrefix
  let m := t.cMacroPrefix
  let st := s!"{t.cTypePrefix}Status"
  let maxChk :=
    if pkt.maxPktBytes == 0 then []
    else [s!"    if (len > {pkt.maxPktBytes}u) return {m}_ERR_LENGTH_MISMATCH;"]
  let fldChks := pkt.fields.flatMap (emitWireFieldCheck p m)
  let conChks := emitWireContractCheck p m pkt
  joinLines (
    [ s!"static inline {st} {p}_check_{pkt.fnSuffix}_schema(const uint8_t *buf, size_t len) \{",
      s!"    if (buf == NULL) return {m}_ERR_NULL;",
      s!"    if (len < {pkt.hdrBytes}u) return {m}_ERR_TRUNCATED;",
      s!"    if (len > 0x7FFFFFFFu) return {m}_ERR_OVERFLOW;" ]
    ++ maxChk ++ fldChks ++ conChks ++
    [ s!"    return {m}_OK;", "}" ]
  )

private def emitWireCommonHelpers (t : WireTargetSchema) : List String :=
  let p := t.cPrefix
  [ "/* Strict-aliasing-safe, alignment-safe, endian-neutral memcpy load helpers */",
    s!"static inline uint8_t {p}_load_u8(const uint8_t *ptr) \{",
    "    uint8_t v = 0u;",
    "    memcpy(&v, ptr, 1u);",
    "    return v;",
    "}",
    "",
    s!"static inline uint16_t {p}_load_u16_le(const uint8_t *ptr) \{",
    "    uint8_t b[2];",
    "    memcpy(b, ptr, 2u);",
    "    return (uint16_t)((uint16_t)b[0] | ((uint16_t)b[1] << 8u));",
    "}",
    "",
    s!"static inline uint16_t {p}_load_u16_be(const uint8_t *ptr) \{",
    "    uint8_t b[2];",
    "    memcpy(b, ptr, 2u);",
    "    return (uint16_t)(((uint16_t)b[0] << 8u) | (uint16_t)b[1]);",
    "}",
    "",
    s!"static inline uint32_t {p}_load_u32_le(const uint8_t *ptr) \{",
    "    uint8_t b[4];",
    "    memcpy(b, ptr, 4u);",
    "    return ((uint32_t)b[0]) | ((uint32_t)b[1] << 8u) | ((uint32_t)b[2] << 16u) | ((uint32_t)b[3] << 24u);",
    "}",
    "",
    s!"static inline uint32_t {p}_load_u32_be(const uint8_t *ptr) \{",
    "    uint8_t b[4];",
    "    memcpy(b, ptr, 4u);",
    "    return ((uint32_t)b[0] << 24u) | ((uint32_t)b[1] << 16u) | ((uint32_t)b[2] << 8u) | ((uint32_t)b[3]);",
    "}",
    "",
    s!"static inline uint64_t {p}_load_u64_le(const uint8_t *ptr) \{",
    "    uint8_t b[8];",
    "    memcpy(b, ptr, 8u);",
    "    return ((uint64_t)b[0]) | ((uint64_t)b[1] << 8u) | ((uint64_t)b[2] << 16u) | ((uint64_t)b[3] << 24u)",
    "         | ((uint64_t)b[4] << 32u) | ((uint64_t)b[5] << 40u) | ((uint64_t)b[6] << 48u) | ((uint64_t)b[7] << 56u);",
    "}",
    "",
    s!"static inline uint64_t {p}_load_u64_be(const uint8_t *ptr) \{",
    "    uint8_t b[8];",
    "    memcpy(b, ptr, 8u);",
    "    return ((uint64_t)b[0] << 56u) | ((uint64_t)b[1] << 48u) | ((uint64_t)b[2] << 40u) | ((uint64_t)b[3] << 32u)",
    "         | ((uint64_t)b[4] << 24u) | ((uint64_t)b[5] << 16u) | ((uint64_t)b[6] << 8u) | ((uint64_t)b[7]);",
    "}" ]

private def emitTargetSpecificSection (targetName : String) : List String :=
  if targetName == "zcrudp" then
    [ "#define RUDP_ZCV_DATAGRAM_HDR_BYTES (4u)",
      "#define RUDP_ZCV_RECORD_BYTES       (8u)",
      "#define RUDP_ZCV_NEXTGEN_CID_BYTES  (8u)",
      "#define RUDP_ZCV_VALID_FLAGS_MASK   (0xBFu)",
      "#define RUDP_ZCV_FLAG_RELIABLE      (0x01u)",
      "#define RUDP_ZCV_FLAG_ACK           (0x02u)",
      "#define RUDP_ZCV_FLAG_FEC_PARITY    (0x04u)",
      "#define RUDP_ZCV_FLAG_FWD_SEQ       (0x08u)",
      "#define RUDP_ZCV_FLAG_SREQ          (0x10u)",
      "#define RUDP_ZCV_FLAG_DREQ          (0x20u)",
      "#define RUDP_ZCV_FLAG_ACK_VEC       (0x80u)",
      "",
      "typedef struct {",
      "    uint16_t ack;",
      "    uint8_t ack_channel;",
      "    uint8_t count;",
      "} RudpZcvDatagramView;",
      "",
      "static inline RudpZcvStatus rudp_zcv_validate_record(const uint8_t *buf, size_t len, uint8_t max_channels) {",
      "    RudpZcvStatus st = rudp_zcv_check_record_hdr_schema(buf, len);",
      "    if (st != RUDP_ZCV_OK) return st;",
      "    uint8_t channel_id = rudp_zcv_load_u8(buf + 0u);",
      "    if (max_channels == 0u || channel_id >= max_channels) return RUDP_ZCV_ERR_BAD_FIELD;",
      "    uint8_t flags = rudp_zcv_load_u8(buf + 1u);",
      "    uint16_t seq_num = rudp_zcv_load_u16_be(buf + 2u);",
      "    bool is_ack = (flags & RUDP_ZCV_FLAG_ACK) != 0u;",
      "    bool is_rel = (flags & RUDP_ZCV_FLAG_RELIABLE) != 0u;",
      "    bool is_fec = (flags & RUDP_ZCV_FLAG_FEC_PARITY) != 0u;",
      "    bool is_fwd = (flags & RUDP_ZCV_FLAG_FWD_SEQ) != 0u;",
      "    bool is_ack_vec = (flags & RUDP_ZCV_FLAG_ACK_VEC) != 0u;",
      "    bool has_req = (flags & (RUDP_ZCV_FLAG_SREQ | RUDP_ZCV_FLAG_DREQ)) != 0u;",
      "    unsigned kind_count = (unsigned)is_ack + (unsigned)is_rel + (unsigned)is_fec + (unsigned)is_fwd;",
      "    if (is_ack) {",
      "        if (kind_count != 1u || has_req) return RUDP_ZCV_ERR_BAD_FIELD;",
      "    } else if (is_rel) {",
      "        if (kind_count != 1u || is_ack_vec) return RUDP_ZCV_ERR_BAD_FIELD;",
      "    } else if (is_fec) {",
      "        if (flags != RUDP_ZCV_FLAG_FEC_PARITY || (seq_num & 1u) != 0u) return RUDP_ZCV_ERR_BAD_FIELD;",
      "    } else if (is_fwd) {",
      "        if (flags != RUDP_ZCV_FLAG_FWD_SEQ) return RUDP_ZCV_ERR_BAD_FIELD;",
      "    } else {",
      "        if ((flags & (uint8_t)~RUDP_ZCV_FLAG_SREQ) != 0u) return RUDP_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    return RUDP_ZCV_OK;",
      "}",
      "",
      "static inline RudpZcvStatus rudp_zcv_validate_datagram_view(",
      "    const uint8_t *buf, size_t len, uint8_t max_channels, RudpZcvDatagramView *out_view) {",
      "    RudpZcvStatus st = rudp_zcv_check_datagram_hdr_schema(buf, len);",
      "    if (st != RUDP_ZCV_OK) return st;",
      "    uint8_t ack_channel = rudp_zcv_load_u8(buf + 2u);",
      "    if (max_channels == 0u || ack_channel >= max_channels) return RUDP_ZCV_ERR_BAD_FIELD;",
      "    uint8_t count = rudp_zcv_load_u8(buf + 3u);",
      "    for (uint8_t i = 0u; i < count; ++i) {",
      "        st = rudp_zcv_validate_record(buf + 4u + (size_t)i * 8u, 8u, max_channels);",
      "        if (st != RUDP_ZCV_OK) return st;",
      "    }",
      "    if (out_view != NULL) {",
      "        out_view->ack = rudp_zcv_load_u16_be(buf + 0u);",
      "        out_view->ack_channel = ack_channel;",
      "        out_view->count = count;",
      "    }",
      "    return RUDP_ZCV_OK;",
      "}",
      "",
      "static inline RudpZcvStatus rudp_zcv_validate_datagram(const uint8_t *buf, size_t len, uint8_t max_channels) {",
      "    return rudp_zcv_validate_datagram_view(buf, len, max_channels, NULL);",
      "}",
      "",
      "static inline RudpZcvStatus rudp_zcv_validate_nextgen_envelope(",
      "    const uint8_t *buf, size_t len, bool use_cid, uint64_t expected_cid,",
      "    bool use_crypto, size_t aead_overhead_bytes) {",
      "    if (buf == NULL) return RUDP_ZCV_ERR_NULL;",
      "    if (len > 0x7FFFFFFFu) return RUDP_ZCV_ERR_OVERFLOW;",
      "    size_t cid_len = use_cid ? RUDP_ZCV_NEXTGEN_CID_BYTES : 0u;",
      "    size_t overhead = use_crypto ? aead_overhead_bytes : 0u;",
      "    if (overhead > SIZE_MAX - cid_len - RUDP_ZCV_DATAGRAM_HDR_BYTES) return RUDP_ZCV_ERR_OVERFLOW;",
      "    size_t min_len = cid_len + RUDP_ZCV_DATAGRAM_HDR_BYTES + overhead;",
      "    if (len < min_len) return RUDP_ZCV_ERR_TRUNCATED;",
      "    if (use_cid) {",
      "        uint64_t pkt_cid = rudp_zcv_load_u64_le(buf);",
      "        if (pkt_cid != expected_cid) return RUDP_ZCV_ERR_BAD_MAGIC;",
      "    }",
      "    if (!use_crypto) {",
      "        return rudp_zcv_check_nextgen_min_schema(buf + cid_len, len - cid_len);",
      "    }",
      "    return RUDP_ZCV_OK;",
      "}" ]
  else if targetName == "zpsync" then
    [ "#define ZPSYNC_ZCV_STUN_HDR_BYTES       (20u)",
      "#define ZPSYNC_ZCV_STUN_BINDING_RESP    (0x0101u)",
      "#define ZPSYNC_ZCV_STUN_MAGIC_COOKIE    (0x2112A442u)",
      "#define ZPSYNC_ZCV_CRUISE_MAGIC         (0x5A56u)",
      "#define ZPSYNC_ZCV_CRUISE_HDR_BYTES     (12u)",
      "#define ZPSYNC_ZCV_CRUISE_MTU           (1180u)",
      "#define ZPSYNC_ZCV_CRUISE_MAX_FRAGS     (64u)",
      "#define ZPSYNC_ZCV_CRUISE_MAX_PARITY    (4u)",
      "#define ZPSYNC_ZCV_CRYPTO_OVERHEAD      (24u)",
      "#define ZPSYNC_ZCV_CRUISE_WIRE_MIN      (37u)",
      "#define ZPSYNC_ZCV_CRUISE_WIRE_MAX      (1216u)",
      "#define ZPSYNC_ZCV_HS_MAGIC             (0x5A504853u)",
      "#define ZPSYNC_ZCV_HS_PLAIN_BYTES       (56u)",
      "#define ZPSYNC_ZCV_HS_WIRE_BYTES        (84u)",
      "#define ZPSYNC_ZCV_SENTINEL_MAGIC       (0x5A50534Eu)",
      "#define ZPSYNC_ZCV_SENTINEL_ICMP_BYTES  (60u)",
      "#define ZPSYNC_ZCV_SENTINEL_PLAIN_BYTES (24u)",
      "#define ZPSYNC_ZCV_LAN_MAGIC            (0x5A504C4Eu)",
      "#define ZPSYNC_ZCV_LAN_PLAIN_BYTES      (24u)",
      "#define ZPSYNC_ZCV_LAN_WIRE_BYTES       (52u)",
      "#define ZPSYNC_ZCV_KRPC_MAX_DEPTH       (16u)",
      "#define ZPSYNC_ZCV_KRPC_MAX_BYTES       (1500u)",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_stun_binding_response(",
      "    const uint8_t *pkt, size_t pkt_len, const uint8_t expected_tx_id[12]) {",
      "    ZpsyncZcvStatus st = zpsync_zcv_check_stun_hdr_schema(pkt, pkt_len);",
      "    if (st != ZPSYNC_ZCV_OK) return st;",
      "    if (expected_tx_id != NULL && memcmp(pkt + 8u, expected_tx_id, 12u) != 0) {",
      "        return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    return ZPSYNC_ZCV_OK;",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_cruise_wire(const uint8_t *wire, size_t wire_len) {",
      "    if (wire == NULL) return ZPSYNC_ZCV_ERR_NULL;",
      "    if (wire_len < ZPSYNC_ZCV_CRUISE_WIRE_MIN) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "    if (wire_len > ZPSYNC_ZCV_CRUISE_WIRE_MAX) return ZPSYNC_ZCV_ERR_LENGTH_MISMATCH;",
      "    return ZPSYNC_ZCV_OK;",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_cruise_plain(const uint8_t *pt, size_t pt_len) {",
      "    ZpsyncZcvStatus st = zpsync_zcv_check_cruise_plain_hdr_schema(pt, pt_len);",
      "    if (st != ZPSYNC_ZCV_OK) return st;",
      "    uint8_t flags = zpsync_zcv_load_u8(pt + 2u);",
      "    uint8_t tail_lo = zpsync_zcv_load_u8(pt + 3u);",
      "    uint16_t frag_idx = zpsync_zcv_load_u16_be(pt + 8u);",
      "    uint16_t total_frags = zpsync_zcv_load_u16_be(pt + 10u);",
      "    if ((flags & 0x02u) != 0u) {",
      "        if (frag_idx < total_frags || (uint16_t)(frag_idx - total_frags) >= ZPSYNC_ZCV_CRUISE_MAX_PARITY) {",
      "            return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "        }",
      "    } else {",
      "        if (frag_idx >= total_frags) return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    if ((flags & 0x04u) != 0u) {",
      "        uint16_t hdr_tail = (uint16_t)((((uint16_t)(flags >> 4u) & 0x07u) << 8u) | (uint16_t)tail_lo);",
      "        if (hdr_tail == 0u || hdr_tail > ZPSYNC_ZCV_CRUISE_MTU) return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    return ZPSYNC_ZCV_OK;",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_hs_wire(const uint8_t *wire, size_t wire_len) {",
      "    return zpsync_zcv_check_hs_wire_hdr_schema(wire, wire_len);",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_hs_plain(const uint8_t *pt, size_t pt_len) {",
      "    return zpsync_zcv_check_hs_plain_hdr_schema(pt, pt_len);",
      "}",
      "",
      "static inline uint16_t zpsync_zcv_icmp_checksum(const uint8_t *data, size_t len) {",
      "    uint32_t sum = 0u;",
      "    size_t i = 0u;",
      "    while (i + 1u < len) {",
      "        uint16_t w = (uint16_t)(((uint16_t)data[i] << 8u) | (uint16_t)data[i + 1u]);",
      "        sum += (uint32_t)w;",
      "        i += 2u;",
      "    }",
      "    if (i < len) sum += (uint32_t)((uint16_t)data[i] << 8u);",
      "    while ((sum >> 16u) != 0u) sum = (sum & 0xFFFFu) + (sum >> 16u);",
      "    return (uint16_t)(~sum & 0xFFFFu);",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_sentinel_icmp(",
      "    const uint8_t *pkt, size_t pkt_len, size_t *out_icmp_off) {",
      "    if (pkt == NULL) return ZPSYNC_ZCV_ERR_NULL;",
      "    if (pkt_len < ZPSYNC_ZCV_SENTINEL_ICMP_BYTES) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "    size_t icmp_off = 0u;",
      "    uint8_t ver = (uint8_t)(pkt[0] >> 4u);",
      "    if (ver == 4u) {",
      "        if (pkt_len < 20u + ZPSYNC_ZCV_SENTINEL_ICMP_BYTES) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "        size_t ihl = (size_t)(pkt[0] & 0x0Fu) * 4u;",
      "        if (ihl < 20u) return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "        if (ihl + ZPSYNC_ZCV_SENTINEL_ICMP_BYTES > pkt_len) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "        if (pkt[9] != 1u) return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "        icmp_off = ihl;",
      "    } else if (ver != 0u) {",
      "        return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    const uint8_t *icmp = pkt + icmp_off;",
      "    if (icmp[0] != 8u && icmp[0] != 0u) return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "    if (zpsync_zcv_icmp_checksum(icmp, ZPSYNC_ZCV_SENTINEL_ICMP_BYTES) != 0u) {",
      "        return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    if (out_icmp_off != NULL) *out_icmp_off = icmp_off;",
      "    return ZPSYNC_ZCV_OK;",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_sentinel_plain(const uint8_t *pt, size_t pt_len) {",
      "    return zpsync_zcv_check_sentinel_plain_hdr_schema(pt, pt_len);",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_lan_wire(const uint8_t *wire, size_t wire_len) {",
      "    return zpsync_zcv_check_lan_wire_hdr_schema(wire, wire_len);",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_lan_plain(const uint8_t *pt, size_t pt_len) {",
      "    return zpsync_zcv_check_lan_plain_hdr_schema(pt, pt_len);",
      "}",
      "",
      "static inline ZpsyncZcvStatus zpsync_zcv_validate_krpc_bencode(const uint8_t *pkt, size_t pkt_len) {",
      "    ZpsyncZcvStatus st = zpsync_zcv_check_krpc_min_hdr_schema(pkt, pkt_len);",
      "    if (st != ZPSYNC_ZCV_OK) return st;",
      "    uint8_t stack_kind[ZPSYNC_ZCV_KRPC_MAX_DEPTH];",
      "    uint8_t stack_expect_key[ZPSYNC_ZCV_KRPC_MAX_DEPTH];",
      "    size_t depth = 1u;",
      "    stack_kind[0] = (uint8_t)'d';",
      "    stack_expect_key[0] = 1u;",
      "    size_t pos = 1u;",
      "    while (depth > 0u) {",
      "        if (pos >= pkt_len) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "        uint8_t c = pkt[pos];",
      "        if (c == (uint8_t)'e') {",
      "            if (stack_kind[depth - 1u] == (uint8_t)'d' && stack_expect_key[depth - 1u] == 0u) {",
      "                return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "            }",
      "            --depth;",
      "            ++pos;",
      "            if (depth > 0u && stack_kind[depth - 1u] == (uint8_t)'d') {",
      "                stack_expect_key[depth - 1u] = (uint8_t)(stack_expect_key[depth - 1u] ^ 1u);",
      "            }",
      "            continue;",
      "        }",
      "        bool need_key = (stack_kind[depth - 1u] == (uint8_t)'d' && stack_expect_key[depth - 1u] == 1u);",
      "        if (need_key && (c < (uint8_t)'0' || c > (uint8_t)'9')) {",
      "            return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "        }",
      "        if (c >= (uint8_t)'0' && c <= (uint8_t)'9') {",
      "            size_t slen = 0u;",
      "            while (pos < pkt_len && pkt[pos] >= (uint8_t)'0' && pkt[pos] <= (uint8_t)'9') {",
      "                size_t d = (size_t)(pkt[pos] - (uint8_t)'0');",
      "                if (slen > (SIZE_MAX - d) / 10u) return ZPSYNC_ZCV_ERR_OVERFLOW;",
      "                slen = slen * 10u + d;",
      "                if (slen > pkt_len) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "                ++pos;",
      "            }",
      "            if (pos >= pkt_len) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "            if (pkt[pos] != (uint8_t)':') return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "            ++pos;",
      "            if (slen > pkt_len - pos) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "            pos += slen;",
      "            if (stack_kind[depth - 1u] == (uint8_t)'d') {",
      "                stack_expect_key[depth - 1u] = (uint8_t)(stack_expect_key[depth - 1u] ^ 1u);",
      "            }",
      "        } else if (c == (uint8_t)'i') {",
      "            ++pos;",
      "            bool neg = false;",
      "            if (pos < pkt_len && pkt[pos] == (uint8_t)'-') { neg = true; ++pos; }",
      "            if (pos >= pkt_len) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "            if (pkt[pos] < (uint8_t)'0' || pkt[pos] > (uint8_t)'9') return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "            if (pkt[pos] == (uint8_t)'0' && pos + 1u < pkt_len && pkt[pos + 1u] != (uint8_t)'e') {",
      "                return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "            }",
      "            if (neg && pkt[pos] == (uint8_t)'0') return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "            uint64_t limit = neg ? ((uint64_t)INT64_MAX + 1ull) : (uint64_t)INT64_MAX;",
      "            uint64_t acc = 0ull;",
      "            while (pos < pkt_len && pkt[pos] >= (uint8_t)'0' && pkt[pos] <= (uint8_t)'9') {",
      "                uint64_t d = (uint64_t)(pkt[pos] - (uint8_t)'0');",
      "                if (acc > (limit - d) / 10ull) return ZPSYNC_ZCV_ERR_OVERFLOW;",
      "                acc = acc * 10ull + d;",
      "                ++pos;",
      "            }",
      "            if (pos >= pkt_len) return ZPSYNC_ZCV_ERR_TRUNCATED;",
      "            if (pkt[pos] != (uint8_t)'e') return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "            ++pos;",
      "            if (stack_kind[depth - 1u] == (uint8_t)'d') {",
      "                stack_expect_key[depth - 1u] = (uint8_t)(stack_expect_key[depth - 1u] ^ 1u);",
      "            }",
      "        } else if (c == (uint8_t)'d' || c == (uint8_t)'l') {",
      "            if (depth >= ZPSYNC_ZCV_KRPC_MAX_DEPTH) return ZPSYNC_ZCV_ERR_OVERFLOW;",
      "            stack_kind[depth] = c;",
      "            stack_expect_key[depth] = (c == (uint8_t)'d') ? 1u : 0u;",
      "            ++depth;",
      "            ++pos;",
      "        } else {",
      "            return ZPSYNC_ZCV_ERR_BAD_FIELD;",
      "        }",
      "    }",
      "    if (pos != pkt_len) return ZPSYNC_ZCV_ERR_LENGTH_MISMATCH;",
      "    return ZPSYNC_ZCV_OK;",
      "}" ]
  else if targetName == "zcvid" then
    [ "#define ZCVID_ZCV_PKT_MAGIC          (0x5456u)",
      "#define ZCVID_ZCV_PKT_HDR_BYTES      (12u)",
      "#define ZCVID_ZCV_ZCLH_MAGIC         (0x484C435Au)",
      "#define ZCVID_ZCV_ZCLS_MAGIC         (0x534C435Au)",
      "#define ZCVID_ZCV_ZCMV_MAGIC         (0x564D435Au)",
      "#define ZCVID_ZCV_ZCRB_MAGIC         (0x4252435Au)",
      "#define ZCVID_ZCV_LH_CODEC_COUNT     (8u)",
      "#define ZCVID_ZCV_LH_MT_MAX_THREADS  (24u)",
      "#define ZCVID_ZCV_MAX_QP             (51u)",
      "#define ZCVID_ZCV_PIM_MAX_MV_MODE    (2u)",
      "",
      "static inline ZcvidZcvStatus zcvid_zcv_validate_pkt(const uint8_t *pkt, size_t pkt_len, size_t plane_len) {",
      "    ZcvidZcvStatus st = zcvid_zcv_check_pkt_hdr_schema(pkt, pkt_len);",
      "    if (st != ZCVID_ZCV_OK) return st;",
      "    uint8_t pf = zcvid_zcv_load_u8(pkt + 2u);",
      "    uint8_t fmt = (uint8_t)(pf & 0x0Fu);",
      "    uint8_t ptype = (uint8_t)((pf >> 4u) & 0x0Fu);",
      "    uint8_t plane = zcvid_zcv_load_u8(pkt + 3u);",
      "    uint32_t start_block = zcvid_zcv_load_u32_le(pkt + 6u);",
      "    uint16_t num_tokens = zcvid_zcv_load_u16_le(pkt + 10u);",
      "    if (fmt > 2u || ptype > 10u) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    if ((fmt == 0u && plane != 0u) || (fmt == 1u && plane > 1u) || (fmt == 2u && plane > 2u)) {",
      "        return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    if (ptype == 0u || ptype == 2u || ptype == 3u) {",
      "        if (pkt_len < 12u + (size_t)num_tokens * 2u) return ZCVID_ZCV_ERR_TRUNCATED;",
      "    } else if (ptype == 1u) {",
      "        if (pkt_len < 12u + (size_t)num_tokens) return ZCVID_ZCV_ERR_TRUNCATED;",
      "    } else if (ptype == 7u) {",
      "        if (pkt_len < 13u) return ZCVID_ZCV_ERR_TRUNCATED;",
      "        uint8_t qstep = zcvid_zcv_load_u8(pkt + 12u);",
      "        if (qstep < 2u || qstep > 64u) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    if (plane_len > 0u) {",
      "        if (ptype == 1u || ptype == 6u || ptype == 7u) {",
      "            if ((size_t)start_block >= plane_len) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "        } else if (ptype == 3u) {",
      "            if ((size_t)start_block > plane_len || (size_t)num_tokens > plane_len - (size_t)start_block) {",
      "                return ZCVID_ZCV_ERR_BAD_FIELD;",
      "            }",
      "        } else if (ptype == 0u || ptype == 2u || ptype == 4u || ptype == 5u || ptype == 8u || ptype == 9u) {",
      "            size_t span = (ptype == 2u || ptype == 5u) ? 20u : 10u;",
      "            size_t total_blocks = (plane_len + span - 1u) / span;",
      "            if ((size_t)start_block > total_blocks) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "        } else {",
      "            if ((size_t)start_block > plane_len) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "        }",
      "    }",
      "    return ZCVID_ZCV_OK;",
      "}",
      "",
      "static inline ZcvidZcvStatus zcvid_zcv_validate_zclh(",
      "    const uint8_t *bs, size_t len, uint32_t expected_w, uint32_t expected_h) {",
      "    ZcvidZcvStatus st = zcvid_zcv_check_zclh_hdr_schema(bs, len);",
      "    if (st != ZCVID_ZCV_OK) return st;",
      "    if (len < 13u) return ZCVID_ZCV_ERR_TRUNCATED;",
      "    uint16_t bw = zcvid_zcv_load_u16_le(bs + 4u);",
      "    uint16_t bh = zcvid_zcv_load_u16_le(bs + 6u);",
      "    if (bw == 0u || bh == 0u) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    if ((expected_w != 0u && (uint32_t)bw != expected_w) || (expected_h != 0u && (uint32_t)bh != expected_h)) {",
      "        return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    return ZCVID_ZCV_OK;",
      "}",
      "",
      "static inline ZcvidZcvStatus zcvid_zcv_validate_zcls(",
      "    const uint8_t *bs, size_t len, uint32_t expected_w, uint32_t expected_h) {",
      "    if (bs == NULL) return ZCVID_ZCV_ERR_NULL;",
      "    if (len < 16u) return ZCVID_ZCV_ERR_TRUNCATED;",
      "    ZcvidZcvStatus st = zcvid_zcv_check_zcls_hdr_schema(bs, len);",
      "    if (st != ZCVID_ZCV_OK) return st;",
      "    uint16_t bw = zcvid_zcv_load_u16_le(bs + 4u);",
      "    uint16_t bh = zcvid_zcv_load_u16_le(bs + 6u);",
      "    if (bw == 0u || bh == 0u) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    if ((expected_w != 0u && (uint32_t)bw != expected_w) || (expected_h != 0u && (uint32_t)bh != expected_h)) {",
      "        return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    uint8_t nslices = zcvid_zcv_load_u8(bs + 11u);",
      "    if ((uint32_t)nslices > ((uint32_t)bh >> 3u)) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    size_t pos = 12u + (size_t)nslices * 4u;",
      "    for (uint32_t s = 0u; s < (uint32_t)nslices; ++s) {",
      "        uint32_t slen = zcvid_zcv_load_u32_le(bs + 12u + (size_t)s * 4u);",
      "        if (slen == 0u) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "        if ((size_t)slen > len - pos) return ZCVID_ZCV_ERR_TRUNCATED;",
      "        pos += (size_t)slen;",
      "    }",
      "    if (pos != len) return ZCVID_ZCV_ERR_LENGTH_MISMATCH;",
      "    return ZCVID_ZCV_OK;",
      "}",
      "",
      "static inline ZcvidZcvStatus zcvid_zcv_validate_zcmv(",
      "    const uint8_t *bs, size_t len, uint32_t expected_w, uint32_t expected_h) {",
      "    if (bs == NULL) return ZCVID_ZCV_ERR_NULL;",
      "    if (len < 30u) return ZCVID_ZCV_ERR_TRUNCATED;",
      "    ZcvidZcvStatus st = zcvid_zcv_check_zcmv_hdr_schema(bs, len);",
      "    if (st != ZCVID_ZCV_OK) return st;",
      "    uint16_t bw = zcvid_zcv_load_u16_le(bs + 4u);",
      "    uint16_t bh = zcvid_zcv_load_u16_le(bs + 6u);",
      "    if (bw == 0u || bh == 0u) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    if ((expected_w != 0u && (uint32_t)bw != expected_w) || (expected_h != 0u && (uint32_t)bh != expected_h)) {",
      "        return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    return ZCVID_ZCV_OK;",
      "}",
      "",
      "static inline ZcvidZcvStatus zcvid_zcv_validate_zcrb(",
      "    const uint8_t *bs, size_t len, uint32_t expected_w, uint32_t expected_h) {",
      "    ZcvidZcvStatus st = zcvid_zcv_check_zcrb_hdr_schema(bs, len);",
      "    if (st != ZCVID_ZCV_OK) return st;",
      "    if (len < 13u) return ZCVID_ZCV_ERR_TRUNCATED;",
      "    uint16_t bw = zcvid_zcv_load_u16_le(bs + 4u);",
      "    uint16_t bh = zcvid_zcv_load_u16_le(bs + 6u);",
      "    if (bw == 0u || bh == 0u) return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    if ((expected_w != 0u && (uint32_t)bw != expected_w) || (expected_h != 0u && (uint32_t)bh != expected_h)) {",
      "        return ZCVID_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    return ZCVID_ZCV_OK;",
      "}" ]
  else
    [ "#define ZC_PKT_ZCV_VIDEO_MAGIC          (0x5A56u)",
      "#define ZC_PKT_ZCV_VIDEO_HDR_BYTES      (16u)",
      "#define ZC_PKT_ZCV_FRAG_MTU             (1200u)",
      "#define ZC_PKT_ZCV_MAX_FRAGS            (16384u)",
      "#define ZC_PKT_ZCV_MAX_PARITY           (4u)",
      "#define ZC_PKT_ZCV_NACK_MAGIC           (0x4B4E435Au)",
      "#define ZC_PKT_ZCV_NACK_HDR_BYTES       (10u)",
      "#define ZC_PKT_ZCV_NACK_MAX_FRAGS       (512u)",
      "#define ZC_PKT_ZCV_INPUT_MAGIC          (0x3149435Au)",
      "#define ZC_PKT_ZCV_INPUT_PKT_BYTES      (20u)",
      "#define ZC_PKT_ZCV_GAMEPAD_MAGIC        (0x5047435Au)",
      "#define ZC_PKT_ZCV_GAMEPAD_PKT_BYTES    (24u)",
      "#define ZC_PKT_ZCV_AUDIO_OUT_MAGIC      (0x3041435Au)",
      "#define ZC_PKT_ZCV_AUDIO_MIC_MAGIC      (0x304D435Au)",
      "#define ZC_PKT_ZCV_AUDIO_HDR_BYTES      (16u)",
      "#define ZC_PKT_ZCV_CLIPBOARD_MAGIC      (0x4243435Au)",
      "#define ZC_PKT_ZCV_CLIPBOARD_HDR_BYTES  (10u)",
      "#define ZC_PKT_ZCV_CLIPBOARD_MAX_BYTES  (1024u)",
      "#define ZC_PKT_ZCV_RUMBLE_MAGIC         (0x4252435Au)",
      "#define ZC_PKT_ZCV_RUMBLE_PKT_BYTES     (8u)",
      "#define ZC_PKT_ZCV_CURSOR_MAGIC         (0x5243435Au)",
      "#define ZC_PKT_ZCV_CURSOR_HDR_BYTES     (24u)",
      "#define ZC_PKT_ZCV_CLIP_CHUNK_MAGIC     (0x3243435Au)",
      "#define ZC_PKT_ZCV_CLIP_CHUNK_HDR_BYTES (16u)",
      "#define ZC_PKT_ZCV_FILE_CHUNK_MAGIC     (0x5446435Au)",
      "#define ZC_PKT_ZCV_FILE_CHUNK_HDR_BYTES (16u)",
      "#define ZC_PKT_ZCV_EC_MAX_CHUNKS        (32u)",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_video_pkt(const uint8_t *pkt, size_t pkt_len) {",
      "    ZcPktZcvStatus st = zc_pkt_zcv_check_video_hdr_schema(pkt, pkt_len);",
      "    if (st != ZC_PKT_ZCV_OK) return st;",
      "    uint16_t tail_len = zc_pkt_zcv_load_u16_le(pkt + 2u);",
      "    uint16_t frag_idx = zc_pkt_zcv_load_u16_le(pkt + 8u);",
      "    uint16_t total_frags = zc_pkt_zcv_load_u16_le(pkt + 10u);",
      "    uint16_t payload_len = zc_pkt_zcv_load_u16_le(pkt + 12u);",
      "    uint8_t flags = zc_pkt_zcv_load_u8(pkt + 14u);",
      "    if ((flags & 0x02u) != 0u) {",
      "        if (frag_idx < total_frags || (uint16_t)(frag_idx - total_frags) >= ZC_PKT_ZCV_MAX_PARITY) {",
      "            return ZC_PKT_ZCV_ERR_BAD_FIELD;",
      "        }",
      "    } else {",
      "        if (frag_idx >= total_frags) return ZC_PKT_ZCV_ERR_BAD_FIELD;",
      "        uint16_t exp_plen = ((uint32_t)frag_idx + 1u == (uint32_t)total_frags) ? tail_len : (uint16_t)ZC_PKT_ZCV_FRAG_MTU;",
      "        if (payload_len != exp_plen) return ZC_PKT_ZCV_ERR_BAD_FIELD;",
      "    }",
      "    return ZC_PKT_ZCV_OK;",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_nack(const uint8_t *pkt, size_t pkt_len) {",
      "    return zc_pkt_zcv_check_nack_hdr_schema(pkt, pkt_len);",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_input(const uint8_t *pkt, size_t pkt_len) {",
      "    return zc_pkt_zcv_check_input_hdr_schema(pkt, pkt_len);",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_gamepad(const uint8_t *pkt, size_t pkt_len) {",
      "    return zc_pkt_zcv_check_gamepad_hdr_schema(pkt, pkt_len);",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_audio(const uint8_t *pkt, size_t pkt_len) {",
      "    ZcPktZcvStatus st = zc_pkt_zcv_check_audio_hdr_schema(pkt, pkt_len);",
      "    if (st != ZC_PKT_ZCV_OK) return st;",
      "    uint32_t magic = zc_pkt_zcv_load_u32_le(pkt + 0u);",
      "    if (magic != ZC_PKT_ZCV_AUDIO_OUT_MAGIC && magic != ZC_PKT_ZCV_AUDIO_MIC_MAGIC) {",
      "        return ZC_PKT_ZCV_ERR_BAD_MAGIC;",
      "    }",
      "    uint8_t channels = zc_pkt_zcv_load_u8(pkt + 12u);",
      "    uint16_t samples_per_ch = zc_pkt_zcv_load_u16_le(pkt + 14u);",
      "    size_t total_samples = (size_t)samples_per_ch * (size_t)channels;",
      "    size_t state_bytes = (size_t)channels * 4u;",
      "    size_t nibble_bytes = (total_samples + 1u) / 2u;",
      "    if (nibble_bytes > SIZE_MAX - 16u - state_bytes) return ZC_PKT_ZCV_ERR_OVERFLOW;",
      "    size_t need = 16u + state_bytes + nibble_bytes;",
      "    if (pkt_len < need) return ZC_PKT_ZCV_ERR_TRUNCATED;",
      "    return ZC_PKT_ZCV_OK;",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_clipboard(const uint8_t *pkt, size_t pkt_len) {",
      "    return zc_pkt_zcv_check_clipboard_hdr_schema(pkt, pkt_len);",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_rumble(const uint8_t *pkt, size_t pkt_len) {",
      "    return zc_pkt_zcv_check_rumble_hdr_schema(pkt, pkt_len);",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_cursor(const uint8_t *pkt, size_t pkt_len) {",
      "    return zc_pkt_zcv_check_cursor_hdr_schema(pkt, pkt_len);",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_clip_chunk(const uint8_t *pkt, size_t pkt_len) {",
      "    return zc_pkt_zcv_check_clip_chunk_hdr_schema(pkt, pkt_len);",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_file_chunk(const uint8_t *pkt, size_t pkt_len) {",
      "    return zc_pkt_zcv_check_file_chunk_hdr_schema(pkt, pkt_len);",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_live_ctrl(const uint8_t *pkt, size_t pkt_len) {",
      "    if (pkt == NULL) return ZC_PKT_ZCV_ERR_NULL;",
      "    if (pkt_len < 4u) return ZC_PKT_ZCV_ERR_TRUNCATED;",
      "    uint32_t tag = zc_pkt_zcv_load_u32_le(pkt);",
      "    switch (tag) {",
      "        case 0x4948435Au: /* ZCHI */",
      "            return (pkt_len >= 8u) ? ZC_PKT_ZCV_OK : ZC_PKT_ZCV_ERR_TRUNCATED;",
      "        case 0x4248435Au: /* ZCHB */",
      "            return (pkt_len == 4u) ? ZC_PKT_ZCV_OK : ZC_PKT_ZCV_ERR_LENGTH_MISMATCH;",
      "        case 0x5942435Au: /* ZCBY */",
      "        case 0x5953435Au: /* ZCSY */",
      "            return ZC_PKT_ZCV_OK;",
      "        case 0x4750435Au: /* ZCPG */",
      "        case 0x4E50435Au: /* ZCPN */",
      "        case 0x4341435Au: /* ZCAC */",
      "        case 0x4B50435Au: /* ZCPK */",
      "            return (pkt_len >= 12u) ? ZC_PKT_ZCV_OK : ZC_PKT_ZCV_ERR_TRUNCATED;",
      "        case 0x4F4D435Au: /* ZCMO */",
      "        case 0x4345435Au: /* ZCEC */",
      "        case 0x4D50435Au: /* ZCPM */",
      "            return (pkt_len >= 8u) ? ZC_PKT_ZCV_OK : ZC_PKT_ZCV_ERR_TRUNCATED;",
      "        default:",
      "            return ZC_PKT_ZCV_ERR_BAD_MAGIC;",
      "    }",
      "}",
      "",
      "static inline ZcPktZcvStatus zc_pkt_zcv_validate_ec_records_hdr(",
      "    const uint8_t *in, size_t in_len, uint32_t max_words, bool tq_v4) {",
      "    if (in == NULL) return ZC_PKT_ZCV_ERR_NULL;",
      "    if (in_len < 1u) return ZC_PKT_ZCV_ERR_TRUNCATED;",
      "    uint8_t b0 = zc_pkt_zcv_load_u8(in);",
      "    bool tq_zcrb = (b0 & 0x80u) != 0u;",
      "    uint32_t chunks = (uint32_t)(b0 & 0x7Fu);",
      "    if (tq_zcrb && !tq_v4) return ZC_PKT_ZCV_ERR_BAD_FIELD;",
      "    if (chunks < 1u || chunks > ZC_PKT_ZCV_EC_MAX_CHUNKS) return ZC_PKT_ZCV_ERR_BAD_FIELD;",
      "    size_t hdr_bytes = 1u + (size_t)chunks * 8u;",
      "    if (in_len < hdr_bytes) return ZC_PKT_ZCV_ERR_TRUNCATED;",
      "    size_t left = in_len - hdr_bytes;",
      "    uint32_t total_words = 0u;",
      "    for (uint32_t c = 0u; c < chunks; ++c) {",
      "        uint32_t words = zc_pkt_zcv_load_u32_le(in + 1u + (size_t)c * 8u);",
      "        uint32_t bytes = zc_pkt_zcv_load_u32_le(in + 5u + (size_t)c * 8u);",
      "        if ((words & 1u) != 0u) return ZC_PKT_ZCV_ERR_BAD_FIELD;",
      "        if (words > max_words - total_words) return ZC_PKT_ZCV_ERR_OVERFLOW;",
      "        if ((size_t)bytes > left) return ZC_PKT_ZCV_ERR_TRUNCATED;",
      "        left -= (size_t)bytes;",
      "        total_words += words;",
      "    }",
      "    return ZC_PKT_ZCV_OK;",
      "}" ]

/-- Deterministic Lean 4 -> C11 wire validator header emitter for a `WireTargetSchema`. -/
def emitWireTargetHeader (t : WireTargetSchema) : String :=
  let m := t.cMacroPrefix
  let tp := t.cTypePrefix
  let schemaFns := joinLines (t.packets.map (fun pkt => emitWirePacketSchemaFn t pkt ++ "\n"))
  joinLines (
    [ "/*",
      " * AUTO-GENERATED BY LEAN 4.36.0 — DO NOT EDIT MANUALLY",
      s!" * Target: {t.targetName} (WirePacketSchema certified C11 zero-copy validator)",
      " * Generator: lean4/ZcvidZeroCopyValidatorGen.lean (pure Lean 4.36.0 Core, zero axioms beyond standard core)",
      " *",
      " * Exact reproducibility command:",
      s!" *   lean.exe --run lean4/ZcvidZeroCopyValidatorGen.lean --target {t.targetName} --out <path>",
      " *",
      " * Machine-checked guarantees (proved in ZcvidZeroCopyValidatorGen):",
      " *   (a) wireSchemaWF_sound: every field offset lies within [0, hdrBytes) without size_t overflow",
      " *   (b) wireValidate_no_oob: acceptance implies pkt != NULL, pkt_len >= hdrBytes, all spans <= pkt_len",
      " *   (c) wireValidate_linear_steps: bounded O(N) single-pass validation with zero heap allocation",
      " */",
      "",
      s!"#ifndef {t.headerGuard}",
      s!"#define {t.headerGuard}",
      "",
      "#include <stdbool.h>",
      "#include <stddef.h>",
      "#include <stdint.h>",
      "#include <string.h>",
      "",
      "#ifdef __cplusplus",
      "extern \"C\" {",
      "#endif",
      "",
      "typedef enum {",
      s!"    {m}_OK = 0,",
      s!"    {m}_ERR_NULL = 1,",
      s!"    {m}_ERR_TRUNCATED = 2,",
      s!"    {m}_ERR_BAD_MAGIC = 3,",
      s!"    {m}_ERR_BAD_FIELD = 4,",
      s!"    {m}_ERR_LENGTH_MISMATCH = 5,",
      s!"    {m}_ERR_OVERFLOW = 6",
      s!"} {tp}Status;",
      "" ]
    ++ emitWireCommonHelpers t
    ++ [ "", schemaFns ]
    ++ emitTargetSpecificSection t.targetName
    ++ [ "",
         "#ifdef __cplusplus",
         "}",
         "#endif",
         "",
         s!"#endif /* {t.headerGuard} */",
         "" ]
  )

def lookupWireTarget (name : String) : Option WireTargetSchema :=
  if name == "zcrudp" then some zcrudpWireTarget
  else if name == "zpsync" then some zpsyncWireTarget
  else if name == "zcvid" then some zcvidWireTarget
  else if name == "zcstream" then some zcstreamWireTarget
  else none

#print axioms wireSchemaWF_sound
#print axioms wireTargetWF_sound
#print axioms readWirePrim_bounds
#print axioms tlvLoopSteps_bound
#print axioms wireValidate_no_oob
#print axioms wireValidate_linear_steps
#print axioms zcrudpWireTarget_wf
#print axioms zpsyncWireTarget_wf
#print axioms zcvidWireTarget_wf
#print axioms zcstreamWireTarget_wf

#print axioms u32ToI32_bounds
#print axioms monotonic_spans_strict_start_lt
#print axioms strict_rank_reachable_lt
#print axioms readU8_bounds
#print axioms readU32LE_bounds
#print axioms readI32LE_bounds
#print axioms variantTagsUnique_sound
#print axioms zcvidDagSchema_primary_tags_unique
#print axioms minStepBytes_pos

end ZcvidZeroCopyValidatorGen

-- ============================================================================
-- 14. CLI Entry Point for Reproducible C11 Header Emission
-- ============================================================================

private def normalizeLF (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c != '\r'))

def main (args : List String) : IO UInt32 := do
  let dagGenerated := ZcvidZeroCopyValidatorGen.emitC11Validator ZcvidZeroCopyValidatorGen.zcvidDagSchema
  match args with
  | ["--out", path] =>
    IO.FS.writeFile path (normalizeLF dagGenerated)
    return 0
  | ["--check", path] =>
    let existing ← IO.FS.readFile path
    if existing == normalizeLF dagGenerated then
      return 0
    else
      IO.eprintln s!"Mismatch between emitted header and {path}"
      return 1
  | [] =>
    IO.print (normalizeLF dagGenerated)
    return 0
  | ["--target", targetName, "--out", path] =>
    match ZcvidZeroCopyValidatorGen.lookupWireTarget targetName with
    | none =>
      IO.eprintln s!"Unknown target: {targetName}"
      return 2
    | some t =>
      IO.FS.writeFile path (normalizeLF (ZcvidZeroCopyValidatorGen.emitWireTargetHeader t))
      return 0
  | ["--target", targetName, "--check", path] =>
    match ZcvidZeroCopyValidatorGen.lookupWireTarget targetName with
    | none =>
      IO.eprintln s!"Unknown target: {targetName}"
      return 2
    | some t =>
      let existing ← IO.FS.readFile path
      let expected := normalizeLF (ZcvidZeroCopyValidatorGen.emitWireTargetHeader t)
      if existing == expected then
        return 0
      else
        IO.eprintln s!"Mismatch between emitted {targetName} header and {path}"
        return 1
  | ["--target", targetName] =>
    match ZcvidZeroCopyValidatorGen.lookupWireTarget targetName with
    | none =>
      IO.eprintln s!"Unknown target: {targetName}"
      return 2
    | some t =>
      IO.print (normalizeLF (ZcvidZeroCopyValidatorGen.emitWireTargetHeader t))
      return 0
  | _ =>
    IO.eprintln "Usage: lean --run ZcvidZeroCopyValidatorGen.lean [--target <zcrudp|zpsync|zcvid|zcstream>] [--out <path> | --check <path>]"
    return 2
