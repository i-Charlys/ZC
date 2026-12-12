/-!
# Brique 1 — LIFO Region Calculus + Quantitative Type Theory (QTT) + Destination-Passing Style (DPS)
# Machine-Checked Type Soundness, Non-Escape, Linearity & Packed-Tree Bijection
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formalizes the compile-time type system missing on top of heapless fixed-stack
structures (`#1/#2/#10`):
1. **QTT Multiplicity Semiring `{0, 1, ω}` (`Mult`):**
   - Full commutative semiring laws (`+`, `*`, `0`, `1`, distributivity).
   - Graded linear partial order `≤` where `0` and `1` are strictly incomparable
     (forbidding silent linear drop and linear duplication) while `ω` is freely
     weakened/contracted.
   - Exclusive linear context splitting (`ctxSplit_linear_exclusive`): a `1`-bound
     resource (such as a DPS write cursor) goes to strictly one branch of a split.
2. **Tofte–Talpin LIFO Region Stack & `#1/#2` Graph Outlives Discipline:**
   - Lexical region depths `ρ < d`, strict `letRegion` non-escape side condition
     `τ.wfIn d`, and `O(1)` LIFO pop preservation (`valWf_pop_of_wfIn`).
   - Internal relative-offset graph edge outlives discipline (`dstRegion ≤ srcRegion`):
     popping the top frame preserves 100% of edges in every surviving outer frame
     (`graph_lifo_pop_edge_preservation`).
3. **Gibbon-Style DPS Linear Write Cursors & Packed Binary Trees:**
   - Cursor splitting (`cursor_split_disjoint_and_conserves`): strictly disjoint
     non-aliasing sub-intervals conserving exact byte/word capacity.
   - Preorder pointerless tree serialization (`dpsWriteTree` / `dpsReadTree`):
     exact bounded advance (`dps_write_tree_exact_advance`), strict memory frame
     isolation (`dps_write_tree_frame_preservation`), complete overwrite
     independence (`dps_write_tree_overwrite_indep`), lossless roundtrip bijection
     (`dps_tree_roundtrip`), and zero-aliasing commutativity for disjoint cursors
     (`dps_write_disjoint_commute`).
4. **End-to-End Core Calculus (`RegionDpsLang`):**
   - Full typing judgement `HasType d Γ e τ` + structural big-step evaluator `eval`.
   - **End-to-End Type Soundness, QTT Erasure & Zero-Aliasing Frame Preservation (`type_soundness`)**:
     well-typed expressions never get `stuck`, genuinely erase `0`-multiplicity bindings
     at runtime (zero side effects / zero OOM from erased code), preserve exact LIFO
     stack depth and frame bounds (`used ≤ cap`), return non-escaping well-formed values
     (`ValWf S' v τ`), and preserve every memory word outside live writable cursor spans
     (`MemPreserved` + `sealed_slice_immutability` + `disjoint_cursor_noninterference`).
   - **Algorithmic vs. Declarative QTT Equivalence (`typecheckProg_iff_hasType`)**:
     machine-checked soundness and completeness of the leftover-context typechecker
     `typecheckProg` (mirrored in C11 `zc_rd_typecheck` and Python `typecheck`) against
     the declarative `HasType` judgement.
   - **9 Negative Anti-Escape / Anti-Aliasing / Anti-Overflow Proofs**: region escape
     (packed & cursor), linear duplication, linear drop, erased `0`-use, cursor write
     overflow, `ω`-promotion, `0`-let drop, and `0`-let swallow are all provably untypable.
   - **End-to-End Positive DPS Witness (`dpsCallerExample`) & Erasure Safety Witness**:
     inner `letRegion` scratch frame writes into caller's outer-frame cursor, pops in
     `O(1)`, seals to an `ω` shareable packed slice, and reads back `(42, 99)`, while
     erased `0`-bindings referencing already-consumed cursors cannot corrupt sealed slices.
-/

namespace ZcvidRegionDpsTypes

-- ============================================================================
-- SECTION 1: QTT Multiplicity Semiring {0, 1, ω}
-- ============================================================================

inductive Mult where
  | zero : Mult
  | one  : Mult
  | many : Mult
  deriving DecidableEq, Repr

def Mult.add : Mult → Mult → Mult
  | .zero, x     => x
  | x,     .zero => x
  | .one,  .one  => .many
  | .many, _     => .many
  | _,     .many => .many

def Mult.mul : Mult → Mult → Mult
  | .zero, _     => .zero
  | _,     .zero => .zero
  | .one,  x     => x
  | x,     .one  => x
  | .many, .many => .many

/-- Graded linear partial order: `0` and `1` are strictly incomparable
    (preventing silent drop or duplication of linear cursors), while `ω`
    dominates both `0` and `1`. -/
def Mult.le : Mult → Mult → Prop
  | .zero, .zero => True
  | .one,  .one  => True
  | .many, .many => True
  | .zero, .many => True
  | .one,  .many => True
  | _,     _     => False

/-- Whether a variable binding with multiplicity `π` may be unused (dropped). -/
def Mult.discardable : Mult → Prop
  | .zero => True
  | .one  => False
  | .many => True

theorem mult_add_comm (a b : Mult) : a.add b = b.add a := by
  cases a <;> cases b <;> rfl

theorem mult_add_assoc (a b c : Mult) : (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mult_zero_add (a : Mult) : Mult.zero.add a = a := by
  cases a <;> rfl

theorem mult_add_zero (a : Mult) : a.add Mult.zero = a := by
  cases a <;> rfl

theorem mult_mul_comm (a b : Mult) : a.mul b = b.mul a := by
  cases a <;> cases b <;> rfl

theorem mult_mul_assoc (a b c : Mult) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mult_one_mul (a : Mult) : Mult.one.mul a = a := by
  cases a <;> rfl

theorem mult_mul_one (a : Mult) : a.mul Mult.one = a := by
  cases a <;> rfl

theorem mult_zero_mul (a : Mult) : Mult.zero.mul a = Mult.zero := by
  cases a <;> rfl

theorem mult_mul_zero (a : Mult) : a.mul Mult.zero = Mult.zero := by
  cases a <;> rfl

theorem mult_left_distrib (a b c : Mult) :
    a.mul (b.add c) = (a.mul b).add (a.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mult_right_distrib (a b c : Mult) :
    (a.add b).mul c = (a.mul c).add (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mult_add_eq_zero (a b : Mult) :
    a.add b = .zero ↔ a = .zero ∧ b = .zero := by
  cases a <;> cases b <;> simp [Mult.add]

/-- Core algebraic law of exclusive linear ownership (zero aliasing). -/
theorem mult_add_eq_one (a b : Mult) :
    a.add b = .one ↔ (a = .one ∧ b = .zero) ∨ (a = .zero ∧ b = .one) := by
  cases a <;> cases b <;> simp [Mult.add]

theorem mult_mul_eq_one (a b : Mult) :
    a.mul b = .one ↔ a = .one ∧ b = .one := by
  cases a <;> cases b <;> simp [Mult.mul]

theorem mult_no_duplication : Mult.one.add Mult.one ≠ Mult.one := by
  decide

theorem mult_linear_incomparable :
    ¬ Mult.le Mult.zero Mult.one ∧ ¬ Mult.le Mult.one Mult.zero := by
  simp [Mult.le]

theorem mult_le_refl (a : Mult) : Mult.le a a := by
  cases a <;> trivial

theorem mult_le_trans {a b c : Mult} (hab : Mult.le a b) (hbc : Mult.le b c) :
    Mult.le a c := by
  cases a <;> cases b <;> cases c <;> simp_all [Mult.le]

theorem mult_le_antisymm {a b : Mult} (hab : Mult.le a b) (hba : Mult.le b a) :
    a = b := by
  cases a <;> cases b <;> simp_all [Mult.le]

theorem mult_add_mono {a₁ a₂ b₁ b₂ : Mult}
    (ha : Mult.le a₁ a₂) (hb : Mult.le b₁ b₂) :
    Mult.le (a₁.add b₁) (a₂.add b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [Mult.le, Mult.add]

theorem mult_mul_mono {a₁ a₂ b₁ b₂ : Mult}
    (ha : Mult.le a₁ a₂) (hb : Mult.le b₁ b₂) :
    Mult.le (a₁.mul b₁) (a₂.mul b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [Mult.le, Mult.mul]

-- ============================================================================
-- SECTION 2: Region-Annotated Types & QTT Context Algebra
-- ============================================================================

inductive Ty where
  | unit   : Ty
  | int    : Ty
  | cursor : (ρ : Nat) → (cap : Nat) → (written : Nat) → Ty
  | packed : (ρ : Nat) → (len : Nat) → Ty
  | pair   : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- Well-formedness at LIFO stack depth `d`: every region index `ρ` occurring
    anywhere in `τ` must satisfy `ρ < d`, and every cursor satisfies `written ≤ cap`. -/
def Ty.wfIn (d : Nat) : Ty → Prop
  | .unit             => True
  | .int              => True
  | .cursor ρ cap w   => ρ < d ∧ w ≤ cap
  | .packed ρ _       => ρ < d
  | .pair τ₁ τ₂       => τ₁.wfIn d ∧ τ₂.wfIn d

/-- Linear resource classifier: write cursors (and pairs containing them) are
    strictly linear (`isLinear = true`); scalars and sealed packed slices are
    unrestricted (`isLinear = false`). -/
def Ty.isLinear : Ty → Bool
  | .unit         => false
  | .int          => false
  | .cursor _ _ _ => true
  | .packed _ _   => false
  | .pair τ₁ τ₂   => τ₁.isLinear || τ₂.isLinear

/-- A multiplicity `π` is permitted for a bound value of type `τ` iff linear
    resources (`cursor`, or pairs containing a cursor) are ALWAYS bound with
    exact multiplicity `1` (neither promoted to `ω` nor silently dropped via `0`). -/
def MultAllowed (π : Mult) (τ : Ty) : Prop :=
  τ.isLinear = true → π = .one

/-- Call-by-value usage scaling for `let`-bindings: evaluating `e₁` once to bind
    a runtime variable (`1` or `ω`) consumes `Γ₁` once (`1`), whereas an erased
    (`0`) binding scales `Γ₁` by `0` so it cannot silently swallow linear
    resources from the enclosing context. -/
def cbvScale : Mult → Mult
  | .zero => .zero
  | .one  => .one
  | .many => .one

theorem ty_wfIn_mono {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    ∀ {τ : Ty}, τ.wfIn d₁ → τ.wfIn d₂
  | .unit,           _        => trivial
  | .int,            _        => trivial
  | .cursor _ _ _,   ⟨hρ, hw⟩ => ⟨Nat.lt_of_lt_of_le hρ hd, hw⟩
  | .packed _ _,     hρ       => Nat.lt_of_lt_of_le hρ hd
  | .pair _ _,       ⟨h₁, h₂⟩ => ⟨ty_wfIn_mono hd h₁, ty_wfIn_mono hd h₂⟩

theorem escape_cursor_not_wf (d cap w : Nat) :
    ¬ (Ty.cursor d cap w).wfIn d := by
  intro h
  exact Nat.lt_irrefl d h.1

theorem escape_packed_not_wf (d len : Nat) :
    ¬ (Ty.packed d len).wfIn d := by
  intro h
  exact Nat.lt_irrefl d h

theorem escape_pair_right_not_wf (d len : Nat) (τ : Ty) :
    ¬ (Ty.pair τ (Ty.packed d len)).wfIn d := by
  intro h
  exact Nat.lt_irrefl d h.2

/-- Quantitative typing context: De Bruijn list of `(multiplicity, type)`. -/
abbrev Ctx := List (Mult × Ty)

def ctxZero (Γ : Ctx) : Ctx :=
  Γ.map (fun p => (.zero, p.2))

def ctxScale (π : Mult) (Γ : Ctx) : Ctx :=
  Γ.map (fun p => (π.mul p.1, p.2))

def CtxDiscardable (Γ : Ctx) : Prop :=
  ∀ p ∈ Γ, p.1.discardable

/-- Linear/QTT context splitting `Γ = Γ₁ + Γ₂` (pointwise multiplicity addition). -/
inductive CtxSplit : Ctx → Ctx → Ctx → Prop where
  | nil : CtxSplit [] [] []
  | cons {π π₁ π₂ : Mult} {τ : Ty} {Γ Γ₁ Γ₂ : Ctx} :
      π = π₁.add π₂ →
      CtxSplit Γ Γ₁ Γ₂ →
      CtxSplit ((π, τ) :: Γ) ((π₁, τ) :: Γ₁) ((π₂, τ) :: Γ₂)

/-- Single-variable consumption: variable `idx` has non-zero multiplicity
    (`1` or `ω`), and every other binding in `Γ` is discardable (`0` or `ω`). -/
inductive CtxUseVar : Ctx → Nat → Ty → Prop where
  | here {π : Mult} {τ : Ty} {Γ : Ctx} :
      (π = .one ∨ π = .many) →
      CtxDiscardable Γ →
      CtxUseVar ((π, τ) :: Γ) 0 τ
  | there {π : Mult} {τ₀ τ : Ty} {Γ : Ctx} {idx : Nat} :
      π.discardable →
      CtxUseVar Γ idx τ →
      CtxUseVar ((π, τ₀) :: Γ) (idx + 1) τ

theorem ctxSplit_comm {Γ Γ₁ Γ₂ : Ctx} (h : CtxSplit Γ Γ₁ Γ₂) :
    CtxSplit Γ Γ₂ Γ₁ := by
  induction h with
  | nil => exact .nil
  | cons hadd _ ih =>
    rw [mult_add_comm] at hadd
    exact .cons hadd ih

theorem ctxSplit_zero_left (Γ : Ctx) : CtxSplit Γ (ctxZero Γ) Γ := by
  induction Γ with
  | nil => exact .nil
  | cons p tl ih =>
    cases p with
    | mk π τ =>
      exact .cons (mult_zero_add π).symm ih

theorem ctxSplit_zero_right (Γ : Ctx) : CtxSplit Γ Γ (ctxZero Γ) := by
  exact ctxSplit_comm (ctxSplit_zero_left Γ)

theorem ctxSplit_length {Γ Γ₁ Γ₂ : Ctx} (h : CtxSplit Γ Γ₁ Γ₂) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem ctxSplit_scale_distrib (π : Mult) {Γ Γ₁ Γ₂ : Ctx} (h : CtxSplit Γ Γ₁ Γ₂) :
    CtxSplit (ctxScale π Γ) (ctxScale π Γ₁) (ctxScale π Γ₂) := by
  induction h with
  | nil => exact .nil
  | cons hadd _ ih =>
    refine .cons ?_ ih
    rw [hadd, mult_left_distrib]

/-- Exclusive linear ownership across context splits: if variable `i` has
    multiplicity `1` in `Γ`, then strictly one side of `CtxSplit Γ Γ₁ Γ₂`
    receives `(1, τ)` and the other receives `(0, τ)`. -/
theorem ctxSplit_linear_exclusive {Γ Γ₁ Γ₂ : Ctx} (h : CtxSplit Γ Γ₁ Γ₂) :
    ∀ {i : Nat} {τ : Ty},
      Γ[i]? = some (.one, τ) →
      (Γ₁[i]? = some (.one, τ) ∧ Γ₂[i]? = some (.zero, τ)) ∨
      (Γ₁[i]? = some (.zero, τ) ∧ Γ₂[i]? = some (.one, τ)) := by
  induction h with
  | nil =>
    intro i τ hget
    simp at hget
  | cons hadd _ ih =>
    intro i τ hget
    cases i with
    | zero =>
      simp at hget
      rcases hget with ⟨rfl, rfl⟩
      have hsplit := (mult_add_eq_one _ _).mp hadd.symm
      rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hget ⊢
      exact ih hget

-- ============================================================================
-- SECTION 3: LIFO Region Stack & `#1/#2` Relative-Offset Graph Outlives Safety
-- ============================================================================

structure Frame where
  cap  : Nat
  used : Nat
  mem  : Nat → Int

def Frame.empty (cap : Nat) : Frame :=
  { cap := cap, used := 0, mem := fun _ => 0 }

def Frame.wf (f : Frame) : Prop :=
  f.used ≤ f.cap

abbrev RegionStack := List Frame

def StackWf (S : RegionStack) : Prop :=
  ∀ f ∈ S, f.wf

/-- Monotonic stack extension (same LIFO depth, same capacities, non-decreasing
    bump pointers `used`). -/
def StackExtends (S S' : RegionStack) : Prop :=
  S.length = S'.length ∧
  ∀ (ρ : Nat) (f : Frame), S[ρ]? = some f →
    ∃ f', S'[ρ]? = some f' ∧ f'.cap = f.cap ∧ f.used ≤ f'.used

theorem stackExtends_refl (S : RegionStack) : StackExtends S S := by
  refine ⟨rfl, ?_⟩
  intro ρ f hf
  exact ⟨f, hf, rfl, Nat.le_refl _⟩

theorem stackExtends_trans {S₁ S₂ S₃ : RegionStack}
    (h12 : StackExtends S₁ S₂) (h23 : StackExtends S₂ S₃) :
    StackExtends S₁ S₃ := by
  refine ⟨h12.1.trans h23.1, ?_⟩
  intro ρ f hf
  rcases h12.2 ρ f hf with ⟨f₂, hf₂, hcap12, hused12⟩
  rcases h23.2 ρ f₂ hf₂ with ⟨f₃, hf₃, hcap23, hused23⟩
  exact ⟨f₃, hf₃, hcap23.trans hcap12, Nat.le_trans hused12 hused23⟩

private theorem getElem?_append_left_of_lt {α : Type} (l r : List α) {i : Nat}
    (hi : i < l.length) :
    (l ++ r)[i]? = l[i]? :=
  List.getElem?_append_left hi

/-- Relative-offset graph edge across LIFO regions (models `#1/#2` `ZcVmRef`
    and `ZcPackHandle` edges stored inside nested stack frames). -/
structure RegionEdge where
  srcRegion : Nat
  srcOff    : Nat
  dstRegion : Nat
  dstOff    : Nat
  deriving DecidableEq, Repr

/-- Outlives invariant for heapless packed graph edges: an edge stored in frame
    `srcRegion` may ONLY target a node in the same frame or an enclosing older
    frame (`dstRegion ≤ srcRegion`), with both offsets strictly within `used`. -/
def RegionEdge.outlivesWf (S : RegionStack) (e : RegionEdge) : Prop :=
  e.srcRegion < S.length ∧
  e.dstRegion ≤ e.srcRegion ∧
  (∃ fs, S[e.srcRegion]? = some fs ∧ e.srcOff < fs.used) ∧
  (∃ fd, S[e.dstRegion]? = some fd ∧ e.dstOff < fd.used)

/-- **Graph LIFO Pop Preservation (`#1/#2` Bridge):**
    Popping the top stack frame `top` in `O(1)` preserves validity of EVERY
    outlives-well-formed edge stored in ANY surviving outer frame `srcRegion < S.length`. -/
theorem graph_lifo_pop_edge_preservation (S : RegionStack) (top : Frame)
    (e : RegionEdge)
    (hwf : e.outlivesWf (S ++ [top]))
    (hsurv : e.srcRegion < S.length) :
    e.outlivesWf S := by
  rcases hwf with ⟨_, hout, ⟨fs, hfs, hso⟩, ⟨fd, hfd, hdo⟩⟩
  have hdst_lt : e.dstRegion < S.length := Nat.lt_of_le_of_lt hout hsurv
  rw [getElem?_append_left_of_lt S [top] hsurv] at hfs
  rw [getElem?_append_left_of_lt S [top] hdst_lt] at hfd
  exact ⟨hsurv, hout, ⟨fs, hfs, hso⟩, ⟨fd, hfd, hdo⟩⟩

/-- Attempting to store an edge from an enclosing frame `srcRegion < d` into a
    younger inner frame `dstRegion = d` violates the outlives discipline. -/
theorem graph_escape_edge_rejected (d : Nat) (e : RegionEdge)
    (hsrc : e.srcRegion < d) (hdst : e.dstRegion = d) :
    ¬ (e.dstRegion ≤ e.srcRegion) := by
  omega

-- ============================================================================
-- SECTION 4: Gibbon-Style DPS Cursors & Packed Binary Trees (Zero Aliasing)
-- ============================================================================

structure CursorCap where
  region : Nat
  start  : Nat
  cur    : Nat
  lim    : Nat
  deriving DecidableEq, Repr

def CursorCap.wf (frameCap : Nat) (c : CursorCap) : Prop :=
  c.start ≤ c.cur ∧ c.cur ≤ c.lim ∧ c.lim ≤ frameCap

/-- Strict interval disjointness (aliasing impossibility) between two cursors. -/
def CursorCap.disjoint (c₁ c₂ : CursorCap) : Prop :=
  c₁.region ≠ c₂.region ∨ c₁.lim ≤ c₂.start ∨ c₂.lim ≤ c₁.start

/-- Linear cursor splitting: consumes remaining slice `[c.cur, c.lim)` and
    partitions it into `[c.cur, c.cur + k)` and `[c.cur + k, c.lim)`. -/
def CursorCap.split (c : CursorCap) (k : Nat) : CursorCap × CursorCap :=
  ( { region := c.region, start := c.cur, cur := c.cur, lim := c.cur + k },
    { region := c.region, start := c.cur + k, cur := c.cur + k, lim := c.lim } )

/-- Splitting a bounded linear cursor yields two well-formed, strictly disjoint
    sub-cursors whose capacities sum identically to the remaining capacity. -/
theorem cursor_split_disjoint_and_conserves (frameCap k : Nat) (c : CursorCap)
    (hwf : c.wf frameCap) (hk : c.cur + k ≤ c.lim) :
    let p := c.split k
    p.1.wf frameCap ∧
    p.2.wf frameCap ∧
    p.1.disjoint p.2 ∧
    p.1.lim = p.2.start ∧
    (p.1.lim - p.1.start) + (p.2.lim - p.2.start) = c.lim - c.cur := by
  rcases hwf with ⟨_h1, _h2, h3⟩
  dsimp only [CursorCap.split, CursorCap.wf, CursorCap.disjoint]
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, h3⟩, ?_, rfl, by omega⟩
  exact Or.inr (Or.inl (Nat.le_refl _))

/-- Pointwise single-word memory update. -/
def memWrite (m : Nat → Int) (addr : Nat) (val : Int) : Nat → Int :=
  fun a => if a = addr then val else m a

/-- Arbitrary binary tree with `Int` payloads (packed pointerlessly in preorder). -/
inductive BinTree where
  | leaf (v : Int) : BinTree
  | node (v : Int) (l r : BinTree) : BinTree
  deriving DecidableEq, Repr

/-- Exact serialized word length of a packed Gibbon-style binary tree:
    each `leaf` uses 2 words `(tag=0, v)`, each `node` uses 2 words `(tag=1, v)`
    followed immediately by contiguous packed `l` then packed `r`. -/
def BinTree.packedWords : BinTree → Nat
  | .leaf _     => 2
  | .node _ l r => 2 + l.packedWords + r.packedWords

theorem binTree_packedWords_pos (t : BinTree) : 2 ≤ t.packedWords := by
  cases t <;> simp [BinTree.packedWords] <;> omega

/-- Destination-Passing Style preorder writer: writes `t` directly into caller's
    linear buffer `m` starting at `pos`, returning `(updated_mem, next_pos)`. -/
def dpsWriteTree (m : Nat → Int) (pos : Nat) : BinTree → (Nat → Int) × Nat
  | .leaf v =>
      (memWrite (memWrite m pos 0) (pos + 1) v, pos + 2)
  | .node v l r =>
      let m1 := memWrite (memWrite m pos 1) (pos + 1) v
      let resL := dpsWriteTree m1 (pos + 2) l
      dpsWriteTree resL.1 resL.2 r

/-- Pointerless packed binary tree reader (fuel bounded by serialized length). -/
def dpsReadTree : Nat → (Nat → Int) → Nat → Option (BinTree × Nat)
  | 0, _, _ => none
  | fuel + 1, m, pos =>
      if m pos = 0 then
        some (.leaf (m (pos + 1)), pos + 2)
      else if m pos = 1 then
        match dpsReadTree fuel m (pos + 2) with
        | none => none
        | some (l, posL) =>
            match dpsReadTree fuel m posL with
            | none => none
            | some (r, posR) => some (.node (m (pos + 1)) l r, posR)
      else
        none

/-- Exact bounded cursor advance: writing `t` advances `pos` by exactly
    `t.packedWords` (so `pos + t.packedWords ≤ lim` guarantees zero overflow). -/
theorem dps_write_tree_exact_advance (t : BinTree) :
    ∀ (m : Nat → Int) (pos : Nat),
      (dpsWriteTree m pos t).2 = pos + t.packedWords := by
  induction t with
  | leaf v =>
    intro m pos
    rfl
  | node v l r ihl ihr =>
    intro m pos
    simp only [dpsWriteTree, BinTree.packedWords]
    rw [ihr, ihl]
    omega

/-- Strict memory frame isolation: `dpsWriteTree m pos t` leaves EVERY address
    outside `[pos, pos + t.packedWords)` completely untouched. -/
theorem dps_write_tree_frame_preservation (t : BinTree) :
    ∀ (m : Nat → Int) (pos a : Nat),
      (a < pos ∨ pos + t.packedWords ≤ a) →
      (dpsWriteTree m pos t).1 a = m a := by
  induction t with
  | leaf v =>
    intro m pos a hout
    simp only [dpsWriteTree, memWrite, BinTree.packedWords] at hout ⊢
    have h1 : a ≠ pos + 1 := by omega
    have h0 : a ≠ pos := by omega
    simp [h1, h0]
  | node v l r ihl ihr =>
    intro m pos a hout
    simp only [dpsWriteTree, BinTree.packedWords] at hout ⊢
    have hl_adv : (dpsWriteTree (memWrite (memWrite m pos 1) (pos + 1) v) (pos + 2) l).2 =
        pos + 2 + l.packedWords :=
      dps_write_tree_exact_advance l _ _
    have houtR : a < (dpsWriteTree (memWrite (memWrite m pos 1) (pos + 1) v) (pos + 2) l).2 ∨
        (dpsWriteTree (memWrite (memWrite m pos 1) (pos + 1) v) (pos + 2) l).2 + r.packedWords ≤ a := by
      rw [hl_adv]
      omega
    rw [ihr _ _ a houtR]
    have houtL : a < pos + 2 ∨ pos + 2 + l.packedWords ≤ a := by omega
    rw [ihl _ _ a houtL]
    simp only [memWrite]
    have h1 : a ≠ pos + 1 := by omega
    have h0 : a ≠ pos := by omega
    simp [h1, h0]

/-- Complete overwrite independence: inside `[pos, pos + t.packedWords)`, the
    bytes written by `dpsWriteTree` depend ONLY on `t` and `pos`, never on prior
    dirty buffer contents. -/
theorem dps_write_tree_overwrite_indep (t : BinTree) :
    ∀ (m₁ m₂ : Nat → Int) (pos a : Nat),
      pos ≤ a → a < pos + t.packedWords →
      (dpsWriteTree m₁ pos t).1 a = (dpsWriteTree m₂ pos t).1 a := by
  induction t with
  | leaf v =>
    intro m₁ m₂ pos a hlo hhi
    simp only [dpsWriteTree, memWrite, BinTree.packedWords] at hhi ⊢
    by_cases h1 : a = pos + 1
    · simp [h1]
    · have h0 : a = pos := by omega
      simp [h0]
  | node v l r ihl ihr =>
    intro m₁ m₂ pos a hlo hhi
    simp only [dpsWriteTree, BinTree.packedWords] at hhi ⊢
    let b₁ := memWrite (memWrite m₁ pos 1) (pos + 1) v
    let b₂ := memWrite (memWrite m₂ pos 1) (pos + 1) v
    let resL₁ := dpsWriteTree b₁ (pos + 2) l
    let resL₂ := dpsWriteTree b₂ (pos + 2) l
    have hp₁ : resL₁.2 = pos + 2 + l.packedWords := dps_write_tree_exact_advance l b₁ (pos + 2)
    have hp₂ : resL₂.2 = pos + 2 + l.packedWords := dps_write_tree_exact_advance l b₂ (pos + 2)
    change (dpsWriteTree resL₁.1 resL₁.2 r).1 a = (dpsWriteTree resL₂.1 resL₂.2 r).1 a
    by_cases haR : pos + 2 + l.packedWords ≤ a
    · rw [hp₁, hp₂]
      exact ihr resL₁.1 resL₂.1 (pos + 2 + l.packedWords) a haR (by omega)
    · have ha_lt_r₁ : a < resL₁.2 := by omega
      have ha_lt_r₂ : a < resL₂.2 := by omega
      rw [dps_write_tree_frame_preservation r resL₁.1 resL₁.2 a (Or.inl ha_lt_r₁)]
      rw [dps_write_tree_frame_preservation r resL₂.1 resL₂.2 a (Or.inl ha_lt_r₂)]
      by_cases haL : pos + 2 ≤ a
      · exact ihl b₁ b₂ (pos + 2) a haL (by omega)
      · rw [dps_write_tree_frame_preservation l b₁ (pos + 2) a (Or.inl (by omega))]
        rw [dps_write_tree_frame_preservation l b₂ (pos + 2) a (Or.inl (by omega))]
        simp only [b₁, b₂, memWrite]
        by_cases h1 : a = pos + 1
        · simp [h1]
        · have h0 : a = pos := by omega
          simp [h0]

/-- Strengthened roundtrip: any memory `m'` agreeing with `(dpsWriteTree m pos t).1`
    on `[pos, pos + t.packedWords)` decodes cleanly back to `some (t, pos + t.packedWords)`. -/
theorem dps_tree_read_after_write_ext (t : BinTree) :
    ∀ (fuel : Nat) (m m' : Nat → Int) (pos : Nat),
      t.packedWords ≤ fuel →
      (∀ a, pos ≤ a → a < pos + t.packedWords → m' a = (dpsWriteTree m pos t).1 a) →
      dpsReadTree fuel m' pos = some (t, pos + t.packedWords) := by
  induction t with
  | leaf v =>
    intro fuel m m' pos hfuel hagree
    cases fuel with
    | zero =>
      simp [BinTree.packedWords] at hfuel
    | succ f =>
      simp only [BinTree.packedWords] at hagree ⊢
      have hm0 : m' pos = 0 := by
        have h := hagree pos (Nat.le_refl _) (by omega)
        simp only [dpsWriteTree, memWrite] at h
        simp at h
        exact h
      have hm1 : m' (pos + 1) = v := by
        have h := hagree (pos + 1) (by omega) (by omega)
        simp [dpsWriteTree, memWrite] at h
        exact h
      simp [dpsReadTree, hm0, hm1]
  | node v l r ihl ihr =>
    intro fuel m m' pos hfuel hagree
    cases fuel with
    | zero =>
      simp [BinTree.packedWords] at hfuel
    | succ f =>
      simp only [BinTree.packedWords] at hfuel hagree ⊢
      have hfl : l.packedWords ≤ f := by
        have hr := binTree_packedWords_pos r; omega
      have hfr : r.packedWords ≤ f := by
        have hl := binTree_packedWords_pos l; omega
      let m1 := memWrite (memWrite m pos 1) (pos + 1) v
      let resL := dpsWriteTree m1 (pos + 2) l
      let resR := dpsWriteTree resL.1 resL.2 r
      have hposL : resL.2 = pos + 2 + l.packedWords :=
        dps_write_tree_exact_advance l m1 (pos + 2)
      have htag : m' pos = 1 := by
        have h0 := hagree pos (Nat.le_refl _) (by omega)
        simp only [dpsWriteTree] at h0
        change m' pos = resR.1 pos at h0
        have h1 : resR.1 pos = resL.1 pos :=
          dps_write_tree_frame_preservation r resL.1 resL.2 pos (Or.inl (by omega))
        have h2 : resL.1 pos = m1 pos :=
          dps_write_tree_frame_preservation l m1 (pos + 2) pos (Or.inl (by omega))
        rw [h0, h1, h2]
        simp [m1, memWrite]
      have hval : m' (pos + 1) = v := by
        have h0 := hagree (pos + 1) (by omega) (by omega)
        simp only [dpsWriteTree] at h0
        change m' (pos + 1) = resR.1 (pos + 1) at h0
        have h1 : resR.1 (pos + 1) = resL.1 (pos + 1) :=
          dps_write_tree_frame_preservation r resL.1 resL.2 (pos + 1) (Or.inl (by omega))
        have h2 : resL.1 (pos + 1) = m1 (pos + 1) :=
          dps_write_tree_frame_preservation l m1 (pos + 2) (pos + 1) (Or.inl (by omega))
        rw [h0, h1, h2]
        simp [m1, memWrite]
      have hreadL : dpsReadTree f m' (pos + 2) = some (l, pos + 2 + l.packedWords) := by
        apply ihl f m1 m' (pos + 2) hfl
        intro a hlo hhi
        have h0 := hagree a (by omega) (by omega)
        simp only [dpsWriteTree] at h0
        change m' a = resR.1 a at h0
        have h1 : resR.1 a = resL.1 a :=
          dps_write_tree_frame_preservation r resL.1 resL.2 a (Or.inl (by omega))
        rw [h0, h1]
      have hreadR : dpsReadTree f m' (pos + 2 + l.packedWords) =
          some (r, pos + 2 + l.packedWords + r.packedWords) := by
        have hres : dpsReadTree f m' resL.2 = some (r, resL.2 + r.packedWords) := by
          apply ihr f resL.1 m' resL.2 hfr
          intro a hlo hhi
          have h0 := hagree a (by omega) (by omega)
          exact h0
        rw [hposL] at hres
        exact hres
      simp only [dpsReadTree, htag, hval, hreadL, hreadR]
      have h1ne0 : (1 : Int) ≠ 0 := by decide
      simp [h1ne0, Nat.add_assoc]

/-- **Lossless Packed Tree Roundtrip (`dps_tree_roundtrip`):**
    Writing any binary tree `t` via DPS into an arbitrary memory `m` at `pos`
    and reading it back recovers `some (t, pos + t.packedWords)` bit-for-bit. -/
theorem dps_tree_roundtrip (t : BinTree) (fuel : Nat) (m : Nat → Int) (pos : Nat)
    (hfuel : t.packedWords ≤ fuel) :
    dpsReadTree fuel (dpsWriteTree m pos t).1 pos = some (t, pos + t.packedWords) :=
  dps_tree_read_after_write_ext t fuel m (dpsWriteTree m pos t).1 pos hfuel (fun _ _ _ => rfl)

/-- **Zero-Aliasing Commutativity (`dps_write_disjoint_commute`):**
    Writing two trees `t₁, t₂` into disjoint cursors `[p₁, p₁ + |t₁|)` and
    `[p₂, p₂ + |t₂|)` produces identical memory in either order, and reading
    back `t₁` after writing `t₂` still yields `t₁` bit-for-bit. -/
theorem dps_write_disjoint_commute (m : Nat → Int) (t₁ t₂ : BinTree) (p₁ p₂ fuel : Nat)
    (hdisj : p₁ + t₁.packedWords ≤ p₂ ∨ p₂ + t₂.packedWords ≤ p₁)
    (hfuel : t₁.packedWords ≤ fuel) :
    (∀ a,
      (dpsWriteTree (dpsWriteTree m p₁ t₁).1 p₂ t₂).1 a =
      (dpsWriteTree (dpsWriteTree m p₂ t₂).1 p₁ t₁).1 a) ∧
    dpsReadTree fuel (dpsWriteTree (dpsWriteTree m p₁ t₁).1 p₂ t₂).1 p₁ =
      some (t₁, p₁ + t₁.packedWords) := by
  constructor
  · intro a
    by_cases h1 : p₁ ≤ a ∧ a < p₁ + t₁.packedWords
    · have hout2 : a < p₂ ∨ p₂ + t₂.packedWords ≤ a := by omega
      rw [dps_write_tree_frame_preservation t₂ _ p₂ a hout2]
      exact dps_write_tree_overwrite_indep t₁ m (dpsWriteTree m p₂ t₂).1 p₁ a h1.1 h1.2
    · by_cases h2 : p₂ ≤ a ∧ a < p₂ + t₂.packedWords
      · have hout1 : a < p₁ ∨ p₁ + t₁.packedWords ≤ a := by omega
        rw [dps_write_tree_frame_preservation t₁ _ p₁ a hout1]
        exact dps_write_tree_overwrite_indep t₂ (dpsWriteTree m p₁ t₁).1 m p₂ a h2.1 h2.2
      · have hout1 : a < p₁ ∨ p₁ + t₁.packedWords ≤ a := by omega
        have hout2 : a < p₂ ∨ p₂ + t₂.packedWords ≤ a := by omega
        rw [dps_write_tree_frame_preservation t₂ _ p₂ a hout2]
        rw [dps_write_tree_frame_preservation t₁ _ p₁ a hout1]
        rw [dps_write_tree_frame_preservation t₁ _ p₁ a hout1]
        rw [dps_write_tree_frame_preservation t₂ _ p₂ a hout2]
  · apply dps_tree_read_after_write_ext t₁ fuel m _ p₁ hfuel
    intro a hlo hhi
    have hout2 : a < p₂ ∨ p₂ + t₂.packedWords ≤ a := by omega
    exact dps_write_tree_frame_preservation t₂ _ p₂ a hout2

-- ============================================================================
-- SECTION 5: End-to-End Core Calculus `RegionDpsLang`
--            (Typing + Operational Semantics + Soundness + Negative Proofs)
-- ============================================================================

inductive Val where
  | vUnit   : Val
  | vInt    : Int → Val
  | vCursor : (ρ start cur lim : Nat) → Val
  | vPacked : (ρ start len : Nat) → Val
  | vPair   : Val → Val → Val
  | vErased : Val
  deriving DecidableEq, Repr

inductive Expr where
  | unit        : Expr
  | lit         : Int → Expr
  | var         : Nat → Expr
  | pair        : Expr → Expr → Expr
  | letVal      : Expr → Mult → Expr → Expr
  | letPair     : Expr → Mult → Mult → Expr → Expr
  | letRegion   : (cap : Nat) → Expr → Expr
  | allocCursor : (ρ cap : Nat) → Expr
  | writeCursor : Expr → Expr → Expr
  | splitCursor : Expr → (k : Nat) → Expr
  | sealCursor  : Expr → Expr
  | readPacked  : Expr → (offset : Nat) → Expr
  deriving DecidableEq, Repr

/-- Typing judgement `HasType d Γ e τ` for the Region + QTT + DPS core calculus:
    - `d` is the current LIFO region stack depth (live regions are `0 .. d - 1`).
    - `Γ` tracks variable multiplicities `{0, 1, ω}` and region-annotated types.
    - `letRegion` enforces the Tofte–Talpin non-escape condition `τ.wfIn d`.
    - `writeCursor` and `splitCursor` enforce static capacity bounds `w < cap` / `w + k ≤ cap`.
    - `letVal` / `letPair` forbid promoting linear types (`cursor`) to `ω`. -/
inductive HasType : Nat → Ctx → Expr → Ty → Prop where
  | tUnit {d : Nat} {Γ : Ctx} :
      CtxDiscardable Γ →
      HasType d Γ .unit .unit
  | tLit {d : Nat} {Γ : Ctx} {n : Int} :
      CtxDiscardable Γ →
      HasType d Γ (.lit n) .int
  | tVar {d : Nat} {Γ : Ctx} {idx : Nat} {τ : Ty} :
      CtxUseVar Γ idx τ →
      τ.wfIn d →
      HasType d Γ (.var idx) τ
  | tPair {d : Nat} {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      CtxSplit Γ Γ₁ Γ₂ →
      HasType d Γ₁ e₁ τ₁ →
      HasType d Γ₂ e₂ τ₂ →
      HasType d Γ (.pair e₁ e₂) (.pair τ₁ τ₂)
  | tLetVal {d : Nat} {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {π : Mult} {τ₁ τ₂ : Ty} :
      CtxSplit Γ (ctxScale (cbvScale π) Γ₁) Γ₂ →
      MultAllowed π τ₁ →
      HasType d Γ₁ e₁ τ₁ →
      HasType d ((π, τ₁) :: Γ₂) e₂ τ₂ →
      HasType d Γ (.letVal e₁ π e₂) τ₂
  | tLetPair {d : Nat} {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : Expr} {π₁ π₂ : Mult} {τ₁ τ₂ τ : Ty} :
      CtxSplit Γ (ctxScale (cbvScale (π₁.add π₂)) Γ₁) Γ₂ →
      MultAllowed π₁ τ₁ →
      MultAllowed π₂ τ₂ →
      HasType d Γ₁ e₁ (.pair τ₁ τ₂) →
      HasType d ((π₁, τ₁) :: (π₂, τ₂) :: Γ₂) e₂ τ →
      HasType d Γ (.letPair e₁ π₁ π₂ e₂) τ
  | tLetRegion {d cap : Nat} {Γ : Ctx} {body : Expr} {τ : Ty} :
      HasType (d + 1) Γ body τ →
      τ.wfIn d →
      HasType d Γ (.letRegion cap body) τ
  | tAllocCursor {d ρ cap : Nat} {Γ : Ctx} :
      CtxDiscardable Γ →
      ρ < d →
      HasType d Γ (.allocCursor ρ cap) (.cursor ρ cap 0)
  | tWriteCursor {d ρ cap w : Nat} {Γ Γ₁ Γ₂ : Ctx} {eCur eVal : Expr} :
      CtxSplit Γ Γ₁ Γ₂ →
      w < cap →
      HasType d Γ₁ eCur (.cursor ρ cap w) →
      HasType d Γ₂ eVal .int →
      HasType d Γ (.writeCursor eCur eVal) (.cursor ρ cap (w + 1))
  | tSplitCursor {d ρ cap w k : Nat} {Γ : Ctx} {eCur : Expr} :
      w + k ≤ cap →
      HasType d Γ eCur (.cursor ρ cap w) →
      HasType d Γ (.splitCursor eCur k)
        (.pair (.cursor ρ k 0) (.cursor ρ (cap - w - k) 0))
  | tSealCursor {d ρ cap w : Nat} {Γ : Ctx} {eCur : Expr} :
      HasType d Γ eCur (.cursor ρ cap w) →
      HasType d Γ (.sealCursor eCur) (.packed ρ w)
  | tReadPacked {d ρ len off : Nat} {Γ : Ctx} {eRef : Expr} :
      off < len →
      HasType d Γ eRef (.packed ρ len) →
      HasType d Γ (.readPacked eRef off) .int

/-- Every well-typed expression at depth `d` produces a type well-formed at depth `d`. -/
theorem hasType_wfIn {d : Nat} {Γ : Ctx} {e : Expr} {τ : Ty}
    (ht : HasType d Γ e τ) : τ.wfIn d := by
  induction ht with
  | tUnit _ => trivial
  | tLit _ => trivial
  | tVar _ hwf => exact hwf
  | tPair _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | tLetVal _ _ _ _ _ ih2 => exact ih2
  | tLetPair _ _ _ _ _ _ ih2 => exact ih2
  | tLetRegion _ hwf _ => exact hwf
  | tAllocCursor _ hρ => exact ⟨hρ, Nat.zero_le _⟩
  | tWriteCursor _ hw _ _ ihCur _ => exact ⟨ihCur.1, by omega⟩
  | tSplitCursor hk _ ihCur => exact ⟨⟨ihCur.1, Nat.zero_le _⟩, ⟨ihCur.1, Nat.zero_le _⟩⟩
  | tSealCursor _ ihCur => exact ihCur.1
  | tReadPacked _ _ _ => trivial

/-- Runtime value well-formedness relative to the current LIFO region stack `S`. -/
def ValWf (S : RegionStack) : Val → Ty → Prop
  | .vUnit, .unit => True
  | .vInt _, .int => True
  | .vCursor ρ start cur lim, .cursor ρ' cap w =>
      ρ = ρ' ∧
      ∃ f, S[ρ]? = some f ∧
        start + w = cur ∧
        start + cap = lim ∧
        cur ≤ lim ∧
        lim ≤ f.used ∧
        f.used ≤ f.cap
  | .vPacked ρ start len, .packed ρ' len' =>
      ρ = ρ' ∧ len = len' ∧
      ∃ f, S[ρ]? = some f ∧
        start + len ≤ f.used ∧
        f.used ≤ f.cap
  | .vPair v₁ v₂, .pair τ₁ τ₂ =>
      ValWf S v₁ τ₁ ∧ ValWf S v₂ τ₂
  | _, _ => False

/-- Environment well-formedness with QTT erasure: every runtime-accessible
    binding (`π ≠ .zero`) in `E` matches its type in `Γ`; erased (`π = .zero`)
    slots may hold `.vErased` and are provably never accessed at runtime. -/
inductive EnvWf (S : RegionStack) : Ctx → List Val → Prop where
  | nil : EnvWf S [] []
  | cons {π : Mult} {τ : Ty} {v : Val} {Γ : Ctx} {E : List Val} :
      (π ≠ .zero → ValWf S v τ) →
      EnvWf S Γ E →
      EnvWf S ((π, τ) :: Γ) (v :: E)

theorem valWf_mono_extends {S S' : RegionStack} (hext : StackExtends S S')
    (hwfS' : StackWf S') :
    ∀ {v : Val} {τ : Ty}, ValWf S v τ → ValWf S' v τ
  | .vUnit, .unit, _ => trivial
  | .vInt _, .int, _ => trivial
  | .vCursor ρ start cur lim, .cursor ρ' cap w, ⟨hρ, f, hf, h1, h2, h3, h4, _⟩ => by
      rcases hext.2 ρ f hf with ⟨f', hf', _, hused⟩
      have hwf' : f'.used ≤ f'.cap := hwfS' f' (List.mem_of_getElem? hf')
      exact ⟨hρ, f', hf', h1, h2, h3, Nat.le_trans h4 hused, hwf'⟩
  | .vPacked ρ start len, .packed ρ' len', ⟨hρ, hlen, f, hf, h1, _⟩ => by
      rcases hext.2 ρ f hf with ⟨f', hf', _, hused⟩
      have hwf' : f'.used ≤ f'.cap := hwfS' f' (List.mem_of_getElem? hf')
      exact ⟨hρ, hlen, f', hf', Nat.le_trans h1 hused, hwf'⟩
  | .vPair v₁ v₂, .pair τ₁ τ₂, ⟨hw1, hw2⟩ =>
      ⟨valWf_mono_extends hext hwfS' hw1, valWf_mono_extends hext hwfS' hw2⟩

theorem envWf_mono_extends {S S' : RegionStack} (hext : StackExtends S S')
    (hwfS' : StackWf S') {Γ : Ctx} {E : List Val} (h : EnvWf S Γ E) :
    EnvWf S' Γ E := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (fun hne => valWf_mono_extends hext hwfS' (hv hne)) ih

theorem envWf_split {S : RegionStack} {Γ Γ₁ Γ₂ : Ctx} {E : List Val}
    (hs : CtxSplit Γ Γ₁ Γ₂) (he : EnvWf S Γ E) :
    EnvWf S Γ₁ E ∧ EnvWf S Γ₂ E := by
  induction hs generalizing E with
  | nil =>
    cases he
    exact ⟨.nil, .nil⟩
  | cons hadd _ ih =>
    cases he with
    | cons hv htl =>
      have ⟨h1, h2⟩ := ih htl
      refine ⟨.cons (fun hne1 => hv ?_) h1, .cons (fun hne2 => hv ?_) h2⟩
      · intro h0
        rw [h0] at hadd
        exact hne1 ((mult_add_eq_zero _ _).mp hadd.symm).1
      · intro h0
        rw [h0] at hadd
        exact hne2 ((mult_add_eq_zero _ _).mp hadd.symm).2

private theorem ctxScale_one (Γ : Ctx) : ctxScale .one Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons p tl ih =>
    cases p with
    | mk π τ => simp [ctxScale, mult_one_mul]

private theorem ctxScale_zero (Γ : Ctx) : ctxScale .zero Γ = ctxZero Γ := by
  induction Γ with
  | nil => rfl
  | cons p tl ih =>
    cases p with
    | mk π τ => simp [ctxScale, ctxZero, mult_zero_mul]

private theorem ctxSplit_zero_left_eq {Γ Γ₁ Γ₂ : Ctx} (h : CtxSplit Γ (ctxZero Γ₁) Γ₂) :
    Γ₂ = Γ := by
  induction Γ₁ generalizing Γ Γ₂ with
  | nil =>
    cases h
    rfl
  | cons p tl ih =>
    cases p with
    | mk π₀ τ₀ =>
      simp only [ctxZero, List.map_cons] at h
      cases h with
      | cons hadd htl =>
        rw [mult_zero_add] at hadd
        subst hadd
        exact congrArg _ (ih htl)

/-- Writable region interval `(ρ, lo, hi)` representing addresses `lo ≤ a < hi`
    in stack frame `ρ`. -/
abbrev Interval := Nat × Nat × Nat

def AddrIn (ρ a : Nat) (iv : Interval) : Prop :=
  iv.1 = ρ ∧ iv.2.1 ≤ a ∧ a < iv.2.2

def InSpans (ρ a : Nat) (spans : List Interval) : Prop :=
  ∃ iv ∈ spans, AddrIn ρ a iv

/-- Writable cursor tails `[cur, lim)` owned by a runtime value `v`. -/
def Val.writeSpans : Val → List Interval
  | .vCursor ρ _ cur lim => [(ρ, cur, lim)]
  | .vPair v₁ v₂         => v₁.writeSpans ++ v₂.writeSpans
  | _                    => []

/-- Union of all writable cursor tails owned by live (`π ≠ .zero`) variables
    in `(Γ, E)`. Erased (`0`) bindings own NO writable spans at runtime. -/
def liveWrites : Ctx → List Val → List Interval
  | (.zero, _) :: Γ, _ :: E => liveWrites Γ E
  | (_, _)     :: Γ, v :: E => v.writeSpans ++ liveWrites Γ E
  | _,               _      => []

/-- Memory frame preservation: every already-allocated word `a < f.used` in
    every frame `ρ` outside `spans` is bit-for-bit identical in `S'`. -/
def MemPreserved (S S' : RegionStack) (spans : List Interval) : Prop :=
  ∀ (ρ a : Nat) (f f' : Frame),
    S[ρ]? = some f →
    S'[ρ]? = some f' →
    a < f.used →
    ¬ InSpans ρ a spans →
    f'.mem a = f.mem a

/-- Every writable address in `spans_out` either came from `spans_in` or lies
    in freshly allocated memory (`≥ f.used`) beyond `S`'s bump pointer. -/
def WriteSpansSub (S : RegionStack) (spans_out spans_in : List Interval) : Prop :=
  ∀ (ρ a : Nat), InSpans ρ a spans_out →
    InSpans ρ a spans_in ∨ (∀ f, S[ρ]? = some f → f.used ≤ a)

theorem val_nonLinear_no_writeSpans {S : RegionStack} :
    ∀ {v : Val} {τ : Ty}, ValWf S v τ → τ.isLinear = false → v.writeSpans = []
  | .vUnit, .unit, _, _ => rfl
  | .vInt _, .int, _, _ => rfl
  | .vCursor _ _ _ _, .cursor _ _ _, _, hlin => by cases hlin
  | .vPacked _ _ _, .packed _ _, _, _ => rfl
  | .vPair v₁ v₂, .pair τ₁ τ₂, ⟨hw1, hw2⟩, hlin => by
      simp only [Ty.isLinear, Bool.or_eq_false_iff] at hlin
      simp [Val.writeSpans, val_nonLinear_no_writeSpans hw1 hlin.1,
            val_nonLinear_no_writeSpans hw2 hlin.2]

private theorem inSpans_nil (ρ a : Nat) : ¬ InSpans ρ a [] := by
  intro ⟨_, hm, _⟩; cases hm

private theorem inSpans_append {ρ a : Nat} {s₁ s₂ : List Interval} :
    InSpans ρ a (s₁ ++ s₂) ↔ InSpans ρ a s₁ ∨ InSpans ρ a s₂ := by
  constructor
  · intro ⟨iv, hm, hin⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact Or.inl ⟨iv, h1, hin⟩
    · exact Or.inr ⟨iv, h2, hin⟩
  · intro h
    rcases h with ⟨iv, hm, hin⟩ | ⟨iv, hm, hin⟩
    · exact ⟨iv, List.mem_append_left s₂ hm, hin⟩
    · exact ⟨iv, List.mem_append_right s₁ hm, hin⟩

private theorem memPreserved_refl (S : RegionStack) (spans : List Interval) :
    MemPreserved S S spans := by
  intro ρ a f f' hf hf' _ _
  rw [hf] at hf'; injection hf' with heq; subst heq; rfl

private theorem memPreserved_mono {S S' : RegionStack} {s₁ s₂ : List Interval}
    (hsub : ∀ ρ a, InSpans ρ a s₁ → InSpans ρ a s₂)
    (hm : MemPreserved S S' s₁) :
    MemPreserved S S' s₂ := by
  intro ρ a f f' hf hf' hlt hnot
  exact hm ρ a f f' hf hf' hlt (fun hin => hnot (hsub ρ a hin))

private theorem liveWrites_split_sub {Γ Γ₁ Γ₂ : Ctx} {E : List Val}
    (hs : CtxSplit Γ Γ₁ Γ₂) (he : EnvWf S Γ E) :
    (∀ ρ a, InSpans ρ a (liveWrites Γ₁ E) → InSpans ρ a (liveWrites Γ E)) ∧
    (∀ ρ a, InSpans ρ a (liveWrites Γ₂ E) → InSpans ρ a (liveWrites Γ E)) := by
  induction hs generalizing E with
  | nil =>
    cases he
    exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | @cons π π₁ π₂ τ Γt Γ1t Γ2t hadd _ ih =>
    cases he with
    | cons _ htl =>
      have ⟨ih1, ih2⟩ := ih htl
      constructor
      · intro ρ a hin
        cases π₁ with
        | zero =>
          cases π with
          | zero => exact ih1 ρ a hin
          | one  => exact inSpans_append.mpr (Or.inr (ih1 ρ a hin))
          | many => exact inSpans_append.mpr (Or.inr (ih1 ρ a hin))
        | one | many =>
          have hπ : π ≠ .zero := by
            intro h0; rw [h0] at hadd
            have := ((mult_add_eq_zero _ _).mp hadd.symm).1; cases this
          cases π with
          | zero => exact absurd rfl hπ
          | one | many =>
            rcases inSpans_append.mp hin with hl | hr
            · exact inSpans_append.mpr (Or.inl hl)
            · exact inSpans_append.mpr (Or.inr (ih1 ρ a hr))
      · intro ρ a hin
        cases π₂ with
        | zero =>
          cases π with
          | zero => exact ih2 ρ a hin
          | one  => exact inSpans_append.mpr (Or.inr (ih2 ρ a hin))
          | many => exact inSpans_append.mpr (Or.inr (ih2 ρ a hin))
        | one | many =>
          have hπ : π ≠ .zero := by
            intro h0; rw [h0] at hadd
            have := ((mult_add_eq_zero _ _).mp hadd.symm).2; cases this
          cases π with
          | zero => exact absurd rfl hπ
          | one | many =>
            rcases inSpans_append.mp hin with hl | hr
            · exact inSpans_append.mpr (Or.inl hl)
            · exact inSpans_append.mpr (Or.inr (ih2 ρ a hr))

private theorem liveWrites_useVar {S : RegionStack} {Γ : Ctx} {E : List Val}
    {idx : Nat} {τ : Ty} {v : Val}
    (hu : CtxUseVar Γ idx τ) (he : EnvWf S Γ E) (hget : E[idx]? = some v) :
    ∀ ρ a, InSpans ρ a v.writeSpans → InSpans ρ a (liveWrites Γ E) := by
  induction hu generalizing E with
  | @here π τ₀ Γt hπ _ =>
    cases he with
    | cons _ _ =>
      simp at hget
      subst hget
      intro ρ a hin
      rcases hπ with rfl | rfl
      · exact inSpans_append.mpr (Or.inl hin)
      · exact inSpans_append.mpr (Or.inl hin)
  | @there π τ₀ τ₁ Γt idx' _ _ ih =>
    cases he with
    | cons _ htl =>
      simp only [List.getElem?_cons_succ] at hget
      intro ρ a hin
      have hsub := ih htl hget ρ a hin
      cases π with
      | zero => exact hsub
      | one  => exact inSpans_append.mpr (Or.inr hsub)
      | many => exact inSpans_append.mpr (Or.inr hsub)

private theorem writeSpansSub_trans {S S₁ : RegionStack}
    (hext : StackExtends S S₁) {sp_out sp₁ sp_in : List Interval}
    (h1 : WriteSpansSub S sp₁ sp_in)
    (h2 : WriteSpansSub S₁ sp_out sp₁) :
    WriteSpansSub S sp_out sp_in := by
  intro ρ a hin
  rcases h2 ρ a hin with hin1 | hfresh1
  · exact h1 ρ a hin1
  · right
    intro f hf
    rcases hext.2 ρ f hf with ⟨f₁, hf₁, _, hused⟩
    exact Nat.le_trans hused (hfresh1 f₁ hf₁)

private theorem memPreserved_trans {S S₁ S₂ : RegionStack}
    (hext1 : StackExtends S S₁) {sp₁ sp₂ sp : List Interval}
    (hsub1 : ∀ ρ a, InSpans ρ a sp₁ → InSpans ρ a sp)
    (hsub2 : ∀ ρ a, InSpans ρ a sp₂ → InSpans ρ a sp ∨ (∀ f, S[ρ]? = some f → f.used ≤ a))
    (hm1 : MemPreserved S S₁ sp₁)
    (hm2 : MemPreserved S₁ S₂ sp₂) :
    MemPreserved S S₂ sp := by
  intro ρ a f f₂ hf hf₂ hlt hnot
  rcases hext1.2 ρ f hf with ⟨f₁, hf₁, _, hused⟩
  have h1 : f₁.mem a = f.mem a := hm1 ρ a f f₁ hf hf₁ hlt (fun hin => hnot (hsub1 ρ a hin))
  have hnot2 : ¬ InSpans ρ a sp₂ := by
    intro hin2
    rcases hsub2 ρ a hin2 with hin | hge
    · exact hnot hin
    · have := hge f hf; omega
  have h2 : f₂.mem a = f₁.mem a := hm2 ρ a f₁ f₂ hf₁ hf₂ (Nat.lt_of_lt_of_le hlt hused) hnot2
  exact h2.trans h1

theorem valWf_push (S : RegionStack) (top : Frame) :
    ∀ {v : Val} {τ : Ty}, ValWf S v τ → ValWf (S ++ [top]) v τ
  | .vUnit, .unit, _ => trivial
  | .vInt _, .int, _ => trivial
  | .vCursor ρ start cur lim, .cursor ρ' cap w, ⟨hρ, f, hf, h1, h2, h3, h4, h5⟩ => by
      have hlt : ρ < S.length := by
        cases hlt' : decide (ρ < S.length)
        · have hge : S.length ≤ ρ := by
            have := of_decide_eq_false hlt'; omega
          rw [List.getElem?_eq_none hge] at hf
          cases hf
        · exact of_decide_eq_true hlt'
      refine ⟨hρ, f, ?_, h1, h2, h3, h4, h5⟩
      rw [getElem?_append_left_of_lt S [top] hlt]
      exact hf
  | .vPacked ρ start len, .packed ρ' len', ⟨hρ, hlen, f, hf, h1, h2⟩ => by
      have hlt : ρ < S.length := by
        cases hlt' : decide (ρ < S.length)
        · have hge : S.length ≤ ρ := by
            have := of_decide_eq_false hlt'; omega
          rw [List.getElem?_eq_none hge] at hf
          cases hf
        · exact of_decide_eq_true hlt'
      refine ⟨hρ, hlen, f, ?_, h1, h2⟩
      rw [getElem?_append_left_of_lt S [top] hlt]
      exact hf
  | .vPair v₁ v₂, .pair τ₁ τ₂, ⟨hw1, hw2⟩ =>
      ⟨valWf_push S top hw1, valWf_push S top hw2⟩

theorem envWf_push (S : RegionStack) (top : Frame) {Γ : Ctx} {E : List Val}
    (h : EnvWf S Γ E) : EnvWf (S ++ [top]) Γ E := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (fun hne => valWf_push S top (hv hne)) ih

/-- **Tofte–Talpin LIFO Non-Escape Theorem (`valWf_pop_of_wfIn`):**
    Popping the top stack frame `top` in `O(1)` preserves `ValWf` for ANY value
    whose type satisfies `τ.wfIn S.length` (no references to popped frame `S.length`). -/
theorem valWf_pop_of_wfIn (S : RegionStack) (top : Frame) :
    ∀ {v : Val} {τ : Ty}, ValWf (S ++ [top]) v τ → τ.wfIn S.length → ValWf S v τ
  | .vUnit, .unit, _, _ => trivial
  | .vInt _, .int, _, _ => trivial
  | .vCursor ρ start cur lim, .cursor ρ' cap w, ⟨hρ, f, hf, h1, h2, h3, h4, h5⟩, hwf => by
      have hlt : ρ < S.length := by rw [hρ]; exact hwf.1
      rw [getElem?_append_left_of_lt S [top] hlt] at hf
      exact ⟨hρ, f, hf, h1, h2, h3, h4, h5⟩
  | .vPacked ρ start len, .packed ρ' len', ⟨hρ, hlen, f, hf, h1, h2⟩, hwf => by
      have hlt : ρ < S.length := by rw [hρ]; exact hwf
      rw [getElem?_append_left_of_lt S [top] hlt] at hf
      exact ⟨hρ, hlen, f, hf, h1, h2⟩
  | .vPair v₁ v₂, .pair τ₁ τ₂, ⟨hw1, hw2⟩, ⟨ht1, ht2⟩ =>
      ⟨valWf_pop_of_wfIn S top hw1 ht1, valWf_pop_of_wfIn S top hw2 ht2⟩

/-- Helper to update frame `ρ` in a `RegionStack` while preserving length and
    all other frames verbatim. -/
def stackSet (S : RegionStack) (ρ : Nat) (f : Frame) : RegionStack :=
  S.set ρ f

private theorem stackSet_length (S : RegionStack) (ρ : Nat) (f : Frame) :
    (stackSet S ρ f).length = S.length :=
  List.length_set

private theorem stackSet_getElem?_eq (S : RegionStack) (ρ : Nat) (f : Frame)
    (hρ : ρ < S.length) :
    (stackSet S ρ f)[ρ]? = some f := by
  simp [stackSet, hρ]

private theorem stackSet_getElem?_ne (S : RegionStack) (ρ ρ' : Nat) (f : Frame)
    (hne : ρ ≠ ρ') :
    (stackSet S ρ f)[ρ']? = S[ρ']? := by
  simp [stackSet, List.getElem?_set_ne hne]

/-- Drop the top frame from a non-empty LIFO region stack (`O(1)` pop). -/
def stackPop (S : RegionStack) : RegionStack :=
  S.dropLast

private theorem stackPop_append_singleton (S : RegionStack) (top : Frame) :
    stackPop (S ++ [top]) = S := by
  simp [stackPop]

private theorem exists_append_singleton_of_length_eq {α : Type} :
    ∀ {l : List α} {n : Nat}, l.length = n + 1 →
      ∃ pre top, l = pre ++ [top] ∧ pre.length = n
  | [], _, h => by simp at h
  | [x], n, h => by
      simp at h
      subst h
      exact ⟨[], x, rfl, rfl⟩
  | x :: y :: tl, n, h => by
      have hlen : (y :: tl).length = n := by simp at h; omega
      cases n with
      | zero => simp at hlen
      | succ m =>
        rcases exists_append_singleton_of_length_eq hlen with ⟨pre, top, heq, hpre⟩
        refine ⟨x :: pre, top, ?_, by simp [hpre]⟩
        simp [heq]

/-- Evaluation result: explicitly distinguishes deterministic fixed-frame
    capacity exhaustion (`oom`) from type/memory safety errors (`stuck`). -/
inductive EvalRes where
  | ok    (S : RegionStack) (v : Val) : EvalRes
  | oom   : EvalRes
  | stuck : EvalRes

/-- Structural big-step evaluator for `RegionDpsLang` (total, zero fuel). -/
def eval (S : RegionStack) (E : List Val) : Expr → EvalRes
  | .unit => .ok S .vUnit
  | .lit n => .ok S (.vInt n)
  | .var idx =>
      match E[idx]? with
      | some v => .ok S v
      | none   => .stuck
  | .pair e₁ e₂ =>
      match eval S E e₁ with
      | .ok S₁ v₁ =>
          match eval S₁ E e₂ with
          | .ok S₂ v₂ => .ok S₂ (.vPair v₁ v₂)
          | .oom      => .oom
          | .stuck    => .stuck
      | .oom   => .oom
      | .stuck => .stuck
  | .letVal e₁ π e₂ =>
      match cbvScale π with
      | .zero => eval S (.vErased :: E) e₂
      | _ =>
          match eval S E e₁ with
          | .ok S₁ v₁ => eval S₁ (v₁ :: E) e₂
          | .oom      => .oom
          | .stuck    => .stuck
  | .letPair e₁ π₁ π₂ e₂ =>
      match cbvScale (π₁.add π₂) with
      | .zero => eval S (.vErased :: .vErased :: E) e₂
      | _ =>
          match eval S E e₁ with
          | .ok S₁ (.vPair v₁ v₂) => eval S₁ (v₁ :: v₂ :: E) e₂
          | .ok _ _               => .stuck
          | .oom                  => .oom
          | .stuck                => .stuck
  | .letRegion cap body =>
      match eval (S ++ [Frame.empty cap]) E body with
      | .ok S' v => .ok (stackPop S') v
      | .oom     => .oom
      | .stuck   => .stuck
  | .allocCursor ρ cap =>
      match S[ρ]? with
      | some f =>
          if f.used + cap ≤ f.cap then
            let f' : Frame := { cap := f.cap, used := f.used + cap, mem := f.mem }
            .ok (stackSet S ρ f') (.vCursor ρ f.used f.used (f.used + cap))
          else
            .oom
      | none => .stuck
  | .writeCursor eCur eVal =>
      match eval S E eCur with
      | .ok S₁ (.vCursor ρ start cur lim) =>
          match eval S₁ E eVal with
          | .ok S₂ (.vInt n) =>
              match S₂[ρ]? with
              | some f =>
                  if cur < lim ∧ lim ≤ f.used then
                    let f' : Frame := { cap := f.cap, used := f.used, mem := memWrite f.mem cur n }
                    .ok (stackSet S₂ ρ f') (.vCursor ρ start (cur + 1) lim)
                  else
                    .stuck
              | none => .stuck
          | .ok _ _ => .stuck
          | .oom    => .oom
          | .stuck  => .stuck
      | .ok _ _ => .stuck
      | .oom    => .oom
      | .stuck  => .stuck
  | .splitCursor eCur k =>
      match eval S E eCur with
      | .ok S₁ (.vCursor ρ _start cur lim) =>
          if cur + k ≤ lim then
            .ok S₁ (.vPair (.vCursor ρ cur cur (cur + k))
                           (.vCursor ρ (cur + k) (cur + k) lim))
          else
            .stuck
      | .ok _ _ => .stuck
      | .oom    => .oom
      | .stuck  => .stuck
  | .sealCursor eCur =>
      match eval S E eCur with
      | .ok S₁ (.vCursor ρ start cur lim) =>
          if start ≤ cur ∧ cur ≤ lim then
            .ok S₁ (.vPacked ρ start (cur - start))
          else
            .stuck
      | .ok _ _ => .stuck
      | .oom    => .oom
      | .stuck  => .stuck
  | .readPacked eRef off =>
      match eval S E eRef with
      | .ok S₁ (.vPacked ρ start len) =>
          match S₁[ρ]? with
          | some f =>
              if off < len ∧ start + len ≤ f.used then
                .ok S₁ (.vInt (f.mem (start + off)))
              else
                .stuck
          | none => .stuck
      | .ok _ _ => .stuck
      | .oom    => .oom
      | .stuck  => .stuck

private theorem envWf_lookup_useVar {S : RegionStack} {Γ : Ctx} {E : List Val}
    {idx : Nat} {τ : Ty}
    (hu : CtxUseVar Γ idx τ) (he : EnvWf S Γ E) :
    ∃ v, E[idx]? = some v ∧ ValWf S v τ := by
  induction hu generalizing E with
  | here hπ _ =>
    cases he with
    | cons hv _ =>
      rcases hπ with rfl | rfl
      · exact ⟨_, rfl, hv (by decide)⟩
      · exact ⟨_, rfl, hv (by decide)⟩
  | there _ _ ih =>
    cases he with
    | cons _ htl =>
      rcases ih htl with ⟨v, hget, hv⟩
      exact ⟨v, hget, hv⟩

private theorem stackWf_set {S : RegionStack} (hS : StackWf S) {ρ : Nat} {f : Frame}
    (hf : f.wf) : StackWf (stackSet S ρ f) := by
  intro g hmem
  rcases List.mem_iff_getElem?.mp hmem with ⟨i, hi⟩
  by_cases h : ρ = i
  · subst h
    by_cases hlt : ρ < S.length
    · rw [stackSet_getElem?_eq S ρ f hlt] at hi
      injection hi with heq
      subst heq
      exact hf
    · have hge : S.length ≤ ρ := by omega
      rw [List.getElem?_eq_none (by rw [stackSet_length]; exact hge)] at hi
      cases hi
  · rw [stackSet_getElem?_ne S ρ i f h] at hi
    exact hS g (List.mem_of_getElem? hi)

private theorem stackExtends_set_same_or_grow {S : RegionStack} {ρ : Nat} {f f' : Frame}
    (hf : S[ρ]? = some f) (hcap : f'.cap = f.cap) (hused : f.used ≤ f'.used) :
    StackExtends S (stackSet S ρ f') := by
  have hlt : ρ < S.length := by
    cases h : decide (ρ < S.length)
    · have hge : S.length ≤ ρ := by have := of_decide_eq_false h; omega
      rw [List.getElem?_eq_none hge] at hf
      cases hf
    · exact of_decide_eq_true h
  refine ⟨(stackSet_length S ρ f').symm, ?_⟩
  intro i g hg
  by_cases h : ρ = i
  · subst h
    rw [hf] at hg
    injection hg with heq
    subst heq
    exact ⟨f', stackSet_getElem?_eq S ρ f' hlt, hcap, hused⟩
  · exact ⟨g, by rw [stackSet_getElem?_ne S ρ i f' h]; exact hg, rfl, Nat.le_refl _⟩

private theorem stackExtends_pop_of_push {S S' : RegionStack} {top top' : Frame}
    (hext : StackExtends (S ++ [top]) (S' ++ [top']))
    (hlen : S'.length = S.length) :
    StackExtends S S' := by
  refine ⟨hlen.symm, ?_⟩
  intro ρ f hf
  have hlt : ρ < S.length := by
    cases h : decide (ρ < S.length)
    · have hge : S.length ≤ ρ := by have := of_decide_eq_false h; omega
      rw [List.getElem?_eq_none hge] at hf
      cases hf
    · exact of_decide_eq_true h
  have hf_ext : (S ++ [top])[ρ]? = some f := by
    rw [getElem?_append_left_of_lt S [top] hlt]
    exact hf
  rcases hext.2 ρ f hf_ext with ⟨f', hf', hcap, hused⟩
  have hlt' : ρ < S'.length := by omega
  rw [getElem?_append_left_of_lt S' [top'] hlt'] at hf'
  exact ⟨f', hf', hcap, hused⟩

/-- **Main Type Soundness, QTT Erasure & Zero-Aliasing Frame Theorem (`type_soundness`):**
    For EVERY well-typed expression `e` (`HasType d Γ e τ`), evaluated on a
    well-formed LIFO region stack `S` of depth `d` and well-formed environment `E`:
    1. `eval S E e ≠ EvalRes.stuck` (zero type errors, zero cursor overflow,
       zero out-of-bounds read, zero dangling region access, zero access to `.vErased`).
    2. Whenever `eval S E e = EvalRes.ok S' v`:
       - `StackExtends S S'` (exact LIFO depth `S'.length = d` preserved!),
       - `StackWf S'` and `ValWf S' v τ` (non-escaping well-formed value),
       - `MemPreserved S S' (liveWrites Γ E)` (every already-allocated memory word
         outside live writable cursor tails in `(Γ, E)` is bit-for-bit untouched!),
       - `WriteSpansSub S v.writeSpans (liveWrites Γ E)` (every writable cursor tail
         in `v` comes exclusively from `liveWrites Γ E` or fresh bump allocations). -/
theorem type_soundness {d : Nat} {Γ : Ctx} {e : Expr} {τ : Ty}
    (ht : HasType d Γ e τ) :
    ∀ {S : RegionStack} {E : List Val},
      S.length = d →
      StackWf S →
      EnvWf S Γ E →
      eval S E e ≠ EvalRes.stuck ∧
      (∀ S' v, eval S E e = EvalRes.ok S' v →
        StackExtends S S' ∧ StackWf S' ∧ ValWf S' v τ ∧
        MemPreserved S S' (liveWrites Γ E) ∧
        WriteSpansSub S v.writeSpans (liveWrites Γ E)) := by
  induction ht with
  | tUnit _ =>
    intro S E _ hS _
    refine ⟨by simp [eval], ?_⟩
    intro S' v hev
    simp only [eval, EvalRes.ok.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨stackExtends_refl S, hS, trivial, memPreserved_refl S _,
           fun _ _ hin => absurd hin (inSpans_nil _ _)⟩
  | tLit _ =>
    intro S E _ hS _
    refine ⟨by simp [eval], ?_⟩
    intro S' v hev
    simp only [eval, EvalRes.ok.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨stackExtends_refl S, hS, trivial, memPreserved_refl S _,
           fun _ _ hin => absurd hin (inSpans_nil _ _)⟩
  | tVar hu _ =>
    intro S E _ hS hE
    rcases envWf_lookup_useVar hu hE with ⟨v, hget, hv⟩
    refine ⟨by simp [eval, hget], ?_⟩
    intro S' v' hev
    simp only [eval, hget, EvalRes.ok.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨stackExtends_refl S, hS, hv, memPreserved_refl S _,
           fun ρ a hin => Or.inl (liveWrites_useVar hu hE hget ρ a hin)⟩
  | @tPair d Γ Γ₁ Γ₂ e₁ e₂ τ₁ τ₂ hs _ _ ih1 ih2 =>
    intro S E hd hS hE
    have ⟨hE1, hE2⟩ := envWf_split hs hE
    have ⟨hsp1, hsp2⟩ := liveWrites_split_sub hs hE
    have ⟨hns1, hok1⟩ := ih1 hd hS hE1
    cases he1 : eval S E e₁ with
    | stuck => exact absurd he1 hns1
    | oom =>
      refine ⟨by simp [eval, he1], ?_⟩
      intro S' v hev; simp [eval, he1] at hev
    | ok S₁ v₁ =>
      have ⟨hext1, hS₁, hv₁, hmem1, hws1⟩ := hok1 S₁ v₁ he1
      have hd₁ : S₁.length = d := hext1.1.symm.trans hd
      have hE2' : EnvWf S₁ Γ₂ E := envWf_mono_extends hext1 hS₁ hE2
      have ⟨hns2, hok2⟩ := ih2 hd₁ hS₁ hE2'
      cases he2 : eval S₁ E e₂ with
      | stuck => exact absurd he2 hns2
      | oom =>
        refine ⟨by simp [eval, he1, he2], ?_⟩
        intro S' v hev; simp [eval, he1, he2] at hev
      | ok S₂ v₂ =>
        have ⟨hext2, hS₂, hv₂, hmem2, hws2⟩ := hok2 S₂ v₂ he2
        refine ⟨by simp [eval, he1, he2], ?_⟩
        intro S' v hev
        simp only [eval, he1, he2, EvalRes.ok.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        refine ⟨stackExtends_trans hext1 hext2, hS₂,
                ⟨valWf_mono_extends hext2 hS₂ hv₁, hv₂⟩, ?_, ?_⟩
        · exact memPreserved_trans hext1 hsp1 (fun ρ a hin => Or.inl (hsp2 ρ a hin)) hmem1 hmem2
        · intro ρ a hin
          rcases inSpans_append.mp hin with hin1 | hin2
          · rcases hws1 ρ a hin1 with h1 | hfr
            · exact Or.inl (hsp1 ρ a h1)
            · exact Or.inr hfr
          · rcases hws2 ρ a hin2 with h2 | hfr1
            · exact Or.inl (hsp2 ρ a h2)
            · right; intro f hf
              rcases hext1.2 ρ f hf with ⟨f₁, hf₁, _, hused⟩
              exact Nat.le_trans hused (hfr1 f₁ hf₁)
  | @tLetVal d Γ Γ₁ Γ₂ e₁ e₂ π τ₁ τ₂ hs _ _ _ ih1 ih2 =>
    intro S E hd hS hE
    cases hsc : cbvScale π with
    | zero =>
      have hπ0 : π = .zero := by cases π <;> simp [cbvScale] at hsc; rfl
      subst hπ0
      rw [hsc, ctxScale_zero] at hs
      have hΓ₂ : Γ₂ = Γ := ctxSplit_zero_left_eq hs
      cases hΓ₂
      have hE2' : EnvWf S ((.zero, τ₁) :: Γ) (.vErased :: E) :=
        .cons (fun hne => absurd rfl hne) hE
      have ⟨hns2, hok2⟩ := ih2 hd hS hE2'
      refine ⟨by simp [eval, cbvScale]; exact hns2, ?_⟩
      intro S' v hev
      simp only [eval, cbvScale] at hev
      have ⟨hext2, hS', hv', hmem2, hws2⟩ := hok2 S' v hev
      exact ⟨hext2, hS', hv', hmem2, hws2⟩
    | many =>
      cases π <;> simp [cbvScale] at hsc
    | one =>
      rw [hsc, ctxScale_one] at hs
      have ⟨hE1, hE2⟩ := envWf_split hs hE
      have ⟨hsp1, hsp2⟩ := liveWrites_split_sub hs hE
      have ⟨hns1, hok1⟩ := ih1 hd hS hE1
      cases he1 : eval S E e₁ with
      | stuck => exact absurd he1 hns1
      | oom =>
        refine ⟨by simp [eval, hsc, he1], ?_⟩
        intro S' v hev; simp [eval, hsc, he1] at hev
      | ok S₁ v₁ =>
        have ⟨hext1, hS₁, hv₁, hmem1, hws1⟩ := hok1 S₁ v₁ he1
        have hd₁ : S₁.length = d := hext1.1.symm.trans hd
        have hE2' : EnvWf S₁ ((π, τ₁) :: Γ₂) (v₁ :: E) :=
          .cons (fun _ => hv₁) (envWf_mono_extends hext1 hS₁ hE2)
        have ⟨hns2, hok2⟩ := ih2 hd₁ hS₁ hE2'
        refine ⟨by simp [eval, hsc, he1]; exact hns2, ?_⟩
        intro S' v hev
        simp only [eval, hsc, he1] at hev
        have ⟨hext2, hS', hv', hmem2, hws2⟩ := hok2 S' v hev
        have hsub2 : WriteSpansSub S (liveWrites ((π, τ₁) :: Γ₂) (v₁ :: E)) (liveWrites Γ E) := by
          intro ρ a hin
          cases π with
          | zero => simp [cbvScale] at hsc
          | one | many =>
            rcases inSpans_append.mp hin with hin1 | hin2
            · rcases hws1 ρ a hin1 with h1 | hfr
              · exact Or.inl (hsp1 ρ a h1)
              · exact Or.inr hfr
            · exact Or.inl (hsp2 ρ a hin2)
        exact ⟨stackExtends_trans hext1 hext2, hS', hv',
               memPreserved_trans hext1 hsp1 hsub2 hmem1 hmem2,
               writeSpansSub_trans hext1 hsub2 hws2⟩
  | @tLetPair d Γ Γ₁ Γ₂ e₁ e₂ π₁ π₂ τ₁ τ₂ τ hs _ _ _ _ ih1 ih2 =>
    intro S E hd hS hE
    cases hsc : cbvScale (π₁.add π₂) with
    | zero =>
      have hadd0 : π₁.add π₂ = .zero := by
        cases h : π₁.add π₂ <;> simp [cbvScale, h] at hsc; rfl
      rcases (mult_add_eq_zero π₁ π₂).mp hadd0 with ⟨rfl, rfl⟩
      rw [hsc, ctxScale_zero] at hs
      have hΓ₂ : Γ₂ = Γ := ctxSplit_zero_left_eq hs
      cases hΓ₂
      have hE2' : EnvWf S ((.zero, τ₁) :: (.zero, τ₂) :: Γ) (.vErased :: .vErased :: E) :=
        .cons (fun hne => absurd rfl hne) (.cons (fun hne => absurd rfl hne) hE)
      have ⟨hns2, hok2⟩ := ih2 hd hS hE2'
      refine ⟨by simp [eval, cbvScale, Mult.add]; exact hns2, ?_⟩
      intro S' v hev
      simp only [eval, cbvScale, Mult.add] at hev
      have ⟨hext2, hS', hv', hmem2, hws2⟩ := hok2 S' v hev
      exact ⟨hext2, hS', hv', hmem2, hws2⟩
    | many =>
      cases h : π₁.add π₂ <;> simp [cbvScale, h] at hsc
    | one =>
      rw [hsc, ctxScale_one] at hs
      have ⟨hE1, hE2⟩ := envWf_split hs hE
      have ⟨hsp1, hsp2⟩ := liveWrites_split_sub hs hE
      have ⟨hns1, hok1⟩ := ih1 hd hS hE1
      cases he1 : eval S E e₁ with
      | stuck => exact absurd he1 hns1
      | oom =>
        refine ⟨by simp [eval, hsc, he1], ?_⟩
        intro S' v hev; simp [eval, hsc, he1] at hev
      | ok S₁ v₁₂ =>
        have ⟨hext1, hS₁, hv₁₂, hmem1, hws1⟩ := hok1 S₁ v₁₂ he1
        cases v₁₂ with
        | vUnit => cases hv₁₂
        | vInt _ => cases hv₁₂
        | vCursor _ _ _ _ => cases hv₁₂
        | vPacked _ _ _ => cases hv₁₂
        | vErased => cases hv₁₂
        | vPair v₁ v₂ =>
          rcases hv₁₂ with ⟨hv₁, hv₂⟩
          have hd₁ : S₁.length = d := hext1.1.symm.trans hd
          have hE2' : EnvWf S₁ ((π₁, τ₁) :: (π₂, τ₂) :: Γ₂) (v₁ :: v₂ :: E) :=
            .cons (fun _ => hv₁) (.cons (fun _ => hv₂) (envWf_mono_extends hext1 hS₁ hE2))
          have ⟨hns2, hok2⟩ := ih2 hd₁ hS₁ hE2'
          refine ⟨by simp [eval, hsc, he1]; exact hns2, ?_⟩
          intro S' v hev
          simp only [eval, hsc, he1] at hev
          have ⟨hext2, hS', hv', hmem2, hws2⟩ := hok2 S' v hev
          have hsub2 : WriteSpansSub S (liveWrites ((π₁, τ₁) :: (π₂, τ₂) :: Γ₂) (v₁ :: v₂ :: E))
              (liveWrites Γ E) := by
            intro ρ a hin
            have hstep : InSpans ρ a (v₁.writeSpans ++ v₂.writeSpans) ∨ InSpans ρ a (liveWrites Γ₂ E) := by
              cases π₁ <;> cases π₂ <;> simp only [liveWrites] at hin
              · exact Or.inr hin
              · rcases inSpans_append.mp hin with h2 | hrest
                · exact Or.inl (inSpans_append.mpr (Or.inr h2))
                · exact Or.inr hrest
              · rcases inSpans_append.mp hin with h2 | hrest
                · exact Or.inl (inSpans_append.mpr (Or.inr h2))
                · exact Or.inr hrest
              · rcases inSpans_append.mp hin with h1 | hrest
                · exact Or.inl (inSpans_append.mpr (Or.inl h1))
                · exact Or.inr hrest
              · rcases inSpans_append.mp hin with h1 | hrest
                · exact Or.inl (inSpans_append.mpr (Or.inl h1))
                · rcases inSpans_append.mp hrest with h2 | hrest2
                  · exact Or.inl (inSpans_append.mpr (Or.inr h2))
                  · exact Or.inr hrest2
              · rcases inSpans_append.mp hin with h1 | hrest
                · exact Or.inl (inSpans_append.mpr (Or.inl h1))
                · rcases inSpans_append.mp hrest with h2 | hrest2
                  · exact Or.inl (inSpans_append.mpr (Or.inr h2))
                  · exact Or.inr hrest2
              · rcases inSpans_append.mp hin with h1 | hrest
                · exact Or.inl (inSpans_append.mpr (Or.inl h1))
                · exact Or.inr hrest
              · rcases inSpans_append.mp hin with h1 | hrest
                · exact Or.inl (inSpans_append.mpr (Or.inl h1))
                · rcases inSpans_append.mp hrest with h2 | hrest2
                  · exact Or.inl (inSpans_append.mpr (Or.inr h2))
                  · exact Or.inr hrest2
              · rcases inSpans_append.mp hin with h1 | hrest
                · exact Or.inl (inSpans_append.mpr (Or.inl h1))
                · rcases inSpans_append.mp hrest with h2 | hrest2
                  · exact Or.inl (inSpans_append.mpr (Or.inr h2))
                  · exact Or.inr hrest2
            rcases hstep with hp | hg2
            · rcases hws1 ρ a hp with h1 | hfr
              · exact Or.inl (hsp1 ρ a h1)
              · exact Or.inr hfr
            · exact Or.inl (hsp2 ρ a hg2)
          exact ⟨stackExtends_trans hext1 hext2, hS', hv',
                 memPreserved_trans hext1 hsp1 hsub2 hmem1 hmem2,
                 writeSpansSub_trans hext1 hsub2 hws2⟩
  | @tLetRegion d cap Γ body τ _ hwf_out ih =>
    intro S E hd hS hE
    have hS_push : StackWf (S ++ [Frame.empty cap]) := by
      intro f hf
      rcases List.mem_append.mp hf with h1 | h2
      · exact hS f h1
      · simp at h2; subst h2; exact Nat.zero_le cap
    have hd_push : (S ++ [Frame.empty cap]).length = d + 1 := by
      simp [hd]
    have hE_push : EnvWf (S ++ [Frame.empty cap]) Γ E := envWf_push S (Frame.empty cap) hE
    have ⟨hns, hok⟩ := ih hd_push hS_push hE_push
    cases heb : eval (S ++ [Frame.empty cap]) E body with
    | stuck => exact absurd heb hns
    | oom =>
      refine ⟨by simp [eval, heb], ?_⟩
      intro S' v hev; simp [eval, heb] at hev
    | ok S_body v =>
      have ⟨hext_b, hS_b, hv_b, hmem_b, hws_b⟩ := hok S_body v heb
      have hlen_b : S_body.length = S.length + 1 := by
        have := hext_b.1.symm; simp at this; exact this
      rcases exists_append_singleton_of_length_eq hlen_b with ⟨S_pre, top', hEq, hlen_pre⟩
      subst hEq
      have hpop : stackPop (S_pre ++ [top']) = S_pre := stackPop_append_singleton S_pre top'
      refine ⟨by simp [eval, heb], ?_⟩
      intro S' v' hev
      simp only [eval, heb, hpop, EvalRes.ok.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hext_pop : StackExtends S S_pre := stackExtends_pop_of_push hext_b hlen_pre
      have hS_pre : StackWf S_pre := by
        intro f hf; exact hS_b f (List.mem_append_left [top'] hf)
      have hwf_pre : τ.wfIn S_pre.length := by
        rw [hlen_pre, hd]; exact hwf_out
      have hv_pop : ValWf S_pre v τ := valWf_pop_of_wfIn S_pre top' hv_b hwf_pre
      refine ⟨hext_pop, hS_pre, hv_pop, ?_, ?_⟩
      · intro ρ a f f' hf hf' hlt hnot
        have hlt_s : ρ < S.length := by
          cases h : decide (ρ < S.length)
          · have hge : S.length ≤ ρ := by have := of_decide_eq_false h; omega
            rw [List.getElem?_eq_none hge] at hf; cases hf
          · exact of_decide_eq_true h
        have hf_p : (S ++ [Frame.empty cap])[ρ]? = some f := by
          rw [getElem?_append_left_of_lt S [Frame.empty cap] hlt_s]; exact hf
        have hf'_p : (S_pre ++ [top'])[ρ]? = some f' := by
          rw [getElem?_append_left_of_lt S_pre [top'] (by omega)]; exact hf'
        exact hmem_b ρ a f f' hf_p hf'_p hlt hnot
      · intro ρ a hin
        rcases hws_b ρ a hin with h1 | hfr
        · exact Or.inl h1
        · right
          intro f hf
          have hlt_s : ρ < S.length := by
            cases h : decide (ρ < S.length)
            · have hge : S.length ≤ ρ := by have := of_decide_eq_false h; omega
              rw [List.getElem?_eq_none hge] at hf; cases hf
            · exact of_decide_eq_true h
          exact hfr f (by rw [getElem?_append_left_of_lt S [Frame.empty cap] hlt_s]; exact hf)
  | @tAllocCursor d ρ cap Γ _ hρ =>
    intro S E hd hS _
    have hlt : ρ < S.length := by omega
    cases hf : S[ρ]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hf; omega
    | some f =>
      by_cases hcap : f.used + cap ≤ f.cap
      · refine ⟨by simp [eval, hf, hcap], ?_⟩
        intro S' v hev
        simp only [eval, hf, hcap, ↓reduceIte, EvalRes.ok.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        let f' : Frame := { cap := f.cap, used := f.used + cap, mem := f.mem }
        have hext : StackExtends S (stackSet S ρ f') :=
          stackExtends_set_same_or_grow hf rfl (Nat.le_add_right _ _)
        have hS' : StackWf (stackSet S ρ f') := stackWf_set hS hcap
        refine ⟨hext, hS', ⟨rfl, f', stackSet_getElem?_eq S ρ f' hlt, by omega, rfl, by omega, Nat.le_refl _, hcap⟩, ?_, ?_⟩
        · intro ρ' a g g' hg hg' _ _
          by_cases hEq : ρ = ρ'
          · subst hEq
            rw [hf] at hg; injection hg with hfg; subst hfg
            rw [stackSet_getElem?_eq S ρ f' hlt] at hg'; injection hg' with hfg'; subst hfg'
            rfl
          · rw [stackSet_getElem?_ne S ρ ρ' f' hEq] at hg'
            rw [hg] at hg'; injection hg' with hfg'; subst hfg'; rfl
        · intro ρ' a hin
          rcases hin with ⟨iv, hm, haddr⟩
          simp only [Val.writeSpans, List.mem_singleton] at hm
          subst hm
          rcases haddr with ⟨rfl, hlo, _⟩
          right; intro g hg
          rw [hf] at hg; injection hg with hfg; subst hfg
          exact hlo
      · refine ⟨by simp [eval, hf, hcap], ?_⟩
        intro S' v hev; simp [eval, hf, hcap] at hev
  | @tWriteCursor d ρ cap w Γ Γ₁ Γ₂ eCur eVal hs hw _ _ ihCur ihVal =>
    intro S E hd hS hE
    have ⟨hE1, hE2⟩ := envWf_split hs hE
    have ⟨hsp1, hsp2⟩ := liveWrites_split_sub hs hE
    have ⟨hns1, hok1⟩ := ihCur hd hS hE1
    cases he1 : eval S E eCur with
    | stuck => exact absurd he1 hns1
    | oom =>
      refine ⟨by simp [eval, he1], ?_⟩
      intro S' v hev; simp [eval, he1] at hev
    | ok S₁ vCur =>
      have ⟨hext1, hS₁, hvCur, hmem1, hws1⟩ := hok1 S₁ vCur he1
      cases vCur with
      | vUnit => cases hvCur
      | vInt _ => cases hvCur
      | vPacked _ _ _ => cases hvCur
      | vPair _ _ => cases hvCur
      | vErased => cases hvCur
      | vCursor ρ' start cur lim =>
        rcases hvCur with ⟨rfl, f₁, hf₁, hstartw, hstartcap, hcurlim, hlimu, hucap⟩
        have hd₁ : S₁.length = d := hext1.1.symm.trans hd
        have hE2' : EnvWf S₁ Γ₂ E := envWf_mono_extends hext1 hS₁ hE2
        have ⟨hns2, hok2⟩ := ihVal hd₁ hS₁ hE2'
        cases he2 : eval S₁ E eVal with
        | stuck => exact absurd he2 hns2
        | oom =>
          refine ⟨by simp [eval, he1, he2], ?_⟩
          intro S' v hev; simp [eval, he1, he2] at hev
        | ok S₂ vVal =>
          have ⟨hext2, hS₂, hvVal, hmem2, _⟩ := hok2 S₂ vVal he2
          cases vVal with
          | vUnit => cases hvVal
          | vCursor _ _ _ _ => cases hvVal
          | vPacked _ _ _ => cases hvVal
          | vPair _ _ => cases hvVal
          | vErased => cases hvVal
          | vInt n =>
            rcases hext2.2 ρ' f₁ hf₁ with ⟨f₂, hf₂, _, hused12⟩
            have hwf2 : f₂.used ≤ f₂.cap := hS₂ f₂ (List.mem_of_getElem? hf₂)
            have hcond : cur < lim ∧ lim ≤ f₂.used := ⟨by omega, Nat.le_trans hlimu hused12⟩
            have hlt2 : ρ' < S₂.length := by
              cases h : decide (ρ' < S₂.length)
              · have hge : S₂.length ≤ ρ' := by have := of_decide_eq_false h; omega
                rw [List.getElem?_eq_none hge] at hf₂; cases hf₂
              · exact of_decide_eq_true h
            refine ⟨by simp [eval, he1, he2, hf₂, hcond], ?_⟩
            intro S' v hev
            simp only [eval, he1, he2, hf₂, hcond, and_self, ↓reduceIte, EvalRes.ok.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            let f' : Frame := { cap := f₂.cap, used := f₂.used, mem := memWrite f₂.mem cur n }
            have hext3 : StackExtends S₂ (stackSet S₂ ρ' f') :=
              stackExtends_set_same_or_grow hf₂ rfl (Nat.le_refl _)
            have hS' : StackWf (stackSet S₂ ρ' f') := stackWf_set hS₂ hwf2
            have hmem12 : MemPreserved S S₂ (liveWrites Γ E) :=
              memPreserved_trans hext1 hsp1 (fun ρ a hin => Or.inl (hsp2 ρ a hin)) hmem1 hmem2
            have hcur_in : InSpans ρ' cur [(ρ', cur, lim)] :=
              ⟨(ρ', cur, lim), by simp, rfl, Nat.le_refl _, hcond.1⟩
            refine ⟨stackExtends_trans (stackExtends_trans hext1 hext2) hext3, hS',
                    ⟨rfl, f', stackSet_getElem?_eq S₂ ρ' f' hlt2, by omega, hstartcap, by omega, hcond.2, hwf2⟩,
                    ?_, ?_⟩
            · intro ρ0 a f0 f3 hf0 hf3 hlt0 hnot0
              rcases (stackExtends_trans hext1 hext2).2 ρ0 f0 hf0 with ⟨f2', hf2', _, _⟩
              have h02 : f2'.mem a = f0.mem a := hmem12 ρ0 a f0 f2' hf0 hf2' hlt0 hnot0
              by_cases hEq : ρ' = ρ0
              · subst hEq
                rw [stackSet_getElem?_eq S₂ ρ' f' hlt2] at hf3
                injection hf3 with h3; subst h3
                rw [hf₂] at hf2'; injection hf2' with h2'; subst h2'
                have hne_a : a ≠ cur := by
                  intro hEqA; subst hEqA
                  rcases hws1 ρ' a hcur_in with hin1 | hfr
                  · exact hnot0 (hsp1 ρ' a hin1)
                  · have := hfr f0 hf0; omega
                simp [f', memWrite, hne_a, h02]
              · rw [stackSet_getElem?_ne S₂ ρ' ρ0 f' hEq] at hf3
                rw [hf2'] at hf3; injection hf3 with h3; subst h3
                exact h02
            · intro ρ0 a hin
              rcases hin with ⟨iv, hm, haddr⟩
              simp only [Val.writeSpans, List.mem_singleton] at hm
              subst hm
              rcases haddr with ⟨hρeq, hlo, hhi⟩
              simp only at hρeq hlo hhi
              subst hρeq
              have hin_orig : InSpans ρ' a (Val.vCursor ρ' start cur lim).writeSpans :=
                ⟨(ρ', cur, lim), List.mem_singleton.mpr rfl, rfl, by dsimp; omega, hhi⟩
              rcases hws1 ρ' a hin_orig with hin1 | hfr
              · exact Or.inl (hsp1 ρ' a hin1)
              · exact Or.inr hfr
  | @tSplitCursor d ρ cap w k Γ eCur hk _ ihCur =>
    intro S E hd hS hE
    have ⟨hns, hok⟩ := ihCur hd hS hE
    cases he1 : eval S E eCur with
    | stuck => exact absurd he1 hns
    | oom =>
      refine ⟨by simp [eval, he1], ?_⟩
      intro S' v hev; simp [eval, he1] at hev
    | ok S₁ vCur =>
      have ⟨hext1, hS₁, hvCur, hmem1, hws1⟩ := hok S₁ vCur he1
      cases vCur with
      | vUnit => cases hvCur
      | vInt _ => cases hvCur
      | vPacked _ _ _ => cases hvCur
      | vPair _ _ => cases hvCur
      | vErased => cases hvCur
      | vCursor ρ' start cur lim =>
        rcases hvCur with ⟨rfl, f₁, hf₁, hstartw, hstartcap, hcurlim, hlimu, hucap⟩
        have hcond : cur + k ≤ lim := by omega
        refine ⟨by simp [eval, he1, hcond], ?_⟩
        intro S' v hev
        simp only [eval, he1, hcond, ↓reduceIte, EvalRes.ok.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        refine ⟨hext1, hS₁,
                ⟨⟨rfl, f₁, hf₁, by omega, rfl, by omega, by omega, hucap⟩,
                 ⟨rfl, f₁, hf₁, by omega, by omega, by omega, hlimu, hucap⟩⟩,
                hmem1, ?_⟩
        intro ρ0 a hin
        rcases inSpans_append.mp hin with hl | hr
        · rcases hl with ⟨iv, hm, haddr⟩
          simp only [Val.writeSpans, List.mem_singleton] at hm; subst hm
          rcases haddr with ⟨hρeq, hlo, hhi⟩
          simp only at hρeq hlo hhi
          subst hρeq
          exact hws1 ρ' a ⟨(ρ', cur, lim), List.mem_singleton.mpr rfl, rfl, hlo, by dsimp; omega⟩
        · rcases hr with ⟨iv, hm, haddr⟩
          simp only [Val.writeSpans, List.mem_singleton] at hm; subst hm
          rcases haddr with ⟨hρeq, hlo, hhi⟩
          simp only at hρeq hlo hhi
          subst hρeq
          exact hws1 ρ' a ⟨(ρ', cur, lim), List.mem_singleton.mpr rfl, rfl, by dsimp; omega, hhi⟩
  | @tSealCursor d ρ cap w Γ eCur _ ihCur =>
    intro S E hd hS hE
    have ⟨hns, hok⟩ := ihCur hd hS hE
    cases he1 : eval S E eCur with
    | stuck => exact absurd he1 hns
    | oom =>
      refine ⟨by simp [eval, he1], ?_⟩
      intro S' v hev; simp [eval, he1] at hev
    | ok S₁ vCur =>
      have ⟨hext1, hS₁, hvCur, hmem1, _⟩ := hok S₁ vCur he1
      cases vCur with
      | vUnit => cases hvCur
      | vInt _ => cases hvCur
      | vPacked _ _ _ => cases hvCur
      | vPair _ _ => cases hvCur
      | vErased => cases hvCur
      | vCursor ρ' start cur lim =>
        rcases hvCur with ⟨rfl, f₁, hf₁, hstartw, hstartcap, hcurlim, hlimu, hucap⟩
        have hcond : start ≤ cur ∧ cur ≤ lim := ⟨by omega, hcurlim⟩
        refine ⟨by simp [eval, he1, hcond], ?_⟩
        intro S' v hev
        simp only [eval, he1, hcond, and_self, ↓reduceIte, EvalRes.ok.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        exact ⟨hext1, hS₁, ⟨rfl, by omega, f₁, hf₁, by omega, hucap⟩, hmem1,
               fun _ _ hin => absurd hin (inSpans_nil _ _)⟩
  | @tReadPacked d ρ len off Γ eRef hoff _ ihRef =>
    intro S E hd hS hE
    have ⟨hns, hok⟩ := ihRef hd hS hE
    cases he1 : eval S E eRef with
    | stuck => exact absurd he1 hns
    | oom =>
      refine ⟨by simp [eval, he1], ?_⟩
      intro S' v hev; simp [eval, he1] at hev
    | ok S₁ vRef =>
      have ⟨hext1, hS₁, hvRef, hmem1, _⟩ := hok S₁ vRef he1
      cases vRef with
      | vUnit => cases hvRef
      | vInt _ => cases hvRef
      | vCursor _ _ _ _ => cases hvRef
      | vPair _ _ => cases hvRef
      | vErased => cases hvRef
      | vPacked ρ' start len' =>
        rcases hvRef with ⟨rfl, rfl, f₁, hf₁, hle, _⟩
        have hcond : off < len' ∧ start + len' ≤ f₁.used := ⟨hoff, hle⟩
        refine ⟨by simp [eval, he1, hf₁, hcond], ?_⟩
        intro S' v hev
        simp only [eval, he1, hf₁, hcond, and_self, ↓reduceIte, EvalRes.ok.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        exact ⟨hext1, hS₁, trivial, hmem1,
               fun _ _ hin => absurd hin (inSpans_nil _ _)⟩

/-- **Sealed-Slice Immutability (`sealed_slice_immutability`):**
    Any well-formed sealed `vPacked ρ start len` whose span `[start, start + len)`
    is disjoint from the live writable cursor tails in `(Γ, E)` is **bit-for-bit
    immutable** across evaluation of ANY well-typed expression `e`. -/
theorem sealed_slice_immutability {d : Nat} {Γ : Ctx} {e : Expr} {τ : Ty}
    (ht : HasType d Γ e τ)
    {S S' : RegionStack} {E : List Val} {v : Val}
    (hd : S.length = d) (hS : StackWf S) (hE : EnvWf S Γ E)
    (hev : eval S E e = .ok S' v)
    {ρ start len : Nat} {f f' : Frame}
    (hf : S[ρ]? = some f) (hf' : S'[ρ]? = some f')
    (hbnd : start + len ≤ f.used)
    (hdisj : ∀ off, off < len → ¬ InSpans ρ (start + off) (liveWrites Γ E)) :
    ∀ off, off < len → f'.mem (start + off) = f.mem (start + off) := by
  have ⟨_, hok⟩ := type_soundness ht hd hS hE
  have ⟨_, _, _, hmem, _⟩ := hok S' v hev
  intro off hoff
  exact hmem ρ (start + off) f f' hf hf' (by omega) (hdisj off hoff)

/-- **Disjoint-Cursor Non-Interference (`disjoint_cursor_noninterference`):**
    Any live cursor `[start, lim)` in frame `ρ` whose interval is disjoint from
    `liveWrites Γ E` (e.g., owned by the other side of a `CtxSplit`) has its
    entire memory interval untouched AND remains strictly disjoint from every
    writable cursor span returned inside `v`. -/
theorem disjoint_cursor_noninterference {d : Nat} {Γ : Ctx} {e : Expr} {τ : Ty}
    (ht : HasType d Γ e τ)
    {S S' : RegionStack} {E : List Val} {v : Val}
    (hd : S.length = d) (hS : StackWf S) (hE : EnvWf S Γ E)
    (hev : eval S E e = .ok S' v)
    {ρ start lim : Nat} {f f' : Frame}
    (hf : S[ρ]? = some f) (hf' : S'[ρ]? = some f')
    (hbnd : lim ≤ f.used)
    (hdisj : ∀ a, start ≤ a → a < lim → ¬ InSpans ρ a (liveWrites Γ E)) :
    (∀ a, start ≤ a → a < lim → f'.mem a = f.mem a) ∧
    (∀ a, start ≤ a → a < lim → ¬ InSpans ρ a v.writeSpans) := by
  have ⟨_, hok⟩ := type_soundness ht hd hS hE
  have ⟨_, _, _, hmem, hws⟩ := hok S' v hev
  refine ⟨?_, ?_⟩
  · intro a hlo hhi
    exact hmem ρ a f f' hf hf' (by omega) (hdisj a hlo hhi)
  · intro a hlo hhi hin
    rcases hws ρ a hin with hinG | hfr
    · exact hdisj a hlo hhi hinG
    · have := hfr f hf; omega

/-- **Memory Isolation of Single-Word Cursor Write (`writeCursor_frame_isolation`):**
    Updating frame `ρ` at address `cur` leaves every other frame `ρ' ≠ ρ`
    identical, and leaves every address `a ≠ cur` inside frame `ρ` identical. -/
theorem writeCursor_frame_isolation (S : RegionStack) (ρ cur : Nat) (f : Frame) (val : Int)
    (hρ : ρ < S.length) (_hf : S[ρ]? = some f) :
    let f' : Frame := { cap := f.cap, used := f.used, mem := memWrite f.mem cur val }
    let S' := stackSet S ρ f'
    (∀ ρ', ρ' ≠ ρ → S'[ρ']? = S[ρ']?) ∧
    (∀ a, a ≠ cur → ∀ g, S'[ρ]? = some g → g.mem a = f.mem a) := by
  refine ⟨?_, ?_⟩
  · intro ρ' hne
    exact stackSet_getElem?_ne S ρ ρ' _ (Ne.symm hne)
  · intro a hne g hg
    have hset : (stackSet S ρ { cap := f.cap, used := f.used, mem := memWrite f.mem cur val })[ρ]? =
        some { cap := f.cap, used := f.used, mem := memWrite f.mem cur val } :=
      stackSet_getElem?_eq S ρ _ hρ
    rw [hset] at hg
    injection hg with heq
    subst heq
    simp [memWrite, hne]

-- ============================================================================
-- SECTION 6: Canonical Negative Soundness Theorems (Compile-Time Rejection)
-- ============================================================================

/-- 1. Escaping a packed value allocated in inner region `d` out of `letRegion`
       is provably untypable. -/
theorem ill_typed_region_escape_packed (d cap len : Nat) (Γ : Ctx) (body : Expr) :
    ¬ HasType d Γ (.letRegion cap body) (.packed d len) := by
  intro ht
  cases ht with
  | tLetRegion _ hwf => exact escape_packed_not_wf d len hwf

/-- 2. Escaping a linear write cursor allocated in inner region `d` out of
       `letRegion` is provably untypable. -/
theorem ill_typed_region_escape_cursor (d cap cap' w : Nat) (Γ : Ctx) (body : Expr) :
    ¬ HasType d Γ (.letRegion cap body) (.cursor d cap' w) := by
  intro ht
  cases ht with
  | tLetRegion _ hwf => exact escape_cursor_not_wf d cap' w hwf

/-- 3. Duplicating a linear (`1`) cursor `(var 0, var 0)` is provably untypable. -/
theorem ill_typed_linear_duplication (d ρ cap w : Nat) (τ : Ty) :
    ¬ HasType d [(.one, .cursor ρ cap w)] (.pair (.var 0) (.var 0)) τ := by
  intro ht
  cases ht with
  | tPair hs ht1 ht2 =>
    have hsplit := ctxSplit_linear_exclusive hs (i := 0) (τ := .cursor ρ cap w) rfl
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases ht2 with
      | tVar hu _ =>
        cases hu with
        | here hπ _ =>
          simp at h2
          rcases h2 with ⟨rfl, _⟩
          rcases hπ with h | h <;> cases h
    · cases ht1 with
      | tVar hu _ =>
        cases hu with
        | here hπ _ =>
          simp at h1
          rcases h1 with ⟨rfl, _⟩
          rcases hπ with h | h <;> cases h

/-- 4. Silently dropping a linear (`1`) cursor without consuming/sealing it is
       provably untypable. -/
theorem ill_typed_linear_drop (d ρ cap w : Nat) (n : Int) (τ : Ty) :
    ¬ HasType d [(.one, .cursor ρ cap w)] (.lit n) τ := by
  intro ht
  cases ht with
  | tLit hdisc =>
    have h := hdisc (.one, .cursor ρ cap w) (by simp)
    exact h

/-- 5. Using an erased (`0`-multiplicity) variable at runtime is provably untypable. -/
theorem ill_typed_erased_use (d : Nat) (τ₀ τ : Ty) :
    ¬ HasType d [(.zero, τ₀)] (.var 0) τ := by
  intro ht
  cases ht with
  | tVar hu _ =>
    cases hu with
    | here hπ _ =>
      rcases hπ with h | h <;> cases h

/-- 6. Overflowing a bounded cursor (`written = cap`) on `writeCursor` is
       provably untypable. -/
theorem ill_typed_cursor_overflow (d ρ cap : Nat) (Γ : Ctx) (eCur eVal : Expr) :
    ¬ HasType d Γ (.writeCursor eCur eVal) (.cursor ρ cap (cap + 1)) := by
  intro ht
  cases ht with
  | tWriteCursor _ hw _ _ => omega

/-- 7. Promoting a newly allocated linear cursor to `ω` (`many`) via `letVal`
       is provably untypable. -/
theorem ill_typed_linear_promote_many (d ρ cap : Nat) (Γ : Ctx) (body : Expr) (τ : Ty) :
    ¬ HasType d Γ (.letVal (.allocCursor ρ cap) .many body) τ := by
  intro ht
  cases ht with
  | tLetVal _ hallow ht1 _ =>
    cases ht1 with
    | tAllocCursor _ _ =>
      have h := hallow rfl
      cases h

/-- 8. Silently dropping a newly allocated linear cursor via an erased `0`-binding
       `letVal (allocCursor ρ cap) .zero body` is provably untypable. -/
theorem ill_typed_linear_drop_via_zero_let (d ρ cap : Nat) (Γ : Ctx) (body : Expr) (τ : Ty) :
    ¬ HasType d Γ (.letVal (.allocCursor ρ cap) .zero body) τ := by
  intro ht
  cases ht with
  | tLetVal _ hallow ht1 _ =>
    cases ht1 with
    | tAllocCursor _ _ =>
      have h := hallow rfl
      cases h

/-- 9. Silently swallowing an existing linear cursor from `Γ` into an erased `0`
       `letVal` binding (`let _ :_0 Packed = sealCursor c in lit 0`) is provably
       untypable because `cbvScale .zero = .zero` forces `Γ₂` to retain `1` on `c`. -/
theorem ill_typed_linear_swallow_via_zero_let (d ρ cap w : Nat) (n : Int) (τ : Ty) :
    ¬ HasType d [(.one, .cursor ρ cap w)]
        (.letVal (.sealCursor (.var 0)) .zero (.lit n)) τ := by
  intro ht
  cases ht with
  | @tLetVal _ _ Γ₁ Γ₂ _ _ _ _ _ hs _ _ ht2 =>
    cases Γ₁ with
    | nil =>
      simp [cbvScale, ctxScale] at hs
      cases hs
    | cons p tl =>
      cases p with
      | mk π₀ τ₀ =>
        simp [cbvScale, ctxScale, Mult.mul] at hs
        cases hs with
        | cons hadd _ =>
          rw [mult_zero_add] at hadd
          subst hadd
          cases ht2 with
          | tLit hdisc =>
            have h := hdisc (.one, .cursor ρ cap w) (by simp)
            exact h

-- ============================================================================
-- SECTION 7: End-to-End Positive DPS Witness (Caller Frame + Inner Scratch)
-- ============================================================================

/-- Concrete DPS program at stack depth `d = 1` (caller frame `0`):
    1. Allocate linear cursor `c :_1 Cursor 0 2 0` inside caller's frame `0`.
    2. Enter `letRegion 8 (...)` pushing temporary scratch frame `1`:
       - Allocate scratch cursor `s :_1 Cursor 1 1 0`, write `42`, seal to `ps :_ω Packed 1 1`.
       - Read `42` from scratch `ps`, write it into caller's cursor `c` (`0`),
         then write `99` into caller's cursor `c` (`0`), returning `c' :_1 Cursor 0 2 2`.
    3. Exit `letRegion` (`O(1)` pop of scratch frame `1`! `c'` survives because `0 < 1`!).
    4. Seal `c'` into shareable `h :_ω Packed 0 2`.
    5. Reuse `h` twice (`ω`) to return `(readPacked h 0, readPacked h 1) = (42, 99)`! -/
def dpsCallerExample : Expr :=
  .letVal (.allocCursor 0 2) .one
    (.letVal
      (.letRegion 8
        (.letVal (.sealCursor (.writeCursor (.allocCursor 1 1) (.lit 42))) .many
          (.writeCursor
            (.writeCursor (.var 1) (.readPacked (.var 0) 0))
            (.lit 99))))
      .one
      (.letVal (.sealCursor (.var 0)) .many
        (.pair (.readPacked (.var 0) 0) (.readPacked (.var 0) 1))))

theorem dps_caller_frame_example_well_typed :
    HasType 1 [] dpsCallerExample (.pair .int .int) := by
  unfold dpsCallerExample
  refine .tLetVal (Γ₁ := []) .nil (by intro _; rfl)
    (.tAllocCursor (by intro _ h; cases h) (by omega)) ?_
  refine .tLetVal (Γ₁ := [(.one, .cursor 0 2 0)]) (τ₁ := .cursor 0 2 2)
    (.cons (π₁ := .one) (π₂ := .zero) rfl .nil)
    (by intro _; rfl) ?_ ?_
  · -- Inner `letRegion 8 (...) : Cursor 0 2 2` (non-escaping: `0 < 1`!)
    refine .tLetRegion ?_ ⟨by omega, by omega⟩
    refine .tLetVal (Γ₁ := [(.zero, .cursor 0 2 0)]) (τ₁ := .packed 1 1)
      (.cons (π₁ := .zero) (π₂ := .one) rfl .nil)
      (by intro h; cases h) ?_ ?_
    · -- Scratch allocation + write + seal inside region `1`
      refine .tSealCursor (cap := 1) ?_
      refine .tWriteCursor (.cons (π₁ := .zero) (π₂ := .zero) rfl .nil) (by omega)
        (.tAllocCursor (by intro p hp; simp at hp; subst hp; trivial) (by omega))
        (.tLit (by intro p hp; simp at hp; subst hp; trivial))
    · -- Write scratch value + `99` into caller's cursor `var 1` (region `0`)
      refine .tWriteCursor
        (.cons (π₁ := .many) (π₂ := .zero) rfl (.cons (π₁ := .one) (π₂ := .zero) rfl .nil))
        (by omega) ?_
        (.tLit (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> trivial))
      refine .tWriteCursor
        (.cons (π₁ := .zero) (π₂ := .many) rfl (.cons (π₁ := .one) (π₂ := .zero) rfl .nil))
        (by omega) ?_ ?_
      · exact .tVar (.there trivial (.here (Or.inl rfl) (by intro _ h; cases h))) ⟨by omega, by omega⟩
      · refine .tReadPacked (ρ := 1) (len := 1) (by omega) ?_
        exact .tVar (.here (Or.inr rfl) (by intro p hp; simp at hp; subst hp; trivial)) (by simp [Ty.wfIn])
  · -- Seal `c'` into `h :_ω Packed 0 2`, then share `h` across both pair branches!
    refine .tLetVal (Γ₁ := [(.one, .cursor 0 2 2), (.zero, .cursor 0 2 0)]) (τ₁ := .packed 0 2)
      (.cons (π₁ := .one) (π₂ := .zero) rfl (.cons (π₁ := .zero) (π₂ := .zero) rfl .nil))
      (by intro h; cases h) ?_ ?_
    · exact .tSealCursor (cap := 2)
        (.tVar (.here (Or.inl rfl) (by intro p hp; simp at hp; subst hp; trivial))
        ⟨by omega, by omega⟩)
    · refine .tPair
        (.cons (π₁ := .many) (π₂ := .many) rfl
          (.cons (π₁ := .zero) (π₂ := .zero) rfl
            (.cons (π₁ := .zero) (π₂ := .zero) rfl .nil))) ?_ ?_
      · refine .tReadPacked (ρ := 0) (len := 2) (by omega) ?_
        exact .tVar (.here (Or.inr rfl) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> trivial))
          (by simp [Ty.wfIn])
      · refine .tReadPacked (ρ := 0) (len := 2) (by omega) ?_
        exact .tVar (.here (Or.inr rfl) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> trivial))
          (by simp [Ty.wfIn])

/-- Executing `dpsCallerExample` on a single 4-word caller stack frame produces
    exact `(42, 99)` with stack depth `1` (scratch frame popped in `O(1)`). -/
theorem dps_caller_frame_example_evals_cleanly :
    ∃ S', eval [Frame.empty 4] [] dpsCallerExample =
      .ok S' (.vPair (.vInt 42) (.vInt 99)) ∧ S'.length = 1 := by
  refine ⟨[{ cap := 4, used := 2, mem := memWrite (memWrite (fun _ => 0) 0 42) 1 99 }], ?_, rfl⟩
  rfl

/-- Concrete QTT erasure regression witness: after writing `42` and sealing `p`,
    an erased `0`-binding referencing the already-consumed cursor `c` (`var 2`)
    with `writeCursor c 666` is statically valid under `0 · Γ₁ + Γ₂` AND
    genuinely erased at runtime so `p[0]` remains `42` (zero corruption!). -/
def erasedZeroLetExample : Expr :=
  .letVal (.allocCursor 0 2) .one
    (.letVal (.writeCursor (.var 0) (.lit 42)) .one
      (.letVal (.sealCursor (.var 0)) .many
        (.letVal (.sealCursor (.writeCursor (.var 2) (.lit 666))) .zero
          (.readPacked (.var 1) 0))))

theorem zero_let_cannot_corrupt_sealed :
    ∃ S', eval [Frame.empty 4] [] erasedZeroLetExample = .ok S' (.vInt 42) ∧
      (∀ f, S'[0]? = some f → f.mem 0 = 42) := by
  refine ⟨[{ cap := 4, used := 2, mem := memWrite (fun _ => 0) 0 42 }], rfl, ?_⟩
  intro f hf
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
  subst hf
  rfl

-- ============================================================================
-- SECTION 8: Algorithmic Leftover-Context Typechecker & Machine-Checked
--            Soundness + Completeness Equivalence (`typecheckProg_iff_hasType`)
-- ============================================================================

def tyWfInB (d : Nat) : Ty → Bool
  | .unit           => true
  | .int            => true
  | .cursor ρ cap w => decide (ρ < d) && decide (w ≤ cap)
  | .packed ρ _     => decide (ρ < d)
  | .pair τ₁ τ₂     => tyWfInB d τ₁ && tyWfInB d τ₂

theorem tyWfInB_iff (d : Nat) : ∀ (τ : Ty), tyWfInB d τ = true ↔ τ.wfIn d
  | .unit => by simp [tyWfInB, Ty.wfIn]
  | .int => by simp [tyWfInB, Ty.wfIn]
  | .cursor ρ cap w => by simp [tyWfInB, Ty.wfIn]
  | .packed ρ len => by simp [tyWfInB, Ty.wfIn]
  | .pair τ₁ τ₂ => by
      simp [tyWfInB, Ty.wfIn, tyWfInB_iff d τ₁, tyWfInB_iff d τ₂]

def multDiscardableB : Mult → Bool
  | .zero => true
  | .one  => false
  | .many => true

theorem multDiscardableB_iff (π : Mult) : multDiscardableB π = true ↔ π.discardable := by
  cases π <;> simp [multDiscardableB, Mult.discardable]

def ctxDiscardableB : Ctx → Bool
  | []           => true
  | (π, _) :: tl => multDiscardableB π && ctxDiscardableB tl

theorem ctxDiscardableB_iff (Γ : Ctx) : ctxDiscardableB Γ = true ↔ CtxDiscardable Γ := by
  induction Γ with
  | nil => simp [ctxDiscardableB, CtxDiscardable]
  | cons p tl ih =>
    cases p with
    | mk π τ =>
      simp only [ctxDiscardableB, Bool.and_eq_true, multDiscardableB_iff, ih]
      constructor
      · intro ⟨h1, h2⟩ q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hmem
        · exact h1
        · exact h2 q hmem
      · intro h
        exact ⟨h (π, τ) (by simp), fun q hq => h q (by simp [hq])⟩

def multAllowedB (π : Mult) (τ : Ty) : Bool :=
  !τ.isLinear || decide (π = .one)

theorem multAllowedB_iff (π : Mult) (τ : Ty) : multAllowedB π τ = true ↔ MultAllowed π τ := by
  unfold multAllowedB MultAllowed
  cases h : τ.isLinear <;> simp

def ctxMany (Γ : Ctx) : Ctx :=
  Γ.map (fun p => (.many, p.2))

/-- Pointwise multiplicity order `Γ₁ ≤ Γ₂` on same-typed contexts. -/
inductive CtxLe : Ctx → Ctx → Prop where
  | nil : CtxLe [] []
  | cons {π₁ π₂ : Mult} {τ : Ty} {Γ₁ Γ₂ : Ctx} :
      Mult.le π₁ π₂ →
      CtxLe Γ₁ Γ₂ →
      CtxLe ((π₁, τ) :: Γ₁) ((π₂, τ) :: Γ₂)

private theorem ctxLe_refl (Γ : Ctx) : CtxLe Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons p tl ih =>
    cases p with
    | mk π τ => exact .cons (mult_le_refl π) ih

private theorem ctxLe_trans {Γ₁ Γ₂ Γ₃ : Ctx} (h12 : CtxLe Γ₁ Γ₂) (h23 : CtxLe Γ₂ Γ₃) :
    CtxLe Γ₁ Γ₃ := by
  induction h12 generalizing Γ₃ with
  | nil => cases h23; exact .nil
  | cons hle _ ih =>
    cases h23 with
    | cons hle2 htl2 => exact .cons (mult_le_trans hle hle2) (ih htl2)

private theorem ctxLe_ctxMany (Γ : Ctx) : CtxLe Γ (ctxMany Γ) := by
  induction Γ with
  | nil => exact .nil
  | cons p tl ih =>
    cases p with
    | mk π τ =>
      refine .cons ?_ ih
      cases π <;> trivial

private theorem ctxSplit_same_types_ctxMany {Γ Γ₁ Γ₂ : Ctx}
    (hs : CtxSplit Γ (ctxZero Γ₁) Γ₂) :
    ctxMany Γ₁ = ctxMany Γ := by
  induction Γ₁ generalizing Γ Γ₂ with
  | nil =>
    cases hs; rfl
  | cons p tl ih =>
    cases p with
    | mk π₀ τ₀ =>
      simp only [ctxZero, List.map_cons] at hs
      cases hs with
      | cons _ htl =>
        simp only [ctxMany, List.map_cons]
        exact congrArg _ (ih htl)

private theorem ctxDiscardable_of_le {Γ₁ Γ₂ : Ctx}
    (hle : CtxLe Γ₁ Γ₂) (hd : CtxDiscardable Γ₁) : CtxDiscardable Γ₂ := by
  induction hle with
  | nil => intro _ hm; cases hm
  | @cons π₁ π₂ τ _ _ hπ _ ih =>
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hm
    · have h1 : π₁.discardable := hd (π₁, τ) (by simp)
      cases π₁ <;> cases π₂ <;> simp_all [Mult.le, Mult.discardable]
    · exact ih (fun r hr => hd r (by simp [hr])) q hm

private theorem ctxUseVar_of_le {Γ₁ Γ₂ : Ctx} {idx : Nat} {τ : Ty}
    (hle : CtxLe Γ₁ Γ₂) (hu : CtxUseVar Γ₁ idx τ) : CtxUseVar Γ₂ idx τ := by
  induction hu generalizing Γ₂ with
  | @here π _ _ hπ hd =>
    cases hle with
    | @cons _ π₂ _ _ _ hle1 htl =>
      refine .here ?_ (ctxDiscardable_of_le htl hd)
      rcases hπ with rfl | rfl <;> cases π₂ <;> simp_all [Mult.le]
  | @there π _ _ _ _ hd _ ih =>
    cases hle with
    | @cons _ π₂ _ _ _ hle1 htl =>
      refine .there ?_ (ih htl)
      cases π <;> cases π₂ <;> simp_all [Mult.le, Mult.discardable]

private theorem ctxZero_ctxMany (Γ : Ctx) : ctxZero (ctxMany Γ) = ctxZero Γ := by
  induction Γ with
  | nil => rfl
  | cons p tl ih =>
    cases p with
    | mk π τ =>
      simp only [ctxZero, ctxMany, List.map_cons]
      exact congrArg _ ih

private theorem ctxLe_ctxMany_of_le {Γ₁ Γ₂ : Ctx} (hle : CtxLe Γ₁ Γ₂) :
    CtxLe (ctxMany Γ₁) (ctxMany Γ₂) := by
  induction hle with
  | nil => exact .nil
  | cons _ _ ih => exact .cons trivial ih

private theorem ctxSplit_weaken_le {Γ₁ Γ₂ Γa Γb : Ctx}
    (hle : CtxLe Γ₁ Γ₂) (hs : CtxSplit Γ₁ Γa Γb) :
    ∃ Γa' Γb', CtxSplit Γ₂ Γa' Γb' ∧ CtxLe Γa Γa' ∧ CtxLe Γb Γb' := by
  induction hs generalizing Γ₂ with
  | nil =>
    cases hle
    exact ⟨[], [], .nil, .nil, .nil⟩
  | @cons π πa πb τ _ _ _ hadd _ ih =>
    cases hle with
    | @cons _ π₂ _ _ _ hle1 htl =>
      rcases ih htl with ⟨Γa', Γb', hs', ha', hb'⟩
      cases π₂ with
      | zero =>
        have hEq : π = .zero := by cases π <;> simp_all [Mult.le]
        subst hEq
        exact ⟨(πa, τ) :: Γa', (πb, τ) :: Γb', .cons hadd hs',
               .cons (mult_le_refl _) ha', .cons (mult_le_refl _) hb'⟩
      | one =>
        have hEq : π = .one := by cases π <;> simp_all [Mult.le]
        subst hEq
        exact ⟨(πa, τ) :: Γa', (πb, τ) :: Γb', .cons hadd hs',
               .cons (mult_le_refl _) ha', .cons (mult_le_refl _) hb'⟩
      | many =>
        refine ⟨(.many, τ) :: Γa', (.many, τ) :: Γb', .cons rfl hs',
                .cons ?_ ha', .cons ?_ hb'⟩
        · cases πa <;> trivial
        · cases πb <;> trivial

private theorem ctxSplit_of_le_rem {Γ₁ Γ₂ Γu Γrem : Ctx}
    (hle : CtxLe Γ₁ Γ₂) (hs : CtxSplit Γ₁ Γu Γrem) :
    ∃ Γrem', CtxSplit Γ₂ Γu Γrem' ∧ CtxLe Γrem Γrem' := by
  induction hs generalizing Γ₂ with
  | nil =>
    cases hle
    exact ⟨[], .nil, .nil⟩
  | @cons π πu πr τ _ _ _ hadd _ ih =>
    cases hle with
    | @cons _ π₂ _ _ _ hle1 htl =>
      rcases ih htl with ⟨Γrem', hs', hr'⟩
      cases π₂ with
      | zero =>
        have hEq : π = .zero := by cases π <;> simp_all [Mult.le]
        subst hEq
        exact ⟨(πr, τ) :: Γrem', .cons hadd hs', .cons (mult_le_refl _) hr'⟩
      | one =>
        have hEq : π = .one := by cases π <;> simp_all [Mult.le]
        subst hEq
        exact ⟨(πr, τ) :: Γrem', .cons hadd hs', .cons (mult_le_refl _) hr'⟩
      | many =>
        refine ⟨(.many, τ) :: Γrem', .cons ?_ hs', .cons ?_ hr'⟩
        · cases πu <;> rfl
        · cases πr <;> trivial

private theorem ctxSplit_assoc_left {Γ Γ₁₂ Γ₁ Γ₂ Γ₃ : Ctx}
    (h1 : CtxSplit Γ Γ₁₂ Γ₃) (h2 : CtxSplit Γ₁₂ Γ₁ Γ₂) :
    ∃ Γ₂₃, CtxSplit Γ Γ₁ Γ₂₃ ∧ CtxSplit Γ₂₃ Γ₂ Γ₃ := by
  induction h1 generalizing Γ₁ Γ₂ with
  | nil =>
    cases h2
    exact ⟨[], .nil, .nil⟩
  | @cons π π₁₂ π₃ τ _ _ _ hadd1 _ ih =>
    cases h2 with
    | @cons _ π₁ π₂ _ _ _ _ hadd2 htl2 =>
      rcases ih htl2 with ⟨Γ₂₃, hs1, hs2⟩
      refine ⟨(π₂.add π₃, τ) :: Γ₂₃, .cons ?_ hs1, .cons rfl hs2⟩
      rw [hadd1, hadd2, mult_add_assoc]

private theorem ctxSplit_assoc_right {Γ Γ₁ Γ₂₃ Γ₂ Γ₃ : Ctx}
    (h1 : CtxSplit Γ Γ₁ Γ₂₃) (h2 : CtxSplit Γ₂₃ Γ₂ Γ₃) :
    ∃ Γ₁₂, CtxSplit Γ Γ₁₂ Γ₃ ∧ CtxSplit Γ₁₂ Γ₁ Γ₂ := by
  have ⟨Γ₂₁, hs1, hs2⟩ := ctxSplit_assoc_left (ctxSplit_comm h1) (ctxSplit_comm h2)
  exact ⟨Γ₂₁, ctxSplit_comm hs1, ctxSplit_comm hs2⟩

/-- Upward monotonicity of `HasType` under `CtxLe` (`0 ≤ ω`, `1 ≤ ω`, `x ≤ x`). -/
theorem hasType_weaken_le {d : Nat} {Γ₁ Γ₂ : Ctx} {e : Expr} {τ : Ty}
    (hle : CtxLe Γ₁ Γ₂) (ht : HasType d Γ₁ e τ) : HasType d Γ₂ e τ := by
  induction ht generalizing Γ₂ with
  | tUnit hd => exact .tUnit (ctxDiscardable_of_le hle hd)
  | tLit hd => exact .tLit (ctxDiscardable_of_le hle hd)
  | tVar hu hwf => exact .tVar (ctxUseVar_of_le hle hu) hwf
  | tPair hs _ _ ih1 ih2 =>
    rcases ctxSplit_weaken_le hle hs with ⟨Γa', Γb', hs', ha', hb'⟩
    exact .tPair hs' (ih1 ha') (ih2 hb')
  | @tLetVal _ Γ0 Γa Γb _ _ π τ₁ _ hs hallow ht1 _ ih1 ih2 =>
    cases π with
    | zero =>
      simp only [cbvScale, ctxScale_zero] at hs
      have hEq : Γb = Γ0 := ctxSplit_zero_left_eq hs
      cases hEq
      have hmany : ctxMany Γa = ctxMany Γ0 := ctxSplit_same_types_ctxMany hs
      have hle_a : CtxLe Γa (ctxMany Γ₂) := by
        have h1 : CtxLe Γa (ctxMany Γa) := ctxLe_ctxMany Γa
        rw [hmany] at h1
        exact ctxLe_trans h1 (ctxLe_ctxMany_of_le hle)
      exact .tLetVal (Γ₁ := ctxMany Γ₂)
        (by simp only [cbvScale, ctxScale_zero, ctxZero_ctxMany]; exact ctxSplit_zero_left Γ₂)
        hallow (ih1 hle_a) (ih2 (.cons (mult_le_refl _) hle))
    | one =>
      simp only [cbvScale, ctxScale_one] at hs
      rcases ctxSplit_weaken_le hle hs with ⟨Γa', Γb', hs', ha', hb'⟩
      exact .tLetVal (by simp only [cbvScale, ctxScale_one]; exact hs') hallow
        (ih1 ha') (ih2 (.cons (mult_le_refl _) hb'))
    | many =>
      simp only [cbvScale, ctxScale_one] at hs
      rcases ctxSplit_weaken_le hle hs with ⟨Γa', Γb', hs', ha', hb'⟩
      exact .tLetVal (by simp only [cbvScale, ctxScale_one]; exact hs') hallow
        (ih1 ha') (ih2 (.cons (mult_le_refl _) hb'))
  | @tLetPair _ Γ0 Γa Γb _ _ π₁ π₂ τ₁ τ₂ _ hs ha1 ha2 ht1 _ ih1 ih2 =>
    cases hsc : cbvScale (π₁.add π₂) with
    | zero =>
      rw [hsc, ctxScale_zero] at hs
      have hEq : Γb = Γ0 := ctxSplit_zero_left_eq hs
      cases hEq
      have hmany : ctxMany Γa = ctxMany Γ0 := ctxSplit_same_types_ctxMany hs
      have hle_a : CtxLe Γa (ctxMany Γ₂) := by
        have h1 : CtxLe Γa (ctxMany Γa) := ctxLe_ctxMany Γa
        rw [hmany] at h1
        exact ctxLe_trans h1 (ctxLe_ctxMany_of_le hle)
      exact .tLetPair (Γ₁ := ctxMany Γ₂)
        (by rw [hsc, ctxScale_zero, ctxZero_ctxMany]; exact ctxSplit_zero_left Γ₂)
        ha1 ha2 (ih1 hle_a) (ih2 (.cons (mult_le_refl _) (.cons (mult_le_refl _) hle)))
    | many => cases h : π₁.add π₂ <;> simp [cbvScale, h] at hsc
    | one =>
      rw [hsc, ctxScale_one] at hs
      rcases ctxSplit_weaken_le hle hs with ⟨Γa', Γb', hs', ha', hb'⟩
      exact .tLetPair (by rw [hsc, ctxScale_one]; exact hs') ha1 ha2
        (ih1 ha') (ih2 (.cons (mult_le_refl _) (.cons (mult_le_refl _) hb')))
  | tLetRegion _ hwf ih => exact .tLetRegion (ih hle) hwf
  | tAllocCursor hd hρ => exact .tAllocCursor (ctxDiscardable_of_le hle hd) hρ
  | tWriteCursor hs hw _ _ ih1 ih2 =>
    rcases ctxSplit_weaken_le hle hs with ⟨Γa', Γb', hs', ha', hb'⟩
    exact .tWriteCursor hs' hw (ih1 ha') (ih2 hb')
  | tSplitCursor hk _ ih => exact .tSplitCursor hk (ih hle)
  | tSealCursor _ ih => exact .tSealCursor (ih hle)
  | tReadPacked hoff _ ih => exact .tReadPacked hoff (ih hle)

/-- Algorithmic single-variable consumption matching C11 `ZC_EXPR_VAR`. -/
def ctxConsumeVar (d : Nat) : Ctx → Nat → Option (Ty × Ctx)
  | [], _ => none
  | (.zero, _) :: _, 0 => none
  | (.one, τ) :: tl, 0 =>
      if tyWfInB d τ then some (τ, (.zero, τ) :: tl) else none
  | (.many, τ) :: tl, 0 =>
      if tyWfInB d τ then some (τ, (.many, τ) :: tl) else none
  | p :: tl, idx + 1 =>
      match ctxConsumeVar d tl idx with
      | some (τ, tl') => some (τ, p :: tl')
      | none          => none

private theorem ctxConsumeVar_sound {d : Nat} {Γ Γ_out : Ctx} {idx : Nat} {τ : Ty}
    (h : ctxConsumeVar d Γ idx = some (τ, Γ_out)) :
    ∃ Γ_u, CtxSplit Γ Γ_u Γ_out ∧ CtxUseVar Γ_u idx τ ∧ τ.wfIn d := by
  induction Γ generalizing idx Γ_out with
  | nil => simp [ctxConsumeVar] at h
  | cons p tl ih =>
    cases p with
    | mk π τ₀ =>
      cases idx with
      | zero =>
        cases π with
        | zero => simp [ctxConsumeVar] at h
        | one =>
          simp only [ctxConsumeVar] at h
          split at h
          · rename_i hwf
            injection h with hpair
            injection hpair with hτ hΓ
            subst hτ; subst hΓ
            exact ⟨(.one, τ₀) :: ctxZero tl,
                   .cons rfl (ctxSplit_zero_left tl),
                   .here (Or.inl rfl) (by intro q hq; simp [ctxZero] at hq; rcases hq with ⟨_, _, _, rfl⟩; trivial),
                   (tyWfInB_iff d τ₀).mp hwf⟩
          · cases h
        | many =>
          simp only [ctxConsumeVar] at h
          split at h
          · rename_i hwf
            injection h with hpair
            injection hpair with hτ hΓ
            subst hτ; subst hΓ
            exact ⟨(.many, τ₀) :: ctxZero tl,
                   .cons rfl (ctxSplit_zero_left tl),
                   .here (Or.inr rfl) (by intro q hq; simp [ctxZero] at hq; rcases hq with ⟨_, _, _, rfl⟩; trivial),
                   (tyWfInB_iff d τ₀).mp hwf⟩
          · cases h
      | succ j =>
        simp only [ctxConsumeVar] at h
        cases hsub : ctxConsumeVar d tl j with
        | none => rw [hsub] at h; cases h
        | some res =>
          rcases res with ⟨τ', tl'⟩
          rw [hsub] at h
          injection h with hpair
          injection hpair with hτ hΓ
          subst hτ; subst hΓ
          rcases ih hsub with ⟨Γ_u, hs, hu, hwf⟩
          exact ⟨(.zero, τ₀) :: Γ_u, .cons (mult_zero_add π).symm hs, .there trivial hu, hwf⟩

private theorem ctxConsumeVar_complete {d : Nat} {Γ Γ_u Γ_rem : Ctx} {idx : Nat} {τ : Ty}
    (hs : CtxSplit Γ Γ_u Γ_rem) (hu : CtxUseVar Γ_u idx τ) (hwf : τ.wfIn d) :
    ∃ Γ_out, ctxConsumeVar d Γ idx = some (τ, Γ_out) ∧ CtxLe Γ_rem Γ_out := by
  induction hu generalizing Γ Γ_rem with
  | @here π_u τ₀ Γ_ut hπ hd =>
    cases hs with
    | @cons π _ π_r _ Γ_t _ Γ_rt hadd hst =>
      have hwfB : tyWfInB d τ₀ = true := (tyWfInB_iff d τ₀).mpr hwf
      have hle_tl : CtxLe Γ_rt Γ_t := by
        clear hadd hπ hwf hwfB
        induction hst with
        | nil => exact .nil
        | @cons p0 pu pr τi _ _ _ ha _ ih =>
          have hpu : pu.discardable := hd (pu, τi) (by simp)
          refine .cons ?_ (ih (fun q hq => hd q (by simp [hq])))
          cases pu <;> cases pr <;> simp_all [Mult.discardable, Mult.add, Mult.le]
      cases π with
      | zero =>
        have h0 := ((mult_add_eq_zero _ _).mp hadd.symm).1
        rcases hπ with rfl | rfl <;> cases h0
      | one =>
        have h1 := (mult_add_eq_one _ _).mp hadd.symm
        rcases h1 with ⟨rfl, rfl⟩ | ⟨h0, _⟩
        · exact ⟨(.zero, τ₀) :: Γ_t, by simp [ctxConsumeVar, hwfB], .cons trivial hle_tl⟩
        · rcases hπ with rfl | rfl <;> cases h0
      | many =>
        refine ⟨(.many, τ₀) :: Γ_t, by simp [ctxConsumeVar, hwfB], .cons ?_ hle_tl⟩
        cases π_r <;> trivial
  | @there π_u τ₀ τ₁ Γ_ut j hd _ ih =>
    cases hs with
    | @cons π _ π_r _ Γ_t _ Γ_rt hadd hst =>
      rcases ih hst hwf with ⟨tl_out, hcon, hle_tl⟩
      refine ⟨(π, τ₀) :: tl_out, by simp [ctxConsumeVar, hcon], .cons ?_ hle_tl⟩
      cases π_u <;> cases π_r <;> simp_all [Mult.discardable, Mult.add, Mult.le]

/-- Algorithmic leftover-context typechecker directly mirroring C11
    `zc_rd_typecheck_rec` and Python `typecheck` (including `ctxMany` for erased
    `0`-bindings). -/
def typecheckAlg (d : Nat) (Γ : Ctx) : Expr → Option (Ty × Ctx)
  | .unit => some (.unit, Γ)
  | .lit _ => some (.int, Γ)
  | .var idx => ctxConsumeVar d Γ idx
  | .pair e₁ e₂ =>
      match typecheckAlg d Γ e₁ with
      | some (τ₁, Γ₁) =>
          match typecheckAlg d Γ₁ e₂ with
          | some (τ₂, Γ₂) => some (.pair τ₁ τ₂, Γ₂)
          | none          => none
      | none => none
  | .letVal e₁ π e₂ =>
      match cbvScale π with
      | .zero =>
          match typecheckAlg d (ctxMany Γ) e₁ with
          | some (τ₁, _) =>
              if multAllowedB π τ₁ then
                match typecheckAlg d ((π, τ₁) :: Γ) e₂ with
                | some (τ₂, (π_rem, _) :: Γ₂) =>
                    if multDiscardableB π_rem then some (τ₂, Γ₂) else none
                | _ => none
              else none
          | none => none
      | _ =>
          match typecheckAlg d Γ e₁ with
          | some (τ₁, Γ₁) =>
              if multAllowedB π τ₁ then
                match typecheckAlg d ((π, τ₁) :: Γ₁) e₂ with
                | some (τ₂, (π_rem, _) :: Γ₂) =>
                    if multDiscardableB π_rem then some (τ₂, Γ₂) else none
                | _ => none
              else none
          | none => none
  | .letPair e₁ π₁ π₂ e₂ =>
      match cbvScale (π₁.add π₂) with
      | .zero =>
          match typecheckAlg d (ctxMany Γ) e₁ with
          | some (.pair τ₁ τ₂, _) =>
              if multAllowedB π₁ τ₁ && multAllowedB π₂ τ₂ then
                match typecheckAlg d ((π₁, τ₁) :: (π₂, τ₂) :: Γ) e₂ with
                | some (τ, (r₁, _) :: (r₂, _) :: Γ₂) =>
                    if multDiscardableB r₁ && multDiscardableB r₂ then some (τ, Γ₂) else none
                | _ => none
              else none
          | _ => none
      | _ =>
          match typecheckAlg d Γ e₁ with
          | some (.pair τ₁ τ₂, Γ₁) =>
              if multAllowedB π₁ τ₁ && multAllowedB π₂ τ₂ then
                match typecheckAlg d ((π₁, τ₁) :: (π₂, τ₂) :: Γ₁) e₂ with
                | some (τ, (r₁, _) :: (r₂, _) :: Γ₂) =>
                    if multDiscardableB r₁ && multDiscardableB r₂ then some (τ, Γ₂) else none
                | _ => none
              else none
          | _ => none
  | .letRegion _ body =>
      match typecheckAlg (d + 1) Γ body with
      | some (τ, Γ_out) => if tyWfInB d τ then some (τ, Γ_out) else none
      | none            => none
  | .allocCursor ρ cap =>
      if decide (ρ < d) then some (.cursor ρ cap 0, Γ) else none
  | .writeCursor eCur eVal =>
      match typecheckAlg d Γ eCur with
      | some (.cursor ρ cap w, Γ₁) =>
          match typecheckAlg d Γ₁ eVal with
          | some (.int, Γ₂) =>
              if decide (w < cap) then some (.cursor ρ cap (w + 1), Γ₂) else none
          | _ => none
      | _ => none
  | .splitCursor eCur k =>
      match typecheckAlg d Γ eCur with
      | some (.cursor ρ cap w, Γ₁) =>
          if decide (w + k ≤ cap) then
            some (.pair (.cursor ρ k 0) (.cursor ρ (cap - w - k) 0), Γ₁)
          else none
      | _ => none
  | .sealCursor eCur =>
      match typecheckAlg d Γ eCur with
      | some (.cursor ρ _ w, Γ₁) => some (.packed ρ w, Γ₁)
      | _ => none
  | .readPacked eRef off =>
      match typecheckAlg d Γ eRef with
      | some (.packed _ len, Γ₁) =>
          if decide (off < len) then some (.int, Γ₁) else none
      | _ => none

/-- Top-level algorithmic checker: runs `typecheckAlg` and verifies every
    leftover multiplicity is discardable (`0` or `ω`). -/
def typecheckProg (d : Nat) (Γ : Ctx) (e : Expr) : Option Ty :=
  match typecheckAlg d Γ e with
  | some (τ, Γ_out) => if ctxDiscardableB Γ_out then some τ else none
  | none            => none

private theorem ctxDiscardable_ctxZero (Γ : Ctx) : CtxDiscardable (ctxZero Γ) := by
  intro q hq
  simp [ctxZero] at hq
  rcases hq with ⟨_, _, _, rfl⟩
  trivial

private theorem mult_le_of_add_discardable {π π_u π_r : Mult}
    (hadd : π = π_u.add π_r) (hr : π_r.discardable) : Mult.le π_u π := by
  cases π_u <;> cases π_r <;> simp_all [Mult.add, Mult.discardable, Mult.le]

private theorem ctxSplit_zero_eq_of_splits {Γ Γ₁ Γ₂ Γa Γb : Ctx}
    (hs1 : CtxSplit (ctxMany Γ) Γ₁ Γa) (hs2 : CtxSplit Γ Γ₂ Γb) :
    ctxZero Γ₁ = ctxZero Γ₂ := by
  have hmap_many : ∀ (C : Ctx), (ctxMany C).map Prod.snd = C.map Prod.snd := by
    intro C; induction C with
    | nil => rfl
    | cons p tl ih => cases p; simp only [ctxMany, List.map_cons]; exact congrArg _ ih
  have hsplit_snd : ∀ A B C, CtxSplit A B C → B.map Prod.snd = A.map Prod.snd := by
    intro A B C hs; induction hs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have h1m : Γ₁.map Prod.snd = Γ.map Prod.snd :=
    (hsplit_snd _ _ _ hs1).trans (hmap_many Γ)
  have h2m : Γ₂.map Prod.snd = Γ.map Prod.snd := hsplit_snd _ _ _ hs2
  have hgen : ∀ (A B : Ctx), A.map Prod.snd = B.map Prod.snd → ctxZero A = ctxZero B := by
    intro A; induction A with
    | nil => intro B heq; cases B <;> simp_all [ctxZero]
    | cons a atl ihA =>
      intro B heq; cases B with
      | nil => simp at heq
      | cons b btl =>
        simp only [List.map_cons, List.cons.injEq] at heq
        cases a; cases b; simp only at heq
        simp only [ctxZero, List.map_cons, heq.1]
        exact congrArg _ (ihA btl heq.2)
  exact hgen Γ₁ Γ₂ (h1m.trans h2m.symm)

theorem typecheckAlg_sound (e : Expr) :
    ∀ {d : Nat} {Γ Γ_out : Ctx} {τ : Ty},
      typecheckAlg d Γ e = some (τ, Γ_out) →
      ∃ Γ_u, CtxSplit Γ Γ_u Γ_out ∧ HasType d Γ_u e τ := by
  induction e with
  | unit =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨ctxZero Γ, ctxSplit_zero_left Γ, .tUnit (ctxDiscardable_ctxZero Γ)⟩
  | lit n =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨ctxZero Γ, ctxSplit_zero_left Γ, .tLit (ctxDiscardable_ctxZero Γ)⟩
  | var idx =>
    intro d Γ Γ_out τ h
    rcases ctxConsumeVar_sound h with ⟨Γ_u, hs, hu, hwf⟩
    exact ⟨Γ_u, hs, .tVar hu hwf⟩
  | pair e₁ e₂ ih1 ih2 =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    cases h1 : typecheckAlg d Γ e₁ with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨τ₁, Γ₁⟩
      rw [h1] at h; dsimp only at h
      cases h2 : typecheckAlg d Γ₁ e₂ with
      | none => rw [h2] at h; cases h
      | some r2 =>
        rcases r2 with ⟨τ₂, Γ₂⟩
        rw [h2] at h; dsimp only at h
        injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
        rcases ih1 h1 with ⟨Γ_u1, hs1, ht1⟩
        rcases ih2 h2 with ⟨Γ_u2, hs2, ht2⟩
        rcases ctxSplit_assoc_right hs1 hs2 with ⟨Γ_u, hsu, hsp⟩
        exact ⟨Γ_u, hsu, .tPair hsp ht1 ht2⟩
  | letVal e₁ π e₂ ih1 ih2 =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    cases hsc : cbvScale π with
    | zero =>
      rw [hsc] at h; dsimp only at h
      cases h1 : typecheckAlg d (ctxMany Γ) e₁ with
      | none => rw [h1] at h; cases h
      | some r1 =>
        rcases r1 with ⟨τ₁, Γ₁_out⟩
        rw [h1] at h; dsimp only at h
        split at h
        · rename_i hallow
          cases h2 : typecheckAlg d ((π, τ₁) :: Γ) e₂ with
          | none => rw [h2] at h; cases h
          | some r2 =>
            rcases r2 with ⟨τ₂, Γ₂_full⟩
            rw [h2] at h
            cases Γ₂_full with
            | nil => cases h
            | cons p_rem Γ₂ =>
              rcases p_rem with ⟨π_rem, τ_rem⟩
              dsimp only at h
              split at h
              · rename_i hdisc
                injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
                rcases ih1 h1 with ⟨Γ_u1, hs1, ht1⟩
                rcases ih2 h2 with ⟨Γ_u2_full, hs2, ht2⟩
                cases hs2 with
                | @cons _ π_u _ _ _ Γ_u2 _ hadd_head hs2_tl =>
                  have hle_head : Mult.le π_u π :=
                    mult_le_of_add_discardable hadd_head ((multDiscardableB_iff _).mp hdisc)
                  have ht2' : HasType d ((π, τ₁) :: Γ_u2) e₂ τ₂ :=
                    hasType_weaken_le (.cons hle_head (ctxLe_refl _)) ht2
                  have hzero_eq : ctxZero Γ_u1 = ctxZero Γ_u2 :=
                    ctxSplit_zero_eq_of_splits hs1 hs2_tl
                  refine ⟨Γ_u2, hs2_tl, .tLetVal (Γ₁ := Γ_u1) ?_ ((multAllowedB_iff _ _).mp hallow) ht1 ht2'⟩
                  rw [hsc, ctxScale_zero, hzero_eq]
                  exact ctxSplit_zero_left Γ_u2
              · cases h
        · cases h
    | many => cases π <;> simp [cbvScale] at hsc
    | one =>
      rw [hsc] at h; dsimp only at h
      cases h1 : typecheckAlg d Γ e₁ with
      | none => rw [h1] at h; cases h
      | some r1 =>
        rcases r1 with ⟨τ₁, Γ₁⟩
        rw [h1] at h; dsimp only at h
        split at h
        · rename_i hallow
          cases h2 : typecheckAlg d ((π, τ₁) :: Γ₁) e₂ with
          | none => rw [h2] at h; cases h
          | some r2 =>
            rcases r2 with ⟨τ₂, Γ₂_full⟩
            rw [h2] at h
            cases Γ₂_full with
            | nil => cases h
            | cons p_rem Γ₂ =>
              rcases p_rem with ⟨π_rem, τ_rem⟩
              dsimp only at h
              split at h
              · rename_i hdisc
                injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
                rcases ih1 h1 with ⟨Γ_u1, hs1, ht1⟩
                rcases ih2 h2 with ⟨Γ_u2_full, hs2, ht2⟩
                cases hs2 with
                | @cons _ π_u _ _ _ Γ_u2 _ hadd_head hs2_tl =>
                  have hle_head : Mult.le π_u π :=
                    mult_le_of_add_discardable hadd_head ((multDiscardableB_iff _).mp hdisc)
                  have ht2' : HasType d ((π, τ₁) :: Γ_u2) e₂ τ₂ :=
                    hasType_weaken_le (.cons hle_head (ctxLe_refl _)) ht2
                  rcases ctxSplit_assoc_right hs1 hs2_tl with ⟨Γ_u, hsu, hsp⟩
                  refine ⟨Γ_u, hsu, .tLetVal (Γ₁ := Γ_u1) ?_ ((multAllowedB_iff _ _).mp hallow) ht1 ht2'⟩
                  rw [hsc, ctxScale_one]
                  exact hsp
              · cases h
        · cases h
  | letPair e₁ π₁ π₂ e₂ ih1 ih2 =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    cases hsc : cbvScale (π₁.add π₂) with
    | zero =>
      rw [hsc] at h; dsimp only at h
      cases h1 : typecheckAlg d (ctxMany Γ) e₁ with
      | none => rw [h1] at h; cases h
      | some r1 =>
        rcases r1 with ⟨tp, Γ₁_out⟩
        rw [h1] at h
        cases tp with
        | unit | int | cursor _ _ _ | packed _ _ => cases h
        | pair τ₁ τ₂ =>
          dsimp only at h
          split at h
          · rename_i hallows
            simp only [Bool.and_eq_true] at hallows
            cases h2 : typecheckAlg d ((π₁, τ₁) :: (π₂, τ₂) :: Γ) e₂ with
            | none => rw [h2] at h; cases h
            | some r2 =>
              rcases r2 with ⟨tout, Γ₂_full⟩
              rw [h2] at h
              cases Γ₂_full with
              | nil => cases h
              | cons p1 rest =>
                cases rest with
                | nil => cases h
                | cons p2 Γ₂ =>
                  rcases p1 with ⟨r1, _⟩
                  rcases p2 with ⟨r2, _⟩
                  dsimp only at h
                  split at h
                  · rename_i hdiscs
                    simp only [Bool.and_eq_true] at hdiscs
                    injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
                    rcases ih1 h1 with ⟨Γ_u1, hs1, ht1⟩
                    rcases ih2 h2 with ⟨Γ_u2_full, hs2, ht2⟩
                    cases hs2 with
                    | @cons _ πu1 _ _ _ rest_u _ hadd1 hs2_1 =>
                      cases hs2_1 with
                      | @cons _ πu2 _ _ _ Γ_u2 _ hadd2 hs2_tl =>
                        have hle1 : Mult.le πu1 π₁ :=
                          mult_le_of_add_discardable hadd1 ((multDiscardableB_iff _).mp hdiscs.1)
                        have hle2 : Mult.le πu2 π₂ :=
                          mult_le_of_add_discardable hadd2 ((multDiscardableB_iff _).mp hdiscs.2)
                        have ht2' : HasType d ((π₁, τ₁) :: (π₂, τ₂) :: Γ_u2) e₂ tout :=
                          hasType_weaken_le (.cons hle1 (.cons hle2 (ctxLe_refl _))) ht2
                        have hzero_eq : ctxZero Γ_u1 = ctxZero Γ_u2 :=
                          ctxSplit_zero_eq_of_splits hs1 hs2_tl
                        refine ⟨Γ_u2, hs2_tl, .tLetPair (Γ₁ := Γ_u1) ?_
                          ((multAllowedB_iff _ _).mp hallows.1)
                          ((multAllowedB_iff _ _).mp hallows.2) ht1 ht2'⟩
                        rw [hsc, ctxScale_zero, hzero_eq]
                        exact ctxSplit_zero_left Γ_u2
                  · cases h
          · cases h
    | many => cases hm : π₁.add π₂ <;> simp [cbvScale, hm] at hsc
    | one =>
      rw [hsc] at h; dsimp only at h
      cases h1 : typecheckAlg d Γ e₁ with
      | none => rw [h1] at h; cases h
      | some r1 =>
        rcases r1 with ⟨tp, Γ₁⟩
        rw [h1] at h
        cases tp with
        | unit | int | cursor _ _ _ | packed _ _ => cases h
        | pair τ₁ τ₂ =>
          dsimp only at h
          split at h
          · rename_i hallows
            simp only [Bool.and_eq_true] at hallows
            cases h2 : typecheckAlg d ((π₁, τ₁) :: (π₂, τ₂) :: Γ₁) e₂ with
            | none => rw [h2] at h; cases h
            | some r2 =>
              rcases r2 with ⟨tout, Γ₂_full⟩
              rw [h2] at h
              cases Γ₂_full with
              | nil => cases h
              | cons p1 rest =>
                cases rest with
                | nil => cases h
                | cons p2 Γ₂ =>
                  rcases p1 with ⟨r1, _⟩
                  rcases p2 with ⟨r2, _⟩
                  dsimp only at h
                  split at h
                  · rename_i hdiscs
                    simp only [Bool.and_eq_true] at hdiscs
                    injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
                    rcases ih1 h1 with ⟨Γ_u1, hs1, ht1⟩
                    rcases ih2 h2 with ⟨Γ_u2_full, hs2, ht2⟩
                    cases hs2 with
                    | @cons _ πu1 _ _ _ rest_u _ hadd1 hs2_1 =>
                      cases hs2_1 with
                      | @cons _ πu2 _ _ _ Γ_u2 _ hadd2 hs2_tl =>
                        have hle1 : Mult.le πu1 π₁ :=
                          mult_le_of_add_discardable hadd1 ((multDiscardableB_iff _).mp hdiscs.1)
                        have hle2 : Mult.le πu2 π₂ :=
                          mult_le_of_add_discardable hadd2 ((multDiscardableB_iff _).mp hdiscs.2)
                        have ht2' : HasType d ((π₁, τ₁) :: (π₂, τ₂) :: Γ_u2) e₂ tout :=
                          hasType_weaken_le (.cons hle1 (.cons hle2 (ctxLe_refl _))) ht2
                        rcases ctxSplit_assoc_right hs1 hs2_tl with ⟨Γ_u, hsu, hsp⟩
                        refine ⟨Γ_u, hsu, .tLetPair (Γ₁ := Γ_u1) ?_
                          ((multAllowedB_iff _ _).mp hallows.1)
                          ((multAllowedB_iff _ _).mp hallows.2) ht1 ht2'⟩
                        rw [hsc, ctxScale_one]
                        exact hsp
                  · cases h
          · cases h
  | letRegion cap body ih =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    cases hb : typecheckAlg (d + 1) Γ body with
    | none => rw [hb] at h; cases h
    | some r =>
      rcases r with ⟨τb, Γb⟩
      rw [hb] at h; dsimp only at h
      split at h
      · rename_i hwf
        injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
        rcases ih hb with ⟨Γ_u, hs, htb⟩
        exact ⟨Γ_u, hs, .tLetRegion htb ((tyWfInB_iff d τb).mp hwf)⟩
      · cases h
  | allocCursor ρ cap =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    split at h
    · rename_i hρ
      injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
      exact ⟨ctxZero Γ, ctxSplit_zero_left Γ,
             .tAllocCursor (ctxDiscardable_ctxZero Γ) (of_decide_eq_true hρ)⟩
    · cases h
  | writeCursor eCur eVal ih1 ih2 =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    cases h1 : typecheckAlg d Γ eCur with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨tc, Γ₁⟩
      rw [h1] at h
      cases tc with
      | unit | int | packed _ _ | pair _ _ => cases h
      | cursor ρ cap w =>
        dsimp only at h
        cases h2 : typecheckAlg d Γ₁ eVal with
        | none => rw [h2] at h; cases h
        | some r2 =>
          rcases r2 with ⟨tv, Γ₂⟩
          rw [h2] at h
          cases tv with
          | unit | cursor _ _ _ | packed _ _ | pair _ _ => cases h
          | int =>
            dsimp only at h
            split at h
            · rename_i hw
              injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
              rcases ih1 h1 with ⟨Γ_u1, hs1, ht1⟩
              rcases ih2 h2 with ⟨Γ_u2, hs2, ht2⟩
              rcases ctxSplit_assoc_right hs1 hs2 with ⟨Γ_u, hsu, hsp⟩
              exact ⟨Γ_u, hsu, .tWriteCursor hsp (of_decide_eq_true hw) ht1 ht2⟩
            · cases h
  | splitCursor eCur k ih =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    cases h1 : typecheckAlg d Γ eCur with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨tc, Γ₁⟩
      rw [h1] at h
      cases tc with
      | unit | int | packed _ _ | pair _ _ => cases h
      | cursor ρ cap w =>
        dsimp only at h
        split at h
        · rename_i hk
          injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
          rcases ih h1 with ⟨Γ_u, hs, ht⟩
          exact ⟨Γ_u, hs, .tSplitCursor (of_decide_eq_true hk) ht⟩
        · cases h
  | sealCursor eCur ih =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    cases h1 : typecheckAlg d Γ eCur with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨tc, Γ₁⟩
      rw [h1] at h
      cases tc with
      | unit | int | packed _ _ | pair _ _ => cases h
      | cursor ρ cap w =>
        dsimp only at h
        injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
        rcases ih h1 with ⟨Γ_u, hs, ht⟩
        exact ⟨Γ_u, hs, .tSealCursor ht⟩
  | readPacked eRef off ih =>
    intro d Γ Γ_out τ h
    simp only [typecheckAlg] at h
    cases h1 : typecheckAlg d Γ eRef with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨tr, Γ₁⟩
      rw [h1] at h
      cases tr with
      | unit | int | cursor _ _ _ | pair _ _ => cases h
      | packed ρ len =>
        dsimp only at h
        split at h
        · rename_i hoff
          injection h with hp; injection hp with hτ hΓ; subst hτ; subst hΓ
          rcases ih h1 with ⟨Γ_u, hs, ht⟩
          exact ⟨Γ_u, hs, .tReadPacked (of_decide_eq_true hoff) ht⟩
        · cases h

theorem typecheckProg_sound {d : Nat} {Γ : Ctx} {e : Expr} {τ : Ty}
    (h : typecheckProg d Γ e = some τ) : HasType d Γ e τ := by
  unfold typecheckProg at h
  cases ha : typecheckAlg d Γ e with
  | none => rw [ha] at h; cases h
  | some res =>
    rcases res with ⟨τ', Γ_out⟩
    rw [ha] at h; dsimp only at h
    split at h
    · rename_i hdisc
      injection h with hτ; subst hτ
      rcases typecheckAlg_sound e ha with ⟨Γ_u, hs, ht⟩
      have hdisc_out : CtxDiscardable Γ_out := (ctxDiscardableB_iff Γ_out).mp hdisc
      have hle : CtxLe Γ_u Γ := by
        clear ha ht hdisc
        induction hs with
        | nil => exact .nil
        | @cons π πu πo τi _ _ _ hadd _ ih =>
          have ho : πo.discardable := hdisc_out (πo, τi) (by simp)
          exact .cons (mult_le_of_add_discardable hadd ho) (ih (fun q hq => hdisc_out q (by simp [hq])))
      exact hasType_weaken_le hle ht
    · cases h

private theorem ctxLe_of_split_discardable {Γ Γ_u Γ_rem : Ctx}
    (hs : CtxSplit Γ Γ_u Γ_rem) (hd : CtxDiscardable Γ_u) : CtxLe Γ_rem Γ := by
  induction hs with
  | nil => exact .nil
  | @cons π πu πr τi _ _ _ hadd _ ih =>
    have hu : πu.discardable := hd (πu, τi) (by simp)
    refine .cons ?_ (ih (fun q hq => hd q (by simp [hq])))
    cases πu <;> cases πr <;> simp_all [Mult.discardable, Mult.add, Mult.le]

private theorem ctxSplit_ctxMany_left {Γ Γ_u Γ_rem : Ctx}
    (hs : CtxSplit Γ Γ_u Γ_rem) : ctxMany Γ_u = ctxMany Γ := by
  induction hs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [ctxMany, List.map_cons]
    exact congrArg _ ih

private theorem ctxSplit_ctxMany_self (Γ : Ctx) : CtxSplit (ctxMany Γ) Γ (ctxMany Γ) := by
  induction Γ with
  | nil => exact .nil
  | cons p tl ih =>
    cases p with
    | mk π₀ τ₀ =>
      refine .cons ?_ ih
      cases π₀ <;> rfl

theorem typecheckAlg_complete {d : Nat} {Γ_u : Ctx} {e : Expr} {τ : Ty}
    (ht : HasType d Γ_u e τ) :
    ∀ {Γ Γ_rem : Ctx}, CtxSplit Γ Γ_u Γ_rem →
      ∃ Γ_out, typecheckAlg d Γ e = some (τ, Γ_out) ∧ CtxLe Γ_rem Γ_out := by
  induction ht with
  | tUnit hd =>
    intro Γ Γ_rem hs
    exact ⟨Γ, rfl, ctxLe_of_split_discardable hs hd⟩
  | tLit hd =>
    intro Γ Γ_rem hs
    exact ⟨Γ, rfl, ctxLe_of_split_discardable hs hd⟩
  | tVar hu hwf =>
    intro Γ Γ_rem hs
    exact ctxConsumeVar_complete hs hu hwf
  | tPair hsp _ _ ih1 ih2 =>
    intro Γ Γ_rem hs
    rcases ctxSplit_assoc_left hs hsp with ⟨Γ_mid, hs1, hs2⟩
    rcases ih1 hs1 with ⟨Γ_o1, htc1, hle1⟩
    rcases ctxSplit_of_le_rem hle1 hs2 with ⟨Γ_rem', hs2', hler⟩
    rcases ih2 hs2' with ⟨Γ_o2, htc2, hle2⟩
    exact ⟨Γ_o2, by simp [typecheckAlg, htc1, htc2], ctxLe_trans hler hle2⟩
  | @tLetVal d Γ_u Γ₁ Γ₂ e₁ e₂ π τ₁ τ₂ hsp hallow _ _ ih1 ih2 =>
    intro Γ Γ_rem hs
    have hallowB : multAllowedB π τ₁ = true := (multAllowedB_iff π τ₁).mpr hallow
    cases hsc : cbvScale π with
    | zero =>
      rw [hsc, ctxScale_zero] at hsp
      have hΓ₂ : Γ₂ = Γ_u := ctxSplit_zero_left_eq hsp
      have hmany1 : ctxMany Γ₁ = ctxMany Γ_u := ctxSplit_same_types_ctxMany hsp
      have hmany2 : ctxMany Γ_u = ctxMany Γ := ctxSplit_ctxMany_left hs
      have hsp_m : CtxSplit (ctxMany Γ) Γ₁ (ctxMany Γ) := by
        rw [← hmany2, ← hmany1]
        exact ctxSplit_ctxMany_self Γ₁
      rcases ih1 hsp_m with ⟨Γ_o1, htc1, _⟩
      cases hΓ₂
      have hs2 : CtxSplit ((π, τ₁) :: Γ) ((π, τ₁) :: Γ_u) ((.zero, τ₁) :: Γ_rem) :=
        .cons (mult_add_zero π).symm hs
      rcases ih2 hs2 with ⟨Γ_o2_full, htc2, hle2⟩
      cases hle2 with
      | @cons _ π_rem _ _ Γ_o2 hle_head hle_tl =>
        have hdisc : multDiscardableB π_rem = true := by
          apply (multDiscardableB_iff _).mpr
          cases π_rem <;> simp_all [Mult.le, Mult.discardable]
        exact ⟨Γ_o2, by simp [typecheckAlg, hsc, htc1, hallowB, htc2, hdisc], hle_tl⟩
    | many => cases π <;> simp [cbvScale] at hsc
    | one =>
      rw [hsc, ctxScale_one] at hsp
      rcases ctxSplit_assoc_left hs hsp with ⟨Γ_mid, hs1, hs2⟩
      rcases ih1 hs1 with ⟨Γ_o1, htc1, hle1⟩
      rcases ctxSplit_of_le_rem hle1 hs2 with ⟨Γ_rem', hs2', hler⟩
      have hs2_ext : CtxSplit ((π, τ₁) :: Γ_o1) ((π, τ₁) :: Γ₂) ((.zero, τ₁) :: Γ_rem') :=
        .cons (mult_add_zero π).symm hs2'
      rcases ih2 hs2_ext with ⟨Γ_o2_full, htc2, hle2⟩
      cases hle2 with
      | @cons _ π_rem _ _ Γ_o2 hle_head hle_tl =>
        have hdisc : multDiscardableB π_rem = true := by
          apply (multDiscardableB_iff _).mpr
          cases π_rem <;> simp_all [Mult.le, Mult.discardable]
        exact ⟨Γ_o2, by simp [typecheckAlg, hsc, htc1, hallowB, htc2, hdisc],
               ctxLe_trans hler hle_tl⟩
  | @tLetPair d Γ_u Γ₁ Γ₂ e₁ e₂ π₁ π₂ τ₁ τ₂ τ hsp ha1 ha2 _ _ ih1 ih2 =>
    intro Γ Γ_rem hs
    have ha1B : multAllowedB π₁ τ₁ = true := (multAllowedB_iff π₁ τ₁).mpr ha1
    have ha2B : multAllowedB π₂ τ₂ = true := (multAllowedB_iff π₂ τ₂).mpr ha2
    cases hsc : cbvScale (π₁.add π₂) with
    | zero =>
      rw [hsc, ctxScale_zero] at hsp
      have hΓ₂ : Γ₂ = Γ_u := ctxSplit_zero_left_eq hsp
      have hmany1 : ctxMany Γ₁ = ctxMany Γ_u := ctxSplit_same_types_ctxMany hsp
      have hmany2 : ctxMany Γ_u = ctxMany Γ := ctxSplit_ctxMany_left hs
      have hsp_m : CtxSplit (ctxMany Γ) Γ₁ (ctxMany Γ) := by
        rw [← hmany2, ← hmany1]
        exact ctxSplit_ctxMany_self Γ₁
      rcases ih1 hsp_m with ⟨Γ_o1, htc1, _⟩
      cases hΓ₂
      have hs2 : CtxSplit ((π₁, τ₁) :: (π₂, τ₂) :: Γ) ((π₁, τ₁) :: (π₂, τ₂) :: Γ_u)
          ((.zero, τ₁) :: (.zero, τ₂) :: Γ_rem) :=
        .cons (mult_add_zero π₁).symm (.cons (mult_add_zero π₂).symm hs)
      rcases ih2 hs2 with ⟨Γ_o2_full, htc2, hle2⟩
      cases hle2 with
      | @cons _ r1 _ _ rest hle_1 hle_rest =>
        cases hle_rest with
        | @cons _ r2 _ _ Γ_o2 hle_2 hle_tl =>
          have hd1 : multDiscardableB r1 = true := by
            apply (multDiscardableB_iff _).mpr; cases r1 <;> simp_all [Mult.le, Mult.discardable]
          have hd2 : multDiscardableB r2 = true := by
            apply (multDiscardableB_iff _).mpr; cases r2 <;> simp_all [Mult.le, Mult.discardable]
          exact ⟨Γ_o2, by simp [typecheckAlg, hsc, htc1, ha1B, ha2B, htc2, hd1, hd2], hle_tl⟩
    | many => cases h : π₁.add π₂ <;> simp [cbvScale, h] at hsc
    | one =>
      rw [hsc, ctxScale_one] at hsp
      rcases ctxSplit_assoc_left hs hsp with ⟨Γ_mid, hs1, hs2⟩
      rcases ih1 hs1 with ⟨Γ_o1, htc1, hle1⟩
      rcases ctxSplit_of_le_rem hle1 hs2 with ⟨Γ_rem', hs2', hler⟩
      have hs2_ext : CtxSplit ((π₁, τ₁) :: (π₂, τ₂) :: Γ_o1) ((π₁, τ₁) :: (π₂, τ₂) :: Γ₂)
          ((.zero, τ₁) :: (.zero, τ₂) :: Γ_rem') :=
        .cons (mult_add_zero π₁).symm (.cons (mult_add_zero π₂).symm hs2')
      rcases ih2 hs2_ext with ⟨Γ_o2_full, htc2, hle2⟩
      cases hle2 with
      | @cons _ r1 _ _ rest hle_1 hle_rest =>
        cases hle_rest with
        | @cons _ r2 _ _ Γ_o2 hle_2 hle_tl =>
          have hd1 : multDiscardableB r1 = true := by
            apply (multDiscardableB_iff _).mpr; cases r1 <;> simp_all [Mult.le, Mult.discardable]
          have hd2 : multDiscardableB r2 = true := by
            apply (multDiscardableB_iff _).mpr; cases r2 <;> simp_all [Mult.le, Mult.discardable]
          exact ⟨Γ_o2, by simp [typecheckAlg, hsc, htc1, ha1B, ha2B, htc2, hd1, hd2],
                 ctxLe_trans hler hle_tl⟩
  | tLetRegion _ hwf ih =>
    intro Γ Γ_rem hs
    rcases ih hs with ⟨Γ_out, htc, hle⟩
    have hwfB : tyWfInB _ _ = true := (tyWfInB_iff _ _).mpr hwf
    exact ⟨Γ_out, by simp [typecheckAlg, htc, hwfB], hle⟩
  | tAllocCursor hd hρ =>
    intro Γ Γ_rem hs
    exact ⟨Γ, by simp [typecheckAlg, hρ], ctxLe_of_split_discardable hs hd⟩
  | tWriteCursor hsp hw _ _ ih1 ih2 =>
    intro Γ Γ_rem hs
    rcases ctxSplit_assoc_left hs hsp with ⟨Γ_mid, hs1, hs2⟩
    rcases ih1 hs1 with ⟨Γ_o1, htc1, hle1⟩
    rcases ctxSplit_of_le_rem hle1 hs2 with ⟨Γ_rem', hs2', hler⟩
    rcases ih2 hs2' with ⟨Γ_o2, htc2, hle2⟩
    exact ⟨Γ_o2, by simp [typecheckAlg, htc1, htc2, hw], ctxLe_trans hler hle2⟩
  | tSplitCursor hk _ ih =>
    intro Γ Γ_rem hs
    rcases ih hs with ⟨Γ_out, htc, hle⟩
    exact ⟨Γ_out, by simp [typecheckAlg, htc, hk], hle⟩
  | tSealCursor _ ih =>
    intro Γ Γ_rem hs
    rcases ih hs with ⟨Γ_out, htc, hle⟩
    exact ⟨Γ_out, by simp [typecheckAlg, htc], hle⟩
  | tReadPacked hoff _ ih =>
    intro Γ Γ_rem hs
    rcases ih hs with ⟨Γ_out, htc, hle⟩
    exact ⟨Γ_out, by simp [typecheckAlg, htc, hoff], hle⟩

theorem typecheckProg_complete {d : Nat} {Γ : Ctx} {e : Expr} {τ : Ty}
    (ht : HasType d Γ e τ) : typecheckProg d Γ e = some τ := by
  rcases typecheckAlg_complete ht (ctxSplit_zero_right Γ) with ⟨Γ_out, htc, hle⟩
  have hdisc : CtxDiscardable Γ_out := ctxDiscardable_of_le hle (ctxDiscardable_ctxZero Γ)
  have hdiscB : ctxDiscardableB Γ_out = true := (ctxDiscardableB_iff Γ_out).mpr hdisc
  simp [typecheckProg, htc, hdiscB]

/-- **Machine-Checked Algorithmic vs. Declarative QTT Equivalence:**
    The algorithmic leftover-context checker `typecheckProg` accepts `(d, Γ, e)`
    with type `τ` **if and only if** the declarative judgement `HasType d Γ e τ`
    is derivable. -/
theorem typecheckProg_iff_hasType (d : Nat) (Γ : Ctx) (e : Expr) (τ : Ty) :
    typecheckProg d Γ e = some τ ↔ HasType d Γ e τ :=
  ⟨typecheckProg_sound, typecheckProg_complete⟩

/-- Verified via `typecheckProg_sound rfl`: `erasedZeroLetExample` is well-typed
    under declarative `HasType`, proving that QTT erasure at `π = 0` is both
    statically accepted and dynamically side-effect-free. -/
theorem erased_zero_let_example_well_typed :
    HasType 1 [] erasedZeroLetExample .int :=
  typecheckProg_sound rfl

-- ============================================================================
-- Axiom Verification Audit (Standard Axioms Only, Zero `sorryAx`)
-- ============================================================================

#print axioms mult_add_comm
#print axioms mult_add_assoc
#print axioms mult_mul_comm
#print axioms mult_mul_assoc
#print axioms mult_left_distrib
#print axioms mult_right_distrib
#print axioms mult_add_eq_zero
#print axioms mult_add_eq_one
#print axioms mult_mul_eq_one
#print axioms mult_no_duplication
#print axioms mult_linear_incomparable
#print axioms ty_wfIn_mono
#print axioms escape_cursor_not_wf
#print axioms escape_packed_not_wf
#print axioms escape_pair_right_not_wf
#print axioms ctxSplit_comm
#print axioms ctxSplit_zero_left
#print axioms ctxSplit_zero_right
#print axioms ctxSplit_scale_distrib
#print axioms ctxSplit_linear_exclusive
#print axioms graph_lifo_pop_edge_preservation
#print axioms graph_escape_edge_rejected
#print axioms cursor_split_disjoint_and_conserves
#print axioms dps_write_tree_exact_advance
#print axioms dps_write_tree_frame_preservation
#print axioms dps_write_tree_overwrite_indep
#print axioms dps_tree_roundtrip
#print axioms dps_write_disjoint_commute
#print axioms hasType_wfIn
#print axioms valWf_pop_of_wfIn
#print axioms val_nonLinear_no_writeSpans
#print axioms type_soundness
#print axioms sealed_slice_immutability
#print axioms disjoint_cursor_noninterference
#print axioms writeCursor_frame_isolation
#print axioms ill_typed_region_escape_packed
#print axioms ill_typed_region_escape_cursor
#print axioms ill_typed_linear_duplication
#print axioms ill_typed_linear_drop
#print axioms ill_typed_erased_use
#print axioms ill_typed_cursor_overflow
#print axioms ill_typed_linear_promote_many
#print axioms ill_typed_linear_drop_via_zero_let
#print axioms ill_typed_linear_swallow_via_zero_let
#print axioms dps_caller_frame_example_well_typed
#print axioms dps_caller_frame_example_evals_cleanly
#print axioms zero_let_cannot_corrupt_sealed
#print axioms hasType_weaken_le
#print axioms typecheckAlg_sound
#print axioms typecheckProg_sound
#print axioms typecheckAlg_complete
#print axioms typecheckProg_complete
#print axioms typecheckProg_iff_hasType
#print axioms erased_zero_let_example_well_typed

#print axioms mult_zero_add
#print axioms mult_add_zero
#print axioms mult_one_mul
#print axioms mult_mul_one
#print axioms mult_zero_mul
#print axioms mult_mul_zero
#print axioms mult_le_refl
#print axioms mult_le_trans
#print axioms mult_le_antisymm
#print axioms mult_add_mono
#print axioms mult_mul_mono
#print axioms ctxSplit_length
#print axioms stackExtends_refl
#print axioms stackExtends_trans
#print axioms binTree_packedWords_pos
#print axioms dps_tree_read_after_write_ext
#print axioms valWf_mono_extends
#print axioms envWf_mono_extends
#print axioms envWf_split
#print axioms valWf_push
#print axioms envWf_push
#print axioms tyWfInB_iff
#print axioms multDiscardableB_iff
#print axioms ctxDiscardableB_iff
#print axioms multAllowedB_iff

end ZcvidRegionDpsTypes
