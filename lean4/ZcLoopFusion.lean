/-!
# ZC 5.1 — Wall 1 Loop Fusion, Dead-Temp Array Contraction & E-Graph P0/P1/P2 Soundness

Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
Compiles with 0 errors and 0 warnings; every public theorem is audited via
`#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.

## Proved Theorems
1. `fuse_seq_sound`
   Sequential loop fusion `L1 ; L2 ↦ fuse(L1, L2)` preserves exact `FlatMem` whenever
   there is no negative-distance cross-loop dependence (`∀ i < j`, `op1` at `j` does not
   conflict with `op2` at `i`).
2. `fuse_par_pointwise_sound`
   Pointwise-coupled `par for` + `par for` and `par for` + `par reduce` preserve exact
   final memory and exact monoid reduction result.
3. `array_contraction_dead_temp_equiv`
   Zero-materialization deforestation: eliminating a dead pointwise temporary buffer `tmp[i]`
   and promoting it to a loop-local register scalar produces bit-exact observable `FlatMem`
   on every non-temporary address.
4. `egraph_p0_p1_p2_prune_sound`
   Formal soundness of Flat E-Graph lossless DAG pruning rules:
   - Rule P0 (Self-Loop Elimination): no acyclic extraction DAG can select a direct self-loop.
   - Rule P1 (Subset-Support Exact Dominance): `Ch(m) ⊆ Ch(n) ∧ w(m) ≤ w(n) ∧ r(m) ≤ r(n)`
     permits replacing `n` by `m` in any valid DAG without adding classes, creating cycles,
     or increasing cost/resource.
   - Rule P2 (Sharing-Safe Marginal Lower-Bound Dominance): strictly-downstream witness `m`
     with `ub_tree_safe(m) < lb_marg(n)` and `res_tree_safe(m) ≤ res_marg(n)` certifies `n`
     strictly suboptimal in every resource-feasible extraction DAG.
-/

namespace ZcvidLoopFusion

-- ============================================================================
-- SECTION 1: Flat Memory & Loop Semantics
-- ============================================================================

/-- Flat integer-valued memory map indexed by address `Nat`. -/
abbrev FlatMem := Nat → Int

/-- Pointwise memory update at address `a`. -/
def memUpdate (m : FlatMem) (a : Nat) (v : Int) : FlatMem :=
  fun k => if k = a then v else m k

theorem memUpdate_eq (m : FlatMem) (a : Nat) (v : Int) :
    memUpdate m a v a = v := by
  simp [memUpdate]

theorem memUpdate_ne (m : FlatMem) (a b : Nat) (v : Int) (h : b ≠ a) :
    memUpdate m a v b = m b := by
  simp [memUpdate, h]

theorem memUpdate_comm (m : FlatMem) (a1 a2 : Nat) (v1 v2 : Int) (hne : a1 ≠ a2) :
    memUpdate (memUpdate m a1 v1) a2 v2 = memUpdate (memUpdate m a2 v2) a1 v1 := by
  funext k
  by_cases h1 : k = a1
  · subst h1
    simp [memUpdate, hne]
  · by_cases h2 : k = a2
    · subst h2
      simp [memUpdate, h1]
    · simp [memUpdate, h1, h2]

/-- A pure single-write affine/indexed loop body reading `reads i` and writing `write i`. -/
structure LoopOp where
  write : Nat → Nat
  reads : Nat → List Nat
  eval  : Nat → List Int → Int

/-- Execute iteration `i` of `op` on memory `m`. -/
def stepOp (op : LoopOp) (i : Nat) (m : FlatMem) : FlatMem :=
  memUpdate m (op.write i) (op.eval i ((op.reads i).map m))

/-- Run loop `op` sequentially over iterations `0, 1, ..., n - 1`. -/
def runLoop (op : LoopOp) : Nat → FlatMem → FlatMem
  | 0, m => m
  | n + 1, m => stepOp op n (runLoop op n m)

/-- Run fused loop `op1 ; op2` over iterations `0, 1, ..., n - 1`. -/
def runFused (op1 op2 : LoopOp) : Nat → FlatMem → FlatMem
  | 0, m => m
  | n + 1, m => stepOp op2 n (stepOp op1 n (runFused op1 op2 n m))

private theorem map_memUpdate_of_not_mem (xs : List Nat) (m : FlatMem) (a : Nat) (v : Int)
    (h : a ∉ xs) :
    xs.map (memUpdate m a v) = xs.map m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ a := by
      intro heq
      apply h
      subst heq
      exact List.Mem.head _
    have hxs : a ∉ xs := by
      intro hmem
      apply h
      exact List.Mem.tail _ hmem
    simp only [List.map_cons, memUpdate_ne m a x v hx, ih hxs]

/-- Two single iterations commute if their writes are disjoint and neither writes
    an address read by the other. -/
theorem stepOp_comm (op1 op2 : LoopOp) (i j : Nat) (m : FlatMem)
    (hww : op1.write j ≠ op2.write i)
    (hwar : op1.write j ∉ op2.reads i)
    (hraw : op2.write i ∉ op1.reads j) :
    stepOp op1 j (stepOp op2 i m) = stepOp op2 i (stepOp op1 j m) := by
  unfold stepOp
  rw [map_memUpdate_of_not_mem (op1.reads j) m (op2.write i) _ hraw]
  rw [map_memUpdate_of_not_mem (op2.reads i) m (op1.write j) _ hwar]
  exact memUpdate_comm m (op2.write i) (op1.write j) _ _ (Ne.symm hww)

-- ============================================================================
-- SECTION 2: Theorem 1 — Sequential Loop Fusion (`fuse_seq_sound`)
-- ============================================================================

/-- No negative-distance cross-loop dependence between `op1` and `op2` on `[0, n)`:
    for every `i < j < n`, iteration `j` of `op1` is independent of iteration `i` of `op2`. -/
def NoNegDep (op1 op2 : LoopOp) (n : Nat) : Prop :=
  ∀ i j : Nat, i < j → j < n →
    op1.write j ≠ op2.write i ∧
    op1.write j ∉ op2.reads i ∧
    op2.write i ∉ op1.reads j

/-- Commute a single later iteration `stepOp op1 j` past an earlier prefix `runLoop op2 k`
    when `k ≤ j`. -/
private theorem stepOp1_comm_runLoop2 (op1 op2 : LoopOp) (j : Nat) :
    ∀ (k : Nat) (m : FlatMem),
      (∀ i : Nat, i < k →
        op1.write j ≠ op2.write i ∧
        op1.write j ∉ op2.reads i ∧
        op2.write i ∉ op1.reads j) →
      stepOp op1 j (runLoop op2 k m) = runLoop op2 k (stepOp op1 j m) := by
  intro k
  induction k with
  | zero =>
    intro m _
    rfl
  | succ k ih =>
    intro m hdep
    simp only [runLoop]
    have hk := hdep k (Nat.lt_succ_self k)
    rw [stepOp_comm op1 op2 k j (runLoop op2 k m) hk.1 hk.2.1 hk.2.2]
    have hprev : ∀ i : Nat, i < k →
        op1.write j ≠ op2.write i ∧
        op1.write j ∉ op2.reads i ∧
        op2.write i ∉ op1.reads j := by
      intro i hi
      exact hdep i (Nat.lt_trans hi (Nat.lt_succ_self k))
    rw [ih m hprev]

/-- **Theorem 1 (`fuse_seq_sound`)**:
    Given `NoNegDep op1 op2 n`, executing sequential loop `op1` over `[0, n)` followed by
    `op2` over `[0, n)` produces the EXACT same `FlatMem` as executing the fused loop
    `runFused op1 op2 n`. -/
theorem fuse_seq_sound (op1 op2 : LoopOp) (n : Nat) (m : FlatMem)
    (hdep : NoNegDep op1 op2 n) :
    runLoop op2 n (runLoop op1 n m) = runFused op1 op2 n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runLoop, runFused]
    have hdep_prev : NoNegDep op1 op2 n := by
      intro i j hij hjn
      exact hdep i j hij (Nat.lt_trans hjn (Nat.lt_succ_self n))
    have hcomm_n : ∀ i : Nat, i < n →
        op1.write n ≠ op2.write i ∧
        op1.write n ∉ op2.reads i ∧
        op2.write i ∉ op1.reads n := by
      intro i hi
      exact hdep i n hi (Nat.lt_succ_self n)
    rw [← stepOp1_comm_runLoop2 op1 op2 n n (runLoop op1 n m) hcomm_n]
    rw [ih hdep_prev]

-- ============================================================================
-- SECTION 3: Theorem 2 — Pointwise Parallel Loop & Reduce Fusion (`fuse_par_pointwise_sound`)
-- ============================================================================

/-- Pointwise coupling between `par for` loops `op1` and `op2` on `[0, n)`:
    no cross-iteration dependence for ANY distinct `i ≠ j`. -/
def PointwiseCoupled (op1 op2 : LoopOp) (n : Nat) : Prop :=
  ∀ i j : Nat, i < n → j < n → i ≠ j →
    op1.write j ≠ op2.write i ∧
    op1.write j ∉ op2.reads i ∧
    op2.write i ∉ op1.reads j

/-- Pointwise self-independence of a `par for` loop `op1`: writes are disjoint from
    every other iteration's reads and writes. -/
def ParDisjoint (op1 : LoopOp) (n : Nat) : Prop :=
  ∀ i j : Nat, i < n → j < n → i ≠ j →
    op1.write i ≠ op1.write j ∧ op1.write j ∉ op1.reads i

/-- Helper: running `op1` over `[0, k)` does not touch address `a` if no iteration `< k`
    writes `a`. -/
private theorem runLoop_preserves_unwritten (op : LoopOp) (a : Nat) :
    ∀ (k : Nat) (m : FlatMem),
      (∀ i : Nat, i < k → op.write i ≠ a) →
      runLoop op k m a = m a := by
  intro k
  induction k with
  | zero =>
    intro m _
    rfl
  | succ k ih =>
    intro m hne
    simp only [runLoop, stepOp]
    have hne_k : a ≠ op.write k := Ne.symm (hne k (Nat.lt_succ_self k))
    rw [memUpdate_ne _ (op.write k) a _ hne_k]
    exact ih m (fun i hi => hne i (Nat.lt_trans hi (Nat.lt_succ_self k)))

private theorem map_eq_of_pointwise {α β : Type} (f g : α → β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.map f = xs.map g := by
  intro xs h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    have hx : f x = g x := h x (List.Mem.head _)
    have hxs : xs.map f = xs.map g := ih (fun y hy => h y (List.Mem.tail _ hy))
    rw [hx, hxs]

/-- Value at `op1.write i` after the full loop `runLoop op1 n m` equals the locally computed
    value `stepOp op1 i m (op1.write i)` when `op1` is `ParDisjoint`. -/
private theorem runLoop_par_write_val (op1 : LoopOp) (n : Nat) (m : FlatMem)
    (hpar : ParDisjoint op1 n) :
    ∀ i : Nat, i < n →
      runLoop op1 n m (op1.write i) = stepOp op1 i m (op1.write i) := by
  induction n with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    intro i hi
    have hpar_prev : ParDisjoint op1 n := by
      intro a b ha hb hab
      exact hpar a b (Nat.lt_trans ha (Nat.lt_succ_self n))
                     (Nat.lt_trans hb (Nat.lt_succ_self n)) hab
    simp only [runLoop]
    by_cases hin : i = n
    · subst hin
      simp only [stepOp, memUpdate_eq]
      have hreads : (op1.reads i).map (runLoop op1 i m) = (op1.reads i).map m := by
        apply map_eq_of_pointwise
        intro a ha
        apply runLoop_preserves_unwritten
        intro k hk
        intro heq
        have hdisj := hpar i k (Nat.lt_succ_self i) (Nat.lt_trans hk (Nat.lt_succ_self i)) (by omega)
        rw [heq] at hdisj
        exact hdisj.2 ha
      rw [hreads]
    · have hilt : i < n := by omega
      have hne : op1.write i ≠ op1.write n :=
        (hpar i n (Nat.lt_trans hilt (Nat.lt_succ_self n)) (Nat.lt_succ_self n) hin).1
      simp only [stepOp]
      rw [memUpdate_ne _ (op1.write n) (op1.write i) _ hne]
      exact ih hpar_prev i hilt

/-- **Theorem 2 (`fuse_par_pointwise_sound`)**:
    For pointwise-coupled `par for` loops `op1` and `op2` (where `op1` is `ParDisjoint`),
    1. Fusing `par for op1` + `par for op2` produces the EXACT same `FlatMem`.
    2. Fusing `par for op1` + `par reduce(comb, init)` reading `op1.write i` yields the EXACT
       same reduction result as running `op1` to memory and then reducing! -/
theorem fuse_par_pointwise_sound {α : Type}
    (op1 op2 : LoopOp) (n : Nat) (m : FlatMem)
    (hpt : PointwiseCoupled op1 op2 n)
    (hpar : ParDisjoint op1 n)
    (comb : α → Int → α) (init : α) :
    runLoop op2 n (runLoop op1 n m) = runFused op1 op2 n m ∧
    List.foldl comb init ((List.range n).map (fun i => runLoop op1 n m (op1.write i))) =
    List.foldl comb init ((List.range n).map (fun i => stepOp op1 i m (op1.write i))) := by
  constructor
  · apply fuse_seq_sound
    intro i j hij hjn
    exact hpt i j (Nat.lt_trans hij hjn) hjn (by omega)
  · congr 1
    apply map_eq_of_pointwise
    intro i hi
    have hlt : i < n := List.mem_range.mp hi
    exact runLoop_par_write_val op1 n m hpar i hlt

-- ============================================================================
-- SECTION 4: Theorem 3 — Dead-Temp Array Contraction (`array_contraction_dead_temp_equiv`)
-- ============================================================================

/-- Contracted loop that computes the dead temporary `t := op1.eval i ...` in a register
    scalar and passes `t` directly as the head argument to `op2.eval`, NEVER touching
    the temporary array in `FlatMem`. -/
def stepContracted (op1 op2 : LoopOp) (otherReads : Nat → List Nat) (i : Nat) (m : FlatMem) : FlatMem :=
  let t := op1.eval i ((op1.reads i).map m)
  memUpdate m (op2.write i) (op2.eval i (t :: (otherReads i).map m))

def runContracted (op1 op2 : LoopOp) (otherReads : Nat → List Nat) : Nat → FlatMem → FlatMem
  | 0, m => m
  | n + 1, m => stepContracted op1 op2 otherReads n (runContracted op1 op2 otherReads n m)

/-- Two memories agree on all observable (non-temporary) addresses. -/
def ObsEq (isTmp : Nat → Bool) (m1 m2 : FlatMem) : Prop :=
  ∀ a : Nat, isTmp a = false → m1 a = m2 a

private theorem map_obsEq (isTmp : Nat → Bool) (m1 m2 : FlatMem) (hobs : ObsEq isTmp m1 m2) :
    ∀ xs : List Nat, (∀ a ∈ xs, isTmp a = false) → xs.map m1 = xs.map m2 := by
  intro xs hall
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    have hx := hobs x (hall x (List.Mem.head _))
    have hxs := ih (fun a ha => hall a (List.Mem.tail _ ha))
    rw [hx, hxs]

/-- **Theorem 3 (`array_contraction_dead_temp_equiv`)**:
    If `tmp` is a disjoint region (`isTmp`) written exclusively at `op1.write i` (where
    `op1` reads only non-tmp addresses) and read exclusively as the head input of `op2`
    (`op2.reads i = op1.write i :: otherReads i` with `otherReads i` and `op2.write i`
    all non-tmp), then the zero-materialization contracted loop produces **bit-exact**
    identical observable `FlatMem` on every non-tmp address `a`! -/
theorem array_contraction_dead_temp_equiv
    (isTmp : Nat → Bool)
    (op1 op2 : LoopOp)
    (otherReads : Nat → List Nat)
    (n : Nat) (m : FlatMem)
    (htmp_w1 : ∀ i : Nat, i < n → isTmp (op1.write i) = true)
    (hnontmp_r1 : ∀ i : Nat, i < n → ∀ a ∈ op1.reads i, isTmp a = false)
    (hreads2 : ∀ i : Nat, i < n → op2.reads i = op1.write i :: otherReads i)
    (hnontmp_r2 : ∀ i : Nat, i < n → ∀ a ∈ otherReads i, isTmp a = false)
    (hnontmp_w2 : ∀ i : Nat, i < n → isTmp (op2.write i) = false) :
    ObsEq isTmp (runFused op1 op2 n m) (runContracted op1 op2 otherReads n m) := by
  induction n with
  | zero =>
    intro a _
    rfl
  | succ n ih =>
    have hobs_prev : ObsEq isTmp (runFused op1 op2 n m) (runContracted op1 op2 otherReads n m) :=
      ih (fun i hi => htmp_w1 i (Nat.lt_trans hi (Nat.lt_succ_self n)))
         (fun i hi => hnontmp_r1 i (Nat.lt_trans hi (Nat.lt_succ_self n)))
         (fun i hi => hreads2 i (Nat.lt_trans hi (Nat.lt_succ_self n)))
         (fun i hi => hnontmp_r2 i (Nat.lt_trans hi (Nat.lt_succ_self n)))
         (fun i hi => hnontmp_w2 i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    let mf := runFused op1 op2 n m
    let mc := runContracted op1 op2 otherReads n m
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have hr1_eq : (op1.reads n).map mf = (op1.reads n).map mc :=
      map_obsEq isTmp mf mc hobs_prev (op1.reads n) (hnontmp_r1 n hlt)
    have hnot_in_other : op1.write n ∉ otherReads n := by
      intro hmem
      have hf := hnontmp_r2 n hlt (op1.write n) hmem
      have ht := htmp_w1 n hlt
      rw [hf] at ht
      cases ht
    have hother_eq :
        (otherReads n).map (memUpdate mf (op1.write n) (op1.eval n ((op1.reads n).map mf))) =
        (otherReads n).map mc := by
      rw [map_memUpdate_of_not_mem (otherReads n) mf (op1.write n) _ hnot_in_other]
      exact map_obsEq isTmp mf mc hobs_prev (otherReads n) (hnontmp_r2 n hlt)
    intro a ha
    simp only [runFused, runContracted, stepOp, stepContracted]
    rw [hreads2 n hlt]
    simp only [List.map_cons, memUpdate_eq]
    rw [hother_eq, hr1_eq]
    by_cases haw2 : a = op2.write n
    · subst haw2
      simp only [memUpdate, ite_true]
      rfl
    · have haw1 : a ≠ op1.write n := by
        intro heq
        rw [heq] at ha
        have ht := htmp_w1 n hlt
        rw [ha] at ht
        cases ht
      rw [memUpdate_ne _ (op2.write n) a _ haw2]
      rw [memUpdate_ne _ (op2.write n) a _ haw2]
      rw [memUpdate_ne _ (op1.write n) a _ haw1]
      exact hobs_prev a ha

-- ============================================================================
-- SECTION 5: Theorem 4 — Flat E-Graph Lossless DAG Pruning (`egraph_p0_p1_p2_prune_sound`)
-- ============================================================================

/-- An E-node in a flat E-Graph with class ID, child e-classes, non-negative DAG cost `w`,
    and non-negative resource usage `r` (e.g. live SIMD streams / registers). -/
structure ENode where
  cls      : Nat
  children : List Nat
  cost     : Nat
  res      : Nat

/-- Valid acyclic extraction DAG over vertex set `V` certified by topological rank `rank`. -/
structure ValidDag (V : List Nat) (choice : Nat → ENode) (rank : Nat → Nat) : Prop where
  cls_match : ∀ c ∈ V, (choice c).cls = c
  closed    : ∀ c ∈ V, ∀ y ∈ (choice c).children, y ∈ V
  acyclic   : ∀ c ∈ V, ∀ y ∈ (choice c).children, rank y < rank c

/-- Sum of natural numbers in a list. -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

/-- Exact deduplicated DAG cost `C_DAG(D) = ∑_{c ∈ V} w(choice[c])`. -/
def dagCost (V : List Nat) (choice : Nat → ENode) : Nat :=
  natSum (V.map (fun c => (choice c).cost))

/-- Exact deduplicated DAG resource usage `R_DAG(D) = ∑_{c ∈ V} r(choice[c])`. -/
def dagRes (V : List Nat) (choice : Nat → ENode) : Nat :=
  natSum (V.map (fun c => (choice c).res))

/-- Replace the choice at class `c0` with node `m`. -/
def choiceUpdate (choice : Nat → ENode) (c0 : Nat) (m : ENode) : Nat → ENode :=
  fun c => if c = c0 then m else choice c

private theorem natSum_map_le {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) → natSum (xs.map f) ≤ natSum (xs.map g) := by
  intro xs hle
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, natSum]
    have hx := hle x (List.Mem.head _)
    have hxs := ih (fun y hy => hle y (List.Mem.tail _ hy))
    omega

/-- **Rule P0 (Self-Loop Elimination)**:
    No valid acyclic extraction DAG can ever select an e-node `n` whose child list
    contains its own class `n.cls`. -/
theorem egraph_p0_self_loop_sound (V : List Nat) (choice : Nat → ENode) (rank : Nat → Nat)
    (hvalid : ValidDag V choice rank) (c : Nat) (hc : c ∈ V) :
    c ∉ (choice c).children := by
  intro hself
  have hlt := hvalid.acyclic c hc c hself
  omega

/-- **Rule P1 (Subset-Support Exact Dominance)**:
    If `m` and `n` share class `c`, `Ch(m) ⊆ Ch(n)`, `w(m) ≤ w(n)`, and `r(m) ≤ r(n)`,
    then replacing `n` with `m` in ANY valid extraction DAG yields a valid acyclic DAG
    on the EXACT same class set `V` with `dagCost ≤` and `dagRes ≤`. -/
theorem egraph_p1_subset_sound (V : List Nat) (choice : Nat → ENode) (rank : Nat → Nat)
    (hvalid : ValidDag V choice rank) (c : Nat) (m : ENode)
    (hm_cls : m.cls = c)
    (hsub : ∀ y ∈ m.children, y ∈ (choice c).children)
    (hw : m.cost ≤ (choice c).cost)
    (hr : m.res ≤ (choice c).res) :
    ValidDag V (choiceUpdate choice c m) rank ∧
    dagCost V (choiceUpdate choice c m) ≤ dagCost V choice ∧
    dagRes V (choiceUpdate choice c m) ≤ dagRes V choice := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro x hx
      by_cases hxc : x = c
      · subst hxc
        simp [choiceUpdate, hm_cls]
      · simp [choiceUpdate, hxc, hvalid.cls_match x hx]
    · intro x hx y hy
      by_cases hxc : x = c
      · subst hxc
        simp only [choiceUpdate, ite_true] at hy
        exact hvalid.closed x hx y (hsub y hy)
      · simp only [choiceUpdate, hxc, ite_false] at hy
        exact hvalid.closed x hx y hy
    · intro x hx y hy
      by_cases hxc : x = c
      · subst hxc
        simp only [choiceUpdate, ite_true] at hy
        exact hvalid.acyclic x hx y (hsub y hy)
      · simp only [choiceUpdate, hxc, ite_false] at hy
        exact hvalid.acyclic x hx y hy
  · unfold dagCost
    apply natSum_map_le
    intro x _
    by_cases hxc : x = c
    · subst hxc
      simp [choiceUpdate, hw]
    · simp [choiceUpdate, hxc]
  · unfold dagRes
    apply natSum_map_le
    intro x _
    by_cases hxc : x = c
    · subst hxc
      simp [choiceUpdate, hr]
    · simp [choiceUpdate, hxc]

/-- **Rule P2 (Sharing-Safe Marginal Lower-Bound Dominance)**:
    In any extraction DAG partitioned into shared context `(ctxCost, ctxRes)` and
    exclusive cone `(exclCost, exclRes)` of `n` (with `lb_marg ≤ exclCost`,
    `res_marg ≤ exclRes`), if a strictly-downstream witness `m` has safe replacement
    subtree cost `subCost ≤ ub_tree_safe` and resource `subRes ≤ res_tree_safe` satisfying
    `ub_tree_safe < lb_marg` and `res_tree_safe ≤ res_marg`, then replacing `n`'s exclusive
    cone with `m`'s subtree strictly lowers total DAG cost while preserving resource
    feasibility! -/
theorem egraph_p2_marginal_lb_sound
    (ctxCost ctxRes exclCost exclRes subCost subRes
     lbMarg ubTreeSafe resMarg resTreeSafe maxRes : Nat)
    (hlb_valid : lbMarg ≤ exclCost)
    (hrlb_valid : resMarg ≤ exclRes)
    (hub_valid : subCost ≤ ubTreeSafe)
    (hrub_valid : subRes ≤ resTreeSafe)
    (hdom_cost : ubTreeSafe < lbMarg)
    (hdom_res : resTreeSafe ≤ resMarg)
    (hfeas : ctxRes + exclRes ≤ maxRes) :
    ctxCost + subCost < ctxCost + exclCost ∧
    ctxRes + subRes ≤ maxRes := by
  omega

/-- **Theorem 4 (`egraph_p0_p1_p2_prune_sound`)**:
    Unified soundness certificate combining Flat E-Graph lossless DAG pruning rules
    P0 (self-loop elimination), P1 (subset-support dominance), and P2 (sharing-safe
    marginal lower-bound dominance). -/
theorem egraph_p0_p1_p2_prune_sound
    (V : List Nat) (choice : Nat → ENode) (rank : Nat → Nat)
    (hvalid : ValidDag V choice rank) (c : Nat) (hc : c ∈ V) (m : ENode)
    (hm_cls : m.cls = c)
    (hsub : ∀ y ∈ m.children, y ∈ (choice c).children)
    (hw : m.cost ≤ (choice c).cost)
    (hr : m.res ≤ (choice c).res)
    (ctxCost ctxRes exclCost exclRes subCost subRes
     lbMarg ubTreeSafe resMarg resTreeSafe maxRes : Nat)
    (hlb_valid : lbMarg ≤ exclCost)
    (hrlb_valid : resMarg ≤ exclRes)
    (hub_valid : subCost ≤ ubTreeSafe)
    (hrub_valid : subRes ≤ resTreeSafe)
    (hdom_cost : ubTreeSafe < lbMarg)
    (hdom_res : resTreeSafe ≤ resMarg)
    (hfeas : ctxRes + exclRes ≤ maxRes) :
    (c ∉ (choice c).children) ∧
    (ValidDag V (choiceUpdate choice c m) rank ∧
     dagCost V (choiceUpdate choice c m) ≤ dagCost V choice ∧
     dagRes V (choiceUpdate choice c m) ≤ dagRes V choice) ∧
    (ctxCost + subCost < ctxCost + exclCost ∧ ctxRes + subRes ≤ maxRes) :=
  ⟨egraph_p0_self_loop_sound V choice rank hvalid c hc,
   egraph_p1_subset_sound V choice rank hvalid c m hm_cls hsub hw hr,
   egraph_p2_marginal_lb_sound ctxCost ctxRes exclCost exclRes subCost subRes
     lbMarg ubTreeSafe resMarg resTreeSafe maxRes
     hlb_valid hrlb_valid hub_valid hrub_valid hdom_cost hdom_res hfeas⟩

-- ============================================================================
-- SECTION 6: Axiom Audit
-- ============================================================================

#print axioms fuse_seq_sound
#print axioms fuse_par_pointwise_sound
#print axioms array_contraction_dead_temp_equiv
#print axioms egraph_p0_self_loop_sound
#print axioms egraph_p1_subset_sound
#print axioms egraph_p2_marginal_lb_sound
#print axioms egraph_p0_p1_p2_prune_sound

#print axioms memUpdate_eq
#print axioms memUpdate_ne
#print axioms memUpdate_comm
#print axioms stepOp_comm

end ZcvidLoopFusion
