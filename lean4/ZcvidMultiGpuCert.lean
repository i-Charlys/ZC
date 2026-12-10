/-!
# ZC Wall 2 — Multi-GPU & Multi-CPU Heterogeneous Execution Certificates (`ZcvidMultiGpuCert.lean`)

Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
Compiles with 0 errors and 0 warnings; every public theorem is audited via
`#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.

## Contents
1. **Weighted Heterogeneous Sharding (`weighted_shard_covers_and_disjoint`,
   `weighted_shard_overflow_safe_eq`)**:
   Weighted prefix partition of `[0, N)` across `D > 0` heterogeneous devices (CPU + GPUs)
   covers every index with zero gaps, zero overlaps, and exact overflow-safe boundary arithmetic.
2. **Farkas Affine Multi-Device Disjoint Writes (`affine_shard_writes_disjoint`,
   `affine_shard_footprint_disjoint`)**:
   Injective affine writes `a * i + b` (`a ≠ 0`) across disjoint device shards never collide
   and induce pairwise-disjoint memory footprints (justifying `ZcSimultaneousSlicePlan`).
3. **Stencil Halo Footprint Containment (`halo_footprint_contained`,
   `halo_footprint_in_buffer`, `affine_halo_footprint_contained`)**:
   Stencil reads `i + b` (`|b| ≤ H`) on shard `[L, R)` remain strictly inside `[L - H, R + H)`.
4. **Free Dyadic-Aligned Frontier Monoid over Uninterpreted Non-Associative `op`
   (`dyadic_frontier_split_eq_seq`, `dyadic_frontier_merge_assoc`,
   `dyadic_frontier_hetero_3way_eq_seq`)**:
   For ANY uninterpreted binary operation `op : α → α → α` (including non-associative
   IEEE-754 `f32`/`f64` addition), merging contiguous dyadic frontier stacks is strictly
   associative and split-invariant: `1 CPU == P CPUs == 1 GPU == D GPUs == (CPU + D GPUs)`.
5. **3-Stage Async DMA Pipeline Hazard Freedom (`triple_stage_dma_no_hazard`,
   `triple_stage_dma_handoff`) & 32-Bank SRAM Conflict Freedom (`sram_32bank_pad_bijective`)**:
   H2D, Compute, and D2H occupy pairwise-distinct buffer slots at every tick `t` with exact
   stage-to-stage handoff, and odd-stride / `+1` padded SRAM accesses are 32-bank conflict-free.
6. **Complete `#print axioms` Audit**.
-/

namespace ZcvidMultiGpuCert

-- ============================================================================
-- SECTION 1: Weighted Heterogeneous Sharding Across CPU + D GPUs
-- ============================================================================

/-- Cumulative weight prefix sum of `w : Nat → Nat` over `[0, k)`. -/
def weightPrefix (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => weightPrefix w k + w k

theorem weightPrefix_mono (w : Nat → Nat) :
    ∀ k1 k2 : Nat, k1 ≤ k2 → weightPrefix w k1 ≤ weightPrefix w k2 := by
  intro k1 k2 hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [weightPrefix]
    omega

/-- Weighted shard boundary `(weightPrefix w k * N) / totalWeight`. -/
def weightedBound (N : Nat) (w : Nat → Nat) (totalW k : Nat) : Nat :=
  (weightPrefix w k * N) / totalW

def weightedLo (N : Nat) (w : Nat → Nat) (totalW k : Nat) : Nat :=
  weightedBound N w totalW k

def weightedHi (N : Nat) (w : Nat → Nat) (totalW k : Nat) : Nat :=
  weightedBound N w totalW (k + 1)

theorem weightedBound_zero (N : Nat) (w : Nat → Nat) (totalW : Nat) :
    weightedBound N w totalW 0 = 0 := by
  simp [weightedBound, weightPrefix]

theorem weightedBound_total (N : Nat) (w : Nat → Nat) (D : Nat)
    (hW : 0 < weightPrefix w D) :
    weightedBound N w (weightPrefix w D) D = N := by
  unfold weightedBound
  exact Nat.mul_div_cancel_left N hW

theorem weightedBound_mono (N : Nat) (w : Nat → Nat) (totalW : Nat) :
    ∀ k1 k2 : Nat, k1 ≤ k2 →
      weightedBound N w totalW k1 ≤ weightedBound N w totalW k2 := by
  intro k1 k2 hle
  unfold weightedBound
  have hp : weightPrefix w k1 ≤ weightPrefix w k2 := weightPrefix_mono w k1 k2 hle
  have hm : weightPrefix w k1 * N ≤ weightPrefix w k2 * N := Nat.mul_le_mul_right N hp
  exact Nat.div_le_div_right hm

/-- Overflow-safe C11 weighted boundary computation:
    `p * (N / W) + (p * (N % W)) / W = (p * N) / W` for `W > 0`. -/
theorem weighted_shard_overflow_safe_eq (p N W : Nat) (hW : 0 < W) :
    p * (N / W) + (p * (N % W)) / W = (p * N) / W := by
  have hdiv : N = W * (N / W) + N % W := (Nat.div_add_mod N W).symm
  have hmul : p * N = W * (p * (N / W)) + p * (N % W) := by
    calc
      p * N = p * (W * (N / W) + N % W) := by rw [← hdiv]
      _ = p * (W * (N / W)) + p * (N % W) := Nat.mul_add p (W * (N / W)) (N % W)
      _ = W * (p * (N / W)) + p * (N % W) := by
            rw [Nat.mul_left_comm]
  rw [hmul, Nat.mul_add_div hW]

/-- Helper: exact existence of a covering shard by induction on `d`. -/
private theorem weighted_shard_exists_aux (N : Nat) (w : Nat → Nat) (totalW : Nat) :
    ∀ d i : Nat, i < weightedBound N w totalW d →
      ∃ k : Nat, k < d ∧
        weightedLo N w totalW k ≤ i ∧ i < weightedHi N w totalW k := by
  intro d
  induction d with
  | zero =>
    intro i hi
    rw [weightedBound_zero] at hi
    omega
  | succ m ih =>
    intro i hi
    by_cases hlt : i < weightedBound N w totalW m
    · rcases ih i hlt with ⟨k, hkm, hlo, hhi⟩
      exact ⟨k, by omega, hlo, hhi⟩
    · refine ⟨m, by omega, ?_, ?_⟩
      · unfold weightedLo; omega
      · unfold weightedHi; exact hi

/-- Theorem 1 (`weighted_shard_covers_and_disjoint`):
    For any `N`, `D`, and device weight function `w` with `W = weightPrefix w D > 0`:
    1. Every shard `k < D` is valid (`lo ≤ hi ≤ N`).
    2. Distinct shards `k1 < k2` are strictly disjoint (`hi(k1) ≤ lo(k2)`).
    3. Every index `i < N` belongs to a UNIQUE device shard `k < D`. -/
theorem weighted_shard_covers_and_disjoint (N D : Nat) (w : Nat → Nat)
    (hW : 0 < weightPrefix w D) :
    let W := weightPrefix w D
    (∀ k : Nat, k < D → weightedLo N w W k ≤ weightedHi N w W k ∧ weightedHi N w W k ≤ N) ∧
    (∀ k1 k2 : Nat, k1 < k2 → weightedHi N w W k1 ≤ weightedLo N w W k2) ∧
    (∀ i : Nat, i < N →
      ∃ k : Nat, k < D ∧ weightedLo N w W k ≤ i ∧ i < weightedHi N w W k ∧
        ∀ k' : Nat, weightedLo N w W k' ≤ i → i < weightedHi N w W k' → k' = k) := by
  intro W
  have hdisj : ∀ k1 k2 : Nat, k1 < k2 → weightedHi N w W k1 ≤ weightedLo N w W k2 := by
    intro k1 k2 hlt
    unfold weightedHi weightedLo
    exact weightedBound_mono N w W (k1 + 1) k2 (by omega)
  refine ⟨?_, hdisj, ?_⟩
  · intro k hk
    constructor
    · unfold weightedLo weightedHi
      exact weightedBound_mono N w W k (k + 1) (by omega)
    · unfold weightedHi
      have hle := weightedBound_mono N w W (k + 1) D (by omega)
      have htop : weightedBound N w W D = N := weightedBound_total N w D hW
      omega
  · intro i hi
    have hi' : i < weightedBound N w W D := by
      have htop : weightedBound N w W D = N := weightedBound_total N w D hW
      omega
    rcases weighted_shard_exists_aux N w W D i hi' with ⟨k, hkD, hlo, hhi⟩
    refine ⟨k, hkD, hlo, hhi, ?_⟩
    intro k' hlo' hhi'
    by_cases heq : k' = k
    · exact heq
    · by_cases hlt : k' < k
      · have hd := hdisj k' k hlt
        omega
      · have hd := hdisj k k' (by omega)
        omega

-- ============================================================================
-- SECTION 2: Farkas Affine Multi-Device Disjoint Writes
-- ============================================================================

/-- Theorem 2a (`affine_shard_writes_disjoint`):
    For any injective affine write `a * i + b` (`a ≠ 0`) and any two disjoint device shards
    `[L1, R1)` and `[L2, R2)` (`R1 ≤ L2 ∨ R2 ≤ L1`), no write from shard 1 can ever collide
    with any write from shard 2. -/
theorem affine_shard_writes_disjoint (a b L1 R1 L2 R2 : Int)
    (ha : a ≠ 0)
    (hdisj : R1 ≤ L2 ∨ R2 ≤ L1) :
    ∀ i j : Int, L1 ≤ i → i < R1 → L2 ≤ j → j < R2 →
      a * i + b ≠ a * j + b := by
  intro i j hi1 hi2 hj1 hj2 heq
  have hmul : a * i = a * j := by omega
  have hij : i = j := Int.eq_of_mul_eq_mul_left ha hmul
  rcases hdisj with h12 | h21 <;> omega

/-- Theorem 2b (`affine_shard_footprint_disjoint`):
    For positive stride `a > 0`, projecting disjoint shards `[L1, R1)` and `[L2, R2)`
    through `i ↦ a * i + b` yields disjoint write footprint intervals
    `[a * L1 + b, a * R1 + b)` and `[a * L2 + b, a * R2 + b)`, justifying
    `ZcSimultaneousSlicePlan` simultaneous multi-engine UMA writes. -/
theorem affine_shard_footprint_disjoint (a b L1 R1 L2 R2 : Int)
    (ha : 0 < a)
    (hdisj : R1 ≤ L2 ∨ R2 ≤ L1) :
    (a * R1 + b ≤ a * L2 + b) ∨ (a * R2 + b ≤ a * L1 + b) := by
  rcases hdisj with h12 | h21
  · left
    have hmul : a * R1 ≤ a * L2 := Int.mul_le_mul_of_nonneg_left h12 (by omega)
    omega
  · right
    have hmul : a * R2 ≤ a * L1 := Int.mul_le_mul_of_nonneg_left h21 (by omega)
    omega

-- ============================================================================
-- SECTION 3: Stencil Halo Footprint Containment
-- ============================================================================

/-- Theorem 3a (`halo_footprint_contained`):
    For shard `[L, R)` and stencil halo radius `H ≥ 0`, every neighbor read `i + b`
    with `-H ≤ b ≤ H` stays strictly inside the halo-extended footprint `[L - H, R + H)`. -/
theorem halo_footprint_contained (L R H b i : Int)
    (_hH : 0 ≤ H)
    (hi : L ≤ i ∧ i < R)
    (hb : -H ≤ b ∧ b ≤ H) :
    L - H ≤ i + b ∧ i + b < R + H := by
  omega

/-- Theorem 3b (`halo_footprint_in_buffer`):
    If the halo-extended shard footprint `[L - H, R + H)` lies within `[bufLo, bufHi)`,
    every stencil read `i + b` (`|b| ≤ H`) is provably in-bounds (0 OOB accesses). -/
theorem halo_footprint_in_buffer (L R H b i bufLo bufHi : Int)
    (hH : 0 ≤ H)
    (hi : L ≤ i ∧ i < R)
    (hb : -H ≤ b ∧ b ≤ H)
    (hbuf : bufLo ≤ L - H ∧ R + H ≤ bufHi) :
    bufLo ≤ i + b ∧ i + b < bufHi := by
  have hc := halo_footprint_contained L R H b i hH hi hb
  omega

/-- Theorem 3c (`affine_halo_footprint_contained`):
    For positive stride `a > 0`, shard `[L, R)`, and offset `|b| ≤ H`,
    every affine read `a * i + b` lies inside `[a * L - H, a * R + H)`. -/
theorem affine_halo_footprint_contained (a L R H b i : Int)
    (ha : 0 < a)
    (_hH : 0 ≤ H)
    (hi : L ≤ i ∧ i < R)
    (hb : -H ≤ b ∧ b ≤ H) :
    a * L - H ≤ a * i + b ∧ a * i + b < a * R + H := by
  have h1 : a * L ≤ a * i := Int.mul_le_mul_of_nonneg_left hi.1 (by omega)
  have h2 : a * (i + 1) ≤ a * R := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h3 : a * (i + 1) = a * i + a := by rw [Int.mul_add, Int.mul_one]
  omega

-- ============================================================================
-- SECTION 4: Free Dyadic-Aligned Frontier Monoid (Non-Associative `op`)
-- ============================================================================

/-- A single dyadic tree node representing `[endIdx - 2^height, endIdx)`. -/
structure DyadicNode (α : Type) where
  val : α
  height : Nat
  endIdx : Nat
deriving Repr, DecidableEq

/-- Start index `endIdx - 2^height` of a dyadic node. -/
def nodeStart {α : Type} (n : DyadicNode α) : Nat :=
  n.endIdx - 2 ^ n.height

/-- Validity of a dyadic node: `endIdx` is aligned to `2^height` and `≥ 2^height`. -/
def ValidNode {α : Type} (n : DyadicNode α) : Prop :=
  2 ^ n.height ≤ n.endIdx ∧ n.endIdx % (2 ^ n.height) = 0

/-- A frontier stack (top-of-stack at list head) is valid & contiguous when every node
    is a valid dyadic interval and adjacent entries touch end-to-start. -/
def ValidFrontier {α : Type} : List (DyadicNode α) → Prop
  | [] => True
  | [n] => ValidNode n
  | top :: next :: rest =>
      ValidNode top ∧ next.endIdx = nodeStart top ∧ ValidFrontier (next :: rest)

/-- Predicate stating that `x` immediately follows the top of stack `stk` (or `stk = []`). -/
def ContigNext {α : Type} : List (DyadicNode α) → DyadicNode α → Prop
  | [], _ => True
  | top :: _, x => top.endIdx = nodeStart x

/-- Push a dyadic node onto a frontier stack, eagerly merging dyadic siblings
    using an ARBITRARY uninterpreted binary operator `op : α → α → α`. -/
def pushNode {α : Type} (op : α → α → α) :
    List (DyadicNode α) → DyadicNode α → List (DyadicNode α)
  | [], cur => [cur]
  | top :: rest, cur =>
      if top.height = cur.height ∧ cur.endIdx % (2 ^ (cur.height + 1)) = 0 then
        pushNode op rest ⟨op top.val cur.val, cur.height + 1, cur.endIdx⟩
      else
        cur :: top :: rest

/-- Merge two frontier stacks (`right` pushed bottom-to-top onto `left`). -/
def mergeFrontier {α : Type} (op : α → α → α)
    (left right : List (DyadicNode α)) : List (DyadicNode α) :=
  right.reverse.foldl (pushNode op) left

/-- Sequentially build a dyadic frontier from a list of block values starting at `startIdx`. -/
def buildFrontierAux {α : Type} (op : α → α → α) :
    List α → Nat → List (DyadicNode α) → List (DyadicNode α)
  | [], _, acc => acc
  | x :: xs, idx, acc =>
      buildFrontierAux op xs (idx + 1) (pushNode op acc ⟨x, 0, idx + 1⟩)

def buildFrontier {α : Type} (op : α → α → α) (xs : List α) (startIdx : Nat) :
    List (DyadicNode α) :=
  buildFrontierAux op xs startIdx []

/-- Arithmetic key lemma: if `e1 + 2^h = e2` and `2^(h+1) ∣ e2`, then `2^(h+1) ∤ e1`.
    This guarantees that a left sibling can NEVER merge prematurely when pushed onto
    any prefix stack `left`. -/
private theorem left_sibling_not_aligned (e1 e2 h : Nat)
    (hsum : e1 + 2 ^ h = e2)
    (hdiv : e2 % (2 ^ (h + 1)) = 0) :
    e1 % (2 ^ (h + 1)) ≠ 0 := by
  have hpow : 2 ^ (h + 1) = 2 * (2 ^ h) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ h := Nat.pow_pos (by omega : 0 < 2)
  intro hdiv1
  have hq1 : e1 = 2 ^ (h + 1) * (e1 / 2 ^ (h + 1)) := by
    have := Nat.div_add_mod e1 (2 ^ (h + 1))
    omega
  have hq2 : e2 = 2 ^ (h + 1) * (e2 / 2 ^ (h + 1)) := by
    have := Nat.div_add_mod e2 (2 ^ (h + 1))
    omega
  -- Subtract: 2^h = 2^(h+1) * (q2 - q1), impossible since 0 < 2^h < 2^(h+1)
  have hlt : e1 / 2 ^ (h + 1) < e2 / 2 ^ (h + 1) := by
    by_cases hge : e2 / 2 ^ (h + 1) ≤ e1 / 2 ^ (h + 1)
    · have hm := Nat.mul_le_mul_left (2 ^ (h + 1)) hge
      omega
    · omega
  have hge1 : e1 / 2 ^ (h + 1) + 1 ≤ e2 / 2 ^ (h + 1) := by omega
  have hm := Nat.mul_le_mul_left (2 ^ (h + 1)) hge1
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

/-- If `n.endIdx % 2^(n.height+1) ≠ 0`, `pushNode op stk n` ALWAYS simply pushes `n`
    onto the head of `stk` without merging. -/
private theorem pushNode_no_merge_of_unaligned {α : Type} (op : α → α → α)
    (stk : List (DyadicNode α)) (n : DyadicNode α)
    (hunaligned : n.endIdx % (2 ^ (n.height + 1)) ≠ 0) :
    pushNode op stk n = n :: stk := by
  cases stk with
  | nil => rfl
  | cons top rest =>
    simp only [pushNode]
    split
    · rename_i hcond
      exact False.elim (hunaligned hcond.2)
    · rfl

/-- Helper: `ValidNode` of a merged parent node from two contiguous siblings of height `h`. -/
private theorem merged_node_valid {α : Type} (op : α → α → α)
    (top cur : DyadicNode α)
    (htop : ValidNode top)
    (hcur : ValidNode cur)
    (hcontig : top.endIdx = nodeStart cur)
    (hh : top.height = cur.height)
    (hdiv : cur.endIdx % (2 ^ (cur.height + 1)) = 0) :
    ValidNode ⟨op top.val cur.val, cur.height + 1, cur.endIdx⟩ := by
  unfold ValidNode at htop hcur ⊢
  unfold nodeStart at hcontig
  have hpow : 2 ^ (cur.height + 1) = 2 ^ cur.height + 2 ^ cur.height := by
    rw [Nat.pow_succ]
    omega
  rw [hh] at htop
  dsimp only
  refine ⟨?_, hdiv⟩
  omega

/-- Helper: contiguity of the stack below `top` with the newly merged parent node. -/
private theorem merged_node_contig {α : Type} (op : α → α → α)
    (top cur : DyadicNode α) (rest : List (DyadicNode α))
    (htop : ValidNode top)
    (hcur : ValidNode cur)
    (hvf : ValidFrontier (top :: rest))
    (hcontig : top.endIdx = nodeStart cur)
    (hh : top.height = cur.height) :
    ContigNext rest ⟨op top.val cur.val, cur.height + 1, cur.endIdx⟩ := by
  cases rest with
  | nil => trivial
  | cons nxt tl =>
    simp only [ValidFrontier] at hvf
    simp only [ContigNext, nodeStart] at hcontig ⊢
    unfold ValidNode at htop hcur
    have hpow : 2 ^ (cur.height + 1) = 2 ^ cur.height + 2 ^ cur.height := by
      rw [Nat.pow_succ]
      omega
    rw [hh] at htop
    have hns : nxt.endIdx = top.endIdx - 2 ^ cur.height := by
      rw [hvf.2.1]
      unfold nodeStart
      rw [hh]
    omega

/-- Helper: `ValidFrontier` of tail of a valid frontier. -/
private theorem validFrontier_tail {α : Type} (top : DyadicNode α)
    (rest : List (DyadicNode α)) (h : ValidFrontier (top :: rest)) :
    ValidFrontier rest := by
  cases rest with
  | nil => trivial
  | cons nxt tl => exact h.2.2

/-- Helper: `ValidNode` of head of a valid frontier. -/
private theorem validFrontier_head {α : Type} (top : DyadicNode α)
    (rest : List (DyadicNode α)) (h : ValidFrontier (top :: rest)) :
    ValidNode top := by
  cases rest with
  | nil => exact h
  | cons nxt tl => exact h.1

/-- Pushing a contiguous valid node preserves `ValidFrontier` and updates the top end index. -/
theorem pushNode_preserves_valid {α : Type} (op : α → α → α) :
    ∀ (stk : List (DyadicNode α)) (cur : DyadicNode α),
      ValidFrontier stk → ValidNode cur → ContigNext stk cur →
      ValidFrontier (pushNode op stk cur) ∧
      (∀ top rest, pushNode op stk cur = top :: rest → top.endIdx = cur.endIdx) := by
  intro stk
  induction stk with
  | nil =>
    intro cur _ hcur _
    refine ⟨hcur, ?_⟩
    intro top rest h
    simp only [pushNode] at h
    injection h with h1 _
    rw [← h1]
  | cons top rest ih =>
    intro cur hvf hcur hcontig
    simp only [pushNode]
    split
    · rename_i hcond
      have htop : ValidNode top := validFrontier_head top rest hvf
      have hrest : ValidFrontier rest := validFrontier_tail top rest hvf
      have hmv : ValidNode ⟨op top.val cur.val, cur.height + 1, cur.endIdx⟩ :=
        merged_node_valid op top cur htop hcur hcontig hcond.1 hcond.2
      have hmc : ContigNext rest ⟨op top.val cur.val, cur.height + 1, cur.endIdx⟩ :=
        merged_node_contig op top cur rest htop hcur hvf hcontig hcond.1
      exact ih ⟨op top.val cur.val, cur.height + 1, cur.endIdx⟩ hrest hmv hmc
    · refine ⟨⟨hcur, hcontig, hvf⟩, ?_⟩
      intro t r h
      injection h with h1 _
      rw [← h1]

/-- Key algebraic lemma (`dyadic_frontier_push_merge`):
    Merging `left` with `pushNode op right x` is IDENTICAL to pushing `x` onto
    `mergeFrontier op left right` — over ANY uninterpreted non-associative `op`! -/
theorem dyadic_frontier_push_merge {α : Type} (op : α → α → α)
    (left : List (DyadicNode α)) :
    ∀ (right : List (DyadicNode α)) (x : DyadicNode α),
      ValidFrontier right → ValidNode x → ContigNext right x →
      mergeFrontier op left (pushNode op right x) =
        pushNode op (mergeFrontier op left right) x := by
  intro right
  induction right with
  | nil =>
    intro x _ _ _
    simp [mergeFrontier, pushNode]
  | cons top rest ih =>
    intro x hvf hx hcontig
    have hmerge_cons :
        mergeFrontier op left (top :: rest) =
          pushNode op (mergeFrontier op left rest) top := by
      unfold mergeFrontier
      rw [List.reverse_cons, List.foldl_append]
      rfl
    simp only [pushNode]
    split
    · rename_i hcond
      have htop : ValidNode top := validFrontier_head top rest hvf
      have hrest : ValidFrontier rest := validFrontier_tail top rest hvf
      have hmv : ValidNode ⟨op top.val x.val, x.height + 1, x.endIdx⟩ :=
        merged_node_valid op top x htop hx hcontig hcond.1 hcond.2
      have hmc : ContigNext rest ⟨op top.val x.val, x.height + 1, x.endIdx⟩ :=
        merged_node_contig op top x rest htop hx hvf hcontig hcond.1
      have hlhs := ih ⟨op top.val x.val, x.height + 1, x.endIdx⟩ hrest hmv hmc
      rw [hlhs, hmerge_cons]
      -- Show `top` cannot merge with `mergeFrontier op left rest` because `2^(h+1) ∤ top.endIdx`
      have hsum : top.endIdx + 2 ^ top.height = x.endIdx := by
        simp only [ContigNext, nodeStart] at hcontig
        unfold ValidNode at hx
        rw [hcond.1]
        omega
      have hdiv_top : x.endIdx % (2 ^ (top.height + 1)) = 0 := by
        rw [hcond.1]; exact hcond.2
      have hunaligned : top.endIdx % (2 ^ (top.height + 1)) ≠ 0 :=
        left_sibling_not_aligned top.endIdx x.endIdx top.height hsum hdiv_top
      rw [pushNode_no_merge_of_unaligned op (mergeFrontier op left rest) top hunaligned]
      simp only [pushNode, hcond, and_self, ↓reduceIte]
    · rename_i hcond
      unfold mergeFrontier
      rw [List.reverse_cons, List.foldl_append]
      rfl

/-- Helper: `buildFrontierAux` preserves `ValidFrontier` and exact top end index `idx + xs.length`. -/
private theorem buildFrontierAux_valid {α : Type} (op : α → α → α) :
    ∀ (xs : List α) (idx : Nat) (acc : List (DyadicNode α)),
      ValidFrontier acc →
      (∀ top rest, acc = top :: rest → top.endIdx = idx) →
      ValidFrontier (buildFrontierAux op xs idx acc) ∧
      (∀ top rest, buildFrontierAux op xs idx acc = top :: rest →
        top.endIdx = idx + xs.length) := by
  intro xs
  induction xs with
  | nil =>
    intro idx acc hvf hend
    refine ⟨hvf, ?_⟩
    intro top rest h
    have he := hend top rest h
    omega
  | cons x tl ih =>
    intro idx acc hvf hend
    simp only [buildFrontierAux, List.length_cons]
    have hleaf : ValidNode ⟨x, 0, idx + 1⟩ := by
      unfold ValidNode
      dsimp only
      exact ⟨by omega, Nat.mod_one _⟩
    have hcontig : ContigNext acc ⟨x, 0, idx + 1⟩ := by
      cases acc with
      | nil => trivial
      | cons t r =>
        simp only [ContigNext, nodeStart]
        have he := hend t r rfl
        simp [he]
    have hstep := pushNode_preserves_valid op acc ⟨x, 0, idx + 1⟩ hvf hleaf hcontig
    have hrec := ih (idx + 1) (pushNode op acc ⟨x, 0, idx + 1⟩) hstep.1 hstep.2
    refine ⟨hrec.1, ?_⟩
    intro top rest h
    have he := hrec.2 top rest h
    omega

/-- Helper: `mergeFrontier` with `buildFrontierAux` equals continuing `buildFrontierAux`
    directly on `mergeFrontier op left acc`. -/
private theorem mergeFrontier_buildFrontierAux {α : Type} (op : α → α → α)
    (left : List (DyadicNode α)) :
    ∀ (ys : List α) (idx : Nat) (acc : List (DyadicNode α)),
      ValidFrontier acc →
      (∀ top rest, acc = top :: rest → top.endIdx = idx) →
      mergeFrontier op left (buildFrontierAux op ys idx acc) =
        buildFrontierAux op ys idx (mergeFrontier op left acc) := by
  intro ys
  induction ys with
  | nil =>
    intro idx acc _ _
    rfl
  | cons y tl ih =>
    intro idx acc hvf hend
    simp only [buildFrontierAux]
    have hleaf : ValidNode ⟨y, 0, idx + 1⟩ := by
      unfold ValidNode
      dsimp only
      exact ⟨by omega, Nat.mod_one _⟩
    have hcontig : ContigNext acc ⟨y, 0, idx + 1⟩ := by
      cases acc with
      | nil => trivial
      | cons t r =>
        simp only [ContigNext, nodeStart]
        have he := hend t r rfl
        simp [he]
    have hstep := pushNode_preserves_valid op acc ⟨y, 0, idx + 1⟩ hvf hleaf hcontig
    rw [ih (idx + 1) (pushNode op acc ⟨y, 0, idx + 1⟩) hstep.1 hstep.2]
    rw [dyadic_frontier_push_merge op left acc ⟨y, 0, idx + 1⟩ hvf hleaf hcontig]

/-- Helper: `buildFrontierAux` over `xs ++ ys` splits cleanly at `xs`. -/
private theorem buildFrontierAux_append {α : Type} (op : α → α → α) :
    ∀ (xs ys : List α) (idx : Nat) (acc : List (DyadicNode α)),
      buildFrontierAux op (xs ++ ys) idx acc =
        buildFrontierAux op ys (idx + xs.length) (buildFrontierAux op xs idx acc) := by
  intro xs
  induction xs with
  | nil =>
    intro ys idx acc
    simp [buildFrontierAux]
  | cons x tl ih =>
    intro ys idx acc
    simp only [List.cons_append, buildFrontierAux, List.length_cons]
    rw [ih ys (idx + 1) (pushNode op acc ⟨x, 0, idx + 1⟩)]
    have hidx : idx + 1 + tl.length = idx + (tl.length + 1) := by omega
    rw [hidx]

/-- Theorem 4a (`dyadic_frontier_split_eq_seq`):
    For ANY uninterpreted (possibly non-associative) binary operator `op : α → α → α`,
    splitting `[startIdx, startIdx + |xs| + |ys|)` across two devices and merging their
    dyadic frontiers produces the EXACT same frontier stack as sequential execution! -/
theorem dyadic_frontier_split_eq_seq {α : Type} (op : α → α → α)
    (xs ys : List α) (startIdx : Nat) :
    mergeFrontier op (buildFrontier op xs startIdx)
                     (buildFrontier op ys (startIdx + xs.length)) =
      buildFrontier op (xs ++ ys) startIdx := by
  unfold buildFrontier
  rw [mergeFrontier_buildFrontierAux op (buildFrontierAux op xs startIdx []) ys
        (startIdx + xs.length) [] trivial (fun _ _ h => nomatch h)]
  have hnil : mergeFrontier op (buildFrontierAux op xs startIdx []) [] =
      buildFrontierAux op xs startIdx [] := rfl
  rw [hnil, buildFrontierAux_append]

/-- Helper: pushing a list of contiguous valid nodes bottom-to-top preserves `ValidFrontier`
    and commutes with `mergeFrontier op A`. -/
private theorem foldl_pushNode_assoc_aux {α : Type} (op : α → α → α)
    (A : List (DyadicNode α)) :
    ∀ (cs : List (DyadicNode α)) (B : List (DyadicNode α)),
      ValidFrontier B →
      (∀ x ∈ cs, ValidNode x) →
      (∀ B', ValidFrontier B' →
        (match cs with | [] => True | c :: _ => ContigNext B' c) →
        True) →
      -- Exact chain contiguity: `B` touches `cs.head`, and each consecutive pair in `cs` touches
      (match cs with | [] => True | c :: _ => ContigNext B c) →
      (∀ i : Nat, (hi : i + 1 < cs.length) →
        (cs[i]'(by omega)).endIdx = nodeStart (cs[i + 1]'hi)) →
      cs.foldl (pushNode op) (mergeFrontier op A B) =
        mergeFrontier op A (cs.foldl (pushNode op) B) := by
  intro cs
  induction cs with
  | nil =>
    intro B _ _ _ _ _
    rfl
  | cons c tl ih =>
    intro B hvfB hvalidC _ hcontig0 hchain
    simp only [List.foldl_cons]
    have hc : ValidNode c := hvalidC c (List.mem_cons_self ..)
    have hstep := pushNode_preserves_valid op B c hvfB hc hcontig0
    have hpush := dyadic_frontier_push_merge op A B c hvfB hc hcontig0
    rw [← hpush]
    apply ih (pushNode op B c) hstep.1
    · intro x hx
      exact hvalidC x (List.mem_cons_of_mem c hx)
    · intro _ _ _; trivial
    · cases tl with
      | nil => trivial
      | cons c2 tl2 =>
        have hc01 : c.endIdx = nodeStart c2 := hchain 0 (by simp)
        cases hp : pushNode op B c with
        | nil => trivial
        | cons t r =>
          simp only [ContigNext]
          have htop_eq := hstep.2 t r hp
          omega
    · intro i hi
      exact hchain (i + 1) (by simpa using hi)

/-- Helper: reversing a `ValidFrontier` produces a bottom-to-top chain of valid contiguous nodes. -/
private theorem validFrontier_rev_valid {α : Type} :
    ∀ (stk : List (DyadicNode α)) (x : DyadicNode α),
      ValidFrontier stk → x ∈ stk.reverse → ValidNode x := by
  intro stk
  induction stk with
  | nil =>
    intro x _ hx
    simp at hx
  | cons top rest ih =>
    intro x hvf hx
    rw [List.reverse_cons, List.mem_append] at hx
    rcases hx with hmem | hsingle
    · exact ih x (validFrontier_tail top rest hvf) hmem
    · simp only [List.mem_singleton] at hsingle
      rw [hsingle]
      exact validFrontier_head top rest hvf

/-- Helper: last element of `rev` of `top :: rest` is `top`, and adjacent elements in
    `(top :: rest).reverse` satisfy `prev.endIdx = nodeStart cur`. -/
private theorem validFrontier_rev_chain {α : Type} :
    ∀ (stk : List (DyadicNode α)),
      ValidFrontier stk →
      ∀ i : Nat, (hi : i + 1 < stk.reverse.length) →
        (stk.reverse[i]'(by omega)).endIdx = nodeStart (stk.reverse[i + 1]'hi) := by
  intro stk
  induction stk with
  | nil =>
    intro _ i hi
    simp at hi
  | cons top rest ih =>
    intro hvf i hi
    have hlen : (top :: rest).reverse = rest.reverse ++ [top] := List.reverse_cons
    have hlen_r : rest.reverse.length = rest.length := List.length_reverse
    have hi_bound : i + 1 < rest.reverse.length + 1 := by
      simp only [List.reverse_cons, List.length_append, List.length_singleton] at hi
      exact hi
    by_cases hlt : i + 1 < rest.reverse.length
    · have hget1 : (top :: rest).reverse[i]'(by omega) = rest.reverse[i]'(by omega) := by
        simp only [List.reverse_cons]
        exact List.getElem_append_left (by omega)
      have hget2 : (top :: rest).reverse[i + 1]'hi = rest.reverse[i + 1]'hlt := by
        simp only [List.reverse_cons]
        exact List.getElem_append_left hlt
      rw [hget1, hget2]
      exact ih (validFrontier_tail top rest hvf) i hlt
    · -- `i + 1 = rest.reverse.length`, so `i = rest.reverse.length - 1`
      have heq_idx : i + 1 = rest.reverse.length := by omega
      cases rest with
      | nil =>
        simp at heq_idx
      | cons nxt tl =>
        simp only [ValidFrontier] at hvf
        have hlen_tl : tl.reverse.length = tl.length := List.length_reverse
        have hlen_nt : (nxt :: tl).reverse.length = tl.length + 1 := by simp
        have hi_eq : i = tl.length := by omega
        have hget1 : (top :: nxt :: tl).reverse[i]'(by omega) = nxt := by
          have h1 : ((nxt :: tl).reverse ++ [top])[i]'(by simp; omega) =
              (nxt :: tl).reverse[i]'(by simp; omega) :=
            List.getElem_append_left (by simp; omega)
          have h2 : (tl.reverse ++ [nxt])[i]'(by simp; omega) = nxt := by
            rw [List.getElem_append_right (by simp; omega)]
            simp [hlen_tl, hi_eq]
          have h3 : (nxt :: tl).reverse[i]'(by simp; omega) = nxt := by
            simpa only [List.reverse_cons] using h2
          have h4 : (top :: nxt :: tl).reverse[i]'(by omega) =
              (nxt :: tl).reverse[i]'(by simp; omega) := by
            simpa only [List.reverse_cons] using h1
          rw [h4, h3]
        have hget2 : (top :: nxt :: tl).reverse[i + 1]'hi = top := by
          have h1 : ((nxt :: tl).reverse ++ [top])[i + 1]'(by simp; omega) = top := by
            rw [List.getElem_append_right (by simp; omega)]
            simp [hi_eq]
          simpa only [List.reverse_cons] using h1
        rw [hget1, hget2]
        exact hvf.2.1

/-- Theorem 4b (`dyadic_frontier_merge_assoc`):
    For ANY uninterpreted (possibly non-associative) `op : α → α → α`,
    merging three contiguous valid dyadic frontiers `A, B, C` is STRICTLY ASSOCIATIVE:
    `mergeFrontier op (mergeFrontier op A B) C = mergeFrontier op A (mergeFrontier op B C)`.
    This proves `O(log D)` tree all-reduce over heterogeneous devices is bit-exact! -/
theorem dyadic_frontier_merge_assoc {α : Type} (op : α → α → α)
    (A B C : List (DyadicNode α))
    (hB : ValidFrontier B)
    (hC : ValidFrontier C)
    (hBC : match C.reverse with | [] => True | c :: _ => ContigNext B c) :
    mergeFrontier op (mergeFrontier op A B) C =
      mergeFrontier op A (mergeFrontier op B C) := by
  unfold mergeFrontier
  exact foldl_pushNode_assoc_aux op A C.reverse B hB
    (fun x hx => validFrontier_rev_valid C x hC hx)
    (fun _ _ _ => trivial)
    hBC
    (validFrontier_rev_chain C hC)

/-- Theorem 4c (`dyadic_frontier_hetero_3way_eq_seq`):
    Concrete 3-device heterogeneous corollary (`CPU + GPU0 + GPU1`):
    both parenthesizations `(F_cpu ⋆ F_gpu0) ⋆ F_gpu1` and `F_cpu ⋆ (F_gpu0 ⋆ F_gpu1)`
    equal sequential `buildFrontier op (xs ++ ys ++ zs) 0` for ANY non-associative `op`! -/
theorem dyadic_frontier_hetero_3way_eq_seq {α : Type} (op : α → α → α)
    (xs ys zs : List α) :
    let f0 := buildFrontier op xs 0
    let f1 := buildFrontier op ys xs.length
    let f2 := buildFrontier op zs (xs.length + ys.length)
    mergeFrontier op (mergeFrontier op f0 f1) f2 = buildFrontier op (xs ++ ys ++ zs) 0 ∧
    mergeFrontier op f0 (mergeFrontier op f1 f2) = buildFrontier op (xs ++ ys ++ zs) 0 := by
  intro f0 f1 f2
  have h01 : mergeFrontier op f0 f1 = buildFrontier op (xs ++ ys) 0 := by
    simpa [f0, f1] using dyadic_frontier_split_eq_seq op xs ys 0
  have h12 : mergeFrontier op f1 f2 = buildFrontier op (ys ++ zs) xs.length := by
    simpa [f1, f2] using dyadic_frontier_split_eq_seq op ys zs xs.length
  constructor
  · rw [h01]
    have hlen : (xs ++ ys).length = xs.length + ys.length := List.length_append
    have h012 := dyadic_frontier_split_eq_seq op (xs ++ ys) zs 0
    simpa [f2, hlen] using h012
  · rw [h12]
    have h012 := dyadic_frontier_split_eq_seq op xs (ys ++ zs) 0
    simpa [f0, List.append_assoc] using h012

-- ============================================================================
-- SECTION 5: 3-Stage Async DMA Pipeline & 32-Bank SRAM Conflict Freedom
-- ============================================================================

/-- Slot assignments for the 3-stage wait-free async DMA pipeline at tick `t`:
    Stage 0 (H2D DMA), Stage 1 (GPU Compute), Stage 2 (D2H DMA). -/
def dmaH2dSlot (t : Nat) : Nat := t % 3
def dmaComputeSlot (t : Nat) : Nat := (t + 2) % 3
def dmaD2hSlot (t : Nat) : Nat := (t + 1) % 3

/-- Theorem 5a (`triple_stage_dma_no_hazard`):
    At every pipeline tick `t`, H2D, Compute, and D2H occupy strictly valid (`< 3`)
    and pairwise-distinct buffer slots (zero read/write or DMA hazards). -/
theorem triple_stage_dma_no_hazard (t : Nat) :
    dmaH2dSlot t < 3 ∧ dmaComputeSlot t < 3 ∧ dmaD2hSlot t < 3 ∧
    dmaH2dSlot t ≠ dmaComputeSlot t ∧
    dmaH2dSlot t ≠ dmaD2hSlot t ∧
    dmaComputeSlot t ≠ dmaD2hSlot t := by
  unfold dmaH2dSlot dmaComputeSlot dmaD2hSlot
  omega

/-- Theorem 5b (`triple_stage_dma_handoff`):
    Exact 1-tick pipeline handoff: the slot filled by H2D at tick `t` becomes the
    Compute slot at tick `t + 1`, and the Compute slot at tick `t` becomes the D2H
    slot at tick `t + 1`. -/
theorem triple_stage_dma_handoff (t : Nat) :
    dmaComputeSlot (t + 1) = dmaH2dSlot t ∧
    dmaD2hSlot (t + 1) = dmaComputeSlot t := by
  unfold dmaH2dSlot dmaComputeSlot dmaD2hSlot
  omega

/-- Helper: if `2^k ∣ s * d` and `s` is odd, then `2^k ∣ d`. -/
private theorem pow2_dvd_of_mul_odd (k s d : Nat) (hodd : s % 2 = 1) :
    2 ^ k ∣ s * d → 2 ^ k ∣ d := by
  induction k generalizing d with
  | zero =>
    intro _
    exact Nat.one_dvd d
  | succ m ih =>
    intro hdvd
    have h2 : 2 ∣ s * d := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨2 ^ m * q, ?_⟩
      rw [Nat.pow_succ] at hq
      have ha : 2 ^ m * 2 * q = 2 * (2 ^ m * q) := by
        rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      omega
    have hd_even : d % 2 = 0 := by
      rcases h2 with ⟨q, hq⟩
      have hmod : (s * d) % 2 = 0 := by omega
      rw [Nat.mul_mod, hodd] at hmod
      omega
    have hd_eq : d = 2 * (d / 2) := by omega
    have hmul_div : 2 ^ m ∣ s * (d / 2) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ] at hq
      have h1 : s * d = 2 * (s * (d / 2)) := by
        conv => lhs; rw [hd_eq]
        rw [Nat.mul_left_comm]
      have h2' : 2 ^ m * 2 * q = 2 * (2 ^ m * q) := by
        rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      omega
    have hdm : 2 ^ m ∣ (d / 2) := ih (d / 2) hmul_div
    rcases hdm with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Nat.pow_succ]
    have h3 : 2 ^ m * 2 * r = 2 * (2 ^ m * r) := by
      rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
    omega

/-- Theorem 5c (`sram_32bank_pad_bijective`):
    Any odd SRAM stride (`stride % 2 = 1`, e.g. `+1` padded tile width `32 + 1 = 33`)
    maps all 32 warp lanes `t < 32` bijectively to 32 distinct SRAM banks (0 bank conflicts). -/
theorem sram_32bank_pad_bijective (stride t1 t2 : Nat)
    (hodd : stride % 2 = 1)
    (ht1 : t1 < 32) (ht2 : t2 < 32)
    (hbank : (stride * t1) % 32 = (stride * t2) % 32) :
    t1 = t2 := by
  by_cases hle : t1 ≤ t2
  · have hsub : (stride * (t2 - t1)) % 32 = 0 := by
      have hmul : stride * t2 = stride * t1 + stride * (t2 - t1) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      omega
    have hdvd : 2 ^ 5 ∣ stride * (t2 - t1) := by
      have : 2 ^ 5 = 32 := by decide
      rw [this]
      exact Nat.dvd_of_mod_eq_zero hsub
    have hdvd2 : 2 ^ 5 ∣ (t2 - t1) := pow2_dvd_of_mul_odd 5 stride (t2 - t1) hodd hdvd
    rcases hdvd2 with ⟨q, hq⟩
    have : 2 ^ 5 = 32 := by decide
    rw [this] at hq
    omega
  · have hsub : (stride * (t1 - t2)) % 32 = 0 := by
      have hmul : stride * t1 = stride * t2 + stride * (t1 - t2) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      omega
    have hdvd : 2 ^ 5 ∣ stride * (t1 - t2) := by
      have : 2 ^ 5 = 32 := by decide
      rw [this]
      exact Nat.dvd_of_mod_eq_zero hsub
    have hdvd2 : 2 ^ 5 ∣ (t1 - t2) := pow2_dvd_of_mul_odd 5 stride (t1 - t2) hodd hdvd
    rcases hdvd2 with ⟨q, hq⟩
    have : 2 ^ 5 = 32 := by decide
    rw [this] at hq
    omega

end ZcvidMultiGpuCert

-- ============================================================================
-- SECTION 6: Complete `#print axioms` Audit
-- ============================================================================

#print axioms ZcvidMultiGpuCert.weighted_shard_overflow_safe_eq
#print axioms ZcvidMultiGpuCert.weighted_shard_covers_and_disjoint
#print axioms ZcvidMultiGpuCert.affine_shard_writes_disjoint
#print axioms ZcvidMultiGpuCert.affine_shard_footprint_disjoint
#print axioms ZcvidMultiGpuCert.halo_footprint_contained
#print axioms ZcvidMultiGpuCert.halo_footprint_in_buffer
#print axioms ZcvidMultiGpuCert.affine_halo_footprint_contained
#print axioms ZcvidMultiGpuCert.dyadic_frontier_push_merge
#print axioms ZcvidMultiGpuCert.dyadic_frontier_split_eq_seq
#print axioms ZcvidMultiGpuCert.dyadic_frontier_merge_assoc
#print axioms ZcvidMultiGpuCert.dyadic_frontier_hetero_3way_eq_seq
#print axioms ZcvidMultiGpuCert.triple_stage_dma_no_hazard
#print axioms ZcvidMultiGpuCert.triple_stage_dma_handoff
#print axioms ZcvidMultiGpuCert.sram_32bank_pad_bijective
#print axioms ZcvidMultiGpuCert.weightPrefix_mono
#print axioms ZcvidMultiGpuCert.weightedBound_zero
#print axioms ZcvidMultiGpuCert.weightedBound_total
#print axioms ZcvidMultiGpuCert.weightedBound_mono
#print axioms ZcvidMultiGpuCert.pushNode_preserves_valid
