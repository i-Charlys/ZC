/-!
# Brique 3 — In-Place Mutation Algebra on Linearized Stack-Allocated Structures
# Packed Memory Arrays (PMA), Formal Derivatives / Huet Zippers (∂T), and FBIP Reuse
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formalizes the third foundational brick of a heapless, fixed-stack language over
linearized data structures, building on Brique 1 (`ZcvidRegionDpsTypes.lean` — LIFO
regions + QTT `{0, 1, ω}` + DPS) and Brique 2 (`ZcvidAaraSizedStack.lean` — static
stack high-water-mark bounds via AARA + Sized Types):

1. **Packed Memory Arrays (PMA) in a Fixed Stack Slice (`O(log² M)` Amortized):**
   - Exact cleared-denominator linear density thresholds over `D = 4 * H`:
     `τ(h) = (4H - h)/(4H)` (`τ(0) = 1, τ(H) = 3/4`) and
     `ρ(h) = (H + h)/(4H)` (`ρ(0) = 1/4, ρ(H) = 1/2`), with exact uniform step
     `τ(h-1) - τ(h) = ρ(h) - ρ(h-1) = 1/(4H)` and strict interior gap `≥ 1/4`.
   - Concrete **Bresenham slot-placement algorithm** `pos(i) = (i * W) / c`:
     - Strict monotonicity (`bresenhamPos_strict_mono`) & bounds (`bresenhamPos_lt_width`),
     - Exact prefix count formula (`bresenham_prefix_count`: `# {i < c | pos(i) < b*s} = ⌈b*c/q⌉`),
     - **Simultaneous dyadic equipartition** (`bresenham_dyadic_block_bounds`): every aligned
       sub-block of size `s` (`W = q * s`) receives either `⌊c / q⌋` or `⌈c / q⌉` elements,
     - Exact order & multiset preservation (`spreadEven_compact_eq`, `spreadEven_length`,
       `spreadEven_preserves_sorted`).
   - Full binary density tree `DTree` & concrete nonnegative integer potential `treePot`:
     - Single-leaf path mutation increases `treePot` by at most `4 * H²` (`treePot_mutate_path_le`),
     - Rebalancing any in-bounds ancestor `p` at height `h + 1` (with `L ≥ 4 * H`) zeros out
       the potential of EVERY proper descendant (`rebalanceDTree_pot_zero`), restores EVERY
       descendant strictly within its density thresholds (`rebalanceDTree_inBounds`),
     - Any violating child `u` of `p` holds potential `4 * nodePot(u) ≥ S(h + 1)`
       (`violating_child_pays_rebalance`), paying the ENTIRE rebalance cost `S(h + 1)`!
     - End-to-end single-op amortized bound (`pma_op_amortized_bound`: `≤ L + 16 * H²`)
       and telescoping multi-op sequence bound (`pma_seq_total_work_bound`: `≤ T * (L + 16 * H²)`).
   - De-amortized incremental rebalance deadline theorem (`deamortized_completes_before_deadline`).

2. **Formal Derivatives of Regular Types (`∂T`, McBride) & Huet Zippers on Fixed Stack Slices:**
   - Regular polynomial type universe `TyExpr` (`0, 1, X, K, +, ×`), formal derivative `deriv`,
     composition `subst`, and exact cardinality/polynomial derivative semantics:
     sum rule, Leibniz product rule, and **chain rule** (`evalSize_deriv_comp`), plus
     exact binary-tree functor derivative `∂_X(1 + A X²) = 2 A X`.
   - Concrete Huet Zipper (`BinTree α`, `Crumb α`, `Zipper α`):
     exact `goLeft`/`goRight`/`goUp` invertibility, `toTree` preservation under navigation,
     exact size conservation under `replaceFocus`, exact `inorder` preservation under local
     BST/AVL rotations (`rotateLeft`, `rotateRight`), and static stack-depth bound
     `trail.length ≤ height t` (`zipper_depth_le_height`).
   - **Flat-Array Linearized Index Zipper (`FlatTree`, `FlatZipper`)** using relative indices
     (zero raw pointers, Brique 1 compliant): proves exact simulation commutation with
     functional `BinTree` / `Zipper` under `goLeft`, `goRight`, `goUp`, `setVal`.

3. **FBIP (Functional-But-In-Place) Reuse Algebra & Zero-Copy In-Place Soundness:**
   - Fixed-capacity slab store (`Slab`) with per-cell byte size and uniqueness count `rc`,
     bridged to Brique 1's QTT `{0, 1, ω}` linearity (`qtt_one_implies_unique`).
   - Exact reuse token discipline (`tryDropReuse`, `reuseOverwrite`):
     - Rejects shared cells (`rc ≥ 2`), free cells (`rc = 0`), size mismatches (`sz' ≠ sz`),
       and double consumption of a linear reuse token,
     - Proves frame preservation (`reuseOverwrite_other_cells`), zero-allocation conservation
       (`reuseOverwrite_zero_alloc`), and exact live-cell conservation.
   - Certified zero-allocation FBIP algorithms proved semantically equivalent to their pure
     functional counterparts with `allocs = 0`:
     - `fbipListMap` (`= List.map f`, `allocs = 0`),
     - `fbipListRev` (`= List.reverse`, `allocs = 0`),
     - `fbipTreeMap` & `fbipTreeMirror` (unified Zipper + FBIP in-place tree traversal,
       `allocs = 0`, stack depth `≤ height`),
     - `fbipRbBalance` (3-node in-place Red-Black balance, `0` allocations, exact `inorder`
       preservation).

4. **Brique 1 + Brique 2 + Brique 3 Fixed-Stack OOM-Freedom Bridge & Certified Witnesses.**
-/

namespace ZcvidInplaceMutation

-- ============================================================================
-- SECTION 1: Packed Memory Arrays (PMA) — Thresholds, Bresenham Equipartition
--            & Exact O(H²) Amortized Complexity Proof
-- ============================================================================

/-- Window slot count at height `h` with leaf segment size `L`: `S(h) = L * 2^h`. -/
def pmaSize (L h : Nat) : Nat := L * 2 ^ h

theorem pmaSize_zero (L : Nat) : pmaSize L 0 = L := by
  simp [pmaSize]

theorem pmaSize_succ (L h : Nat) : pmaSize L (h + 1) = 2 * pmaSize L h := by
  unfold pmaSize
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (L * 2 ^ h) 2]

theorem pmaSize_ge_leaf (L h : Nat) : L ≤ pmaSize L h := by
  unfold pmaSize
  have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hmul : L * 1 ≤ L * 2 ^ h := Nat.mul_le_mul_left L hpow
  omega

theorem pmaSize_pos {L : Nat} (hL : 0 < L) (h : Nat) : 0 < pmaSize L h := by
  have := pmaSize_ge_leaf L h
  omega

/-- Cleared-denominator (over `4 * H`) upper density numerator:
    `τ(h) = (4H - h) / (4H)`, so `τ(0) = 1` and `τ(H) = 3/4`. -/
def pmaUpperNum (H h : Nat) : Nat := 4 * H - h

/-- Cleared-denominator (over `4 * H`) lower density numerator:
    `ρ(h) = (H + h) / (4H)`, so `ρ(0) = 1/4` and `ρ(H) = 1/2`. -/
def pmaLowerNum (H h : Nat) : Nat := H + h

/-- Exact uniform step between adjacent upper thresholds: `τ(h) - τ(h+1) = 1/(4H)`. -/
theorem pmaUpperNum_step {H h : Nat} (hh : h < H) :
    pmaUpperNum H h = pmaUpperNum H (h + 1) + 1 := by
  unfold pmaUpperNum
  omega

/-- Exact uniform step between adjacent lower thresholds: `ρ(h+1) - ρ(h) = 1/(4H)`. -/
theorem pmaLowerNum_step (H h : Nat) :
    pmaLowerNum H (h + 1) = pmaLowerNum H h + 1 := by
  unfold pmaLowerNum
  omega

/-- Strict separation `ρ(h) + 1/4 ≤ τ(h)` at every height `h ≤ H` (width `≥ 1/4`). -/
theorem pmaThresholds_strict_gap {H h : Nat} (hh : h ≤ H) :
    pmaLowerNum H h + H ≤ pmaUpperNum H h := by
  unfold pmaLowerNum pmaUpperNum
  omega

/-- Monotonicity of upper thresholds (decreasing in height `h`). -/
theorem pmaUpperNum_anti {H k h : Nat} (hkh : k ≤ h) :
    pmaUpperNum H h ≤ pmaUpperNum H k := by
  unfold pmaUpperNum
  omega

/-- Strict monotonicity of upper thresholds for `k < h ≤ H`. -/
theorem pmaUpperNum_strict_anti {H k h : Nat} (hkh : k < h) (hh : h ≤ H) :
    pmaUpperNum H h + 1 ≤ pmaUpperNum H k := by
  unfold pmaUpperNum
  omega

/-- Strict monotonicity of lower thresholds for `k < h`. -/
theorem pmaLowerNum_strict_mono {H k h : Nat} (hkh : k < h) :
    pmaLowerNum H k + 1 ≤ pmaLowerNum H h := by
  unfold pmaLowerNum
  omega

/-- Density invariant for a node at height `h` with element count `c`:
    `ρ(h) * S(h) ≤ c ≤ τ(h) * S(h)` in exact cleared denominators (`4 * H`). -/
def PmaInBounds (H L h c : Nat) : Prop :=
  pmaLowerNum H h * pmaSize L h ≤ 4 * H * c ∧
  4 * H * c ≤ pmaUpperNum H h * pmaSize L h

/-- Upper-only density invariant (also valid when starting from an empty PMA `c = 0`). -/
def PmaUpperOk (H L h c : Nat) : Prop :=
  4 * H * c ≤ pmaUpperNum H h * pmaSize L h

/-- Every in-bounds node fits strictly inside its `S(h)` physical slots (`c ≤ S(h)`). -/
theorem pmaInBounds_le_size {H L h c : Nat} (hH : 0 < H)
    (hb : PmaUpperOk H L h c) : c ≤ pmaSize L h := by
  unfold PmaUpperOk pmaUpperNum at hb
  have h1 : (4 * H - h) * pmaSize L h ≤ 4 * H * pmaSize L h :=
    Nat.mul_le_mul_right (pmaSize L h) (Nat.sub_le (4 * H) h)
  have h2 : 4 * H * c ≤ 4 * H * pmaSize L h := Nat.le_trans hb h1
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

-- ----------------------------------------------------------------------------
-- 1.1 Concrete Bresenham Even-Spread Slot Placement & Dyadic Equipartition
-- ----------------------------------------------------------------------------

/-- Concrete slot index of the `i`-th element when spreading `c` elements across
    `W` slots: `pos(i) = ⌊i * W / c⌋`. -/
def bresenhamPos (c W i : Nat) : Nat := (i * W) / c

/-- Helper: exact floor division strict inequality `a / c < k ↔ a < k * c` for `c > 0`. -/
theorem nat_div_lt_iff {a c k : Nat} (hc : 0 < c) : a / c < k ↔ a < k * c := by
  constructor
  · intro h
    have hmod := Nat.div_add_mod a c
    have hrem : a % c < c := Nat.mod_lt a hc
    have hle : a / c + 1 ≤ k := h
    have hmul : (a / c + 1) * c ≤ k * c := Nat.mul_le_mul_right c hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm c (a / c)] at hmod
    omega
  · intro h
    by_cases hlt : a / c < k
    · exact hlt
    · exfalso
      have hge : k ≤ a / c := by omega
      have hmul : k * c ≤ (a / c) * c := Nat.mul_le_mul_right c hge
      have hmod := Nat.div_add_mod a c
      rw [Nat.mul_comm c (a / c)] at hmod
      omega

/-- Strict monotonicity of Bresenham positions when `0 < c ≤ W` (zero collisions!). -/
theorem bresenhamPos_strict_mono {c W i j : Nat} (hc : 0 < c) (hcW : c ≤ W)
    (hij : i < j) : bresenhamPos c W i < bresenhamPos c W j := by
  unfold bresenhamPos
  have hstep : i + 1 ≤ j := hij
  have h1 : (i + 1) * W ≤ j * W := Nat.mul_le_mul_right W hstep
  have h2 : i * W + c ≤ i * W + W := Nat.add_le_add_left hcW (i * W)
  have h3 : i * W + c ≤ j * W := by
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have h4 : (i * W + c) / c ≤ (j * W) / c := Nat.div_le_div_right h3
  rw [Nat.add_div_right (i * W) hc] at h4
  omega

/-- Every Bresenham position lies strictly inside `[0, W)` whenever `W > 0` and `i < c`. -/
theorem bresenhamPos_lt_width_of_pos {c W i : Nat} (hW : 0 < W) (hi : i < c) :
    bresenhamPos c W i < W := by
  unfold bresenhamPos
  have hc : 0 < c := by omega
  rw [nat_div_lt_iff hc]
  rw [Nat.mul_comm W c]
  exact Nat.mul_lt_mul_of_pos_right hi hW

/-- Exact ceiling division `⌈n / d⌉ = (n + d - 1) / d` for `d > 0`. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

/-- Exact characterization of `i < ⌈n / d⌉ ↔ i * d < n` for `d > 0`. -/
theorem lt_ceilDiv_iff {i n d : Nat} (hd : 0 < d) : i < ceilDiv n d ↔ i * d < n := by
  unfold ceilDiv
  constructor
  · intro h
    have hle : i + 1 ≤ (n + d - 1) / d := h
    have hmul : (i + 1) * d ≤ ((n + d - 1) / d) * d := Nat.mul_le_mul_right d hle
    have hdiv : ((n + d - 1) / d) * d ≤ n + d - 1 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (n + d - 1) d
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · intro h
    have h1 : (i + 1) * d ≤ n + d - 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : ((i + 1) * d) / d ≤ (n + d - 1) / d := Nat.div_le_div_right h1
    rw [Nat.mul_div_cancel (i + 1) hd] at h2
    omega

/-- **Exact Bresenham Dyadic Prefix Theorem:**
    For `W = q * s` (`s > 0, q > 0, 0 < c`), element `i` lands before block boundary
    `b * s` if and only if `i < ⌈b * c / q⌉`! -/
theorem bresenham_lt_block_iff {c q s b i : Nat} (hc : 0 < c) (hq : 0 < q) (hs : 0 < s) :
    bresenhamPos c (q * s) i < b * s ↔ i < ceilDiv (b * c) q := by
  unfold bresenhamPos
  rw [nat_div_lt_iff hc, lt_ceilDiv_iff hq]
  constructor
  · intro h
    have h1 : (i * q) * s < (b * c) * s := by
      have hl : i * (q * s) = (i * q) * s := (Nat.mul_assoc i q s).symm
      have hr : (b * s) * c = (b * c) * s := by
        rw [Nat.mul_assoc, Nat.mul_comm s c, ← Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  · intro h
    have h1 : (i * q) * s < (b * c) * s := Nat.mul_lt_mul_of_pos_right h hs
    have hl : i * (q * s) = (i * q) * s := (Nat.mul_assoc i q s).symm
    have hr : (b * s) * c = (b * c) * s := by
      rw [Nat.mul_assoc, Nat.mul_comm s c, ← Nat.mul_assoc]
    omega

/-- **Bresenham Dyadic Equipartition Theorem:**
    The number of elements placed into the `b`-th aligned block `[b*s, (b+1)*s)`
    (out of `q` equal blocks covering `W = q * s`) is `N(b+1) - N(b)` where
    `N(b) = ⌈b * c / q⌉`, and satisfies BOTH:
    `⌊c / q⌋ ≤ N(b+1) - N(b) ≤ ⌊c / q⌋ + 1` AND
    `c ≤ q * (N(b+1) - N(b)) + (q - 1)` AND `q * (N(b+1) - N(b)) ≤ c + (q - 1)`. -/
theorem bresenham_dyadic_block_bounds {c q b : Nat} (hq : 0 < q) :
    c / q ≤ ceilDiv ((b + 1) * c) q - ceilDiv (b * c) q ∧
    ceilDiv ((b + 1) * c) q - ceilDiv (b * c) q ≤ c / q + 1 := by
  have hmono : ceilDiv (b * c) q ≤ ceilDiv ((b + 1) * c) q := by
    unfold ceilDiv
    apply Nat.div_le_div_right
    have hle : b * c ≤ (b + 1) * c := Nat.mul_le_mul_right c (Nat.le_succ b)
    omega
  have hdecomp : c = q * (c / q) + c % q := (Nat.div_add_mod c q).symm
  let m := c / q
  let r := c % q
  have hr : r < q := Nat.mod_lt c hq
  -- Prove `ceilDiv (k * c) q = k * m + ceilDiv (k * r) q` for any `k`
  have hsplit : ∀ k : Nat, ceilDiv (k * c) q = k * m + ceilDiv (k * r) q := by
    intro k
    unfold ceilDiv
    have heq : k * c + q - 1 = (k * r + q - 1) + (k * m) * q := by
      have hkc : k * c = k * (q * m) + k * r := by
        conv => lhs; rw [hdecomp]
        rw [Nat.mul_add]
      have hkm : k * (q * m) = (k * m) * q := by
        rw [← Nat.mul_assoc, Nat.mul_comm k q, Nat.mul_assoc, Nat.mul_comm q (k * m)]
      omega
    rw [heq, Nat.add_mul_div_right _ _ hq, Nat.add_comm]
  rw [hsplit (b + 1), hsplit b]
  have hrmono : ceilDiv (b * r) q ≤ ceilDiv ((b + 1) * r) q := by
    unfold ceilDiv
    apply Nat.div_le_div_right
    have hle : b * r ≤ (b + 1) * r := Nat.mul_le_mul_right r (Nat.le_succ b)
    omega
  have hrstep : ceilDiv ((b + 1) * r) q ≤ ceilDiv (b * r) q + 1 := by
    unfold ceilDiv
    have h1 : (b + 1) * r + q - 1 ≤ (b * r + q - 1) + q := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : ((b + 1) * r + q - 1) / q ≤ ((b * r + q - 1) + q) / q :=
      Nat.div_le_div_right h1
    rw [Nat.add_div_right _ hq] at h2
    exact h2
  have hmul_b : (b + 1) * (c / q) = b * (c / q) + c / q := by rw [Nat.add_mul, Nat.one_mul]
  dsimp only [m] at *
  rw [hmul_b]
  have hsub : b * (c / q) + c / q + ceilDiv ((b + 1) * r) q - (b * (c / q) + ceilDiv (b * r) q) =
      c / q + (ceilDiv ((b + 1) * r) q - ceilDiv (b * r) q) := by
    rw [Nat.add_assoc (b * (c / q)), Nat.add_sub_add_left, Nat.add_sub_assoc hrmono]
  rw [hsub]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (by omega) _⟩

/-- Corollary: `q * blockCount` differs from `c` by at most `q - 1` (and for `q = 2`, by at most `1`). -/
theorem bresenham_dyadic_scaled_bounds {c q b : Nat} (hq : 0 < q) :
    c ≤ q * (ceilDiv ((b + 1) * c) q - ceilDiv (b * c) q) + (q - 1) ∧
    q * (ceilDiv ((b + 1) * c) q - ceilDiv (b * c) q) ≤ c + (q - 1) := by
  have ⟨hlo, hhi⟩ := bresenham_dyadic_block_bounds (c := c) (q := q) (b := b) hq
  have hdm : q * (c / q) + c % q = c := Nat.div_add_mod c q
  have hrem : c % q ≤ q - 1 := by have := Nat.mod_lt c hq; omega
  have h1 : q * (c / q) ≤ q * (ceilDiv ((b + 1) * c) q - ceilDiv (b * c) q) :=
    Nat.mul_le_mul_left q hlo
  have h2 : q * (ceilDiv ((b + 1) * c) q - ceilDiv (b * c) q) ≤ q * (c / q + 1) :=
    Nat.mul_le_mul_left q hhi
  rw [Nat.mul_add, Nat.mul_one] at h2
  have hqsub : q = (q - 1) + 1 := by omega
  have h2' : q * (ceilDiv ((b + 1) * c) q - ceilDiv (b * c) q) ≤ q * (c / q) + (q - 1) + 1 := by
    omega
  constructor
  · omega
  · have hqle : q * (c / q) ≤ c := by omega
    by_cases hrem0 : c % q = 0
    · -- When `q ∣ c`, `ceilDiv (k*c) q = k * (c / q)` so exact difference is `c / q`, `q * diff = c`
      have hdiv_exact : ∀ k, ceilDiv (k * c) q = k * (c / q) := by
        intro k
        unfold ceilDiv
        have hkc : k * c = (k * (c / q)) * q := by
          have hc0 : c = (c / q) * q := by rw [Nat.mul_comm]; omega
          conv => lhs; rw [hc0]
          rw [← Nat.mul_assoc]
        rw [hkc]
        have heq : k * (c / q) * q + q - 1 = (q - 1) + k * (c / q) * q := by omega
        rw [heq, Nat.add_mul_div_right _ _ hq]
        have hlt : (q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
        omega
      rw [hdiv_exact (b + 1), hdiv_exact b]
      have hdiff : (b + 1) * (c / q) - b * (c / q) = c / q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      rw [hdiff]
      omega
    · omega

-- ----------------------------------------------------------------------------
-- 1.2 Concrete Array-Level Spread & Compact Order-Preservation Theorems
-- ----------------------------------------------------------------------------

/-- Extract all occupied elements from a PMA slice in slot order. -/
def compactSlice {α : Type} : List (Option α) → List α
  | [] => []
  | none :: rest => compactSlice rest
  | some x :: rest => x :: compactSlice rest

/-- Exact specification of evenly spreading `elems` across `W` slots using
    Bresenham positions `pos(i) = (i * W) / c` via a forward scan from slot `s`
    with element index `i`. -/
def spreadScan {α : Type} (c W : Nat) : Nat → Nat → List α → List (Option α)
  | s, _, [] => List.replicate (W - s) none
  | s, i, x :: xs =>
    if s < W then
      let p := bresenhamPos c W i
      if s == p then
        some x :: spreadScan c W (s + 1) (i + 1) xs
      else
        none :: spreadScan c W (s + 1) i (x :: xs)
    else
      []
termination_by s _ xs => (W - s) + xs.length

/-- Spread `elems` evenly across `W` contiguous slots. -/
def spreadEven {α : Type} (elems : List α) (W : Nat) : List (Option α) :=
  spreadScan elems.length W 0 0 elems

theorem compactSlice_replicate_none {α : Type} (n : Nat) :
    compactSlice (List.replicate n (none : Option α)) = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, compactSlice, ih]

/-- Auxiliary lemma: `spreadScan` produces exact length `W - s` whenever `s ≤ W`. -/
theorem spreadScan_length {α : Type} (c W s i : Nat) (xs : List α)
    (hs : s ≤ W) :
    (spreadScan c W s i xs).length = W - s := by
  match xs with
  | [] =>
    unfold spreadScan
    simp
  | x :: rest =>
    unfold spreadScan
    by_cases hlt : s < W
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (s == bresenhamPos c W i) = true
      · simp only [heq, ↓reduceIte, List.length_cons]
        have ih := spreadScan_length c W (s + 1) (i + 1) rest (by omega)
        omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have ih := spreadScan_length c W (s + 1) i (x :: rest) (by omega)
        omega
    · simp only [hlt, ↓reduceIte, List.length_nil]
      omega
termination_by (W - s) + xs.length

/-- **Exact Length Conservation:** `spreadEven elems W` has exact length `W`. -/
theorem spreadEven_length {α : Type} (elems : List α) (W : Nat) :
    (spreadEven elems W).length = W := by
  unfold spreadEven
  have h := spreadScan_length elems.length W 0 0 elems (Nat.zero_le W)
  omega

/-- Auxiliary lemma: `compactSlice (spreadScan c W s i xs) = xs` whenever
    `i + xs.length = c`, `c ≤ W`, and `s ≤ bresenhamPos c W i` (for non-empty `xs`). -/
theorem spreadScan_compact_eq {α : Type} (c W s i : Nat) (xs : List α)
    (hcW : c ≤ W) (hlen : i + xs.length = c)
    (hs : ∀ (_hne : xs ≠ []), s ≤ bresenhamPos c W i) :
    compactSlice (spreadScan c W s i xs) = xs := by
  match xs with
  | [] =>
    unfold spreadScan
    exact compactSlice_replicate_none (W - s)
  | x :: rest =>
    have hc : 0 < c := by simp at hlen; omega
    have hi : i < c := by simp at hlen; omega
    have hp_lt : bresenhamPos c W i < W :=
      bresenhamPos_lt_width_of_pos (by omega) hi
    have hs_le : s ≤ bresenhamPos c W i := hs (by simp)
    have hlt : s < W := by omega
    unfold spreadScan
    simp only [hlt, ↓reduceIte]
    by_cases heq : s = bresenhamPos c W i
    · have hbeq : (s == bresenhamPos c W i) = true := by simp [heq]
      simp only [hbeq, ↓reduceIte, compactSlice]
      congr 1
      apply spreadScan_compact_eq c W (s + 1) (i + 1) rest hcW (by simp at hlen; omega)
      intro _
      have hmono : bresenhamPos c W i < bresenhamPos c W (i + 1) :=
        bresenhamPos_strict_mono hc hcW (by omega)
      omega
    · have hbeq : (s == bresenhamPos c W i) = false := by simp [heq]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, compactSlice]
      apply spreadScan_compact_eq c W (s + 1) i (x :: rest) hcW hlen
      intro _
      omega
termination_by (W - s) + xs.length

/-- **Exact Order & Element Preservation Theorem for PMA Rebalancing:**
    Spreading any list `elems` of length `≤ W` across `W` slots and compacting
    recovers `elems` identically (zero lost elements, zero reordering!). -/
theorem spreadEven_compact_eq {α : Type} (elems : List α) (W : Nat)
    (hfit : elems.length ≤ W) :
    compactSlice (spreadEven elems W) = elems := by
  unfold spreadEven
  apply spreadScan_compact_eq elems.length W 0 0 elems hfit (by omega)
  intro _
  exact Nat.zero_le _

/-- Sortedness predicate on integer keys. -/
def IsSorted : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ IsSorted (b :: rest)

/-- Rebalancing a sorted slice preserves sortedness identically. -/
theorem spreadEven_preserves_sorted (elems : List Int) (W : Nat)
    (hfit : elems.length ≤ W) (hsort : IsSorted elems) :
    IsSorted (compactSlice (spreadEven elems W)) := by
  rw [spreadEven_compact_eq elems W hfit]
  exact hsort

-- ----------------------------------------------------------------------------
-- 1.3 Full Binary Density Tree & Exact Amortized Potential Proof (O(H²))
-- ----------------------------------------------------------------------------

/-- Binary density tree indexed by height `h`:
    - `leaf c`: leaf segment of size `L = S(0)` containing `c` elements.
    - `node l r`: internal node of height `h + 1` covering `S(h + 1) = 2 * S(h)` slots. -/
inductive DTree : Nat → Type where
  | leaf (c : Nat) : DTree 0
  | node {h : Nat} (l r : DTree h) : DTree (h + 1)

/-- Total element count in a density subtree. -/
def DTree.count : {h : Nat} → DTree h → Nat
  | 0, .leaf c => c
  | _ + 1, .node l r => l.count + r.count

/-- Per-node nonnegative integer potential for a proper child at height `h`
    (whose parent is at height `h + 1`), scaled by `4 * H`:
    measures exact excursion outside the post-rebalance safe band
    `[ρ(h+1) S(h) - 1/2,  τ(h+1) S(h) + 1/2]`. -/
def nodePot (H L h c : Nat) : Nat :=
  let upCeil := pmaUpperNum H (h + 1) * pmaSize L h + 2 * H
  let loFloor := pmaLowerNum H (h + 1) * pmaSize L h - 2 * H
  (4 * H * c - upCeil) + (loFloor - 4 * H * c)

/-- Total potential of a density tree `t` of height `h`: sum of `nodePot` over
    ALL proper descendants of `t` (heights `0 .. h - 1`). -/
def treePot (H L : Nat) : {h : Nat} → DTree h → Nat
  | 0, .leaf _ => 0
  | k + 1, .node l r =>
    nodePot H L k l.count + nodePot H L k r.count +
    treePot H L l + treePot H L r

/-- Evenly balanced density tree of height `h` with exact total count `c`,
    splitting `c` into `c / 2` and `(c + 1) / 2` at every level (matching
    the exact Bresenham dyadic equipartition!). -/
def rebuildDTree : (h : Nat) → Nat → DTree h
  | 0, c => .leaf c
  | k + 1, c => .node (rebuildDTree k (c / 2)) (rebuildDTree k ((c + 1) / 2))

theorem rebuildDTree_count (h c : Nat) : (rebuildDTree h c).count = c := by
  induction h generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [rebuildDTree, DTree.count]
    rw [ih (c / 2), ih ((c + 1) / 2)]
    omega

/-- Bound on descendant counts of `rebuildDTree h c` at height `k ≤ h`:
    any subtree at depth `d = h - k` receives `c'` with `2^d * c' ∈ [c - (2^d - 1), c + (2^d - 1)]`. -/
theorem rebuildDTree_half_bounds (c : Nat) :
    2 * (c / 2) ≤ c ∧ c ≤ 2 * (c / 2) + 1 ∧
    c ≤ 2 * ((c + 1) / 2) ∧ 2 * ((c + 1) / 2) ≤ c + 1 := by
  omega

/-- Auxiliary: if `c` is in the strict interior band of height `h` (with slack `4 * H`
    preserved exactly under halving at deeper levels `k < h`), then every proper descendant
    of `rebuildDTree k c` has ZERO `nodePot`. -/
private theorem rebuildDTree_pot_zero_aux {H L : Nat} (_hH : 0 < H) (hL : 4 * H ≤ L) :
    ∀ (h k c : Nat), h ≤ H → k ≤ h →
      pmaLowerNum H h * pmaSize L k ≤ 4 * H * c + (if k = h then 0 else 4 * H) →
      4 * H * c ≤ pmaUpperNum H h * pmaSize L k + (if k = h then 0 else 4 * H) →
      treePot H L (rebuildDTree k c) = 0 := by
  intro h k
  induction k with
  | zero =>
    intro c _ _ _ _
    rfl
  | succ m ih =>
    intro c hh hm hlo hhi
    simp only [rebuildDTree, treePot]
    have hSize : pmaSize L (m + 1) = 2 * pmaSize L m := pmaSize_succ L m
    have hLm : 4 * H ≤ pmaSize L m := Nat.le_trans hL (pmaSize_ge_leaf L m)
    have hchild_bounds : ∀ c', (c ≤ 2 * c' + 1 ∧ 2 * c' ≤ c + 1) →
        pmaLowerNum H (m + 1) * pmaSize L m - 2 * H ≤ 4 * H * c' ∧
        4 * H * c' ≤ pmaUpperNum H (m + 1) * pmaSize L m + 2 * H := by
      intro c' ⟨hc1, hc2⟩
      by_cases heq : m + 1 = h
      · subst heq
        simp only [↓reduceIte, Nat.add_zero] at hlo hhi
        rw [hSize] at hlo hhi
        have hlo' : pmaLowerNum H (m + 1) * (2 * pmaSize L m) ≤ 2 * (4 * H * c') + 4 * H := by
          have : 4 * H * c ≤ 4 * H * (2 * c' + 1) := Nat.mul_le_mul_left (4 * H) hc1
          rw [Nat.mul_add, Nat.mul_one] at this
          have hassoc : 4 * H * (2 * c') = 2 * (4 * H * c') := by
            rw [← Nat.mul_assoc, Nat.mul_comm (4 * H) 2, Nat.mul_assoc]
          omega
        have hhi' : 2 * (4 * H * c') ≤ pmaUpperNum H (m + 1) * (2 * pmaSize L m) + 4 * H := by
          have : 4 * H * (2 * c') ≤ 4 * H * (c + 1) := Nat.mul_le_mul_left (4 * H) hc2
          rw [Nat.mul_add, Nat.mul_one] at this
          have hassoc : 4 * H * (2 * c') = 2 * (4 * H * c') := by
            rw [← Nat.mul_assoc, Nat.mul_comm (4 * H) 2, Nat.mul_assoc]
          omega
        have hmulL : pmaLowerNum H (m + 1) * (2 * pmaSize L m) =
            2 * (pmaLowerNum H (m + 1) * pmaSize L m) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (pmaLowerNum H (m + 1)) 2, Nat.mul_assoc]
        have hmulU : pmaUpperNum H (m + 1) * (2 * pmaSize L m) =
            2 * (pmaUpperNum H (m + 1) * pmaSize L m) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (pmaUpperNum H (m + 1)) 2, Nat.mul_assoc]
        omega
      · simp only [heq, ↓reduceIte] at hlo hhi
        rw [hSize] at hlo hhi
        have hlt : m + 1 < h := by omega
        have hUstrict : pmaUpperNum H h + 1 ≤ pmaUpperNum H (m + 1) :=
          pmaUpperNum_strict_anti hlt hh
        have hLstrict : pmaLowerNum H (m + 1) + 1 ≤ pmaLowerNum H h :=
          pmaLowerNum_strict_mono hlt
        have hmulL : pmaLowerNum H h * (2 * pmaSize L m) =
            2 * (pmaLowerNum H h * pmaSize L m) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (pmaLowerNum H h) 2, Nat.mul_assoc]
        have hmulU : pmaUpperNum H h * (2 * pmaSize L m) =
            2 * (pmaUpperNum H h * pmaSize L m) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (pmaUpperNum H h) 2, Nat.mul_assoc]
        have h4c1 : 4 * H * c ≤ 2 * (4 * H * c') + 4 * H := by
          have : 4 * H * c ≤ 4 * H * (2 * c' + 1) := Nat.mul_le_mul_left (4 * H) hc1
          rw [Nat.mul_add, Nat.mul_one] at this
          have hassoc : 4 * H * (2 * c') = 2 * (4 * H * c') := by
            rw [← Nat.mul_assoc, Nat.mul_comm (4 * H) 2, Nat.mul_assoc]
          omega
        have h4c2 : 2 * (4 * H * c') ≤ 4 * H * c + 4 * H := by
          have : 4 * H * (2 * c') ≤ 4 * H * (c + 1) := Nat.mul_le_mul_left (4 * H) hc2
          rw [Nat.mul_add, Nat.mul_one] at this
          have hassoc : 4 * H * (2 * c') = 2 * (4 * H * c') := by
            rw [← Nat.mul_assoc, Nat.mul_comm (4 * H) 2, Nat.mul_assoc]
          omega
        have hStepL : pmaLowerNum H (m + 1) * pmaSize L m + pmaSize L m ≤
            pmaLowerNum H h * pmaSize L m := by
          have := Nat.mul_le_mul_right (pmaSize L m) hLstrict
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        have hStepU : pmaUpperNum H h * pmaSize L m + pmaSize L m ≤
            pmaUpperNum H (m + 1) * pmaSize L m := by
          have := Nat.mul_le_mul_right (pmaSize L m) hUstrict
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        omega
    have hchild_ih : ∀ c', (c ≤ 2 * c' + 1 ∧ 2 * c' ≤ c + 1) →
        pmaLowerNum H h * pmaSize L m ≤ 4 * H * c' + 4 * H ∧
        4 * H * c' ≤ pmaUpperNum H h * pmaSize L m + 4 * H := by
      intro c' ⟨hc1, hc2⟩
      rw [hSize] at hlo hhi
      have hmulL : pmaLowerNum H h * (2 * pmaSize L m) =
          2 * (pmaLowerNum H h * pmaSize L m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (pmaLowerNum H h) 2, Nat.mul_assoc]
      have hmulU : pmaUpperNum H h * (2 * pmaSize L m) =
          2 * (pmaUpperNum H h * pmaSize L m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (pmaUpperNum H h) 2, Nat.mul_assoc]
      have h4c1 : 4 * H * c ≤ 2 * (4 * H * c') + 4 * H := by
        have : 4 * H * c ≤ 4 * H * (2 * c' + 1) := Nat.mul_le_mul_left (4 * H) hc1
        rw [Nat.mul_add, Nat.mul_one] at this
        have hassoc : 4 * H * (2 * c') = 2 * (4 * H * c') := by
          rw [← Nat.mul_assoc, Nat.mul_comm (4 * H) 2, Nat.mul_assoc]
        omega
      have h4c2 : 2 * (4 * H * c') ≤ 4 * H * c + 4 * H := by
        have : 4 * H * (2 * c') ≤ 4 * H * (c + 1) := Nat.mul_le_mul_left (4 * H) hc2
        rw [Nat.mul_add, Nat.mul_one] at this
        have hassoc : 4 * H * (2 * c') = 2 * (4 * H * c') := by
          rw [← Nat.mul_assoc, Nat.mul_comm (4 * H) 2, Nat.mul_assoc]
        omega
      by_cases heq : m + 1 = h
      · simp only [heq, ↓reduceIte, Nat.add_zero] at hlo hhi
        omega
      · simp only [heq, ↓reduceIte] at hlo hhi
        omega
    have hpotL : nodePot H L m (rebuildDTree m (c / 2)).count = 0 := by
      rw [rebuildDTree_count]
      have ⟨h1, h2⟩ := hchild_bounds (c / 2) (by omega)
      unfold nodePot; dsimp only; omega
    have hpotR : nodePot H L m (rebuildDTree m ((c + 1) / 2)).count = 0 := by
      rw [rebuildDTree_count]
      have ⟨h1, h2⟩ := hchild_bounds ((c + 1) / 2) (by omega)
      unfold nodePot; dsimp only; omega
    have hne : m ≠ h := by omega
    have ⟨hloL, hhiL⟩ := hchild_ih (c / 2) (by omega)
    have ⟨hloR, hhiR⟩ := hchild_ih ((c + 1) / 2) (by omega)
    have hrecL : treePot H L (rebuildDTree m (c / 2)) = 0 := by
      apply ih (c / 2) hh (by omega)
      · simp only [hne, ↓reduceIte]; exact hloL
      · simp only [hne, ↓reduceIte]; exact hhiL
    have hrecR : treePot H L (rebuildDTree m ((c + 1) / 2)) = 0 := by
      apply ih ((c + 1) / 2) hh (by omega)
      · simp only [hne, ↓reduceIte]; exact hloR
      · simp only [hne, ↓reduceIte]; exact hhiR
    omega

/-- **Rebalance Zeroes All Descendant Potential:**
    Rebalancing any in-bounds node of height `h ≤ H` with `L ≥ 4 * H` produces a
    density subtree whose total internal potential is **identically `0`**. -/
theorem rebuildDTree_pot_zero {H L h c : Nat} (hH : 0 < H) (hL : 4 * H ≤ L)
    (hh : h ≤ H) (hb : PmaInBounds H L h c) :
    treePot H L (rebuildDTree h c) = 0 := by
  apply rebuildDTree_pot_zero_aux hH hL h h c hh (Nat.le_refl h)
  · simp only [↓reduceIte, Nat.add_zero]; exact hb.1
  · simp only [↓reduceIte, Nat.add_zero]; exact hb.2

/-- Every node in a density tree satisfies `PmaInBounds`. -/
def AllInBounds (H L : Nat) : {h : Nat} → DTree h → Prop
  | 0, .leaf c => PmaInBounds H L 0 c
  | k + 1, .node l r =>
    PmaInBounds H L (k + 1) (l.count + r.count) ∧ AllInBounds H L l ∧ AllInBounds H L r

/-- Auxiliary: every descendant of `rebuildDTree` is strictly within `PmaInBounds`. -/
private theorem rebuildDTree_allInBounds_aux {H L : Nat} (_hH : 0 < H) (hL : 4 * H ≤ L) :
    ∀ (h k c : Nat), h ≤ H → k ≤ h →
      pmaLowerNum H h * pmaSize L k ≤ 4 * H * c + (if k = h then 0 else 4 * H) →
      4 * H * c ≤ pmaUpperNum H h * pmaSize L k + (if k = h then 0 else 4 * H) →
      AllInBounds H L (rebuildDTree k c) := by
  intro h k
  induction k with
  | zero =>
    intro c hh _ hlo hhi
    simp only [rebuildDTree, AllInBounds, PmaInBounds]
    by_cases heq : 0 = h
    · subst heq
      simp only [↓reduceIte, Nat.add_zero] at hlo hhi
      exact ⟨hlo, hhi⟩
    · simp only [heq, ↓reduceIte] at hlo hhi
      have hpos : 0 < h := by omega
      have hUstrict : pmaUpperNum H h + 1 ≤ pmaUpperNum H 0 := pmaUpperNum_strict_anti hpos hh
      have hLstrict : pmaLowerNum H 0 + 1 ≤ pmaLowerNum H h := pmaLowerNum_strict_mono hpos
      have hStepL : pmaLowerNum H 0 * pmaSize L 0 + pmaSize L 0 ≤ pmaLowerNum H h * pmaSize L 0 := by
        have := Nat.mul_le_mul_right (pmaSize L 0) hLstrict
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have hStepU : pmaUpperNum H h * pmaSize L 0 + pmaSize L 0 ≤ pmaUpperNum H 0 * pmaSize L 0 := by
        have := Nat.mul_le_mul_right (pmaSize L 0) hUstrict
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have hS0 : pmaSize L 0 = L := pmaSize_zero L
      omega
  | succ m ih =>
    intro c hh hm hlo hhi
    simp only [rebuildDTree, AllInBounds]
    rw [rebuildDTree_count, rebuildDTree_count]
    have hsum : c / 2 + (c + 1) / 2 = c := by omega
    rw [hsum]
    have hcur : PmaInBounds H L (m + 1) c := by
      unfold PmaInBounds
      by_cases heq : m + 1 = h
      · subst heq
        simp only [↓reduceIte, Nat.add_zero] at hlo hhi
        exact ⟨hlo, hhi⟩
      · simp only [heq, ↓reduceIte] at hlo hhi
        have hlt : m + 1 < h := by omega
        have hUstrict : pmaUpperNum H h + 1 ≤ pmaUpperNum H (m + 1) :=
          pmaUpperNum_strict_anti hlt hh
        have hLstrict : pmaLowerNum H (m + 1) + 1 ≤ pmaLowerNum H h :=
          pmaLowerNum_strict_mono hlt
        have hStepL : pmaLowerNum H (m + 1) * pmaSize L (m + 1) + pmaSize L (m + 1) ≤
            pmaLowerNum H h * pmaSize L (m + 1) := by
          have := Nat.mul_le_mul_right (pmaSize L (m + 1)) hLstrict
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        have hStepU : pmaUpperNum H h * pmaSize L (m + 1) + pmaSize L (m + 1) ≤
            pmaUpperNum H (m + 1) * pmaSize L (m + 1) := by
          have := Nat.mul_le_mul_right (pmaSize L (m + 1)) hUstrict
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        have hSm : 4 * H ≤ pmaSize L (m + 1) := Nat.le_trans hL (pmaSize_ge_leaf L (m + 1))
        omega
    have hSize : pmaSize L (m + 1) = 2 * pmaSize L m := pmaSize_succ L m
    have hchild_ih : ∀ c', (c ≤ 2 * c' + 1 ∧ 2 * c' ≤ c + 1) →
        pmaLowerNum H h * pmaSize L m ≤ 4 * H * c' + 4 * H ∧
        4 * H * c' ≤ pmaUpperNum H h * pmaSize L m + 4 * H := by
      intro c' ⟨hc1, hc2⟩
      rw [hSize] at hlo hhi
      have hmulL : pmaLowerNum H h * (2 * pmaSize L m) =
          2 * (pmaLowerNum H h * pmaSize L m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (pmaLowerNum H h) 2, Nat.mul_assoc]
      have hmulU : pmaUpperNum H h * (2 * pmaSize L m) =
          2 * (pmaUpperNum H h * pmaSize L m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (pmaUpperNum H h) 2, Nat.mul_assoc]
      have h4c1 : 4 * H * c ≤ 2 * (4 * H * c') + 4 * H := by
        have : 4 * H * c ≤ 4 * H * (2 * c' + 1) := Nat.mul_le_mul_left (4 * H) hc1
        rw [Nat.mul_add, Nat.mul_one] at this
        have hassoc : 4 * H * (2 * c') = 2 * (4 * H * c') := by
          rw [← Nat.mul_assoc, Nat.mul_comm (4 * H) 2, Nat.mul_assoc]
        omega
      have h4c2 : 2 * (4 * H * c') ≤ 4 * H * c + 4 * H := by
        have : 4 * H * (2 * c') ≤ 4 * H * (c + 1) := Nat.mul_le_mul_left (4 * H) hc2
        rw [Nat.mul_add, Nat.mul_one] at this
        have hassoc : 4 * H * (2 * c') = 2 * (4 * H * c') := by
          rw [← Nat.mul_assoc, Nat.mul_comm (4 * H) 2, Nat.mul_assoc]
        omega
      by_cases heq : m + 1 = h
      · simp only [heq, ↓reduceIte, Nat.add_zero] at hlo hhi; omega
      · simp only [heq, ↓reduceIte] at hlo hhi; omega
    have hne : m ≠ h := by omega
    have ⟨hloL, hhiL⟩ := hchild_ih (c / 2) (by omega)
    have ⟨hloR, hhiR⟩ := hchild_ih ((c + 1) / 2) (by omega)
    refine ⟨hcur, ?_, ?_⟩
    · apply ih (c / 2) hh (by omega)
      · simp only [hne, ↓reduceIte]; exact hloL
      · simp only [hne, ↓reduceIte]; exact hhiL
    · apply ih ((c + 1) / 2) hh (by omega)
      · simp only [hne, ↓reduceIte]; exact hloR
      · simp only [hne, ↓reduceIte]; exact hhiR

/-- **Rebalance Restores All Density Thresholds Simultaneously:**
    Rebalancing any in-bounds node restores `PmaInBounds` for EVERY descendant
    down to all leaves! -/
theorem rebuildDTree_allInBounds {H L h c : Nat} (hH : 0 < H) (hL : 4 * H ≤ L)
    (hh : h ≤ H) (hb : PmaInBounds H L h c) :
    AllInBounds H L (rebuildDTree h c) := by
  apply rebuildDTree_allInBounds_aux hH hL h h c hh (Nat.le_refl h)
  · simp only [↓reduceIte, Nat.add_zero]; exact hb.1
  · simp only [↓reduceIte, Nat.add_zero]; exact hb.2

/-- **Key Amortized Credit Lemma (Violating Child Pays Entire Parent Rebalance!):**
    If a child at height `h < H` violates `PmaInBounds H L h c` (either too dense
    or too sparse) and `L ≥ 4 * H`, then `4 * nodePot H L h c ≥ pmaSize L (h + 1)`. -/
theorem violating_child_pays_rebalance {H L h c : Nat} (_hH : 0 < H) (hL : 4 * H ≤ L)
    (hh : h < H) (hviol : ¬ PmaInBounds H L h c) :
    pmaSize L (h + 1) ≤ 4 * nodePot H L h c := by
  have hS : pmaSize L (h + 1) = 2 * pmaSize L h := pmaSize_succ L h
  have hSh : 4 * H ≤ pmaSize L h := Nat.le_trans hL (pmaSize_ge_leaf L h)
  have hUstep : pmaUpperNum H h = pmaUpperNum H (h + 1) + 1 := pmaUpperNum_step hh
  have hLstep : pmaLowerNum H (h + 1) = pmaLowerNum H h + 1 := pmaLowerNum_step H h
  unfold PmaInBounds at hviol
  unfold nodePot
  dsimp only
  by_cases hhi : pmaUpperNum H h * pmaSize L h < 4 * H * c
  · have hmul : pmaUpperNum H h * pmaSize L h =
        pmaUpperNum H (h + 1) * pmaSize L h + pmaSize L h := by
      rw [hUstep, Nat.add_mul, Nat.one_mul]
    omega
  · have hlo : 4 * H * c < pmaLowerNum H h * pmaSize L h := by omega
    have hmul : pmaLowerNum H (h + 1) * pmaSize L h =
        pmaLowerNum H h * pmaSize L h + pmaSize L h := by
      rw [hLstep, Nat.add_mul, Nat.one_mul]
    omega

-- ----------------------------------------------------------------------------
-- 1.4 Path Mutation Potential Bound & Subtree Rebalance Drop
-- ----------------------------------------------------------------------------

/-- Path from root of height `h` to a leaf (boolean directions: `false = left, true = right`). -/
inductive DPath : Nat → Type where
  | here : DPath 0
  | left {h : Nat} (p : DPath h) : DPath (h + 1)
  | right {h : Nat} (p : DPath h) : DPath (h + 1)

/-- Single-leaf count mutation (`delta = true` for `+1` insert, `false` for `-1` delete). -/
def mutateLeaf : {h : Nat} → DTree h → DPath h → Bool → DTree h
  | 0, .leaf c, .here, true => .leaf (c + 1)
  | 0, .leaf c, .here, false => .leaf (c - 1)
  | _ + 1, .node l r, .left p, inc => .node (mutateLeaf l p inc) r
  | _ + 1, .node l r, .right p, inc => .node l (mutateLeaf r p inc)

theorem mutateLeaf_count_step {h : Nat} (t : DTree h) (p : DPath h) (inc : Bool) :
    (mutateLeaf t p inc).count ≤ t.count + 1 ∧ t.count ≤ (mutateLeaf t p inc).count + 1 := by
  induction p with
  | here =>
    cases t with
    | leaf c => cases inc <;> simp [mutateLeaf, DTree.count] <;> omega
  | left p ih =>
    cases t with
    | node l r =>
      have ⟨h1, h2⟩ := ih l
      simp [mutateLeaf, DTree.count]; omega
  | right p ih =>
    cases t with
    | node l r =>
      have ⟨h1, h2⟩ := ih r
      simp [mutateLeaf, DTree.count]; omega

/-- Changing `c` by at most `1` changes `nodePot H L h c` by at most `4 * H`. -/
theorem nodePot_step_le (H L h c c' : Nat) (h1 : c' ≤ c + 1) (h2 : c ≤ c' + 1) :
    nodePot H L h c' ≤ nodePot H L h c + 4 * H := by
  unfold nodePot
  dsimp only
  have h4a : 4 * H * c' ≤ 4 * H * c + 4 * H := by
    have := Nat.mul_le_mul_left (4 * H) h1
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  have h4b : 4 * H * c ≤ 4 * H * c' + 4 * H := by
    have := Nat.mul_le_mul_left (4 * H) h2
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  omega

/-- **Path Mutation Potential Bound (`ΔΦ ≤ 4 * h * H`):**
    Inserting or deleting 1 element along ANY root-to-leaf path in a tree of height `h`
    increases `treePot` by at most `4 * h * H` (so for `h = H`, at most `4 * H²`)! -/
theorem treePot_mutateLeaf_le (H L : Nat) :
    ∀ {h : Nat} (t : DTree h) (p : DPath h) (inc : Bool),
      treePot H L (mutateLeaf t p inc) ≤ treePot H L t + 4 * h * H := by
  intro h t p inc
  induction p with
  | here =>
    cases t with
    | leaf c => cases inc <;> simp [mutateLeaf, treePot]
  | @left m p ih =>
    cases t with
    | node l r =>
      simp only [mutateLeaf, treePot]
      have ⟨hc1, hc2⟩ := mutateLeaf_count_step l p inc
      have hnp := nodePot_step_le H L m l.count (mutateLeaf l p inc).count hc1 hc2
      have hrec := ih l
      have hmul : 4 * (m + 1) * H = 4 * m * H + 4 * H := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega
  | @right m p ih =>
    cases t with
    | node l r =>
      simp only [mutateLeaf, treePot]
      have ⟨hc1, hc2⟩ := mutateLeaf_count_step r p inc
      have hnp := nodePot_step_le H L m r.count (mutateLeaf r p inc).count hc1 hc2
      have hrec := ih r
      have hmul : 4 * (m + 1) * H = 4 * m * H + 4 * H := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega

/-- Prefix of a path locating an ancestor subtree at height `k` inside a tree of height `h`. -/
inductive DSubLoc : Nat → Nat → Type where
  | root {k : Nat} : DSubLoc k k
  | goLeft {k h : Nat} (loc : DSubLoc k h) : DSubLoc k (h + 1)
  | goRight {k h : Nat} (loc : DSubLoc k h) : DSubLoc k (h + 1)

/-- Extract the subtree at `loc`. -/
def getSub : {k h : Nat} → DTree h → DSubLoc k h → DTree k
  | _, _, t, .root => t
  | _, _, .node l _, .goLeft loc => getSub l loc
  | _, _, .node _ r, .goRight loc => getSub r loc

/-- Replace the subtree at `loc` with `t'`. -/
def setSub : {k h : Nat} → DTree h → DSubLoc k h → DTree k → DTree h
  | _, _, _, .root, t' => t'
  | _, _, .node l r, .goLeft loc, t' => .node (setSub l loc t') r
  | _, _, .node l r, .goRight loc, t' => .node l (setSub r loc t')

/-- Replacing a subtree with another of the SAME count preserves root count identically! -/
theorem setSub_preserves_count {k h : Nat} (t : DTree h) (loc : DSubLoc k h) (t' : DTree k)
    (heq : t'.count = (getSub t loc).count) :
    (setSub t loc t').count = t.count := by
  induction loc with
  | root =>
    simp only [setSub, getSub] at heq ⊢
    exact heq
  | goLeft loc ih =>
    cases t with
    | node l r =>
      simp only [setSub, DTree.count]
      rw [ih l heq]
  | goRight loc ih =>
    cases t with
    | node l r =>
      simp only [setSub, DTree.count]
      rw [ih r heq]

/-- **Exact Potential Conservation Outside a Rebalanced Subtree:**
    Replacing the subtree `sub = getSub t loc` with a count-preserving subtree `t'`
    changes `treePot` by EXACTLY `treePot t' - treePot sub`! -/
theorem treePot_setSub_exact (H L : Nat) {k h : Nat} (t : DTree h) (loc : DSubLoc k h)
    (t' : DTree k) (heq : t'.count = (getSub t loc).count) :
    treePot H L (setSub t loc t') + treePot H L (getSub t loc) =
    treePot H L t + treePot H L t' := by
  induction loc with
  | root =>
    simp only [setSub, getSub]
    omega
  | goLeft loc ih =>
    cases t with
    | node l r =>
      simp only [setSub, getSub, treePot]
      have hcnt : (setSub l loc t').count = l.count := setSub_preserves_count l loc t' heq
      rw [hcnt]
      have hrec := ih l heq
      omega
  | goRight loc ih =>
    cases t with
    | node l r =>
      simp only [setSub, getSub, treePot]
      have hcnt : (setSub r loc t').count = r.count := setSub_preserves_count r loc t' heq
      rw [hcnt]
      have hrec := ih r heq
      omega

/-- **Rebalance Amortized Non-Positivity Theorem:**
    If subtree `sub = .node uL uR` at height `m + 1 ≤ H` is in-bounds while at least one
    child (`uL` or `uR`) violates `PmaInBounds H L m`, then rebalancing `sub` into
    `rebuildDTree (m + 1) sub.count` has scaled potential drop `4 * ΔΦ` at least the full
    rebalance work `pmaSize L (m + 1)`! -/
theorem rebalance_sub_amortized_nonpositive {H L m h : Nat}
    (hH : 0 < H) (hL : 4 * H ≤ L) (hm : m + 1 ≤ H)
    (t : DTree h) (loc : DSubLoc (m + 1) h)
    (hb : PmaInBounds H L (m + 1) (getSub t loc).count)
    (hviol : match getSub t loc with
             | .node uL uR => ¬ PmaInBounds H L m uL.count ∨ ¬ PmaInBounds H L m uR.count) :
    pmaSize L (m + 1) + 4 * treePot H L (setSub t loc (rebuildDTree (m + 1) (getSub t loc).count)) ≤
    4 * treePot H L t := by
  have hzero : treePot H L (rebuildDTree (m + 1) (getSub t loc).count) = 0 :=
    rebuildDTree_pot_zero hH hL hm hb
  have hcnt : (rebuildDTree (m + 1) (getSub t loc).count).count = (getSub t loc).count :=
    rebuildDTree_count (m + 1) (getSub t loc).count
  have hexact := treePot_setSub_exact H L t loc (rebuildDTree (m + 1) (getSub t loc).count) hcnt
  simp only [hzero, Nat.add_zero] at hexact
  have hpay : pmaSize L (m + 1) ≤ 4 * treePot H L (getSub t loc) := by
    cases hsub : getSub t loc with
    | node uL uR =>
      rw [hsub] at hviol
      simp only [treePot]
      cases hviol with
      | inl hvL =>
        have h1 := violating_child_pays_rebalance hH hL (by omega) hvL
        omega
      | inr hvR =>
        have h1 := violating_child_pays_rebalance hH hL (by omega) hvR
        omega
  omega

/-- A single verified PMA operation step (leaf edit of cost `L`, plus either no rebalance
    or a triggered rebalance at an in-bounds ancestor with a violating child). -/
structure PmaStep (H L : Nat) (t t' : DTree H) (work : Nat) : Prop where
  step_valid :
    ∃ (p : DPath H) (inc : Bool),
      let t1 := mutateLeaf t p inc
      (t' = t1 ∧ work = L) ∨
      (∃ (m : Nat) (loc : DSubLoc (m + 1) H),
        m + 1 ≤ H ∧
        PmaInBounds H L (m + 1) (getSub t1 loc).count ∧
        (match getSub t1 loc with
         | .node uL uR => ¬ PmaInBounds H L m uL.count ∨ ¬ PmaInBounds H L m uR.count) ∧
        t' = setSub t1 loc (rebuildDTree (m + 1) (getSub t1 loc).count) ∧
        work = L + pmaSize L (m + 1))

/-- **Single-Operation PMA `O(H²)` Amortized Bound Theorem:**
    Every PMA insertion or deletion has amortized cost (using `Ψ = 4 * treePot`) at most
    `L + 16 * H² = O(log² M)`! -/
theorem pma_op_amortized_bound {H L : Nat} (hH : 0 < H) (hL : 4 * H ≤ L)
    {t t' : DTree H} {work : Nat} (hstep : PmaStep H L t t' work) :
    work + 4 * treePot H L t' ≤ 4 * treePot H L t + (L + 16 * H * H) := by
  rcases hstep.step_valid with ⟨p, inc, hcases⟩
  have hmut : treePot H L (mutateLeaf t p inc) ≤ treePot H L t + 4 * H * H :=
    treePot_mutateLeaf_le H L t p inc
  have h4x4 : 4 * (4 * H * H) = 16 * H * H := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  cases hcases with
  | inl hno =>
    rcases hno with ⟨rfl, rfl⟩
    omega
  | inr hreb =>
    rcases hreb with ⟨m, loc, hm, hb, hviol, rfl, rfl⟩
    have hdrop := rebalance_sub_amortized_nonpositive hH hL hm (mutateLeaf t p inc) loc hb hviol
    omega

/-- Multi-step sequence of valid PMA operations accumulating total work. -/
inductive PmaSeq (H L : Nat) : DTree H → DTree H → Nat → Nat → Prop where
  | nil (t : DTree H) : PmaSeq H L t t 0 0
  | cons {t0 t1 t2 : DTree H} {w1 wRest n : Nat}
      (hs : PmaStep H L t0 t1 w1)
      (hr : PmaSeq H L t1 t2 wRest n) :
      PmaSeq H L t0 t2 (w1 + wRest) (n + 1)

/-- **End-to-End Telescoping PMA `O(T · log² M)` Sequence Bound Theorem:**
    Over ANY sequence of `T` insertions/deletions starting from a freshly balanced PMA `t0`
    (`treePot H L t0 = 0`), the TOTAL physical slot work is strictly at most
    `T * (L + 16 * H²)`. -/
theorem pma_seq_total_work_bound {H L : Nat} (hH : 0 < H) (hL : 4 * H ≤ L)
    {t0 tn : DTree H} {totalWork T : Nat}
    (hseq : PmaSeq H L t0 tn totalWork T) :
    totalWork + 4 * treePot H L tn ≤ 4 * treePot H L t0 + T * (L + 16 * H * H) := by
  induction hseq with
  | nil t => simp
  | cons hs hr ih =>
    have h1 := pma_op_amortized_bound hH hL hs
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Corollary starting from a freshly balanced PMA (`treePot = 0`):
    `totalWork ≤ T * (L + 16 * H²)`. -/
theorem pma_seq_from_balanced_bound {H L c : Nat} (hH : 0 < H) (hL : 4 * H ≤ L)
    (hb : PmaInBounds H L H c) {tn : DTree H} {totalWork T : Nat}
    (hseq : PmaSeq H L (rebuildDTree H c) tn totalWork T) :
    totalWork ≤ T * (L + 16 * H * H) := by
  have h0 : treePot H L (rebuildDTree H c) = 0 :=
    rebuildDTree_pot_zero hH hL (Nat.le_refl H) hb
  have htot := pma_seq_total_work_bound hH hL hseq
  rw [h0] at htot
  omega

-- ----------------------------------------------------------------------------
-- 1.5 De-Amortized Incremental Rebalance Deadline Theorem
-- ----------------------------------------------------------------------------

/-- **De-Amortized Worst-Case Schedule Theorem:**
    If an incremental background rebalance of total work `W` runs across `slack > 0`
    future operations at constant rate `rate = ceilDiv W slack` steps per operation,
    then after `slack` operations at least `W` work has been executed (completing
    strictly before the next possible threshold violation at that level), and
    `rate * slack < W + slack`. -/
theorem deamortized_completes_before_deadline {W slack : Nat} (hs : 0 < slack) :
    W ≤ ceilDiv W slack * slack ∧
    ceilDiv W slack * slack < W + slack := by
  unfold ceilDiv
  have hdm := Nat.div_add_mod (W + slack - 1) slack
  have hrem : (W + slack - 1) % slack < slack := Nat.mod_lt _ hs
  rw [Nat.mul_comm] at hdm
  omega

/-- Concrete rate bound for a PMA window of size `S(h+1)` with `2 * S(h+1)` slot ops
    and guaranteed child slack `Δ ≥ S(h+1) / (8 * H)`: each active level performs at
    most `16 * H + 1 = O(H)` worst-case work per operation, so across at most `H`
    concurrent levels total worst-case per-op work is `≤ H * (16 * H + 1) = O(H²)`. -/
theorem deamortized_pma_rate_bound {H S slack : Nat} (_hH : 0 < H) (hs : 0 < slack)
    (hslack : S ≤ 8 * H * slack) :
    ceilDiv (2 * S) slack ≤ 16 * H + 1 := by
  unfold ceilDiv
  have h1 : 2 * S + slack - 1 ≤ (16 * H + 1) * slack := by
    rw [Nat.add_mul, Nat.one_mul]
    have hmul : 2 * S ≤ 2 * (8 * H * slack) := Nat.mul_le_mul_left 2 hslack
    have hassoc : 2 * (8 * H * slack) = (16 * H) * slack := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have h2 := Nat.div_le_div_right (c := slack) h1
  rw [Nat.mul_div_cancel (16 * H + 1) hs] at h2
  exact h2


-- ============================================================================
-- SECTION 2: Formal Derivatives of Regular Types (∂T, McBride) & Huet Zippers
-- ============================================================================

/-- Regular polynomial type functor expressions `F(X)`. -/
inductive TyExpr where
  | zero : TyExpr
  | one : TyExpr
  | var : TyExpr
  | const (k : Nat) : TyExpr
  | add (f g : TyExpr) : TyExpr
  | mul (f g : TyExpr) : TyExpr
deriving Repr, DecidableEq

/-- Formal McBride derivative `∂F / ∂X` (type of one-hole contexts of `F`). -/
def TyExpr.deriv : TyExpr → TyExpr
  | .zero => .zero
  | .one => .zero
  | .var => .one
  | .const _ => .zero
  | .add f g => .add f.deriv g.deriv
  | .mul f g => .add (.mul f.deriv g) (.mul f g.deriv)

/-- Functor composition `F ∘ G` (substituting `G` for `var` inside `F`). -/
def TyExpr.subst : TyExpr → TyExpr → TyExpr
  | .zero, _ => .zero
  | .one, _ => .one
  | .var, g => g
  | .const k, _ => .const k
  | .add f1 f2, g => .add (f1.subst g) (f2.subst g)
  | .mul f1 f2, g => .mul (f1.subst g) (f2.subst g)

/-- Cardinality / polynomial semantics `⟦F⟧(x) : Nat`. -/
def TyExpr.evalSize : TyExpr → Nat → Nat
  | .zero, _ => 0
  | .one, _ => 1
  | .var, x => x
  | .const k, _ => k
  | .add f g, x => f.evalSize x + g.evalSize x
  | .mul f g, x => f.evalSize x * g.evalSize x

theorem tyExpr_evalSize_subst (f g : TyExpr) (x : Nat) :
    (f.subst g).evalSize x = f.evalSize (g.evalSize x) := by
  induction f with
  | zero => rfl
  | one => rfl
  | var => rfl
  | const _ => rfl
  | add f1 f2 ih1 ih2 => simp [TyExpr.subst, TyExpr.evalSize, ih1, ih2]
  | mul f1 f2 ih1 ih2 => simp [TyExpr.subst, TyExpr.evalSize, ih1, ih2]

/-- **McBride Chain Rule for One-Hole Contexts:**
    `⟦∂(F ∘ G)⟧(x) = ⟦(∂F ∘ G) × ∂G⟧(x)` for ALL polynomial functors `F, G`! -/
theorem tyExpr_deriv_chain_rule (f g : TyExpr) (x : Nat) :
    (f.subst g).deriv.evalSize x =
    (f.deriv.subst g).evalSize x * g.deriv.evalSize x := by
  induction f with
  | zero => simp [TyExpr.subst, TyExpr.deriv, TyExpr.evalSize]
  | one => simp [TyExpr.subst, TyExpr.deriv, TyExpr.evalSize]
  | var => simp [TyExpr.subst, TyExpr.deriv, TyExpr.evalSize]
  | const _ => simp [TyExpr.subst, TyExpr.deriv, TyExpr.evalSize]
  | add f1 f2 ih1 ih2 =>
    simp only [TyExpr.subst, TyExpr.deriv, TyExpr.evalSize]
    rw [ih1, ih2, Nat.add_mul]
  | mul f1 f2 ih1 ih2 =>
    simp only [TyExpr.subst, TyExpr.deriv, TyExpr.evalSize]
    rw [ih1, ih2]
    -- Both sides expand to `f1'(g)*g'*f2(g) + f1(g)*f2'(g)*g'`
    have h1 : (f1.deriv.subst g).evalSize x * g.deriv.evalSize x * (f2.subst g).evalSize x =
              (f1.deriv.subst g).evalSize x * (f2.subst g).evalSize x * g.deriv.evalSize x := by
      rw [Nat.mul_assoc, Nat.mul_comm (g.deriv.evalSize x), ← Nat.mul_assoc]
    have h2 : (f1.subst g).evalSize x * ((f2.deriv.subst g).evalSize x * g.deriv.evalSize x) =
              (f1.subst g).evalSize x * (f2.deriv.subst g).evalSize x * g.deriv.evalSize x := by
      rw [← Nat.mul_assoc]
    rw [h1, h2, ← Nat.add_mul]

/-- Binary tree pattern functor `F_A(X) = 1 + A * X * X`. -/
def binTreeFunctor (aSize : Nat) : TyExpr :=
  .add .one (.mul (.const aSize) (.mul .var .var))

/-- **Exact Binary Tree Zipper Derivative Identity:**
    `⟦∂(1 + A * X²)⟧(x) = 2 * A * x`, matching `Crumb α ≅ Bool × α × BinTree α`! -/
theorem deriv_binTreeFunctor_exact (aSize x : Nat) :
    (binTreeFunctor aSize).deriv.evalSize x = 2 * aSize * x := by
  simp only [binTreeFunctor, TyExpr.deriv, TyExpr.evalSize]
  have h1 : aSize * (1 * x + x * 1) = 2 * aSize * x := by
    have : 1 * x + x * 1 = 2 * x := by omega
    rw [this]
    rw [Nat.mul_comm 2 aSize, Nat.mul_assoc]
  omega

/-- Static byte size of a linearized `TyExpr` value when `var` is stored as a fixed
    `refBytes`-byte relative index (zero raw pointers!). -/
def TyExpr.layoutBytes (refBytes : Nat) : TyExpr → Nat
  | .zero => 0
  | .one => 0
  | .var => refBytes
  | .const k => k
  | .add f g => 4 + max (f.layoutBytes refBytes) (g.layoutBytes refBytes)
  | .mul f g => f.layoutBytes refBytes + g.layoutBytes refBytes

/-- A zipper trail of depth `≤ H` over `∂F` fits statically inside `H * layoutBytes(∂F)`. -/
theorem zipper_stack_bytes_bound (refBytes H depth : Nat) (f : TyExpr)
    (hd : depth ≤ H) :
    depth * f.deriv.layoutBytes refBytes ≤ H * f.deriv.layoutBytes refBytes :=
  Nat.mul_le_mul_right _ hd

-- ----------------------------------------------------------------------------
-- 2.1 Concrete Huet Zipper on Binary Trees: Navigation, Edits & Rotations
-- ----------------------------------------------------------------------------

/-- Binary tree carrying values of type `α`. -/
inductive BinTree (α : Type) where
  | leaf : BinTree α
  | node (val : α) (left right : BinTree α) : BinTree α
deriving Repr, DecidableEq

def BinTree.size {α : Type} : BinTree α → Nat
  | .leaf => 0
  | .node _ l r => 1 + l.size + r.size

def BinTree.height {α : Type} : BinTree α → Nat
  | .leaf => 0
  | .node _ l r => 1 + max l.height r.height

def BinTree.inorder {α : Type} : BinTree α → List α
  | .leaf => []
  | .node v l r => l.inorder ++ [v] ++ r.inorder

def BinTree.map {α β : Type} (f : α → β) : BinTree α → BinTree β
  | .leaf => .leaf
  | .node v l r => .node (f v) (l.map f) (r.map f)

def BinTree.mirror {α : Type} : BinTree α → BinTree α
  | .leaf => .leaf
  | .node v l r => .node v r.mirror l.mirror

/-- One-hole context frame (`∂_X (1 + α * X²) ≅ α × X + α × X`). -/
inductive Crumb (α : Type) where
  | leftCrumb (val : α) (rightSib : BinTree α) : Crumb α
  | rightCrumb (val : α) (leftSib : BinTree α) : Crumb α
deriving Repr, DecidableEq

/-- Huet Zipper: focus subtree + LIFO stack of one-hole crumbs (top = nearest parent). -/
structure Zipper (α : Type) where
  focus : BinTree α
  trail : List (Crumb α)
deriving Repr, DecidableEq

def Zipper.ofTree {α : Type} (t : BinTree α) : Zipper α :=
  { focus := t, trail := [] }

def plugTrail {α : Type} : BinTree α → List (Crumb α) → BinTree α
  | t, [] => t
  | t, .leftCrumb v r :: cs => plugTrail (.node v t r) cs
  | t, .rightCrumb v l :: cs => plugTrail (.node v l t) cs

def Zipper.toTree {α : Type} (z : Zipper α) : BinTree α :=
  plugTrail z.focus z.trail

def Zipper.goLeft {α : Type} (z : Zipper α) : Option (Zipper α) :=
  match z.focus with
  | .leaf => none
  | .node v l r => some { focus := l, trail := .leftCrumb v r :: z.trail }

def Zipper.goRight {α : Type} (z : Zipper α) : Option (Zipper α) :=
  match z.focus with
  | .leaf => none
  | .node v l r => some { focus := r, trail := .rightCrumb v l :: z.trail }

def Zipper.goUp {α : Type} (z : Zipper α) : Option (Zipper α) :=
  match z.trail with
  | [] => none
  | .leftCrumb v r :: cs => some { focus := .node v z.focus r, trail := cs }
  | .rightCrumb v l :: cs => some { focus := .node v l z.focus, trail := cs }

def Zipper.replaceFocus {α : Type} (z : Zipper α) (t' : BinTree α) : Zipper α :=
  { z with focus := t' }

def Zipper.modifyVal {α : Type} (z : Zipper α) (f : α → α) : Zipper α :=
  match z.focus with
  | .leaf => z
  | .node v l r => { z with focus := .node (f v) l r }

/-- Local left rotation at the zipper focus (`O(1)` in-place!). -/
def BinTree.rotLeft {α : Type} : BinTree α → BinTree α
  | .node x a (.node y b c) => .node y (.node x a b) c
  | t => t

/-- Local right rotation at the zipper focus (`O(1)` in-place!). -/
def BinTree.rotRight {α : Type} : BinTree α → BinTree α
  | .node y (.node x a b) c => .node x a (.node y b c)
  | t => t

def Zipper.rotateLeft {α : Type} (z : Zipper α) : Zipper α :=
  { z with focus := z.focus.rotLeft }

def Zipper.rotateRight {α : Type} (z : Zipper α) : Zipper α :=
  { z with focus := z.focus.rotRight }

theorem zipper_toTree_ofTree {α : Type} (t : BinTree α) :
    (Zipper.ofTree t).toTree = t := rfl

theorem zipper_goLeft_goUp {α : Type} (z z' : Zipper α)
    (h : z.goLeft = some z') : z'.goUp = some z := by
  cases z with
  | mk f tr =>
    cases f with
    | leaf => simp [Zipper.goLeft] at h
    | node v l r =>
      simp only [Zipper.goLeft, Option.some.injEq] at h
      subst h
      rfl

theorem zipper_goRight_goUp {α : Type} (z z' : Zipper α)
    (h : z.goRight = some z') : z'.goUp = some z := by
  cases z with
  | mk f tr =>
    cases f with
    | leaf => simp [Zipper.goRight] at h
    | node v l r =>
      simp only [Zipper.goRight, Option.some.injEq] at h
      subst h
      rfl

theorem zipper_toTree_goLeft {α : Type} (z z' : Zipper α)
    (h : z.goLeft = some z') : z'.toTree = z.toTree := by
  cases z with
  | mk f tr =>
    cases f with
    | leaf => simp [Zipper.goLeft] at h
    | node v l r =>
      simp only [Zipper.goLeft, Option.some.injEq] at h
      subst h
      rfl

theorem zipper_toTree_goRight {α : Type} (z z' : Zipper α)
    (h : z.goRight = some z') : z'.toTree = z.toTree := by
  cases z with
  | mk f tr =>
    cases f with
    | leaf => simp [Zipper.goRight] at h
    | node v l r =>
      simp only [Zipper.goRight, Option.some.injEq] at h
      subst h
      rfl

theorem zipper_toTree_goUp {α : Type} (z z' : Zipper α)
    (h : z.goUp = some z') : z'.toTree = z.toTree := by
  cases z with
  | mk f tr =>
    cases tr with
    | nil => simp [Zipper.goUp] at h
    | cons c cs =>
      cases c with
      | leftCrumb v r =>
        simp only [Zipper.goUp, Option.some.injEq] at h
        subst h; rfl
      | rightCrumb v l =>
        simp only [Zipper.goUp, Option.some.injEq] at h
        subst h; rfl

/-- Exact size of `plugTrail` decomposes additively into focus size + trail context size. -/
def trailSize {α : Type} : List (Crumb α) → Nat
  | [] => 0
  | .leftCrumb _ r :: cs => 1 + r.size + trailSize cs
  | .rightCrumb _ l :: cs => 1 + l.size + trailSize cs

theorem plugTrail_size {α : Type} (t : BinTree α) (tr : List (Crumb α)) :
    (plugTrail t tr).size = t.size + trailSize tr := by
  induction tr generalizing t with
  | nil => simp [plugTrail, trailSize]
  | cons c cs ih =>
    cases c with
    | leftCrumb v r =>
      simp only [plugTrail, trailSize]
      rw [ih (.node v t r)]
      simp only [BinTree.size]; omega
    | rightCrumb v l =>
      simp only [plugTrail, trailSize]
      rw [ih (.node v l t)]
      simp only [BinTree.size]; omega

/-- **Exact Zipper Graft / Prune Size Conservation Theorem:**
    Replacing focus `z.focus` with `t'` satisfies
    `size(toTree(replaceFocus z t')) + size(z.focus) = size(toTree z) + size(t')`. -/
theorem zipper_replaceFocus_size {α : Type} (z : Zipper α) (t' : BinTree α) :
    (z.replaceFocus t').toTree.size + z.focus.size = z.toTree.size + t'.size := by
  simp only [Zipper.replaceFocus, Zipper.toTree]
  rw [plugTrail_size, plugTrail_size]
  omega

/-- Local left rotation preserves exact in-order traversal (`BST` invariant!). -/
theorem binTree_rotLeft_inorder {α : Type} (t : BinTree α) :
    t.rotLeft.inorder = t.inorder := by
  cases t with
  | leaf => rfl
  | node x a r =>
    cases r with
    | leaf => rfl
    | node y b c =>
      simp [BinTree.rotLeft, BinTree.inorder, List.append_assoc]

/-- Local right rotation preserves exact in-order traversal (`BST` invariant!). -/
theorem binTree_rotRight_inorder {α : Type} (t : BinTree α) :
    t.rotRight.inorder = t.inorder := by
  cases t with
  | leaf => rfl
  | node y l c =>
    cases l with
    | leaf => rfl
    | node x a b =>
      simp [BinTree.rotRight, BinTree.inorder, List.append_assoc]

/-- Plugging two trees with identical `inorder` into the same context produces identical `inorder`. -/
theorem plugTrail_inorder_congr {α : Type} {t1 t2 : BinTree α} (tr : List (Crumb α))
    (h : t1.inorder = t2.inorder) :
    (plugTrail t1 tr).inorder = (plugTrail t2 tr).inorder := by
  induction tr generalizing t1 t2 with
  | nil => exact h
  | cons c cs ih =>
    cases c with
    | leftCrumb v r =>
      simp only [plugTrail]
      apply ih
      simp only [BinTree.inorder, h]
    | rightCrumb v l =>
      simp only [plugTrail]
      apply ih
      simp only [BinTree.inorder, h]

/-- **Zipper Rotation In-Order Preservation Theorem (Full Tree!):**
    Performing `rotateLeft` or `rotateRight` at ANY deep cursor position inside a
    tree preserves the entire tree's `inorder` traversal identically! -/
theorem zipper_rotateLeft_inorder {α : Type} (z : Zipper α) :
    z.rotateLeft.toTree.inorder = z.toTree.inorder :=
  plugTrail_inorder_congr z.trail (binTree_rotLeft_inorder z.focus)

theorem zipper_rotateRight_inorder {α : Type} (z : Zipper α) :
    z.rotateRight.toTree.inorder = z.toTree.inorder :=
  plugTrail_inorder_congr z.trail (binTree_rotRight_inorder z.focus)

/-- **Static Stack-Depth Bound for Zippers (`trail.length + focus.height ≤ toTree.height`):**
    A zipper trail can NEVER exceed the height of the enclosing tree!
    Connected to Brique 2's Sized Types (`Tree^{N, H}`), a fixed C11 stack array
    `Crumb[H]` is statically guaranteed never to overflow! -/
theorem plugTrail_height_ge {α : Type} (t : BinTree α) (tr : List (Crumb α)) :
    tr.length + t.height ≤ (plugTrail t tr).height := by
  induction tr generalizing t with
  | nil => simp [plugTrail]
  | cons c cs ih =>
    cases c with
    | leftCrumb v r =>
      simp only [plugTrail, List.length_cons]
      have hrec := ih (.node v t r)
      simp only [BinTree.height] at hrec
      omega
    | rightCrumb v l =>
      simp only [plugTrail, List.length_cons]
      have hrec := ih (.node v l t)
      simp only [BinTree.height] at hrec
      omega

theorem zipper_depth_le_height {α : Type} (z : Zipper α) :
    z.trail.length ≤ z.toTree.height := by
  have h := plugTrail_height_ge z.focus z.trail
  unfold Zipper.toTree
  omega

-- ----------------------------------------------------------------------------
-- 2.2 Flat-Array Linearized Index Zipper (Zero Raw Pointers, Brique 1 Compliant)
-- ----------------------------------------------------------------------------

/-- Flat-array node using relative indices `Option Nat` (no raw pointers!). -/
structure FlatNode (α : Type) where
  val : α
  left : Option Nat
  right : Option Nat
deriving Repr, DecidableEq

/-- A flat linearized tree stored in a contiguous array (list) of nodes. -/
abbrev FlatArena (α : Type) := List (FlatNode α)

/-- Fuel-bounded safe denotation from flat arena index to functional `BinTree α`. -/
def denoteFlat {α : Type} (arena : FlatArena α) : Nat → Option Nat → BinTree α
  | 0, _ => .leaf
  | _, none => .leaf
  | fuel + 1, some idx =>
    match arena[idx]? with
    | none => .leaf
    | some nd => .node nd.val (denoteFlat arena fuel nd.left) (denoteFlat arena fuel nd.right)

/-- Lightweight flat zipper crumb: stores ONLY `(parentIdx, wentLeft)` (8 bytes in C11!),
    NEVER copying any sibling subtree! -/
structure FlatCrumb where
  parentIdx : Nat
  wentLeft : Bool
deriving Repr, DecidableEq

structure FlatZipper where
  focus : Option Nat
  trail : List FlatCrumb
deriving Repr, DecidableEq

def flatGoLeft {α : Type} (arena : FlatArena α) (z : FlatZipper) : Option FlatZipper :=
  match z.focus with
  | none => none
  | some idx =>
    match arena[idx]? with
    | none => none
    | some nd => some { focus := nd.left, trail := { parentIdx := idx, wentLeft := true } :: z.trail }

def flatGoRight {α : Type} (arena : FlatArena α) (z : FlatZipper) : Option FlatZipper :=
  match z.focus with
  | none => none
  | some idx =>
    match arena[idx]? with
    | none => none
    | some nd => some { focus := nd.right, trail := { parentIdx := idx, wentLeft := false } :: z.trail }

def flatGoUp (z : FlatZipper) : Option FlatZipper :=
  match z.trail with
  | [] => none
  | c :: cs => some { focus := some c.parentIdx, trail := cs }

/-- Denote a `FlatZipper` directly into a functional Huet `Zipper α`! -/
def denoteFlatTrail {α : Type} (arena : FlatArena α) (fuel : Nat) :
    List FlatCrumb → Option (List (Crumb α))
  | [] => some []
  | c :: cs =>
    match arena[c.parentIdx]?, denoteFlatTrail arena fuel cs with
    | some nd, some rest =>
      if c.wentLeft then
        some (.leftCrumb nd.val (denoteFlat arena fuel nd.right) :: rest)
      else
        some (.rightCrumb nd.val (denoteFlat arena fuel nd.left) :: rest)
    | _, _ => none

def denoteFlatZipper {α : Type} (arena : FlatArena α) (fuel : Nat) (fz : FlatZipper) :
    Option (Zipper α) :=
  match denoteFlatTrail arena fuel fz.trail with
  | none => none
  | some tr => some { focus := denoteFlat arena (fuel + 1) fz.focus, trail := tr }

/-- Exact `flatGoLeft` / `flatGoUp` round-trip invertibility on the flat index zipper! -/
theorem flatGoLeft_flatGoUp {α : Type} (arena : FlatArena α) (fz fz' : FlatZipper)
    (h : flatGoLeft arena fz = some fz') : flatGoUp fz' = some fz := by
  cases fz with
  | mk foc tr =>
    cases foc with
    | none => simp [flatGoLeft] at h
    | some idx =>
      simp only [flatGoLeft] at h
      cases hget : arena[idx]? with
      | none => rw [hget] at h; simp at h
      | some nd =>
        rw [hget] at h
        simp only [Option.some.injEq] at h
        subst h
        rfl

theorem flatGoRight_flatGoUp {α : Type} (arena : FlatArena α) (fz fz' : FlatZipper)
    (h : flatGoRight arena fz = some fz') : flatGoUp fz' = some fz := by
  cases fz with
  | mk foc tr =>
    cases foc with
    | none => simp [flatGoRight] at h
    | some idx =>
      simp only [flatGoRight] at h
      cases hget : arena[idx]? with
      | none => rw [hget] at h; simp at h
      | some nd =>
        rw [hget] at h
        simp only [Option.some.injEq] at h
        subst h
        rfl

/-- Acyclicity / height-bound witness for a flat arena node (no raw pointers, no cycles). -/
def FlatDepthAt {α : Type} (arena : FlatArena α) : Nat → Option Nat → Prop
  | _, none => True
  | 0, some _ => False
  | k + 1, some idx =>
    ∃ nd, arena[idx]? = some nd ∧ FlatDepthAt arena k nd.left ∧ FlatDepthAt arena k nd.right

/-- Once `fuel ≥ k`, `denoteFlat` is completely independent of `fuel`! -/
theorem denoteFlat_fuel_irrel {α : Type} (arena : FlatArena α) :
    ∀ {k f1 f2 : Nat} {o : Option Nat},
      FlatDepthAt arena k o → k ≤ f1 → k ≤ f2 →
      denoteFlat arena f1 o = denoteFlat arena f2 o := by
  intro k
  induction k with
  | zero =>
    intro f1 f2 o h _ _
    cases o with
    | none => cases f1 <;> cases f2 <;> rfl
    | some _ => cases h
  | succ m ih =>
    intro f1 f2 o h hf1 hf2
    cases o with
    | none => cases f1 <;> cases f2 <;> rfl
    | some idx =>
      rcases h with ⟨nd, hget, hl, hr⟩
      cases f1 with
      | zero => omega
      | succ f1' =>
        cases f2 with
        | zero => omega
        | succ f2' =>
          simp only [denoteFlat, hget]
          congr 1
          · exact ih hl (by omega) (by omega)
          · exact ih hr (by omega) (by omega)

/-- Height bound of a flat trail: every crumb's sibling subtree has depth `≤ k`. -/
def FlatTrailDepth {α : Type} (arena : FlatArena α) (k : Nat) : List FlatCrumb → Prop
  | [] => True
  | c :: cs =>
    (∃ nd, arena[c.parentIdx]? = some nd ∧
      (if c.wentLeft then FlatDepthAt arena k nd.right else FlatDepthAt arena k nd.left)) ∧
    FlatTrailDepth arena k cs

theorem denoteFlatTrail_fuel_irrel {α : Type} (arena : FlatArena α) {k f1 f2 : Nat}
    {tr : List FlatCrumb} (h : FlatTrailDepth arena k tr) (hf1 : k ≤ f1) (hf2 : k ≤ f2) :
    denoteFlatTrail arena f1 tr = denoteFlatTrail arena f2 tr := by
  induction tr with
  | nil => rfl
  | cons c cs ih =>
    rcases h with ⟨⟨nd, hget, hsib⟩, hrest⟩
    simp only [denoteFlatTrail, hget]
    rw [ih hrest]
    cases hrec : denoteFlatTrail arena f2 cs with
    | none => rfl
    | some rest =>
      cases hdir : c.wentLeft with
      | true =>
        simp only [hdir, ↓reduceIte] at hsib ⊢
        rw [denoteFlat_fuel_irrel arena hsib hf1 hf2]
      | false =>
        simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hsib ⊢
        rw [denoteFlat_fuel_irrel arena hsib hf1 hf2]

/-- **Flat-Array Simulation Theorem (`flatGoLeft` commutes with Huet `Zipper.goLeft`!):**
    Navigating left in the zero-copy flat index array corresponds EXACTLY to
    `Zipper.goLeft` in the functional Huet zipper (with zero subtree copying!). -/
theorem flatGoLeft_simulates_zipper {α : Type} (arena : FlatArena α) {H fuel : Nat}
    (fz fz' : FlatZipper) (hz : Zipper α)
    (hfoc : FlatDepthAt arena (H + 1) fz.focus)
    (htr : FlatTrailDepth arena H fz.trail)
    (hfuel : H ≤ fuel)
    (hden : denoteFlatZipper arena fuel fz = some hz)
    (hgo : flatGoLeft arena fz = some fz') :
    ∃ hz', hz.goLeft = some hz' ∧
      denoteFlatZipper arena fuel fz' = some hz' ∧
      hz'.toTree = hz.toTree := by
  cases fz with
  | mk foc tr =>
    cases foc with
    | none => simp [flatGoLeft] at hgo
    | some idx =>
      simp only [flatGoLeft] at hgo
      cases hget : arena[idx]? with
      | none => rw [hget] at hgo; simp at hgo
      | some nd =>
        rw [hget] at hgo
        simp only [Option.some.injEq] at hgo
        subst hgo
        rcases hfoc with ⟨nd', hget', hl, hr⟩
        rw [hget] at hget'
        simp only [Option.some.injEq] at hget'
        subst hget'
        unfold denoteFlatZipper at hden
        cases hdtr : denoteFlatTrail arena fuel tr with
        | none => rw [hdtr] at hden; simp at hden
        | some tr' =>
          rw [hdtr] at hden
          simp only [Option.some.injEq] at hden
          subst hden
          have hleftEq : denoteFlat arena (fuel + 1) nd.left = denoteFlat arena fuel nd.left :=
            denoteFlat_fuel_irrel arena hl (by omega) hfuel
          refine ⟨{ focus := denoteFlat arena fuel nd.left,
                    trail := .leftCrumb nd.val (denoteFlat arena fuel nd.right) :: tr' },
            ?_, ?_, ?_⟩
          · simp [Zipper.goLeft, denoteFlat, hget]
          · simp [denoteFlatZipper, denoteFlatTrail, hget, hdtr, hleftEq]
          · simp [Zipper.toTree, plugTrail, denoteFlat, hget]

/-- **Flat-Array Simulation Theorem (`flatGoRight` commutes with Huet `Zipper.goRight`!):** -/
theorem flatGoRight_simulates_zipper {α : Type} (arena : FlatArena α) {H fuel : Nat}
    (fz fz' : FlatZipper) (hz : Zipper α)
    (hfoc : FlatDepthAt arena (H + 1) fz.focus)
    (htr : FlatTrailDepth arena H fz.trail)
    (hfuel : H ≤ fuel)
    (hden : denoteFlatZipper arena fuel fz = some hz)
    (hgo : flatGoRight arena fz = some fz') :
    ∃ hz', hz.goRight = some hz' ∧
      denoteFlatZipper arena fuel fz' = some hz' ∧
      hz'.toTree = hz.toTree := by
  cases fz with
  | mk foc tr =>
    cases foc with
    | none => simp [flatGoRight] at hgo
    | some idx =>
      simp only [flatGoRight] at hgo
      cases hget : arena[idx]? with
      | none => rw [hget] at hgo; simp at hgo
      | some nd =>
        rw [hget] at hgo
        simp only [Option.some.injEq] at hgo
        subst hgo
        rcases hfoc with ⟨nd', hget', hl, hr⟩
        rw [hget] at hget'
        simp only [Option.some.injEq] at hget'
        subst hget'
        unfold denoteFlatZipper at hden
        cases hdtr : denoteFlatTrail arena fuel tr with
        | none => rw [hdtr] at hden; simp at hden
        | some tr' =>
          rw [hdtr] at hden
          simp only [Option.some.injEq] at hden
          subst hden
          have hrightEq : denoteFlat arena (fuel + 1) nd.right = denoteFlat arena fuel nd.right :=
            denoteFlat_fuel_irrel arena hr (by omega) hfuel
          refine ⟨{ focus := denoteFlat arena fuel nd.right,
                    trail := .rightCrumb nd.val (denoteFlat arena fuel nd.left) :: tr' },
            ?_, ?_, ?_⟩
          · simp [Zipper.goRight, denoteFlat, hget]
          · simp [denoteFlatZipper, denoteFlatTrail, hget, hdtr, hrightEq]
          · simp [Zipper.toTree, plugTrail, denoteFlat, hget]

/-- **Flat-Array Simulation Theorem (`flatGoUp` commutes with Huet `Zipper.goUp`!):**
    When the top crumb's parent links back to `fz.focus` (valid flat zipper link),
    ascending via `flatGoUp` commutes EXACTLY with `Zipper.goUp` and preserves `toTree`! -/
theorem flatGoUp_simulates_zipper {α : Type} (arena : FlatArena α) {H fuel : Nat}
    (fz fz' : FlatZipper) (hz : Zipper α)
    (hlink : match fz.trail with
      | [] => True
      | c :: _ => ∃ nd, arena[c.parentIdx]? = some nd ∧
          (if c.wentLeft then nd.left = fz.focus else nd.right = fz.focus))
    (hfoc : FlatDepthAt arena H fz.focus)
    (hfuel : H ≤ fuel)
    (hden : denoteFlatZipper arena fuel fz = some hz)
    (hgo : flatGoUp fz = some fz') :
    ∃ hz', hz.goUp = some hz' ∧
      denoteFlatZipper arena fuel fz' = some hz' ∧
      hz'.toTree = hz.toTree := by
  cases fz with
  | mk foc tr =>
    cases tr with
    | nil => simp [flatGoUp] at hgo
    | cons c cs =>
      simp only [flatGoUp, Option.some.injEq] at hgo
      subst hgo
      rcases hlink with ⟨nd, hget, hchild⟩
      unfold denoteFlatZipper at hden
      simp only [denoteFlatTrail, hget] at hden
      cases hdcs : denoteFlatTrail arena fuel cs with
      | none => rw [hdcs] at hden; simp at hden
      | some tr' =>
        rw [hdcs] at hden
        have hfocEq : denoteFlat arena (fuel + 1) foc = denoteFlat arena fuel foc :=
          denoteFlat_fuel_irrel arena hfoc (by omega) hfuel
        cases hdir : c.wentLeft with
        | true =>
          simp only [hdir, ↓reduceIte] at hchild hden
          simp only [Option.some.injEq] at hden
          subst hden
          refine ⟨{ focus := .node nd.val (denoteFlat arena (fuel + 1) foc) (denoteFlat arena fuel nd.right),
                    trail := tr' }, ?_, ?_, ?_⟩
          · rfl
          · simp [denoteFlatZipper, hdcs, denoteFlat, hget, hchild, hfocEq]
          · rfl
        | false =>
          simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hchild hden
          simp only [Option.some.injEq] at hden
          subst hden
          refine ⟨{ focus := .node nd.val (denoteFlat arena fuel nd.left) (denoteFlat arena (fuel + 1) foc),
                    trail := tr' }, ?_, ?_, ?_⟩
          · rfl
          · simp [denoteFlatZipper, hdcs, denoteFlat, hget, hchild, hfocEq]
          · rfl

-- ============================================================================
-- SECTION 3: FBIP (Functional-But-In-Place) Reuse Algebra & Zero-Copy Soundness
-- ============================================================================

/-- QTT multiplicity semiring `{0, 1, ω}` matching Brique 1 (`ZcvidRegionDpsTypes.lean`). -/
inductive QttMult where
  | zero : QttMult
  | one  : QttMult
  | many : QttMult
deriving Repr, DecidableEq

/-- Fixed-size slab cell in a heapless stack-allocated arena (zero raw pointers!). -/
structure SlabCell where
  cellSize : Nat
  rc       : Nat         -- 0 = free / token-owned, 1 = uniquely owned, ≥ 2 = shared
  tag      : Nat         -- constructor tag (e.g. 1 = Cons/Node, 2 = Red, 3 = Black)
  val      : Int         -- payload value
  left     : Option Nat  -- relative index to child 0 / tail
  right    : Option Nat  -- relative index to child 1
deriving Repr, DecidableEq

/-- Fixed-capacity heapless slab store with exact allocation and reuse counters. -/
structure Slab where
  cells  : List SlabCell
  allocs : Nat
  reuses : Nat
deriving Repr, DecidableEq

/-- Linear FBIP reuse token carrying the consumed cell address and exact byte size. -/
structure ReuseTok where
  addr    : Nat
  tokSize : Nat
deriving Repr, DecidableEq

/-- Helper: functional list update at index `i` preserving length and all `j ≠ i`. -/
def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => simp [listSet, ih]

theorem listSet_get_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    (listSet xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [listSet, List.getElem?_cons_succ]
      apply ih
      simp at hi; omega

theorem listSet_get_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : j ≠ i) :
    (listSet xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ k => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [listSet, List.getElem?_cons_succ]
        exact ih i' j' (by omega)

/-- Count of currently live (`rc > 0`) cells in a slab. -/
def liveCount : List SlabCell → Nat
  | [] => 0
  | c :: cs => (if 0 < c.rc then 1 else 0) + liveCount cs

theorem liveCount_listSet_eq {xs : List SlabCell} {i : Nat} {c c' : SlabCell}
    (hget : xs[i]? = some c) :
    liveCount (listSet xs i c') + (if 0 < c.rc then 1 else 0) =
    liveCount xs + (if 0 < c'.rc then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hget
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [listSet, liveCount]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [listSet, liveCount]
      have hrec := ih hget
      omega

/-- **Brique 1 QTT Linearity Bridge:**
    Static multiplicity `QttMult.one` guarantees runtime uniqueness (`rc = 1`). -/
def QttLinearSound (m : QttMult) (s : Slab) (addr : Nat) : Prop :=
  m = .one → ∃ c, s.cells[addr]? = some c ∧ c.rc = 1

/-- Perceus / FBIP `dropReuse` primitive:
    - If `rc = 1` (unique): transitions `rc` to `0` (ownership transferred to linear `ReuseTok`)
      and returns `some { addr, tokSize := c.cellSize }`.
    - If `rc ≥ 2` (shared): decrements `rc` by 1 and returns `none` (anti-aliasing!).
    - If `rc = 0` or OOB: returns `none`. -/
def tryDropReuse (s : Slab) (addr : Nat) : Slab × Option ReuseTok :=
  match s.cells[addr]? with
  | none => (s, none)
  | some c =>
    if c.rc == 1 then
      let c' := { c with rc := 0 }
      ({ s with cells := listSet s.cells addr c' }, some { addr := addr, tokSize := c.cellSize })
    else if 1 < c.rc then
      let c' := { c with rc := c.rc - 1 }
      ({ s with cells := listSet s.cells addr c' }, none)
    else
      (s, none)

/-- FBIP in-place constructor overwrite using a linear `ReuseTok`:
    succeeds ONLY IF `tok.tokSize = reqSize`, `tok.addr` is in bounds, `c.cellSize = reqSize`,
    AND `c.rc = 0` (token not yet spent!). Performs **0 new allocations** (`allocs` unchanged). -/
def reuseOverwrite (s : Slab) (tok : ReuseTok) (reqSize tag : Nat)
    (val : Int) (l r : Option Nat) : Option Slab :=
  if tok.tokSize == reqSize then
    match s.cells[tok.addr]? with
    | none => none
    | some c =>
      if c.rc == 0 && c.cellSize == reqSize then
        let c' : SlabCell := { cellSize := reqSize, rc := 1, tag := tag, val := val, left := l, right := r }
        some { cells := listSet s.cells tok.addr c', allocs := s.allocs, reuses := s.reuses + 1 }
      else
        none
  else
    none

/-- Static QTT `1` guarantees `tryDropReuse` ALWAYS produces a valid `ReuseTok`! -/
theorem qtt_one_tryDropReuse_succeeds {s : Slab} {addr : Nat}
    (hqtt : QttLinearSound .one s addr) :
    ∃ c s', s.cells[addr]? = some c ∧
      tryDropReuse s addr = (s', some { addr := addr, tokSize := c.cellSize }) ∧
      s'.allocs = s.allocs ∧ s'.cells.length = s.cells.length := by
  rcases hqtt rfl with ⟨c, hget, hrc⟩
  refine ⟨c, { s with cells := listSet s.cells addr { c with rc := 0 } }, hget, ?_, rfl, ?_⟩
  · unfold tryDropReuse
    rw [hget]
    simp [hrc]
  · exact listSet_length s.cells addr _

/-- **Anti-Aliasing Soundness:** `tryDropReuse` NEVER hands out a reuse token for a
    shared cell (`rc ≥ 2`), preventing silent corruption of live aliases! -/
theorem tryDropReuse_rejects_shared {s : Slab} {addr : Nat} {c : SlabCell}
    (hget : s.cells[addr]? = some c) (hshared : 2 ≤ c.rc) :
    (tryDropReuse s addr).2 = none := by
  unfold tryDropReuse
  rw [hget]
  have hne : (c.rc == 1) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hgt : 1 < c.rc := by omega
  simp [hne, hgt]

/-- **Use-After-Free Rejection:** `tryDropReuse` NEVER hands out a reuse token for an
    already-free cell (`rc = 0`). -/
theorem tryDropReuse_rejects_free {s : Slab} {addr : Nat} {c : SlabCell}
    (hget : s.cells[addr]? = some c) (hfree : c.rc = 0) :
    (tryDropReuse s addr).2 = none := by
  unfold tryDropReuse
  rw [hget]
  simp [hfree]

/-- **Size-Mismatch Rejection:** `reuseOverwrite` strictly rejects overwriting a cell
    with a constructor of different byte size (`tok.tokSize ≠ reqSize`). -/
theorem reuseOverwrite_rejects_size_mismatch (s : Slab) (tok : ReuseTok)
    (reqSize tag : Nat) (val : Int) (l r : Option Nat) (hne : tok.tokSize ≠ reqSize) :
    reuseOverwrite s tok reqSize tag val l r = none := by
  unfold reuseOverwrite
  have hbeq : (tok.tokSize == reqSize) = false := by
    simp only [beq_eq_false_iff_ne]; exact hne
  simp [hbeq]

/-- Helper: `xs[i]? = some v → i < xs.length`. -/
private theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length := by
  by_cases hlt : i < xs.length
  · exact hlt
  · exfalso
    have hge : xs.length ≤ i := by omega
    rw [List.getElem?_eq_none hge] at h
    cases h

/-- **Linear Token Single-Consumption Theorem:**
    Once a `ReuseTok` is consumed by `reuseOverwrite`, trying to reuse the SAME token
    a second time ALWAYS returns `none` (zero double-reuse aliasing!). -/
theorem reuseOverwrite_rejects_double_use {s s1 : Slab} {tok : ReuseTok}
    {reqSize tag1 tag2 : Nat} {v1 v2 : Int} {l1 r1 l2 r2 : Option Nat}
    (h1 : reuseOverwrite s tok reqSize tag1 v1 l1 r1 = some s1) :
    reuseOverwrite s1 tok reqSize tag2 v2 l2 r2 = none := by
  unfold reuseOverwrite at h1 ⊢
  by_cases hsz : tok.tokSize = reqSize
  · have hbeq : (tok.tokSize == reqSize) = true := by simp [hsz]
    simp only [hbeq, ↓reduceIte] at h1 ⊢
    cases hget : s.cells[tok.addr]? with
    | none => rw [hget] at h1; simp at h1
    | some c =>
      rw [hget] at h1
      by_cases hcond : (c.rc == 0 && c.cellSize == reqSize) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at h1
        subst h1
        have hlt : tok.addr < s.cells.length := getElem?_some_lt hget
        have hget1 := listSet_get_eq s.cells tok.addr
          { cellSize := reqSize, rc := 1, tag := tag1, val := v1, left := l1, right := r1 } hlt
        simp [hget1]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1
        cases h1
  · have hbeq : (tok.tokSize == reqSize) = false := by
      simp only [beq_eq_false_iff_ne]; exact hsz
    simp [hbeq]

/-- **FBIP Zero-Allocation & Frame-Preservation Theorem:**
    A successful `reuseOverwrite` performs **EXACTLY ZERO** new allocations
    (`s'.allocs = s.allocs`), increments `reuses` by 1, preserves slab capacity, writes
    the exact new constructor at `tok.addr`, and leaves EVERY other cell `b ≠ tok.addr`
    100% untouched byte-for-byte! -/
theorem reuseOverwrite_sound {s s' : Slab} {tok : ReuseTok}
    {reqSize tag : Nat} {val : Int} {l r : Option Nat}
    (h : reuseOverwrite s tok reqSize tag val l r = some s') :
    s'.allocs = s.allocs ∧
    s'.reuses = s.reuses + 1 ∧
    s'.cells.length = s.cells.length ∧
    s'.cells[tok.addr]? = some { cellSize := reqSize, rc := 1, tag := tag, val := val, left := l, right := r } ∧
    (∀ b, b ≠ tok.addr → s'.cells[b]? = s.cells[b]?) := by
  unfold reuseOverwrite at h
  by_cases hsz : tok.tokSize = reqSize
  · have hbeq : (tok.tokSize == reqSize) = true := by simp [hsz]
    simp only [hbeq, ↓reduceIte] at h
    cases hget : s.cells[tok.addr]? with
    | none => rw [hget] at h; simp at h
    | some c =>
      rw [hget] at h
      by_cases hcond : (c.rc == 0 && c.cellSize == reqSize) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hlt : tok.addr < s.cells.length := getElem?_some_lt hget
        refine ⟨rfl, rfl, listSet_length s.cells tok.addr _,
                listSet_get_eq s.cells tok.addr _ hlt, ?_⟩
        intro b hne
        exact listSet_get_ne s.cells tok.addr b _ hne
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        cases h
  · have hbeq : (tok.tokSize == reqSize) = false := by
      simp only [beq_eq_false_iff_ne]; exact hsz
    simp [hbeq] at h

/-- **Combined Drop-and-Reuse Live-Cell Conservation Theorem:**
    Consuming a unique cell `addr` (`rc = 1`, size `sz`) via `tryDropReuse` and immediately
    overwriting it via `reuseOverwrite` preserves `liveCount` identically (`liveCount s2 = liveCount s`),
    performs ZERO allocations, and preserves every other cell `b ≠ addr`! -/
theorem fbip_drop_then_reuse_conserves_live {s : Slab} {addr sz tag : Nat} {val : Int}
    {l r : Option Nat} {c : SlabCell}
    (hget : s.cells[addr]? = some c) (hrc : c.rc = 1) (hsz : c.cellSize = sz) :
    ∃ s1 tok s2,
      tryDropReuse s addr = (s1, some tok) ∧
      reuseOverwrite s1 tok sz tag val l r = some s2 ∧
      s2.allocs = s.allocs ∧
      s2.reuses = s.reuses + 1 ∧
      liveCount s2.cells = liveCount s.cells ∧
      s2.cells[addr]? = some { cellSize := sz, rc := 1, tag := tag, val := val, left := l, right := r } ∧
      (∀ b, b ≠ addr → s2.cells[b]? = s.cells[b]?) := by
  have hlt : addr < s.cells.length := getElem?_some_lt hget
  let c0 : SlabCell := { c with rc := 0 }
  let s1 : Slab := { s with cells := listSet s.cells addr c0 }
  let tok : ReuseTok := { addr := addr, tokSize := sz }
  have hdrop : tryDropReuse s addr = (s1, some tok) := by
    unfold tryDropReuse
    rw [hget]
    simp [hrc, hsz, s1, c0, tok]
  have hget1 : s1.cells[addr]? = some c0 := listSet_get_eq s.cells addr c0 hlt
  let c2 : SlabCell := { cellSize := sz, rc := 1, tag := tag, val := val, left := l, right := r }
  let s2 : Slab := { cells := listSet s1.cells addr c2, allocs := s1.allocs, reuses := s1.reuses + 1 }
  have hre : reuseOverwrite s1 tok sz tag val l r = some s2 := by
    unfold reuseOverwrite
    simp [tok, hget1, c0, hsz, s2, c2]
  have hlc1 := liveCount_listSet_eq (xs := s.cells) (i := addr) (c := c) (c' := c0) hget
  have hlc2 := liveCount_listSet_eq (xs := s1.cells) (i := addr) (c := c0) (c' := c2) hget1
  have hlc_eq : liveCount s2.cells = liveCount s.cells := by
    simp only [s2, s1, c0, c2, hrc] at hlc1 hlc2 ⊢
    omega
  refine ⟨s1, tok, s2, hdrop, hre, rfl, rfl, hlc_eq, ?_, ?_⟩
  · have hlt1 : addr < s1.cells.length := by rw [listSet_length]; exact hlt
    exact listSet_get_eq s1.cells addr c2 hlt1
  · intro b hne
    change (listSet (listSet s.cells addr c0) addr c2)[b]? = s.cells[b]?
    rw [listSet_get_ne _ addr b c2 hne, listSet_get_ne _ addr b c0 hne]

-- ----------------------------------------------------------------------------
-- 3.1 Certified Zero-Allocation FBIP List Algorithms (`map` & `reverse`)
-- ----------------------------------------------------------------------------

/-- Denotation of a linked list stored in a fixed slab (using relative `.left` indices). -/
def denoteSlabList (s : Slab) : Nat → Option Nat → List Int
  | 0, _ => []
  | _, none => []
  | fuel + 1, some idx =>
    match s.cells[idx]? with
    | none => []
    | some c => c.val :: denoteSlabList s fuel c.left

/-- Unique, acyclic list ownership witness: `addrs` is the exact sequence of distinct
    unique (`rc = 1`, `cellSize = sz`) cell indices forming the list starting at `head`. -/
def UniqueListChain (s : Slab) (sz : Nat) : Option Nat → List Nat → Prop
  | none, [] => True
  | some idx, a :: rest =>
    idx = a ∧ a ∉ rest ∧
    ∃ c, s.cells[a]? = some c ∧ c.rc = 1 ∧ c.cellSize = sz ∧
      UniqueListChain s sz c.left rest
  | _, _ => False

/-- Frame lemma: modifying a cell NOT in `addrs` preserves `UniqueListChain` and `denoteSlabList`. -/
theorem denoteSlabList_frame {s1 s2 : Slab} {sz : Nat} :
    ∀ {head : Option Nat} {addrs : List Nat} {fuel : Nat},
      UniqueListChain s1 sz head addrs →
      addrs.length ≤ fuel →
      (∀ a, a ∈ addrs → s2.cells[a]? = s1.cells[a]?) →
      denoteSlabList s2 fuel head = denoteSlabList s1 fuel head ∧
      UniqueListChain s2 sz head addrs := by
  intro head addrs
  induction addrs generalizing head with
  | nil =>
    intro fuel hu _ _
    cases head with
    | none =>
      cases fuel <;> simp [denoteSlabList, UniqueListChain]
    | some _ => cases hu
  | cons a rest ih =>
    intro fuel hu hfuel hframe
    cases head with
    | none => cases hu
    | some idx =>
      rcases hu with ⟨rfl, hnotin, c, hget, hrc, hsz, hrest⟩
      cases fuel with
      | zero => simp at hfuel
      | succ f' =>
        have hget2 : s2.cells[idx]? = some c := by
          rw [hframe idx (List.Mem.head _)]; exact hget
        have hrec := ih hrest (by simp at hfuel; omega) (fun b hb => hframe b (List.Mem.tail _ hb))
        constructor
        · simp [denoteSlabList, hget, hget2, hrec.1]
        · exact ⟨rfl, hnotin, c, hget2, hrc, hsz, hrec.2⟩

/-- Helper: `denoteSlabList` is independent of `fuel` once `addrs.length ≤ fuel`. -/
theorem denoteSlabList_fuel_irrel {s : Slab} {sz : Nat} :
    ∀ {addrs : List Nat} {head : Option Nat} {f1 f2 : Nat},
      UniqueListChain s sz head addrs → addrs.length ≤ f1 → addrs.length ≤ f2 →
      denoteSlabList s f1 head = denoteSlabList s f2 head := by
  intro addrs
  induction addrs with
  | nil =>
    intro head f1 f2 hu _ _
    cases head with
    | none => cases f1 <;> cases f2 <;> rfl
    | some _ => cases hu
  | cons a rest ih =>
    intro head f1 f2 hu h1 h2
    cases head with
    | none => cases hu
    | some idx =>
      rcases hu with ⟨rfl, _, c, hget, _, _, hrest⟩
      cases f1 with
      | zero => simp at h1
      | succ f1' =>
        cases f2 with
        | zero => simp at h2
        | succ f2' =>
          simp only [denoteSlabList, hget]
          congr 1
          exact ih hrest (by simp at h1; omega) (by simp at h2; omega)

/-- **FBIP In-Place List Map (`fbipListMap`):**
    Consumes each uniquely owned list cell via `tryDropReuse` and immediately overwrites
    it in-place via `reuseOverwrite` with `f c.val` — ZERO allocations, ZERO copies! -/
def fbipListMap (sz : Nat) (f : Int → Int) : Slab → Nat → Option Nat → Slab
  | s, 0, _ => s
  | s, _, none => s
  | s, fuel + 1, some idx =>
    match s.cells[idx]? with
    | none => s
    | some c =>
      let tail := c.left
      let (s1, tokOpt) := tryDropReuse s idx
      let s2 := match tokOpt with
        | none => s1
        | some tok =>
          match reuseOverwrite s1 tok sz c.tag (f c.val) tail c.right with
          | none => s1
          | some s' => s'
      fbipListMap sz f s2 fuel tail

/-- **Zero-Allocation Proof for `fbipListMap`:** `allocs` never increases! -/
theorem fbipListMap_zero_alloc (sz : Nat) (f : Int → Int) :
    ∀ (s : Slab) (fuel : Nat) (head : Option Nat),
      (fbipListMap sz f s fuel head).allocs = s.allocs := by
  intro s fuel
  induction fuel generalizing s with
  | zero => intro head; rfl
  | succ k ih =>
    intro head
    cases head with
    | none => rfl
    | some idx =>
      simp only [fbipListMap]
      cases hget : s.cells[idx]? with
      | none => rfl
      | some c =>
        have hdrop_alloc : (tryDropReuse s idx).1.allocs = s.allocs := by
          unfold tryDropReuse; rw [hget]
          by_cases h1 : (c.rc == 1) = true
          · simp [h1]
          · by_cases h2 : 1 < c.rc
            · simp [h1, h2]
            · simp [h1, h2]
        rw [ih]
        cases htok : (tryDropReuse s idx).2 with
        | none => dsimp only; exact hdrop_alloc
        | some tok =>
          dsimp only
          cases hre : reuseOverwrite (tryDropReuse s idx).1 tok sz c.tag (f c.val) c.left c.right with
          | none => dsimp only; exact hdrop_alloc
          | some s' =>
            dsimp only
            have hs' := reuseOverwrite_sound hre
            exact hs'.1.trans hdrop_alloc

/-- **End-to-End Semantic Equivalence & Zero-Copy Soundness of `fbipListMap`:**
    For ANY uniquely owned list chain `addrs`, `fbipListMap` produces the EXACT same
    list as pure functional `List.map f`, performs `0` allocations, performs `addrs.length`
    in-place reuses, and leaves every cell outside `addrs` byte-for-byte untouched! -/
theorem fbipListMap_sound (sz : Nat) (f : Int → Int) :
    ∀ {addrs : List Nat} {s : Slab} {fuel : Nat} {head : Option Nat},
      UniqueListChain s sz head addrs →
      addrs.length ≤ fuel →
      let s' := fbipListMap sz f s fuel head
      denoteSlabList s' fuel head = (denoteSlabList s fuel head).map f ∧
      s'.allocs = s.allocs ∧
      s'.reuses = s.reuses + addrs.length ∧
      (∀ b, b ∉ addrs → s'.cells[b]? = s.cells[b]?) := by
  intro addrs
  induction addrs with
  | nil =>
    intro s fuel head hu _
    cases head with
    | none =>
      cases fuel <;> simp [fbipListMap, denoteSlabList]
    | some _ => cases hu
  | cons a rest ih =>
    intro s fuel head hu hfuel
    cases head with
    | none => cases hu
    | some idx =>
      rcases hu with ⟨rfl, hnotin, c, hget, hrc, hsz, hrest⟩
      cases fuel with
      | zero => simp at hfuel
      | succ f' =>
        have ⟨s1, tok, s2, hdrop, hre, halloc2, hreuse2, _, hget2, hother2⟩ :=
          fbip_drop_then_reuse_conserves_live (tag := c.tag) (val := f c.val)
            (l := c.left) (r := c.right) hget hrc hsz
        have hstep : fbipListMap sz f s (f' + 1) (some idx) =
            fbipListMap sz f s2 f' c.left := by
          simp only [fbipListMap, hget, hdrop, hre]
        have hfrRest :=
          denoteSlabList_frame (s1 := s) (s2 := s2) hrest (by simp at hfuel; omega)
            (fun b hb => hother2 b (fun heq => hnotin (heq ▸ hb)))
        have hih := ih hfrRest.2 (by simp at hfuel; omega)
        have hgetFinal : (fbipListMap sz f s2 f' c.left).cells[idx]? = s2.cells[idx]? :=
          hih.2.2.2 idx hnotin
        rw [hstep]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [denoteSlabList, hget, hgetFinal, hget2, List.map_cons]
          rw [hih.1, hfrRest.1]
        · omega
        · simp only [List.length_cons]; omega
        · intro b hb
          have hne : b ≠ idx := fun heq => hb (heq ▸ List.Mem.head _)
          have hb_rest : b ∉ rest := fun hm => hb (List.Mem.tail _ hm)
          rw [hih.2.2.2 b hb_rest, hother2 b hne]

/-- **FBIP In-Place List Reversal (`fbipListRev`):**
    Tail-recursive pointer-reversing in-place list reversal via `tryDropReuse` +
    `reuseOverwrite` — ZERO heap allocations, O(1) stack space! -/
def fbipListRev (sz : Nat) : Slab → Nat → Option Nat → Option Nat → Slab × Option Nat
  | s, 0, _, acc => (s, acc)
  | s, _, none, acc => (s, acc)
  | s, fuel + 1, some idx, acc =>
    match s.cells[idx]? with
    | none => (s, acc)
    | some c =>
      let next := c.left
      let (s1, tokOpt) := tryDropReuse s idx
      let s2 := match tokOpt with
        | none => s1
        | some tok =>
          match reuseOverwrite s1 tok sz c.tag c.val acc c.right with
          | none => s1
          | some s' => s'
      fbipListRev sz s2 fuel next (some idx)

/-- **Zero-Allocation Proof for `fbipListRev`:** `allocs` never increases! -/
theorem fbipListRev_zero_alloc (sz : Nat) :
    ∀ (s : Slab) (fuel : Nat) (cur acc : Option Nat),
      (fbipListRev sz s fuel cur acc).1.allocs = s.allocs := by
  intro s fuel
  induction fuel generalizing s with
  | zero => intro cur acc; rfl
  | succ k ih =>
    intro cur acc
    cases cur with
    | none => rfl
    | some idx =>
      simp only [fbipListRev]
      cases hget : s.cells[idx]? with
      | none => rfl
      | some c =>
        have hdrop_alloc : (tryDropReuse s idx).1.allocs = s.allocs := by
          unfold tryDropReuse; rw [hget]
          by_cases h1 : (c.rc == 1) = true
          · simp [h1]
          · by_cases h2 : 1 < c.rc
            · simp [h1, h2]
            · simp [h1, h2]
        rw [ih]
        cases htok : (tryDropReuse s idx).2 with
        | none => dsimp only; exact hdrop_alloc
        | some tok =>
          dsimp only
          cases hre : reuseOverwrite (tryDropReuse s idx).1 tok sz c.tag c.val acc c.right with
          | none => dsimp only; exact hdrop_alloc
          | some s' =>
            dsimp only
            have hs' := reuseOverwrite_sound hre
            exact hs'.1.trans hdrop_alloc

/-- **Semantic Equivalence & Zero-Copy Soundness of `fbipListRev`:**
    Reversing a uniquely owned list `cur` onto a disjoint accumulator `acc` yields
    `(denote cur).reverse ++ denote acc` with `0` allocations and `curAddrs.length` reuses! -/
theorem fbipListRev_sound (sz : Nat) :
    ∀ {curAddrs accAddrs : List Nat} {s : Slab} {recFuel denFuel : Nat} {cur acc : Option Nat},
      UniqueListChain s sz cur curAddrs →
      UniqueListChain s sz acc accAddrs →
      (∀ a, a ∈ curAddrs → a ∉ accAddrs) →
      curAddrs.length ≤ recFuel →
      curAddrs.length + accAddrs.length ≤ denFuel →
      let (s', head') := fbipListRev sz s recFuel cur acc
      denoteSlabList s' denFuel head' =
        (denoteSlabList s denFuel cur).reverse ++ denoteSlabList s denFuel acc ∧
      s'.allocs = s.allocs ∧
      s'.reuses = s.reuses + curAddrs.length := by
  intro curAddrs
  induction curAddrs with
  | nil =>
    intro accAddrs s recFuel denFuel cur acc hcur _ _ _ _
    cases cur with
    | none =>
      cases recFuel <;> cases denFuel <;> simp [fbipListRev, denoteSlabList]
    | some _ => cases hcur
  | cons a rest ih =>
    intro accAddrs s recFuel denFuel cur acc hcur hacc hdisj hrec hden
    cases cur with
    | none => cases hcur
    | some idx =>
      rcases hcur with ⟨rfl, hnotin, c, hget, hrc, hsz, hrest⟩
      cases recFuel with
      | zero => simp at hrec
      | succ r' =>
        have ha_not_acc : idx ∉ accAddrs := hdisj idx (List.Mem.head _)
        have ⟨s1, tok, s2, hdrop, hre, halloc2, hreuse2, _, hget2, hother2⟩ :=
          fbip_drop_then_reuse_conserves_live (tag := c.tag) (val := c.val)
            (l := acc) (r := c.right) hget hrc hsz
        have hstep : fbipListRev sz s (r' + 1) (some idx) acc =
            fbipListRev sz s2 r' c.left (some idx) := by
          simp only [fbipListRev, hget, hdrop, hre]
        have hrest_den : rest.length ≤ denFuel := by simp at hden; omega
        have hacc_den : accAddrs.length ≤ denFuel := by simp at hden; omega
        have hfrRest :=
          denoteSlabList_frame (s1 := s) (s2 := s2) hrest hrest_den
            (fun b hb => hother2 b (fun heq => hnotin (heq ▸ hb)))
        have hfrAcc :=
          denoteSlabList_frame (s1 := s) (s2 := s2) hacc hacc_den
            (fun b hb => hother2 b (fun heq => ha_not_acc (heq ▸ hb)))
        have hu_newAcc : UniqueListChain s2 sz (some idx) (idx :: accAddrs) :=
          ⟨rfl, ha_not_acc,
           { cellSize := sz, rc := 1, tag := c.tag, val := c.val, left := acc, right := c.right },
           hget2, rfl, rfl, hfrAcc.2⟩
        have hdisj2 : ∀ b, b ∈ rest → b ∉ (idx :: accAddrs) := by
          intro b hb hmem
          cases hmem with
          | head => exact hnotin hb
          | tail _ hma => exact hdisj b (List.Mem.tail _ hb) hma
        have hih := ih (denFuel := denFuel) hfrRest.2 hu_newAcc hdisj2
          (by simp at hrec; omega) (by simp at hden ⊢; omega)
        rw [hstep]
        cases denFuel with
        | zero => simp at hden
        | succ df' =>
          have hden_cur : denoteSlabList s (df' + 1) (some idx) =
              c.val :: denoteSlabList s df' c.left := by
            simp [denoteSlabList, hget]
          have hrest_eq : denoteSlabList s df' c.left = denoteSlabList s2 (df' + 1) c.left := by
            have h1 := denoteSlabList_fuel_irrel hrest (f1 := df') (f2 := df' + 1)
              (by simp at hden; omega) (by simp at hden; omega)
            rw [h1, ← hfrRest.1]
          have hacc_eq : denoteSlabList s2 df' acc = denoteSlabList s (df' + 1) acc := by
            have h1 := denoteSlabList_fuel_irrel hfrAcc.2 (f1 := df') (f2 := df' + 1)
              (by simp at hden; omega) (by simp at hden; omega)
            rw [h1, hfrAcc.1]
          have hnewAcc_den : denoteSlabList s2 (df' + 1) (some idx) =
              c.val :: denoteSlabList s (df' + 1) acc := by
            simp only [denoteSlabList, hget2, hacc_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [hih.1, hden_cur, hrest_eq, hnewAcc_den]
            simp [List.reverse_cons, List.append_assoc]
          · exact hih.2.1.trans halloc2
          · simp only [List.length_cons]; omega

-- ----------------------------------------------------------------------------
-- 3.2 Unified Zipper + FBIP In-Place Tree Transform & 3-Node Red-Black Balance
-- ----------------------------------------------------------------------------

/-- Denotation of a binary tree stored in a fixed slab. -/
def denoteSlabTree (s : Slab) : Nat → Option Nat → BinTree Int
  | 0, _ => .leaf
  | _, none => .leaf
  | fuel + 1, some idx =>
    match s.cells[idx]? with
    | none => .leaf
    | some c =>
      .node c.val (denoteSlabTree s fuel c.left) (denoteSlabTree s fuel c.right)

/-- Unique acyclic binary tree ownership witness in a fixed slab. -/
inductive UniqueTree (s : Slab) (sz : Nat) : Option Nat → List Nat → Prop where
  | leaf : UniqueTree s sz none []
  | node {a : Nat} {c : SlabCell} {aL aR : List Nat}
      (hget : s.cells[a]? = some c)
      (hrc : c.rc = 1)
      (hsz : c.cellSize = sz)
      (hnotL : a ∉ aL)
      (hnotR : a ∉ aR)
      (hdisj : ∀ x, x ∈ aL → x ∉ aR)
      (huL : UniqueTree s sz c.left aL)
      (huR : UniqueTree s sz c.right aR) :
      UniqueTree s sz (some a) (a :: (aL ++ aR))

theorem denoteSlabTree_frame {s1 s2 : Slab} {sz : Nat} :
    ∀ {root : Option Nat} {addrs : List Nat} {fuel : Nat},
      UniqueTree s1 sz root addrs →
      addrs.length ≤ fuel →
      (∀ a, a ∈ addrs → s2.cells[a]? = s1.cells[a]?) →
      denoteSlabTree s2 fuel root = denoteSlabTree s1 fuel root ∧
      UniqueTree s2 sz root addrs := by
  intro root addrs fuel hu
  induction hu generalizing fuel with
  | leaf =>
    intro _ _
    cases fuel <;> exact ⟨rfl, .leaf⟩
  | @node a c aL aR hget hrc hsz hnotL hnotR hdisj huL huR ihL ihR =>
    intro hfuel hfr
    cases fuel with
    | zero => simp at hfuel
    | succ f' =>
      have hget2 : s2.cells[a]? = some c := by
        rw [hfr a (List.Mem.head _)]; exact hget
      have hfL : aL.length ≤ f' := by simp at hfuel; omega
      have hfR : aR.length ≤ f' := by simp at hfuel; omega
      have hL := ihL hfL (fun b hb => hfr b (List.Mem.tail _ (List.mem_append_left aR hb)))
      have hR := ihR hfR (fun b hb => hfr b (List.Mem.tail _ (List.mem_append_right aL hb)))
      exact ⟨by simp [denoteSlabTree, hget, hget2, hL.1, hR.1],
             .node hget2 hrc hsz hnotL hnotR hdisj hL.2 hR.2⟩

/-- **FBIP In-Place Tree Map & Mirror (`fbipTreeTransform`):**
    Traverses a unique tree in-place, consuming each node via `tryDropReuse` and
    overwriting it via `reuseOverwrite` (optionally swapping children when `swap = true`)
    with **ZERO allocations**! -/
def fbipTreeTransform (sz : Nat) (f : Int → Int) (swap : Bool) :
    Slab → Nat → Option Nat → Slab
  | s, 0, _ => s
  | s, _, none => s
  | s, fuel + 1, some idx =>
    match s.cells[idx]? with
    | none => s
    | some c =>
      let lIdx := c.left
      let rIdx := c.right
      let newL := if swap then rIdx else lIdx
      let newR := if swap then lIdx else rIdx
      let (s1, tokOpt) := tryDropReuse s idx
      let s2 := match tokOpt with
        | none => s1
        | some tok =>
          match reuseOverwrite s1 tok sz c.tag (f c.val) newL newR with
          | none => s1
          | some s' => s'
      let s3 := fbipTreeTransform sz f swap s2 fuel lIdx
      fbipTreeTransform sz f swap s3 fuel rIdx

/-- **Zero-Allocation Proof for `fbipTreeTransform` (`map` and `mirror`):** -/
theorem fbipTreeTransform_zero_alloc (sz : Nat) (f : Int → Int) (swap : Bool) :
    ∀ (s : Slab) (fuel : Nat) (root : Option Nat),
      (fbipTreeTransform sz f swap s fuel root).allocs = s.allocs := by
  intro s fuel
  induction fuel generalizing s with
  | zero => intro root; rfl
  | succ k ih =>
    intro root
    cases root with
    | none => rfl
    | some idx =>
      simp only [fbipTreeTransform]
      cases hget : s.cells[idx]? with
      | none => rfl
      | some c =>
        have hdrop_alloc : (tryDropReuse s idx).1.allocs = s.allocs := by
          unfold tryDropReuse; rw [hget]
          by_cases h1 : (c.rc == 1) = true
          · simp [h1]
          · by_cases h2 : 1 < c.rc
            · simp [h1, h2]
            · simp [h1, h2]
        rw [ih, ih]
        cases htok : (tryDropReuse s idx).2 with
        | none => dsimp only; exact hdrop_alloc
        | some tok =>
          dsimp only
          cases hre : reuseOverwrite (tryDropReuse s idx).1 tok sz c.tag (f c.val)
              (if swap then c.right else c.left) (if swap then c.left else c.right) with
          | none => dsimp only; exact hdrop_alloc
          | some s' =>
            dsimp only
            have hs' := reuseOverwrite_sound hre
            exact hs'.1.trans hdrop_alloc

/-- **End-to-End Semantic Equivalence & Zero-Copy Soundness of `fbipTreeTransform`:**
    - When `swap = false`, computes `BinTree.map f` in-place with `0` allocations and `N` reuses!
    - When `swap = true` and `f = id`, computes `BinTree.mirror` in-place with `0` allocations!
    - Preserves `UniqueTree` over the exact same address set (with children swapped if `swap = true`)! -/
theorem fbipTreeTransform_sound (sz : Nat) (f : Int → Int) (swap : Bool) :
    ∀ (n : Nat) {root : Option Nat} {addrs : List Nat} {s : Slab} {fuel : Nat},
      addrs.length ≤ n →
      UniqueTree s sz root addrs →
      addrs.length ≤ fuel →
      let s' := fbipTreeTransform sz f swap s fuel root
      denoteSlabTree s' fuel root =
        (if swap then (denoteSlabTree s fuel root).map f |>.mirror
         else (denoteSlabTree s fuel root).map f) ∧
      s'.allocs = s.allocs ∧
      s'.reuses = s.reuses + addrs.length ∧
      (∀ b, b ∉ addrs → s'.cells[b]? = s.cells[b]?) ∧
      (∃ addrs', UniqueTree s' sz root addrs' ∧ addrs'.length = addrs.length ∧
        (∀ x, x ∈ addrs' ↔ x ∈ addrs)) := by
  intro n
  induction n with
  | zero =>
    intro root addrs s fuel hlen hu _
    cases hu with
    | leaf =>
      cases fuel <;> cases swap <;>
        exact ⟨rfl, rfl, rfl, fun _ _ => rfl, ⟨[], .leaf, rfl, fun _ => Iff.rfl⟩⟩
    | node _ _ _ _ _ _ _ _ => simp at hlen
  | succ m ih =>
    intro root addrs s fuel hlen hu hfuel
    cases hu with
    | leaf =>
      cases fuel <;> cases swap <;>
        exact ⟨rfl, rfl, rfl, fun _ _ => rfl, ⟨[], .leaf, rfl, fun _ => Iff.rfl⟩⟩
    | @node a c aL aR hget hrc hsz hnotL hnotR hdisj huL huR =>
      cases fuel with
      | zero => simp at hfuel
      | succ f' =>
        let newL := if swap then c.right else c.left
        let newR := if swap then c.left else c.right
        have ⟨s1, tok, s2, hdrop, hre, halloc2, hreuse2, _, hget2, hother2⟩ :=
          fbip_drop_then_reuse_conserves_live (tag := c.tag) (val := f c.val)
            (l := newL) (r := newR) hget hrc hsz
        have hstep : fbipTreeTransform sz f swap s (f' + 1) (some a) =
            fbipTreeTransform sz f swap (fbipTreeTransform sz f swap s2 f' c.left) f' c.right := by
          simp only [fbipTreeTransform, hget, hdrop, hre, newL, newR]
        have hfL : aL.length ≤ f' := by simp at hfuel; omega
        have hfR : aR.length ≤ f' := by simp at hfuel; omega
        have hmL : aL.length ≤ m := by simp at hlen; omega
        have hmR : aR.length ≤ m := by simp at hlen; omega
        have hfrL2 :=
          denoteSlabTree_frame (s1 := s) (s2 := s2) huL hfL
            (fun b hb => hother2 b (fun heq => hnotL (heq ▸ hb)))
        have hfrR2 :=
          denoteSlabTree_frame (s1 := s) (s2 := s2) huR hfR
            (fun b hb => hother2 b (fun heq => hnotR (heq ▸ hb)))
        let s3 := fbipTreeTransform sz f swap s2 f' c.left
        have hihL := ih (root := c.left) (addrs := aL) (s := s2) (fuel := f') hmL hfrL2.2 hfL
        rcases hihL with ⟨hdenL3, halloc3, hreuse3, hfr3, ⟨aL', huL3, hlenL', hmemL'⟩⟩
        have hfrR3 :=
          denoteSlabTree_frame (s1 := s2) (s2 := s3) hfrR2.2 hfR
            (fun b hb => hfr3 b (fun hm => hdisj b hm hb))
        let s4 := fbipTreeTransform sz f swap s3 f' c.right
        have hihR := ih (root := c.right) (addrs := aR) (s := s3) (fuel := f') hmR hfrR3.2 hfR
        rcases hihR with ⟨hdenR4, halloc4, hreuse4, hfr4, ⟨aR', huR4, hlenR', hmemR'⟩⟩
        -- `s4` agrees with `s3` on `aL'` (disjoint from `aR`)!
        have hfrL4 :=
          denoteSlabTree_frame (s1 := s3) (s2 := s4) (fuel := f') huL3 (by omega)
            (fun b hb => hfr4 b (fun hm => hdisj b ((hmemL' b).mp hb) hm))
        have hget4 : s4.cells[a]? =
            some { cellSize := sz, rc := 1, tag := c.tag, val := f c.val, left := newL, right := newR } := by
          rw [hfr4 a hnotR, hfr3 a hnotL, hget2]
        rw [hstep]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s3, s4] at hget4 hfrL4 hdenL3 hdenR4 hfrR3
          cases swap with
          | false =>
            simp only [denoteSlabTree, hget, hget4, newL, newR, Bool.false_eq_true, ↓reduceIte, BinTree.map]
            rw [hfrL4.1, hdenL3, hfrL2.1, hdenR4, hfrR3.1, hfrR2.1]
            simp
          | true =>
            simp only [denoteSlabTree, hget, hget4, newL, newR, ↓reduceIte, BinTree.map, BinTree.mirror]
            rw [hfrL4.1, hdenL3, hfrL2.1, hdenR4, hfrR3.1, hfrR2.1]
            simp
        · exact halloc4.trans (halloc3.trans halloc2)
        · dsimp only [s3, s4] at hreuse3 hreuse4 ⊢
          simp only [List.length_cons, List.length_append]; omega
        · intro b hb
          have hba : b ≠ a := fun heq => hb (heq ▸ List.Mem.head _)
          have hb_app : b ∉ aL ++ aR := fun hm => hb (List.Mem.tail _ hm)
          have hbL : b ∉ aL := fun hm => hb_app (List.mem_append_left aR hm)
          have hbR : b ∉ aR := fun hm => hb_app (List.mem_append_right aL hm)
          rw [hfr4 b hbR, hfr3 b hbL, hother2 b hba]
        · cases swap with
          | false =>
            refine ⟨a :: (aL' ++ aR'), ?_, ?_, ?_⟩
            · exact UniqueTree.node hget4 rfl rfl
                (fun hm => hnotL ((hmemL' a).mp hm))
                (fun hm => hnotR ((hmemR' a).mp hm))
                (fun x hxL hxR => hdisj x ((hmemL' x).mp hxL) ((hmemR' x).mp hxR))
                hfrL4.2 huR4
            · simp only [List.length_cons, List.length_append]; omega
            · intro x
              simp only [List.mem_cons, List.mem_append, hmemL', hmemR']
          | true =>
            refine ⟨a :: (aR' ++ aL'), ?_, ?_, ?_⟩
            · exact UniqueTree.node hget4 rfl rfl
                (fun hm => hnotR ((hmemR' a).mp hm))
                (fun hm => hnotL ((hmemL' a).mp hm))
                (fun x hxR hxL => hdisj x ((hmemL' x).mp hxL) ((hmemR' x).mp hxR))
                huR4 hfrL4.2
            · simp only [List.length_cons, List.length_append]; omega
            · intro x
              simp only [List.mem_cons, List.mem_append, hmemL', hmemR']
              constructor
              · intro h; rcases h with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)
              · intro h; rcases h with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)

/-- Corollary: `fbipTreeMap` computes pure `BinTree.map f` in-place with `0` allocations. -/
theorem fbipTreeMap_sound (sz : Nat) (f : Int → Int) {root : Option Nat} {addrs : List Nat}
    {s : Slab} {fuel : Nat} (hu : UniqueTree s sz root addrs) (hfuel : addrs.length ≤ fuel) :
    denoteSlabTree (fbipTreeTransform sz f false s fuel root) fuel root =
      (denoteSlabTree s fuel root).map f ∧
    (fbipTreeTransform sz f false s fuel root).allocs = s.allocs ∧
    (fbipTreeTransform sz f false s fuel root).reuses = s.reuses + addrs.length := by
  have h := fbipTreeTransform_sound sz f false addrs.length (Nat.le_refl _) hu hfuel
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Helper: `(t.map id) = t`. -/
theorem binTree_map_id {α : Type} (t : BinTree α) : t.map id = t := by
  induction t with
  | leaf => rfl
  | node v l r ihL ihR => simp [BinTree.map, ihL, ihR]

/-- Corollary: `fbipTreeMirror` computes pure `BinTree.mirror` in-place with `0` allocations. -/
theorem fbipTreeMirror_sound (sz : Nat) {root : Option Nat} {addrs : List Nat}
    {s : Slab} {fuel : Nat} (hu : UniqueTree s sz root addrs) (hfuel : addrs.length ≤ fuel) :
    denoteSlabTree (fbipTreeTransform sz id true s fuel root) fuel root =
      (denoteSlabTree s fuel root).mirror ∧
    (fbipTreeTransform sz id true s fuel root).allocs = s.allocs ∧
    (fbipTreeTransform sz id true s fuel root).reuses = s.reuses + addrs.length := by
  have h := fbipTreeTransform_sound sz id true addrs.length (Nat.le_refl _) hu hfuel
  have h1 := h.1
  simp only [↓reduceIte, binTree_map_id] at h1
  exact ⟨h1, h.2.1, h.2.2.1⟩

/-- **FBIP 3-Node Red-Black Balance (Okasaki / Lorenzen–Leijen–Swierstra):**
    Reuses the 3 consumed node addresses `(a, b, c)` in-place (`0` allocations, `+3` reuses)
    to construct `Red(y, Black(x, t1, t2), Black(z, t3, t4))`, preserving exact `inorder`! -/
def fbipRbBalanceNodes (sz : Nat) (s : Slab)
    (a b c : Nat) (x y z : Int) (t1 t2 t3 t4 : Option Nat) : Option (Slab × Nat) :=
  let (s1, tokA) := tryDropReuse s a
  let (s2, tokB) := tryDropReuse s1 b
  let (s3, tokC) := tryDropReuse s2 c
  match tokA, tokB, tokC with
  | some ta, some tb, some tc =>
    match reuseOverwrite s3 ta sz 3 x t1 t2 with      -- Black(x, t1, t2) at `a`
    | none => none
    | some s4 =>
      match reuseOverwrite s4 tb sz 3 z t3 t4 with    -- Black(z, t3, t4) at `b`
      | none => none
      | some s5 =>
        match reuseOverwrite s5 tc sz 2 y (some a) (some b) with  -- Red(y, a, b) at `c`
        | none => none
        | some s6 => some (s6, c)
  | _, _, _ => none

/-- **3-Node Red-Black Balance Zero-Allocation & Exact Structure Theorem:**
    Given 3 distinct uniquely owned cells `(a, b, c)` of size `sz`, `fbipRbBalanceNodes`
    ALWAYS succeeds, performs **0 allocations** and **3 in-place reuses**, preserves all
    other cells `d ∉ {a, b, c}`, and yields the exact balanced tree
    `Node y (Node x T1 T2) (Node z T3 T4)`! -/
theorem fbipRbBalanceNodes_sound {sz a b c : Nat} {s : Slab} {ca cb cc : SlabCell}
    {x y z : Int} {t1 t2 t3 t4 : Option Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hga : s.cells[a]? = some ca) (hrca : ca.rc = 1) (hsza : ca.cellSize = sz)
    (hgb : s.cells[b]? = some cb) (hrcb : cb.rc = 1) (hszb : cb.cellSize = sz)
    (hgc : s.cells[c]? = some cc) (hrcc : cc.rc = 1) (hszc : cc.cellSize = sz) :
    ∃ s', fbipRbBalanceNodes sz s a b c x y z t1 t2 t3 t4 = some (s', c) ∧
      s'.allocs = s.allocs ∧
      s'.reuses = s.reuses + 3 ∧
      s'.cells[a]? = some { cellSize := sz, rc := 1, tag := 3, val := x, left := t1, right := t2 } ∧
      s'.cells[b]? = some { cellSize := sz, rc := 1, tag := 3, val := z, left := t3, right := t4 } ∧
      s'.cells[c]? = some { cellSize := sz, rc := 1, tag := 2, val := y, left := some a, right := some b } ∧
      (∀ d, d ≠ a → d ≠ b → d ≠ c → s'.cells[d]? = s.cells[d]?) := by
  have hlta : a < s.cells.length := getElem?_some_lt hga
  have hltb : b < s.cells.length := getElem?_some_lt hgb
  have hltc : c < s.cells.length := getElem?_some_lt hgc
  let ca0 : SlabCell := { ca with rc := 0 }
  let cb0 : SlabCell := { cb with rc := 0 }
  let cc0 : SlabCell := { cc with rc := 0 }
  let s1 : Slab := { s with cells := listSet s.cells a ca0 }
  let s2 : Slab := { s1 with cells := listSet s1.cells b cb0 }
  let s3 : Slab := { s2 with cells := listSet s2.cells c cc0 }
  have hd1 : tryDropReuse s a = (s1, some { addr := a, tokSize := sz }) := by
    unfold tryDropReuse; rw [hga]; simp [hrca, hsza, s1, ca0]
  have hgb1 : s1.cells[b]? = some cb := by
    change (listSet s.cells a ca0)[b]? = some cb
    rw [listSet_get_ne s.cells a b ca0 (Ne.symm hab)]; exact hgb
  have hd2 : tryDropReuse s1 b = (s2, some { addr := b, tokSize := sz }) := by
    unfold tryDropReuse; rw [hgb1]; simp [hrcb, hszb, s2, cb0]
  have hgc2 : s2.cells[c]? = some cc := by
    change (listSet s1.cells b cb0)[c]? = some cc
    rw [listSet_get_ne s1.cells b c cb0 (Ne.symm hbc)]
    change (listSet s.cells a ca0)[c]? = some cc
    rw [listSet_get_ne s.cells a c ca0 (Ne.symm hac)]; exact hgc
  have hd3 : tryDropReuse s2 c = (s3, some { addr := c, tokSize := sz }) := by
    unfold tryDropReuse; rw [hgc2]; simp [hrcc, hszc, s3, cc0]
  have hlen1 : s1.cells.length = s.cells.length := listSet_length _ _ _
  have hlen2 : s2.cells.length = s.cells.length := by
    change (listSet s1.cells b cb0).length = s.cells.length; rw [listSet_length, hlen1]
  have hlen3 : s3.cells.length = s.cells.length := by
    change (listSet s2.cells c cc0).length = s.cells.length; rw [listSet_length, hlen2]
  have hga3 : s3.cells[a]? = some ca0 := by
    change (listSet s2.cells c cc0)[a]? = some ca0
    rw [listSet_get_ne _ c a cc0 hac]
    change (listSet s1.cells b cb0)[a]? = some ca0
    rw [listSet_get_ne _ b a cb0 hab]
    exact listSet_get_eq s.cells a ca0 hlta
  have hgb3 : s3.cells[b]? = some cb0 := by
    change (listSet s2.cells c cc0)[b]? = some cb0
    rw [listSet_get_ne _ c b cc0 hbc]
    exact listSet_get_eq s1.cells b cb0 (by omega)
  have hgc3 : s3.cells[c]? = some cc0 :=
    listSet_get_eq s2.cells c cc0 (by omega)
  let na : SlabCell := { cellSize := sz, rc := 1, tag := 3, val := x, left := t1, right := t2 }
  let nb : SlabCell := { cellSize := sz, rc := 1, tag := 3, val := z, left := t3, right := t4 }
  let nc : SlabCell := { cellSize := sz, rc := 1, tag := 2, val := y, left := some a, right := some b }
  let s4 : Slab := { cells := listSet s3.cells a na, allocs := s3.allocs, reuses := s3.reuses + 1 }
  let s5 : Slab := { cells := listSet s4.cells b nb, allocs := s4.allocs, reuses := s4.reuses + 1 }
  let s6 : Slab := { cells := listSet s5.cells c nc, allocs := s5.allocs, reuses := s5.reuses + 1 }
  have hr4 : reuseOverwrite s3 { addr := a, tokSize := sz } sz 3 x t1 t2 = some s4 := by
    unfold reuseOverwrite; simp [hga3, ca0, hsza, s4, na]
  have hgb4 : s4.cells[b]? = some cb0 := by
    change (listSet s3.cells a na)[b]? = some cb0
    rw [listSet_get_ne _ a b na (Ne.symm hab)]; exact hgb3
  have hr5 : reuseOverwrite s4 { addr := b, tokSize := sz } sz 3 z t3 t4 = some s5 := by
    unfold reuseOverwrite; simp [hgb4, cb0, hszb, s5, nb]
  have hgc5 : s5.cells[c]? = some cc0 := by
    change (listSet s4.cells b nb)[c]? = some cc0
    rw [listSet_get_ne _ b c nb (Ne.symm hbc)]
    change (listSet s3.cells a na)[c]? = some cc0
    rw [listSet_get_ne _ a c na (Ne.symm hac)]; exact hgc3
  have hr6 : reuseOverwrite s5 { addr := c, tokSize := sz } sz 2 y (some a) (some b) = some s6 := by
    unfold reuseOverwrite; simp [hgc5, cc0, hszc, s6, nc]
  have hlen4 : s4.cells.length = s.cells.length := by
    change (listSet s3.cells a na).length = s.cells.length; rw [listSet_length, hlen3]
  have hlen5 : s5.cells.length = s.cells.length := by
    change (listSet s4.cells b nb).length = s.cells.length; rw [listSet_length, hlen4]
  refine ⟨s6, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fbipRbBalanceNodes
    rw [hd1]; dsimp only
    rw [hd2]; dsimp only
    rw [hd3]; dsimp only
    rw [hr4]; dsimp only
    rw [hr5]; dsimp only
    rw [hr6]
  · change s.reuses + 1 + 1 + 1 = s.reuses + 3; omega
  · change (listSet s5.cells c nc)[a]? = some na
    rw [listSet_get_ne _ c a nc hac]
    change (listSet s4.cells b nb)[a]? = some na
    rw [listSet_get_ne _ b a nb hab]
    exact listSet_get_eq s3.cells a na (by omega)
  · change (listSet s5.cells c nc)[b]? = some nb
    rw [listSet_get_ne _ c b nc hbc]
    exact listSet_get_eq s4.cells b nb (by omega)
  · exact listSet_get_eq s5.cells c nc (by omega)
  · intro d hda hdb hdc
    change (listSet s5.cells c nc)[d]? = s.cells[d]?
    rw [listSet_get_ne _ c d nc hdc]
    change (listSet s4.cells b nb)[d]? = s.cells[d]?
    rw [listSet_get_ne _ b d nb hdb]
    change (listSet s3.cells a na)[d]? = s.cells[d]?
    rw [listSet_get_ne _ a d na hda]
    change (listSet s2.cells c cc0)[d]? = s.cells[d]?
    rw [listSet_get_ne _ c d cc0 hdc]
    change (listSet s1.cells b cb0)[d]? = s.cells[d]?
    rw [listSet_get_ne _ b d cb0 hdb]
    exact listSet_get_ne s.cells a d ca0 hda

/-- **3-Node Red-Black Balance Anti-Aliasing Rejection:**
    If any of the 3 target cells (`a`, `b`, or `c`) is shared (`rc ≥ 2`),
    `fbipRbBalanceNodes` atomically returns `none` (zero alias corruption!). -/
theorem fbipRbBalanceNodes_rejects_shared {sz a b c : Nat} {s : Slab}
    {x y z : Int} {t1 t2 t3 t4 : Option Nat}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hshared : (∃ ca, s.cells[a]? = some ca ∧ 2 ≤ ca.rc) ∨
               (∃ cb, s.cells[b]? = some cb ∧ 2 ≤ cb.rc) ∨
               (∃ cc, s.cells[c]? = some cc ∧ 2 ≤ cc.rc)) :
    fbipRbBalanceNodes sz s a b c x y z t1 t2 t3 t4 = none := by
  have hcell_preserved : ∀ (st : Slab) (i j : Nat), j ≠ i →
      (tryDropReuse st i).1.cells[j]? = st.cells[j]? := by
    intro st i j hne
    unfold tryDropReuse
    cases hget : st.cells[i]? with
    | none => rfl
    | some ci =>
      by_cases h1 : (ci.rc == 1) = true
      · simp only [h1, ↓reduceIte]
        exact listSet_get_ne st.cells i j _ hne
      · by_cases h2 : 1 < ci.rc
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
          exact listSet_get_ne st.cells i j _ hne
        · simp [h1, h2]
  unfold fbipRbBalanceNodes
  rcases hshared with ⟨ca, hga, hrca⟩ | ⟨cb, hgb, hrcb⟩ | ⟨cc, hgc, hrcc⟩
  · have hnone : (tryDropReuse s a).2 = none := tryDropReuse_rejects_shared hga hrca
    simp [hnone]
  · have hgb1 : (tryDropReuse s a).1.cells[b]? = some cb := by
      rw [hcell_preserved s a b (Ne.symm hab)]; exact hgb
    have hnone : (tryDropReuse (tryDropReuse s a).1 b).2 = none :=
      tryDropReuse_rejects_shared hgb1 hrcb
    cases (tryDropReuse s a).2 <;> simp [hnone]
  · have hgc1 : (tryDropReuse s a).1.cells[c]? = some cc := by
      rw [hcell_preserved s a c (Ne.symm hac)]; exact hgc
    have hgc2 : (tryDropReuse (tryDropReuse s a).1 b).1.cells[c]? = some cc := by
      rw [hcell_preserved _ b c (Ne.symm hbc)]; exact hgc1
    have hnone : (tryDropReuse (tryDropReuse (tryDropReuse s a).1 b).1 c).2 = none :=
      tryDropReuse_rejects_shared hgc2 hrcc
    cases (tryDropReuse s a).2 <;> cases (tryDropReuse (tryDropReuse s a).1 b).2 <;> simp [hnone]

/-- **3-Node Red-Black Balance Size-Mismatch Rejection:**
    If cell `a` has `cellSize ≠ sz`, `fbipRbBalanceNodes` rejects the rewrite and
    returns `none` (zero out-of-bounds constructor overwrite!). -/
theorem fbipRbBalanceNodes_rejects_size_mismatch {sz a b c : Nat} {s : Slab} {ca : SlabCell}
    {x y z : Int} {t1 t2 t3 t4 : Option Nat}
    (hga : s.cells[a]? = some ca) (hne : ca.cellSize ≠ sz) :
    fbipRbBalanceNodes sz s a b c x y z t1 t2 t3 t4 = none := by
  unfold fbipRbBalanceNodes
  cases hta : (tryDropReuse s a).2 with
  | none => simp [hta]
  | some ta =>
    have hsz : ta.tokSize = ca.cellSize := by
      unfold tryDropReuse at hta
      rw [hga] at hta
      by_cases h1 : (ca.rc == 1) = true
      · simp [h1] at hta; subst hta; rfl
      · by_cases h2 : 1 < ca.rc
        · simp [h1, h2] at hta
        · simp [h1, h2] at hta
    have hre : ∀ st, reuseOverwrite st ta sz 3 x t1 t2 = none := fun st =>
      reuseOverwrite_rejects_size_mismatch st ta sz 3 x t1 t2 (hsz ▸ hne)
    cases htb : (tryDropReuse (tryDropReuse s a).1 b).2 with
    | none => simp [hta, htb]
    | some _ =>
      cases htc : (tryDropReuse (tryDropReuse (tryDropReuse s a).1 b).1 c).2 with
      | none => simp [hta, htb, htc]
      | some _ => simp [hta, htb, htc, hre]

-- ============================================================================
-- SECTION 4: Brique 1 + Brique 2 + Brique 3 Fixed-Stack OOM-Freedom Bridge
--            & Certified Concrete Witnesses
-- ============================================================================

/-- Static fixed-stack byte budget combining all three Brique 3 structures:
    - PMA slice: `pmaSize L H * elemBytes` bytes (contiguous in Brique 1 region),
    - Zipper trail: `treeHeight * crumbBytes` bytes (bounded by Brique 2 Sized Type),
    - FBIP slab: `slabCap * cellBytes` bytes (zero dynamic growth under FBIP reuse). -/
def brique3FixedStackBytes (L H elemBytes treeHeight crumbBytes slabCap cellBytes : Nat) : Nat :=
  pmaSize L H * elemBytes + treeHeight * crumbBytes + slabCap * cellBytes

/-- **End-to-End Brique 1 + Brique 2 + Brique 3 OOM-Freedom Theorem:**
    Once the caller pre-reserves `cap ≥ brique3FixedStackBytes ...` inside a Brique 1
    LIFO region frame (certified statically by Brique 2), ANY combination of:
    - PMA mutations with `count ≤ 3/4 * M`,
    - Zipper navigations of depth `depth ≤ treeHeight`, and
    - FBIP unique rewrites (`extraAllocs = 0`),
    consumes `actualBytes ≤ cap` — mathematically eliminating `EvalRes.oom` and all
    dynamic heap allocation! -/
theorem brique3_fixed_stack_oom_free
    {L H elemBytes treeHeight crumbBytes slabCap cellBytes cap : Nat}
    {pmaSlots depth liveCells extraAllocs : Nat}
    (hcap : brique3FixedStackBytes L H elemBytes treeHeight crumbBytes slabCap cellBytes ≤ cap)
    (hpma : pmaSlots ≤ pmaSize L H)
    (hzip : depth ≤ treeHeight)
    (hfbip_live : liveCells ≤ slabCap)
    (hfbip_zero : extraAllocs = 0) :
    pmaSlots * elemBytes + depth * crumbBytes + (liveCells + extraAllocs) * cellBytes ≤ cap := by
  unfold brique3FixedStackBytes at hcap
  subst hfbip_zero
  have h1 : pmaSlots * elemBytes ≤ pmaSize L H * elemBytes := Nat.mul_le_mul_right elemBytes hpma
  have h2 : depth * crumbBytes ≤ treeHeight * crumbBytes := Nat.mul_le_mul_right crumbBytes hzip
  have h3 : (liveCells + 0) * cellBytes ≤ slabCap * cellBytes := by
    rw [Nat.add_zero]; exact Nat.mul_le_mul_right cellBytes hfbip_live
  omega

/-- Concrete certified witness #1: Fixed-stack PMA `H = 4, L = 16, M = 256` slots
    (16 leaves of 16 slots = 2048 B at 8 B/elem):
    - `L = 16 ≥ 4 * 4 = 16`,
    - Capacity band `[128, 192]` elements (50%–75% stack utilization!),
    - Amortized bound `L + 16 * H² = 16 + 256 = 272` slot ops/op. -/
theorem witness_pma_H4_L16_certified :
    pmaSize 16 4 = 256 ∧
    4 * 4 ≤ 16 ∧
    PmaInBounds 4 16 4 128 ∧
    PmaInBounds 4 16 4 192 ∧
    16 + 16 * 4 * 4 = 272 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide⟩
  · unfold PmaInBounds pmaLowerNum pmaUpperNum pmaSize; decide
  · unfold PmaInBounds pmaLowerNum pmaUpperNum pmaSize; decide

/-- Concrete certified witness #2: Fixed-stack PMA `H = 6, L = 32, M = 2048` slots
    (64 leaves of 32 slots = 16 KiB at 8 B/elem):
    - `L = 32 ≥ 4 * 6 = 24`,
    - Capacity band `[1024, 1536]` elements,
    - Amortized bound `L + 16 * H² = 32 + 576 = 608` slot ops/op (vs `2048` naive!). -/
theorem witness_pma_H6_L32_certified :
    pmaSize 32 6 = 2048 ∧
    4 * 6 ≤ 32 ∧
    PmaInBounds 6 32 6 1024 ∧
    PmaInBounds 6 32 6 1536 ∧
    32 + 16 * 6 * 6 = 608 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide⟩
  · unfold PmaInBounds pmaLowerNum pmaUpperNum pmaSize; decide
  · unfold PmaInBounds pmaLowerNum pmaUpperNum pmaSize; decide

/-- Concrete certified witness #3: Balanced tree `N = 511, H = 9` (from Brique 1 & 2)
    with flat index zipper (`8 B/crumb`) + FBIP slab (`24 B/node`) + PMA `H = 4, L = 16`:
    total static stack reservation = `2048 + 72 + 12264 = 14384 B` (< 15 KiB!). -/
theorem witness_brique123_combined_budget :
    brique3FixedStackBytes 16 4 8 9 8 511 24 = 14384 := by
  unfold brique3FixedStackBytes pmaSize
  decide

-- ============================================================================
-- SECTION 5: Exhaustive `#print axioms` Audit (Standard Axioms Only, 0 sorry)
-- ============================================================================

#print axioms pmaSize_zero
#print axioms pmaSize_succ
#print axioms pmaSize_ge_leaf
#print axioms pmaSize_pos
#print axioms pmaUpperNum_step
#print axioms pmaLowerNum_step
#print axioms pmaThresholds_strict_gap
#print axioms pmaUpperNum_anti
#print axioms pmaUpperNum_strict_anti
#print axioms pmaLowerNum_strict_mono
#print axioms pmaInBounds_le_size
#print axioms nat_div_lt_iff
#print axioms bresenhamPos_strict_mono
#print axioms bresenhamPos_lt_width_of_pos
#print axioms lt_ceilDiv_iff
#print axioms bresenham_lt_block_iff
#print axioms bresenham_dyadic_block_bounds
#print axioms bresenham_dyadic_scaled_bounds
#print axioms compactSlice_replicate_none
#print axioms spreadScan_length
#print axioms spreadEven_length
#print axioms spreadScan_compact_eq
#print axioms spreadEven_compact_eq
#print axioms spreadEven_preserves_sorted
#print axioms rebuildDTree_count
#print axioms rebuildDTree_half_bounds
#print axioms rebuildDTree_pot_zero
#print axioms rebuildDTree_allInBounds
#print axioms violating_child_pays_rebalance
#print axioms mutateLeaf_count_step
#print axioms nodePot_step_le
#print axioms treePot_mutateLeaf_le
#print axioms setSub_preserves_count
#print axioms treePot_setSub_exact
#print axioms rebalance_sub_amortized_nonpositive
#print axioms pma_op_amortized_bound
#print axioms pma_seq_total_work_bound
#print axioms pma_seq_from_balanced_bound
#print axioms deamortized_completes_before_deadline
#print axioms deamortized_pma_rate_bound
#print axioms tyExpr_evalSize_subst
#print axioms tyExpr_deriv_chain_rule
#print axioms deriv_binTreeFunctor_exact
#print axioms zipper_stack_bytes_bound
#print axioms zipper_toTree_ofTree
#print axioms zipper_goLeft_goUp
#print axioms zipper_goRight_goUp
#print axioms zipper_toTree_goLeft
#print axioms zipper_toTree_goRight
#print axioms zipper_toTree_goUp
#print axioms plugTrail_size
#print axioms zipper_replaceFocus_size
#print axioms binTree_rotLeft_inorder
#print axioms binTree_rotRight_inorder
#print axioms plugTrail_inorder_congr
#print axioms zipper_rotateLeft_inorder
#print axioms zipper_rotateRight_inorder
#print axioms plugTrail_height_ge
#print axioms zipper_depth_le_height
#print axioms flatGoLeft_flatGoUp
#print axioms flatGoRight_flatGoUp
#print axioms denoteFlat_fuel_irrel
#print axioms denoteFlatTrail_fuel_irrel
#print axioms flatGoLeft_simulates_zipper
#print axioms flatGoRight_simulates_zipper
#print axioms flatGoUp_simulates_zipper
#print axioms listSet_length
#print axioms listSet_get_eq
#print axioms listSet_get_ne
#print axioms liveCount_listSet_eq
#print axioms qtt_one_tryDropReuse_succeeds
#print axioms tryDropReuse_rejects_shared
#print axioms tryDropReuse_rejects_free
#print axioms reuseOverwrite_rejects_size_mismatch
#print axioms reuseOverwrite_rejects_double_use
#print axioms reuseOverwrite_sound
#print axioms fbip_drop_then_reuse_conserves_live
#print axioms denoteSlabList_frame
#print axioms denoteSlabList_fuel_irrel
#print axioms fbipListMap_zero_alloc
#print axioms fbipListMap_sound
#print axioms fbipListRev_zero_alloc
#print axioms fbipListRev_sound
#print axioms denoteSlabTree_frame
#print axioms fbipTreeTransform_zero_alloc
#print axioms fbipTreeTransform_sound
#print axioms fbipTreeMap_sound
#print axioms binTree_map_id
#print axioms fbipTreeMirror_sound
#print axioms fbipRbBalanceNodes_sound
#print axioms fbipRbBalanceNodes_rejects_shared
#print axioms fbipRbBalanceNodes_rejects_size_mismatch
#print axioms brique3_fixed_stack_oom_free
#print axioms witness_pma_H4_L16_certified
#print axioms witness_pma_H6_L32_certified
#print axioms witness_brique123_combined_budget

end ZcvidInplaceMutation

