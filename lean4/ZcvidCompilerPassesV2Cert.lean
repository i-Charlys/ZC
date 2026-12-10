/-!
# ZC Compiler Optimization Passes V2 & Atomic Slot Protocol Certificate (`ZcvidCompilerPassesV2Cert.lean`)

Pure Lean 4.36.0 Core formalization (0 imports, zero Mathlib, `-DwarningAsError=true`,
zero `sorry`/`sorryAx`, zero `native_decide`, 100% `#print axioms` audit on every theorem
strictly within `{propext, Classical.choice, Quot.sound}`).

Informed by proof architectures indexed in `/home/kylian/workspace/zcmath/math_rag/math_rag.db`:
- `safejit` (`Arith`, `ArrElem`, `IntOps`): bit-exact 64-bit modular arithmetic and array
  index bounds preservation.
- `compcert4lean` (`SelectDivproof`, `ConstpropOpproof`): semantic preservation of
  signed-to-unsigned strength reduction under explicit nonnegativity side conditions.
- `iris_lean` (`Excl`, `DFrac`, `ExclAuth`): exclusive-vs-fractional-shared ownership
  invariants for reader-writer state transitions.

## Honest Abstraction-Scope Boundary
This module certifies the **mathematical semantics** of four ZC Wave 7 / Wave 8 compiler
optimization passes and runtime concurrency protocols:
1. **4-Way Pairwise Modulo-$2^{64}$ Multiply-Accumulate Unrolling**
   (models `zclang/codegen_c11.py::_try_emit_pairwise_i64_reduction`): proves bit-exact
   equivalence over `UInt64` (and `Int` mod $2^{64}$) for ALL lengths $n \in \mathbb{N}$
   including arbitrary tail $n \bmod 4 \in \{0, 1, 2, 3\}$, for both `+` and `-` reductions
   and dot products.
2. **Monotone Sub-Induction Variable Farkas BCE**
   (models `zclang/codegen_c11.py::_analyze_sub_induction_var` for Lomuto partition / stream
   compaction): proves inductive bounds $v_{\text{init}} \le v_k \le v_{\text{init}} + \text{max\_inc} \cdot k$,
   in-bounds array indexing (with and without intra-iteration `slack`), post-loop slice-length
   bounds, and negative counterexamples proving fail-closed rejection of negative or
   super-linear jumps is strictly necessary.
3. **Nonnegative Signed Power-of-2 Division & Modulo Strength Reduction**
   (models Wave 8 strength reduction of signed `/` and `%` by $2^k$ under `x >= 0`): proves
   for ALL $x \in \mathbb{Z}, k \in \mathbb{N}$ with $x \ge 0$ that `Int.tdiv x (2^k) = Int.ediv x (2^k) = (x.toNat >>> k)`
   and `Int.tmod x (2^k) = Int.emod x (2^k) = (x.toNat &&& (2^k - 1))`, plus concrete (`x = -3, k = 1`)
   and general odd-negative counterexamples proving the $x \ge 0$ guard is strictly necessary.
4. **`ZC_SLOT_EXCL_BIT` Atomic Reader-Writer State Machine**
   (models `csrc/zclang_std_shim_inline.h`, Audit Round 2): models the 32-bit state word
   `(READY_BIT = 0x80000000, EXCL_BIT = 0x40000000, refcount : 30-bit)` with ghost reader/writer
   token accounting across arbitrary `Step*` traces; proves mutual exclusion
   (`¬(excl = true ∧ refcount > 0)`), no `READY` resurrection under `unlock_excl` (including a
   counterexample showing why naive `store(READY_BIT)` fails), refcount non-underflow, and exact
   bit-level 32-bit `UInt32` word refinement for every atomic operation.

**Outside this Lean proof boundary** (verified separately by ZC's Python/C11 test suites and
sanitizers): Python AST parsing, typechecking, C11 pretty-printing in `zclang/codegen_c11.py`,
the downstream C compiler (GCC/Clang/MSVC/CompCert), and weak-memory-model hardware ordering of
C11 `memory_order_acquire`/`memory_order_release` fences (Section 4 verifies the interleaving
atomic transition system and 32-bit word encoding, not full C11 relaxed-memory axiomatics).
-/

namespace ZcvidCompilerPassesV2Cert

/-! ============================================================================
## Section 1: 4-Way Pairwise Modulo-2^64 Multiply-Accumulate Unrolling
============================================================================ -/

section PairwiseU64Unrolling

/-- Sequential modulo-2^64 addition reduction over `n` iterations starting at `init`. -/
def seqAddAcc (init : UInt64) (f : Nat → UInt64) : Nat → UInt64
  | 0 => init
  | n + 1 => seqAddAcc init f n + f n

/-- Sequential modulo-2^64 subtraction reduction over `n` iterations starting at `init`. -/
def seqSubAcc (init : UInt64) (f : Nat → UInt64) : Nat → UInt64
  | 0 => init
  | n + 1 => seqSubAcc init f n - f n

/-- Two independent modulo-2^64 pairwise lanes `(ra0, ra1)` executing `q` blocks of 4 elements:
    `ra0 += (t0 + t1); ra1 += (t2 + t3)`. -/
def pairwise4Lanes (f : Nat → UInt64) : Nat → UInt64 × UInt64
  | 0 => (0, 0)
  | q + 1 =>
    let lanes := pairwise4Lanes f q
    let base := 4 * q
    (lanes.1 + (f base + f (base + 1)), lanes.2 + (f (base + 2) + f (base + 3)))

/-- Scalar remainder addition loop for `r` tail elements starting at `start`. -/
def tailAddAcc (acc : UInt64) (f : Nat → UInt64) (start : Nat) : Nat → UInt64
  | 0 => acc
  | r + 1 => tailAddAcc acc f start r + f (start + r)

/-- Scalar remainder subtraction loop for `r` tail elements starting at `start`. -/
def tailSubAcc (acc : UInt64) (f : Nat → UInt64) (start : Nat) : Nat → UInt64
  | 0 => acc
  | r + 1 => tailSubAcc acc f start r - f (start + r)

/-- 4-way pairwise unrolled addition reduction with arbitrary `n % 4` tail. -/
def pairwise4AddAcc (init : UInt64) (f : Nat → UInt64) (n : Nat) : UInt64 :=
  let lanes := pairwise4Lanes f (n / 4)
  tailAddAcc (init + (lanes.1 + lanes.2)) f (4 * (n / 4)) (n % 4)

/-- 4-way pairwise unrolled subtraction reduction with arbitrary `n % 4` tail. -/
def pairwise4SubAcc (init : UInt64) (f : Nat → UInt64) (n : Nat) : UInt64 :=
  let lanes := pairwise4Lanes f (n / 4)
  tailSubAcc (init - (lanes.1 + lanes.2)) f (4 * (n / 4)) (n % 4)

/-- Sequential modulo-2^64 dot product `init + ∑_{i<n} a(i) * b(i)`. -/
def seqDot (init : UInt64) (a b : Nat → UInt64) (n : Nat) : UInt64 :=
  seqAddAcc init (fun i => a i * b i) n

/-- 4-way pairwise modulo-2^64 dot product matching `_try_emit_pairwise_i64_reduction`. -/
def pairwise4Dot (init : UInt64) (a b : Nat → UInt64) (n : Nat) : UInt64 :=
  pairwise4AddAcc init (fun i => a i * b i) n

theorem u64_add_assoc (x y z : UInt64) : (x + y) + z = x + (y + z) := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_add, BitVec.add_assoc]

theorem u64_sub_add_eq_sub_sub (x y z : UInt64) : x - (y + z) = (x - y) - z := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.sub_eq_add_neg,
    BitVec.neg_add, BitVec.add_assoc]

/-- Pairwise 2-lane rearrangement identity in modulo-2^64 arithmetic:
    `(ra0 + (t0 + t1)) + (ra1 + (t2 + t3)) = ((((ra0 + ra1) + t0) + t1) + t2) + t3`. -/
theorem u64_pairwise4_reassoc (ra0 ra1 t0 t1 t2 t3 : UInt64) :
    (ra0 + (t0 + t1)) + (ra1 + (t2 + t3)) = ((((ra0 + ra1) + t0) + t1) + t2) + t3 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_add]
  bv_omega

/-- Sum of the two pairwise lanes over `q` blocks equals the sequential sum over `4 * q` elements. -/
theorem pairwise4Lanes_sum (f : Nat → UInt64) :
    ∀ q : Nat, (pairwise4Lanes f q).1 + (pairwise4Lanes f q).2 = seqAddAcc 0 f (4 * q)
  | 0 => by
    simp [pairwise4Lanes, seqAddAcc]
  | q + 1 => by
    have ih := pairwise4Lanes_sum f q
    have h4 : 4 * (q + 1) = ((((4 * q) + 1) + 1) + 1) + 1 := by omega
    have h2 : 4 * q + 2 = (4 * q + 1) + 1 := by omega
    have h3 : 4 * q + 3 = ((4 * q + 1) + 1) + 1 := by omega
    rw [h4]
    simp only [pairwise4Lanes, seqAddAcc]
    rw [u64_pairwise4_reassoc, ih, h2, h3]

/-- Shifting the initial accumulator factors cleanly out of `seqAddAcc`. -/
theorem seqAddAcc_shift (init : UInt64) (f : Nat → UInt64) :
    ∀ n : Nat, seqAddAcc init f n = init + seqAddAcc 0 f n
  | 0 => by simp [seqAddAcc]
  | n + 1 => by
    simp only [seqAddAcc]
    rw [seqAddAcc_shift init f n, u64_add_assoc]

/-- Shifting the initial accumulator factors cleanly out of `seqSubAcc`. -/
theorem seqSubAcc_shift (init : UInt64) (f : Nat → UInt64) :
    ∀ n : Nat, seqSubAcc init f n = init - seqAddAcc 0 f n
  | 0 => by simp [seqSubAcc, seqAddAcc]
  | n + 1 => by
    simp only [seqSubAcc, seqAddAcc]
    rw [seqSubAcc_shift init f n, u64_sub_add_eq_sub_sub]

/-- Appending the scalar tail loop continues `seqAddAcc` from `m` to `m + r`. -/
theorem tailAddAcc_eq_seqAddAcc (init : UInt64) (f : Nat → UInt64) (m : Nat) :
    ∀ r : Nat, tailAddAcc (seqAddAcc init f m) f m r = seqAddAcc init f (m + r)
  | 0 => by simp [tailAddAcc]
  | r + 1 => by
    have hmr : m + (r + 1) = (m + r) + 1 := by omega
    rw [hmr]
    simp only [tailAddAcc, seqAddAcc]
    rw [tailAddAcc_eq_seqAddAcc init f m r]

/-- Appending the scalar tail loop continues `seqSubAcc` from `m` to `m + r`. -/
theorem tailSubAcc_eq_seqSubAcc (init : UInt64) (f : Nat → UInt64) (m : Nat) :
    ∀ r : Nat, tailSubAcc (seqSubAcc init f m) f m r = seqSubAcc init f (m + r)
  | 0 => by simp [tailSubAcc]
  | r + 1 => by
    have hmr : m + (r + 1) = (m + r) + 1 := by omega
    rw [hmr]
    simp only [tailSubAcc, seqSubAcc]
    rw [tailSubAcc_eq_seqSubAcc init f m r]

/-- Main 4-way pairwise addition unrolling equivalence for ALL lengths `n : Nat`
    (covering all tail residues `n % 4 ∈ {0, 1, 2, 3}`). -/
theorem pairwise4_add_eq_seq_add (init : UInt64) (f : Nat → UInt64) (n : Nat) :
    pairwise4AddAcc init f n = seqAddAcc init f n := by
  simp only [pairwise4AddAcc]
  have hlanes := pairwise4Lanes_sum f (n / 4)
  have hshift := seqAddAcc_shift init f (4 * (n / 4))
  have htail := tailAddAcc_eq_seqAddAcc init f (4 * (n / 4)) (n % 4)
  have hdiv : 4 * (n / 4) + n % 4 = n := by omega
  rw [hlanes, ← hshift, htail, hdiv]

/-- Main 4-way pairwise dot-product unrolling equivalence over `UInt64` for ALL `n : Nat`. -/
theorem pairwise4_dot_eq_seq_dot (init : UInt64) (a b : Nat → UInt64) (n : Nat) :
    pairwise4Dot init a b n = seqDot init a b n :=
  pairwise4_add_eq_seq_add init (fun i => a i * b i) n

/-- Main 4-way pairwise subtraction unrolling equivalence (`acc -= rhs`) for ALL `n : Nat`. -/
theorem pairwise4_sub_eq_seq_sub (init : UInt64) (f : Nat → UInt64) (n : Nat) :
    pairwise4SubAcc init f n = seqSubAcc init f n := by
  simp only [pairwise4SubAcc]
  have hlanes := pairwise4Lanes_sum f (n / 4)
  have hshift := seqSubAcc_shift init f (4 * (n / 4))
  have htail := tailSubAcc_eq_seqSubAcc init f (4 * (n / 4)) (n % 4)
  have hdiv : 4 * (n / 4) + n % 4 = n := by omega
  rw [hlanes, ← hshift, htail, hdiv]

/-- Explicit bit-alignment theorem for `rn & ~UINT64_C(3)` used in `_try_emit_pairwise_i64_reduction`:
    clearing the low 2 bits yields exact multiple-of-4 count `4 * (n / 4)`. -/
theorem u64_align4_mask_eq (rn : UInt64) :
    (rn &&& (~~~(3 : UInt64))).toNat = 4 * (rn.toNat / 4) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hmask : (~~~(3 : UInt64)).toNat = 2 ^ 64 - 4 := by decide
  rw [UInt64.toNat_and, hmask, Nat.testBit_and]
  have hrn_lt : rn.toNat < 2 ^ 64 := rn.toBitVec.isLt
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : (4 * (rn.toNat / 4)).testBit 0 = false := by
      rw [Nat.testBit_zero]
      exact decide_eq_false (by omega)
    have hm0 : (2 ^ 64 - 4).testBit 0 = false := by decide
    rw [hm0, h0, Bool.and_false]
  · by_cases hi1 : i = 1
    · subst hi1
      have h1 : (4 * (rn.toNat / 4)).testBit 1 = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hd : (4 * (rn.toNat / 4)) / 2 ^ 1 = 2 * (rn.toNat / 4) := by omega
        rw [hd, Nat.and_comm, Nat.and_one_is_mod]
        have hm : (2 * (rn.toNat / 4)) % 2 = 0 := by omega
        rw [hm]; rfl
      have hm1 : (2 ^ 64 - 4).testBit 1 = false := by decide
      rw [hm1, h1, Bool.and_false]
    · by_cases hi64 : i < 64
      · have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
          have hi : i = 2 + (i - 2) := by omega
          have h1 : 2 ^ i = 2 ^ (2 + (i - 2)) := congrArg (2 ^ ·) hi
          rw [h1, Nat.pow_add]
        have hm_true : (2 ^ 64 - 4).testBit i = true := by
          have hsub : 2 ^ 64 - 4 = 4 * (2 ^ 62 - 1) := by decide
          rw [hsub]
          have hdiv : (4 * (2 ^ 62 - 1)) / 2 ^ i = (2 ^ 62 - 1) / 2 ^ (i - 2) := by
            rw [hpow, Nat.mul_div_mul_left _ _ (by omega)]
          have hlt62 : i - 2 < 62 := by omega
          have hones : (2 ^ 62 - 1).testBit (i - 2) = true := by
            rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt62
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at hones ⊢
          rw [hdiv]
          exact hones
        rw [hm_true, Bool.and_true]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow]
        rw [Nat.mul_div_mul_left _ _ (by omega), Nat.div_div_eq_div_mul]
      · have hge : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hl : rn.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrn_lt hge)
        have h4lt : 4 * (rn.toNat / 4) < 2 ^ i := by omega
        have hr : (4 * (rn.toNat / 4)).testBit i = false := Nat.testBit_lt_two_pow h4lt
        rw [hl, hr, Bool.false_and]

/-- Signed `Int` mod `2^64` pairwise 4-term grouping matches sequential accumulation mod `2^64`
    (justifying zero-UB lowering of `i64` reductions via `uint64_t`). -/
theorem int_mod_2_64_pairwise4_step (acc t0 t1 t2 t3 : Int) :
    (acc + (((t0 + t1) % (2 ^ 64 : Int) + (t2 + t3) % (2 ^ 64 : Int)) % (2 ^ 64 : Int))) %
        (2 ^ 64 : Int) =
    (((((acc + t0) % (2 ^ 64 : Int) + t1) % (2 ^ 64 : Int) + t2) % (2 ^ 64 : Int) + t3) %
        (2 ^ 64 : Int)) := by
  omega

end PairwiseU64Unrolling

/-! ============================================================================
## Section 2: Monotone Sub-Induction Variable Farkas BCE
============================================================================ -/

section SubInductionFarkasBCE

/-- Value of a sub-induction variable `v` after `k` loop iterations with per-iteration
    increment sequence `δ : Nat → Int`, starting from `v_init`. -/
def subIvVal (v_init : Int) (δ : Nat → Int) : Nat → Int
  | 0 => v_init
  | k + 1 => subIvVal v_init δ k + δ k

/-- Inductive envelope for a monotone bounded-increment sub-induction variable:
    if `0 ≤ δ j ≤ max_inc` for all `j < k`, then
    `v_init ≤ v_k ≤ v_init + max_inc * k`. -/
theorem subIv_bounds (v_init max_inc : Int) (δ : Nat → Int) :
    ∀ k : Nat,
      (∀ j : Nat, j < k → 0 ≤ δ j ∧ δ j ≤ max_inc) →
      v_init ≤ subIvVal v_init δ k ∧ subIvVal v_init δ k ≤ v_init + max_inc * (k : Int)
  | 0, _ => by
    simp [subIvVal]
  | k + 1, hstep => by
    have hprev : ∀ j : Nat, j < k → 0 ≤ δ j ∧ δ j ≤ max_inc :=
      fun j hj => hstep j (by omega)
    have hlast : 0 ≤ δ k ∧ δ k ≤ max_inc := hstep k (by omega)
    have ih := subIv_bounds v_init max_inc δ k hprev
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hmul : max_inc * ((k : Int) + 1) = max_inc * (k : Int) + max_inc := by
      rw [Int.mul_add, Int.mul_one]
    simp only [subIvVal]
    rw [hk, hmul]
    omega

/-- Monotonicity of `subIvVal`: `k1 ≤ k2` implies `v_{k1} ≤ v_{k2}` whenever steps are nonnegative. -/
theorem subIv_monotone (v_init : Int) (δ : Nat → Int) (k1 k2 : Nat)
    (hle : k1 ≤ k2)
    (hnonneg : ∀ j : Nat, j < k2 → 0 ≤ δ j) :
    subIvVal v_init δ k1 ≤ subIvVal v_init δ k2 := by
  induction k2 with
  | zero =>
    have h1 : k1 = 0 := by omega
    rw [h1]
    exact Int.le_refl _
  | succ m ih =>
    by_cases hEq : k1 = m + 1
    · rw [hEq]
      exact Int.le_refl _
    · have hlt : k1 ≤ m := by omega
      have hprev : ∀ j : Nat, j < m → 0 ≤ δ j := fun j hj => hnonneg j (by omega)
      have hstep : 0 ≤ δ m := hnonneg m (by omega)
      have hih := ih hlt hprev
      simp only [subIvVal]
      omega

/-- Core Farkas BCE theorem for monotone sub-induction variables (`_analyze_sub_induction_var`):
    for a loop `i ∈ [start, stop)` where `v` starts at `v_init ≥ 0`, increments by `0 ≤ δ_j ≤ max_inc`
    with `max_inc ≥ 1`, and satisfies `v_init + max_inc * (stop - start) ≤ len`,
    every access `a[v_k]` at iteration `k < (stop - start).toNat` is strictly in-bounds (`0 ≤ v_k < len`). -/
theorem subIv_farkas_bce_in_bounds
    (v_init max_inc start stop len : Int)
    (δ : Nat → Int)
    (h_vinit_nonneg : 0 ≤ v_init)
    (h_maxinc_pos : 1 ≤ max_inc)
    (_h_range : start ≤ stop)
    (h_cap : v_init + max_inc * (stop - start) ≤ len)
    (h_steps : ∀ j : Nat, j < (stop - start).toNat → 0 ≤ δ j ∧ δ j ≤ max_inc)
    (k : Nat)
    (hk : k < (stop - start).toNat) :
    0 ≤ subIvVal v_init δ k ∧ subIvVal v_init δ k < len := by
  have hsub : ∀ j : Nat, j < k → 0 ≤ δ j ∧ δ j ≤ max_inc :=
    fun j hj => h_steps j (by omega)
  have hb := subIv_bounds v_init max_inc δ k hsub
  have hk_lt : (k : Int) + 1 ≤ stop - start := by omega
  have hdiff_nonneg : 0 ≤ (stop - start) - ((k : Int) + 1) := by omega
  have hprod_nonneg : 0 ≤ max_inc * ((stop - start) - ((k : Int) + 1)) :=
    Int.mul_nonneg (by omega) hdiff_nonneg
  have hmul_sub :
      max_inc * ((stop - start) - ((k : Int) + 1)) =
      max_inc * (stop - start) - max_inc * ((k : Int) + 1) :=
    Int.mul_sub max_inc (stop - start) ((k : Int) + 1)
  have hmul_add : max_inc * ((k : Int) + 1) = max_inc * (k : Int) + max_inc := by
    rw [Int.mul_add, Int.mul_one]
  omega

/-- Slack-aware Farkas BCE theorem matching ZC's exact polyhedral constraint
    `v ≤ v_init + max_inc * (i - start) + slack`:
    even when `0 ≤ pre_δ ≤ slack` increments occur inside iteration `k` BEFORE indexing `a[v]`,
    `v_init + max_inc * (stop - start - 1) + slack < len` guarantees `0 ≤ v_k + pre_δ < len`. -/
theorem subIv_farkas_bce_with_slack
    (v_init max_inc slack start stop len pre_δ : Int)
    (δ : Nat → Int)
    (h_vinit_nonneg : 0 ≤ v_init)
    (h_maxinc_nonneg : 0 ≤ max_inc)
    (h_pre_lo : 0 ≤ pre_δ)
    (h_pre_hi : pre_δ ≤ slack)
    (h_range : start < stop)
    (h_cap : v_init + max_inc * (stop - start - 1) + slack < len)
    (h_steps : ∀ j : Nat, j < (stop - start).toNat → 0 ≤ δ j ∧ δ j ≤ max_inc)
    (k : Nat)
    (hk : k < (stop - start).toNat) :
    0 ≤ subIvVal v_init δ k + pre_δ ∧ subIvVal v_init δ k + pre_δ < len := by
  have hsub : ∀ j : Nat, j < k → 0 ≤ δ j ∧ δ j ≤ max_inc :=
    fun j hj => h_steps j (by omega)
  have hb := subIv_bounds v_init max_inc δ k hsub
  have hk_le : (k : Int) ≤ stop - start - 1 := by omega
  have hdiff_nonneg : 0 ≤ (stop - start - 1) - (k : Int) := by omega
  have hprod_nonneg : 0 ≤ max_inc * ((stop - start - 1) - (k : Int)) :=
    Int.mul_nonneg h_maxinc_nonneg hdiff_nonneg
  have hmul_sub :
      max_inc * ((stop - start - 1) - (k : Int)) =
      max_inc * (stop - start - 1) - max_inc * (k : Int) :=
    Int.mul_sub max_inc (stop - start - 1) (k : Int)
  omega

/-- Direct specialization to Lomuto partition & stream compaction (`δ_j ∈ {0, 1}`, `v_init = start`):
    every write to `a[w]` is strictly inside `[start, stop) ⊆ [0, len)`. -/
theorem subIv_lomuto_01_bce
    (start stop len : Int)
    (δ : Nat → Int)
    (h_start : 0 ≤ start)
    (h_stop : stop ≤ len)
    (h_range : start ≤ stop)
    (h_01 : ∀ j : Nat, j < (stop - start).toNat → δ j = 0 ∨ δ j = 1)
    (k : Nat)
    (hk : k < (stop - start).toNat) :
    start ≤ subIvVal start δ k ∧ subIvVal start δ k < stop ∧
    0 ≤ subIvVal start δ k ∧ subIvVal start δ k < len := by
  have hsteps : ∀ j : Nat, j < (stop - start).toNat → 0 ≤ δ j ∧ δ j ≤ 1 := by
    intro j hj
    cases h_01 j hj with
    | inl h0 => omega
    | inr h1 => omega
  have hb := subIv_bounds start 1 δ k (fun j hj => hsteps j (by omega))
  have hk_lt : (k : Int) < stop - start := by omega
  omega

/-- Post-loop slice-length bound: upon exiting `for i in start..stop`, the compacted cursor
    satisfies `v_init ≤ v_end ≤ v_init + max_inc * (stop - start)`. -/
theorem subIv_post_loop_bound
    (v_init max_inc start stop : Int)
    (δ : Nat → Int)
    (h_range : start ≤ stop)
    (h_steps : ∀ j : Nat, j < (stop - start).toNat → 0 ≤ δ j ∧ δ j ≤ max_inc) :
    v_init ≤ subIvVal v_init δ (stop - start).toNat ∧
    subIvVal v_init δ (stop - start).toNat ≤ v_init + max_inc * (stop - start) := by
  have hb := subIv_bounds v_init max_inc δ (stop - start).toNat h_steps
  have hcast : (((stop - start).toNat : Nat) : Int) = stop - start := by omega
  rw [hcast] at hb
  exact hb

/-- Fail-closed necessity (lower bound): a single negative jump (`δ 0 = -1`) breaks `0 ≤ v_1`
    even when `v_init = 0` and `len = 10`, proving non-monotone mutations must be rejected. -/
theorem subIv_nonmonotone_negative_jump_breaks_lo :
    ∃ (δ : Nat → Int), subIvVal 0 δ 1 < 0 := by
  refine ⟨fun _ => -1, ?_⟩
  simp [subIvVal]

/-- Fail-closed necessity (upper bound): a single jump exceeding `max_inc = 1` (`δ 0 = 2`)
    breaks `v_1 < len` even when `v_init = 0, start = 0, stop = 2, len = 2` and `1 < stop - start`. -/
theorem subIv_superlinear_jump_breaks_hi :
    ∃ (δ : Nat → Int), subIvVal 0 δ 1 ≥ 2 := by
  refine ⟨fun _ => 2, ?_⟩
  simp [subIvVal]

end SubInductionFarkasBCE

/-! ============================================================================
## Section 3: Nonnegative Signed Power-of-2 Division & Modulo Strength Reduction
============================================================================ -/

section SignedPow2StrengthReduction

/-- For any nonnegative integer `x ≥ 0` and exponent `k : Nat`, truncating division
    `Int.tdiv x (2^k)` equals Euclidean division `Int.ediv x (2^k)`. -/
theorem int_tdiv_pow2_eq_ediv_of_nonneg (x : Int) (k : Nat) (hx : 0 ≤ x) :
    Int.tdiv x ((2 ^ k : Nat) : Int) = Int.ediv x ((2 ^ k : Nat) : Int) := by
  have hx_eq : x = (x.toNat : Int) := by omega
  rw [hx_eq]
  rfl

/-- For any nonnegative integer `x ≥ 0` and exponent `k : Nat`, truncating division
    `Int.tdiv x (2^k)` equals logical right shift `(x.toNat >>> k : Nat)`. -/
theorem int_tdiv_pow2_eq_shiftRight_of_nonneg (x : Int) (k : Nat) (hx : 0 ≤ x) :
    Int.tdiv x ((2 ^ k : Nat) : Int) = ((x.toNat >>> k : Nat) : Int) := by
  have hx_eq : x = (x.toNat : Int) := by omega
  rw [hx_eq]
  change ((x.toNat / 2 ^ k : Nat) : Int) = ((x.toNat >>> k : Nat) : Int)
  rw [Nat.shiftRight_eq_div_pow]

/-- Corollary: `Int.ediv x (2^k)` also equals logical right shift `(x.toNat >>> k)` for `x ≥ 0`. -/
theorem int_ediv_pow2_eq_shiftRight_of_nonneg (x : Int) (k : Nat) (hx : 0 ≤ x) :
    Int.ediv x ((2 ^ k : Nat) : Int) = ((x.toNat >>> k : Nat) : Int) := by
  rw [← int_tdiv_pow2_eq_ediv_of_nonneg x k hx]
  exact int_tdiv_pow2_eq_shiftRight_of_nonneg x k hx

/-- For any nonnegative integer `x ≥ 0` and exponent `k : Nat`, truncating remainder
    `Int.tmod x (2^k)` equals Euclidean remainder `Int.emod x (2^k)`. -/
theorem int_tmod_pow2_eq_emod_of_nonneg (x : Int) (k : Nat) (hx : 0 ≤ x) :
    Int.tmod x ((2 ^ k : Nat) : Int) = Int.emod x ((2 ^ k : Nat) : Int) := by
  have hx_eq : x = (x.toNat : Int) := by omega
  rw [hx_eq]
  rfl

/-- For any nonnegative integer `x ≥ 0` and exponent `k : Nat`, truncating remainder
    `Int.tmod x (2^k)` equals bitmasking `(x.toNat &&& (2^k - 1) : Nat)`. -/
theorem int_tmod_pow2_eq_land_mask_of_nonneg (x : Int) (k : Nat) (hx : 0 ≤ x) :
    Int.tmod x ((2 ^ k : Nat) : Int) = ((x.toNat &&& (2 ^ k - 1) : Nat) : Int) := by
  have hx_eq : x = (x.toNat : Int) := by omega
  rw [hx_eq]
  change ((x.toNat % 2 ^ k : Nat) : Int) = ((x.toNat &&& (2 ^ k - 1) : Nat) : Int)
  rw [Nat.and_two_pow_sub_one_eq_mod]

/-- Exact reconstruction identity for nonnegative power-of-2 strength reduction:
    `(x.toNat >>> k) * 2^k + (x.toNat &&& (2^k - 1)) = x.toNat`. -/
theorem nat_shiftRight_land_reconstruct (n k : Nat) :
    (n >>> k) * (2 ^ k) + (n &&& (2 ^ k - 1)) = n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]
  exact Nat.div_add_mod n (2 ^ k)

/-- Combined signed-to-unsigned strength reduction soundness theorem:
    for all `x ≥ 0` and `k : Nat`, both `tdiv`/`ediv` agree with `>>> k` and `tmod`/`emod`
    agree with `&&& (2^k - 1)`. -/
theorem signed_pow2_strength_reduction_sound (x : Int) (k : Nat) (hx : 0 ≤ x) :
    Int.tdiv x ((2 ^ k : Nat) : Int) = Int.ediv x ((2 ^ k : Nat) : Int) ∧
    Int.tdiv x ((2 ^ k : Nat) : Int) = ((x.toNat >>> k : Nat) : Int) ∧
    Int.tmod x ((2 ^ k : Nat) : Int) = Int.emod x ((2 ^ k : Nat) : Int) ∧
    Int.tmod x ((2 ^ k : Nat) : Int) = ((x.toNat &&& (2 ^ k - 1) : Nat) : Int) :=
  ⟨int_tdiv_pow2_eq_ediv_of_nonneg x k hx,
   int_tdiv_pow2_eq_shiftRight_of_nonneg x k hx,
   int_tmod_pow2_eq_emod_of_nonneg x k hx,
   int_tmod_pow2_eq_land_mask_of_nonneg x k hx⟩

/-- Concrete counterexample proving the `x ≥ 0` guard is strictly necessary for division:
    at `x = -3, k = 1`, `Int.tdiv (-3) 2 = -1 ≠ -2 = Int.ediv (-3) 2`. -/
theorem signed_pow2_div_guard_necessary :
    Int.tdiv (-3 : Int) ((2 ^ 1 : Nat) : Int) = -1 ∧
    Int.ediv (-3 : Int) ((2 ^ 1 : Nat) : Int) = -2 ∧
    Int.tdiv (-3 : Int) ((2 ^ 1 : Nat) : Int) ≠ Int.ediv (-3 : Int) ((2 ^ 1 : Nat) : Int) := by
  decide

/-- Concrete counterexample proving the `x ≥ 0` guard is strictly necessary for modulo:
    at `x = -3, k = 1`, `Int.tmod (-3) 2 = -1 ≠ 1 = Int.emod (-3) 2`. -/
theorem signed_pow2_mod_guard_necessary :
    Int.tmod (-3 : Int) ((2 ^ 1 : Nat) : Int) = -1 ∧
    Int.emod (-3 : Int) ((2 ^ 1 : Nat) : Int) = 1 ∧
    Int.tmod (-3 : Int) ((2 ^ 1 : Nat) : Int) ≠ Int.emod (-3 : Int) ((2 ^ 1 : Nat) : Int) := by
  decide

/-- General negative-odd obstruction: for EVERY negative odd integer `x = -(2*m + 1)`,
    truncating division by 2 strictly differs from Euclidean/arithmetic-shift division by 2,
    and truncating remainder strictly differs from bitmask remainder. -/
theorem signed_pow2_neg_odd_always_differs (m : Nat) :
    let x : Int := -((2 * m + 1 : Nat) : Int)
    Int.tdiv x 2 ≠ Int.ediv x 2 ∧ Int.tmod x 2 ≠ Int.emod x 2 := by
  have hneg : -((2 * m + 1 : Nat) : Int) = Int.negSucc (2 * m) := by omega
  have htdiv : Int.tdiv (-((2 * m + 1 : Nat) : Int)) 2 = -(m : Int) := by
    rw [hneg]
    change -(((2 * m + 1) / 2 : Nat) : Int) = -(m : Int)
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
  have hediv : Int.ediv (-((2 * m + 1 : Nat) : Int)) 2 = -(m : Int) - 1 := by
    rw [hneg]
    change Int.negSucc ((2 * m) / 2) = -(m : Int) - 1
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    omega
  have htmod : Int.tmod (-((2 * m + 1 : Nat) : Int)) 2 = -1 := by
    rw [hneg]
    change -(((2 * m + 1) % 2 : Nat) : Int) = -1
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    rw [hmod]
    rfl
  have hemod : Int.emod (-((2 * m + 1 : Nat) : Int)) 2 = 1 := by
    rw [hneg]
    change Int.subNatNat 2 (Nat.succ ((2 * m) % 2)) = 1
    have hmod0 : (2 * m) % 2 = 0 := by omega
    rw [hmod0]
    rfl
  constructor <;> omega

end SignedPow2StrengthReduction

/-! ============================================================================
## Section 4: `ZC_SLOT_EXCL_BIT` Atomic Reader-Writer State Machine
============================================================================ -/

section SlotExclStateMachine

/-- Bit 31 (`0x80000000u`): slot is live (`READY`). -/
def ZC_SLOT_READY_BIT : UInt32 := 0x80000000

/-- Bit 30 (`0x40000000u`): exclusive writer lock held (`EXCL`). -/
def ZC_SLOT_EXCL_BIT : UInt32 := 0x40000000

/-- Lower 30 bits (`0x3FFFFFFFu`): active shared reader reference count mask. -/
def ZC_SLOT_REF_MASK : UInt32 := 0x3FFFFFFF

/-- Strict upper bound on `refcount` so `refcount` never overflows into `ZC_SLOT_EXCL_BIT`. -/
def ZC_SLOT_REF_LIMIT : Nat := 0x40000000

/-- Lifecycle tag encoded by bit 31 (`READY` = 1; `FREE` / `CLOSED` = 0). -/
inductive SlotTag where
  | free
  | ready
  | closed
  deriving DecidableEq, Repr

/-- Abstract atomic slot state augmented with Iris-style ghost reader/writer token counts
    (`activeReaders`, `activeWriters`) to model thread-owned handles cleanly. -/
structure SlotState where
  tag           : SlotTag
  excl          : Bool
  refcount      : Nat
  activeReaders : Nat
  activeWriters : Nat
  deriving DecidableEq, Repr

/-- Initial live slot state (`zc_slot_state_init(st, ZC_SLOT_READY_BIT)`). -/
def slotInitReady : SlotState :=
  { tag := .ready, excl := false, refcount := 0, activeReaders := 0, activeWriters := 0 }

/-- Initial free slot state (`zc_slot_state_init(st, 0u)`). -/
def slotInitFree : SlotState :=
  { tag := .free, excl := false, refcount := 0, activeReaders := 0, activeWriters := 0 }

/-- Bit-level encoding of a `SlotState` into the 32-bit C11 atomic word `uint32_t`. -/
def encodeWord (s : SlotState) : UInt32 :=
  let readyPart : UInt32 := match s.tag with
    | .ready  => ZC_SLOT_READY_BIT
    | .free   => 0
    | .closed => 0
  let exclPart : UInt32 := if s.excl then ZC_SLOT_EXCL_BIT else 0
  readyPart ||| exclPart ||| UInt32.ofNat s.refcount

/-- Atomic transition operations from `csrc/zclang_std_shim_inline.h`. -/
inductive SlotOp where
  | acquire_shared
  | release_shared
  | lock_excl
  | unlock_excl
  | close_slot_idle
  | close_slot_drain
  deriving DecidableEq, Repr

/-- Single-step atomic transition relation modeling `zc_slot_state_*` in
    `csrc/zclang_std_shim_inline.h`. -/
inductive SlotStep : SlotState → SlotOp → SlotState → Prop where
  /-- `zc_slot_state_acquire`: CAS `cur -> cur + 1` when `READY=1`, `EXCL=0`, and no 30-bit overflow. -/
  | acquire_shared (s : SlotState)
      (hReady : s.tag = .ready)
      (hNoExcl : s.excl = false)
      (hBound : s.refcount + 1 < ZC_SLOT_REF_LIMIT) :
      SlotStep s .acquire_shared
        { s with refcount := s.refcount + 1, activeReaders := s.activeReaders + 1 }
  /-- `zc_slot_state_release`: `fetch_sub(1)` by a thread holding an acquired reader token. -/
  | release_shared (s : SlotState)
      (hReader : 0 < s.activeReaders) :
      SlotStep s .release_shared
        { s with refcount := s.refcount - 1, activeReaders := s.activeReaders - 1 }
  /-- `zc_slot_state_lock_excl`: CAS `READY -> READY | EXCL` (requires `READY=1, EXCL=0, refcount=0`). -/
  | lock_excl (s : SlotState)
      (hReady : s.tag = .ready)
      (hNoExcl : s.excl = false)
      (hZeroRef : s.refcount = 0) :
      SlotStep s .lock_excl
        { s with excl := true, activeWriters := s.activeWriters + 1 }
  /-- `zc_slot_state_unlock_excl`: `atomic_fetch_and(~ZC_SLOT_EXCL_BIT)` by the exclusive holder.
      Clears ONLY `excl` and preserves `tag` (`READY` / `CLOSED` / `FREE`) and `refcount`! -/
  | unlock_excl (s : SlotState)
      (hWriter : 0 < s.activeWriters) :
      SlotStep s .unlock_excl
        { s with excl := false, activeWriters := s.activeWriters - 1 }
  /-- `zc_slot_state_try_close_idle`: CAS `READY -> 0` when idle (`READY=1, EXCL=0, refcount=0`). -/
  | close_slot_idle (s : SlotState)
      (hReady : s.tag = .ready)
      (hNoExcl : s.excl = false)
      (hZeroRef : s.refcount = 0) :
      SlotStep s .close_slot_idle
        { s with tag := .closed }
  /-- `zc_slot_state_close_drain`: `atomic_fetch_and(~ZC_SLOT_READY_BIT)`.
      Clears ONLY `READY` (transitions `.ready -> .closed`, leaves `.closed`/`.free` non-ready),
      preserving `excl` and `refcount` while in-flight holders drain. -/
  | close_slot_drain (s : SlotState) :
      SlotStep s .close_slot_drain
        { s with tag := match s.tag with | .ready => .closed | .closed => .closed | .free => .free }

/-- Reflexive-transitive closure `Step*` over arbitrary finite traces of atomic operations. -/
inductive SlotStepStar : SlotState → SlotState → Prop where
  | refl (s : SlotState) : SlotStepStar s s
  | tail {s1 s2 s3 : SlotState} {op : SlotOp}
      (h12 : SlotStepStar s1 s2) (h23 : SlotStep s2 op s3) :
      SlotStepStar s1 s3

/-- Master safety invariant of the `ZC_SLOT_EXCL_BIT` protocol:
    (1) Mutual exclusion: never `excl = true ∧ refcount > 0`;
    (2) Refcount fits strictly within 30 bits (`refcount < 2^30`);
    (3) Exact reader token conservation (`refcount = activeReaders`);
    (4) Exact exclusive writer token conservation (`activeWriters = if excl then 1 else 0`);
    (5) Free slots hold neither readers nor exclusive writers. -/
structure SlotInv (s : SlotState) : Prop where
  mutex         : ¬ (s.excl = true ∧ 0 < s.refcount)
  refBound      : s.refcount < ZC_SLOT_REF_LIMIT
  readerTokEq   : s.refcount = s.activeReaders
  writerTokEq   : s.activeWriters = if s.excl then 1 else 0
  freeClean     : s.tag = .free → s.excl = false ∧ s.refcount = 0

theorem slotInitReady_inv : SlotInv slotInitReady := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro h; cases h.1
  · decide
  · intro h; cases h

theorem slotInitFree_inv : SlotInv slotInitFree := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro h; cases h.1
  · decide
  · intro _; exact ⟨rfl, rfl⟩

/-- Single-step invariant preservation for ALL 6 atomic slot operations. -/
theorem slotStep_preserves_inv {s s' : SlotState} {op : SlotOp}
    (hInv : SlotInv s) (hStep : SlotStep s op s') : SlotInv s' := by
  cases hStep with
  | acquire_shared hReady hNoExcl hBound =>
    refine ⟨?_, hBound, ?_, ?_, ?_⟩
    · intro h; dsimp at h; rw [hNoExcl] at h; cases h.1
    · dsimp; have := hInv.readerTokEq; omega
    · dsimp; have := hInv.writerTokEq; simpa [hNoExcl] using this
    · intro hFree; dsimp at hFree; rw [hReady] at hFree; cases hFree
  | release_shared hReader =>
    have hRefPos : 0 < s.refcount := by rw [hInv.readerTokEq]; exact hReader
    have hNoExcl : s.excl = false := by
      cases hx : s.excl
      · rfl
      · exfalso; exact hInv.mutex ⟨hx, hRefPos⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; dsimp at h; rw [hNoExcl] at h; cases h.1
    · dsimp; have := hInv.refBound; omega
    · dsimp; have := hInv.readerTokEq; omega
    · exact hInv.writerTokEq
    · intro hFree
      dsimp at hFree
      have hClean := hInv.freeClean hFree
      omega
  | lock_excl hReady hNoExcl hZeroRef =>
    have hZeroW : s.activeWriters = 0 := by
      have := hInv.writerTokEq
      simpa [hNoExcl] using this
    refine ⟨?_, hInv.refBound, hInv.readerTokEq, ?_, ?_⟩
    · intro h; dsimp at h; omega
    · dsimp; simp [hZeroW]
    · intro hFree; dsimp at hFree; rw [hReady] at hFree; cases hFree
  | unlock_excl hWriter =>
    have hExclTrue : s.excl = true := by
      cases hx : s.excl
      · have hW := hInv.writerTokEq
        rw [hx] at hW
        simp at hW
        omega
      · rfl
    have hW1 : s.activeWriters = 1 := by
      have hW := hInv.writerTokEq
      rw [hExclTrue] at hW
      exact hW
    refine ⟨?_, hInv.refBound, hInv.readerTokEq, ?_, ?_⟩
    · intro h; dsimp at h; cases h.1
    · dsimp; simp [hW1]
    · intro hFree
      dsimp at hFree
      have hClean := hInv.freeClean hFree
      rw [hExclTrue] at hClean
      cases hClean.1
  | close_slot_idle _ _ _ =>
    refine ⟨hInv.mutex, hInv.refBound, hInv.readerTokEq, hInv.writerTokEq, ?_⟩
    intro hFree; dsimp at hFree; cases hFree
  | close_slot_drain =>
    refine ⟨hInv.mutex, hInv.refBound, hInv.readerTokEq, hInv.writerTokEq, ?_⟩
    intro hFree
    dsimp at hFree
    cases ht : s.tag with
    | ready  => rw [ht] at hFree; cases hFree
    | closed => rw [ht] at hFree; cases hFree
    | free   => exact hInv.freeClean ht

/-- Arbitrary-trace reachability preservation across `SlotStepStar` (`Step*`). -/
theorem slotStepStar_preserves_inv {s0 s : SlotState}
    (hInit : SlotInv s0) (hTrace : SlotStepStar s0 s) : SlotInv s := by
  induction hTrace with
  | refl => exact hInit
  | tail _ hStep ih => exact slotStep_preserves_inv ih hStep

/-- Safety Property (a) — Mutual Exclusion across all reachable states from `slotInitReady`:
    never `excl_bit = true ∧ refcount > 0` (nor `activeWriters > 0 ∧ activeReaders > 0`). -/
theorem slot_reachable_mutual_exclusion {s : SlotState}
    (hTrace : SlotStepStar slotInitReady s) :
    ¬ (s.excl = true ∧ 0 < s.refcount) ∧ ¬ (0 < s.activeWriters ∧ 0 < s.activeReaders) := by
  have hInv := slotStepStar_preserves_inv slotInitReady_inv hTrace
  refine ⟨hInv.mutex, ?_⟩
  intro ⟨hW, hR⟩
  have hRef : 0 < s.refcount := by rw [hInv.readerTokEq]; exact hR
  have hExcl : s.excl = true := by
    cases hx : s.excl
    · have hw0 := hInv.writerTokEq
      rw [hx] at hw0; simp at hw0; omega
    · rfl
  exact hInv.mutex ⟨hExcl, hRef⟩

/-- Safety Property (b1) — `unlock_excl` clears ONLY `excl` and preserves the `tag` bit
    (`READY`, `CLOSED`, or `FREE`) identically. -/
theorem unlock_excl_preserves_tag {s s' : SlotState}
    (hStep : SlotStep s .unlock_excl s') :
    s'.tag = s.tag ∧ s'.excl = false ∧ s'.refcount = s.refcount := by
  cases hStep with
  | unlock_excl _ => exact ⟨rfl, rfl, rfl⟩

/-- Safety Property (b2) — No `READY` Resurrection across ANY single atomic step:
    once `s.tag ≠ .ready` (either `.closed` or `.free`), no atomic step can transition to `.ready`. -/
theorem step_no_ready_resurrection {s s' : SlotState} {op : SlotOp}
    (hNotReady : s.tag ≠ .ready) (hStep : SlotStep s op s') :
    s'.tag ≠ .ready := by
  cases hStep with
  | acquire_shared hReady _ _ => exact absurd hReady hNotReady
  | release_shared _ => exact hNotReady
  | lock_excl hReady _ _ => exact absurd hReady hNotReady
  | unlock_excl _ => exact hNotReady
  | close_slot_idle _ _ _ => intro h; cases h
  | close_slot_drain =>
    dsimp
    cases ht : s.tag with
    | ready  => exact absurd ht hNotReady
    | closed => intro h; cases h
    | free   => intro h; cases h

/-- Safety Property (b3) — Global No `READY` Resurrection across arbitrary traces `Step*`:
    once a slot is `.closed` or `.free`, NO sequence of operations can ever resurrect `.ready`. -/
theorem trace_no_ready_resurrection {s0 s : SlotState}
    (hNotReady : s0.tag ≠ .ready) (hTrace : SlotStepStar s0 s) :
    s.tag ≠ .ready := by
  induction hTrace with
  | refl => exact hNotReady
  | tail _ hStep ih => exact step_no_ready_resurrection ih hStep

/-- Counterexample showing why Audit Round 2 replaced `store(READY_BIT)` with `fetch_and(~EXCL_BIT)`:
    a buggy `unlock_excl` that writes `tag := .ready` resurrects a `CLOSED` slot when interleaved
    with `close_slot_drain`! -/
theorem buggy_unlock_store_resurrects_ready :
    ∃ (s1 s2 : SlotState),
      SlotStep slotInitReady .lock_excl s1 ∧
      SlotStep s1 .close_slot_drain s2 ∧
      s2.tag = .closed ∧
      s2.excl = true ∧
      ({ s2 with tag := .ready, excl := false, activeWriters := 0 } : SlotState).tag = .ready := by
  let s1 : SlotState := { slotInitReady with excl := true, activeWriters := 1 }
  let s2 : SlotState := { s1 with tag := .closed }
  refine ⟨s1, s2, ?_, ?_, rfl, rfl, rfl⟩
  · exact SlotStep.lock_excl slotInitReady rfl rfl rfl
  · exact SlotStep.close_slot_drain s1

/-- Safety Property (c) — Refcount Non-Underflow:
    in every reachable state, whenever a reader holds a handle (`0 < activeReaders`) and invokes
    `release_shared`, `s.refcount` is strictly positive BEFORE decrementing and equals `s.refcount - 1`
    with zero unsigned wraparound! -/
theorem slot_release_no_underflow {s s' : SlotState}
    (hTrace : SlotStepStar slotInitReady s)
    (hStep : SlotStep s .release_shared s') :
    0 < s.refcount ∧ s'.refcount + 1 = s.refcount := by
  have hInv := slotStepStar_preserves_inv slotInitReady_inv hTrace
  cases hStep with
  | release_shared hReader =>
    dsimp
    have hPos : 0 < s.refcount := by rw [hInv.readerTokEq]; exact hReader
    exact ⟨hPos, by omega⟩

/-! ### Bit-level 32-bit C11 Word Refinement -/

theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_ofNat_toNat_of_lt {n : Nat} (hn : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  change n % 2 ^ 32 = n
  exact Nat.mod_eq_of_lt hn

/-- Helper: bit `i` of `c * 2^k + r` when `r < 2^k` splits cleanly at `k`. -/
theorem nat_testBit_mul_two_pow_add (c r k i : Nat) (hr : r < 2 ^ k) :
    (c * 2 ^ k + r).testBit i = if i < k then r.testBit i else c.testBit (i - k) := by
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      have hk : k = i + (1 + (k - i - 1)) := by omega
      have h1 : 2 ^ k = 2 ^ (i + (1 + (k - i - 1))) := congrArg (2 ^ ·) hk
      rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hdiv : (c * 2 ^ k + r) / 2 ^ i = 2 * (c * 2 ^ (k - i - 1)) + r / 2 ^ i := by
      have hmul : c * 2 ^ k = 2 ^ i * (2 * (c * 2 ^ (k - i - 1))) := by
        rw [hpow, Nat.mul_left_comm, Nat.mul_left_comm c 2]
      rw [hmul, Nat.mul_add_div (Nat.two_pow_pos i)]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
    have hmod : (2 * (c * 2 ^ (k - i - 1)) + r / 2 ^ i) % 2 = (r / 2 ^ i) % 2 := by omega
    rw [hmod]
  · simp only [hik, ↓reduceIte]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      have hi : i = k + (i - k) := by omega
      have h1 : 2 ^ i = 2 ^ (k + (i - k)) := congrArg (2 ^ ·) hi
      rw [h1, Nat.pow_add]
    have hdiv : (c * 2 ^ k + r) / 2 ^ i = c / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have h1 : (c * 2 ^ k + r) / 2 ^ k = c := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.add_zero]
      rw [h1]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-- Exact arithmetic value of `encodeWord s` when `s.refcount < 2^30`:
    bit 31 (`0x80000000`), bit 30 (`0x40000000`), and bits `0..29` (`refcount`) are pairwise disjoint,
    so bitwise OR equals exact integer addition! -/
theorem encodeWord_toNat (s : SlotState) (hBound : s.refcount < ZC_SLOT_REF_LIMIT) :
    (encodeWord s).toNat =
      (match s.tag with | .ready => 0x80000000 | .free => 0 | .closed => 0) +
      (if s.excl then 0x40000000 else 0) +
      s.refcount := by
  have hRefLt : s.refcount < 2 ^ 30 := hBound
  have hOrDisj : ∀ (c : Nat), c < 4 →
      (((c / 2) * 2 ^ 31 ||| (c % 2) * 2 ^ 30) ||| s.refcount) =
      (c / 2) * 2 ^ 31 + (c % 2) * 2 ^ 30 + s.refcount := by
    intro c hc
    have hsum : (c / 2) * 2 ^ 31 + (c % 2) * 2 ^ 30 + s.refcount = c * 2 ^ 30 + s.refcount := by
      have : 2 ^ 31 = 2 * 2 ^ 30 := by decide
      omega
    rw [hsum]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_or, nat_testBit_mul_two_pow_add c s.refcount 30 i hRefLt]
    have hhi1 : ((c / 2) * 2 ^ 31).testBit i =
        if i < 31 then false else (c / 2).testBit (i - 31) := by
      have := nat_testBit_mul_two_pow_add (c / 2) 0 31 i (by decide)
      simpa using this
    have hhi0 : ((c % 2) * 2 ^ 30).testBit i =
        if i < 30 then false else (c % 2).testBit (i - 30) := by
      have := nat_testBit_mul_two_pow_add (c % 2) 0 30 i (by decide)
      simpa using this
    rw [hhi1, hhi0]
    by_cases hi30 : i < 30
    · have hi31 : i < 31 := by omega
      simp [hi30, hi31]
    · have hRef0 : s.refcount.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hRefLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [hi30, ↓reduceIte, hRef0, Bool.or_false]
      by_cases hi30eq : i = 30
      · subst hi30eq
        have hc0 : (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) := by omega
        rcases hc0 with rfl | rfl | rfl | rfl <;> decide
      · by_cases hi31eq : i = 31
        · subst hi31eq
          have hc0 : (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) := by omega
          rcases hc0 with rfl | rfl | rfl | rfl <;> decide
        · have hi31 : ¬ i < 31 := by omega
          simp only [hi31, ↓reduceIte]
          have hge2 : 2 ≤ i - 30 := by omega
          have hge1 : 1 ≤ i - 31 := by omega
          have h1 : (c / 2).testBit (i - 31) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c / 2 < 2 ^ 1)
              (Nat.pow_le_pow_right (by omega) hge1))
          have h2 : (c % 2).testBit (i - 30) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c % 2 < 2 ^ 2)
              (Nat.pow_le_pow_right (by omega) hge2))
          have h3 : c.testBit (i - 30) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : c < 2 ^ 2)
              (Nat.pow_le_pow_right (by omega) hge2))
          simp [h1, h2, h3]
  simp only [encodeWord, UInt32.toNat_or, ZC_SLOT_READY_BIT, ZC_SLOT_EXCL_BIT]
  rw [u32_ofNat_toNat_of_lt (by omega)]
  cases s.tag <;> cases s.excl
  · simp
  · simpa using hOrDisj 1 (by omega)
  · simpa using hOrDisj 2 (by omega)
  · simpa using hOrDisj 3 (by omega)
  · simp
  · simpa using hOrDisj 1 (by omega)

/-- Bit-level refinement 1: `encodeWord` faithfully preserves `acquire_shared` (`cur + 1`). -/
theorem encodeWord_acquire_shared {s s' : SlotState}
    (hStep : SlotStep s .acquire_shared s') :
    encodeWord s + 1 = encodeWord s' := by
  cases hStep with
  | acquire_shared hReady hNoExcl hBound =>
    have hB0 : s.refcount < ZC_SLOT_REF_LIMIT := by unfold ZC_SLOT_REF_LIMIT at *; omega
    apply u32_eq_of_toNat_eq
    rw [UInt32.toNat_add, encodeWord_toNat s hB0, encodeWord_toNat _ hBound]
    dsimp [ZC_SLOT_REF_LIMIT] at hBound ⊢
    rw [hReady, hNoExcl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Bit-level refinement 2: `encodeWord` faithfully preserves `release_shared` (`cur - 1`)
    for every reachable state with zero borrow into bits 30..31. -/
theorem encodeWord_release_shared {s s' : SlotState}
    (hInv : SlotInv s) (hStep : SlotStep s .release_shared s') :
    encodeWord s - 1 = encodeWord s' := by
  cases hStep with
  | release_shared hReader =>
    have hRefPos : 0 < s.refcount := by rw [hInv.readerTokEq]; exact hReader
    have hB0 : s.refcount < ZC_SLOT_REF_LIMIT := hInv.refBound
    have hB1 : s.refcount - 1 < ZC_SLOT_REF_LIMIT := by unfold ZC_SLOT_REF_LIMIT at *; omega
    apply u32_eq_of_toNat_eq
    rw [UInt32.toNat_sub, encodeWord_toNat s hB0, encodeWord_toNat _ hB1]
    dsimp [ZC_SLOT_REF_LIMIT] at hB0 ⊢
    cases s.tag <;> cases s.excl <;> simp <;> omega

/-- Bit-level refinement 3: `lock_excl` matches CAS `ZC_SLOT_READY_BIT -> ZC_SLOT_READY_BIT | ZC_SLOT_EXCL_BIT`. -/
theorem encodeWord_lock_excl {s s' : SlotState}
    (hStep : SlotStep s .lock_excl s') :
    encodeWord s = ZC_SLOT_READY_BIT ∧
    encodeWord s' = (ZC_SLOT_READY_BIT ||| ZC_SLOT_EXCL_BIT) := by
  cases hStep with
  | lock_excl hReady hNoExcl hZeroRef =>
    simp [encodeWord, hReady, hNoExcl, hZeroRef, ZC_SLOT_READY_BIT, ZC_SLOT_EXCL_BIT]

/-- Bit-level refinement 4: `unlock_excl` matches `atomic_fetch_and(~ZC_SLOT_EXCL_BIT)`
    for EVERY `SlotTag` (`ready`, `closed`, `free`) and valid `refcount < 2^30`. -/
theorem encodeWord_unlock_excl {s s' : SlotState}
    (hInv : SlotInv s) (hStep : SlotStep s .unlock_excl s') :
    (encodeWord s &&& (~~~ZC_SLOT_EXCL_BIT)) = encodeWord s' := by
  cases hStep with
  | unlock_excl _ =>
    have hB : s.refcount < ZC_SLOT_REF_LIMIT := hInv.refBound
    have hRefLt : s.refcount < 2 ^ 30 := hB
    have hOfNat : (UInt32.ofNat s.refcount).toNat = s.refcount :=
      u32_ofNat_toNat_of_lt (by omega)
    apply u32_eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt32.toNat_and, Nat.testBit_and]
    have hMask : (~~~ZC_SLOT_EXCL_BIT).toNat = 0xBFFFFFFF := by decide
    rw [hMask]
    simp only [encodeWord, UInt32.toNat_or, hOfNat,
      ZC_SLOT_READY_BIT, ZC_SLOT_EXCL_BIT, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
    by_cases hi30 : i = 30
    · subst hi30
      have hm : (0xBFFFFFFF : Nat).testBit 30 = false := by decide
      have hr : (0x80000000 : Nat).testBit 30 = false := by decide
      have h0 : (0 : Nat).testBit 30 = false := by decide
      have href : s.refcount.testBit 30 = false := Nat.testBit_lt_two_pow hRefLt
      cases s.tag <;> simp [hm, hr, h0, href]
    · by_cases hi32 : i < 32
      · have hm : (0xBFFFFFFF : Nat).testBit i = true := by
          have hall : ∀ j : Nat, j < 32 → j ≠ 30 → (0xBFFFFFFF : Nat).testBit j = true := by
            intro j hj hne
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                   j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
                   j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
                   j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 31 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact hall i hi32 hi30
        have he : (0x40000000 : Nat).testBit i = false := by
          have hpow : (0x40000000 : Nat) = 2 ^ 30 := by decide
          rw [hpow, Nat.testBit_two_pow]
          exact decide_eq_false (by omega)
        rw [hm, Bool.and_true]
        cases s.excl <;> simp [he]
      · have hge : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hm : (0xBFFFFFFF : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xBFFFFFFF < 2 ^ 32) hge)
        have hr : (0x80000000 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x80000000 < 2 ^ 32) hge)
        have h0 : (0 : Nat).testBit i = false := Nat.zero_testBit i
        have href : s.refcount.testBit i = false := Nat.testBit_lt_two_pow (by omega)
        cases s.tag <;> simp [hm, hr, h0, href]

/-- Bit-level refinement 5: `close_slot_drain` matches `atomic_fetch_and(~ZC_SLOT_READY_BIT)`,
    clearing bit 31 while preserving bit 30 (`EXCL_BIT`) and bits `0..29` (`refcount`). -/
theorem encodeWord_close_drain {s s' : SlotState}
    (hInv : SlotInv s) (hStep : SlotStep s .close_slot_drain s') :
    (encodeWord s &&& (~~~ZC_SLOT_READY_BIT)) = encodeWord s' := by
  cases hStep with
  | close_slot_drain =>
    have hB : s.refcount < ZC_SLOT_REF_LIMIT := hInv.refBound
    have hRefLt : s.refcount < 2 ^ 30 := hB
    have hOfNat : (UInt32.ofNat s.refcount).toNat = s.refcount :=
      u32_ofNat_toNat_of_lt (by omega)
    apply u32_eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt32.toNat_and, Nat.testBit_and]
    have hMask : (~~~ZC_SLOT_READY_BIT).toNat = 0x7FFFFFFF := by decide
    rw [hMask]
    simp only [encodeWord, UInt32.toNat_or, hOfNat,
      ZC_SLOT_READY_BIT, ZC_SLOT_EXCL_BIT]
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
    by_cases hi31 : i < 31
    · have hm : (0x7FFFFFFF : Nat).testBit i = true := by
        have hpow : (0x7FFFFFFF : Nat) = 2 ^ 31 - 1 := by decide
        rw [hpow, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hi31
      have hr : (0x80000000 : Nat).testBit i = false := by
        have hpow : (0x80000000 : Nat) = 2 ^ 31 := by decide
        rw [hpow, Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      rw [hm, Bool.and_true]
      cases s.tag <;> simp [hr]
    · have hge31 : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have hm : (0x7FFFFFFF : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x7FFFFFFF < 2 ^ 31) hge31)
      have he : (0x40000000 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x40000000 < 2 ^ 31) hge31)
      have h0 : (0 : Nat).testBit i = false := Nat.zero_testBit i
      have href : s.refcount.testBit i = false := Nat.testBit_lt_two_pow (by omega)
      cases s.tag <;> cases s.excl <;> simp [hm, he, h0, href]

/-- Bit-level refinement 6: `close_slot_idle` matches CAS `ZC_SLOT_READY_BIT -> 0u`. -/
theorem encodeWord_close_idle {s s' : SlotState}
    (hStep : SlotStep s .close_slot_idle s') :
    encodeWord s = ZC_SLOT_READY_BIT ∧ encodeWord s' = 0 := by
  cases hStep with
  | close_slot_idle hReady hNoExcl hZeroRef =>
    simp [encodeWord, hReady, hNoExcl, hZeroRef, ZC_SLOT_READY_BIT]

/-- Bit-level Mutual Exclusion on the raw 32-bit C11 word:
    for EVERY reachable state `s` from `slotInitReady`, if bit 30 (`ZC_SLOT_EXCL_BIT`) is set,
    then the 30-bit reader refcount field (`word & 0x3FFFFFFF`) is strictly `0`. -/
theorem encodeWord_reachable_excl_mutex {s : SlotState}
    (hTrace : SlotStepStar slotInitReady s)
    (hExclBit : (encodeWord s &&& ZC_SLOT_EXCL_BIT) ≠ 0) :
    (encodeWord s &&& ZC_SLOT_REF_MASK) = 0 := by
  have hInv := slotStepStar_preserves_inv slotInitReady_inv hTrace
  have hB : s.refcount < ZC_SLOT_REF_LIMIT := hInv.refBound
  have hRefLt : s.refcount < 2 ^ 30 := hB
  have hOfNat : (UInt32.ofNat s.refcount).toNat = s.refcount :=
    u32_ofNat_toNat_of_lt (by omega)
  have hExclTrue : s.excl = true := by
    cases hx : s.excl
    · exfalso
      apply hExclBit
      apply u32_eq_of_toNat_eq
      apply Nat.eq_of_testBit_eq
      intro i
      rw [UInt32.toNat_and, Nat.testBit_and]
      have h0 : (0 : UInt32).toNat = 0 := rfl
      rw [h0, Nat.zero_testBit]
      simp only [encodeWord, hx, Bool.false_eq_true, ↓reduceIte,
        UInt32.toNat_or, hOfNat,
        ZC_SLOT_READY_BIT, ZC_SLOT_EXCL_BIT]
      rw [Nat.testBit_or, Nat.testBit_or]
      by_cases hi30 : i = 30
      · subst hi30
        have hr : (0x80000000 : Nat).testBit 30 = false := by decide
        have hz : (0 : Nat).testBit 30 = false := by decide
        have href : s.refcount.testBit 30 = false := Nat.testBit_lt_two_pow hRefLt
        cases s.tag <;> simp [hr, hz, href]
      · have he : (0x40000000 : Nat).testBit i = false := by
          have hpow : (0x40000000 : Nat) = 2 ^ 30 := by decide
          rw [hpow, Nat.testBit_two_pow]
          exact decide_eq_false (by omega)
        simp [he]
    · rfl
  have hRefZero : s.refcount = 0 := by
    by_cases hr : s.refcount = 0
    · exact hr
    · exfalso; exact hInv.mutex ⟨hExclTrue, by omega⟩
  simp only [encodeWord, hExclTrue, hRefZero, ↓reduceIte,
    ZC_SLOT_READY_BIT, ZC_SLOT_EXCL_BIT, ZC_SLOT_REF_MASK]
  cases s.tag <;> decide

end SlotExclStateMachine

/-! ============================================================================
## Axiom Audit (100% of ALL theorems audited; strictly <= {propext, Classical.choice, Quot.sound})
============================================================================ -/

-- Section 1 (13 theorems)
#print axioms u64_add_assoc
#print axioms u64_sub_add_eq_sub_sub
#print axioms u64_pairwise4_reassoc
#print axioms pairwise4Lanes_sum
#print axioms seqAddAcc_shift
#print axioms seqSubAcc_shift
#print axioms tailAddAcc_eq_seqAddAcc
#print axioms tailSubAcc_eq_seqSubAcc
#print axioms pairwise4_add_eq_seq_add
#print axioms pairwise4_dot_eq_seq_dot
#print axioms pairwise4_sub_eq_seq_sub
#print axioms u64_align4_mask_eq
#print axioms int_mod_2_64_pairwise4_step

-- Section 2 (8 theorems)
#print axioms subIv_bounds
#print axioms subIv_monotone
#print axioms subIv_farkas_bce_in_bounds
#print axioms subIv_farkas_bce_with_slack
#print axioms subIv_lomuto_01_bce
#print axioms subIv_post_loop_bound
#print axioms subIv_nonmonotone_negative_jump_breaks_lo
#print axioms subIv_superlinear_jump_breaks_hi

-- Section 3 (10 theorems)
#print axioms int_tdiv_pow2_eq_ediv_of_nonneg
#print axioms int_tdiv_pow2_eq_shiftRight_of_nonneg
#print axioms int_ediv_pow2_eq_shiftRight_of_nonneg
#print axioms int_tmod_pow2_eq_emod_of_nonneg
#print axioms int_tmod_pow2_eq_land_mask_of_nonneg
#print axioms nat_shiftRight_land_reconstruct
#print axioms signed_pow2_strength_reduction_sound
#print axioms signed_pow2_div_guard_necessary
#print axioms signed_pow2_mod_guard_necessary
#print axioms signed_pow2_neg_odd_always_differs

-- Section 4 (21 theorems: 4 helpers + 17 public)
#print axioms slotInitReady_inv
#print axioms slotInitFree_inv
#print axioms slotStep_preserves_inv
#print axioms slotStepStar_preserves_inv
#print axioms slot_reachable_mutual_exclusion
#print axioms unlock_excl_preserves_tag
#print axioms step_no_ready_resurrection
#print axioms trace_no_ready_resurrection
#print axioms buggy_unlock_store_resurrects_ready
#print axioms slot_release_no_underflow
#print axioms u32_eq_of_toNat_eq
#print axioms u32_ofNat_toNat_of_lt
#print axioms nat_testBit_mul_two_pow_add
#print axioms encodeWord_toNat
#print axioms encodeWord_acquire_shared
#print axioms encodeWord_release_shared
#print axioms encodeWord_lock_excl
#print axioms encodeWord_unlock_excl
#print axioms encodeWord_close_drain
#print axioms encodeWord_close_idle
#print axioms encodeWord_reachable_excl_mutex

end ZcvidCompilerPassesV2Cert
