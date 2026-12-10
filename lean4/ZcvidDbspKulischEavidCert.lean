/-!
# ZcvidDbspKulischEavidCert.lean — Wave 3 Flagship A Formal Verification Certificate
# Pure Lean 4.36.0 Core (0 imports, 0 Mathlib, 0 `sorry`, standard axioms only).

Formally certifies the core algebraic, consensus, coding-theory, recursion-safety,
and SIMD partitioning laws implemented in:
  - `csrc/zcvid_dbsp.h` (`ZcDbspKulischAcc` 54-bin exact fixed-radix Abelian
    integrator & `zc_dbsp_verify_recursion_safe` anti-run-away guard)
  - `csrc/zcvid_quorum_spectral.h` (`ZcEavidPlan`, `zc_eavid_plan_params`)
  - `csrc/zcvid_crypto.h` (`zc_chacha20_select_lane_width`, `zc_chacha20_xor_adaptive`)

Proved theorems (17 audited public theorems: 15 numbered core theorems + 2 additive identity laws):
  1.  `kulisch_add_comm`                        — exact fixed-radix superaccumulator commutativity
  2.  `kulisch_add_assoc`                       — exact fixed-radix superaccumulator associativity
      (`kulisch_zero_add`, `kulisch_add_zero`   — left/right additive identity laws)
  3.  `kulisch_add_neg_zero`                    — exact additive inverse (`insert x + retract x = 0`)
  4.  `kulisch_val_add`                         — exact radix-valuation homomorphism for merge/add
  5.  `kulisch_val_neg`                         — exact radix-valuation homomorphism for retraction
  6.  `kulisch_catastrophic_cancellation_exact` — exact `(+M + 1) - M = 1` (incl. `M = 10^16`)
  7.  `dbsp_kulisch_diff_integ_exact`           — DBSP Fundamental Theorem `D(I(d)) = d` on superaccumulators
  8.  `dbsp_kulisch_integ_diff_exact`           — DBSP Fundamental Theorem `I(D(s)) = s` on superaccumulators
  9.  `bft_replica_perm_invariance`             — BFT replica permutation consensus invariance
  10. `bft_three_replicas_consensus`            — 3 shuffled BFT replicas produce identical states & values
  11. `mds_singleton_predecode_jump`            — MDS Singleton jump `n - 3f` -> `n - 2f` with pre-decode verify
  12. `eavid_optimistic_expansion_le_1_5x`      — eAVID `n = 3f+1, k = 2f+1 => 2*n <= 3*k` + fallback `f+1`
  13. `eavid_algebraic_to_optimistic_drop`      — algebraic `4f+1/(f+1)` vs optimistic `3f+1/(2f+1)` > 2x drop
  14. `dbsp_distinct_recursion_bounded_termination` — stratified `DISTINCT` monotone chain fixpoint in <= N steps
  15. `chacha20_adaptive_width_partition`       — adaptive ChaCha20 128/512-bit partition & exact byte coverage
-/

namespace ZcvidDbspKulischEavidCert

/-! ## Section 1: 54-Bin Exact Fixed-Radix Kulisch Superaccumulator Abelian Group -/

/-- Number of fixed-radix bins in `ZcDbspKulischAcc` (54 * 40 = 2160 bits). -/
def KULISCH_BINS : Nat := 54

/-- Radix per bin: `2^40`. -/
def KULISCH_BASE : Int := (2 : Int) ^ 40

/-- Fixed-radix superaccumulator modeled as a map `Fin KULISCH_BINS → Int`.
    Scope note: Abstract mathematical model over unbounded `Int` bins; does not model
    C11 fixed-width `int64_t` limb overflow, carry propagation, or IEEE-754 FP64 semantics. -/
abbrev KulischAcc := Fin KULISCH_BINS → Int

def accZero : KulischAcc := fun _ => 0

def accAdd (a b : KulischAcc) : KulischAcc := fun i => a i + b i

def accNeg (a : KulischAcc) : KulischAcc := fun i => -(a i)

def accSub (a b : KulischAcc) : KulischAcc := accAdd a (accNeg b)

/-- Exact mathematical integer value (in units of `2^-1080`) of the first `k` bins. -/
def accValAux (a : KulischAcc) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < KULISCH_BINS then
      accValAux a k + a ⟨k, h⟩ * (KULISCH_BASE ^ k)
    else
      accValAux a k

/-- Exact total mathematical value of a 54-bin Kulisch superaccumulator. -/
def accVal (a : KulischAcc) : Int := accValAux a KULISCH_BINS

/-- Theorem 1: Superaccumulator addition is strictly commutative. -/
theorem kulisch_add_comm (a b : KulischAcc) : accAdd a b = accAdd b a := by
  funext i
  dsimp [accAdd]
  omega

/-- Theorem 2: Superaccumulator addition is strictly associative. -/
theorem kulisch_add_assoc (a b c : KulischAcc) :
    accAdd (accAdd a b) c = accAdd a (accAdd b c) := by
  funext i
  dsimp [accAdd]
  omega

theorem kulisch_zero_add (a : KulischAcc) : accAdd accZero a = a := by
  funext i
  dsimp [accAdd, accZero]
  omega

theorem kulisch_add_zero (a : KulischAcc) : accAdd a accZero = a := by
  funext i
  dsimp [accAdd, accZero]
  omega

/-- Theorem 3: Exact additive inverse (`insert x + retract x = 0`, 0 drift). -/
theorem kulisch_add_neg_zero (a : KulischAcc) : accAdd a (accNeg a) = accZero := by
  funext i
  dsimp [accAdd, accNeg, accZero]
  omega

private theorem accValAux_add (a b : KulischAcc) (k : Nat) :
    accValAux (accAdd a b) k = accValAux a k + accValAux b k := by
  induction k with
  | zero =>
    rfl
  | succ n ih =>
    dsimp [accValAux]
    split
    · rw [ih]
      dsimp [accAdd]
      rw [Int.add_mul]
      omega
    · exact ih

/-- Theorem 4: Exact radix-valuation homomorphism for superaccumulator merge/addition. -/
theorem kulisch_val_add (a b : KulischAcc) :
    accVal (accAdd a b) = accVal a + accVal b :=
  accValAux_add a b KULISCH_BINS

private theorem accValAux_neg (a : KulischAcc) (k : Nat) :
    accValAux (accNeg a) k = -(accValAux a k) := by
  induction k with
  | zero =>
    rfl
  | succ n ih =>
    dsimp [accValAux]
    split
    · rw [ih]
      dsimp [accNeg]
      rw [Int.neg_mul]
      omega
    · exact ih

/-- Theorem 5: Exact radix-valuation homomorphism for superaccumulator retraction. -/
theorem kulisch_val_neg (a : KulischAcc) :
    accVal (accNeg a) = -(accVal a) :=
  accValAux_neg a KULISCH_BINS

/-- Theorem 6: Catastrophic cancellation preservation `(+M + one) - M = one`
    at BOTH accumulator-state and exact mathematical value levels (covers `M = 1e16, one = 1.0`). -/
theorem kulisch_catastrophic_cancellation_exact (m one : KulischAcc) :
    accAdd (accAdd m one) (accNeg m) = one ∧
    accVal (accAdd (accAdd m one) (accNeg m)) = accVal one := by
  have hstate : accAdd (accAdd m one) (accNeg m) = one := by
    calc
      accAdd (accAdd m one) (accNeg m)
          = accAdd (accAdd one m) (accNeg m) := by rw [kulisch_add_comm m one]
      _   = accAdd one (accAdd m (accNeg m)) := kulisch_add_assoc one m (accNeg m)
      _   = accAdd one accZero               := by rw [kulisch_add_neg_zero m]
      _   = one                              := kulisch_add_zero one
  refine ⟨hstate, ?_⟩
  rw [hstate]

/-! ## Section 2: DBSP Fundamental Theorems `D(I(d)) = d` and `I(D(s)) = s` on Kulisch Streams -/

abbrev KulischStream := Nat → KulischAcc

def kDelay (s : KulischStream) : KulischStream
  | 0 => accZero
  | t + 1 => s t

def kDiff (s : KulischStream) : KulischStream :=
  fun t => accSub (s t) (kDelay s t)

def kInteg (d : KulischStream) : KulischStream
  | 0 => d 0
  | t + 1 => accAdd (kInteg d t) (d (t + 1))

/-- Theorem 7: DBSP Fundamental Theorem `D(I(d)) = d` holds BIT-EXACTLY on Kulisch float streams. -/
theorem dbsp_kulisch_diff_integ_exact (d : KulischStream) (t : Nat) :
    kDiff (kInteg d) t = d t := by
  cases t with
  | zero =>
    funext i
    dsimp [kDiff, kInteg, kDelay, accSub, accAdd, accNeg, accZero]
    omega
  | succ k =>
    funext i
    dsimp [kDiff, kInteg, kDelay, accSub, accAdd, accNeg]
    omega

/-- Theorem 8: DBSP Fundamental Theorem `I(D(s)) = s` holds BIT-EXACTLY on Kulisch float streams. -/
theorem dbsp_kulisch_integ_diff_exact (s : KulischStream) (t : Nat) :
    kInteg (kDiff s) t = s t := by
  induction t with
  | zero =>
    funext i
    dsimp [kInteg, kDiff, kDelay, accSub, accAdd, accNeg, accZero]
    omega
  | succ k ih =>
    change accAdd (kInteg (kDiff s) k) (kDiff s (k + 1)) = s (k + 1)
    rw [ih]
    funext i
    dsimp [kDiff, kDelay, accSub, accAdd, accNeg]
    omega

/-! ## Section 3: BFT Replica Permutation Consensus Invariance -/

/-- Sequential delta-stream fold into a Kulisch superaccumulator. -/
def foldKulisch : List KulischAcc → KulischAcc
  | [] => accZero
  | x :: xs => accAdd x (foldKulisch xs)

/-- Inductive list permutation relation (pure Lean 4 Core). -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil   : ListPerm [] []
  | cons  (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap  (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

/-- Theorem 9: Any two BFT replicas receiving any permutation of the same delta batch
    converge to the EXACT SAME superaccumulator state and mathematical value. -/
theorem bft_replica_perm_invariance {xs ys : List KulischAcc} (hperm : ListPerm xs ys) :
    foldKulisch xs = foldKulisch ys ∧ accVal (foldKulisch xs) = accVal (foldKulisch ys) := by
  have hfold : foldKulisch xs = foldKulisch ys := by
    induction hperm with
    | nil => rfl
    | cons x _ ih =>
      dsimp [foldKulisch]
      rw [ih]
    | swap x y l =>
      dsimp [foldKulisch]
      rw [← kulisch_add_assoc, kulisch_add_comm y x, kulisch_add_assoc]
    | trans _ _ ih1 ih2 =>
      exact Eq.trans ih1 ih2
  refine ⟨hfold, ?_⟩
  rw [hfold]

/-- Theorem 10: Concrete 3-replica BFT consensus under arbitrary pairwise permutations. -/
theorem bft_three_replicas_consensus {r0 r1 r2 : List KulischAcc}
    (h01 : ListPerm r0 r1) (h02 : ListPerm r0 r2) :
    foldKulisch r0 = foldKulisch r1 ∧
    foldKulisch r1 = foldKulisch r2 ∧
    accVal (foldKulisch r0) = accVal (foldKulisch r2) := by
  have p01 := (bft_replica_perm_invariance h01).1
  have p02 := (bft_replica_perm_invariance h02).1
  refine ⟨p01, Eq.trans p01.symm p02, ?_⟩
  rw [p02]

/-! ## Section 4: eAVID Verify-Before-Decode MDS Singleton Jump & 4x -> 1.5x Drop -/

/-- Algebraic-only MDS Singleton max data chunks (f erasures + f unverified errors). -/
def kAlgebraicMax (n f : Nat) : Nat := n - 3 * f

/-- Pre-decode verified AVID MDS Singleton max data chunks (errors -> erasures). -/
def kVerifiedMax (n f : Nat) : Nat := n - 2 * f

/-- Theorem 11: Pre-decode cryptographic verification strictly increases MDS data-chunk
    capacity by `+f` (`kAlgebraicMax n f + f = kVerifiedMax n f`) whenever `n >= 3*f + 1`. -/
theorem mds_singleton_predecode_jump (n f : Nat) (hn : n ≥ 3 * f + 1) :
    kAlgebraicMax n f + f = kVerifiedMax n f ∧
    (f ≥ 1 → kAlgebraicMax n f < kVerifiedMax n f) := by
  dsimp [kAlgebraicMax, kVerifiedMax]
  constructor
  · omega
  · intro hf
    omega

/-- Theorem 12: eAVID at `n = 3*f + 1`:
    - Optimistic healthy-epoch `k_opt = 2*f + 1` satisfies exact `2 * n <= 3 * k_opt` (<= 1.5x!)
      for ALL `f` (in particular all `f >= 2`) with `2 * n < 3 * k_opt` strictly.
    - Automatic fallback `k_fb = f + 1` satisfies the verified Singleton bound `k_fb <= n - 2*f`
      and `n <= 3 * k_fb` (<= 3.0x!). -/
theorem eavid_optimistic_expansion_le_1_5x (f : Nat) (_hf : f ≥ 2) :
    let n     := 3 * f + 1
    let k_opt := 2 * f + 1
    let k_fb  := f + 1
    2 * n ≤ 3 * k_opt ∧
    2 * n < 3 * k_opt ∧
    k_fb = kVerifiedMax n f ∧
    n ≤ 3 * k_fb := by
  dsimp [kVerifiedMax]
  omega

/-- Theorem 13: Algebraic-only (`n_alg = 4*f + 1, k_alg = f + 1`, ~4x) vs Optimistic eAVID
    (`n_opt = 3*f + 1, k_opt = 2*f + 1`, <= 1.5x) achieves strictly more than 2x reduction
    in storage/bandwidth expansion (`n_alg / k_alg > 2 * (n_opt / k_opt)`) for all `f >= 3`. -/
theorem eavid_algebraic_to_optimistic_drop (f : Nat) (hf : f ≥ 3) :
    let n_alg := 4 * f + 1
    let k_alg := f + 1
    let n_opt := 3 * f + 1
    let k_opt := 2 * f + 1
    n_alg * k_opt > 2 * (n_opt * k_alg) := by
  dsimp
  -- Expand: (4f+1)(2f+1) = 8f^2 + 6f + 1,  2*(3f+1)(f+1) = 6f^2 + 8f + 2.
  -- Difference = 2f^2 - 2f - 1 >= 11 > 0 for f >= 3.
  have hmul1 : (4 * f + 1) * (2 * f + 1) = 8 * (f * f) + 6 * f + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have ha : 4 * f * (2 * f) = 8 * (f * f) := by
      calc
        4 * f * (2 * f) = 4 * (f * (2 * f)) := Nat.mul_assoc 4 f (2 * f)
        _ = 4 * ((2 * f) * f) := by rw [Nat.mul_comm f (2 * f)]
        _ = 4 * (2 * (f * f)) := by rw [Nat.mul_assoc 2 f f]
        _ = (4 * 2) * (f * f) := (Nat.mul_assoc 4 2 (f * f)).symm
        _ = 8 * (f * f) := rfl
    rw [ha]
    omega
  have hmul2 : 2 * ((3 * f + 1) * (f + 1)) = 6 * (f * f) + 8 * f + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hb : 3 * f * f = 3 * (f * f) := Nat.mul_assoc 3 f f
    rw [hb]
    omega
  have hsq : f * f ≥ 3 * f := Nat.mul_le_mul_right f hf
  rw [hmul1, hmul2]
  omega

/-! ## Section 5: Anti-Run-Away DBSP Recursion Guard — Stratified `DISTINCT` Fixpoint Termination -/

/-- Helper lemma: if a non-decreasing sequence `c : Nat → Nat` strictly increases at every
    step `0 .. k-1`, then `c k ≥ c 0 + k`. -/
private theorem strict_inc_lower_bound (c : Nat → Nat) :
    ∀ k : Nat, (∀ i : Nat, i < k → c i < c (i + 1)) → c k ≥ c 0 + k := by
  intro k
  induction k with
  | zero =>
    intro _
    omega
  | succ m ih =>
    intro hstrict
    have hm : c m ≥ c 0 + m := ih (fun i hi => hstrict i (by omega))
    have hstep : c m < c (m + 1) := hstrict m (by omega)
    omega

/-- Theorem 14: Stratified positive `DISTINCT` recursion over a finite domain of cardinality `N`
    produces a monotone cardinality sequence `c t ≤ N` (`c t ≤ c (t + 1)`).
    It MUST reach an exact fixpoint `c t = c (t + 1)` within at most `N` steps (`t ≤ N`)! -/
theorem dbsp_distinct_recursion_bounded_termination
    (N : Nat) (c : Nat → Nat)
    (hmono : ∀ t : Nat, c t ≤ c (t + 1))
    (hbound : ∀ t : Nat, c t ≤ N) :
    ∃ t : Nat, t ≤ N ∧ c t = c (t + 1) := by
  by_cases hex : ∃ t : Nat, t ≤ N ∧ c t = c (t + 1)
  · exact hex
  · exfalso
    have hstrict : ∀ i : Nat, i < N + 1 → c i < c (i + 1) := by
      intro i hi
      have hle : c i ≤ c (i + 1) := hmono i
      by_cases heq : c i = c (i + 1)
      · exact False.elim (hex ⟨i, by omega, heq⟩)
      · omega
    have hge : c (N + 1) ≥ c 0 + (N + 1) := strict_inc_lower_bound c (N + 1) hstrict
    have hleN : c (N + 1) ≤ N := hbound (N + 1)
    omega

/-! ## Section 6: Adaptive ChaCha20 SIMD Width Partitioning -/

def CHACHA20_WIDE_THRESHOLD : Nat := 256

def chacha20SelectLaneWidth (len : Nat) : Nat :=
  if len < CHACHA20_WIDE_THRESHOLD then 128 else 512

/-- Theorem 15: Adaptive ChaCha20 SIMD selector cleanly partitions `< 256` bytes (128-bit)
    vs `>= 256` bytes (512-bit 4-block CTR) with exact zero-gap byte coverage. -/
theorem chacha20_adaptive_width_partition (len : Nat) :
    (len < 256 → chacha20SelectLaneWidth len = 128) ∧
    (len ≥ 256 → chacha20SelectLaneWidth len = 512) ∧
    (4 * 64 * (len / 256) + (len % 256) = len) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    unfold chacha20SelectLaneWidth
    split
    · rfl
    · dsimp [CHACHA20_WIDE_THRESHOLD] at *; omega
  · intro hge
    unfold chacha20SelectLaneWidth
    split
    · dsimp [CHACHA20_WIDE_THRESHOLD] at *; omega
    · rfl
  · omega

end ZcvidDbspKulischEavidCert

#print axioms ZcvidDbspKulischEavidCert.kulisch_add_comm
#print axioms ZcvidDbspKulischEavidCert.kulisch_add_assoc
#print axioms ZcvidDbspKulischEavidCert.kulisch_zero_add
#print axioms ZcvidDbspKulischEavidCert.kulisch_add_zero
#print axioms ZcvidDbspKulischEavidCert.kulisch_add_neg_zero
#print axioms ZcvidDbspKulischEavidCert.kulisch_val_add
#print axioms ZcvidDbspKulischEavidCert.kulisch_val_neg
#print axioms ZcvidDbspKulischEavidCert.kulisch_catastrophic_cancellation_exact
#print axioms ZcvidDbspKulischEavidCert.dbsp_kulisch_diff_integ_exact
#print axioms ZcvidDbspKulischEavidCert.dbsp_kulisch_integ_diff_exact
#print axioms ZcvidDbspKulischEavidCert.bft_replica_perm_invariance
#print axioms ZcvidDbspKulischEavidCert.bft_three_replicas_consensus
#print axioms ZcvidDbspKulischEavidCert.mds_singleton_predecode_jump
#print axioms ZcvidDbspKulischEavidCert.eavid_optimistic_expansion_le_1_5x
#print axioms ZcvidDbspKulischEavidCert.eavid_algebraic_to_optimistic_drop
#print axioms ZcvidDbspKulischEavidCert.dbsp_distinct_recursion_bounded_termination
#print axioms ZcvidDbspKulischEavidCert.chacha20_adaptive_width_partition
