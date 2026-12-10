/-
  ZcrudpMultipathFec.lean — Problem #3: Multi-Path Joint Cauchy FEC Splitting

  Pure Lean 4.36.0 Core (zero Mathlib).
  Proves all 4 theorems specified for Problem #3:
    1. Joint Cauchy MDS dominance over 2x duplication (recovery for |L1| + |L2| <= R
       vs 2x duplication failure when L1 \cap L2 != \emptyset, plus constructive explicit
       counterexample for every K >= 3 where Joint Cauchy sends K + 2 < 2K packets
       and succeeds while 2x duplication sends 2K packets and fails).
    2. Arrival monotonicity under non-negative arrival PMFs (adding a packet on Path 1
       or Path 2 never increases P_miss, both for general non-negative PMFs under packet
       addition and for the common-shock Z in {0, 1} binomial mixture).
    3. Deadline feasibility soundness (N_m <= N_m^max -> 10^6 * N_m * B_pkt <= (D - d_m) * C_m
       for D > d_m, and N_m^max = 0 when D <= d_m).
    4. Split conservation (k1 + k2 = K, k1 + r1 = N1, k2 + r2 = N2,
       (k1 + r1) + (k2 + r2) = K + R, r1 + r2 = R, and < 2K when R < K).
-/

namespace ZcrudpMultipathFec

/-! ## 1. Joint Cauchy MDS Dominance over 2x Duplication -/

/-- Count how many indices in `[0, n)` are marked lost by mask `L`. -/
def countLossesNat (L : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countLossesNat L n + if L n then 1 else 0

/-- 2x duplication recovers a K-packet block iff no source index `i < K`
    is lost on both paths simultaneously (`L1 ∩ L2 = ∅`). -/
def dup2xRecovers (K : Nat) (L1 L2 : Nat → Bool) : Prop :=
  ∀ i : Nat, i < K → L1 i = false ∨ L2 i = false

/-- Joint (K, R) MDS recovery condition: surviving packets `(K + R) - (l1 + l2)`
    are at least `K`. -/
def jointMdsRecovers (K R l1 l2 : Nat) : Prop :=
  l1 + l2 ≤ K + R ∧ K ≤ (K + R) - (l1 + l2)

theorem joint_cauchy_mds_recovers (K R l1 l2 : Nat) (h : l1 + l2 ≤ R) :
    jointMdsRecovers K R l1 l2 := by
  constructor <;> omega

theorem dup2x_fails_of_intersection (K : Nat) (L1 L2 : Nat → Bool)
    (hex : ∃ i : Nat, i < K ∧ L1 i = true ∧ L2 i = true) :
    ¬ dup2xRecovers K L1 L2 := by
  intro hrec
  rcases hex with ⟨i, hi, h1, h2⟩
  rcases hrec i hi with h1f | h2f
  · rw [h1] at h1f
    exact Bool.noConfusion h1f
  · rw [h2] at h2f
    exact Bool.noConfusion h2f

/-- General dominance theorem: whenever `l1 + l2 ≤ R` and `L1 ∩ L2 ≠ ∅` on `[0, K)`,
    Joint Cauchy (K, R) recovers while 2x duplication fails; if `R < K`, Joint Cauchy
    also sends strictly fewer packets than 2x duplication (`K + R < 2 * K`). -/
theorem joint_cauchy_dominates_dup2x (K R l1 l2 : Nat)
    (L1 L2 : Nat → Bool)
    (hle : l1 + l2 ≤ R)
    (hr : R < K)
    (hex : ∃ i : Nat, i < K ∧ L1 i = true ∧ L2 i = true) :
    jointMdsRecovers K R l1 l2 ∧ ¬ dup2xRecovers K L1 L2 ∧ K + R < 2 * K := by
  refine ⟨joint_cauchy_mds_recovers K R l1 l2 hle, dup2x_fails_of_intersection K L1 L2 hex, ?_⟩
  omega

/-- Helper lemma: loss mask `{0}` has loss count `1` for any `n ≥ 1`. -/
theorem countLosses_singleton_zero (n : Nat) (hn : 1 ≤ n) :
    countLossesNat (fun i => decide (i = 0)) n = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [countLossesNat]
    · have hm1 : 1 ≤ m := by omega
      have hne : decide (m = 0) = false := by
        simp [hm]
      simp [countLossesNat, ih hm1, hne]

/-- Constructive explicit counterexample for every `K ≥ 3`:
    With `R = 2`, Joint Cauchy sends `K + 2 < 2 * K` packets. Under the loss
    pattern losing source index `0` on both paths (`L1 = {0}`, `L2 = {0}`),
    `|L1| + |L2| = 1 + 1 = 2 ≤ R` so Joint Cauchy recovers, whereas 2x duplication
    loses packet `0` on both paths and fails despite sending `2 * K` packets. -/
theorem constructive_cauchy_beats_dup2x (K : Nat) (hK : 3 ≤ K) :
    let R := 2
    let L1 : Nat → Bool := fun i => decide (i = 0)
    let L2 : Nat → Bool := fun i => decide (i = 0)
    K + R < 2 * K ∧
    countLossesNat L1 K + countLossesNat L2 K ≤ R ∧
    jointMdsRecovers K R (countLossesNat L1 K) (countLossesNat L2 K) ∧
    ¬ dup2xRecovers K L1 L2 := by
  intro R L1 L2
  have hK1 : 1 ≤ K := by omega
  have hc1 : countLossesNat L1 K = 1 := countLosses_singleton_zero K hK1
  have hc2 : countLossesNat L2 K = 1 := countLosses_singleton_zero K hK1
  have hsum : countLossesNat L1 K + countLossesNat L2 K ≤ R := by
    omega
  have hlt : K + R < 2 * K := by omega
  have hrec : jointMdsRecovers K R (countLossesNat L1 K) (countLossesNat L2 K) :=
    joint_cauchy_mds_recovers K R (countLossesNat L1 K) (countLossesNat L2 K) hsum
  have hfail : ¬ dup2xRecovers K L1 L2 := by
    apply dup2x_fails_of_intersection
    refine ⟨0, by omega, ?_, ?_⟩ <;> simp [L1, L2]
  exact ⟨hlt, hsum, hrec, hfail⟩


/-! ## 2. Arrival Monotonicity under Non-Negative Arrival PMFs -/

/-- Sum `∑_{i = 0}^{n - 1} f i`. -/
def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_nonneg (f : Nat → Int) (hf : ∀ i, 0 ≤ f i) (n : Nat) :
    0 ≤ sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have hm := hf m
    omega

theorem sumRange_le (f g : Nat → Int) (hfg : ∀ i, f i ≤ g i) (n : Nat) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have hm := hfg m
    omega

theorem sumRange_add (f g : Nat → Int) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.mul_add]

theorem sumRange_shift (f : Nat → Int) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    change sumRange f (m + 1) + f (m + 1) = f 0 + (sumRange (fun i => f (i + 1)) m + f (m + 1))
    rw [ih]
    omega

/-- Conditional miss mass given `a1` arrivals on Path 1 and up to `N2` arrivals on Path 2:
    `∑_{a2 = 0}^{N2} 1_{[a1 + a2 < K]} * P2(a2)`. -/
def missCond2 (K : Nat) (P2 : Nat → Int) (N2 a1 : Nat) : Int :=
  sumRange (fun a2 => if a1 + a2 < K then P2 a2 else 0) (N2 + 1)

theorem missCond2_nonneg (K : Nat) (P2 : Nat → Int) (hP2 : ∀ a, 0 ≤ P2 a)
    (N2 a1 : Nat) : 0 ≤ missCond2 K P2 N2 a1 := by
  apply sumRange_nonneg
  intro a2
  by_cases h : a1 + a2 < K
  · simp [h, hP2 a2]
  · simp [h]

theorem missCond2_antitone_left (K : Nat) (P2 : Nat → Int) (hP2 : ∀ a, 0 ≤ P2 a)
    (N2 a1 : Nat) : missCond2 K P2 N2 (a1 + 1) ≤ missCond2 K P2 N2 a1 := by
  apply sumRange_le
  intro a2
  by_cases h1 : a1 + 1 + a2 < K
  · have h0 : a1 + a2 < K := by omega
    simp [h1, h0]
  · by_cases h0 : a1 + a2 < K
    · simp [h1, h0, hP2 a2]
    · simp [h1, h0]

/-- Joint miss mass `∑_{a1 = 0}^{N1} ∑_{a2 = 0}^{N2} 1_{[a1 + a2 < K]} P1(a1) P2(a2)`. -/
def missPair (K : Nat) (P1 P2 : Nat → Int) (N1 N2 : Nat) : Int :=
  sumRange (fun a1 => P1 a1 * missCond2 K P2 N2 a1) (N1 + 1)

/-- Conditional miss mass given `a2` arrivals on Path 2 and up to `N1` arrivals on Path 1. -/
def missCond1 (K : Nat) (P1 : Nat → Int) (N1 a2 : Nat) : Int :=
  sumRange (fun a1 => if a1 + a2 < K then P1 a1 else 0) (N1 + 1)

theorem missCond1_nonneg (K : Nat) (P1 : Nat → Int) (hP1 : ∀ a, 0 ≤ P1 a)
    (N1 a2 : Nat) : 0 ≤ missCond1 K P1 N1 a2 := by
  apply sumRange_nonneg
  intro a1
  by_cases h : a1 + a2 < K
  · simp [h, hP1 a1]
  · simp [h]

theorem missCond1_antitone_right (K : Nat) (P1 : Nat → Int) (hP1 : ∀ a, 0 ≤ P1 a)
    (N1 a2 : Nat) : missCond1 K P1 N1 (a2 + 1) ≤ missCond1 K P1 N1 a2 := by
  apply sumRange_le
  intro a1
  by_cases h1 : a1 + (a2 + 1) < K
  · have h0 : a1 + a2 < K := by omega
    simp [h1, h0]
  · by_cases h0 : a1 + a2 < K
    · simp [h1, h0, hP1 a1]
    · simp [h1, h0]

theorem sumRange_swap (f : Nat → Nat → Int) (n m : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) m) n =
    sumRange (fun j => sumRange (fun i => f i j) n) m := by
  induction n with
  | zero =>
    simp only [sumRange]
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [sumRange]
      rw [← ih]
      rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem missPair_comm (K : Nat) (P1 P2 : Nat → Int) (N1 N2 : Nat) :
    missPair K P1 P2 N1 N2 = missPair K P2 P1 N2 N1 := by
  unfold missPair missCond2
  have h1 :
      sumRange (fun a1 => P1 a1 * sumRange (fun a2 => if a1 + a2 < K then P2 a2 else 0) (N2 + 1)) (N1 + 1) =
      sumRange (fun a1 => sumRange (fun a2 => P1 a1 * (if a1 + a2 < K then P2 a2 else 0)) (N2 + 1)) (N1 + 1) := by
    apply congrArg (fun g => sumRange g (N1 + 1))
    funext a1
    rw [← sumRange_mul_left]
  have h2 :
      sumRange (fun a2 => P2 a2 * sumRange (fun a1 => if a2 + a1 < K then P1 a1 else 0) (N1 + 1)) (N2 + 1) =
      sumRange (fun a2 => sumRange (fun a1 => P2 a2 * (if a2 + a1 < K then P1 a1 else 0)) (N1 + 1)) (N2 + 1) := by
    apply congrArg (fun g => sumRange g (N2 + 1))
    funext a2
    rw [← sumRange_mul_left]
  rw [h1, h2, sumRange_swap]
  apply congrArg (fun g => sumRange g (N2 + 1))
  funext a2
  apply congrArg (fun g => sumRange g (N1 + 1))
  funext a1
  by_cases hlt : a1 + a2 < K
  · have hlt' : a2 + a1 < K := by omega
    simp [hlt, hlt', Int.mul_comm]
  · have hlt' : ¬ (a2 + a1 < K) := by omega
    simp [hlt, hlt']

/-- One-packet Bernoulli arrival convolution step on a path PMF:
    `lossW` is the loss probability weight, `arrW` is the arrival probability weight. -/
def stepArrivalPMF (arrW lossW : Int) (P : Nat → Int) : Nat → Int
  | 0 => lossW * P 0
  | a + 1 => lossW * P (a + 1) + arrW * P a

theorem stepArrivalPMF_nonneg (arrW lossW : Int) (harr : 0 ≤ arrW) (hloss : 0 ≤ lossW)
    (P : Nat → Int) (hP : ∀ a, 0 ≤ P a) :
    ∀ a, 0 ≤ stepArrivalPMF arrW lossW P a := by
  intro a
  cases a with
  | zero =>
    simp only [stepArrivalPMF]
    exact Int.mul_nonneg hloss (hP 0)
  | succ k =>
    simp only [stepArrivalPMF]
    exact Int.add_nonneg (Int.mul_nonneg hloss (hP (k + 1))) (Int.mul_nonneg harr (hP k))

/-- Core monotonicity step on Path 1 for ANY non-negative arrival PMFs `P1, P2`
    with `P1 (N1 + 1) = 0`: adding one packet with weights `(arrW, lossW) ≥ 0`
    yields `missPair` at most `(lossW + arrW) * missPair`. -/
theorem missPair_step_mono_left (K : Nat) (arrW lossW : Int)
    (harr : 0 ≤ arrW) (_hloss : 0 ≤ lossW)
    (P1 P2 : Nat → Int) (hP1 : ∀ a, 0 ≤ P1 a) (hP2 : ∀ a, 0 ≤ P2 a)
    (N1 N2 : Nat) (hsupp : P1 (N1 + 1) = 0) :
    missPair K (stepArrivalPMF arrW lossW P1) P2 (N1 + 1) N2 ≤
    (lossW + arrW) * missPair K P1 P2 N1 N2 := by
  unfold missPair
  rw [sumRange_shift]
  have hzero :
      stepArrivalPMF arrW lossW P1 0 * missCond2 K P2 N2 0 =
      lossW * (P1 0 * missCond2 K P2 N2 0) := by
    simp [stepArrivalPMF, Int.mul_assoc]
  have hsucc :
      sumRange (fun i => stepArrivalPMF arrW lossW P1 (i + 1) * missCond2 K P2 N2 (i + 1))
        (N1 + 1) =
      sumRange (fun i =>
        lossW * (P1 (i + 1) * missCond2 K P2 N2 (i + 1)) +
        arrW * (P1 i * missCond2 K P2 N2 (i + 1))) (N1 + 1) := by
    congr 1
    funext i
    simp [stepArrivalPMF, Int.add_mul, Int.mul_assoc]
  rw [hzero, hsucc, sumRange_add, sumRange_mul_left, sumRange_mul_left]
  have hlossTerm :
      lossW * (P1 0 * missCond2 K P2 N2 0) +
      lossW * sumRange (fun i => P1 (i + 1) * missCond2 K P2 N2 (i + 1)) (N1 + 1) =
      lossW * sumRange (fun a1 => P1 a1 * missCond2 K P2 N2 a1) (N1 + 1) := by
    have hshift := sumRange_shift (fun a1 => P1 a1 * missCond2 K P2 N2 a1) (N1 + 1)
    have hlast : sumRange (fun a1 => P1 a1 * missCond2 K P2 N2 a1) (N1 + 2) =
        sumRange (fun a1 => P1 a1 * missCond2 K P2 N2 a1) (N1 + 1) := by
      simp [sumRange, hsupp]
    rw [hlast] at hshift
    rw [← Int.mul_add, ← hshift]
  have harrBound :
      sumRange (fun i => P1 i * missCond2 K P2 N2 (i + 1)) (N1 + 1) ≤
      sumRange (fun i => P1 i * missCond2 K P2 N2 i) (N1 + 1) := by
    apply sumRange_le
    intro i
    exact Int.mul_le_mul_of_nonneg_left (missCond2_antitone_left K P2 hP2 N2 i) (hP1 i)
  have harrMul :
      arrW * sumRange (fun i => P1 i * missCond2 K P2 N2 (i + 1)) (N1 + 1) ≤
      arrW * sumRange (fun i => P1 i * missCond2 K P2 N2 i) (N1 + 1) :=
    Int.mul_le_mul_of_nonneg_left harrBound harr
  have hcomb :
      lossW * (P1 0 * missCond2 K P2 N2 0) +
      (lossW * sumRange (fun i => P1 (i + 1) * missCond2 K P2 N2 (i + 1)) (N1 + 1) +
       arrW * sumRange (fun i => P1 i * missCond2 K P2 N2 (i + 1)) (N1 + 1)) =
      (lossW * (P1 0 * missCond2 K P2 N2 0) +
       lossW * sumRange (fun i => P1 (i + 1) * missCond2 K P2 N2 (i + 1)) (N1 + 1)) +
      arrW * sumRange (fun i => P1 i * missCond2 K P2 N2 (i + 1)) (N1 + 1) := by
    omega
  rw [hcomb, hlossTerm, Int.add_mul]
  exact Int.add_le_add_left harrMul _

/-- Symmetric monotonicity step on Path 2. -/
theorem missPair_step_mono_right (K : Nat) (arrW lossW : Int)
    (harr : 0 ≤ arrW) (hloss : 0 ≤ lossW)
    (P1 P2 : Nat → Int) (hP1 : ∀ a, 0 ≤ P1 a) (hP2 : ∀ a, 0 ≤ P2 a)
    (N1 N2 : Nat) (hsupp : P2 (N2 + 1) = 0) :
    missPair K P1 (stepArrivalPMF arrW lossW P2) N1 (N2 + 1) ≤
    (lossW + arrW) * missPair K P1 P2 N1 N2 := by
  rw [missPair_comm, missPair_comm K P1 P2 N1 N2]
  exact missPair_step_mono_left K arrW lossW harr hloss P2 P1 hP2 hP1 N2 N1 hsupp

/-- Exact unnormalized binomial arrival PMF for `n` transmissions. -/
def binomPMF (arrW lossW : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, a => stepArrivalPMF arrW lossW (binomPMF arrW lossW n) a

theorem binomPMF_nonneg (arrW lossW : Int) (harr : 0 ≤ arrW) (hloss : 0 ≤ lossW) :
    ∀ n a, 0 ≤ binomPMF arrW lossW n a := by
  intro n
  induction n with
  | zero =>
    intro a
    cases a with
    | zero => simp [binomPMF]
    | succ k => simp [binomPMF]
  | succ m ih =>
    intro a
    exact stepArrivalPMF_nonneg arrW lossW harr hloss (binomPMF arrW lossW m) ih a

theorem binomPMF_support (arrW lossW : Int) :
    ∀ n a, n < a → binomPMF arrW lossW n a = 0 := by
  intro n
  induction n with
  | zero =>
    intro a ha
    cases a with
    | zero => omega
    | succ k => simp [binomPMF]
  | succ m ih =>
    intro a ha
    cases a with
    | zero => omega
    | succ k =>
      simp only [binomPMF, stepArrivalPMF]
      have hk1 : m < k + 1 := by omega
      have hk0 : m < k := by omega
      rw [ih (k + 1) hk1, ih k hk0]
      simp

/-- Common-shock Z ∈ {0, 1} mixture miss numerator (scaled by `S^(N1 + N2)`). -/
def commonShockMiss (K : Nat) (pi0 pi1 : Int)
    (arr10 loss10 arr11 loss11 arr20 loss20 arr21 loss21 : Int)
    (N1 N2 : Nat) : Int :=
  pi0 * missPair K (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2) N1 N2 +
  pi1 * missPair K (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2) N1 N2

theorem commonShockMiss_mono_left (K : Nat) (S pi0 pi1 : Int)
    (hpi0 : 0 ≤ pi0) (hpi1 : 0 ≤ pi1)
    (arr10 loss10 arr11 loss11 arr20 loss20 arr21 loss21 : Int)
    (ha10 : 0 ≤ arr10) (hl10 : 0 ≤ loss10) (hs10 : loss10 + arr10 = S)
    (ha11 : 0 ≤ arr11) (hl11 : 0 ≤ loss11) (hs11 : loss11 + arr11 = S)
    (ha20 : 0 ≤ arr20) (hl20 : 0 ≤ loss20)
    (ha21 : 0 ≤ arr21) (hl21 : 0 ≤ loss21)
    (N1 N2 : Nat) :
    commonShockMiss K pi0 pi1 arr10 loss10 arr11 loss11 arr20 loss20 arr21 loss21 (N1 + 1) N2 ≤
    S * commonShockMiss K pi0 pi1 arr10 loss10 arr11 loss11 arr20 loss20 arr21 loss21 N1 N2 := by
  unfold commonShockMiss
  have h0 :
      missPair K (binomPMF arr10 loss10 (N1 + 1)) (binomPMF arr20 loss20 N2) (N1 + 1) N2 ≤
      S * missPair K (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2) N1 N2 := by
    rw [← hs10]
    exact missPair_step_mono_left K arr10 loss10 ha10 hl10
      (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2)
      (binomPMF_nonneg arr10 loss10 ha10 hl10 N1)
      (binomPMF_nonneg arr20 loss20 ha20 hl20 N2)
      N1 N2 (binomPMF_support arr10 loss10 N1 (N1 + 1) (by omega))
  have h1 :
      missPair K (binomPMF arr11 loss11 (N1 + 1)) (binomPMF arr21 loss21 N2) (N1 + 1) N2 ≤
      S * missPair K (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2) N1 N2 := by
    rw [← hs11]
    exact missPair_step_mono_left K arr11 loss11 ha11 hl11
      (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2)
      (binomPMF_nonneg arr11 loss11 ha11 hl11 N1)
      (binomPMF_nonneg arr21 loss21 ha21 hl21 N2)
      N1 N2 (binomPMF_support arr11 loss11 N1 (N1 + 1) (by omega))
  have hp0 := Int.mul_le_mul_of_nonneg_left h0 hpi0
  have hp1 := Int.mul_le_mul_of_nonneg_left h1 hpi1
  have hsum := Int.add_le_add hp0 hp1
  have hmul0 : pi0 * (S * missPair K (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2) N1 N2) =
      S * (pi0 * missPair K (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2) N1 N2) := by
    rw [← Int.mul_assoc, Int.mul_comm pi0 S, Int.mul_assoc]
  have hmul1 : pi1 * (S * missPair K (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2) N1 N2) =
      S * (pi1 * missPair K (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2) N1 N2) := by
    rw [← Int.mul_assoc, Int.mul_comm pi1 S, Int.mul_assoc]
  rw [hmul0, hmul1, ← Int.mul_add] at hsum
  exact hsum

theorem commonShockMiss_mono_right (K : Nat) (S pi0 pi1 : Int)
    (hpi0 : 0 ≤ pi0) (hpi1 : 0 ≤ pi1)
    (arr10 loss10 arr11 loss11 arr20 loss20 arr21 loss21 : Int)
    (ha10 : 0 ≤ arr10) (hl10 : 0 ≤ loss10)
    (ha11 : 0 ≤ arr11) (hl11 : 0 ≤ loss11)
    (ha20 : 0 ≤ arr20) (hl20 : 0 ≤ loss20) (hs20 : loss20 + arr20 = S)
    (ha21 : 0 ≤ arr21) (hl21 : 0 ≤ loss21) (hs21 : loss21 + arr21 = S)
    (N1 N2 : Nat) :
    commonShockMiss K pi0 pi1 arr10 loss10 arr11 loss11 arr20 loss20 arr21 loss21 N1 (N2 + 1) ≤
    S * commonShockMiss K pi0 pi1 arr10 loss10 arr11 loss11 arr20 loss20 arr21 loss21 N1 N2 := by
  unfold commonShockMiss
  have h0 :
      missPair K (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 (N2 + 1)) N1 (N2 + 1) ≤
      S * missPair K (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2) N1 N2 := by
    rw [← hs20]
    exact missPair_step_mono_right K arr20 loss20 ha20 hl20
      (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2)
      (binomPMF_nonneg arr10 loss10 ha10 hl10 N1)
      (binomPMF_nonneg arr20 loss20 ha20 hl20 N2)
      N1 N2 (binomPMF_support arr20 loss20 N2 (N2 + 1) (by omega))
  have h1 :
      missPair K (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 (N2 + 1)) N1 (N2 + 1) ≤
      S * missPair K (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2) N1 N2 := by
    rw [← hs21]
    exact missPair_step_mono_right K arr21 loss21 ha21 hl21
      (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2)
      (binomPMF_nonneg arr11 loss11 ha11 hl11 N1)
      (binomPMF_nonneg arr21 loss21 ha21 hl21 N2)
      N1 N2 (binomPMF_support arr21 loss21 N2 (N2 + 1) (by omega))
  have hp0 := Int.mul_le_mul_of_nonneg_left h0 hpi0
  have hp1 := Int.mul_le_mul_of_nonneg_left h1 hpi1
  have hsum := Int.add_le_add hp0 hp1
  have hmul0 : pi0 * (S * missPair K (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2) N1 N2) =
      S * (pi0 * missPair K (binomPMF arr10 loss10 N1) (binomPMF arr20 loss20 N2) N1 N2) := by
    rw [← Int.mul_assoc, Int.mul_comm pi0 S, Int.mul_assoc]
  have hmul1 : pi1 * (S * missPair K (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2) N1 N2) =
      S * (pi1 * missPair K (binomPMF arr11 loss11 N1) (binomPMF arr21 loss21 N2) N1 N2) := by
    rw [← Int.mul_assoc, Int.mul_comm pi1 S, Int.mul_assoc]
  rw [hmul0, hmul1, ← Int.mul_add] at hsum
  exact hsum


/-! ## 3. Deadline Feasibility Soundness -/

/-- Exact integer deadline capacity `N_m^max` for path `m`. -/
def deadlineCap (D d_m C_m B_pkt : Nat) : Nat :=
  if D ≤ d_m ∨ B_pkt = 0 then 0 else ((D - d_m) * C_m) / (1000000 * B_pkt)

theorem deadlineCap_zero_of_late (D d_m C_m B_pkt : Nat) (h : D ≤ d_m) :
    deadlineCap D d_m C_m B_pkt = 0 := by
  simp [deadlineCap, h]

theorem deadline_feasibility_sound (D d_m C_m B_pkt N_m : Nat)
    (hD : d_m < D) (hB : 0 < B_pkt) (hN : N_m ≤ deadlineCap D d_m C_m B_pkt) :
    1000000 * N_m * B_pkt ≤ (D - d_m) * C_m := by
  have hnot : ¬ (D ≤ d_m ∨ B_pkt = 0) := by omega
  simp only [deadlineCap, hnot, ↓reduceIte] at hN
  have h1 : N_m * (1000000 * B_pkt) ≤
      (((D - d_m) * C_m) / (1000000 * B_pkt)) * (1000000 * B_pkt) :=
    Nat.mul_le_mul_right (1000000 * B_pkt) hN
  have h2 : (((D - d_m) * C_m) / (1000000 * B_pkt)) * (1000000 * B_pkt) ≤ (D - d_m) * C_m :=
    Nat.div_mul_le_self ((D - d_m) * C_m) (1000000 * B_pkt)
  have h3 : 1000000 * N_m * B_pkt = N_m * (1000000 * B_pkt) := by
    rw [Nat.mul_comm 1000000 N_m, Nat.mul_assoc]
  rw [h3]
  exact Nat.le_trans h1 h2


/-! ## 4. Split Conservation -/

/-- Deterministic systematic lower-delay-first assignment `(k1, r1, k2, r2)`. -/
def assignSplit (K N1 N2 d1 d2 : Nat) : Nat × Nat × Nat × Nat :=
  if d1 ≤ d2 then
    let k1 := min K N1
    let r1 := N1 - k1
    let k2 := K - k1
    let r2 := N2 - k2
    (k1, r1, k2, r2)
  else
    let k2 := min K N2
    let r2 := N2 - k2
    let k1 := K - k2
    let r1 := N1 - k1
    (k1, r1, k2, r2)

theorem split_conservation (K R N1 N2 d1 d2 : Nat)
    (hfeas : K ≤ N1 + N2) (htot : N1 + N2 = K + R) :
    let res := assignSplit K N1 N2 d1 d2
    let k1 := res.1
    let r1 := res.2.1
    let k2 := res.2.2.1
    let r2 := res.2.2.2
    k1 + k2 = K ∧
    k1 + r1 = N1 ∧
    k2 + r2 = N2 ∧
    (k1 + r1) + (k2 + r2) = K + R ∧
    r1 + r2 = R := by
  by_cases hd : d1 ≤ d2
  · simp [assignSplit, hd]
    omega
  · simp [assignSplit, hd]
    omega

theorem split_overhead_lt_two (K R N1 N2 d1 d2 : Nat)
    (_hK : 1 ≤ K) (hR : R < K) (hfeas : K ≤ N1 + N2) (htot : N1 + N2 = K + R) :
    let res := assignSplit K N1 N2 d1 d2
    (res.1 + res.2.1) + (res.2.2.1 + res.2.2.2) < 2 * K := by
  have hcons := split_conservation K R N1 N2 d1 d2 hfeas htot
  dsimp only at hcons
  omega

theorem split_lower_delay_first (K N1 N2 d1 d2 : Nat) (hd : d1 ≤ d2) :
    (assignSplit K N1 N2 d1 d2).1 = min K N1 := by
  simp [assignSplit, hd]

#print axioms joint_cauchy_mds_recovers
#print axioms dup2x_fails_of_intersection
#print axioms joint_cauchy_dominates_dup2x
#print axioms constructive_cauchy_beats_dup2x
#print axioms missPair_step_mono_left
#print axioms missPair_step_mono_right
#print axioms commonShockMiss_mono_left
#print axioms commonShockMiss_mono_right
#print axioms deadlineCap_zero_of_late
#print axioms deadline_feasibility_sound
#print axioms split_conservation
#print axioms split_overhead_lt_two
#print axioms split_lower_delay_first

#print axioms countLosses_singleton_zero
#print axioms sumRange_nonneg
#print axioms sumRange_le
#print axioms sumRange_add
#print axioms sumRange_mul_left
#print axioms sumRange_shift
#print axioms missCond2_nonneg
#print axioms missCond2_antitone_left
#print axioms missCond1_nonneg
#print axioms missCond1_antitone_right
#print axioms sumRange_swap
#print axioms missPair_comm
#print axioms stepArrivalPMF_nonneg
#print axioms binomPMF_nonneg
#print axioms binomPMF_support

end ZcrudpMultipathFec
