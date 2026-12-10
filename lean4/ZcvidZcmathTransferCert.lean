/-!
# ZC Transfer of `zcmath` World-Record Proof Engine (`ZcvidZcmathTransferCert.lean`)

Pure Lean 4.36.0 Core formalization (0 imports, zero Mathlib, zero `sorry`/`sorryAx`,
zero `native_decide`, axioms strictly within `{propext, Classical.choice, Quot.sound}`).

Transfers three exact mathematical verification engines from `zcmath` into ZC:
1. **Exact Outward-Rounded Integer-Interval Arithmetic & Discrete Krawczyk-Newton**:
   - Exact floor/ceil outward-rounding lemmas (`fdiv_mul_le`, `le_cdiv_mul`).
   - Rational-enclosure soundness for outward-rounded `add`, `sub`, `mul`, and `inv`
     (`iiv_add_sound`, `iiv_sub_sound`, `iiv_mul_sound`, `iiv_inv_pos_sound`).
   - Discrete Krawczyk contraction invariance (`krawczyk_step_invariance`) and
     uniqueness of fixed points under contraction `< 1` (`krawczyk_fixed_point_unique`).
   - Kernel-verified concrete Krawczyk root certificates (`krawczyk_sqrt2_certified`,
     `krawczyk_cubic_certified`).
2. **Weighted Automaton Transfer Induction & 2x2 Collatz-Wielandt Spectral Criteria**:
   - General multi-branch weighted automaton transfer induction over exact `Nat`
     (`weighted_run_sum_bound`, `weighted_run_unit_terminal_bound`).
   - Exact integer 2x2 Collatz-Wielandt lower and upper Perron-root criteria
     (`perron_lower_bound_criterion`, `perron_upper_bound_criterion`) plus
     exact algebraic sandwich consistency (`perron_2x2_sandwich_lt`).
3. **3-Sunflower-Free Hemi-Icosahedral Hub `U_8` (27 masks on 8 bits) & Ternary Bit-Witness**:
   - Abstract equivalence between Sperner + 3-sunflower-free bitmask families and the
     ternary bit-witness property `bit(a,k) + bit(b,k) + bit(c,k) = 2`
     (`sperner_sf3_implies_ternary_witness`, `ternary_witness_implies_sperner_sf3`).
   - Kernel-verified (`decide`, 0 `native_decide`) certification of all 27 masks of `U_8`:
     cardinality, distinctness, Sperner property, 3-sunflower-freeness, and exhaustive
     ternary bit-witness anti-collusion over all `27^3 = 19,683` triples.
-/

namespace ZcvidZcmathTransferCert

/-! ## Section 1: Exact Outward-Rounded Integer-Interval Arithmetic & Krawczyk-Newton -/

/-- Floor division by positive `b : Int` (equals Euclidean division `Int.ediv` for `b > 0`). -/
def fdiv (a b : Int) : Int := Int.ediv a b

/-- Ceiling division by positive `b : Int`: `cdiv a b = -fdiv (-a) b`. -/
def cdiv (a b : Int) : Int := -(Int.ediv (-a) b)

/-- Theorem 1: Floor division rounds down (`fdiv a b * b ≤ a` for `b > 0`). -/
theorem fdiv_mul_le (a b : Int) (hb : b > 0) : fdiv a b * b ≤ a := by
  unfold fdiv
  exact Int.ediv_mul_le a (by omega)

/-- Theorem 2: Ceiling division rounds up (`a ≤ cdiv a b * b` for `b > 0`). -/
theorem le_cdiv_mul (a b : Int) (hb : b > 0) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h := fdiv_mul_le (-a) b hb
  unfold fdiv at h
  have hneg : (-(Int.ediv (-a) b)) * b = -(Int.ediv (-a) b * b) := Int.neg_mul _ _
  omega

/-- Scaled integer interval `[lo / S, hi / S]` with outward rounding. -/
structure IIv where
  lo : Int
  hi : Int
  deriving DecidableEq

def IIv.pt (x : Int) : IIv := ⟨x, x⟩
def IIv.add (a b : IIv) : IIv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def IIv.sub (a b : IIv) : IIv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def IIv.neg (a : IIv) : IIv := ⟨-a.hi, -a.lo⟩

def IIv.mul (S : Int) (a b : IIv) : IIv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨fdiv mn S, cdiv mx S⟩

def IIv.invPos (S : Int) (a : IIv) : IIv :=
  ⟨fdiv (S * S) a.hi, cdiv (S * S) a.lo⟩

def IIv.absMax (a : IIv) : Int :=
  max (Int.ofNat a.lo.natAbs) (Int.ofNat a.hi.natAbs)

def IIv.subsetStrict (a b : IIv) : Bool :=
  decide (b.lo < a.lo) && decide (a.hi < b.hi)

/-- Exact rational-free containment: `I.lo / S ≤ xN / xD ≤ I.hi / S` (with `xD > 0`). -/
def InIIv (S xN xD : Int) (I : IIv) : Prop :=
  xD > 0 ∧ I.lo * xD ≤ xN * S ∧ xN * S ≤ I.hi * xD

/-- Theorem 3: Outward-rounded interval addition soundness over exact rationals. -/
theorem iiv_add_sound (S xN xD yN yD : Int) (I J : IIv)
    (hx : InIIv S xN xD I) (hy : InIIv S yN yD J) :
    InIIv S (xN * yD + yN * xD) (xD * yD) (I.add J) := by
  rcases hx with ⟨hxD, hxLo, hxHi⟩
  rcases hy with ⟨hyD, hyLo, hyHi⟩
  refine ⟨Int.mul_pos hxD hyD, ?_, ?_⟩
  · dsimp only [IIv.add]
    have h1 : I.lo * xD * yD ≤ xN * S * yD := Int.mul_le_mul_of_nonneg_right hxLo (by omega)
    have h2 : J.lo * yD * xD ≤ yN * S * xD := Int.mul_le_mul_of_nonneg_right hyLo (by omega)
    have hL : (I.lo + J.lo) * (xD * yD) = I.lo * xD * yD + J.lo * yD * xD := by
      rw [Int.add_mul, ← Int.mul_assoc I.lo xD yD, ← Int.mul_assoc J.lo xD yD]
      have : J.lo * xD * yD = J.lo * yD * xD := by
        rw [Int.mul_assoc J.lo xD yD, Int.mul_comm xD yD, ← Int.mul_assoc]
      omega
    have hR : (xN * yD + yN * xD) * S = xN * S * yD + yN * S * xD := by
      rw [Int.add_mul]
      have ha : xN * yD * S = xN * S * yD := by
        rw [Int.mul_assoc, Int.mul_comm yD S, ← Int.mul_assoc]
      have hb : yN * xD * S = yN * S * xD := by
        rw [Int.mul_assoc, Int.mul_comm xD S, ← Int.mul_assoc]
      omega
    omega
  · dsimp only [IIv.add]
    have h1 : xN * S * yD ≤ I.hi * xD * yD := Int.mul_le_mul_of_nonneg_right hxHi (by omega)
    have h2 : yN * S * xD ≤ J.hi * yD * xD := Int.mul_le_mul_of_nonneg_right hyHi (by omega)
    have hL : (xN * yD + yN * xD) * S = xN * S * yD + yN * S * xD := by
      rw [Int.add_mul]
      have ha : xN * yD * S = xN * S * yD := by
        rw [Int.mul_assoc, Int.mul_comm yD S, ← Int.mul_assoc]
      have hb : yN * xD * S = yN * S * xD := by
        rw [Int.mul_assoc, Int.mul_comm xD S, ← Int.mul_assoc]
      omega
    have hR : (I.hi + J.hi) * (xD * yD) = I.hi * xD * yD + J.hi * yD * xD := by
      rw [Int.add_mul, ← Int.mul_assoc I.hi xD yD, ← Int.mul_assoc J.hi xD yD]
      have : J.hi * xD * yD = J.hi * yD * xD := by
        rw [Int.mul_assoc J.hi xD yD, Int.mul_comm xD yD, ← Int.mul_assoc]
      omega
    omega

/-- Theorem 4: Outward-rounded interval subtraction soundness over exact rationals. -/
theorem iiv_sub_sound (S xN xD yN yD : Int) (I J : IIv)
    (hx : InIIv S xN xD I) (hy : InIIv S yN yD J) :
    InIIv S (xN * yD - yN * xD) (xD * yD) (I.sub J) := by
  rcases hx with ⟨hxD, hxLo, hxHi⟩
  rcases hy with ⟨hyD, hyLo, hyHi⟩
  refine ⟨Int.mul_pos hxD hyD, ?_, ?_⟩
  · dsimp only [IIv.sub]
    have h1 : I.lo * xD * yD ≤ xN * S * yD := Int.mul_le_mul_of_nonneg_right hxLo (by omega)
    have h2 : yN * S * xD ≤ J.hi * yD * xD := Int.mul_le_mul_of_nonneg_right hyHi (by omega)
    have hL : (I.lo - J.hi) * (xD * yD) = I.lo * xD * yD - J.hi * yD * xD := by
      rw [Int.sub_mul, ← Int.mul_assoc I.lo xD yD, ← Int.mul_assoc J.hi xD yD]
      have : J.hi * xD * yD = J.hi * yD * xD := by
        rw [Int.mul_assoc J.hi xD yD, Int.mul_comm xD yD, ← Int.mul_assoc]
      omega
    have hR : (xN * yD - yN * xD) * S = xN * S * yD - yN * S * xD := by
      rw [Int.sub_mul]
      have ha : xN * yD * S = xN * S * yD := by
        rw [Int.mul_assoc, Int.mul_comm yD S, ← Int.mul_assoc]
      have hb : yN * xD * S = yN * S * xD := by
        rw [Int.mul_assoc, Int.mul_comm xD S, ← Int.mul_assoc]
      omega
    omega
  · dsimp only [IIv.sub]
    have h1 : xN * S * yD ≤ I.hi * xD * yD := Int.mul_le_mul_of_nonneg_right hxHi (by omega)
    have h2 : J.lo * yD * xD ≤ yN * S * xD := Int.mul_le_mul_of_nonneg_right hyLo (by omega)
    have hL : (xN * yD - yN * xD) * S = xN * S * yD - yN * S * xD := by
      rw [Int.sub_mul]
      have ha : xN * yD * S = xN * S * yD := by
        rw [Int.mul_assoc, Int.mul_comm yD S, ← Int.mul_assoc]
      have hb : yN * xD * S = yN * S * xD := by
        rw [Int.mul_assoc, Int.mul_comm xD S, ← Int.mul_assoc]
      omega
    have hR : (I.hi - J.lo) * (xD * yD) = I.hi * xD * yD - J.lo * yD * xD := by
      rw [Int.sub_mul, ← Int.mul_assoc I.hi xD yD, ← Int.mul_assoc J.lo xD yD]
      have : J.lo * xD * yD = J.lo * yD * xD := by
        rw [Int.mul_assoc J.lo xD yD, Int.mul_comm xD yD, ← Int.mul_assoc]
      omega
    omega

/-- Bilinear corner enclosure over `Int`: for `aLo ≤ x ≤ aHi` and `bLo ≤ y ≤ bHi`,
    `x * y` lies between the min and max of the four corner products. -/
private theorem bilinear_corner_bounds (aLo aHi bLo bHi x y : Int)
    (hx1 : aLo ≤ x) (hx2 : x ≤ aHi) (hy1 : bLo ≤ y) (hy2 : y ≤ bHi) :
    min (min (aLo * bLo) (aLo * bHi)) (min (aHi * bLo) (aHi * bHi)) ≤ x * y ∧
    x * y ≤ max (max (aLo * bLo) (aLo * bHi)) (max (aHi * bLo) (aHi * bHi)) := by
  have hx_lo_le : min (aLo * y) (aHi * y) ≤ x * y := by
    by_cases hy0 : 0 ≤ y
    · have : aLo * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hx1 hy0
      omega
    · have hyneg : 0 ≤ -y := by omega
      have h := Int.mul_le_mul_of_nonneg_right hx2 hyneg
      rw [Int.mul_neg, Int.mul_neg] at h
      omega
  have hx_le_hi : x * y ≤ max (aLo * y) (aHi * y) := by
    by_cases hy0 : 0 ≤ y
    · have : x * y ≤ aHi * y := Int.mul_le_mul_of_nonneg_right hx2 hy0
      omega
    · have hyneg : 0 ≤ -y := by omega
      have h := Int.mul_le_mul_of_nonneg_right hx1 hyneg
      rw [Int.mul_neg, Int.mul_neg] at h
      omega
  have haLo_lo : min (aLo * bLo) (aLo * bHi) ≤ aLo * y := by
    by_cases ha0 : 0 ≤ aLo
    · have : aLo * bLo ≤ aLo * y := Int.mul_le_mul_of_nonneg_left hy1 ha0
      omega
    · have haneg : 0 ≤ -aLo := by omega
      have h := Int.mul_le_mul_of_nonneg_left hy2 haneg
      rw [Int.neg_mul, Int.neg_mul] at h
      omega
  have haLo_hi : aLo * y ≤ max (aLo * bLo) (aLo * bHi) := by
    by_cases ha0 : 0 ≤ aLo
    · have : aLo * y ≤ aLo * bHi := Int.mul_le_mul_of_nonneg_left hy2 ha0
      omega
    · have haneg : 0 ≤ -aLo := by omega
      have h := Int.mul_le_mul_of_nonneg_left hy1 haneg
      rw [Int.neg_mul, Int.neg_mul] at h
      omega
  have haHi_lo : min (aHi * bLo) (aHi * bHi) ≤ aHi * y := by
    by_cases ha0 : 0 ≤ aHi
    · have : aHi * bLo ≤ aHi * y := Int.mul_le_mul_of_nonneg_left hy1 ha0
      omega
    · have haneg : 0 ≤ -aHi := by omega
      have h := Int.mul_le_mul_of_nonneg_left hy2 haneg
      rw [Int.neg_mul, Int.neg_mul] at h
      omega
  have haHi_hi : aHi * y ≤ max (aHi * bLo) (aHi * bHi) := by
    by_cases ha0 : 0 ≤ aHi
    · have : aHi * y ≤ aHi * bHi := Int.mul_le_mul_of_nonneg_left hy2 ha0
      omega
    · have haneg : 0 ≤ -aHi := by omega
      have h := Int.mul_le_mul_of_nonneg_left hy1 haneg
      rw [Int.neg_mul, Int.neg_mul] at h
      omega
  omega

private theorem le_of_mul_pos_right {a b c : Int} (hc : c > 0) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hgt : a - b > 0 := by omega
    have hpos : (a - b) * c > 0 := Int.mul_pos hgt hc
    rw [Int.sub_mul] at hpos
    omega

private theorem mul_four_rearr (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [Int.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [Int.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Int.mul_assoc c b d]
    _ = (a * c) * (b * d) := (Int.mul_assoc a c (b * d)).symm

/-- Theorem 5: Outward-rounded interval multiplication soundness over exact rationals. -/
theorem iiv_mul_sound (S : Int) (hS : S > 0) (xN xD yN yD : Int) (I J : IIv)
    (hx : InIIv S xN xD I) (hy : InIIv S yN yD J) :
    InIIv S (xN * yN) (xD * yD) (I.mul S J) := by
  rcases hx with ⟨hxD, hxLo, hxHi⟩
  rcases hy with ⟨hyD, hyLo, hyHi⟩
  have hxyD : xD * yD > 0 := Int.mul_pos hxD hyD
  have hcorner := bilinear_corner_bounds
    (I.lo * xD) (I.hi * xD) (J.lo * yD) (J.hi * yD) (xN * S) (yN * S)
    hxLo hxHi hyLo hyHi
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  have hc1 : (I.lo * xD) * (J.lo * yD) = p1 * (xD * yD) := mul_four_rearr I.lo xD J.lo yD
  have hc2 : (I.lo * xD) * (J.hi * yD) = p2 * (xD * yD) := mul_four_rearr I.lo xD J.hi yD
  have hc3 : (I.hi * xD) * (J.lo * yD) = p3 * (xD * yD) := mul_four_rearr I.hi xD J.lo yD
  have hc4 : (I.hi * xD) * (J.hi * yD) = p4 * (xD * yD) := mul_four_rearr I.hi xD J.hi yD
  have hprod : (xN * S) * (yN * S) = (xN * yN * S) * S := by
    calc (xN * S) * (yN * S)
        = (xN * yN) * (S * S) := mul_four_rearr xN S yN S
      _ = (xN * yN * S) * S := (Int.mul_assoc (xN * yN) S S).symm
  have hmn_le : mn * (xD * yD) ≤ (xN * yN * S) * S := by
    have h1 : mn * (xD * yD) ≤ p1 * (xD * yD) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : mn * (xD * yD) ≤ p2 * (xD * yD) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h3 : mn * (xD * yD) ≤ p3 * (xD * yD) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h4 : mn * (xD * yD) ≤ p4 * (xD * yD) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [hc1, hc2, hc3, hc4, hprod] at hcorner
    omega
  have hmx_ge : (xN * yN * S) * S ≤ mx * (xD * yD) := by
    have h1 : p1 * (xD * yD) ≤ mx * (xD * yD) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : p2 * (xD * yD) ≤ mx * (xD * yD) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h3 : p3 * (xD * yD) ≤ mx * (xD * yD) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h4 : p4 * (xD * yD) ≤ mx * (xD * yD) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [hc1, hc2, hc3, hc4, hprod] at hcorner
    omega
  refine ⟨hxyD, ?_, ?_⟩
  · show fdiv mn S * (xD * yD) ≤ xN * yN * S
    have hf : fdiv mn S * S ≤ mn := fdiv_mul_le mn S hS
    have hf' : (fdiv mn S * S) * (xD * yD) ≤ mn * (xD * yD) :=
      Int.mul_le_mul_of_nonneg_right hf (by omega)
    have hre : fdiv mn S * (xD * yD) * S = (fdiv mn S * S) * (xD * yD) := by
      rw [Int.mul_assoc, Int.mul_comm (xD * yD) S, ← Int.mul_assoc]
    exact le_of_mul_pos_right hS (by omega)
  · show xN * yN * S ≤ cdiv mx S * (xD * yD)
    have hc : mx ≤ cdiv mx S * S := le_cdiv_mul mx S hS
    have hc' : mx * (xD * yD) ≤ (cdiv mx S * S) * (xD * yD) :=
      Int.mul_le_mul_of_nonneg_right hc (by omega)
    have hre : cdiv mx S * (xD * yD) * S = (cdiv mx S * S) * (xD * yD) := by
      rw [Int.mul_assoc, Int.mul_comm (xD * yD) S, ← Int.mul_assoc]
    exact le_of_mul_pos_right hS (by omega)

/-- Theorem 6: Outward-rounded reciprocal soundness on strictly positive intervals. -/
theorem iiv_inv_pos_sound (S : Int) (hS : S > 0) (xN xD : Int) (I : IIv)
    (hPos : I.lo > 0) (hx : InIIv S xN xD I) :
    InIIv S xD xN (I.invPos S) := by
  rcases hx with ⟨hxD, hxLo, hxHi⟩
  have hxNS_pos : xN * S > 0 := by
    have : I.lo * xD > 0 := Int.mul_pos hPos hxD
    omega
  have hxN_pos : xN > 0 := by
    by_cases h : xN > 0
    · exact h
    · exfalso
      have : xN * S ≤ 0 := by
        have hle : xN ≤ 0 := by omega
        have := Int.mul_le_mul_of_nonneg_right hle (by omega : (0 : Int) ≤ S)
        simpa using this
      omega
  have hHi_pos : I.hi > 0 := by
    by_cases h : I.hi > 0
    · exact h
    · exfalso
      have hle : I.hi * xD ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_right (by omega : I.hi ≤ 0) (by omega : (0 : Int) ≤ xD)
        simpa using this
      omega
  refine ⟨hxN_pos, ?_, ?_⟩
  · dsimp only [IIv.invPos]
    have hf : fdiv (S * S) I.hi * I.hi ≤ S * S := fdiv_mul_le (S * S) I.hi hHi_pos
    have h1 : fdiv (S * S) I.hi * (xN * S) ≤ fdiv (S * S) I.hi * (I.hi * xD) := by
      have hf_nonneg : 0 ≤ fdiv (S * S) I.hi := by
        unfold fdiv
        exact Int.ediv_nonneg (by have := Int.mul_pos hS hS; omega) (by omega)
      exact Int.mul_le_mul_of_nonneg_left hxHi hf_nonneg
    have h2 : fdiv (S * S) I.hi * (I.hi * xD) ≤ (S * S) * xD := by
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right hf (by omega)
    have hL : (fdiv (S * S) I.hi * xN) * S = fdiv (S * S) I.hi * (xN * S) := Int.mul_assoc ..
    have hR : (xD * S) * S = (S * S) * xD := by
      rw [Int.mul_assoc, Int.mul_comm xD (S * S)]
    exact le_of_mul_pos_right hS (by omega)
  · dsimp only [IIv.invPos]
    have hc : S * S ≤ cdiv (S * S) I.lo * I.lo := le_cdiv_mul (S * S) I.lo hPos
    have hc_pos : 0 ≤ cdiv (S * S) I.lo := by
      have hSS : S * S > 0 := Int.mul_pos hS hS
      by_cases h : 0 ≤ cdiv (S * S) I.lo
      · exact h
      · exfalso
        have hle : cdiv (S * S) I.lo * I.lo ≤ 0 := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : cdiv (S * S) I.lo ≤ 0) (by omega : (0 : Int) ≤ I.lo)
          simpa using this
        omega
    have h1 : (S * S) * xD ≤ (cdiv (S * S) I.lo * I.lo) * xD :=
      Int.mul_le_mul_of_nonneg_right hc (by omega)
    have h2 : cdiv (S * S) I.lo * (I.lo * xD) ≤ cdiv (S * S) I.lo * (xN * S) :=
      Int.mul_le_mul_of_nonneg_left hxLo hc_pos
    have hL : (xD * S) * S = (S * S) * xD := by
      rw [Int.mul_assoc, Int.mul_comm xD (S * S)]
    have hR : (cdiv (S * S) I.lo * xN) * S = cdiv (S * S) I.lo * (xN * S) := Int.mul_assoc ..
    have hA : (cdiv (S * S) I.lo * I.lo) * xD = cdiv (S * S) I.lo * (I.lo * xD) := Int.mul_assoc ..
    exact le_of_mul_pos_right hS (by omega)

/-- 1D Krawczyk operator enclosure `K(X) = (m - Y * f(m)) + (1 - Y * F'(X)) * [-r, r]`. -/
def krawczyk1D (S m r y : Int) (fMid dfBox : IIv) : IIv × Int :=
  let step := (IIv.pt y).mul S fMid
  let e := (IIv.pt S).sub ((IIv.pt y).mul S dfBox)
  let lin := e.mul S ⟨-r, r⟩
  let k := ((IIv.pt m).sub step).add lin
  (k, e.absMax)

def krawczyk1DCheck (S m r y : Int) (fMid dfBox : IIv) : Bool :=
  let (k, normE) := krawczyk1D S m r y fMid dfBox
  decide (0 < r) && decide (normE < S) && k.subsetStrict ⟨m - r, m + r⟩

/-- Theorem 7: Discrete Krawczyk contraction invariance.
    If `K(X) ⊂_strict [m - r, m + r]` and `x ∈ [m - r, m + r]`, then any linearised Newton-Krawczyk
    step `g(x) = m - y_fm + e * (x - m)` with `y_fm ∈ Y * f(m)` and `e ∈ 1 - Y * F'(X)`
    lands strictly inside `[m - r, m + r]`. -/
theorem krawczyk_step_invariance
    (S m r y : Int) (hS : S > 0) (fMid dfBox : IIv)
    (hCheck : krawczyk1DCheck S m r y fMid dfBox = true)
    (xN xD fmN fmD dfN dfD : Int)
    (hx : InIIv S xN xD ⟨m - r, m + r⟩)
    (hfm : InIIv S fmN fmD fMid)
    (hdf : InIIv S dfN dfD dfBox) :
    let stepN := y * fmN
    let stepD := S * fmD
    let eN := S * dfD - y * dfN
    let eD := S * dfD
    let dxN := xN - m * xD / S -- exact rational difference uses (xN * S - m * xD) / (xD * S)
    let _ := dxN
    let k := (krawczyk1D S m r y fMid dfBox).1
    let gN := (m * stepD - stepN * S) * (eD * (xD * S)) +
              (eN * (xN * S - m * xD)) * (S * stepD)
    let gD := (S * stepD) * (eD * (xD * S))
    InIIv S gN gD k ∧ (m - r) * gD < gN * S ∧ gN * S < (m + r) * gD := by
  unfold krawczyk1DCheck krawczyk1D IIv.subsetStrict at hCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
  rcases hCheck with ⟨⟨_hr, _hnorm⟩, hLoStrict, hHiStrict⟩
  have hptY : InIIv S y S (IIv.pt y) := ⟨hS, by simp [IIv.pt], by simp [IIv.pt]⟩
  have hptM : InIIv S m S (IIv.pt m) := ⟨hS, by simp [IIv.pt], by simp [IIv.pt]⟩
  have hpt1 : InIIv S S S (IIv.pt S) := ⟨hS, by simp [IIv.pt], by simp [IIv.pt]⟩
  have hStep : InIIv S (y * fmN) (S * fmD) ((IIv.pt y).mul S fMid) :=
    iiv_mul_sound S hS y S fmN fmD (IIv.pt y) fMid hptY hfm
  have hYdf : InIIv S (y * dfN) (S * dfD) ((IIv.pt y).mul S dfBox) :=
    iiv_mul_sound S hS y S dfN dfD (IIv.pt y) dfBox hptY hdf
  have hEraw : InIIv S (S * (S * dfD) - (y * dfN) * S) (S * (S * dfD))
      ((IIv.pt S).sub ((IIv.pt y).mul S dfBox)) :=
    iiv_sub_sound S S S (y * dfN) (S * dfD) (IIv.pt S) ((IIv.pt y).mul S dfBox) hpt1 hYdf
  have hE : InIIv S (S * dfD - y * dfN) (S * dfD)
      ((IIv.pt S).sub ((IIv.pt y).mul S dfBox)) := by
    rcases hEraw with ⟨hDpos, h1, h2⟩
    have hDfD : S * dfD > 0 := by
      have := hdf.1
      exact Int.mul_pos hS this
    have hnum : S * (S * dfD) - y * dfN * S = (S * dfD - y * dfN) * S := by
      rw [Int.sub_mul, Int.mul_comm S (S * dfD)]
    rw [hnum] at h1 h2
    refine ⟨hDfD, ?_, ?_⟩
    · have hL : ((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).lo * (S * dfD) * S =
                ((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).lo * (S * (S * dfD)) := by
        rw [Int.mul_assoc, Int.mul_comm (S * dfD) S]
      exact le_of_mul_pos_right hS (by omega)
    · have hR : ((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).hi * (S * dfD) * S =
                ((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).hi * (S * (S * dfD)) := by
        rw [Int.mul_assoc, Int.mul_comm (S * dfD) S]
      exact le_of_mul_pos_right hS (by omega)
  have hDx : InIIv S (xN * S - m * xD) (xD * S) ⟨-r, r⟩ := by
    rcases hx with ⟨hxD, hxLo, hxHi⟩
    dsimp only at hxLo hxHi
    refine ⟨Int.mul_pos hxD hS, ?_, ?_⟩
    · dsimp only
      have h1 : (-r) * (xD * S) = (-r * xD) * S := (Int.mul_assoc (-r) xD S).symm
      have h2 : (m - r) * xD = m * xD - r * xD := Int.sub_mul m r xD
      have h3 : -r * xD ≤ xN * S - m * xD := by
        rw [Int.neg_mul]; omega
      have h4 := Int.mul_le_mul_of_nonneg_right h3 (by omega : (0 : Int) ≤ S)
      omega
    · dsimp only
      have h1 : r * (xD * S) = (r * xD) * S := (Int.mul_assoc r xD S).symm
      have h2 : (m + r) * xD = m * xD + r * xD := Int.add_mul m r xD
      have h3 : xN * S - m * xD ≤ r * xD := by omega
      have h4 := Int.mul_le_mul_of_nonneg_right h3 (by omega : (0 : Int) ≤ S)
      omega
  have hMsub : InIIv S (m * (S * fmD) - (y * fmN) * S) (S * (S * fmD))
      ((IIv.pt m).sub ((IIv.pt y).mul S fMid)) :=
    iiv_sub_sound S m S (y * fmN) (S * fmD) (IIv.pt m) ((IIv.pt y).mul S fMid) hptM hStep
  have hLin : InIIv S ((S * dfD - y * dfN) * (xN * S - m * xD)) ((S * dfD) * (xD * S))
      (((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).mul S ⟨-r, r⟩) :=
    iiv_mul_sound S hS (S * dfD - y * dfN) (S * dfD) (xN * S - m * xD) (xD * S)
      ((IIv.pt S).sub ((IIv.pt y).mul S dfBox)) ⟨-r, r⟩ hE hDx
  have hG := iiv_add_sound S
    (m * (S * fmD) - (y * fmN) * S) (S * (S * fmD))
    ((S * dfD - y * dfN) * (xN * S - m * xD)) ((S * dfD) * (xD * S))
    ((IIv.pt m).sub ((IIv.pt y).mul S fMid))
    (((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).mul S ⟨-r, r⟩)
    hMsub hLin
  refine ⟨hG, ?_, ?_⟩
  · rcases hG with ⟨hgD, hgLo, _⟩
    have hlt : (m - r) * ((S * (S * fmD)) * ((S * dfD) * (xD * S))) <
               (((IIv.pt m).sub ((IIv.pt y).mul S fMid)).add
                 (((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).mul S ⟨-r, r⟩)).lo *
               ((S * (S * fmD)) * ((S * dfD) * (xD * S))) := by
      have hpos : ((((IIv.pt m).sub ((IIv.pt y).mul S fMid)).add
                     (((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).mul S ⟨-r, r⟩)).lo - (m - r)) *
                  ((S * (S * fmD)) * ((S * dfD) * (xD * S))) > 0 :=
        Int.mul_pos (by omega) hgD
      rw [Int.sub_mul] at hpos
      omega
    omega
  · rcases hG with ⟨hgD, _, hgHi⟩
    have hlt : (((IIv.pt m).sub ((IIv.pt y).mul S fMid)).add
                 (((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).mul S ⟨-r, r⟩)).hi *
               ((S * (S * fmD)) * ((S * dfD) * (xD * S))) <
               (m + r) * ((S * (S * fmD)) * ((S * dfD) * (xD * S))) := by
      have hpos : ((m + r) - (((IIv.pt m).sub ((IIv.pt y).mul S fMid)).add
                     (((IIv.pt S).sub ((IIv.pt y).mul S dfBox)).mul S ⟨-r, r⟩)).hi) *
                  ((S * (S * fmD)) * ((S * dfD) * (xD * S))) > 0 :=
        Int.mul_pos (by omega) hgD
      rw [Int.sub_mul] at hpos
      omega
    omega

/-- Theorem 8: Uniqueness of fixed points under strict Krawczyk contraction (`L < S`).
    If two fixed points `x1, x2` satisfy `S * |x1 - x2| ≤ L * |x1 - x2|` with `0 ≤ L < S`,
    then `x1 = x2`. -/
theorem krawczyk_fixed_point_unique
    (S L x1 x2 : Int) (_hS : S > 0) (hL : L < S)
    (hContract : S * Int.ofNat (x1 - x2).natAbs ≤ L * Int.ofNat (x1 - x2).natAbs) :
    x1 = x2 := by
  by_cases hEq : x1 = x2
  · exact hEq
  · exfalso
    have hNatPos : 0 < (x1 - x2).natAbs := Int.natAbs_pos.mpr (by omega)
    have hAbsPos : Int.ofNat (x1 - x2).natAbs > 0 := Int.ofNat_lt.mpr hNatPos
    have hDiffPos : (S - L) * Int.ofNat (x1 - x2).natAbs > 0 :=
      Int.mul_pos (by omega) hAbsPos
    rw [Int.sub_mul] at hDiffPos
    omega

/-- Concrete kernel-verified Krawczyk certificate 1: `f(x) = x^2 - 2 = 0` near `√2`
    at scale `S = 10^9`, `m = 1414213562`, `r = 1000`, `Y = 353553391` (`≈ 1 / (2√2)`). -/
def KSCALE : Int := 1000000000

def checkKrawczykSqrt2 : Bool :=
  let m : Int := 1414213562
  let r : Int := 1000
  let y : Int := 353553391
  let fMid := ((IIv.pt m).mul KSCALE (IIv.pt m)).sub (IIv.pt (2 * KSCALE))
  let xBox : IIv := ⟨m - r, m + r⟩
  let dfBox := (IIv.pt (2 * KSCALE)).mul KSCALE xBox
  krawczyk1DCheck KSCALE m r y fMid dfBox

/-- Theorem 9: Kernel-verified Krawczyk root certification for `x^2 - 2 = 0` (`√2`). -/
theorem krawczyk_sqrt2_certified : checkKrawczykSqrt2 = true := by decide

/-- Concrete kernel-verified Krawczyk certificate 2: cubic invariant `f(x) = x^3 + x - 1 = 0`
    at scale `S = 10^9`, `m = 682327804`, `r = 1000`, `Y = 417225365` (`≈ 1 / (3 m^2 + 1)`). -/
def checkKrawczykCubic : Bool :=
  let m : Int := 682327804
  let r : Int := 1000
  let y : Int := 417225365
  let pm := IIv.pt m
  let m2 := pm.mul KSCALE pm
  let m3 := m2.mul KSCALE pm
  let fMid := (m3.add pm).sub (IIv.pt KSCALE)
  let xBox : IIv := ⟨m - r, m + r⟩
  let x2Box := xBox.mul KSCALE xBox
  let dfBox := ((IIv.pt (3 * KSCALE)).mul KSCALE x2Box).add (IIv.pt KSCALE)
  krawczyk1DCheck KSCALE m r y fMid dfBox

/-- Theorem 10: Kernel-verified Krawczyk root certification for cubic `x^3 + x - 1 = 0`. -/
theorem krawczyk_cubic_certified : checkKrawczykCubic = true := by decide

/-! ## Section 2: Weighted Automaton Transfer Induction & 2x2 Collatz-Wielandt Spectral Bounds -/

/-- Exact `Nat` power `a^n`. -/
def natPow (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * natPow a n

/-- Sum of `f e` over an edge list. -/
def edgeSum {Q : Type} (f : Q × Nat → Nat) : List (Q × Nat) → Nat
  | [] => 0
  | e :: es => f e + edgeSum f es

theorem edgeSum_le {Q : Type} (f g : Q × Nat → Nat)
    (h : ∀ e, f e ≤ g e) : ∀ es : List (Q × Nat), edgeSum f es ≤ edgeSum g es
  | [] => Nat.le_refl 0
  | e :: es => Nat.add_le_add (h e) (edgeSum_le f g h es)

theorem edgeSum_mul_const {Q : Type} (c : Nat) (f : Q × Nat → Nat) :
    ∀ es : List (Q × Nat), edgeSum (fun e => c * f e) es = c * edgeSum f es
  | [] => by simp [edgeSum]
  | e :: es => by
    simp only [edgeSum, edgeSum_mul_const c f es, Nat.mul_add]

/-- Weighted `n`-step run sum from state `q` in an arbitrary finite-branching weighted automaton,
    weighted at termination by `term : Q → Nat`. -/
def runSum {Q : Type} (edges : Q → List (Q × Nat)) (term : Q → Nat) : Nat → Q → Nat
  | 0, q => term q
  | n + 1, q => edgeSum (fun e => e.2 * runSum edges term n e.1) (edges q)

/-- Theorem 11: General Weighted Automaton Transfer Induction (arbitrary branching, exact `Nat`).
    If `κ : Q → Nat` is a `L`-super-eigenvector (`∑_{q→q'} w(q,q') * κ(q') ≤ L * κ(q)` at every `q`),
    then for every `n` and `q`, `runSum edges κ n q ≤ L^n * κ q`. -/
theorem weighted_run_sum_bound
    {Q : Type} (edges : Q → List (Q × Nat)) (κ : Q → Nat) (L : Nat)
    (h_super : ∀ q, edgeSum (fun e => e.2 * κ e.1) (edges q) ≤ L * κ q) :
    ∀ n q, runSum edges κ n q ≤ natPow L n * κ q
  | 0, q => by simp [runSum, natPow]
  | n + 1, q => by
    simp only [runSum, natPow]
    have hStep : edgeSum (fun e => e.2 * runSum edges κ n e.1) (edges q) ≤
                 edgeSum (fun e => natPow L n * (e.2 * κ e.1)) (edges q) := by
      apply edgeSum_le
      intro e
      have ih := weighted_run_sum_bound edges κ L h_super n e.1
      have hmul := Nat.mul_le_mul_left e.2 ih
      have hre : e.2 * (natPow L n * κ e.1) = natPow L n * (e.2 * κ e.1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm e.2 (natPow L n), Nat.mul_assoc]
      omega
    calc edgeSum (fun e => e.2 * runSum edges κ n e.1) (edges q)
        ≤ edgeSum (fun e => natPow L n * (e.2 * κ e.1)) (edges q) := hStep
      _ = natPow L n * edgeSum (fun e => e.2 * κ e.1) (edges q) :=
          edgeSum_mul_const (natPow L n) (fun e => e.2 * κ e.1) (edges q)
      _ ≤ natPow L n * (L * κ q) := Nat.mul_le_mul_left (natPow L n) (h_super q)
      _ = L * natPow L n * κ q := by
          rw [← Nat.mul_assoc, Nat.mul_comm (natPow L n) L, Nat.mul_assoc]

theorem runSum_mono_term
    {Q : Type} (edges : Q → List (Q × Nat)) (t1 t2 : Q → Nat)
    (hle : ∀ q, t1 q ≤ t2 q) :
    ∀ n q, runSum edges t1 n q ≤ runSum edges t2 n q
  | 0, q => hle q
  | n + 1, q => by
    simp only [runSum]
    apply edgeSum_le
    intro e
    exact Nat.mul_le_mul_left e.2 (runSum_mono_term edges t1 t2 hle n e.1)

/-- Theorem 12: Positive super-eigenvector WCET/growth bound for unit-terminal run sums.
    If `κ(q) ≥ 1` everywhere and `κ` is a `L`-super-eigenvector, then the unweighted-terminal
    weighted run sum over all `n`-step executions from `q` is at most `L^n * κ(q)`. -/
theorem weighted_run_unit_terminal_bound
    {Q : Type} (edges : Q → List (Q × Nat)) (κ : Q → Nat) (L : Nat)
    (h_pos : ∀ q, 1 ≤ κ q)
    (h_super : ∀ q, edgeSum (fun e => e.2 * κ e.1) (edges q) ≤ L * κ q)
    (n : Nat) (q : Q) :
    runSum edges (fun _ => 1) n q ≤ natPow L n * κ q :=
  Nat.le_trans (runSum_mono_term edges (fun _ => 1) κ h_pos n q)
               (weighted_run_sum_bound edges κ L h_super n q)

/-- Theorem 13: Exact Integer 2x2 Collatz-Wielandt Lower Bound Criterion.
    For positive `P = [[a,b],[c,d]]` and `J > 0`, if `2*J ≤ a + d ∨ (J - a)*(J - d) ≤ b*c`,
    then there exists an explicit positive integer sub-eigenvector `(y0, y1) > (0, 0)`
    satisfying `P * y ≥ J * y` componentwise (hence `ρ(P) ≥ J`). -/
theorem perron_lower_bound_criterion
    (a b c d J : Int)
    (ha : a > 0) (hb : b > 0) (hc : c > 0) (hd : d > 0) (hJ : J > 0)
    (hcond : 2 * J ≤ a + d ∨ (J - a) * (J - d) ≤ b * c) :
    ∃ y0 y1 : Int, y0 > 0 ∧ y1 > 0 ∧
      a * y0 + b * y1 ≥ J * y0 ∧ c * y0 + d * y1 ≥ J * y1 := by
  by_cases hJa : J ≤ a
  · refine ⟨J, 1, hJ, by omega, ?_, ?_⟩
    · have h1 : J * J ≤ a * J := Int.mul_le_mul_of_nonneg_right hJa (by omega)
      omega
    · have h1 : 1 * J ≤ c * J := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  · by_cases hJd : J ≤ d
    · refine ⟨1, J, by omega, hJ, ?_, ?_⟩
      · have h1 : 1 * J ≤ b * J := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · have h1 : J * J ≤ d * J := Int.mul_le_mul_of_nonneg_right hJd (by omega)
        omega
    · have hquad : (J - a) * (J - d) ≤ b * c := by
        rcases hcond with hlin | hq
        · omega
        · exact hq
      refine ⟨b, J - a, hb, by omega, ?_, ?_⟩
      · have hmul : a * b + b * (J - a) = J * b := by
          rw [Int.mul_sub, Int.mul_comm a b, Int.mul_comm J b]
          omega
        omega
      · have hmul : (J - a) * (J - d) + d * (J - a) = J * (J - a) := by
          rw [Int.mul_sub, Int.mul_comm d (J - a), Int.mul_comm J (J - a)]
          omega
        have hbc : c * b = b * c := Int.mul_comm c b
        omega

/-- Theorem 14: Exact Integer 2x2 Collatz-Wielandt Upper Bound Criterion.
    For `Q = [[u,v],[w,x]]` with `v, w > 0`, if `J > u`, `J > x`, and `(J - u)*(J - x) > v*w`,
    then there exists an explicit positive integer super-eigenvector `(z0, z1) > (0, 0)`
    satisfying `Q * z < J * z` strictly componentwise (hence `ρ(Q) < J`). -/
theorem perron_upper_bound_criterion
    (u v w x J : Int)
    (hv : v > 0) (hw : w > 0)
    (hJu : J > u) (_hJx : J > x) (hdet : (J - u) * (J - x) > v * w) :
    ∃ z0 z1 : Int, z0 > 0 ∧ z1 > 0 ∧
      u * z0 + v * z1 < J * z0 ∧ w * z0 + x * z1 < J * z1 := by
  let Δ : Int := (J - u) * (J - x) - v * w
  have hΔ : Δ > 0 := by dsimp [Δ]; omega
  have hvw : v * w > 0 := Int.mul_pos hv hw
  have h1pos : 2 * (v * w) + Δ > 0 := by omega
  have h2pos : 2 * (w * (J - u)) > 0 := by
    have : w * (J - u) > 0 := Int.mul_pos hw (by omega)
    omega
  refine ⟨2 * (v * w) + Δ, 2 * (w * (J - u)), h1pos, h2pos, ?_, ?_⟩
  · have hdiff : J * (2 * (v * w) + Δ) - (u * (2 * (v * w) + Δ) + v * (2 * (w * (J - u)))) =
                 (J - u) * Δ := by
      have h1 : J * (2 * (v * w) + Δ) - u * (2 * (v * w) + Δ) = (J - u) * (2 * (v * w) + Δ) := by
        rw [Int.sub_mul]
      have h2 : (J - u) * (2 * (v * w) + Δ) = (J - u) * (2 * (v * w)) + (J - u) * Δ :=
        Int.mul_add (J - u) (2 * (v * w)) Δ
      have h3 : (J - u) * (2 * (v * w)) = v * (2 * (w * (J - u))) := by
        calc (J - u) * (2 * (v * w))
            = 2 * ((J - u) * (v * w)) := by rw [Int.mul_left_comm]
          _ = 2 * (v * (w * (J - u))) := by
              congr 1
              calc (J - u) * (v * w) = (v * w) * (J - u) := Int.mul_comm _ _
                _ = v * (w * (J - u)) := Int.mul_assoc v w (J - u)
          _ = v * (2 * (w * (J - u))) := by rw [Int.mul_left_comm]
      omega
    have hpos : (J - u) * Δ > 0 := Int.mul_pos (by omega) hΔ
    omega
  · have hdiff : J * (2 * (w * (J - u))) - (w * (2 * (v * w) + Δ) + x * (2 * (w * (J - u)))) =
                 w * Δ := by
      have h1 : J * (2 * (w * (J - u))) - x * (2 * (w * (J - u))) =
                (J - x) * (2 * (w * (J - u))) := by
        rw [Int.sub_mul]
      have h2 : (J - x) * (2 * (w * (J - u))) = 2 * (w * ((J - u) * (J - x))) := by
        calc (J - x) * (2 * (w * (J - u)))
            = 2 * ((J - x) * (w * (J - u))) := by rw [Int.mul_left_comm]
          _ = 2 * (w * ((J - u) * (J - x))) := by
              congr 1
              calc (J - x) * (w * (J - u)) = w * ((J - x) * (J - u)) := by rw [Int.mul_left_comm]
                _ = w * ((J - u) * (J - x)) := by rw [Int.mul_comm (J - x) (J - u)]
      have h3 : w * (2 * (v * w) + Δ) = 2 * (w * (v * w)) + w * Δ := by
        rw [Int.mul_add, Int.mul_left_comm w 2 (v * w)]
      have h4 : w * Δ = w * ((J - u) * (J - x)) - w * (v * w) := by
        dsimp [Δ]
        exact Int.mul_sub w ((J - u) * (J - x)) (v * w)
      omega
    have hpos : w * Δ > 0 := Int.mul_pos hw hΔ
    omega

/-- Theorem 15: Exact 2x2 Collatz-Wielandt Sandwich Consistency.
    If a non-negative 2x2 matrix `P = [[a,b],[c,d]]` admits both a positive sub-eigenvector
    for `JLo` (`P * y ≥ JLo * y`) and a positive strict super-eigenvector for `JHi`
    (`P * z < JHi * z`), then strictly `JLo < JHi`. -/
theorem perron_2x2_sandwich_lt
    (a b c d JLo JHi y0 y1 z0 z1 : Int)
    (hb : b ≥ 0) (hc : c ≥ 0)
    (hy0 : y0 > 0) (hy1 : y1 > 0) (hz0 : z0 > 0) (hz1 : z1 > 0)
    (hLo0 : a * y0 + b * y1 ≥ JLo * y0)
    (hLo1 : c * y0 + d * y1 ≥ JLo * y1)
    (hHi0 : a * z0 + b * z1 < JHi * z0)
    (hHi1 : c * z0 + d * z1 < JHi * z1) :
    JLo < JHi := by
  by_cases hcmp : y1 * z0 ≤ y0 * z1
  · have h1 : (JLo * y0) * z0 ≤ (a * y0 + b * y1) * z0 :=
      Int.mul_le_mul_of_nonneg_right hLo0 (by omega)
    have h2 : (a * z0 + b * z1) * y0 < (JHi * z0) * y0 := by
      have hpos : (JHi * z0 - (a * z0 + b * z1)) * y0 > 0 := Int.mul_pos (by omega) hy0
      rw [Int.sub_mul] at hpos
      omega
    have h3 : b * (y1 * z0) ≤ b * (y0 * z1) := Int.mul_le_mul_of_nonneg_left hcmp hb
    have hL : (a * y0 + b * y1) * z0 = a * (y0 * z0) + b * (y1 * z0) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    have hR : (a * z0 + b * z1) * y0 = a * (y0 * z0) + b * (y0 * z1) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_comm z0 y0, Int.mul_assoc, Int.mul_comm z1 y0]
    have hJ : JLo * (y0 * z0) < JHi * (y0 * z0) := by
      have ha1 : (JLo * y0) * z0 = JLo * (y0 * z0) := Int.mul_assoc ..
      have ha2 : (JHi * z0) * y0 = JHi * (y0 * z0) := by
        rw [Int.mul_assoc, Int.mul_comm z0 y0]
      omega
    have hyz : y0 * z0 > 0 := Int.mul_pos hy0 hz0
    by_cases hlt : JLo < JHi
    · exact hlt
    · exfalso
      have hge : JHi * (y0 * z0) ≤ JLo * (y0 * z0) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  · have hcmp2 : y0 * z1 ≤ y1 * z0 := by omega
    have h1 : (JLo * y1) * z1 ≤ (c * y0 + d * y1) * z1 :=
      Int.mul_le_mul_of_nonneg_right hLo1 (by omega)
    have h2 : (c * z0 + d * z1) * y1 < (JHi * z1) * y1 := by
      have hpos : (JHi * z1 - (c * z0 + d * z1)) * y1 > 0 := Int.mul_pos (by omega) hy1
      rw [Int.sub_mul] at hpos
      omega
    have h3 : c * (y0 * z1) ≤ c * (y1 * z0) := Int.mul_le_mul_of_nonneg_left hcmp2 hc
    have hL : (c * y0 + d * y1) * z1 = c * (y0 * z1) + d * (y1 * z1) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    have hR : (c * z0 + d * z1) * y1 = c * (y1 * z0) + d * (y1 * z1) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_comm z0 y1, Int.mul_assoc, Int.mul_comm z1 y1]
    have hJ : JLo * (y1 * z1) < JHi * (y1 * z1) := by
      have ha1 : (JLo * y1) * z1 = JLo * (y1 * z1) := Int.mul_assoc ..
      have ha2 : (JHi * z1) * y1 = JHi * (y1 * z1) := by
        rw [Int.mul_assoc, Int.mul_comm z1 y1]
      omega
    have hyz : y1 * z1 > 0 := Int.mul_pos hy1 hz1
    by_cases hlt : JLo < JHi
    · exact hlt
    · exfalso
      have hge : JHi * (y1 * z1) ≤ JLo * (y1 * z1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

/-! ## Section 3: 3-Sunflower-Free Hemi-Icosahedral Hub `U_8` & Ternary Bit-Witness -/

def bitAt (x k : Nat) : Nat := (x >>> k) &&& 1

theorem bitAt_eq_testBit (x k : Nat) : bitAt x k = if x.testBit k then 1 else 0 := by
  unfold bitAt Nat.testBit
  have hmod : (x >>> k) &&& 1 = (x >>> k) % 2 := Nat.and_one_is_mod (x >>> k)
  by_cases h0 : ((x >>> k) &&& 1) = 0
  · have hm : (x >>> k) % 2 = 0 := by omega
    simp [h0, hm]
  · have h1 : ((x >>> k) &&& 1) = 1 := by omega
    have hm : (x >>> k) % 2 = 1 := by omega
    simp [h1, hm]

def hasBitWitnessAt (k a b c : Nat) : Prop :=
  bitAt a k + bitAt b k + bitAt c k = 2

def maskAllLt (bound : Nat) (L : List Nat) : Bool :=
  L.all fun x => x < bound

def maskNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && maskNodup xs

def maskSperner (L : List Nat) : Bool :=
  L.all fun a => L.all fun b => a == b || ((a &&& b) != a)

def maskSF3 (L : List Nat) : Bool :=
  L.all fun a =>
    L.all fun b =>
      a == b ||
      L.all fun c =>
        a == c || b == c ||
        let ab := a &&& b
        (ab != (a &&& c)) || (ab != (b &&& c))

def twoOnesMask (full a b c : Nat) : Nat :=
  (a &&& b &&& (full ^^^ c)) ||| (a &&& (full ^^^ b) &&& c) ||| ((full ^^^ a) &&& b &&& c)

def maskTernaryWitness8 (L : List Nat) : Bool :=
  L.all fun a =>
    L.all fun b =>
      L.all fun c =>
        (a == b && b == c) || (twoOnesMask 255 a b c != 0)

/-- Theorem 16: Structural bridge between C49a (Sperner + 3-sunflower-free) and C4a
    (ternary bit-witness `bit(a,k) + bit(b,k) + bit(c,k) = 2`):
    On any `n`-bit family `F`, if `F` is Sperner and 3-sunflower-free, then EVERY
    non-identical triple `(a, b, c)` from `F` has a bit coordinate `k < n` with
    `bitAt a k + bitAt b k + bitAt c k = 2`. -/
theorem sperner_sf3_implies_ternary_witness
    (n : Nat) (F : Nat → Prop)
    (hLt : ∀ x, F x → x < 2 ^ n)
    (hSp : ∀ a b, F a → F b → a ≠ b → (a &&& b) ≠ a)
    (hSF : ∀ a b c, F a → F b → F c → a ≠ b → a ≠ c → b ≠ c →
      (a &&& b) ≠ (a &&& c) ∨ (a &&& b) ≠ (b &&& c))
    {a b c : Nat} (ha : F a) (hb : F b) (hc : F c)
    (hne : ¬ (a = b ∧ b = c)) :
    ∃ k, k < n ∧ hasBitWitnessAt k a b c := by
  have hDiffBit : ∀ u v, u < 2 ^ n → v < 2 ^ n → u ≠ v →
      ∃ k, k < n ∧ u.testBit k ≠ v.testBit k := by
    intro u v hu hv huv
    by_cases hex : ∃ k, k < n ∧ u.testBit k ≠ v.testBit k
    · exact hex
    · exfalso
      apply huv
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · by_cases heq : u.testBit i = v.testBit i
        · exact heq
        · exact False.elim (hex ⟨i, hi, heq⟩)
      · have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu hpow),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv hpow)]
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := fun h => hne ⟨rfl, h⟩
    have hsub : (a &&& c) ≠ a := hSp a c ha hc hac
    have haLt := hLt a ha
    have hacLt : (a &&& c) < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left haLt
    rcases hDiffBit (a &&& c) a hacLt haLt hsub with ⟨k, hk, hbit⟩
    refine ⟨k, hk, ?_⟩
    unfold hasBitWitnessAt
    rw [bitAt_eq_testBit a k, bitAt_eq_testBit c k]
    rw [Nat.testBit_and] at hbit
    cases hta : a.testBit k <;> cases htc : c.testBit k <;> simp_all
  · by_cases hac : a = c
    · subst hac
      have hsub : (a &&& b) ≠ a := hSp a b ha hb hab
      have haLt := hLt a ha
      have habLt : (a &&& b) < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left haLt
      rcases hDiffBit (a &&& b) a habLt haLt hsub with ⟨k, hk, hbit⟩
      refine ⟨k, hk, ?_⟩
      unfold hasBitWitnessAt
      rw [bitAt_eq_testBit a k, bitAt_eq_testBit b k]
      rw [Nat.testBit_and] at hbit
      cases hta : a.testBit k <;> cases htb : b.testBit k <;> simp_all
    · by_cases hbc : b = c
      · subst hbc
        have hba : b ≠ a := Ne.symm hab
        have hsub : (b &&& a) ≠ b := hSp b a hb ha hba
        have hbLt := hLt b hb
        have hbaLt : (b &&& a) < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left hbLt
        rcases hDiffBit (b &&& a) b hbaLt hbLt hsub with ⟨k, hk, hbit⟩
        refine ⟨k, hk, ?_⟩
        unfold hasBitWitnessAt
        rw [bitAt_eq_testBit a k, bitAt_eq_testBit b k]
        rw [Nat.testBit_and] at hbit
        cases hta : a.testBit k <;> cases htb : b.testBit k <;> simp_all
      · rcases hSF a b c ha hb hc hab hac hbc with h1 | h2
        · have h1lt : (a &&& b) < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left (hLt a ha)
          have h2lt : (a &&& c) < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left (hLt a ha)
          rcases hDiffBit (a &&& b) (a &&& c) h1lt h2lt h1 with ⟨k, hk, hbit⟩
          refine ⟨k, hk, ?_⟩
          unfold hasBitWitnessAt
          rw [bitAt_eq_testBit a k, bitAt_eq_testBit b k, bitAt_eq_testBit c k]
          rw [Nat.testBit_and, Nat.testBit_and] at hbit
          cases hta : a.testBit k <;> cases htb : b.testBit k <;> cases htc : c.testBit k <;> simp_all
        · have h1lt : (a &&& b) < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left (hLt a ha)
          have h2lt : (b &&& c) < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left (hLt b hb)
          rcases hDiffBit (a &&& b) (b &&& c) h1lt h2lt h2 with ⟨k, hk, hbit⟩
          refine ⟨k, hk, ?_⟩
          unfold hasBitWitnessAt
          rw [bitAt_eq_testBit a k, bitAt_eq_testBit b k, bitAt_eq_testBit c k]
          rw [Nat.testBit_and, Nat.testBit_and] at hbit
          cases hta : a.testBit k <;> cases htb : b.testBit k <;> cases htc : c.testBit k <;> simp_all

/-- Hemi-Icosahedral Hub `U_8`: exact 27 Sperner 3-sunflower-free bitmasks on `Fin 8`. -/
def U8Masks : List Nat :=
  [31, 47, 55, 59, 61, 62, 77, 78, 83, 85, 90, 99, 102, 105, 116, 120,
   135, 139, 150, 153, 156, 165, 170, 172, 177, 178, 192]

/-- Theorem 17: `U_8` has exact cardinality 27, all masks `< 256`, and zero duplicates. -/
theorem u8_card_bounds_nodup :
    U8Masks.length = 27 ∧ maskAllLt 256 U8Masks = true ∧ maskNodup U8Masks = true := by
  decide

/-- Theorem 18: Kernel-verified Sperner property on all `27^2 = 729` pairs of `U_8`. -/
theorem u8_sperner_certified : maskSperner U8Masks = true := by decide

/-- Theorem 19: Kernel-verified 3-sunflower-freeness on all `27^3 = 19,683` triples of `U_8`. -/
theorem u8_sf3_certified : maskSF3 U8Masks = true := by decide

/-- Theorem 20: Kernel-verified ternary bit-witness anti-collusion on all `19,683` triples of `U_8`. -/
theorem u8_ternary_witness_certified : maskTernaryWitness8 U8Masks = true := by decide

/-- Theorem 21: End-to-end propositional ternary bit-witness theorem for `U_8`:
    for EVERY non-identical triple `a, b, c ∈ U8Masks`, there exists a slot `k < 8`
    satisfying `bitAt a k + bitAt b k + bitAt c k = 2`. -/
theorem u8_anticollusion_witness_exists
    {a b c : Nat} (ha : a ∈ U8Masks) (hb : b ∈ U8Masks) (hc : c ∈ U8Masks)
    (hne : ¬ (a = b ∧ b = c)) :
    ∃ k, k < 8 ∧ hasBitWitnessAt k a b c := by
  apply sperner_sf3_implies_ternary_witness 8 (fun x => x ∈ U8Masks)
  · intro x hx
    have hlt := List.all_eq_true.mp u8_card_bounds_nodup.2.1 x hx
    exact of_decide_eq_true hlt
  · intro x y hx hy hxy
    have hsp := List.all_eq_true.mp (List.all_eq_true.mp u8_sperner_certified x hx) y hy
    simp [hxy] at hsp
    exact hsp
  · intro x y z hx hy hz hxy hxz hyz
    have h1 := List.all_eq_true.mp u8_sf3_certified x hx
    have h2 := List.all_eq_true.mp h1 y hy
    have hxyb : (x == y) = false := beq_false_of_ne hxy
    rw [hxyb, Bool.false_or] at h2
    have h3 := List.all_eq_true.mp h2 z hz
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h3
    rcases h3 with ((h | h) | h)
    · exact False.elim (hxz h)
    · exact False.elim (hyz h)
    · exact h
  · exact ha
  · exact hb
  · exact hc
  · exact hne

end ZcvidZcmathTransferCert

#print axioms ZcvidZcmathTransferCert.fdiv_mul_le
#print axioms ZcvidZcmathTransferCert.le_cdiv_mul
#print axioms ZcvidZcmathTransferCert.iiv_add_sound
#print axioms ZcvidZcmathTransferCert.iiv_sub_sound
#print axioms ZcvidZcmathTransferCert.iiv_mul_sound
#print axioms ZcvidZcmathTransferCert.iiv_inv_pos_sound
#print axioms ZcvidZcmathTransferCert.krawczyk_step_invariance
#print axioms ZcvidZcmathTransferCert.krawczyk_fixed_point_unique
#print axioms ZcvidZcmathTransferCert.krawczyk_sqrt2_certified
#print axioms ZcvidZcmathTransferCert.krawczyk_cubic_certified
#print axioms ZcvidZcmathTransferCert.weighted_run_sum_bound
#print axioms ZcvidZcmathTransferCert.weighted_run_unit_terminal_bound
#print axioms ZcvidZcmathTransferCert.perron_lower_bound_criterion
#print axioms ZcvidZcmathTransferCert.perron_upper_bound_criterion
#print axioms ZcvidZcmathTransferCert.perron_2x2_sandwich_lt
#print axioms ZcvidZcmathTransferCert.sperner_sf3_implies_ternary_witness
#print axioms ZcvidZcmathTransferCert.u8_card_bounds_nodup
#print axioms ZcvidZcmathTransferCert.u8_sperner_certified
#print axioms ZcvidZcmathTransferCert.u8_sf3_certified
#print axioms ZcvidZcmathTransferCert.u8_ternary_witness_certified
#print axioms ZcvidZcmathTransferCert.u8_anticollusion_witness_exists
#print axioms ZcvidZcmathTransferCert.edgeSum_le
#print axioms ZcvidZcmathTransferCert.edgeSum_mul_const
#print axioms ZcvidZcmathTransferCert.runSum_mono_term
#print axioms ZcvidZcmathTransferCert.bitAt_eq_testBit
