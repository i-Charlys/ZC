/-!
# ZC Leech Lattice `Λ₂₄` & Extended Binary Golay Code `G₂₄` Formal Certificate (`ZcvidLeechLatticeCert.lean`)

Pure Lean 4.36.0 Core formalization (0 imports, zero Mathlib, zero `sorry`/`sorryAx`,
zero `native_decide`, `-DwarningAsError=true`, axioms strictly within
`{propext, Classical.choice, Quot.sound}`).

Mechanically certifies the exact mathematical foundations of `csrc/zcvid_leech_vq.h`,
aligned with `mathinc_sphere_packing_8_24` (`GolayConcrete`, bordered Paley-11 parity matrix `B`)
and `anthropic_lattices` (`IsLeechWord`, `√8 · Λ₂₄` integer characterization):

1. **Canonical `[24, 12, 8]` Extended Binary Golay Code `G₂₄`**:
   - Exact bordered Paley-11 circulant `12 × 12` parity matrix `B` (bit-for-bit identical to
     `ZC_GOLAY_B` in `csrc/zcvid_leech_vq.h`) and its transpose `Bᵀ` (`ZC_GOLAY_BT`).
   - Exact orthogonality `B Bᵀ ≡ I₁₂ (mod 2)`, `Bᵀ B ≡ I₁₂ (mod 2)`, and generator
     self-orthogonality `G Gᵀ ≡ 0 (mod 2)`.
   - Universal XOR-popcount identity `wt(a ⊕ b) + 2 wt(a ∧ b) = wt(a) + wt(b)`,
     codeword linearity `encode (m₁ ⊕ m₂) = encode m₁ ⊕ encode m₂`,
     universal self-orthogonality across all `4096 × 4096` codeword pairs, and
     universal doubly-even property (`4 ∣ wt(encode m)` for all `m < 4096`).
   - Exact minimum distance `d_min = 8` (`∀ m < 4096, m ≠ 0 → wt(encode m) ≥ 8`),
     exact pairwise distance `≥ 8`, exact weight enumerator `(1, 759, 2576, 759, 1)`
     summing to `4096`, and 3-error unique-decoding radius theorem.

2. **Leech Lattice `Λ₂₄` (Scaled by `√8`, Minimal Squared Norm `32`)**:
   - Exact kissing number decomposition `1104 + 97152 + 98304 = 196560`
     (`C(24, 2) · 4 + 759 · 2⁷ + 4096 · 24 = 196560`) and exact `pair24` bijection (`0..275`).
   - Universal `IsLeechInt` membership & exact norm-32 theorems for ALL THREE minimal-shell shapes:
     * Type-2: `(±4², 0²²)` for all `0 ≤ i ≠ j < 24` and all signs.
     * Type-3: `(±2⁸, 0¹⁶)` for all `759` Golay octads and all even-minus-count sign assignments.
     * Type-4: `(∓3¹, ±1²³)` for all `4096` Golay codewords and all `24` positions `p`.
   - Universal **Even Lattice Theorem**: `∀ x, IsLeechInt x → 16 ∣ ∑ i, xᵢ²`
     (so Euclidean `‖x / √8‖² = (∑ xᵢ²) / 8` is an even integer).
   - Universal **Integral Lattice Theorem**: `∀ x y, IsLeechInt x → IsLeechInt y → 8 ∣ ∑ i, xᵢ yᵢ`
     (so Euclidean `⟨x / √8, y / √8⟩ = (∑ xᵢ yᵢ) / 8` is an integer).
   - Universal **No-Roots Theorem**: `∀ x, IsLeechInt x → ∑ i, xᵢ² ≠ 16`
     (so `Λ₂₄` has zero vectors of Euclidean squared norm `2`, certifying `32` / Euclidean `4`
     as the exact minimal nonzero squared norm).
   - Honest true effective `bpw` exact rational arithmetic for 32-bit (`4/3` bpw),
     36-bit (`1.50` bpw payload), and 48-bit (`2.00` bpw payload) packed modes.
-/

namespace ZcvidLeechLatticeCert

/-! ## Section 1: Bitwise Helpers & Canonical Paley-11 Parity Matrix `B` -/

/-- Exact bounded-width bit popcount over `k` LSBs. -/
def popcntAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + popcntAux k (n / 2)

/-- Exact 12-bit popcount. -/
def popcnt12 (n : Nat) : Nat := popcntAux 12 n

/-- Exact 24-bit popcount. -/
def popcnt24 (n : Nat) : Nat := popcntAux 24 n

/-- Extract bit `k` of `n` as `0` or `1` (`Nat`). -/
def bitAt (n k : Nat) : Nat := (n / (2 ^ k)) % 2

/-- Universal Bool check `∀ i < n, p i = true`. -/
def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allRange k p && p k

private theorem allRange_spec : ∀ n (p : Nat → Bool),
    allRange n p = true → ∀ k, k < n → p k = true
  | 0, _, _, _, hk => by omega
  | n + 1, p, h, k, hk => by
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hlt : k < n
    · exact allRange_spec n p h.1 k hlt
    · have heq : k = n := by omega
      subst heq
      exact h.2

/-- Paley-11 quadratic residue set `{1, 3, 4, 5, 9} ⊆ ℤ/11ℤ` (matches `mathinc_sphere_packing_8_24`). -/
def isQuadRes11 (d : Nat) : Bool :=
  let r := d % 11
  r == 1 || r == 3 || r == 4 || r == 5 || r == 9

/-- Paley-11 bordered circulant matrix entry `B_{i,j} ∈ {0, 1}` for `i, j < 12`. -/
def paleyBEntry (i j : Nat) : Nat :=
  if i == 0 then
    if j == 0 then 0 else 1
  else if j == 0 then
    1
  else
    let diff := (j + 11 - i) % 11
    if isQuadRes11 diff then 0 else 1

/-- Canonical `12 × 12` Golay parity matrix `B` rows (`ZC_GOLAY_B` in `csrc/zcvid_leech_vq.h`). -/
def golayB (i : Nat) : Nat :=
  match i with
  | 0  => 0xFFE
  | 1  => 0xB8B
  | 2  => 0x717
  | 3  => 0xE2D
  | 4  => 0xC5B
  | 5  => 0x8B7
  | 6  => 0x16F
  | 7  => 0x2DD
  | 8  => 0x5B9
  | 9  => 0xB71
  | 10 => 0x6E3
  | 11 => 0xDC5
  | _  => 0

/-- Transpose `Bᵀ` rows (`ZC_GOLAY_BT` in `csrc/zcvid_leech_vq.h`). -/
def golayBT (i : Nat) : Nat :=
  match i with
  | 0  => 0xFFE
  | 1  => 0x477
  | 2  => 0x8ED
  | 3  => 0x1DB
  | 4  => 0x3B5
  | 5  => 0x769
  | 6  => 0xED1
  | 7  => 0xDA3
  | 8  => 0xB47
  | 9  => 0x68F
  | 10 => 0xD1D
  | 11 => 0xA3B
  | _  => 0

/-- Generator matrix `G = [I₁₂ | B]` row `i < 12` as a 24-bit integer. -/
def golayGenRow (i : Nat) : Nat :=
  (2 ^ i) + golayB i * 4096

/-- Exact systematic encoder `G₂₄ : [0..4095] → [0..2²⁴ - 1]`. -/
def golayParityAux : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, m =>
      let prev := golayParityAux i m
      if bitAt m i == 1 then prev ^^^ golayB i else prev

def golayParity (m : Nat) : Nat := golayParityAux 12 m

def golayEncode (m : Nat) : Nat := (m % 4096) + golayParity m * 4096

/-- Theorem 1: The 12 hex constants `golayB` match the exact Paley-11 quadratic-residue formula
    from `mathinc_sphere_packing_8_24:GolayConcrete`. -/
theorem golay_B_matches_paley11 :
    allRange 12 (fun i =>
      allRange 12 (fun j =>
        decide (bitAt (golayB i) j == paleyBEntry i j))) = true := by decide

/-- Theorem 2: `golayBT` is the exact bit-transpose of `golayB` (`Bᵀ_{j,i} = B_{i,j}`). -/
theorem golay_B_BT_transpose :
    allRange 12 (fun i =>
      allRange 12 (fun j =>
        decide (bitAt (golayBT j) i == bitAt (golayB i) j))) = true := by decide

/-- Theorem 3: `B Bᵀ ≡ I₁₂ (mod 2)` and `Bᵀ B ≡ I₁₂ (mod 2)`. -/
theorem golay_B_orthogonal_mod2 :
    allRange 12 (fun i =>
      allRange 12 (fun j =>
        decide ((popcnt12 (golayB i &&& golayB j) % 2) == (if i == j then 1 else 0)) &&
        decide ((popcnt12 (golayBT i &&& golayBT j) % 2) == (if i == j then 1 else 0)))) = true := by
  decide

/-- Theorem 4: Generator self-orthogonality `G Gᵀ ≡ 0 (mod 2)` for all `12 × 12` generator row pairs. -/
theorem golay_generator_self_orthogonal :
    allRange 12 (fun i =>
      allRange 12 (fun j =>
        decide (popcnt24 (golayGenRow i &&& golayGenRow j) % 2 == 0))) = true := by decide

/-- Theorem 5: Every generator row of `G = [I₁₂ | B]` is doubly-even (`wt(G₀) = 12`, `wt(G₁..₁₁) = 8`). -/
theorem golay_generator_rows_doubly_even :
    popcnt24 (golayGenRow 0) = 12 ∧
    allRange 11 (fun k => decide (popcnt24 (golayGenRow (k + 1)) == 8)) = true := by decide

/-! ## Section 2: General Bitwise Algebra & Universal Self-Orthogonality / Doubly-Even Proofs -/

private theorem testBit_eq_decide (n k : Nat) :
    n.testBit k = decide (bitAt n k = 1) := by
  unfold bitAt
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : (n / 2 ^ k) % 2 = 1
  · simp [h]
  · have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h0 : (n / 2 ^ k) % 2 = 0 := by omega
    simp [h0]

private theorem bitAt_xor (a b k : Nat) :
    bitAt (a ^^^ b) k = (bitAt a k + bitAt b k) % 2 := by
  have htb : (a ^^^ b).testBit k = xor (a.testBit k) (b.testBit k) := Nat.testBit_xor a b k
  rw [testBit_eq_decide, testBit_eq_decide, testBit_eq_decide] at htb
  have h1 : bitAt a k < 2 := Nat.mod_lt _ (by omega)
  have h2 : bitAt b k < 2 := Nat.mod_lt _ (by omega)
  have h3 : bitAt (a ^^^ b) k < 2 := Nat.mod_lt _ (by omega)
  by_cases ha : bitAt a k = 0 <;> by_cases hb : bitAt b k = 0
  · simp [ha, hb] at htb; omega
  · have hb1 : bitAt b k = 1 := by omega
    simp [ha, hb1] at htb; omega
  · have ha1 : bitAt a k = 1 := by omega
    simp [ha1, hb] at htb; omega
  · have ha1 : bitAt a k = 1 := by omega
    have hb1 : bitAt b k = 1 := by omega
    simp [ha1, hb1] at htb; omega

private theorem bitAt_and (a b k : Nat) :
    bitAt (a &&& b) k = bitAt a k * bitAt b k := by
  have htb : (a &&& b).testBit k = (a.testBit k && b.testBit k) := Nat.testBit_and a b k
  rw [testBit_eq_decide, testBit_eq_decide, testBit_eq_decide] at htb
  have h1 : bitAt a k < 2 := Nat.mod_lt _ (by omega)
  have h2 : bitAt b k < 2 := Nat.mod_lt _ (by omega)
  have h3 : bitAt (a &&& b) k < 2 := Nat.mod_lt _ (by omega)
  by_cases ha : bitAt a k = 0 <;> by_cases hb : bitAt b k = 0
  · simp [ha, hb] at htb ⊢; omega
  · have hb1 : bitAt b k = 1 := by omega
    simp [ha, hb1] at htb ⊢; omega
  · have ha1 : bitAt a k = 1 := by omega
    simp [ha1, hb] at htb ⊢; omega
  · have ha1 : bitAt a k = 1 := by omega
    have hb1 : bitAt b k = 1 := by omega
    simp [ha1, hb1] at htb ⊢; omega

private theorem bit_xor_div2 (a b : Nat) :
    (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  change (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1)
  rw [Nat.shiftRight_xor_distrib]

private theorem bit_and_div2 (a b : Nat) :
    (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  change (a &&& b) >>> 1 = (a >>> 1) &&& (b >>> 1)
  rw [Nat.shiftRight_and_distrib]

private theorem bit_xor_mod2 (a b : Nat) :
    (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := bitAt_xor a b 0
  unfold bitAt at h
  simpa using h

private theorem bit_and_mod2 (a b : Nat) :
    (a &&& b) % 2 = (a % 2) * (b % 2) := by
  have h := bitAt_and a b 0
  unfold bitAt at h
  simpa using h

/-- Theorem 6: Universal popcount inclusion-exclusion identity:
    `popcnt(a ⊕ b) + 2 · popcnt(a ∧ b) = popcnt(a) + popcnt(b)`. -/
theorem popcnt_xor_add_two_and :
    ∀ k a b : Nat, popcntAux k (a ^^^ b) + 2 * popcntAux k (a &&& b) = popcntAux k a + popcntAux k b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    simp only [popcntAux, bit_xor_div2, bit_and_div2, bit_xor_mod2, bit_and_mod2]
    have ih := popcnt_xor_add_two_and k (a / 2) (b / 2)
    have ha : a % 2 < 2 := Nat.mod_lt a (by omega)
    have hb : b % 2 < 2 := Nat.mod_lt b (by omega)
    by_cases ha0 : a % 2 = 0 <;> by_cases hb0 : b % 2 = 0
    · simp [ha0, hb0]; omega
    · have hb1 : b % 2 = 1 := by omega
      simp [ha0, hb1]; omega
    · have ha1 : a % 2 = 1 := by omega
      simp [ha1, hb0]; omega
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      simp [ha1, hb1]; omega

/-- Theorem 7: Algebraic doubly-even closure: XOR of two doubly-even orthogonal words is doubly-even. -/
theorem doubly_even_of_orthogonal_xor (a b : Nat)
    (ha : popcnt24 a % 4 = 0)
    (hb : popcnt24 b % 4 = 0)
    (horth : popcnt24 (a &&& b) % 2 = 0) :
    popcnt24 (a ^^^ b) % 4 = 0 := by
  have h := popcnt_xor_add_two_and 24 a b
  change popcnt24 (a ^^^ b) + 2 * popcnt24 (a &&& b) = popcnt24 a + popcnt24 b at h
  omega

/-- Theorem 8: Triangle inequality for 24-bit Hamming distance `wt(a ⊕ c) ≤ wt(a ⊕ b) + wt(b ⊕ c)`. -/
theorem hamming_triangle (a b c : Nat) :
    popcnt24 (a ^^^ c) ≤ popcnt24 (a ^^^ b) + popcnt24 (b ^^^ c) := by
  have h1 := popcnt_xor_add_two_and 24 (a ^^^ b) (b ^^^ c)
  have hcancel : (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c := by
    rw [Nat.xor_assoc, ← Nat.xor_assoc b b c, Nat.xor_self, Nat.zero_xor]
  rw [hcancel] at h1
  change popcnt24 (a ^^^ c) + 2 * popcnt24 ((a ^^^ b) &&& (b ^^^ c)) =
    popcnt24 (a ^^^ b) + popcnt24 (b ^^^ c) at h1
  omega

/-- Theorem 9: Exact 3-error unique-decoding radius: if two codewords `c₁, c₂` satisfy
    `wt(c₁ ⊕ c₂) ≥ 8`, no received word `r` lies within Hamming distance `≤ 3` of both. -/
theorem golay_3_error_unique_decoding (c1 c2 r : Nat)
    (hdist : popcnt24 (c1 ^^^ c2) ≥ 8)
    (h1 : popcnt24 (c1 ^^^ r) ≤ 3)
    (h2 : popcnt24 (r ^^^ c2) ≤ 3) : False := by
  have htri := hamming_triangle c1 r c2
  omega

/-! ## Section 3: Exact Exhaustive Verification Over All 4096 `G₂₄` Codewords (Zero `native_decide`) -/

/-- Histogram record for the exact weight enumerator of `G₂₄`. -/
structure GolayHist where
  w0     : Nat
  w8     : Nat
  w12    : Nat
  w16    : Nat
  w24    : Nat
  wOther : Nat
  deriving DecidableEq

def golayHistEmpty : GolayHist := ⟨0, 0, 0, 0, 0, 0⟩

def golayHistAdd (w : Nat) (h : GolayHist) : GolayHist :=
  match w with
  | 0  => { h with w0     := h.w0 + 1 }
  | 8  => { h with w8     := h.w8 + 1 }
  | 12 => { h with w12    := h.w12 + 1 }
  | 16 => { h with w16    := h.w16 + 1 }
  | 24 => { h with w24    := h.w24 + 1 }
  | _  => { h with wOther := h.wOther + 1 }

/-- Fast 24-bit popcount split across two 12-bit halves `(lo, hi)`. -/
def popcntPair (lo hi : Nat) : Nat := popcnt12 lo + popcnt12 hi

/-- Depth-12 binary-tree evaluator over all `2^d` combinations of `golayB 0..d-1`. -/
def golayHistTree : Nat → Nat → Nat → GolayHist → GolayHist
  | 0, lo, hi, acc => golayHistAdd (popcntPair lo hi) acc
  | i + 1, lo, hi, acc =>
      let acc0 := golayHistTree i lo hi acc
      golayHistTree i (lo + 2 ^ i) (hi ^^^ golayB i) acc0

/-- Check predicate over all `2^d` pairs `(m, golayParityAux d m)` in depth `d`. -/
def allGolayTree : Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | 0, m, p, pred => pred m p
  | i + 1, m, p, pred =>
      allGolayTree i m p pred &&
      allGolayTree i (m + 2 ^ i) (p ^^^ golayB i) pred

private theorem xor_lt_4096 {a b : Nat} (ha : a < 4096) (hb : b < 4096) : a ^^^ b < 4096 :=
  Nat.xor_lt_two_pow (n := 12) ha hb

private theorem bitAt_lt_pow2 : ∀ (i m : Nat), m < 2 ^ i → bitAt m i = 0 := by
  intro i m hm
  unfold bitAt
  have h0 : m / 2 ^ i = 0 := Nat.div_eq_of_lt hm
  rw [h0]

private theorem bitAt_add_pow2_self (i m : Nat) (hm : m < 2 ^ i) :
    bitAt (m + 2 ^ i) i = 1 := by
  unfold bitAt
  have h1 : (m + 2 ^ i) / 2 ^ i = m / 2 ^ i + 1 := Nat.add_div_right m (Nat.two_pow_pos i)
  have h0 : m / 2 ^ i = 0 := Nat.div_eq_of_lt hm
  rw [h1, h0]

private theorem bitAt_add_pow2_lt (j i m : Nat) (hji : j < i) :
    bitAt (m + 2 ^ i) j = bitAt m j := by
  unfold bitAt
  have hdiv : 2 ^ j ∣ 2 ^ i := Nat.pow_dvd_pow 2 (Nat.le_of_lt hji)
  rcases hdiv with ⟨q, hq⟩
  have hq_even : q % 2 = 0 := by
    have hpow : 2 ^ (j + 1) ∣ 2 ^ i := Nat.pow_dvd_pow 2 hji
    rcases hpow with ⟨r, hr⟩
    have hpow_eq : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
    rw [hpow_eq, Nat.mul_assoc] at hr
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hqr : q = 2 * r := Nat.eq_of_mul_eq_mul_left hpos (hq.symm.trans hr)
    omega
  rw [hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  omega

private theorem golayParityAux_add_pow2 : ∀ (k i m : Nat), k ≤ i →
    golayParityAux k (m + 2 ^ i) = golayParityAux k m
  | 0, _, _, _ => rfl
  | k + 1, i, m, hki => by
    simp only [golayParityAux]
    have hlt : k < i := by omega
    rw [bitAt_add_pow2_lt k i m hlt, golayParityAux_add_pow2 k i m (by omega)]

private theorem allGolayTree_spec : ∀ (d m0 p0 : Nat) (pred : Nat → Nat → Bool),
    ∀ k, k < 2 ^ d →
      allGolayTree d m0 p0 pred = true →
      pred (m0 + k) (p0 ^^^ golayParityAux d k) = true := by
  intro d
  induction d with
  | zero =>
    intro m0 p0 pred k hk htree
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [allGolayTree, golayParityAux, Nat.add_zero, Nat.xor_zero] at htree ⊢
    exact htree
  | succ d ih =>
    intro m0 p0 pred k hk htree
    simp only [allGolayTree, Bool.and_eq_true] at htree
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]; omega
    by_cases hlt : k < 2 ^ d
    · have hbit : bitAt k d = 0 := bitAt_lt_pow2 d k hlt
      have hpar : golayParityAux (d + 1) k = golayParityAux d k := by
        simp [golayParityAux, hbit]
      rw [hpar]
      exact ih m0 p0 pred k hlt htree.1
    · let k' := k - 2 ^ d
      have hk' : k' < 2 ^ d := by omega
      have hkeq : k = k' + 2 ^ d := by omega
      have hbit : bitAt (k' + 2 ^ d) d = 1 := bitAt_add_pow2_self d k' hk'
      have hpar : golayParityAux (d + 1) (k' + 2 ^ d) = golayParityAux d k' ^^^ golayB d := by
        simp [golayParityAux, hbit, golayParityAux_add_pow2 d d k' (Nat.le_refl d)]
      have hres := ih (m0 + 2 ^ d) (p0 ^^^ golayB d) pred k' hk' htree.2
      rw [hkeq, hpar]
      have hadd : m0 + (k' + 2 ^ d) = (m0 + 2 ^ d) + k' := by omega
      have hxor : p0 ^^^ (golayParityAux d k' ^^^ golayB d) =
                  (p0 ^^^ golayB d) ^^^ golayParityAux d k' := by
        rw [Nat.xor_comm (golayParityAux d k') (golayB d), Nat.xor_assoc]
      rw [hadd, hxor]
      exact hres

private theorem popcnt24_encode_eq (m p : Nat) (hm : m < 4096) :
    popcnt24 (m + p * 4096) = popcntPair m p := by
  have aux : ∀ (k a b : Nat), a < 2 ^ k →
      popcntAux (k + 12) (a + b * 2 ^ k) = popcntAux k a + popcntAux 12 b := by
    intro k
    induction k with
    | zero =>
      intro a b ha
      have ha0 : a = 0 := by omega
      subst ha0
      simp [popcntAux]
    | succ k ih =>
      intro a b ha
      have hstep : (k + 1) + 12 = (k + 12) + 1 := by omega
      conv => lhs; rw [hstep, popcntAux]
      conv => rhs; rw [popcntAux]
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hmod : (a + b * 2 ^ (k + 1)) % 2 = a % 2 := by
        rw [hpow, ← Nat.mul_assoc]
        omega
      have hdiv : (a + b * 2 ^ (k + 1)) / 2 = a / 2 + b * 2 ^ k := by
        rw [hpow, ← Nat.mul_assoc]
        omega
      rw [hmod, hdiv]
      have ha' : a / 2 < 2 ^ k := by
        rw [hpow] at ha
        omega
      rw [ih (a / 2) b ha']
      omega
  have h24 : (24 : Nat) = 12 + 12 := rfl
  have h4096 : (4096 : Nat) = 2 ^ 12 := rfl
  change popcntAux 24 (m + p * 4096) = popcntAux 12 m + popcntAux 12 p
  rw [h24, h4096]
  exact aux 12 m p hm

set_option maxRecDepth 40000 in
private theorem golay_all_4096_tree_check :
    allGolayTree 12 0 0 (fun m p =>
      let w := popcntPair m p
      decide (w % 4 == 0) && decide (m == 0 || w ≥ 8)) = true := by decide

set_option maxRecDepth 40000 in
/-- Theorem 10: Exact weight enumerator of `G₂₄` over ALL 4096 codewords:
    `A₀ = 1, A₈ = 759, A₁₂ = 2576, A₁₆ = 759, A₂₄ = 1`, zero codewords of any other weight,
    and `1 + 759 + 2576 + 759 + 1 = 4096` (pure kernel reduction, ZERO `native_decide`). -/
theorem golay_weight_enumerator_exact :
    golayHistTree 12 0 0 golayHistEmpty = ⟨1, 759, 2576, 759, 1, 0⟩ ∧
    1 + 759 + 2576 + 759 + 1 = 4096 := by decide

/-- Theorem 11: Every one of the 4096 `G₂₄` codewords is doubly-even (`4 ∣ wt(encode m)`),
    and every nonzero codeword has Hamming weight `≥ 8` (`d_min = 8`). -/
theorem golay_doubly_even_and_min_distance_8 (m : Nat) (hm : m < 4096) :
    popcnt24 (golayEncode m) % 4 = 0 ∧ (m ≠ 0 → popcnt24 (golayEncode m) ≥ 8) := by
  have hspec := allGolayTree_spec 12 0 0
    (fun m p =>
      let w := popcntPair m p
      decide (w % 4 == 0) && decide (m == 0 || w ≥ 8))
    m hm golay_all_4096_tree_check
  simp only [Nat.zero_add, Nat.zero_xor, Bool.and_eq_true, decide_eq_true_eq,
             beq_iff_eq, Bool.or_eq_true] at hspec
  have henc : popcnt24 (golayEncode m) = popcntPair m (golayParity m) := by
    unfold golayEncode golayParity
    rw [Nat.mod_eq_of_lt hm]
    exact popcnt24_encode_eq m (golayParityAux 12 m) hm
  rw [henc]
  refine ⟨hspec.1, fun hnz => ?_⟩
  rcases hspec.2 with h0 | hge
  · exact False.elim (hnz h0)
  · exact hge

private theorem golayParityAux_xor : ∀ (k m1 m2 : Nat),
    golayParityAux k (m1 ^^^ m2) = golayParityAux k m1 ^^^ golayParityAux k m2
  | 0, _, _ => by simp [golayParityAux]
  | k + 1, m1, m2 => by
    simp only [golayParityAux]
    rw [golayParityAux_xor k m1 m2, bitAt_xor m1 m2 k]
    have h1 : bitAt m1 k < 2 := Nat.mod_lt _ (by omega)
    have h2 : bitAt m2 k < 2 := Nat.mod_lt _ (by omega)
    by_cases ha : bitAt m1 k = 0 <;> by_cases hb : bitAt m2 k = 0
    · simp [ha, hb]
    · have hb1 : bitAt m2 k = 1 := by omega
      simp [ha, hb1, Nat.xor_assoc]
    · have ha1 : bitAt m1 k = 1 := by omega
      simp [ha1, hb, Nat.xor_assoc, Nat.xor_comm (golayB k)]
    · have ha1 : bitAt m1 k = 1 := by omega
      have hb1 : bitAt m2 k = 1 := by omega
      simp only [ha1, hb1, show (1 + 1) % 2 = 0 by omega, beq_self_eq_true, ↓reduceIte,
                 show (0 == 1) = false by decide, Bool.false_eq_true]
      rw [Nat.xor_assoc, ← Nat.xor_assoc (golayB k) (golayParityAux k m2) (golayB k),
          Nat.xor_comm (golayB k) (golayParityAux k m2),
          Nat.xor_assoc (golayParityAux k m2) (golayB k) (golayB k),
          Nat.xor_self, Nat.xor_zero]

private theorem bitAt_add_mul_4096 (a b i : Nat) (ha : a < 4096) :
    bitAt (a + b * 4096) i = if i < 12 then bitAt a i else bitAt b (i - 12) := by
  unfold bitAt
  by_cases hi : i < 12
  · simp only [hi, ↓reduceIte]
    have hdiv : 2 ^ i ∣ 2 ^ 12 := Nat.pow_dvd_pow 2 (Nat.le_of_lt hi)
    rcases hdiv with ⟨q, hq⟩
    have hq_even : q % 2 = 0 := by
      have hpow : 2 ^ (i + 1) ∣ 2 ^ 12 := Nat.pow_dvd_pow 2 hi
      rcases hpow with ⟨r, hr⟩
      have hpow_eq : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
      rw [hpow_eq, Nat.mul_assoc] at hr
      have hqr : q = 2 * r := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) (hq.symm.trans hr)
      omega
    have h4096 : (4096 : Nat) = 2 ^ 12 := rfl
    rw [h4096, hq, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have hbq : (b * q) % 2 = 0 := by
      let qh := q / 2
      have hq2 : q = 2 * qh := by omega
      have hbm : b * q = 2 * (b * qh) := by rw [hq2, Nat.mul_left_comm]
      rw [hbm]; omega
    omega
  · simp only [hi, ↓reduceIte]
    have hge : 12 ≤ i := by omega
    have hpow : 2 ^ i = 4096 * 2 ^ (i - 12) := by
      have hadd : i = 12 + (i - 12) := by omega
      conv => lhs; rw [hadd]
      rw [Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by omega : 0 < 4096),
        Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem xor_add_mul_4096 (a1 b1 a2 b2 : Nat) (ha1 : a1 < 4096) (ha2 : a2 < 4096) :
    (a1 + b1 * 4096) ^^^ (a2 + b2 * 4096) = (a1 ^^^ a2) + (b1 ^^^ b2) * 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_eq_decide, testBit_eq_decide, bitAt_xor,
      bitAt_add_mul_4096 a1 b1 i ha1, bitAt_add_mul_4096 a2 b2 i ha2,
      bitAt_add_mul_4096 (a1 ^^^ a2) (b1 ^^^ b2) i (xor_lt_4096 ha1 ha2)]
  by_cases hi : i < 12
  · simp [hi, bitAt_xor]
  · simp [hi, bitAt_xor]

/-- Theorem 12: Linearity of `golayEncode` over `GF(2)`:
    `golayEncode (m₁ ⊕ m₂) = golayEncode m₁ ⊕ golayEncode m₂` for all `m₁, m₂ < 4096`. -/
theorem golay_encode_linear_xor (m1 m2 : Nat) (h1 : m1 < 4096) (h2 : m2 < 4096) :
    golayEncode (m1 ^^^ m2) = golayEncode m1 ^^^ golayEncode m2 := by
  have h12 : m1 ^^^ m2 < 4096 := xor_lt_4096 h1 h2
  unfold golayEncode golayParity
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h12,
      golayParityAux_xor, xor_add_mul_4096 m1 _ m2 _ h1 h2]

/-- Theorem 13: Pairwise minimum distance `d_min = 8` across ALL `4096 × 4095` distinct codeword pairs. -/
theorem golay_pairwise_min_distance_8 (m1 m2 : Nat) (h1 : m1 < 4096) (h2 : m2 < 4096)
    (hne : m1 ≠ m2) : popcnt24 (golayEncode m1 ^^^ golayEncode m2) ≥ 8 := by
  rw [← golay_encode_linear_xor m1 m2 h1 h2]
  have h12 : m1 ^^^ m2 < 4096 := xor_lt_4096 h1 h2
  have hnz : m1 ^^^ m2 ≠ 0 := by
    intro h0
    have heq : m1 = m1 ^^^ (m1 ^^^ m2) := by rw [h0, Nat.xor_zero]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at heq
    exact hne heq
  exact (golay_doubly_even_and_min_distance_8 (m1 ^^^ m2) h12).2 hnz

/-- Theorem 14: Universal self-orthogonality across ALL `4096 × 4096` pairs of `G₂₄` codewords:
    `popcnt24 (golayEncode m₁ &&& golayEncode m₂) % 2 = 0`. -/
theorem golay_all_4096_self_orthogonal (m1 m2 : Nat) (h1 : m1 < 4096) (h2 : m2 < 4096) :
    popcnt24 (golayEncode m1 &&& golayEncode m2) % 2 = 0 := by
  have hde1 := (golay_doubly_even_and_min_distance_8 m1 h1).1
  have hde2 := (golay_doubly_even_and_min_distance_8 m2 h2).1
  have h12 : m1 ^^^ m2 < 4096 := xor_lt_4096 h1 h2
  have hde12 := (golay_doubly_even_and_min_distance_8 (m1 ^^^ m2) h12).1
  rw [golay_encode_linear_xor m1 m2 h1 h2] at hde12
  have hinc := popcnt_xor_add_two_and 24 (golayEncode m1) (golayEncode m2)
  change popcnt24 (golayEncode m1 ^^^ golayEncode m2) +
         2 * popcnt24 (golayEncode m1 &&& golayEncode m2) =
         popcnt24 (golayEncode m1) + popcnt24 (golayEncode m2) at hinc
  omega

/-! ## Section 4: Leech Lattice `Λ₂₄` (`√8 · Λ₂₄`) Membership, Even/Integral/No-Roots, & Kissing Number -/

/-- Exact zero-LUT pair-24 encoder matching `zc_leech_pair24_encode` in `csrc/zcvid_leech_vq.h`. -/
def pair24Encode (i j : Nat) : Nat :=
  (i * (47 - i)) / 2 + (j - i - 1)

/-- Structurally recursive zero-LUT pair-24 decoder matching `zc_leech_pair24_decode`. -/
def pair24DecodeAux : Nat → Nat → Nat → Nat × Nat
  | 0, i, rem => (i, i + 1 + rem)
  | fuel + 1, i, rem =>
      if i < 22 && rem ≥ 23 - i then
        pair24DecodeAux fuel (i + 1) (rem - (23 - i))
      else
        (i, i + 1 + rem)

def pair24Decode (pairIdx : Nat) : Nat × Nat := pair24DecodeAux 24 0 pairIdx

/-- Theorem 15: Exact Leech kissing number arithmetic:
    `1104 (Type-2) + 97152 (Type-3) + 98304 (Type-4) = 196560`. -/
theorem leech_kissing_number_196560 :
    (24 * 23) / 2 = 276 ∧
    276 * 4 = 1104 ∧
    759 * (2 ^ 7) = 97152 ∧
    4096 * 24 = 98304 ∧
    1104 + 97152 + 98304 = 196560 ∧
    196560 < 2 ^ 18 := by decide

set_option maxRecDepth 20000 in
/-- Theorem 16: Exact zero-LUT pair-24 bijection for all `C(24, 2) = 276` pairs `0 ≤ i < j < 24`. -/
theorem leech_pair24_bijection :
    allRange 24 (fun i =>
      allRange 24 (fun j =>
        if i < j then
          decide (pair24Encode i j < 276) &&
          decide (pair24Decode (pair24Encode i j) == (i, j))
        else true)) = true := by decide

/-- Sum `f 0 + ... + f (n - 1)` over `Int`. -/
def sumIntN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumIntN k f + f k

/-- Sum over 24 coordinates `0..23`. -/
def sum24 (f : Nat → Int) : Int := sumIntN 24 f

/-- Squared Euclidean norm in `√8 · Λ₂₄`: `∑_{i=0..23} x(i)²`. -/
def sumSq24 (x : Nat → Int) : Int := sum24 (fun i => x i * x i)

/-- Euclidean dot product in `√8 · Λ₂₄`: `∑_{i=0..23} x(i) * y(i)`. -/
def dot24 (x y : Nat → Int) : Int := sum24 (fun i => x i * y i)

/-- Exact integer Leech Lattice (`√8 · Λ₂₄`) membership predicate (matches `anthropic_lattices:IsLeechWord`
    and `zc_leech_is_member_i32` in `csrc/zcvid_leech_vq.h`):
    `x ∈ √8 · Λ₂₄` iff there exist `m : Int`, `y : Nat → Int`, and `msg < 4096` such that:
      1. `∀ i < 24, x i = m + 2 * y i`
      2. `∀ i < 24, y i % 2 = (bitAt (golayEncode msg) i : Int)`
      3. `(sum24 x - 4 * m) % 8 = 0`. -/
def IsLeechInt (x : Nat → Int) : Prop :=
  ∃ (m : Int) (y : Nat → Int) (msg : Nat),
    msg < 4096 ∧
    (∀ i, i < 24 → x i = m + 2 * y i) ∧
    (∀ i, i < 24 → y i % 2 = (bitAt (golayEncode msg) i : Int)) ∧
    (sum24 x - 4 * m) % 8 = 0

private theorem sumIntN_add (n : Nat) (f g : Nat → Int) :
    sumIntN n (fun i => f i + g i) = sumIntN n f + sumIntN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumIntN, ih]
    omega

private theorem sumIntN_const (n : Nat) (c : Int) :
    sumIntN n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumIntN]
  | succ k ih =>
    simp only [sumIntN, ih]
    have hmul : ((k + 1 : Nat) : Int) * c = (k : Int) * c + c := by
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk, Int.add_mul, Int.one_mul]
    omega

private theorem sumIntN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumIntN n (fun i => c * f i) = c * sumIntN n f := by
  induction n with
  | zero => simp [sumIntN]
  | succ k ih =>
    simp only [sumIntN, ih, Int.mul_add]

private theorem sumIntN_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumIntN n f = sumIntN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumIntN]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumIntN_mod_eq (n : Nat) (d : Int) (hd : d = 2 ∨ d = 4) (f g : Nat → Int)
    (h : ∀ i, i < n → (f i - g i) % d = 0) :
    (sumIntN n f - sumIntN n g) % d = 0 := by
  induction n with
  | zero => simp [sumIntN]
  | succ k ih =>
    simp only [sumIntN]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    rcases hd with rfl | rfl <;> omega

private theorem popcntAux_succ_msb : ∀ (n u : Nat),
    popcntAux (n + 1) u = popcntAux n u + bitAt u n := by
  intro n
  induction n with
  | zero =>
    intro u
    simp [popcntAux, bitAt]
  | succ n ihn =>
    intro u
    rw [popcntAux, ihn (u / 2), popcntAux]
    have hbit : bitAt (u / 2) n = bitAt u (n + 1) := by
      unfold bitAt
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hbit]
    omega

private theorem sumIntN_bitAt_eq_popcnt : ∀ (k w : Nat),
    sumIntN k (fun i => (bitAt w i : Int)) = (popcntAux k w : Int) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro w
    simp only [sumIntN, ih w, popcntAux_succ_msb k w]
    omega

private theorem sumIntN_bitAt_and_eq_popcnt : ∀ (k w1 w2 : Nat),
    sumIntN k (fun i => (bitAt w1 i : Int) * (bitAt w2 i : Int)) = (popcntAux k (w1 &&& w2) : Int) := by
  intro k w1 w2
  rw [← sumIntN_bitAt_eq_popcnt k (w1 &&& w2)]
  apply sumIntN_congr
  intro i _
  rw [bitAt_and w1 w2 i]
  exact (Int.natCast_mul (bitAt w1 i) (bitAt w2 i)).symm

/-- Helper: `y² ≡ c (mod 4)` whenever `y % 2 = c` and `c ∈ {0, 1}`. -/
private theorem sq_mod4_of_mod2 (y : Int) (c : Nat) (hc : c < 2) (h : y % 2 = (c : Int)) :
    (y * y - (c : Int)) % 4 = 0 := by
  let q := y / 2
  have hy : y = 2 * q + (c : Int) := by omega
  rw [hy]
  have hexp : (2 * q + (c : Int)) * (2 * q + (c : Int)) - (c : Int) =
      4 * (q * q) + 4 * (q * (c : Int)) + ((c : Int) * (c : Int) - (c : Int)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : 2 * q * (2 * q) = 4 * (q * q) := by
      rw [Int.mul_assoc, Int.mul_left_comm q 2 q, ← Int.mul_assoc]; omega
    have h2 : 2 * q * (c : Int) = 2 * (q * (c : Int)) := by rw [Int.mul_assoc]
    have h3 : (c : Int) * (2 * q) = 2 * (q * (c : Int)) := by
      rw [Int.mul_comm (c : Int) (2 * q), Int.mul_assoc]
    omega
  rw [hexp]
  have hcc : (c : Int) * (c : Int) - (c : Int) = 0 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hc1 : c = 1 := by omega
      simp [hc1]
  rw [hcc]
  omega

/-- Theorem 17 (Even Lattice Theorem): Every vector `x ∈ √8 · Λ₂₄` satisfies `16 ∣ ∑ i, xᵢ²`,
    so in Euclidean normalization `x / √8`, `‖x / √8‖² = (∑ xᵢ²) / 8` is an EVEN integer! -/
theorem leech_even_norm_div16 (x : Nat → Int) (hx : IsLeechInt x) :
    sumSq24 x % 16 = 0 := by
  rcases hx with ⟨m, y, msg, hmsg, hxy, hyc, hsum⟩
  have hsumx : sum24 x = 24 * m + 2 * sum24 y := by
    unfold sum24
    rw [sumIntN_congr 24 x (fun i => m + 2 * y i) hxy, sumIntN_add, sumIntN_const, sumIntN_mul_left]
    rfl
  have hsumy_mod4 : (sum24 y - 2 * m) % 4 = 0 := by
    rw [hsumx] at hsum
    omega
  have hsq : sumSq24 x = 24 * (m * m) + 4 * m * sum24 y + 4 * sumSq24 y := by
    unfold sumSq24 sum24
    have hterm : ∀ i, i < 24 →
        x i * x i = (m * m + (4 * m) * y i) + 4 * (y i * y i) := by
      intro i hi
      rw [hxy i hi, Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : m * (2 * y i) = 2 * (m * y i) := by
        rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
      have h2 : 2 * y i * m = 2 * (m * y i) := by
        rw [Int.mul_assoc, Int.mul_comm (y i) m]
      have h3 : (4 * m) * y i = 4 * (m * y i) := by rw [Int.mul_assoc]
      have h4 : 2 * y i * (2 * y i) = 4 * (y i * y i) := by
        rw [Int.mul_assoc, Int.mul_left_comm (y i) 2 (y i), ← Int.mul_assoc]; omega
      omega
    rw [sumIntN_congr 24 (fun i => x i * x i) _ hterm,
        sumIntN_add, sumIntN_add, sumIntN_const, sumIntN_mul_left, sumIntN_mul_left]
    rfl
  have hpartA : (24 * (m * m) + 4 * m * sum24 y) % 16 = 0 := by
    let k := (sum24 y - 2 * m) / 4
    have hsy : sum24 y = 2 * m + 4 * k := by omega
    rw [hsy, Int.mul_add]
    have h1 : 4 * m * (2 * m) = 8 * (m * m) := by
      rw [Int.mul_assoc, Int.mul_left_comm m 2 m, ← Int.mul_assoc]; omega
    have h2 : 4 * m * (4 * k) = 16 * (m * k) := by
      rw [Int.mul_assoc, Int.mul_left_comm m 4 k, ← Int.mul_assoc]; omega
    rw [h1, h2]
    omega
  have hsqy_mod4 : (sumSq24 y - (popcnt24 (golayEncode msg) : Int)) % 4 = 0 := by
    unfold sumSq24 sum24 popcnt24
    rw [← sumIntN_bitAt_eq_popcnt 24 (golayEncode msg)]
    apply sumIntN_mod_eq 24 4 (Or.inr rfl)
    intro i hi
    exact sq_mod4_of_mod2 (y i) (bitAt (golayEncode msg) i) (Nat.mod_lt _ (by omega)) (hyc i hi)
  have hde : popcnt24 (golayEncode msg) % 4 = 0 :=
    (golay_doubly_even_and_min_distance_8 msg hmsg).1
  rw [hsq]
  omega

/-- Theorem 18 (Integral Lattice Theorem): Any two vectors `x, x' ∈ √8 · Λ₂₄` satisfy
    `8 ∣ ∑ i, xᵢ · x'ᵢ`, so Euclidean `⟨x / √8, x' / √8⟩` is always an INTEGER! -/
theorem leech_integral_inner_div8 (x x' : Nat → Int) (hx : IsLeechInt x) (hx' : IsLeechInt x') :
    dot24 x x' % 8 = 0 := by
  rcases hx with ⟨m, y, msg, hmsg, hxy, hyc, hsum⟩
  rcases hx' with ⟨m', y', msg', hmsg', hxy', hyc', hsum'⟩
  have hsumx : sum24 x = 24 * m + 2 * sum24 y := by
    unfold sum24
    rw [sumIntN_congr 24 x (fun i => m + 2 * y i) hxy, sumIntN_add, sumIntN_const, sumIntN_mul_left]
    rfl
  have hsumx' : sum24 x' = 24 * m' + 2 * sum24 y' := by
    unfold sum24
    rw [sumIntN_congr 24 x' (fun i => m' + 2 * y' i) hxy', sumIntN_add, sumIntN_const, sumIntN_mul_left]
    rfl
  have hsy_mod4 : (sum24 y - 2 * m) % 4 = 0 := by rw [hsumx] at hsum; omega
  have hsy'_mod4 : (sum24 y' - 2 * m') % 4 = 0 := by rw [hsumx'] at hsum'; omega
  have hdot : dot24 x x' =
      24 * (m * m') + (2 * m) * sum24 y' + (2 * m') * sum24 y + 4 * dot24 y y' := by
    unfold dot24 sum24
    have hterm : ∀ i, i < 24 →
        x i * x' i = ((m * m' + (2 * m) * y' i) + (2 * m') * y i) + 4 * (y i * y' i) := by
      intro i hi
      rw [hxy i hi, hxy' i hi, Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : m * (2 * y' i) = (2 * m) * y' i := by
        rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
      have h2 : 2 * y i * m' = (2 * m') * y i := by
        rw [Int.mul_assoc, Int.mul_comm (y i) m', ← Int.mul_assoc]
      have h3 : 2 * y i * (2 * y' i) = 4 * (y i * y' i) := by
        rw [Int.mul_assoc, Int.mul_left_comm (y i) 2 (y' i), ← Int.mul_assoc]; omega
      omega
    rw [sumIntN_congr 24 (fun i => x i * x' i) _ hterm,
        sumIntN_add, sumIntN_add, sumIntN_add, sumIntN_const,
        sumIntN_mul_left, sumIntN_mul_left, sumIntN_mul_left]
    rfl
  have hpartA : (24 * (m * m') + (2 * m) * sum24 y' + (2 * m') * sum24 y) % 8 = 0 := by
    let k := (sum24 y - 2 * m) / 4
    let k' := (sum24 y' - 2 * m') / 4
    have hsy : sum24 y = 2 * m + 4 * k := by omega
    have hsy' : sum24 y' = 2 * m' + 4 * k' := by omega
    rw [hsy, hsy', Int.mul_add, Int.mul_add]
    have h1 : (2 * m) * (2 * m') = 4 * (m * m') := by
      rw [Int.mul_assoc, Int.mul_left_comm m 2 m', ← Int.mul_assoc]; omega
    have h2 : (2 * m) * (4 * k') = 8 * (m * k') := by
      rw [Int.mul_assoc, Int.mul_left_comm m 4 k', ← Int.mul_assoc]; omega
    have h3 : (2 * m') * (2 * m) = 4 * (m * m') := by
      rw [Int.mul_assoc, Int.mul_left_comm m' 2 m, ← Int.mul_assoc, Int.mul_comm m' m]; omega
    have h4 : (2 * m') * (4 * k) = 8 * (m' * k) := by
      rw [Int.mul_assoc, Int.mul_left_comm m' 4 k, ← Int.mul_assoc]; omega
    rw [h1, h2, h3, h4]
    omega
  have hdy_mod2 : (dot24 y y' - (popcnt24 (golayEncode msg &&& golayEncode msg') : Int)) % 2 = 0 := by
    unfold dot24 popcnt24
    rw [← sumIntN_bitAt_and_eq_popcnt 24 (golayEncode msg) (golayEncode msg')]
    apply sumIntN_mod_eq 24 2 (Or.inl rfl)
    intro i hi
    have h1 := hyc i hi
    have h2 := hyc' i hi
    let q1 := y i / 2
    let q2 := y' i / 2
    have e1 : y i = 2 * q1 + (bitAt (golayEncode msg) i : Int) := by omega
    have e2 : y' i = 2 * q2 + (bitAt (golayEncode msg') i : Int) := by omega
    rw [e1, e2, Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : 2 * q1 * (2 * q2) = 2 * (2 * (q1 * q2)) := by
      rw [Int.mul_assoc, Int.mul_left_comm q1 2 q2, ← Int.mul_assoc]
    have t2 : 2 * q1 * (bitAt (golayEncode msg') i : Int) = 2 * (q1 * (bitAt (golayEncode msg') i : Int)) := by
      rw [Int.mul_assoc]
    have t3 : (bitAt (golayEncode msg) i : Int) * (2 * q2) = 2 * ((bitAt (golayEncode msg) i : Int) * q2) := by
      rw [Int.mul_left_comm]
    omega
  have horth : popcnt24 (golayEncode msg &&& golayEncode msg') % 2 = 0 :=
    golay_all_4096_self_orthogonal msg msg' hmsg hmsg'
  rw [hdot]
  omega

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hmul := Int.mul_nonneg hn hn
    have hsq : (-z) * (-z) = z * z := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private theorem sumIntN_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumIntN n f := by
  induction n with
  | zero => simp [sumIntN]
  | succ k ih =>
    simp only [sumIntN]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf k (by omega)
    omega

private theorem sumIntN_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumIntN n f ≤ sumIntN n g := by
  induction n with
  | zero => simp [sumIntN]
  | succ k ih =>
    simp only [sumIntN]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

private theorem int_sq_ge_one_of_odd (z : Int) (hodd : z % 2 ≠ 0) : 1 ≤ z * z := by
  by_cases hpos : 1 ≤ z
  · have := Int.mul_le_mul hpos hpos (by omega) (by omega)
    omega
  · by_cases hneg : z ≤ -1
    · have hp : 1 ≤ -z := by omega
      have hmul := Int.mul_le_mul hp hp (by omega) (by omega)
      have hsq : (-z) * (-z) = z * z := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    · have hz0 : z = 0 := by omega
      subst hz0
      omega

private theorem int_sq_ge_mod2 (z : Int) : z % 2 ≤ z * z := by
  by_cases h0 : z % 2 = 0
  · rw [h0]
    exact int_sq_nonneg z
  · have hlt : z % 2 < 2 := Int.emod_lt_of_pos z (by omega)
    have hge : 0 ≤ z % 2 := Int.emod_nonneg z (by omega)
    have hsq := int_sq_ge_one_of_odd z h0
    omega

private theorem sumIntN_eq_one_sum_odd : ∀ (n : Nat) (f : Nat → Int),
    sumIntN n (fun i => f i * f i) = 1 → sumIntN n f % 2 ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro f h
    simp [sumIntN] at h
  | succ k ih =>
    intro f h
    simp only [sumIntN] at h ⊢
    have hrest_nn : 0 ≤ sumIntN k (fun i => f i * f i) :=
      sumIntN_nonneg k _ (fun i _ => int_sq_nonneg (f i))
    have hfk_nn : 0 ≤ f k * f k := int_sq_nonneg (f k)
    by_cases hfk0 : f k * f k = 0
    · have hfk_z : f k = 0 := by
        by_cases hpos : 1 ≤ f k
        · have := Int.mul_le_mul hpos hpos (by omega) (by omega); omega
        · by_cases hneg : f k ≤ -1
          · have hp : 1 ≤ -f k := by omega
            have hmul := Int.mul_le_mul hp hp (by omega) (by omega)
            have hsq : (-f k) * (-f k) = f k * f k := by
              rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            omega
          · omega
      have h1 : sumIntN k (fun i => f i * f i) = 1 := by omega
      have hodd := ih f h1
      rw [hfk_z]
      omega
    · have hfk1 : f k * f k = 1 := by omega
      have hrest0 : sumIntN k (fun i => f i * f i) = 0 := by omega
      have hall0 : ∀ m : Nat, sumIntN m (fun i => f i * f i) = 0 → sumIntN m f = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ r ihr =>
          intro hr
          simp only [sumIntN] at hr ⊢
          have hr1 : 0 ≤ sumIntN r (fun i => f i * f i) :=
            sumIntN_nonneg r _ (fun i _ => int_sq_nonneg (f i))
          have hr2 : 0 ≤ f r * f r := int_sq_nonneg (f r)
          have hfr0 : f r * f r = 0 := by omega
          have hfrz : f r = 0 := by
            by_cases hpos : 1 ≤ f r
            · have := Int.mul_le_mul hpos hpos (by omega) (by omega); omega
            · by_cases hneg : f r ≤ -1
              · have hp : 1 ≤ -f r := by omega
                have hmul := Int.mul_le_mul hp hp (by omega) (by omega)
                have hsq : (-f r) * (-f r) = f r * f r := by
                  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
                omega
              · omega
          rw [ihr (by omega), hfrz]
          omega
      rw [hall0 k hrest0]
      have hfk_odd : f k % 2 ≠ 0 := by
        intro hev
        let q := f k / 2
        have heq : f k = 2 * q := by omega
        rw [heq] at hfk1
        have h4 : 2 * q * (2 * q) = 4 * (q * q) := by
          rw [Int.mul_assoc, Int.mul_left_comm q 2 q, ← Int.mul_assoc]; omega
        omega
      omega

/-- Theorem 19 (No-Roots Theorem): `Λ₂₄` has ZERO vectors of Euclidean squared norm `2`
    (`∑_{i=0..23} xᵢ² ≠ 16` for every `x ∈ √8 · Λ₂₄`), proving `32` (Euclidean norm² = `4`)
    is the exact minimal nonzero squared norm! -/
theorem leech_no_roots_norm16 (x : Nat → Int) (hx : IsLeechInt x) :
    sumSq24 x ≠ 16 := by
  intro h16
  rcases hx with ⟨m, y, msg, hmsg, hxy, hyc, hsum⟩
  by_cases hm_odd : m % 2 ≠ 0
  · have hge24 : 24 ≤ sumSq24 x := by
      unfold sumSq24 sum24
      have h1 : (24 : Int) = sumIntN 24 (fun _ => (1 : Int)) := by
        rw [sumIntN_const]; omega
      rw [h1]
      apply sumIntN_le
      intro i hi
      have hxi_odd : x i % 2 ≠ 0 := by
        have := hxy i hi
        omega
      exact int_sq_ge_one_of_odd (x i) hxi_odd
    omega
  · let k := m / 2
    have hmk : m = 2 * k := by omega
    let u : Nat → Int := fun i => k + y i
    have hxu : ∀ i, i < 24 → x i = 2 * u i := by
      intro i hi
      have := hxy i hi
      dsimp [u]
      omega
    have hsq_u : sumSq24 u = 4 := by
      have h4 : sumSq24 x = 4 * sumSq24 u := by
        unfold sumSq24 sum24
        rw [← sumIntN_mul_left]
        apply sumIntN_congr
        intro i hi
        rw [hxu i hi]
        rw [Int.mul_assoc, Int.mul_left_comm (u i) 2 (u i), ← Int.mul_assoc]
        omega
      omega
    have hall_ones : golayEncode 0xFFF = 0xFFFFFF := by decide
    let msg' := if k % 2 = 0 then msg else msg ^^^ 0xFFF
    have hmsg' : msg' < 4096 := by
      dsimp [msg']
      split
      · exact hmsg
      · exact xor_lt_4096 hmsg (by decide)
    have huc : ∀ i, i < 24 → u i % 2 = (bitAt (golayEncode msg') i : Int) := by
      intro i hi
      have hyi := hyc i hi
      dsimp [u, msg']
      split
      · rename_i hke
        omega
      · rename_i hko
        rw [golay_encode_linear_xor msg 0xFFF hmsg (by decide), hall_ones, bitAt_xor]
        have h1 : bitAt 0xFFFFFF i = 1 := by
          have hall : allRange 24 (fun t => decide (bitAt 0xFFFFFF t == 1)) = true := by decide
          have hsp := allRange_spec 24 _ hall i hi
          simp only [decide_eq_true_eq, beq_iff_eq] at hsp
          exact hsp
        rw [h1]
        have hb : bitAt (golayEncode msg) i < 2 := Nat.mod_lt _ (by omega)
        omega
    have hwt_le4 : popcnt24 (golayEncode msg') ≤ 4 := by
      have hle : (popcnt24 (golayEncode msg') : Int) ≤ sumSq24 u := by
        unfold popcnt24 sumSq24 sum24
        rw [← sumIntN_bitAt_eq_popcnt 24 (golayEncode msg')]
        apply sumIntN_le
        intro i hi
        rw [← huc i hi]
        exact int_sq_ge_mod2 (u i)
      omega
    have hmsg'0 : msg' = 0 := by
      by_cases hz : msg' = 0
      · exact hz
      · have hge8 := (golay_doubly_even_and_min_distance_8 msg' hmsg').2 hz
        omega
    let z : Nat → Int := fun i => u i / 2
    have huz : ∀ i, i < 24 → u i = 2 * z i := by
      intro i hi
      have h0 : bitAt (golayEncode 0) i = 0 := by
        have he0 : golayEncode 0 = 0 := by decide
        rw [he0]; unfold bitAt; simp
      have hu0 := huc i hi
      rw [hmsg'0, h0] at hu0
      dsimp [z]
      omega
    have hsq_z : sumSq24 z = 1 := by
      have h4 : sumSq24 u = 4 * sumSq24 z := by
        unfold sumSq24 sum24
        rw [← sumIntN_mul_left]
        apply sumIntN_congr
        intro i hi
        rw [huz i hi]
        rw [Int.mul_assoc, Int.mul_left_comm (z i) 2 (z i), ← Int.mul_assoc]
        omega
      omega
    have hz_odd : sum24 z % 2 ≠ 0 := sumIntN_eq_one_sum_odd 24 z hsq_z
    have hsumx4z : sum24 x = 4 * sum24 z := by
      unfold sum24
      rw [← sumIntN_mul_left]
      apply sumIntN_congr
      intro i hi
      rw [hxu i hi, huz i hi]
      omega
    rw [hsumx4z, hmk] at hsum
    omega

/-! ## Section 5: Membership & Norm-32 Theorems for ALL 3 Minimal-Shell Shapes -/

/-- Type-2 vector `(±4 e_a ± 4 e_b)` for `a ≠ b < 24`. -/
def type2Vec (a b : Nat) (sa sb : Bool) (i : Nat) : Int :=
  if i == a then (if sa then -4 else 4)
  else if i == b then (if sb then -4 else 4)
  else 0

private theorem sumIntN_ite_single : ∀ (n a : Nat) (v : Int),
    a < n → sumIntN n (fun i => if i == a then v else 0) = v := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro a v ha
    simp only [sumIntN]
    by_cases hlt : a < k
    · have hne : (k == a) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      rw [hne, ih a v hlt]
      simp
    · have heq : a = k := by omega
      subst heq
      have h0 : sumIntN a (fun i => if i == a then v else 0) = 0 := by
        have : sumIntN a (fun i => if i == a then v else 0) = sumIntN a (fun _ => (0 : Int)) := by
          apply sumIntN_congr
          intro i hi
          have hne : (i == a) = false := by simp only [beq_eq_false_iff_ne]; omega
          simp [hne]
        rw [this, sumIntN_const]; omega
      rw [h0]
      simp

/-- Theorem 20 (Type-2 Minimal Shell Soundness): Every Type-2 vector `(±4², 0²²)` (`a < 24, b < 24, a ≠ b`)
    belongs strictly to `√8 · Λ₂₄` (`IsLeechInt`) AND has exact squared norm `32`. -/
theorem leech_type2_member_and_norm32 (a b : Nat) (ha : a < 24) (hb : b < 24) (hne : a ≠ b)
    (sa sb : Bool) :
    IsLeechInt (type2Vec a b sa sb) ∧ sumSq24 (type2Vec a b sa sb) = 32 := by
  have hsplit : ∀ (v1 v2 : Int) (i : Nat),
      (if i == a then v1 else if i == b then v2 else 0) =
      (if i == a then v1 else 0) + (if i == b then v2 else 0) := by
    intro v1 v2 i
    by_cases hia : i = a
    · subst hia
      have hnb : (i == b) = false := by simp only [beq_eq_false_iff_ne]; exact hne
      simp [hnb]
    · have hna : (i == a) = false := by simp only [beq_eq_false_iff_ne]; exact hia
      simp [hna]
  have hsum : sum24 (type2Vec a b sa sb) = (if sa then -4 else 4) + (if sb then -4 else 4) := by
    unfold sum24 type2Vec
    rw [sumIntN_congr 24 _ _ (fun i _ => hsplit _ _ i), sumIntN_add,
        sumIntN_ite_single 24 a _ ha, sumIntN_ite_single 24 b _ hb]
  have hsq : sumSq24 (type2Vec a b sa sb) = 32 := by
    unfold sumSq24 sum24 type2Vec
    have hsq_term : ∀ i, i < 24 →
        (if i == a then (if sa then (-4 : Int) else 4) else if i == b then (if sb then -4 else 4) else 0) *
        (if i == a then (if sa then (-4 : Int) else 4) else if i == b then (if sb then -4 else 4) else 0) =
        (if i == a then (16 : Int) else 0) + (if i == b then (16 : Int) else 0) := by
      intro i _
      by_cases hia : i = a
      · subst hia
        have hnb : (i == b) = false := by simp only [beq_eq_false_iff_ne]; exact hne
        cases sa <;> simp [hnb]
      · have hna : (i == a) = false := by simp only [beq_eq_false_iff_ne]; exact hia
        by_cases hib : i = b
        · subst hib; cases sb <;> simp [hna]
        · have hnb : (i == b) = false := by simp only [beq_eq_false_iff_ne]; exact hib
          simp [hna, hnb]
    rw [sumIntN_congr 24 _ _ hsq_term, sumIntN_add,
        sumIntN_ite_single 24 a 16 ha, sumIntN_ite_single 24 b 16 hb]
    omega
  refine ⟨?_, hsq⟩
  refine ⟨0, fun i => type2Vec a b sa sb i / 2, 0, by omega, ?_, ?_, ?_⟩
  · intro i _
    unfold type2Vec
    by_cases hia : i = a
    · subst hia; cases sa <;> simp
    · have hna : (i == a) = false := by simp only [beq_eq_false_iff_ne]; exact hia
      by_cases hib : i = b
      · subst hib; cases sb <;> simp [hna]
      · have hnb : (i == b) = false := by simp only [beq_eq_false_iff_ne]; exact hib
        simp [hna, hnb]
  · intro i _
    have he0 : golayEncode 0 = 0 := by decide
    rw [he0]
    have hb0 : bitAt 0 i = 0 := by unfold bitAt; simp
    rw [hb0]
    unfold type2Vec
    by_cases hia : i = a
    · subst hia; cases sa <;> simp
    · have hna : (i == a) = false := by simp only [beq_eq_false_iff_ne]; exact hia
      by_cases hib : i = b
      · subst hib; cases sb <;> simp [hna]
      · have hnb : (i == b) = false := by simp only [beq_eq_false_iff_ne]; exact hib
        simp [hna, hnb]
  · rw [hsum]
    cases sa <;> cases sb <;> decide

/-- Type-3 vector `(±2⁸, 0¹⁶)` supported on a Golay octad `golayEncode msg` with sign function `neg`. -/
def type3Vec (msg : Nat) (neg : Nat → Bool) (i : Nat) : Int :=
  if bitAt (golayEncode msg) i == 1 then (if neg i then -2 else 2) else 0

/-- Count of negative signs on the support of `golayEncode msg`. -/
def type3NegCount (msg : Nat) (neg : Nat → Bool) : Int :=
  sum24 (fun i => if bitAt (golayEncode msg) i == 1 && neg i then 1 else 0)

/-- Theorem 21 (Type-3 Minimal Shell Soundness): Every Type-3 vector `(±2⁸, 0¹⁶)` on ANY of the 759
    Golay octads with EVEN minus-sign count belongs strictly to `√8 · Λ₂₄` (`IsLeechInt`)
    AND has exact squared norm `32`. -/
theorem leech_type3_member_and_norm32 (msg : Nat) (hmsg : msg < 4096)
    (hoct : popcnt24 (golayEncode msg) = 8)
    (neg : Nat → Bool) (heven : type3NegCount msg neg % 2 = 0) :
    IsLeechInt (type3Vec msg neg) ∧ sumSq24 (type3Vec msg neg) = 32 := by
  have hwt : sum24 (fun i => (bitAt (golayEncode msg) i : Int)) = 8 := by
    unfold sum24
    rw [sumIntN_bitAt_eq_popcnt 24 (golayEncode msg)]
    change (popcnt24 (golayEncode msg) : Int) = 8
    omega
  have hsq : sumSq24 (type3Vec msg neg) = 32 := by
    unfold sumSq24 sum24 type3Vec
    have hterm : ∀ i, i < 24 →
        (if bitAt (golayEncode msg) i == 1 then (if neg i then (-2 : Int) else 2) else 0) *
        (if bitAt (golayEncode msg) i == 1 then (if neg i then (-2 : Int) else 2) else 0) =
        4 * (bitAt (golayEncode msg) i : Int) := by
      intro i _
      have hb : bitAt (golayEncode msg) i < 2 := Nat.mod_lt _ (by omega)
      by_cases h0 : bitAt (golayEncode msg) i = 0
      · simp [h0]
      · have h1 : bitAt (golayEncode msg) i = 1 := by omega
        cases neg i <;> simp [h1]
    rw [sumIntN_congr 24 _ _ hterm, sumIntN_mul_left]
    change 4 * sum24 (fun i => (bitAt (golayEncode msg) i : Int)) = 32
    rw [hwt]; omega
  refine ⟨?_, hsq⟩
  refine ⟨0, fun i => type3Vec msg neg i / 2, msg, hmsg, ?_, ?_, ?_⟩
  · intro i _
    unfold type3Vec
    by_cases h1 : bitAt (golayEncode msg) i = 1
    · cases hni : neg i <;> simp [h1, hni]
    · have hne : (bitAt (golayEncode msg) i == 1) = false := by
        simp only [beq_eq_false_iff_ne]; exact h1
      simp [hne]
  · intro i _
    unfold type3Vec
    have hb : bitAt (golayEncode msg) i < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : bitAt (golayEncode msg) i = 1
    · cases hni : neg i <;> simp [h1, hni]
    · have h0 : bitAt (golayEncode msg) i = 0 := by omega
      simp [h0]
  · have hsum3 : sum24 (type3Vec msg neg) =
        2 * sum24 (fun i => (bitAt (golayEncode msg) i : Int)) - 4 * type3NegCount msg neg := by
      unfold type3NegCount sum24 type3Vec
      have hterm : ∀ i, i < 24 →
          (if bitAt (golayEncode msg) i == 1 then (if neg i then (-2 : Int) else 2) else 0) =
          2 * (bitAt (golayEncode msg) i : Int) +
          (-4) * (if bitAt (golayEncode msg) i == 1 && neg i then (1 : Int) else 0) := by
        intro i _
        have hb : bitAt (golayEncode msg) i < 2 := Nat.mod_lt _ (by omega)
        by_cases h1 : bitAt (golayEncode msg) i = 1
        · cases neg i <;> simp [h1]
        · have h0 : bitAt (golayEncode msg) i = 0 := by omega
          simp [h0]
      rw [sumIntN_congr 24 _ _ hterm, sumIntN_add, sumIntN_mul_left, sumIntN_mul_left]
      omega
    rw [hsum3, hwt]
    omega

/-- Type-4 vector `(∓3¹, ±1²³)` on ANY Golay codeword `golayEncode msg` and position `p < 24`.
    Matches `zc_leech_decode_code_i8` in `csrc/zcvid_leech_vq.h` bit-for-bit! -/
def type4Vec (msg p i : Nat) : Int :=
  if i == p then
    if bitAt (golayEncode msg) p == 1 then 3 else -3
  else
    if bitAt (golayEncode msg) i == 1 then -1 else 1

/-- Theorem 22 (Type-4 Minimal Shell Soundness): Every Type-4 vector `(∓3¹, ±1²³)` for ALL 4096
    Golay codewords `msg < 4096` and ALL 24 positions `p < 24` belongs strictly to `√8 · Λ₂₄`
    (`IsLeechInt`) AND has exact squared norm `32`. -/
theorem leech_type4_member_and_norm32 (msg p : Nat) (hmsg : msg < 4096) (hp : p < 24) :
    IsLeechInt (type4Vec msg p) ∧ sumSq24 (type4Vec msg p) = 32 := by
  have hde : popcnt24 (golayEncode msg) % 4 = 0 :=
    (golay_doubly_even_and_min_distance_8 msg hmsg).1
  have hwt : sum24 (fun i => (bitAt (golayEncode msg) i : Int)) = (popcnt24 (golayEncode msg) : Int) := by
    unfold sum24 popcnt24
    exact sumIntN_bitAt_eq_popcnt 24 (golayEncode msg)
  have hsq : sumSq24 (type4Vec msg p) = 32 := by
    unfold sumSq24 sum24 type4Vec
    have hterm : ∀ i, i < 24 →
        (if i == p then (if bitAt (golayEncode msg) p == 1 then (3 : Int) else -3)
         else (if bitAt (golayEncode msg) i == 1 then -1 else 1)) *
        (if i == p then (if bitAt (golayEncode msg) p == 1 then (3 : Int) else -3)
         else (if bitAt (golayEncode msg) i == 1 then -1 else 1)) =
        (1 : Int) + (if i == p then 8 else 0) := by
      intro i _
      by_cases hip : i = p
      · subst hip
        by_cases h1 : bitAt (golayEncode msg) i = 1 <;> simp [h1]
      · have hne : (i == p) = false := by simp only [beq_eq_false_iff_ne]; exact hip
        by_cases h1 : bitAt (golayEncode msg) i = 1 <;> simp [hne, h1]
    rw [sumIntN_congr 24 _ _ hterm, sumIntN_add, sumIntN_const, sumIntN_ite_single 24 p 8 hp]
    omega
  refine ⟨?_, hsq⟩
  refine ⟨1, fun i => (type4Vec msg p i - 1) / 2, msg, hmsg, ?_, ?_, ?_⟩
  · intro i _
    unfold type4Vec
    by_cases hip : i = p
    · subst hip
      by_cases h1 : bitAt (golayEncode msg) i = 1 <;> simp [h1]
    · have hne : (i == p) = false := by simp only [beq_eq_false_iff_ne]; exact hip
      by_cases h1 : bitAt (golayEncode msg) i = 1 <;> simp [hne, h1]
  · intro i _
    unfold type4Vec
    have hb : bitAt (golayEncode msg) i < 2 := Nat.mod_lt _ (by omega)
    by_cases hip : i = p
    · subst hip
      by_cases h1 : bitAt (golayEncode msg) i = 1
      · simp [h1]
      · have h0 : bitAt (golayEncode msg) i = 0 := by omega
        simp [h0]
    · have hne : (i == p) = false := by simp only [beq_eq_false_iff_ne]; exact hip
      by_cases h1 : bitAt (golayEncode msg) i = 1
      · simp [hne, h1]
      · have h0 : bitAt (golayEncode msg) i = 0 := by omega
        simp [hne, h0]
  · have hsum4 : sum24 (type4Vec msg p) =
        24 - 2 * (popcnt24 (golayEncode msg) : Int) +
        (if bitAt (golayEncode msg) p == 1 then 4 else -4) := by
      unfold sum24 type4Vec
      have hterm : ∀ i, i < 24 →
          (if i == p then (if bitAt (golayEncode msg) p == 1 then (3 : Int) else -3)
           else (if bitAt (golayEncode msg) i == 1 then -1 else 1)) =
          ((1 : Int) + (-2) * (bitAt (golayEncode msg) i : Int)) +
          (if i == p then (if bitAt (golayEncode msg) p == 1 then (4 : Int) else -4) else 0) := by
        intro i _
        have hb : bitAt (golayEncode msg) i < 2 := Nat.mod_lt _ (by omega)
        by_cases hip : i = p
        · subst hip
          by_cases h1 : bitAt (golayEncode msg) i = 1
          · simp [h1]
          · have h0 : bitAt (golayEncode msg) i = 0 := by omega
            simp [h0]
        · have hne : (i == p) = false := by simp only [beq_eq_false_iff_ne]; exact hip
          by_cases h1 : bitAt (golayEncode msg) i = 1
          · simp [hne, h1]
          · have h0 : bitAt (golayEncode msg) i = 0 := by omega
            simp [hne, h0]
      rw [sumIntN_congr 24 _ _ hterm, sumIntN_add, sumIntN_add, sumIntN_const,
          sumIntN_mul_left, sumIntN_ite_single 24 p _ hp]
      change (24 : Int) * 1 + (-2) * sum24 (fun i => (bitAt (golayEncode msg) i : Int)) + _ = _
      rw [hwt]
      omega
    rw [hsum4]
    by_cases h1 : bitAt (golayEncode msg) p = 1 <;> simp [h1] <;> omega

/-! ## Section 6: Exact True Effective Bit-Budget Arithmetic -/

/-- Theorem 23: Exact integer bit-budget identities for all three Leech packed modes
    (accounting for EVERY code, block-scale, and per-row FP32 scale bit):
    - Mode 0 (`1S-32b`): `18 + 14 = 32` bits / 24 weights = exact `4/3` true bpw (`0` row scales).
    - Mode 1 (`2S-36b`): `18 + 18 = 36` bits / 24 weights = exact `3/2` payload bpw
      (`9` bytes per 48 weights), plus `64` bits/row (`2 × FP32`).
    - Mode 2 (`2S-48b`): `18 + 18 + 6 + 6 = 48` bits / 24 weights = exact `2` payload bpw
      (`6` bytes per 24 weights), plus `64` bits/row (`2 × FP32`). -/
theorem leech_true_bpw_arithmetic :
    18 + 14 = 32 ∧ 32 * 3 = 24 * 4 ∧
    18 + 18 = 36 ∧ 36 * 2 = 24 * 3 ∧ 9 * 8 = 48 * 3 / 2 ∧
    18 + 18 + 6 + 6 = 48 ∧ 48 = 24 * 2 ∧
    (384 * 3 / 2 + 64) * 3 = 384 * 5 ∧
    (384 * 2 + 64) * 6 = 384 * 13 := by decide

end ZcvidLeechLatticeCert

/-! ## Axiom Audit (strictly within `{propext, Classical.choice, Quot.sound}`, 0 `sorryAx`, 0 `Lean.ofReduceBool`) -/

#print axioms ZcvidLeechLatticeCert.golay_B_matches_paley11
#print axioms ZcvidLeechLatticeCert.golay_B_BT_transpose
#print axioms ZcvidLeechLatticeCert.golay_B_orthogonal_mod2
#print axioms ZcvidLeechLatticeCert.golay_generator_self_orthogonal
#print axioms ZcvidLeechLatticeCert.golay_generator_rows_doubly_even
#print axioms ZcvidLeechLatticeCert.popcnt_xor_add_two_and
#print axioms ZcvidLeechLatticeCert.doubly_even_of_orthogonal_xor
#print axioms ZcvidLeechLatticeCert.hamming_triangle
#print axioms ZcvidLeechLatticeCert.golay_3_error_unique_decoding
#print axioms ZcvidLeechLatticeCert.golay_weight_enumerator_exact
#print axioms ZcvidLeechLatticeCert.golay_doubly_even_and_min_distance_8
#print axioms ZcvidLeechLatticeCert.golay_encode_linear_xor
#print axioms ZcvidLeechLatticeCert.golay_pairwise_min_distance_8
#print axioms ZcvidLeechLatticeCert.golay_all_4096_self_orthogonal
#print axioms ZcvidLeechLatticeCert.leech_kissing_number_196560
#print axioms ZcvidLeechLatticeCert.leech_pair24_bijection
#print axioms ZcvidLeechLatticeCert.leech_even_norm_div16
#print axioms ZcvidLeechLatticeCert.leech_integral_inner_div8
#print axioms ZcvidLeechLatticeCert.leech_no_roots_norm16
#print axioms ZcvidLeechLatticeCert.leech_type2_member_and_norm32
#print axioms ZcvidLeechLatticeCert.leech_type3_member_and_norm32
#print axioms ZcvidLeechLatticeCert.leech_type4_member_and_norm32
#print axioms ZcvidLeechLatticeCert.leech_true_bpw_arithmetic
