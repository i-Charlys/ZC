/-!
# Brique 11 — Formally Verified Granlund–Montgomery Magic-Multiplier SIMD Division & Modulo
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formalizes the complete theory and constructive synthesis of hardware-exact unsigned 32-bit
division and modulo via Granlund–Montgomery magic multipliers and 33-bit overflow-free
add-shift (targeting ARM NEON `vmull_u32` + `vuzp2q_u32` + `vhaddq_u32`, x86 AVX2
`_mm256_mul_epu32` + `_mm256_blend_epi32`, and portable ISO C11):

1. **Bit-Width, Power-of-Two & Quotient Characterization Lemmas** (`Section 1`)
2. **Universal Granlund–Montgomery Exactness & Modulo Reconstruction** (`Section 2`):
   - `magic_div_exact_general` (arbitrary word size `W > 0` and scaling radix `B > 0`)
   - `magic_div_exact` (**Theorem 1**: universal `2^32` unsigned exactness)
   - `magic_div_mulhi_shift_exact` (two-stage `mulhi` + right-shift hardware equivalence)
   - `magic_mod_exact` (**Theorem 2**: zero-underflow exact modulo `x - d * q = x % d`)
   - `magic_gm_lower_bound_necessary` (sharpness: `M * d < 2^(32 + s)` fails at `x = d`)
   - `gm_err_le_pow2_iff` (fast `uint64_t` optimality predicate equivalence for `s ≤ 31`)
3. **33-Bit Overflow-Free Add-Shift & ARM NEON `vhaddq_u32` Exactness** (`Section 3`):
   - `mulhi_le_self`, `addshift_no_overflow`, `addshift_halving_add_eq`
   - `magic_div_addshift_exact` (**Theorem 3**: overflow-free `(q0 + (x - q0) / 2) / 2^(s - 1) = x / d`)
   - `magic_div_neon_vhadd_exact` (direct `vhaddq_u32` equivalence `((x + q0) / 2) / 2^(s - 1) = x / d`)
   - `magic_mod_addshift_exact` (exact modulo reconstruction under add-shift)
4. **Constructive Existence for ALL `1 ≤ d < 2^32`, Optimal `magicInit` & Multi-Lane SIMD** (`Section 4`):
   - `ceilLog2`, `floorLog2`, and exact power-of-two bracketing specifications
   - `magic_div_exists_all_u32` (**Theorem 4**: constructive `s = ceilLog2 d, M = (2^(32+s)+d-1)/d`
     satisfies the sharp GM bound AND `M < 2^33` for EVERY `1 ≤ d < 2^32`)
   - `magic_div_exists_addshift_ge2` (universal 33-bit add-shift existence for all `2 ≤ d < 2^32`)
   - `magicInit` (exact Lean mirror of C11 `zc_magic_u32_init`, choosing minimal 32-bit mul-shift
     whenever valid and 33-bit add-shift otherwise) + end-to-end `magicInit_sound`
   - `simd_uniform_divmod_exact` & `simd_multi_divisor_divmod_exact` (vectorized uniform and
     heterogeneous per-lane rANS/bucket division & modulo soundness)
5. **Concrete Certified `zcrudp`/`zcvid` Divisor Theorems** (`Section 5`, **Theorem 5**):
   - Sound kernel checker `checkGM32` + concrete certificates for
     `d ∈ {3, 5, 7, 12, 14, 60, 100, 1000, 1200, 1404}` (quotient, modulo, and add-shift).
-/

namespace ZcvidMagicDivSimd

-- ============================================================================
-- SECTION 1: Power-of-Two, Division & Quotient Bracketing Lemmas
-- ============================================================================

/-- 32-bit unsigned word modulus `2^32`. -/
abbrev W32 : Nat := 2 ^ 32

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl 1
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h1 := ih hab
      have h2 : 2 ^ b ≤ 2 ^ (b + 1) := by
        rw [Nat.pow_succ]
        omega
      omega
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

theorem pow2_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hle : a + 1 ≤ b := by omega
  have h1 : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hp := pow2_pos a
    omega
  have h2 : 2 ^ (a + 1) ≤ 2 ^ b := pow2_mono hle
  omega

theorem div_eq_of_bounds {n B q : Nat} (hB : 0 < B) (hlo : q * B ≤ n) (hhi : n < (q + 1) * B) :
    n / B = q := by
  have hdiv_ge : q ≤ n / B := by
    have h1 : (q * B) / B ≤ n / B := Nat.div_le_div_right hlo
    rw [Nat.mul_div_cancel q hB] at h1
    exact h1
  have hdiv_lt : n / B < q + 1 := by
    rw [Nat.div_lt_iff_lt_mul hB]
    exact hhi
  omega

theorem div_pow2_split (a k s : Nat) : (a / 2 ^ k) / 2 ^ s = a / 2 ^ (k + s) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_add]

theorem mul_pow2_add_div (x y k : Nat) : (x * 2 ^ k + y) / 2 ^ k = x + y / 2 ^ k := by
  have hpos : 0 < 2 ^ k := pow2_pos k
  rw [Nat.add_comm, Nat.add_mul_div_right y x hpos, Nat.add_comm]

theorem mul_le_mul_of_le_left {a b c : Nat} (h : a ≤ b) : c * a ≤ c * b :=
  Nat.mul_le_mul_left c h

theorem mul_le_mul_of_le_right {a b c : Nat} (h : a ≤ b) : a * c ≤ b * c :=
  Nat.mul_le_mul_right c h

theorem lt_of_mul_lt_mul_right {a b d : Nat} (h : a * d < b * d) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hge : b ≤ a := by omega
    have hmul : b * d ≤ a * d := Nat.mul_le_mul_right d hge
    omega

theorem le_of_mul_le_mul_right {a b d : Nat} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b + 1 ≤ a := by omega
    have h1 : (b + 1) * d ≤ a * d := Nat.mul_le_mul_right d hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

-- ============================================================================
-- SECTION 2: Universal Granlund–Montgomery Exactness & Modulo Reconstruction
-- ============================================================================

/-- Exact Granlund–Montgomery sharp inequality for word size `W` and radix `B`. -/
def GMBound (W B d M : Nat) : Prop :=
  B ≤ M * d ∧ (M * d - B) * (W - 1) < B

/-- General Granlund–Montgomery exactness for ANY word size `W > 0`, radix `B > 0`, and `d > 0`. -/
theorem magic_div_exact_general {W B d M : Nat}
    (_hW : 0 < W) (hB : 0 < B) (hd : 0 < d)
    (hlo : B ≤ M * d) (hhi : (M * d - B) * (W - 1) < B) :
    ∀ x, x < W → (x * M) / B = x / d := by
  intro x hx
  have hdecomp : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
  have hr : x % d < d := Nat.mod_lt x hd
  have hMd : M * d = B + (M * d - B) := by omega
  have hxMd : x * M * d = (x / d) * B * d + (x % d) * B + x * (M * d - B) := by
    calc
      x * M * d = x * (M * d) := Nat.mul_assoc x M d
      _ = x * (B + (M * d - B)) := congrArg (x * ·) hMd
      _ = x * B + x * (M * d - B) := Nat.mul_add x B (M * d - B)
      _ = (d * (x / d) + x % d) * B + x * (M * d - B) := by rw [← hdecomp]
      _ = d * (x / d) * B + (x % d) * B + x * (M * d - B) := by rw [Nat.add_mul]
      _ = (x / d) * B * d + (x % d) * B + x * (M * d - B) := by
        have hcomm : d * (x / d) * B = (x / d) * B * d := by
          calc
            d * (x / d) * B = d * ((x / d) * B) := Nat.mul_assoc d (x / d) B
            _ = ((x / d) * B) * d := Nat.mul_comm d ((x / d) * B)
        rw [hcomm]
  have hlower_mul : ((x / d) * B) * d ≤ (x * M) * d := by omega
  have hlower : (x / d) * B ≤ x * M := le_of_mul_le_mul_right hd hlower_mul
  have hx_le : x ≤ W - 1 := by omega
  have hxe : x * (M * d - B) < B := by
    have h1 : x * (M * d - B) ≤ (W - 1) * (M * d - B) := Nat.mul_le_mul_right (M * d - B) hx_le
    have h2 : (W - 1) * (M * d - B) = (M * d - B) * (W - 1) := Nat.mul_comm (W - 1) (M * d - B)
    omega
  have hrB : (x % d) * B + B ≤ d * B := by
    have h1 : x % d + 1 ≤ d := by omega
    have h2 : (x % d + 1) * B ≤ d * B := Nat.mul_le_mul_right B h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact h2
  have hupper_mul : (x * M) * d < ((x / d + 1) * B) * d := by
    have hrhs : ((x / d + 1) * B) * d = (x / d) * B * d + d * B := by
      calc
        ((x / d + 1) * B) * d = ((x / d) * B + 1 * B) * d := by rw [Nat.add_mul]
        _ = ((x / d) * B + B) * d := by rw [Nat.one_mul]
        _ = (x / d) * B * d + B * d := Nat.add_mul ((x / d) * B) B d
        _ = (x / d) * B * d + d * B := by rw [Nat.mul_comm B d]
    rw [hrhs, hxMd]
    omega
  have hupper : x * M < (x / d + 1) * B := lt_of_mul_lt_mul_right hupper_mul
  exact div_eq_of_bounds hB hlower hupper

/-- **Theorem 1 — Universal Unsigned 32-Bit Magic-Multiplier Exactness.** -/
theorem magic_div_exact {d M s : Nat} (hd : 0 < d)
    (hlo : 2 ^ (32 + s) ≤ M * d)
    (hhi : (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 → (x * M) / 2 ^ (32 + s) = x / d :=
  magic_div_exact_general (pow2_pos 32) (pow2_pos (32 + s)) hd hlo hhi

/-- Two-stage hardware `mulhi` + right-shift exactness: `((x * M) / 2^32) / 2^s = x / d`. -/
theorem magic_div_mulhi_shift_exact {d M s : Nat} (hd : 0 < d)
    (hlo : 2 ^ (32 + s) ≤ M * d)
    (hhi : (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 → ((x * M) / 2 ^ 32) / 2 ^ s = x / d := by
  intro x hx
  rw [div_pow2_split]
  exact magic_div_exact hd hlo hhi x hx

/-- **Theorem 2 — Universal Exact Modulo Reconstruction (Zero Unsigned Underflow).** -/
theorem magic_mod_exact {d M s : Nat} (hd : 0 < d)
    (hlo : 2 ^ (32 + s) ≤ M * d)
    (hhi : (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 →
      d * ((x * M) / 2 ^ (32 + s)) ≤ x ∧
      x - d * ((x * M) / 2 ^ (32 + s)) = x % d := by
  intro x hx
  have hq : (x * M) / 2 ^ (32 + s) = x / d := magic_div_exact hd hlo hhi x hx
  rw [hq]
  have hdm : d * (x / d) + x % d = x := Nat.div_add_mod x d
  constructor
  · omega
  · omega

/-- Combined quotient-remainder Euclidean invariant for magic division. -/
theorem magic_divmod_reconstruct {d M s : Nat} (hd : 0 < d)
    (hlo : 2 ^ (32 + s) ≤ M * d)
    (hhi : (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 →
      let q := (x * M) / 2 ^ (32 + s)
      let r := x - d * q
      d * q + r = x ∧ r < d := by
  intro x hx
  have hmod := magic_mod_exact hd hlo hhi x hx
  dsimp only
  constructor
  · omega
  · rw [hmod.2]
    exact Nat.mod_lt x hd

/-- Sharpness (necessity of the lower bound): if `M * d < 2^(32 + s)` and `1 ≤ d < 2^32`,
    then magic division FAILS at `x = d` (returns `0 ≠ 1`). -/
theorem magic_gm_lower_bound_necessary {d M s : Nat} (hd : 0 < d) (hdlt : d < 2 ^ 32)
    (hbad : M * d < 2 ^ (32 + s)) :
    ∃ x, x < 2 ^ 32 ∧ (x * M) / 2 ^ (32 + s) ≠ x / d := by
  refine ⟨d, hdlt, ?_⟩
  have hcomm : d * M < 2 ^ (32 + s) := by
    rw [Nat.mul_comm]
    exact hbad
  have hzero : (d * M) / 2 ^ (32 + s) = 0 := Nat.div_eq_of_lt hcomm
  have hone : d / d = 1 := Nat.div_self hd
  omega

/-- Fast optimality equivalence for `s ≤ 31`: `e * (2^32 - 1) < 2^(32 + s) ↔ e ≤ 2^s`.
    Justifies overflow-free `uint64_t` optimality tests in C11. -/
theorem gm_err_le_pow2_iff {s e : Nat} (hs : s ≤ 31) :
    e * (2 ^ 32 - 1) < 2 ^ (32 + s) ↔ e ≤ 2 ^ s := by
  have hpow : 2 ^ (32 + s) = 2 ^ s * 2 ^ 32 := by
    rw [Nat.pow_add, Nat.mul_comm]
  have h2s_le : 2 ^ s ≤ 2 ^ 31 := pow2_mono hs
  have h2s_pos : 0 < 2 ^ s := pow2_pos s
  have h31 : 2 ^ 31 < 2 ^ 32 - 1 := by decide
  constructor
  · intro hlt
    by_cases hle : e ≤ 2 ^ s
    · exact hle
    · have hge : 2 ^ s + 1 ≤ e := by omega
      have hmul : (2 ^ s + 1) * (2 ^ 32 - 1) ≤ e * (2 ^ 32 - 1) :=
        Nat.mul_le_mul_right (2 ^ 32 - 1) hge
      have hexp : (2 ^ s + 1) * (2 ^ 32 - 1) = 2 ^ s * (2 ^ 32 - 1) + (2 ^ 32 - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hsub : 2 ^ s * (2 ^ 32 - 1) + 2 ^ s = 2 ^ s * 2 ^ 32 := by
        have h1 : 2 ^ s * (2 ^ 32 - 1) + 2 ^ s * 1 = 2 ^ s * ((2 ^ 32 - 1) + 1) :=
          (Nat.mul_add (2 ^ s) (2 ^ 32 - 1) 1).symm
        have h32 : (2 ^ 32 - 1) + 1 = 2 ^ 32 := by decide
        rw [Nat.mul_one, h32] at h1
        exact h1
      omega
  · intro hle
    have h1 : e * (2 ^ 32 - 1) ≤ 2 ^ s * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_right (2 ^ 32 - 1) hle
    have hsub : 2 ^ s * (2 ^ 32 - 1) + 2 ^ s = 2 ^ s * 2 ^ 32 := by
      have h2 : 2 ^ s * (2 ^ 32 - 1) + 2 ^ s * 1 = 2 ^ s * ((2 ^ 32 - 1) + 1) :=
        (Nat.mul_add (2 ^ s) (2 ^ 32 - 1) 1).symm
      have h32 : (2 ^ 32 - 1) + 1 = 2 ^ 32 := by decide
      rw [Nat.mul_one, h32] at h2
      exact h2
    omega

-- ============================================================================
-- SECTION 3: 33-Bit Overflow-Free Add-Shift & ARM NEON `vhaddq_u32` Exactness
-- ============================================================================

/-- `mulhi(x, m_lo) ≤ x` for all `m_lo < 2^32`, guaranteeing zero unsigned underflow in `x - q0`. -/
theorem mulhi_le_self {x m_lo : Nat} (hm : m_lo < 2 ^ 32) :
    (x * m_lo) / 2 ^ 32 ≤ x := by
  have hpos : 0 < 2 ^ 32 := pow2_pos 32
  have h1 : x * m_lo ≤ x * 2 ^ 32 := Nat.mul_le_mul_left x (Nat.le_of_lt hm)
  have h2 : (x * m_lo) / 2 ^ 32 ≤ (x * 2 ^ 32) / 2 ^ 32 := Nat.div_le_div_right h1
  rw [Nat.mul_div_cancel x hpos] at h2
  exact h2

/-- Overflow-free halving-add identity: `q0 + (x - q0) / 2 = (x + q0) / 2` whenever `q0 ≤ x`.
    Certifies exact bit-level equivalence with ARM NEON `vhaddq_u32(x, q0)`. -/
theorem addshift_halving_add_eq {x q0 : Nat} (hle : q0 ≤ x) :
    q0 + (x - q0) / 2 = (x + q0) / 2 := by
  omega

/-- Zero 32-bit unsigned overflow in the add-shift intermediate value `t = q0 + (x - q0) / 2`. -/
theorem addshift_no_overflow {x m_lo : Nat} (hx : x < 2 ^ 32) (hm : m_lo < 2 ^ 32) :
    let q0 := (x * m_lo) / 2 ^ 32
    q0 + (x - q0) / 2 < 2 ^ 32 := by
  have hle : (x * m_lo) / 2 ^ 32 ≤ x := mulhi_le_self hm
  dsimp only
  omega

/-- Exact algebraic equivalence between 32-bit overflow-free add-shift and full 33-bit multiply-shift. -/
theorem addshift_eq_full_div {x m_lo s : Nat} (hm : m_lo < 2 ^ 32) (hs : 1 ≤ s) :
    let q0 := (x * m_lo) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ (s - 1) = (x * (2 ^ 32 + m_lo)) / 2 ^ (32 + s) := by
  have hle : (x * m_lo) / 2 ^ 32 ≤ x := mulhi_le_self hm
  have hstep1 : (x * (2 ^ 32 + m_lo)) / 2 ^ 32 = x + (x * m_lo) / 2 ^ 32 := by
    rw [Nat.mul_add, mul_pow2_add_div]
  have hs_eq : 1 + (s - 1) = s := by omega
  have hpow : 2 ^ (32 + s) = 2 ^ 32 * 2 ^ s := Nat.pow_add 2 32 s
  have hpow_s : 2 ^ s = 2 * 2 ^ (s - 1) := by
    calc
      2 ^ s = 2 ^ (1 + (s - 1)) := by rw [hs_eq]
      _ = 2 ^ 1 * 2 ^ (s - 1) := Nat.pow_add 2 1 (s - 1)
      _ = 2 * 2 ^ (s - 1) := by rw [Nat.pow_one]
  dsimp only
  rw [addshift_halving_add_eq hle]
  calc
    ((x + (x * m_lo) / 2 ^ 32) / 2) / 2 ^ (s - 1)
        = (x + (x * m_lo) / 2 ^ 32) / (2 * 2 ^ (s - 1)) := Nat.div_div_eq_div_mul _ 2 _
    _ = (x + (x * m_lo) / 2 ^ 32) / 2 ^ s := by rw [← hpow_s]
    _ = ((x * (2 ^ 32 + m_lo)) / 2 ^ 32) / 2 ^ s := by rw [← hstep1]
    _ = (x * (2 ^ 32 + m_lo)) / (2 ^ 32 * 2 ^ s) := Nat.div_div_eq_div_mul _ _ _
    _ = (x * (2 ^ 32 + m_lo)) / 2 ^ (32 + s) := by rw [← hpow]

/-- **Theorem 3 — General 33-Bit Add-Shift Exactness (Overflow-Free & Underflow-Free).** -/
theorem magic_div_addshift_exact {d m_lo s : Nat}
    (hd : 0 < d) (hm : m_lo < 2 ^ 32) (hs : 1 ≤ s)
    (hlo : 2 ^ (32 + s) ≤ (2 ^ 32 + m_lo) * d)
    (hhi : ((2 ^ 32 + m_lo) * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 →
      let q0 := (x * m_lo) / 2 ^ 32
      let t := q0 + (x - q0) / 2
      q0 ≤ x ∧ t < 2 ^ 32 ∧ t / 2 ^ (s - 1) = x / d := by
  intro x hx
  dsimp only
  refine ⟨mulhi_le_self hm, addshift_no_overflow hx hm, ?_⟩
  rw [addshift_eq_full_div hm hs]
  exact magic_div_exact hd hlo hhi x hx

/-- Direct ARM NEON `vhaddq_u32` certificate: `((x + q0) / 2) / 2^(s - 1) = x / d`. -/
theorem magic_div_neon_vhadd_exact {d m_lo s : Nat}
    (hd : 0 < d) (hm : m_lo < 2 ^ 32) (hs : 1 ≤ s)
    (hlo : 2 ^ (32 + s) ≤ (2 ^ 32 + m_lo) * d)
    (hhi : ((2 ^ 32 + m_lo) * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 →
      let q0 := (x * m_lo) / 2 ^ 32
      ((x + q0) / 2) / 2 ^ (s - 1) = x / d := by
  intro x hx
  have h := magic_div_addshift_exact hd hm hs hlo hhi x hx
  dsimp only at h ⊢
  rw [← addshift_halving_add_eq h.1]
  exact h.2.2

/-- Exact modulo reconstruction under 33-bit add-shift (zero unsigned underflow). -/
theorem magic_mod_addshift_exact {d m_lo s : Nat}
    (hd : 0 < d) (hm : m_lo < 2 ^ 32) (hs : 1 ≤ s)
    (hlo : 2 ^ (32 + s) ≤ (2 ^ 32 + m_lo) * d)
    (hhi : ((2 ^ 32 + m_lo) * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 →
      let q0 := (x * m_lo) / 2 ^ 32
      let q := (q0 + (x - q0) / 2) / 2 ^ (s - 1)
      d * q ≤ x ∧ x - d * q = x % d := by
  intro x hx
  have h := magic_div_addshift_exact hd hm hs hlo hhi x hx
  dsimp only at h ⊢
  rw [h.2.2]
  have hdm : d * (x / d) + x % d = x := Nat.div_add_mod x d
  constructor <;> omega

-- ============================================================================
-- SECTION 4: Constructive Existence for ALL `1 ≤ d < 2^32`, Optimal `magicInit`,
--            and Multi-Lane SIMD / rANS Soundness
-- ============================================================================

/-- Ceiling binary logarithm helper: smallest `acc + k` with `d ≤ 2^(acc + k)`. -/
def ceilLog2Aux (fuel d acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if d ≤ 2 ^ acc then acc
    else ceilLog2Aux f d (acc + 1)

/-- Exact ceiling binary logarithm `⌈log₂ d⌉` for all `1 ≤ d < 2^32` (and general `d`). -/
def ceilLog2 (d : Nat) : Nat :=
  ceilLog2Aux d d 0

/-- Exact floor binary logarithm `⌊log₂ d⌋` for `d ≥ 1`. -/
def floorLog2Aux (fuel d acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if d < 2 ^ (acc + 1) then acc
    else floorLog2Aux f d (acc + 1)

def floorLog2 (d : Nat) : Nat :=
  floorLog2Aux d d 0

private theorem ceilLog2Aux_spec (fuel d acc : Nat)
    (hfuel : d ≤ 2 ^ (acc + fuel))
    (hprev : acc = 0 ∨ 2 ^ (acc - 1) < d) :
    let s := ceilLog2Aux fuel d acc
    acc ≤ s ∧ d ≤ 2 ^ s ∧ (s = 0 ∨ 2 ^ (s - 1) < d) := by
  induction fuel generalizing acc with
  | zero =>
    simp only [ceilLog2Aux, Nat.add_zero] at hfuel ⊢
    exact ⟨Nat.le_refl acc, hfuel, hprev⟩
  | succ f ih =>
    dsimp only [ceilLog2Aux]
    by_cases hle : d ≤ 2 ^ acc
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
      exact ⟨Nat.le_refl acc, hle, hprev⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
      have hfuel' : d ≤ 2 ^ ((acc + 1) + f) := by
        have hidx : (acc + 1) + f = acc + (f + 1) := by omega
        rw [hidx]
        exact hfuel
      have hprev' : acc + 1 = 0 ∨ 2 ^ ((acc + 1) - 1) < d := by
        right
        simp only [Nat.add_sub_cancel]
        omega
      have hrec := ih (acc + 1) hfuel' hprev'
      refine ⟨?_, hrec.2.1, hrec.2.2⟩
      omega

private theorem le_pow2_self (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos n
    omega

/-- Exact specification of `ceilLog2`: `d ≤ 2^s`, minimality (`s = 0 ∨ 2^(s-1) < d`),
    and upper bound `s ≤ 32` when `d < 2^32`. -/
theorem ceilLog2_spec {d : Nat} (_hd : 1 ≤ d) :
    let s := ceilLog2 d
    d ≤ 2 ^ s ∧ (s = 0 ∨ 2 ^ (s - 1) < d) := by
  have h := ceilLog2Aux_spec d d 0 (by simpa using le_pow2_self d) (Or.inl rfl)
  exact ⟨h.2.1, h.2.2⟩

theorem ceilLog2_eq_zero_iff {d : Nat} (hd : 1 ≤ d) : ceilLog2 d = 0 ↔ d = 1 := by
  have h := ceilLog2_spec hd
  constructor
  · intro hs
    rw [hs] at h
    have : d ≤ 1 := h.1
    omega
  · intro hd1
    subst hd1
    decide

theorem ceilLog2_pos_of_ge2 {d : Nat} (hd : 2 ≤ d) : 1 ≤ ceilLog2 d := by
  by_cases hs : ceilLog2 d = 0
  · have h1 := (ceilLog2_eq_zero_iff (by omega)).mp hs
    omega
  · omega

theorem ceilLog2_le_of_le_pow2 {d k : Nat} (hd : 1 ≤ d) (hdk : d ≤ 2 ^ k) :
    ceilLog2 d ≤ k := by
  have h := ceilLog2_spec hd
  by_cases hle : ceilLog2 d ≤ k
  · exact hle
  · have hklt : k ≤ ceilLog2 d - 1 := by omega
    cases h.2 with
    | inl hz => omega
    | inr hlt =>
      have hp : 2 ^ k ≤ 2 ^ (ceilLog2 d - 1) := pow2_mono hklt
      omega

theorem ceilLog2_le_32 {d : Nat} (hd : 1 ≤ d) (hdlt : d < 2 ^ 32) :
    ceilLog2 d ≤ 32 :=
  ceilLog2_le_of_le_pow2 hd (Nat.le_of_lt hdlt)

private theorem floorLog2Aux_spec (fuel d acc : Nat)
    (hfuel : d < 2 ^ (acc + fuel + 1))
    (hlo : 2 ^ acc ≤ d) :
    let l := floorLog2Aux fuel d acc
    2 ^ l ≤ d ∧ d < 2 ^ (l + 1) := by
  induction fuel generalizing acc with
  | zero =>
    simp only [floorLog2Aux, Nat.add_zero] at hfuel ⊢
    exact ⟨hlo, hfuel⟩
  | succ f ih =>
    dsimp only [floorLog2Aux]
    by_cases hlt : d < 2 ^ (acc + 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      exact ⟨hlo, hlt⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      have hfuel' : d < 2 ^ ((acc + 1) + f + 1) := by
        have hidx : (acc + 1) + f + 1 = acc + (f + 1) + 1 := by omega
        rw [hidx]
        exact hfuel
      have hlo' : 2 ^ (acc + 1) ≤ d := by omega
      exact ih (acc + 1) hfuel' hlo'

/-- Exact bracketing of `floorLog2 d`: `2^l ≤ d < 2^(l + 1)` for all `d ≥ 1`. -/
theorem floorLog2_spec {d : Nat} (hd : 1 ≤ d) :
    2 ^ floorLog2 d ≤ d ∧ d < 2 ^ (floorLog2 d + 1) := by
  have hlt : d < 2 ^ (0 + d + 1) := by
    have h1 := le_pow2_self d
    have h2 : 2 ^ d < 2 ^ (d + 1) := pow2_strict_mono (by omega)
    simpa using Nat.lt_of_le_of_lt h1 h2
  exact floorLog2Aux_spec d d 0 hlt (by simpa using hd)

theorem floorLog2_le_31 {d : Nat} (hd : 1 ≤ d) (hdlt : d < 2 ^ 32) :
    floorLog2 d ≤ 31 := by
  have h := floorLog2_spec hd
  by_cases hle : floorLog2 d ≤ 31
  · exact hle
  · have hge : 32 ≤ floorLog2 d := by omega
    have hp : 2 ^ 32 ≤ 2 ^ floorLog2 d := pow2_mono hge
    omega

/-- Exact identity `ceilLog2 d = floorLog2 d + 1` for every non-power-of-two `d ≥ 1`. -/
theorem ceilLog2_eq_floorLog2_succ {d : Nat} (hd : 1 ≤ d) (hne : d ≠ 2 ^ floorLog2 d) :
    ceilLog2 d = floorLog2 d + 1 := by
  have hfl := floorLog2_spec hd
  have hcs := ceilLog2_spec hd
  have hle : ceilLog2 d ≤ floorLog2 d + 1 :=
    ceilLog2_le_of_le_pow2 hd (Nat.le_of_lt hfl.2)
  have hge : floorLog2 d + 1 ≤ ceilLog2 d := by
    by_cases hc : ceilLog2 d ≤ floorLog2 d
    · have hp : 2 ^ ceilLog2 d ≤ 2 ^ floorLog2 d := pow2_mono hc
      omega
    · omega
  omega

/-- Exact identity `ceilLog2 (2^k) = k ∧ floorLog2 (2^k) = k`. -/
theorem ceilLog2_floorLog2_pow2 (k : Nat) :
    ceilLog2 (2 ^ k) = k ∧ floorLog2 (2 ^ k) = k := by
  have hpos : 1 ≤ 2 ^ k := pow2_pos k
  have hcs := ceilLog2_spec hpos
  have hfl := floorLog2_spec hpos
  have hcle : ceilLog2 (2 ^ k) ≤ k := ceilLog2_le_of_le_pow2 hpos (Nat.le_refl _)
  have hcge : k ≤ ceilLog2 (2 ^ k) := by
    by_cases hlt : ceilLog2 (2 ^ k) < k
    · have hp : 2 ^ ceilLog2 (2 ^ k) < 2 ^ k := pow2_strict_mono hlt
      omega
    · omega
  have hfle : floorLog2 (2 ^ k) ≤ k := by
    by_cases hgt : k < floorLog2 (2 ^ k)
    · have hp : 2 ^ k < 2 ^ floorLog2 (2 ^ k) := pow2_strict_mono hgt
      omega
    · omega
  have hfge : k ≤ floorLog2 (2 ^ k) := by
    by_cases hlt : floorLog2 (2 ^ k) < k
    · have hp : 2 ^ (floorLog2 (2 ^ k) + 1) ≤ 2 ^ k := pow2_mono (by omega)
      omega
    · omega
  exact ⟨by omega, by omega⟩

/-- Exact bounds for integer ceiling division `M = (B + d - 1) / d`. -/
theorem ceil_div_bounds {B d : Nat} (hd : 0 < d) :
    let M := (B + d - 1) / d
    B ≤ M * d ∧ M * d - B < d := by
  dsimp only
  have hdm : d * ((B + d - 1) / d) + (B + d - 1) % d = B + d - 1 := Nat.div_add_mod (B + d - 1) d
  have hr : (B + d - 1) % d < d := Nat.mod_lt (B + d - 1) hd
  have hcomm : ((B + d - 1) / d) * d = d * ((B + d - 1) / d) := Nat.mul_comm _ d
  constructor <;> omega

/-- Overflow-free C11 `uint64_t` ceiling division identity (valid even at `B = 2^64` via `UINT64_MAX`):
    `(B + d - 1) / d = (B - 1) / d + 1` for all `B ≥ 1, d ≥ 1`. -/
theorem ceil_div_eq_pred_div_succ {B d : Nat} (hB : 1 ≤ B) (hd : 0 < d) :
    (B + d - 1) / d = (B - 1) / d + 1 := by
  have heq : B + d - 1 = (B - 1) + d := by omega
  rw [heq, Nat.add_div_right (B - 1) hd]

/-- Overflow-free C11 `uint64_t` Granlund–Montgomery error identity:
    `((B + d - 1) / d) * d - B = d - 1 - (B - 1) % d` for all `B ≥ 1, d ≥ 1`. -/
theorem ceil_div_err_eq_pred_mod {B d : Nat} (hB : 1 ≤ B) (hd : 0 < d) :
    ((B + d - 1) / d) * d - B = d - 1 - (B - 1) % d := by
  rw [ceil_div_eq_pred_div_succ hB hd, Nat.add_mul, Nat.one_mul]
  have hdm : d * ((B - 1) / d) + (B - 1) % d = B - 1 := Nat.div_add_mod (B - 1) d
  have hcomm : ((B - 1) / d) * d = d * ((B - 1) / d) := Nat.mul_comm _ d
  have hr : (B - 1) % d < d := Nat.mod_lt (B - 1) hd
  omega

/-- **Theorem 4 — Constructive Existence for ALL `1 ≤ d < 2^32`.**
    `s := ceilLog2 d` and `M := (2^(32 + s) + d - 1) / d` ALWAYS satisfy the sharp
    Granlund–Montgomery inequality, `M < 2^33`, and exactness for every `x < 2^32`. -/
theorem magic_div_exists_all_u32 {d : Nat} (hd1 : 1 ≤ d) (hdlt : d < 2 ^ 32) :
    let s := ceilLog2 d
    let M := (2 ^ (32 + s) + d - 1) / d
    2 ^ (32 + s) ≤ M * d ∧
    (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s) ∧
    M < 2 ^ 33 ∧
    (∀ x, x < 2 ^ 32 → (x * M) / 2 ^ (32 + s) = x / d) := by
  dsimp only
  have hd0 : 0 < d := by omega
  let s := ceilLog2 d
  let M := (2 ^ (32 + s) + d - 1) / d
  have hcs := ceilLog2_spec hd1
  have hs32 : s ≤ 32 := ceilLog2_le_32 hd1 hdlt
  have hcb := ceil_div_bounds (B := 2 ^ (32 + s)) hd0
  have hlo : 2 ^ (32 + s) ≤ M * d := hcb.1
  have herr_lt_d : M * d - 2 ^ (32 + s) < d := hcb.2
  have herr_le : M * d - 2 ^ (32 + s) ≤ 2 ^ s - 1 := by
    have hds : d ≤ 2 ^ s := hcs.1
    omega
  have hhi : (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s) := by
    have h1 : (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) ≤ (2 ^ s - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_right (2 ^ 32 - 1) herr_le
    have h2 : (2 ^ s - 1) * (2 ^ 32 - 1) < 2 ^ s * 2 ^ 32 := by
      have h2s : 0 < 2 ^ s := pow2_pos s
      have h232 : 0 < 2 ^ 32 := pow2_pos 32
      have hb : 2 ^ 32 - 1 ≤ 2 ^ 32 := Nat.sub_le _ 1
      have hstep1 : (2 ^ s - 1) * (2 ^ 32 - 1) ≤ (2 ^ s - 1) * 2 ^ 32 :=
        Nat.mul_le_mul_left (2 ^ s - 1) hb
      have hsub1 : (2 ^ s - 1) + 1 = 2 ^ s := Nat.sub_add_cancel h2s
      have hadd : (2 ^ s - 1) * 2 ^ 32 + 2 ^ 32 = 2 ^ s * 2 ^ 32 := by
        calc
          (2 ^ s - 1) * 2 ^ 32 + 2 ^ 32
              = (2 ^ s - 1) * 2 ^ 32 + 1 * 2 ^ 32 := by rw [Nat.one_mul]
          _ = ((2 ^ s - 1) + 1) * 2 ^ 32 := (Nat.add_mul _ 1 _).symm
          _ = 2 ^ s * 2 ^ 32 := by rw [hsub1]
      have hlt : (2 ^ s - 1) * 2 ^ 32 < 2 ^ s * 2 ^ 32 := by
        rw [← hadd]
        exact Nat.lt_add_of_pos_right h232
      exact Nat.lt_of_le_of_lt hstep1 hlt
    have hpow : 2 ^ (32 + s) = 2 ^ s * 2 ^ 32 := by
      rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_lt h1 h2) hpow.symm
  have hMlt : M < 2 ^ 33 := by
    rw [Nat.div_lt_iff_lt_mul hd0]
    by_cases hs0 : s = 0
    · have hd_eq1 : d = 1 := (ceilLog2_eq_zero_iff hd1).mp hs0
      subst hd_eq1
      rw [hs0]
      decide
    · have hgt : 2 ^ (s - 1) < d := by
        cases hcs.2 with
        | inl hz => exact absurd hz hs0
        | inr h => exact h
      have hd_ge : 2 ^ (s - 1) + 1 ≤ d := by omega
      have hpow_rel : 2 ^ (32 + s) = 2 ^ 33 * 2 ^ (s - 1) := by
        have hexp : 32 + s = 33 + (s - 1) := by omega
        rw [hexp, Nat.pow_add]
      have h2sm1_le : 2 ^ (s - 1) ≤ 2 ^ 31 := pow2_mono (by omega)
      have h31_lt : 2 ^ 31 < 2 ^ 33 := by decide
      -- Goal: 2^(32 + s) + d - 1 < 2^33 * d
      -- Equivalently: 2^(32 + s) + d ≤ 2^33 * d, i.e., 2^(32 + s) ≤ (2^33 - 1) * d.
      have hbound : 2 ^ (32 + s) < (2 ^ 33 - 1) * d := by
        have hstep1 : (2 ^ 33 - 1) * (2 ^ (s - 1) + 1) ≤ (2 ^ 33 - 1) * d :=
          Nat.mul_le_mul_left (2 ^ 33 - 1) hd_ge
        have hstep2 : (2 ^ 33 - 1) * (2 ^ (s - 1) + 1)
            = (2 ^ 33 - 1) * 2 ^ (s - 1) + (2 ^ 33 - 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have hstep3 : (2 ^ 33 - 1) * 2 ^ (s - 1) + 2 ^ (s - 1) = 2 ^ 33 * 2 ^ (s - 1) := by
          have h1 : (2 ^ 33 - 1) * 2 ^ (s - 1) + 1 * 2 ^ (s - 1)
              = ((2 ^ 33 - 1) + 1) * 2 ^ (s - 1) := (Nat.add_mul _ 1 _).symm
          have h33 : (2 ^ 33 - 1) + 1 = 2 ^ 33 := by decide
          rw [Nat.one_mul, h33] at h1
          exact h1
        omega
      have hsplit : (2 ^ 33 - 1) * d + d = 2 ^ 33 * d := by
        have h1 : (2 ^ 33 - 1) * d + 1 * d = ((2 ^ 33 - 1) + 1) * d := (Nat.add_mul _ 1 d).symm
        have h33 : (2 ^ 33 - 1) + 1 = 2 ^ 33 := by decide
        rw [Nat.one_mul, h33] at h1
        exact h1
      omega
  exact ⟨hlo, hhi, hMlt, magic_div_exact hd0 hlo hhi⟩

/-- Universal 33-bit add-shift lower bound: for EVERY `2 ≤ d < 2^32`,
    `s = ceilLog2 d ≥ 1` and `2^32 ≤ M < 2^33`, so `m_lo = M - 2^32 < 2^32` ALWAYS works! -/
theorem magic_div_exists_addshift_ge2 {d : Nat} (hd2 : 2 ≤ d) (hdlt : d < 2 ^ 32) :
    let s := ceilLog2 d
    let M := (2 ^ (32 + s) + d - 1) / d
    1 ≤ s ∧ s ≤ 32 ∧ 2 ^ 32 ≤ M ∧ M < 2 ^ 33 ∧
    (∀ x, x < 2 ^ 32 →
      let m_lo := M - 2 ^ 32
      let q0 := (x * m_lo) / 2 ^ 32
      (q0 + (x - q0) / 2) / 2 ^ (s - 1) = x / d) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  let s := ceilLog2 d
  let M := (2 ^ (32 + s) + d - 1) / d
  have hs1 : 1 ≤ s := ceilLog2_pos_of_ge2 hd2
  have hs32 : s ≤ 32 := ceilLog2_le_32 hd1 hdlt
  have hall := magic_div_exists_all_u32 hd1 hdlt
  have hcs := ceilLog2_spec hd1
  have hMge : 2 ^ 32 ≤ M := by
    have hpow : 2 ^ 32 * d ≤ 2 ^ (32 + s) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left (2 ^ 32) hcs.1
    have hmul : 2 ^ 32 * d ≤ M * d := Nat.le_trans hpow hall.1
    exact le_of_mul_le_mul_right hd0 hmul
  refine ⟨hs1, hs32, hMge, hall.2.2.1, ?_⟩
  intro x hx
  have hm_lo : M - 2 ^ 32 < 2 ^ 32 := by
    have h33 : 2 ^ 33 = 2 ^ 32 + 2 ^ 32 := by decide
    have hlt33 : M < 2 ^ 33 := hall.2.2.1
    omega
  have hMeq : 2 ^ 32 + (M - 2 ^ 32) = M := by omega
  have hlo' : 2 ^ (32 + s) ≤ (2 ^ 32 + (M - 2 ^ 32)) * d := by rw [hMeq]; exact hall.1
  have hhi' : ((2 ^ 32 + (M - 2 ^ 32)) * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s) := by
    rw [hMeq]; exact hall.2.1
  exact (magic_div_addshift_exact hd0 hm_lo hs1 hlo' hhi' x hx).2.2

/-- Exact parameter structure mirroring C11 `ZcMagicU32`. -/
structure MagicParams where
  d : Nat
  mult : Nat
  shift : Nat
  isAddShift : Bool
  deriving Repr, DecidableEq

/-- Exact Lean 4 mirror of C11 `zc_magic_u32_init(uint32_t d)`:
    - `d = 1`: identity sentinel (`mult = 0, shift = 0, isAddShift = false`).
    - Power of two `d = 2^k` (`k ≥ 1`): 32-bit mul-shift `mult = 2^31, shift = k - 1`.
    - Non-power-of-two `d`: tries minimal `s_lo = floorLog2 d` (32-bit mul-shift);
      if the sharp GM bound holds, uses it; otherwise uses `s_hi = ceilLog2 d` 33-bit add-shift! -/
def magicInit (d : Nat) : MagicParams :=
  if d ≤ 1 then
    { d := d, mult := 0, shift := 0, isAddShift := false }
  else
    let l := floorLog2 d
    if d = 2 ^ l then
      { d := d, mult := 2 ^ 31, shift := l - 1, isAddShift := false }
    else
      let M_lo := (2 ^ (32 + l) + d - 1) / d
      let e_lo := M_lo * d - 2 ^ (32 + l)
      if e_lo * (2 ^ 32 - 1) < 2 ^ (32 + l) then
        { d := d, mult := M_lo, shift := l, isAddShift := false }
      else
        let s := ceilLog2 d
        let M_hi := (2 ^ (32 + s) + d - 1) / d
        { d := d, mult := M_hi - 2 ^ 32, shift := s, isAddShift := true }

/-- Exact Lean 4 mirror of C11 `zc_magic_u32_div`. -/
def magicEvalDiv (p : MagicParams) (x : Nat) : Nat :=
  if p.d ≤ 1 then x
  else if p.isAddShift then
    let q0 := (x * p.mult) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ (p.shift - 1)
  else
    ((x * p.mult) / 2 ^ 32) / 2 ^ p.shift

/-- Exact Lean 4 mirror of C11 `zc_magic_u32_mod`. -/
def magicEvalMod (p : MagicParams) (x : Nat) : Nat :=
  x - p.d * magicEvalDiv p x

/-- Helper: for non-power-of-two `d < 2^32`, `M_lo = (2^(32 + floorLog2 d) + d - 1) / d < 2^32`. -/
theorem mulhi_lo_lt_pow32 {d : Nat} (hd1 : 1 ≤ d) (hdlt : d < 2 ^ 32)
    (hne : d ≠ 2 ^ floorLog2 d) :
    (2 ^ (32 + floorLog2 d) + d - 1) / d < 2 ^ 32 := by
  have hd0 : 0 < d := by omega
  have hfl := floorLog2_spec hd1
  have hl31 : floorLog2 d ≤ 31 := floorLog2_le_31 hd1 hdlt
  have hd_ge : 2 ^ floorLog2 d + 1 ≤ d := by omega
  rw [Nat.div_lt_iff_lt_mul hd0]
  have hpow : 2 ^ (32 + floorLog2 d) = 2 ^ 32 * 2 ^ floorLog2 d := Nat.pow_add 2 32 (floorLog2 d)
  have h2l_le : 2 ^ floorLog2 d ≤ 2 ^ 31 := pow2_mono hl31
  have h31_lt : 2 ^ 31 < 2 ^ 32 - 1 := by decide
  have hbound : 2 ^ (32 + floorLog2 d) < (2 ^ 32 - 1) * d := by
    have h1 : (2 ^ 32 - 1) * (2 ^ floorLog2 d + 1) ≤ (2 ^ 32 - 1) * d :=
      Nat.mul_le_mul_left (2 ^ 32 - 1) hd_ge
    have h2 : (2 ^ 32 - 1) * (2 ^ floorLog2 d + 1)
        = (2 ^ 32 - 1) * 2 ^ floorLog2 d + (2 ^ 32 - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h3 : (2 ^ 32 - 1) * 2 ^ floorLog2 d + 2 ^ floorLog2 d = 2 ^ 32 * 2 ^ floorLog2 d := by
      have ha : (2 ^ 32 - 1) * 2 ^ floorLog2 d + 1 * 2 ^ floorLog2 d
          = ((2 ^ 32 - 1) + 1) * 2 ^ floorLog2 d := (Nat.add_mul _ 1 _).symm
      have h32 : (2 ^ 32 - 1) + 1 = 2 ^ 32 := by decide
      rw [Nat.one_mul, h32] at ha
      exact ha
    omega
  have hsplit : (2 ^ 32 - 1) * d + d = 2 ^ 32 * d := by
    have ha : (2 ^ 32 - 1) * d + 1 * d = ((2 ^ 32 - 1) + 1) * d := (Nat.add_mul _ 1 d).symm
    have h32 : (2 ^ 32 - 1) + 1 = 2 ^ 32 := by decide
    rw [Nat.one_mul, h32] at ha
    exact ha
  omega

/-- **End-to-End Soundness of `magicInit` (Exact C11 `zc_magic_u32_init` Mirror):**
    For EVERY `1 ≤ d < 2^32` and EVERY `x < 2^32`:
    1. `mult < 2^32` (fits in `uint32_t`)
    2. Shift count is UB-free (`shift < 32` for mul-shift; `1 ≤ shift ≤ 32` for add-shift)
    3. `magicEvalDiv (magicInit d) x = x / d`
    4. `magicEvalMod (magicInit d) x = x % d` and `d * q ≤ x`. -/
theorem magicInit_sound {d : Nat} (hd1 : 1 ≤ d) (hdlt : d < 2 ^ 32) :
    let p := magicInit d
    p.d = d ∧
    p.mult < 2 ^ 32 ∧
    (p.isAddShift = false → p.shift < 32) ∧
    (p.isAddShift = true → 1 ≤ p.shift ∧ p.shift ≤ 32) ∧
    (∀ x, x < 2 ^ 32 →
      magicEvalDiv p x = x / d ∧
      d * magicEvalDiv p x ≤ x ∧
      magicEvalMod p x = x % d) := by
  dsimp only
  by_cases hd_le1 : d ≤ 1
  · have hd_eq1 : d = 1 := by omega
    subst hd_eq1
    have hp1 : magicInit 1 = { d := 1, mult := 0, shift := 0, isAddShift := false } := by decide
    rw [hp1]
    refine ⟨rfl, by decide, fun _ => by decide, fun h => Bool.noConfusion h, ?_⟩
    intro x _
    have hdiv : magicEvalDiv { d := 1, mult := 0, shift := 0, isAddShift := false } x = x := by
      unfold magicEvalDiv
      rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.le_refl 1))]
    have hmod : magicEvalMod { d := 1, mult := 0, shift := 0, isAddShift := false } x = x - 1 * x := by
      unfold magicEvalMod
      rw [hdiv]
    rw [hdiv, hmod]
    omega
  · have hd2 : 2 ≤ d := by omega
    have hd0 : 0 < d := by omega
    let l := floorLog2 d
    have hfl := floorLog2_spec hd1
    have hl31 : l ≤ 31 := floorLog2_le_31 hd1 hdlt
    by_cases hpow2 : d = 2 ^ l
    · -- Power of two `d = 2^l`, `l ≥ 1`
      have hl1 : 1 ≤ l := by
        by_cases hl0 : l = 0
        · rw [hl0] at hpow2; omega
        · omega
      have hp_eq : magicInit d = { d := d, mult := 2 ^ 31, shift := l - 1, isAddShift := false } := by
        unfold magicInit
        rw [ite_eq_right_of_eq_false _ _ (eq_false hd_le1)]
        change (if d = 2 ^ l then _ else _) = _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpow2)]
      rw [hp_eq]
      dsimp only
      refine ⟨rfl, by decide, fun _ => by omega, fun h => Bool.noConfusion h, ?_⟩
      intro x hx
      have hdiv : magicEvalDiv { d := d, mult := 2 ^ 31, shift := l - 1, isAddShift := false } x = x / d := by
        unfold magicEvalDiv
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hd_le1), ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
        have hlo : 2 ^ (32 + (l - 1)) ≤ 2 ^ 31 * d := by
          rw [hpow2, ← Nat.pow_add]
          have hexp : 32 + (l - 1) = 31 + l := by omega
          rw [hexp]
          exact Nat.le_refl _
        have hhi : (2 ^ 31 * d - 2 ^ (32 + (l - 1))) * (2 ^ 32 - 1) < 2 ^ (32 + (l - 1)) := by
          have heq : 2 ^ 31 * d = 2 ^ (32 + (l - 1)) := by
            rw [hpow2, ← Nat.pow_add]
            have hexp : 31 + l = 32 + (l - 1) := by omega
            rw [hexp]
          rw [heq, Nat.sub_self, Nat.zero_mul]
          exact pow2_pos _
        exact magic_div_mulhi_shift_exact hd0 hlo hhi x hx
      refine ⟨hdiv, ?_, ?_⟩
      · rw [hdiv]
        have hdm := Nat.div_add_mod x d
        omega
      · unfold magicEvalMod
        dsimp only
        rw [hdiv]
        have hdm := Nat.div_add_mod x d
        omega
    · -- Non-power-of-two `d`
      let M_lo := (2 ^ (32 + l) + d - 1) / d
      let e_lo := M_lo * d - 2 ^ (32 + l)
      by_cases hok : e_lo * (2 ^ 32 - 1) < 2 ^ (32 + l)
      · have hp_eq : magicInit d = { d := d, mult := M_lo, shift := l, isAddShift := false } := by
          unfold magicInit
          rw [ite_eq_right_of_eq_false _ _ (eq_false hd_le1)]
          change (if d = 2 ^ l then _ else if e_lo * (2 ^ 32 - 1) < 2 ^ (32 + l) then _ else _) = _
          rw [ite_eq_right_of_eq_false _ _ (eq_false hpow2), ite_eq_left_of_eq_true _ _ (eq_true hok)]
        rw [hp_eq]
        dsimp only
        have hM_lt : M_lo < 2 ^ 32 := mulhi_lo_lt_pow32 hd1 hdlt hpow2
        have hcb := ceil_div_bounds (B := 2 ^ (32 + l)) hd0
        refine ⟨rfl, hM_lt, fun _ => by omega, fun h => Bool.noConfusion h, ?_⟩
        intro x hx
        have hdiv : magicEvalDiv { d := d, mult := M_lo, shift := l, isAddShift := false } x = x / d := by
          unfold magicEvalDiv
          dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false hd_le1), ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
          exact magic_div_mulhi_shift_exact hd0 hcb.1 hok x hx
        refine ⟨hdiv, ?_, ?_⟩
        · rw [hdiv]
          have hdm := Nat.div_add_mod x d
          omega
        · unfold magicEvalMod
          dsimp only
          rw [hdiv]
          have hdm := Nat.div_add_mod x d
          omega
      · let s := ceilLog2 d
        let M_hi := (2 ^ (32 + s) + d - 1) / d
        have hp_eq : magicInit d = { d := d, mult := M_hi - 2 ^ 32, shift := s, isAddShift := true } := by
          unfold magicInit
          rw [ite_eq_right_of_eq_false _ _ (eq_false hd_le1)]
          change (if d = 2 ^ l then _ else if e_lo * (2 ^ 32 - 1) < 2 ^ (32 + l) then _ else _) = _
          rw [ite_eq_right_of_eq_false _ _ (eq_false hpow2), ite_eq_right_of_eq_false _ _ (eq_false hok)]
        rw [hp_eq]
        dsimp only
        have hadd := magic_div_exists_addshift_ge2 hd2 hdlt
        have hm_lt : M_hi - 2 ^ 32 < 2 ^ 32 := by
          have h33 : 2 ^ 33 = 2 ^ 32 + 2 ^ 32 := by decide
          have hlt33 : M_hi < 2 ^ 33 := hadd.2.2.2.1
          omega
        refine ⟨rfl, hm_lt, fun h => Bool.noConfusion h, fun _ => ⟨hadd.1, hadd.2.1⟩, ?_⟩
        intro x hx
        have hdiv : magicEvalDiv { d := d, mult := M_hi - 2 ^ 32, shift := s, isAddShift := true } x = x / d := by
          unfold magicEvalDiv
          dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false hd_le1), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          exact hadd.2.2.2.2 x hx
        refine ⟨hdiv, ?_, ?_⟩
        · rw [hdiv]
          have hdm := Nat.div_add_mod x d
          omega
        · unfold magicEvalMod
          dsimp only
          rw [hdiv]
          have hdm := Nat.div_add_mod x d
          omega

/-- Exact C11 `uint64_t` mirror of `zc_magic_u32_init(uint32_t d)` using
    `(B - 1) / d + 1`, `(d - 1) - (B - 1) % d`, and `s = l + 1`. -/
def magicInitC11 (d : Nat) : MagicParams :=
  if d ≤ 1 then
    { d := d, mult := 0, shift := 0, isAddShift := false }
  else
    let l := floorLog2 d
    if d = 2 ^ l then
      { d := d, mult := 2 ^ 31, shift := l - 1, isAddShift := false }
    else
      let b_lo := 2 ^ (32 + l)
      let b_lo_m1 := b_lo - 1
      let M_lo := b_lo_m1 / d + 1
      let e_lo := (d - 1) - b_lo_m1 % d
      if e_lo * (2 ^ 32 - 1) < b_lo then
        { d := d, mult := M_lo, shift := l, isAddShift := false }
      else
        let s := l + 1
        let b_hi_m1 := 2 ^ (32 + s) - 1
        let M_hi := b_hi_m1 / d + 1
        { d := d, mult := M_hi - 2 ^ 32, shift := s, isAddShift := true }

/-- Zero `uint64_t` overflow certificate for every intermediate value in C11 `zc_magic_u32_init`:
    for all non-power-of-two `2 ≤ d < 2^32`, `b_lo < 2^64`, `e_lo * (2^32 - 1) < 2^64`,
    and `b_hi - 1 < 2^64`. -/
theorem c11_init_no_u64_overflow {d : Nat} (hd2 : 2 ≤ d) (hdlt : d < 2 ^ 32) :
    let l := floorLog2 d
    let b_lo := 2 ^ (32 + l)
    let e_lo := (d - 1) - (b_lo - 1) % d
    b_lo < 2 ^ 64 ∧
    e_lo * (2 ^ 32 - 1) < 2 ^ 64 ∧
    2 ^ (32 + (l + 1)) - 1 < 2 ^ 64 := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hl31 : floorLog2 d ≤ 31 := floorLog2_le_31 hd1 hdlt
  have hblo : 2 ^ (32 + floorLog2 d) < 2 ^ 64 := pow2_strict_mono (by omega)
  have he_le : (d - 1) - (2 ^ (32 + floorLog2 d) - 1) % d ≤ 2 ^ 32 - 2 := by omega
  have hprod : ((d - 1) - (2 ^ (32 + floorLog2 d) - 1) % d) * (2 ^ 32 - 1) < 2 ^ 64 := by
    have h1 : ((d - 1) - (2 ^ (32 + floorLog2 d) - 1) % d) * (2 ^ 32 - 1) ≤ (2 ^ 32 - 2) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_right (2 ^ 32 - 1) he_le
    have h2 : (2 ^ 32 - 2) * (2 ^ 32 - 1) ≤ (2 ^ 32 - 2) * 2 ^ 32 :=
      Nat.mul_le_mul_left (2 ^ 32 - 2) (Nat.sub_le _ 1)
    have h3 : (2 ^ 32 - 2) * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := by
      have hpos : 0 < 2 ^ 32 := pow2_pos 32
      have hlt : 2 ^ 32 - 2 < 2 ^ 32 := by decide
      exact Nat.mul_lt_mul_of_pos_right hlt hpos
    have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := (Nat.pow_add 2 32 32).symm
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (h64 ▸ h3)
  have hbhi : 2 ^ (32 + (floorLog2 d + 1)) - 1 < 2 ^ 64 := by
    have hle : 2 ^ (32 + (floorLog2 d + 1)) ≤ 2 ^ 64 := pow2_mono (by omega)
    have hpos : 0 < 2 ^ (32 + (floorLog2 d + 1)) := pow2_pos _
    omega
  exact ⟨hblo, hprod, hbhi⟩

/-- Bit-exact equivalence between the C11 `uint64_t` initializer `magicInitC11`
    and the mathematical specification `magicInit` for ALL `1 ≤ d < 2^32`. -/
theorem magicInitC11_eq_magicInit {d : Nat} (hd1 : 1 ≤ d) (_hdlt : d < 2 ^ 32) :
    magicInitC11 d = magicInit d := by
  by_cases hd_le1 : d ≤ 1
  · unfold magicInitC11 magicInit
    rw [ite_eq_left_of_eq_true _ _ (eq_true hd_le1),
        ite_eq_left_of_eq_true _ _ (eq_true hd_le1)]
  · have hd0 : 0 < d := by omega
    let l := floorLog2 d
    by_cases hpow2 : d = 2 ^ l
    · unfold magicInitC11 magicInit
      rw [ite_eq_right_of_eq_false _ _ (eq_false hd_le1),
          ite_eq_right_of_eq_false _ _ (eq_false hd_le1)]
      change (if d = 2 ^ l then _ else _) = (if d = 2 ^ l then _ else _)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hpow2),
          ite_eq_left_of_eq_true _ _ (eq_true hpow2)]
    · have hMlo : (2 ^ (32 + l) - 1) / d + 1 = (2 ^ (32 + l) + d - 1) / d :=
        (ceil_div_eq_pred_div_succ (pow2_pos (32 + l)) hd0).symm
      have helo : (d - 1) - (2 ^ (32 + l) - 1) % d =
          ((2 ^ (32 + l) + d - 1) / d) * d - 2 ^ (32 + l) :=
        (ceil_div_err_eq_pred_mod (pow2_pos (32 + l)) hd0).symm
      have hs : l + 1 = ceilLog2 d := (ceilLog2_eq_floorLog2_succ hd1 hpow2).symm
      have hMhi : (2 ^ (32 + (l + 1)) - 1) / d + 1 = (2 ^ (32 + ceilLog2 d) + d - 1) / d := by
        rw [hs]
        exact (ceil_div_eq_pred_div_succ (pow2_pos (32 + ceilLog2 d)) hd0).symm
      unfold magicInitC11 magicInit
      rw [ite_eq_right_of_eq_false _ _ (eq_false hd_le1),
          ite_eq_right_of_eq_false _ _ (eq_false hd_le1)]
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpow2),
          ite_eq_right_of_eq_false _ _ (eq_false hpow2)]
      change (if ((d - 1) - (2 ^ (32 + l) - 1) % d) * (2 ^ 32 - 1) < 2 ^ (32 + l) then
                MagicParams.mk d ((2 ^ (32 + l) - 1) / d + 1) l false
              else
                MagicParams.mk d (((2 ^ (32 + (l + 1)) - 1) / d + 1) - 2 ^ 32) (l + 1) true) =
             (if (((2 ^ (32 + l) + d - 1) / d) * d - 2 ^ (32 + l)) * (2 ^ 32 - 1) < 2 ^ (32 + l) then
                MagicParams.mk d ((2 ^ (32 + l) + d - 1) / d) l false
              else
                MagicParams.mk d (((2 ^ (32 + ceilLog2 d) + d - 1) / d) - 2 ^ 32) (ceilLog2 d) true)
      rw [helo, hMlo, hMhi, hs]

/-- Direct end-to-end soundness of the exact C11 `uint64_t` initializer `magicInitC11`. -/
theorem magicInitC11_sound {d : Nat} (hd1 : 1 ≤ d) (hdlt : d < 2 ^ 32) :
    let p := magicInitC11 d
    p.d = d ∧
    p.mult < 2 ^ 32 ∧
    (p.isAddShift = false → p.shift < 32) ∧
    (p.isAddShift = true → 1 ≤ p.shift ∧ p.shift ≤ 32) ∧
    (∀ x, x < 2 ^ 32 →
      magicEvalDiv p x = x / d ∧
      d * magicEvalDiv p x ≤ x ∧
      magicEvalMod p x = x % d) := by
  dsimp only
  rw [magicInitC11_eq_magicInit hd1 hdlt]
  exact magicInit_sound hd1 hdlt

/-- SIMD Uniform Vector DivMod Soundness (`u32x4`, `u32x8`, or arbitrary width `k`). -/
theorem simd_uniform_divmod_exact {k d : Nat} (hd1 : 1 ≤ d) (hdlt : d < 2 ^ 32)
    (vx : Fin k → Nat) (hvx : ∀ i, vx i < 2 ^ 32) :
    let p := magicInit d
    ∀ i : Fin k,
      magicEvalDiv p (vx i) = vx i / d ∧
      magicEvalMod p (vx i) = vx i % d := by
  dsimp only
  have hs := magicInit_sound hd1 hdlt
  intro i
  have hi := hs.2.2.2.2 (vx i) (hvx i)
  exact ⟨hi.1, hi.2.2⟩

/-- SIMD Heterogeneous Multi-Divisor / rANS Bucket Vectorizer Soundness:
    Every lane `i : Fin k` has its own independent divisor `vd i ∈ [1, 2^32 - 1]`. -/
theorem simd_multi_divisor_divmod_exact {k : Nat}
    (vd : Fin k → Nat) (hvd1 : ∀ i, 1 ≤ vd i) (hvdlt : ∀ i, vd i < 2 ^ 32)
    (vx : Fin k → Nat) (hvx : ∀ i, vx i < 2 ^ 32) :
    ∀ i : Fin k,
      let p := magicInit (vd i)
      magicEvalDiv p (vx i) = vx i / vd i ∧
      magicEvalMod p (vx i) = vx i % vd i ∧
      vd i * magicEvalDiv p (vx i) + magicEvalMod p (vx i) = vx i ∧
      magicEvalMod p (vx i) < vd i := by
  intro i
  have hs := magicInit_sound (hvd1 i) (hvdlt i)
  have hi := hs.2.2.2.2 (vx i) (hvx i)
  have hd0 : 0 < vd i := by have := hvd1 i; omega
  dsimp only
  refine ⟨hi.1, hi.2.2, ?_, ?_⟩
  · rw [hi.1, hi.2.2]
    exact Nat.div_add_mod (vx i) (vd i)
  · rw [hi.2.2]
    exact Nat.mod_lt (vx i) hd0

-- ============================================================================
-- SECTION 5: Concrete Certified Protocol / Video Divisor Theorems (Theorem 5)
-- ============================================================================

/-- Computable kernel verifier for the exact Granlund–Montgomery bound. -/
def checkGM32 (d M s : Nat) : Bool :=
  decide (0 < d ∧ 2 ^ (32 + s) ≤ M * d ∧ (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s))

/-- Soundness of `checkGM32`: passing kernel verification certifies exact `div` & `mod`
    for ALL `2^32` unsigned 32-bit inputs `x < 2^32`. -/
theorem checkGM32_sound {d M s : Nat} (h : checkGM32 d M s = true) :
    ∀ x, x < 2 ^ 32 →
      (x * M) / 2 ^ (32 + s) = x / d ∧
      d * ((x * M) / 2 ^ (32 + s)) ≤ x ∧
      x - d * ((x * M) / 2 ^ (32 + s)) = x % d := by
  unfold checkGM32 at h
  have hp := of_decide_eq_true h
  intro x hx
  have hdiv := magic_div_exact hp.1 hp.2.1 hp.2.2 x hx
  have hmod := magic_mod_exact hp.1 hp.2.1 hp.2.2 x hx
  exact ⟨hdiv, hmod.1, hmod.2⟩

/-- Computable kernel verifier for 33-bit add-shift certificates (`M = 2^32 + m_lo`, `s ≥ 1`). -/
def checkGM32AddShift (d m_lo s : Nat) : Bool :=
  decide (0 < d ∧ m_lo < 2 ^ 32 ∧ 1 ≤ s ∧
    2 ^ (32 + s) ≤ (2 ^ 32 + m_lo) * d ∧
    ((2 ^ 32 + m_lo) * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s))

theorem checkGM32AddShift_sound {d m_lo s : Nat} (h : checkGM32AddShift d m_lo s = true) :
    ∀ x, x < 2 ^ 32 →
      let q0 := (x * m_lo) / 2 ^ 32
      let q := (q0 + (x - q0) / 2) / 2 ^ (s - 1)
      q0 ≤ x ∧ q0 + (x - q0) / 2 < 2 ^ 32 ∧
      q = x / d ∧ d * q ≤ x ∧ x - d * q = x % d := by
  unfold checkGM32AddShift at h
  have hp := of_decide_eq_true h
  intro x hx
  have hdiv := magic_div_addshift_exact hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 x hx
  have hmod := magic_mod_addshift_exact hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 x hx
  exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2, hmod.1, hmod.2⟩

/-- **Theorem 5.1 — `d = 3` (RGB / YUV420 triad indexing): 32-bit mul-shift `(M = 0xAAAAAAAB, s = 1)`.** -/
theorem cert_div_3 : ∀ x, x < 2 ^ 32 →
    ((x * 2863311531) / 2 ^ 32) / 2 ^ 1 = x / 3 := by
  intro x hx
  rw [div_pow2_split]
  exact (checkGM32_sound (d := 3) (M := 2863311531) (s := 1) (by decide) x hx).1

/-- **Theorem 5.2 — `d = 5` (5-lane / FEC stride): 32-bit mul-shift `(M = 0xCCCCCCCD, s = 2)`.** -/
theorem cert_div_5 : ∀ x, x < 2 ^ 32 →
    ((x * 3435973837) / 2 ^ 32) / 2 ^ 2 = x / 5 := by
  intro x hx
  rw [div_pow2_split]
  exact (checkGM32_sound (d := 5) (M := 3435973837) (s := 2) (by decide) x hx).1

/-- **Theorem 5.3 — `d = 7` (classic minimal 33-bit add-shift case): `(m_lo = 0x24924925, s = 3)`.** -/
theorem cert_div_7 : ∀ x, x < 2 ^ 32 →
    let q0 := (x * 613566757) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ 2 = x / 7 ∧
    x - 7 * ((q0 + (x - q0) / 2) / 2 ^ 2) = x % 7 := by
  intro x hx
  have h := checkGM32AddShift_sound (d := 7) (m_lo := 613566757) (s := 3) (by decide) x hx
  exact ⟨h.2.2.1, h.2.2.2.2⟩

/-- **Theorem 5.4 — `d = 12` (12-bit / YUV420 macroblock): 32-bit mul-shift `(M = 0xAAAAAAAB, s = 3)`.** -/
theorem cert_div_12 : ∀ x, x < 2 ^ 32 →
    ((x * 2863311531) / 2 ^ 32) / 2 ^ 3 = x / 12 := by
  intro x hx
  rw [div_pow2_split]
  exact (checkGM32_sound (d := 12) (M := 2863311531) (s := 3) (by decide) x hx).1

/-- **Theorem 5.5 — `d = 14` (33-bit add-shift): `(m_lo = 0x24924925, s = 4)`.** -/
theorem cert_div_14 : ∀ x, x < 2 ^ 32 →
    let q0 := (x * 613566757) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ 3 = x / 14 := by
  intro x hx
  exact (checkGM32AddShift_sound (d := 14) (m_lo := 613566757) (s := 4) (by decide) x hx).2.2.1

/-- **Theorem 5.6 — `d = 60` (60 fps video frame pacing): 32-bit mul-shift `(M = 0x88888889, s = 5)`.** -/
theorem cert_div_60 : ∀ x, x < 2 ^ 32 →
    ((x * 2290649225) / 2 ^ 32) / 2 ^ 5 = x / 60 ∧
    x - 60 * (((x * 2290649225) / 2 ^ 32) / 2 ^ 5) = x % 60 := by
  intro x hx
  have h := checkGM32_sound (d := 60) (M := 2290649225) (s := 5) (by decide) x hx
  rw [div_pow2_split]
  exact ⟨h.1, h.2.2⟩

/-- **Theorem 5.7 — `d = 100` (centisecond / percentage bucket):
    32-bit optimal mul-shift `(M = 0xA3D70A3E, s = 6)`. -/
theorem cert_div_100 : ∀ x, x < 2 ^ 32 →
    ((x * 2748779070) / 2 ^ 32) / 2 ^ 6 = x / 100 ∧
    x - 100 * (((x * 2748779070) / 2 ^ 32) / 2 ^ 6) = x % 100 := by
  intro x hx
  have h := checkGM32_sound (d := 100) (M := 2748779070) (s := 6) (by decide) x hx
  rw [div_pow2_split]
  exact ⟨h.1, h.2.2⟩

/-- **Theorem 5.7b — `d = 100` also admits the constructive `ceilLog2` 33-bit add-shift
    `(m_lo = 1202590843 = 0x47AE147B, s = 7)`. -/
theorem cert_div_100_addshift : ∀ x, x < 2 ^ 32 →
    let q0 := (x * 1202590843) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ 6 = x / 100 := by
  intro x hx
  exact (checkGM32AddShift_sound (d := 100) (m_lo := 1202590843) (s := 7) (by decide) x hx).2.2.1

/-- **Theorem 5.8 — `d = 1000` (millisecond / kbps timing): 32-bit mul-shift `(M = 0x83126E98, s = 9)`.** -/
theorem cert_div_1000 : ∀ x, x < 2 ^ 32 →
    ((x * 2199023256) / 2 ^ 32) / 2 ^ 9 = x / 1000 ∧
    x - 1000 * (((x * 2199023256) / 2 ^ 32) / 2 ^ 9) = x % 1000 := by
  intro x hx
  have h := checkGM32_sound (d := 1000) (M := 2199023256) (s := 9) (by decide) x hx
  rw [div_pow2_split]
  exact ⟨h.1, h.2.2⟩

/-- **Theorem 5.9 — `d = 1200` (`zcrudp` QUIC/UDP safe MTU bucket): 32-bit mul-shift `(M = 0xDA740DA8, s = 10)`.** -/
theorem cert_div_1200 : ∀ x, x < 2 ^ 32 →
    ((x * 3665038760) / 2 ^ 32) / 2 ^ 10 = x / 1200 ∧
    x - 1200 * (((x * 3665038760) / 2 ^ 32) / 2 ^ 10) = x % 1200 := by
  intro x hx
  have h := checkGM32_sound (d := 1200) (M := 3665038760) (s := 10) (by decide) x hx
  rw [div_pow2_split]
  exact ⟨h.1, h.2.2⟩

/-- **Theorem 5.10 — `d = 1404` (`zcrudp` Ethernet payload MTU bucket — genuinely requires 33-bit add-shift!):
    `(m_lo = 1970056225 = 0x756CAC21, s = 11)`. -/
theorem cert_div_1404 : ∀ x, x < 2 ^ 32 →
    let q0 := (x * 1970056225) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ 10 = x / 1404 ∧
    x - 1404 * ((q0 + (x - q0) / 2) / 2 ^ 10) = x % 1404 := by
  intro x hx
  have h := checkGM32AddShift_sound (d := 1404) (m_lo := 1970056225) (s := 11) (by decide) x hx
  exact ⟨h.2.2.1, h.2.2.2.2⟩

/-- Exact proof that `d = 1404` CANNOT use 32-bit mul-shift at `s = floorLog2 1404 = 10`
    (its error `e_lo = 1276 > 2^10 = 1024`), justifying why `magicInit 1404` selects 33-bit add-shift! -/
theorem cert_1404_requires_addshift :
    let M_lo := (2 ^ (32 + 10) + 1404 - 1) / 1404
    2 ^ (32 + 10) ≤ (M_lo * 1404 - 2 ^ (32 + 10)) * (2 ^ 32 - 1) := by
  decide

/-- Exact proof that `d = 7` CANNOT use 32-bit mul-shift at `s = floorLog2 7 = 2`
    (its error `e_lo = 5 > 2^2 = 4`), justifying why `magicInit 7` selects 33-bit add-shift! -/
theorem cert_7_requires_addshift :
    let M_lo := (2 ^ (32 + 2) + 7 - 1) / 7
    2 ^ (32 + 2) ≤ (M_lo * 7 - 2 ^ (32 + 2)) * (2 ^ 32 - 1) := by
  decide

/-- **Theorem 5.11 — Extreme `s = 32` (`UINT64_MAX`) 33-bit add-shift certificate for `d = 7 * 2^29 = 0xE0000000`:**
    `(m_lo = 613566757 = 0x24924925, s = 32, post_shift = 31)`. -/
theorem cert_div_0xE0000000 : ∀ x, x < 2 ^ 32 →
    let q0 := (x * 613566757) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ 31 = x / 3758096384 ∧
    x - 3758096384 * ((q0 + (x - q0) / 2) / 2 ^ 31) = x % 3758096384 := by
  intro x hx
  have h := checkGM32AddShift_sound (d := 3758096384) (m_lo := 613566757) (s := 32) (by decide) x hx
  exact ⟨h.2.2.1, h.2.2.2.2⟩

/-- **Theorem 5.12 — Extreme `s = 32` (`UINT64_MAX`) 33-bit add-shift certificate for `d = 2^32 - 2 = 0xFFFFFFFE`:**
    `(m_lo = 3, s = 32, post_shift = 31)`. -/
theorem cert_div_0xFFFFFFFE : ∀ x, x < 2 ^ 32 →
    let q0 := (x * 3) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ 31 = x / 4294967294 ∧
    x - 4294967294 * ((q0 + (x - q0) / 2) / 2 ^ 31) = x % 4294967294 := by
  intro x hx
  have h := checkGM32AddShift_sound (d := 4294967294) (m_lo := 3) (s := 32) (by decide) x hx
  exact ⟨h.2.2.1, h.2.2.2.2⟩

/-- Verification that `magicInit` synthesizes the exact certified constants for protocol divisors. -/
theorem cert_magicInit_protocol_table :
    magicInit 3 = { d := 3, mult := 2863311531, shift := 1, isAddShift := false } ∧
    magicInit 5 = { d := 5, mult := 3435973837, shift := 2, isAddShift := false } ∧
    magicInit 7 = { d := 7, mult := 613566757, shift := 3, isAddShift := true } ∧
    magicInit 12 = { d := 12, mult := 2863311531, shift := 3, isAddShift := false } ∧
    magicInit 14 = { d := 14, mult := 613566757, shift := 4, isAddShift := true } ∧
    magicInit 60 = { d := 60, mult := 2290649225, shift := 5, isAddShift := false } ∧
    magicInit 100 = { d := 100, mult := 2748779070, shift := 6, isAddShift := false } ∧
    magicInit 1000 = { d := 1000, mult := 2199023256, shift := 9, isAddShift := false } ∧
    magicInit 1200 = { d := 1200, mult := 3665038760, shift := 10, isAddShift := false } ∧
    magicInit 1404 = { d := 1404, mult := 1970056225, shift := 11, isAddShift := true } := by
  decide

end ZcvidMagicDivSimd

#print axioms ZcvidMagicDivSimd.magic_div_exact
#print axioms ZcvidMagicDivSimd.magic_mod_exact
#print axioms ZcvidMagicDivSimd.magic_div_addshift_exact
#print axioms ZcvidMagicDivSimd.magic_div_neon_vhadd_exact
#print axioms ZcvidMagicDivSimd.magic_div_exists_all_u32
#print axioms ZcvidMagicDivSimd.magicInit_sound
#print axioms ZcvidMagicDivSimd.magicInitC11_eq_magicInit
#print axioms ZcvidMagicDivSimd.magicInitC11_sound
#print axioms ZcvidMagicDivSimd.c11_init_no_u64_overflow
#print axioms ZcvidMagicDivSimd.simd_multi_divisor_divmod_exact
#print axioms ZcvidMagicDivSimd.cert_div_7
#print axioms ZcvidMagicDivSimd.cert_div_1200
#print axioms ZcvidMagicDivSimd.cert_div_1404
#print axioms ZcvidMagicDivSimd.cert_div_0xFFFFFFFE
#print axioms ZcvidMagicDivSimd.cert_magicInit_protocol_table
#print axioms ZcvidMagicDivSimd.pow2_pos
#print axioms ZcvidMagicDivSimd.pow2_mono
#print axioms ZcvidMagicDivSimd.pow2_strict_mono
#print axioms ZcvidMagicDivSimd.div_eq_of_bounds
#print axioms ZcvidMagicDivSimd.div_pow2_split
#print axioms ZcvidMagicDivSimd.mul_pow2_add_div
#print axioms ZcvidMagicDivSimd.mul_le_mul_of_le_left
#print axioms ZcvidMagicDivSimd.mul_le_mul_of_le_right
#print axioms ZcvidMagicDivSimd.lt_of_mul_lt_mul_right
#print axioms ZcvidMagicDivSimd.le_of_mul_le_mul_right
#print axioms ZcvidMagicDivSimd.magic_div_exact_general
#print axioms ZcvidMagicDivSimd.magic_div_mulhi_shift_exact
#print axioms ZcvidMagicDivSimd.magic_divmod_reconstruct
#print axioms ZcvidMagicDivSimd.magic_gm_lower_bound_necessary
#print axioms ZcvidMagicDivSimd.gm_err_le_pow2_iff
#print axioms ZcvidMagicDivSimd.mulhi_le_self
#print axioms ZcvidMagicDivSimd.addshift_halving_add_eq
#print axioms ZcvidMagicDivSimd.addshift_no_overflow
#print axioms ZcvidMagicDivSimd.addshift_eq_full_div
#print axioms ZcvidMagicDivSimd.magic_mod_addshift_exact
#print axioms ZcvidMagicDivSimd.ceilLog2_spec
#print axioms ZcvidMagicDivSimd.ceilLog2_eq_zero_iff
#print axioms ZcvidMagicDivSimd.ceilLog2_pos_of_ge2
#print axioms ZcvidMagicDivSimd.ceilLog2_le_of_le_pow2
#print axioms ZcvidMagicDivSimd.ceilLog2_le_32
#print axioms ZcvidMagicDivSimd.floorLog2_spec
#print axioms ZcvidMagicDivSimd.floorLog2_le_31
#print axioms ZcvidMagicDivSimd.ceilLog2_eq_floorLog2_succ
#print axioms ZcvidMagicDivSimd.ceilLog2_floorLog2_pow2
#print axioms ZcvidMagicDivSimd.ceil_div_bounds
#print axioms ZcvidMagicDivSimd.ceil_div_eq_pred_div_succ
#print axioms ZcvidMagicDivSimd.ceil_div_err_eq_pred_mod
#print axioms ZcvidMagicDivSimd.magic_div_exists_addshift_ge2
#print axioms ZcvidMagicDivSimd.mulhi_lo_lt_pow32
#print axioms ZcvidMagicDivSimd.simd_uniform_divmod_exact
#print axioms ZcvidMagicDivSimd.checkGM32_sound
#print axioms ZcvidMagicDivSimd.checkGM32AddShift_sound
#print axioms ZcvidMagicDivSimd.cert_div_3
#print axioms ZcvidMagicDivSimd.cert_div_5
#print axioms ZcvidMagicDivSimd.cert_div_12
#print axioms ZcvidMagicDivSimd.cert_div_14
#print axioms ZcvidMagicDivSimd.cert_div_60
#print axioms ZcvidMagicDivSimd.cert_div_100
#print axioms ZcvidMagicDivSimd.cert_div_100_addshift
#print axioms ZcvidMagicDivSimd.cert_div_1000
#print axioms ZcvidMagicDivSimd.cert_1404_requires_addshift
#print axioms ZcvidMagicDivSimd.cert_7_requires_addshift
#print axioms ZcvidMagicDivSimd.cert_div_0xE0000000
