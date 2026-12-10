/-!
# Formally Certified Lean 4 → C11 Generator:
# Granlund–Montgomery 32-Bit Magic Divisors & Conflict-Free Odd-Cache-Line SoA Strides

Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO `lake` imports, ZERO `native_decide`,
ZERO custom axioms, ZERO `sorry`/`sorryAx`).

1. **Universal Granlund–Montgomery 32-Bit Soundness (`magicEntry_sound`)**:
   - Certifies BOTH 32-bit mul-shift (`((x * mult) / 2^32) / 2^shift`) AND
     33-bit overflow-free add-shift (`(q0 + (x - q0) / 2) / 2^(shift - 1)`)
     for ALL `2^32` unsigned inputs `x < 2^32`, including exact quotient,
     zero-underflow modulo reconstruction (`d * q ≤ x ∧ x - d * q = x % d`),
     UB-free shift counts, zero 32-bit intermediate overflow, and ARM NEON
     `vhaddq_u32` halving-add equivalence (`q0 + (x - q0) / 2 = (x + q0) / 2`).
2. **Universal Conflict-Free Odd-Cache-Line SoA Stride Soundness
   (`strideEntry_conflict_free_sound`)**:
   - Certifies capacity (`strideBytes ≥ nElems * elemBytes`), cache-line
     alignment (`strideBytes % lineBytes = 0`), odd cache-line count
     (`(strideBytes / lineBytes) % 2 = 1`), minimal `< 2 * lineBytes` padding
     overhead, exact element stride (`strideElems * elemBytes = strideBytes`),
     zero set-associative cache conflicts across ALL `2^k` cache sets at every
     element index `i`, and strict byte-level field disjointness (`restrict`).
3. **Kernel-Certified Production Tables (`all_magic_entries_sound`,
   `all_stride_entries_sound`)**:
   - 20 real `zcrudp`/`zcvid`/`zcstream` protocol, audio, video, and MTU divisors
     `{3, 5, 6, 7, 10, 12, 15, 24, 30, 48, 60, 100, 120, 240, 1000, 1200,
       1404, 1472, 1500, 48000}` (covering both mul-shift and 33-bit add-shift).
   - 6 conflict-free SoA stride profiles for 64B and 128B cache lines:
     `(1024, 4, 64)`, `(1024, 4, 128)`, `(4096, 4, 64)`, `(4096, 4, 128)`,
     `(8192, 4, 128)`, `(4096, 8, 128)`.
4. **Deterministic Pure-Lean C11 Header Emitter (`emitMagicDivGenHeader`)**:
   - Reproducible via:
     `lean --run lean4/ZcvidMagicDivGen.lean [--out csrc/zcvid_magic_div_gen.h | --check csrc/zcvid_magic_div_gen.h]`
-/

namespace ZcvidMagicDivGen

-- ============================================================================
-- SECTION 1: Power-of-Two, Division & Granlund–Montgomery Core Theorems
-- ============================================================================

abbrev W32 : Nat := 2 ^ 32

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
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

/-- Equivalence between Granlund–Montgomery's sharp upper bound `err * (2^32 - 1) < B`
    and its 64-bit overflow-proof C11 `_Static_assert` form `err ≤ (B - 1) / (2^32 - 1)`. -/
theorem gm_upper_bound_div_iff {err B : Nat} (hB : 0 < B) :
    err * (2 ^ 32 - 1) < B ↔ err ≤ (B - 1) / (2 ^ 32 - 1) := by
  have hK : 0 < 2 ^ 32 - 1 := by decide
  constructor
  · intro hlt
    have hle : err * (2 ^ 32 - 1) ≤ B - 1 := by omega
    have hdiv : (err * (2 ^ 32 - 1)) / (2 ^ 32 - 1) ≤ (B - 1) / (2 ^ 32 - 1) :=
      Nat.div_le_div_right hle
    rw [Nat.mul_div_cancel err hK] at hdiv
    exact hdiv
  · intro hle
    have hmul : err * (2 ^ 32 - 1) ≤ ((B - 1) / (2 ^ 32 - 1)) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_right (2 ^ 32 - 1) hle
    have hdm : (2 ^ 32 - 1) * ((B - 1) / (2 ^ 32 - 1)) + (B - 1) % (2 ^ 32 - 1) = B - 1 :=
      Nat.div_add_mod (B - 1) (2 ^ 32 - 1)
    have hcomm : ((B - 1) / (2 ^ 32 - 1)) * (2 ^ 32 - 1) =
        (2 ^ 32 - 1) * ((B - 1) / (2 ^ 32 - 1)) := Nat.mul_comm _ _
    omega

/-- Certifies that C11's UB-avoiding `(s >= 32u) ? 0u : (t >> s)` matches Lean's `t / 2 ^ s`. -/
theorem div_pow2_eq_zero_of_ge32 {t s : Nat} (ht : t < 2 ^ 32) (hs : 32 ≤ s) :
    t / 2 ^ s = 0 := by
  have hpow : 2 ^ 32 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  exact Nat.div_eq_of_lt (by omega)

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

/-- General Granlund–Montgomery exactness for ANY word size `W > 0`, radix `B > 0`, `d > 0`. -/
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

theorem magic_div_exact {d M s : Nat} (hd : 0 < d)
    (hlo : 2 ^ (32 + s) ≤ M * d)
    (hhi : (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 → (x * M) / 2 ^ (32 + s) = x / d :=
  magic_div_exact_general (pow2_pos 32) (pow2_pos (32 + s)) hd hlo hhi

theorem magic_div_mulhi_shift_exact {d M s : Nat} (hd : 0 < d)
    (hlo : 2 ^ (32 + s) ≤ M * d)
    (hhi : (M * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 → ((x * M) / 2 ^ 32) / 2 ^ s = x / d := by
  intro x hx
  rw [div_pow2_split]
  exact magic_div_exact hd hlo hhi x hx

theorem mulhi_le_self {x m_lo : Nat} (hm : m_lo < 2 ^ 32) :
    (x * m_lo) / 2 ^ 32 ≤ x := by
  have hpos : 0 < 2 ^ 32 := pow2_pos 32
  have h1 : x * m_lo ≤ x * 2 ^ 32 := Nat.mul_le_mul_left x (Nat.le_of_lt hm)
  have h2 : (x * m_lo) / 2 ^ 32 ≤ (x * 2 ^ 32) / 2 ^ 32 := Nat.div_le_div_right h1
  rw [Nat.mul_div_cancel x hpos] at h2
  exact h2

theorem addshift_halving_add_eq {x q0 : Nat} (hle : q0 ≤ x) :
    q0 + (x - q0) / 2 = (x + q0) / 2 := by
  omega

theorem addshift_no_overflow {x m_lo : Nat} (hx : x < 2 ^ 32) (hm : m_lo < 2 ^ 32) :
    let q0 := (x * m_lo) / 2 ^ 32
    q0 + (x - q0) / 2 < 2 ^ 32 := by
  have hle : (x * m_lo) / 2 ^ 32 ≤ x := mulhi_le_self hm
  dsimp only
  omega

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

theorem magic_div_addshift_exact {d m_lo s : Nat}
    (hd : 0 < d) (hm : m_lo < 2 ^ 32) (hs : 1 ≤ s)
    (hlo : 2 ^ (32 + s) ≤ (2 ^ 32 + m_lo) * d)
    (hhi : ((2 ^ 32 + m_lo) * d - 2 ^ (32 + s)) * (2 ^ 32 - 1) < 2 ^ (32 + s)) :
    ∀ x, x < 2 ^ 32 →
      let q0 := (x * m_lo) / 2 ^ 32
      let t := q0 + (x - q0) / 2
      q0 ≤ x ∧ t < 2 ^ 32 ∧ t = (x + q0) / 2 ∧ t / 2 ^ (s - 1) = x / d := by
  intro x hx
  have hle : (x * m_lo) / 2 ^ 32 ≤ x := mulhi_le_self hm
  dsimp only
  refine ⟨hle, addshift_no_overflow hx hm, addshift_halving_add_eq hle, ?_⟩
  rw [addshift_eq_full_div hm hs]
  exact magic_div_exact hd hlo hhi x hx

-- ============================================================================
-- SECTION 2: `MagicEntry`, Universal `magicEntry_sound`, & Certified 20-Divisor Table
-- ============================================================================

/-- Certified unsigned 32-bit Granlund–Montgomery magic divisor entry. -/
structure MagicEntry where
  d : Nat
  mult : Nat
  shift : Nat
  isAddShift : Bool
  deriving Repr, DecidableEq

/-- Exact Lean 4 mirror of C11 `zc_magic_gen_div_u32`. -/
def magicEvalDiv (e : MagicEntry) (x : Nat) : Nat :=
  if e.d ≤ 1 then
    if e.d = 0 then 0 else x
  else if e.isAddShift then
    let q0 := (x * e.mult) / 2 ^ 32
    (q0 + (x - q0) / 2) / 2 ^ (e.shift - 1)
  else
    ((x * e.mult) / 2 ^ 32) / 2 ^ e.shift

/-- Exact Lean 4 mirror of C11 `zc_magic_gen_mod_u32`. -/
def magicEvalMod (e : MagicEntry) (x : Nat) : Nat :=
  if e.d ≤ 1 then 0 else x - e.d * magicEvalDiv e x

/-- Propositional validity certificate for a `MagicEntry` (both mul-shift and 33-bit add-shift). -/
def MagicEntry.Valid (e : MagicEntry) : Prop :=
  2 ≤ e.d ∧ e.d < 2 ^ 32 ∧ e.mult < 2 ^ 32 ∧
  if e.isAddShift then
    1 ≤ e.shift ∧ e.shift ≤ 32 ∧
    2 ^ (32 + e.shift) ≤ (2 ^ 32 + e.mult) * e.d ∧
    ((2 ^ 32 + e.mult) * e.d - 2 ^ (32 + e.shift)) * (2 ^ 32 - 1) < 2 ^ (32 + e.shift)
  else
    e.shift < 32 ∧
    2 ^ (32 + e.shift) ≤ e.mult * e.d ∧
    (e.mult * e.d - 2 ^ (32 + e.shift)) * (2 ^ 32 - 1) < 2 ^ (32 + e.shift)

/-- End-to-end semantic soundness specification for a `MagicEntry` across ALL `x < 2^32`. -/
def MagicEntry.Sound (e : MagicEntry) : Prop :=
  2 ≤ e.d ∧ e.d < 2 ^ 32 ∧ e.mult < 2 ^ 32 ∧
  (e.isAddShift = false → e.shift < 32) ∧
  (e.isAddShift = true → 1 ≤ e.shift ∧ e.shift ≤ 32) ∧
  (∀ x, x < 2 ^ 32 →
    x * e.mult < 2 ^ 64 ∧
    (x * e.mult) / 2 ^ 32 < 2 ^ 32 ∧
    magicEvalDiv e x = x / e.d ∧
    e.d * magicEvalDiv e x ≤ x ∧
    magicEvalMod e x = x % e.d ∧
    (e.isAddShift = true →
      let q0 := (x * e.mult) / 2 ^ 32
      q0 ≤ x ∧
      q0 + (x - q0) / 2 < 2 ^ 32 ∧
      q0 + (x - q0) / 2 = (x + q0) / 2))

/-- **Universal Soundness Theorem (`magicEntry_sound`)**:
    ANY `MagicEntry` satisfying the Granlund–Montgomery validity certificate is exact
    for ALL `2^32` unsigned 32-bit inputs `x < 2^32` in BOTH 32-bit mul-shift and
    33-bit add-shift modes (exact div, zero-underflow mod, UB-free shifts, zero
    64-bit/32-bit intermediate overflow, and ARM NEON `vhaddq_u32` equivalence). -/
theorem magicEntry_sound {e : MagicEntry} (hv : e.Valid) : e.Sound := by
  rcases hv with ⟨hd2, hdlt, hmlt, hmode⟩
  have hd0 : 0 < e.d := by omega
  have hnot_le1 : ¬ e.d ≤ 1 := by omega
  have hprod64 : ∀ x, x < 2 ^ 32 → x * e.mult < 2 ^ 64 := by
    intro x hx
    have h1 : x * e.mult ≤ (2 ^ 32 - 1) * e.mult := Nat.mul_le_mul_right e.mult (by omega)
    have h2 : (2 ^ 32 - 1) * e.mult ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_left (2 ^ 32 - 1) (by omega)
    have h3 : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
    omega
  cases hadd : e.isAddShift
  · -- 32-bit mul-shift mode (`e.isAddShift = false`)
    rw [hadd] at hmode
    simp only [Bool.false_eq_true, ↓reduceIte] at hmode
    rcases hmode with ⟨hs32, hlo, hhi⟩
    refine ⟨hd2, hdlt, hmlt, fun _ => hs32, ?_, ?_⟩
    · intro h
      rw [hadd] at h
      cases h
    · intro x hx
      have hq0lt : (x * e.mult) / 2 ^ 32 < 2 ^ 32 := by
        have hle := mulhi_le_self (x := x) hmlt
        omega
      have hdiv : magicEvalDiv e x = x / e.d := by
        unfold magicEvalDiv
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_le1), hadd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact magic_div_mulhi_shift_exact hd0 hlo hhi x hx
      have hdm : e.d * (x / e.d) + x % e.d = x := Nat.div_add_mod x e.d
      have hmod : magicEvalMod e x = x % e.d := by
        unfold magicEvalMod
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_le1), hdiv]
        omega
      refine ⟨hprod64 x hx, hq0lt, hdiv, ?_, hmod, ?_⟩
      · rw [hdiv]
        omega
      · intro h
        rw [hadd] at h
        cases h
  · -- 33-bit add-shift mode (`e.isAddShift = true`)
    rw [hadd] at hmode
    simp only [↓reduceIte] at hmode
    rcases hmode with ⟨hs1, hs32, hlo, hhi⟩
    refine ⟨hd2, hdlt, hmlt, ?_, fun _ => ⟨hs1, hs32⟩, ?_⟩
    · intro h
      rw [hadd] at h
      cases h
    · intro x hx
      have hadd_ex := magic_div_addshift_exact hd0 hmlt hs1 hlo hhi x hx
      dsimp only at hadd_ex
      have hq0lt : (x * e.mult) / 2 ^ 32 < 2 ^ 32 := by
        have hle := hadd_ex.1
        omega
      have hdiv : magicEvalDiv e x = x / e.d := by
        unfold magicEvalDiv
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_le1), hadd]
        simp only [↓reduceIte]
        exact hadd_ex.2.2.2
      have hdm : e.d * (x / e.d) + x % e.d = x := Nat.div_add_mod x e.d
      have hmod : magicEvalMod e x = x % e.d := by
        unfold magicEvalMod
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_le1), hdiv]
        omega
      refine ⟨hprod64 x hx, hq0lt, hdiv, ?_, hmod, fun _ => ⟨hadd_ex.1, hadd_ex.2.1, hadd_ex.2.2.1⟩⟩
      rw [hdiv]
      omega

/-- Computable kernel verifier for `MagicEntry.Valid`. -/
def checkMagicEntry (e : MagicEntry) : Bool :=
  decide (2 ≤ e.d ∧ e.d < 2 ^ 32 ∧ e.mult < 2 ^ 32) &&
  if e.isAddShift then
    decide (1 ≤ e.shift ∧ e.shift ≤ 32 ∧
      2 ^ (32 + e.shift) ≤ (2 ^ 32 + e.mult) * e.d ∧
      ((2 ^ 32 + e.mult) * e.d - 2 ^ (32 + e.shift)) * (2 ^ 32 - 1) < 2 ^ (32 + e.shift))
  else
    decide (e.shift < 32 ∧
      2 ^ (32 + e.shift) ≤ e.mult * e.d ∧
      (e.mult * e.d - 2 ^ (32 + e.shift)) * (2 ^ 32 - 1) < 2 ^ (32 + e.shift))

theorem checkMagicEntry_sound {e : MagicEntry} (h : checkMagicEntry e = true) : e.Valid := by
  unfold checkMagicEntry at h
  simp only [Bool.and_eq_true] at h
  have hbase := of_decide_eq_true h.1
  unfold MagicEntry.Valid
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_⟩
  cases hadd : e.isAddShift
  · rw [hadd] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact of_decide_eq_true h.2
  · rw [hadd] at h
    simp only [↓reduceIte] at h ⊢
    exact of_decide_eq_true h.2

private theorem all_mem_of_list_all {α : Type} {p : α → Bool} {xs : List α}
    (h : xs.all p = true) : ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact ih h.2 x hmem

/-- Certified table of 20 real `zcrudp` / `zcvid` / `zcstream` protocol, audio, video,
    and MTU divisors covering BOTH 32-bit mul-shift and 33-bit add-shift (`d = 7, 1404`). -/
def certifiedMagicTable : List MagicEntry := [
  { d := 3,     mult := 0xAAAAAAAB, shift := 1,  isAddShift := false },
  { d := 5,     mult := 0xCCCCCCCD, shift := 2,  isAddShift := false },
  { d := 6,     mult := 0xAAAAAAAB, shift := 2,  isAddShift := false },
  { d := 7,     mult := 0x24924925, shift := 3,  isAddShift := true  },
  { d := 10,    mult := 0xCCCCCCCD, shift := 3,  isAddShift := false },
  { d := 12,    mult := 0xAAAAAAAB, shift := 3,  isAddShift := false },
  { d := 15,    mult := 0x88888889, shift := 3,  isAddShift := false },
  { d := 24,    mult := 0xAAAAAAAB, shift := 4,  isAddShift := false },
  { d := 30,    mult := 0x88888889, shift := 4,  isAddShift := false },
  { d := 48,    mult := 0xAAAAAAAB, shift := 5,  isAddShift := false },
  { d := 60,    mult := 0x88888889, shift := 5,  isAddShift := false },
  { d := 100,   mult := 0xA3D70A3E, shift := 6,  isAddShift := false },
  { d := 120,   mult := 0x88888889, shift := 6,  isAddShift := false },
  { d := 240,   mult := 0x88888889, shift := 7,  isAddShift := false },
  { d := 1000,  mult := 0x83126E98, shift := 9,  isAddShift := false },
  { d := 1200,  mult := 0xDA740DA8, shift := 10, isAddShift := false },
  { d := 1404,  mult := 0x756CAC21, shift := 11, isAddShift := true  },
  { d := 1472,  mult := 0xB21642C9, shift := 10, isAddShift := false },
  { d := 1500,  mult := 0xAEC33E20, shift := 10, isAddShift := false },
  { d := 48000, mult := 0xAEC33E20, shift := 15, isAddShift := false }
]

/-- Kernel-checked proof that EVERY entry in `certifiedMagicTable` satisfies
    the universal Granlund–Montgomery soundness theorem for ALL `x < 2^32`. -/
theorem all_magic_entries_sound :
    ∀ e, e ∈ certifiedMagicTable → e.Sound := by
  have hall : certifiedMagicTable.all checkMagicEntry = true := by decide
  intro e hmem
  exact magicEntry_sound (checkMagicEntry_sound (all_mem_of_list_all hall e hmem))

/-- Strictly increasing divisor check (guarantees zero duplicate C11 `switch` cases). -/
def strictlyIncreasingDivs : List MagicEntry → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.d < b.d) && strictlyIncreasingDivs (b :: rest)

theorem certifiedMagicTable_strictly_increasing :
    strictlyIncreasingDivs certifiedMagicTable = true := by
  decide

theorem certifiedMagicTable_length : certifiedMagicTable.length = 20 := rfl

theorem certifiedMagicTable_has_both_modes :
    certifiedMagicTable.any (fun e => !e.isAddShift) = true ∧
    certifiedMagicTable.any (fun e => e.isAddShift) = true := by
  decide

/-- Proof that `d = 7` and `d = 1404` genuinely require 33-bit add-shift at `floor(log2 d)`. -/
theorem cert_7_and_1404_require_addshift :
    let m7 := (2 ^ (32 + 2) + 7 - 1) / 7
    let m1404 := (2 ^ (32 + 10) + 1404 - 1) / 1404
    2 ^ (32 + 2) ≤ (m7 * 7 - 2 ^ (32 + 2)) * (2 ^ 32 - 1) ∧
    2 ^ (32 + 10) ≤ (m1404 * 1404 - 2 ^ (32 + 10)) * (2 ^ 32 - 1) := by
  decide

-- ============================================================================
-- SECTION 3: `StrideEntry`, Universal `strideEntry_conflict_free_sound`,
--            & Certified Conflict-Free Odd-Cache-Line SoA Stride Table
-- ============================================================================

/-- Certified conflict-free odd-cache-line SoA stride entry. -/
structure StrideEntry where
  nElems : Nat
  elemBytes : Nat
  lineBytes : Nat
  strideBytes : Nat
  strideElems : Nat
  deriving Repr, DecidableEq

/-- Set-associative cache set index: `(addr / lineBytes) % numSets`. -/
def cacheSet (lineBytes numSets addr : Nat) : Nat :=
  (addr / lineBytes) % numSets

/-- Uniform-field SoA byte address for stream/field `f` at element index `i`. -/
def soaAddr (base strideBytes elemBytes f i : Nat) : Nat :=
  base + f * strideBytes + i * elemBytes

private theorem cacheSet_add_lines {L S addr k : Nat} (hL : 0 < L) :
    cacheSet L S (addr + k * L) = (addr / L + k) % S := by
  unfold cacheSet
  rw [Nat.add_mul_div_right addr k hL]

private theorem dvd_sub_of_add_mod_eq {b x y M : Nat}
    (hle : x ≤ y) (hmod : (b + x) % M = (b + y) % M) : M ∣ y - x := by
  cases M with
  | zero =>
    simp only [Nat.mod_zero] at hmod
    exact ⟨0, by omega⟩
  | succ m =>
    have hM : 0 < m + 1 := Nat.succ_pos m
    have hx : b + x = (m + 1) * ((b + x) / (m + 1)) + (b + x) % (m + 1) :=
      (Nat.div_add_mod (b + x) (m + 1)).symm
    have hy : b + y = (m + 1) * ((b + y) / (m + 1)) + (b + y) % (m + 1) :=
      (Nat.div_add_mod (b + y) (m + 1)).symm
    have hqle : (b + x) / (m + 1) ≤ (b + y) / (m + 1) :=
      Nat.div_le_div_right (by omega)
    refine ⟨(b + y) / (m + 1) - (b + x) / (m + 1), ?_⟩
    have hdist : (m + 1) * ((b + y) / (m + 1) - (b + x) / (m + 1)) =
        (m + 1) * ((b + y) / (m + 1)) - (m + 1) * ((b + x) / (m + 1)) :=
      Nat.mul_sub_left_distrib (m + 1) ((b + y) / (m + 1)) ((b + x) / (m + 1))
    have hmul_le : (m + 1) * ((b + x) / (m + 1)) ≤ (m + 1) * ((b + y) / (m + 1)) :=
      Nat.mul_le_mul_left (m + 1) hqle
    have _ := hM
    omega

/-- Elementary odd-coprime cancellation: `q % 2 = 1 → 2^s ∣ a * q → 2^s ∣ a`. -/
theorem odd_dvd_pow2_mul (s q : Nat) (hq : q % 2 = 1) :
    ∀ a, 2 ^ s ∣ a * q → 2 ^ s ∣ a := by
  induction s with
  | zero =>
    intro a _
    exact ⟨a, by simp⟩
  | succ s ih =>
    intro a hdvd
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hdvd ⊢
    rcases hdvd with ⟨k, hk⟩
    have ha_even : a % 2 = 0 := by
      have hmul_mod : (a * q) % 2 = 0 := by
        have hre : a * q = 2 * (2 ^ s * k) := by
          rw [hk, Nat.mul_assoc]
        rw [hre]
        exact Nat.mul_mod_right 2 (2 ^ s * k)
      rw [Nat.mul_mod, hq, Nat.mul_one, Nat.mod_mod] at hmul_mod
      exact hmul_mod
    have ha2 : a = 2 * (a / 2) := by omega
    have hdvd_half : 2 ^ s ∣ (a / 2) * q := by
      refine ⟨k, ?_⟩
      have h1 : 2 * ((a / 2) * q) = 2 * (2 ^ s * k) := by
        calc
          2 * ((a / 2) * q) = (2 * (a / 2)) * q := (Nat.mul_assoc 2 (a / 2) q).symm
          _ = a * q := by rw [← ha2]
          _ = (2 * 2 ^ s) * k := hk
          _ = 2 * (2 ^ s * k) := Nat.mul_assoc 2 (2 ^ s) k
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h1
    rcases ih (a / 2) hdvd_half with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc
      a = 2 * (a / 2) := ha2
      _ = 2 * (2 ^ s * m) := by rw [hm]
      _ = (2 * 2 ^ s) * m := (Nat.mul_assoc 2 (2 ^ s) m).symm

/-- Universal odd-cache-line injectivity: for ANY base address, cache-line size `L > 0`,
    odd line count `q`, and power-of-two cache set count `2^k`, distinct streams
    `f1, f2 < 2^k` at any element index `i` NEVER collide in the same cache set! -/
theorem odd_cacheline_stride_element_injective {base L q k elemBytes i f1 f2 : Nat}
    (hL : 0 < L) (hq : q % 2 = 1)
    (hf1 : f1 < 2 ^ k) (hf2 : f2 < 2 ^ k)
    (hset : cacheSet L (2 ^ k) (soaAddr base (q * L) elemBytes f1 i) =
            cacheSet L (2 ^ k) (soaAddr base (q * L) elemBytes f2 i)) :
    f1 = f2 := by
  unfold soaAddr at hset
  have h1 : base + f1 * (q * L) + i * elemBytes = (base + i * elemBytes) + (f1 * q) * L := by
    rw [Nat.mul_assoc]
    omega
  have h2 : base + f2 * (q * L) + i * elemBytes = (base + i * elemBytes) + (f2 * q) * L := by
    rw [Nat.mul_assoc]
    omega
  rw [h1, h2, cacheSet_add_lines hL, cacheSet_add_lines hL] at hset
  by_cases hle : f1 ≤ f2
  · have hmul_le : f1 * q ≤ f2 * q := Nat.mul_le_mul_right q hle
    have hdvd : 2 ^ k ∣ f2 * q - f1 * q := dvd_sub_of_add_mod_eq hmul_le hset
    rw [← Nat.sub_mul] at hdvd
    have hsub : 2 ^ k ∣ f2 - f1 := odd_dvd_pow2_mul k q hq (f2 - f1) hdvd
    rcases hsub with ⟨m, hm⟩
    cases m with
    | zero => omega
    | succ m' =>
      have hge : 2 ^ k ≤ 2 ^ k * (m' + 1) := by
        have hstep : 2 ^ k * 1 ≤ 2 ^ k * (m' + 1) := Nat.mul_le_mul_left (2 ^ k) (by omega)
        omega
      omega
  · have hle2 : f2 ≤ f1 := by omega
    have hmul_le : f2 * q ≤ f1 * q := Nat.mul_le_mul_right q hle2
    have hdvd : 2 ^ k ∣ f1 * q - f2 * q := dvd_sub_of_add_mod_eq hmul_le hset.symm
    rw [← Nat.sub_mul] at hdvd
    have hsub : 2 ^ k ∣ f1 - f2 := odd_dvd_pow2_mul k q hq (f1 - f2) hdvd
    rcases hsub with ⟨m, hm⟩
    cases m with
    | zero => omega
    | succ m' =>
      have hge : 2 ^ k ≤ 2 ^ k * (m' + 1) := by
        have hstep : 2 ^ k * 1 ≤ 2 ^ k * (m' + 1) := Nat.mul_le_mul_left (2 ^ k) (by omega)
        omega
      omega

private theorem mul_add_unique {q1 q2 d r1 r2 : Nat}
    (hr1 : r1 < d) (hr2 : r2 < d)
    (heq : q1 * d + r1 = q2 * d + r2) :
    q1 = q2 ∧ r1 = r2 := by
  by_cases hlt : q1 < q2
  · have hstep : (q1 + 1) * d ≤ q2 * d := Nat.mul_le_mul_right d hlt
    have hexp : (q1 + 1) * d = q1 * d + d := Nat.succ_mul q1 d
    omega
  · by_cases hgt : q2 < q1
    · have hstep : (q2 + 1) * d ≤ q1 * d := Nat.mul_le_mul_right d hgt
      have hexp : (q2 + 1) * d = q2 * d + d := Nat.succ_mul q2 d
      omega
    · have hq : q1 = q2 := by omega
      subst hq
      exact ⟨rfl, by omega⟩

/-- Strict byte-level field disjointness for SoA arrays (`restrict` soundness). -/
theorem soa_fields_byte_disjoint {base strideBytes elemBytes nElems f1 f2 i1 i2 b1 b2 : Nat}
    (hfit : nElems * elemBytes ≤ strideBytes)
    (hi1 : i1 < nElems) (hi2 : i2 < nElems)
    (hb1 : b1 < elemBytes) (hb2 : b2 < elemBytes)
    (hne : f1 ≠ f2) :
    soaAddr base strideBytes elemBytes f1 i1 + b1 ≠
    soaAddr base strideBytes elemBytes f2 i2 + b2 := by
  intro heq
  unfold soaAddr at heq
  have h1 : i1 * elemBytes + b1 < strideBytes := by
    have hstep : (i1 + 1) * elemBytes ≤ nElems * elemBytes := Nat.mul_le_mul_right elemBytes hi1
    have hexp : (i1 + 1) * elemBytes = i1 * elemBytes + elemBytes := Nat.succ_mul i1 elemBytes
    omega
  have h2 : i2 * elemBytes + b2 < strideBytes := by
    have hstep : (i2 + 1) * elemBytes ≤ nElems * elemBytes := Nat.mul_le_mul_right elemBytes hi2
    have hexp : (i2 + 1) * elemBytes = i2 * elemBytes + elemBytes := Nat.succ_mul i2 elemBytes
    omega
  have hre : f1 * strideBytes + (i1 * elemBytes + b1) =
             f2 * strideBytes + (i2 * elemBytes + b2) := by omega
  have ⟨hf, _⟩ := mul_add_unique h1 h2 hre
  exact hne hf

/-- Propositional validity certificate for a `StrideEntry`. -/
def StrideEntry.Valid (s : StrideEntry) : Prop :=
  0 < s.nElems ∧
  0 < s.elemBytes ∧
  0 < s.lineBytes ∧
  s.strideBytes < 2 ^ 32 ∧
  s.nElems * s.elemBytes ≤ s.strideBytes ∧
  s.strideBytes % s.lineBytes = 0 ∧
  (s.strideBytes / s.lineBytes) % 2 = 1 ∧
  s.strideElems * s.elemBytes = s.strideBytes ∧
  s.strideBytes < s.nElems * s.elemBytes + 2 * s.lineBytes

/-- End-to-end conflict-free SoA soundness specification for a `StrideEntry`. -/
def StrideEntry.Sound (s : StrideEntry) : Prop :=
  s.strideBytes < 2 ^ 32 ∧
  s.nElems * s.elemBytes ≤ s.strideBytes ∧
  s.strideBytes % s.lineBytes = 0 ∧
  (s.strideBytes / s.lineBytes) % 2 = 1 ∧
  s.strideElems * s.elemBytes = s.strideBytes ∧
  s.nElems ≤ s.strideElems ∧
  s.strideBytes < s.nElems * s.elemBytes + 2 * s.lineBytes ∧
  (∀ base k i f1 f2, f1 < 2 ^ k → f2 < 2 ^ k →
    cacheSet s.lineBytes (2 ^ k) (soaAddr base s.strideBytes s.elemBytes f1 i) =
    cacheSet s.lineBytes (2 ^ k) (soaAddr base s.strideBytes s.elemBytes f2 i) →
    f1 = f2) ∧
  (∀ base f1 f2 i1 i2 b1 b2,
    i1 < s.nElems → i2 < s.nElems →
    b1 < s.elemBytes → b2 < s.elemBytes →
    f1 ≠ f2 →
    soaAddr base s.strideBytes s.elemBytes f1 i1 + b1 ≠
    soaAddr base s.strideBytes s.elemBytes f2 i2 + b2)

/-- **Universal Conflict-Free SoA Stride Soundness Theorem (`strideEntry_conflict_free_sound`)**:
    Proves `strideBytes < 2^32`, `strideBytes ≥ nElems * elemBytes`, `strideBytes % lineBytes = 0`,
    `(strideBytes / lineBytes) % 2 = 1`, exact element stride, minimal `< 2*L` padding,
    zero set-associative collisions across ALL `2^k` cache sets, and byte-level field
    disjointness. -/
theorem strideEntry_conflict_free_sound {s : StrideEntry} (hv : s.Valid) : s.Sound := by
  rcases hv with ⟨_hn, he, hL, hsb32, hge, halign, hodd, helems, hover⟩
  have hmul : s.strideBytes = (s.strideBytes / s.lineBytes) * s.lineBytes := by
    have hdm := Nat.div_add_mod s.strideBytes s.lineBytes
    have hcomm : (s.strideBytes / s.lineBytes) * s.lineBytes =
        s.lineBytes * (s.strideBytes / s.lineBytes) := Nat.mul_comm _ _
    omega
  have hnle : s.nElems ≤ s.strideElems := by
    have h1 : s.nElems * s.elemBytes ≤ s.strideElems * s.elemBytes := by
      rw [helems]
      exact hge
    exact le_of_mul_le_mul_right he h1
  refine ⟨hsb32, hge, halign, hodd, helems, hnle, hover, ?_, ?_⟩
  · intro base k i f1 f2 hf1 hf2 hset
    rw [hmul] at hset
    exact odd_cacheline_stride_element_injective hL hodd hf1 hf2 hset
  · intro base f1 f2 i1 i2 b1 b2 hi1 hi2 hb1 hb2 hne
    exact soa_fields_byte_disjoint hge hi1 hi2 hb1 hb2 hne

/-- Computable kernel verifier for `StrideEntry.Valid`. -/
def checkStrideEntry (s : StrideEntry) : Bool :=
  decide (0 < s.nElems ∧
    0 < s.elemBytes ∧
    0 < s.lineBytes ∧
    s.strideBytes < 2 ^ 32 ∧
    s.nElems * s.elemBytes ≤ s.strideBytes ∧
    s.strideBytes % s.lineBytes = 0 ∧
    (s.strideBytes / s.lineBytes) % 2 = 1 ∧
    s.strideElems * s.elemBytes = s.strideBytes ∧
    s.strideBytes < s.nElems * s.elemBytes + 2 * s.lineBytes)

theorem checkStrideEntry_sound {s : StrideEntry} (h : checkStrideEntry s = true) : s.Valid := by
  unfold checkStrideEntry at h
  unfold StrideEntry.Valid
  exact of_decide_eq_true h

/-- Minimal odd-cache-line conflict-free byte stride formula. -/
def conflictFreeStride (rawBytes lineBytes : Nat) : Nat :=
  let lines := (rawBytes + lineBytes - 1) / lineBytes
  (if lines % 2 = 0 then lines + 1 else lines) * lineBytes

/-- Constructive `StrideEntry` builder from `(nElems, elemBytes, lineBytes)`. -/
def mkStrideEntry (nElems elemBytes lineBytes : Nat) : StrideEntry :=
  let sb := conflictFreeStride (nElems * elemBytes) lineBytes
  { nElems := nElems
    elemBytes := elemBytes
    lineBytes := lineBytes
    strideBytes := sb
    strideElems := sb / elemBytes }

/-- Certified table of 6 conflict-free SoA stride profiles (64B and 128B cache lines). -/
def certifiedStrideTable : List StrideEntry := [
  mkStrideEntry 1024 4 64,
  mkStrideEntry 1024 4 128,
  mkStrideEntry 4096 4 64,
  mkStrideEntry 4096 4 128,
  mkStrideEntry 8192 4 128,
  mkStrideEntry 4096 8 128
]

/-- Kernel-checked proof that EVERY entry in `certifiedStrideTable` satisfies
    `strideEntry_conflict_free_sound` (capacity, alignment, odd cache lines,
    zero set-associative conflicts across all `2^k` sets, field disjointness). -/
theorem all_stride_entries_sound :
    ∀ s, s ∈ certifiedStrideTable → s.Sound := by
  have hall : certifiedStrideTable.all checkStrideEntry = true := by decide
  intro s hmem
  exact strideEntry_conflict_free_sound (checkStrideEntry_sound (all_mem_of_list_all hall s hmem))

theorem certifiedStrideTable_length : certifiedStrideTable.length = 6 := rfl

/-- Pairwise distinctness check on `(nElems, elemBytes, lineBytes)` lookup keys. -/
def distinctStrideKeys : List StrideEntry → Bool
  | [] => true
  | s :: rest =>
    rest.all (fun t => !(s.nElems == t.nElems && s.elemBytes == t.elemBytes && s.lineBytes == t.lineBytes)) &&
    distinctStrideKeys rest

theorem certifiedStrideTable_distinct_keys :
    distinctStrideKeys certifiedStrideTable = true := by
  decide

theorem witness_stride_4096_f32_l128 :
    (mkStrideEntry 4096 4 128).strideBytes = 16512 ∧
    (mkStrideEntry 4096 4 128).strideElems = 4128 := by
  decide

-- ============================================================================
-- SECTION 4: Deterministic Pure-Lean C11 Header Generator
-- ============================================================================

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | _  => 'F'

private def hexU32 (n : Nat) : String :=
  let d7 := hexDigit (n / 268435456)
  let d6 := hexDigit (n / 16777216)
  let d5 := hexDigit (n / 1048576)
  let d4 := hexDigit (n / 65536)
  let d3 := hexDigit (n / 4096)
  let d2 := hexDigit (n / 256)
  let d1 := hexDigit (n / 16)
  let d0 := hexDigit n
  "0x" ++ String.ofList [d7, d6, d5, d4, d3, d2, d1, d0] ++ "u"

private def joinLines (lines : List String) : String :=
  String.intercalate "\n" lines ++ "\n"

private def strideElemTag (elemBytes : Nat) : String :=
  if elemBytes == 4 then "F32"
  else if elemBytes == 8 then "F64"
  else s!"B{elemBytes}"

private def strideMacroName (s : StrideEntry) : String :=
  s!"ZC_SOA_STRIDE_GEN_{s.nElems}_{strideElemTag s.elemBytes}_L{s.lineBytes}"

private def emitMagicEntryBlock (e : MagicEntry) : List String :=
  let p := s!"ZC_MAGIC_GEN_D{e.d}"
  let modeVal := if e.isAddShift then "1u" else "0u"
  let modeComment := if e.isAddShift then "33-bit add-shift" else "32-bit mul-shift"
  let hexM := hexU32 e.mult
  let assertLines :=
    if e.isAddShift then
      if e.shift < 32 then
        [ s!"ZC_MAGIC_STATIC_ASSERT({p}_DIV >= 2u && {p}_DIV < 0x80000000u && {p}_SHIFT >= 1u && {p}_SHIFT < 32u && {p}_IS_ADD_SHIFT == 1u,",
          s!"                       \"{p}: valid divisor, mode flag, and UB-safe 33-bit add-shift\");",
          s!"ZC_MAGIC_STATIC_ASSERT((((uint64_t)1u << 32u) + (uint64_t){p}_MULT) * (uint64_t){p}_DIV >=",
          s!"                           ((uint64_t)1u << (32u + {p}_SHIFT)),",
          s!"                       \"{p}: GM lower bound (2^32 + m_lo) * d >= 2^(32 + s)\");",
          s!"ZC_MAGIC_STATIC_ASSERT(((((uint64_t)1u << 32u) + (uint64_t){p}_MULT) * (uint64_t){p}_DIV -",
          s!"                            ((uint64_t)1u << (32u + {p}_SHIFT))) <=",
          s!"                           ((((uint64_t)1u << (32u + {p}_SHIFT)) - (uint64_t)1u) / (uint64_t)0xFFFFFFFFu),",
          s!"                       \"{p}: GM overflow-proof sharp upper bound err <= (2^(32 + s) - 1) / (2^32 - 1)\");" ]
      else
        [ s!"ZC_MAGIC_STATIC_ASSERT({p}_DIV >= 0x80000000u && {p}_SHIFT == 32u && {p}_IS_ADD_SHIFT == 1u,",
          s!"                       \"{p}: valid divisor, mode flag, and UB-safe 33-bit add-shift (s = 32)\");",
          s!"ZC_MAGIC_STATIC_ASSERT((uint64_t){p}_MULT * (uint64_t){p}_DIV >=",
          s!"                           ((((uint64_t)1u << 32u) - (uint64_t){p}_DIV) << 32u),",
          s!"                       \"{p}: GM lower bound (2^32 + m_lo) * d >= 2^64\");",
          s!"ZC_MAGIC_STATIC_ASSERT(((uint64_t){p}_MULT * (uint64_t){p}_DIV -",
          s!"                            ((((uint64_t)1u << 32u) - (uint64_t){p}_DIV) << 32u)) <=",
          s!"                           (((uint64_t)1u << 32u) + (uint64_t)1u),",
          s!"                       \"{p}: GM overflow-proof sharp upper bound err <= (2^64 - 1) / (2^32 - 1)\");" ]
    else
      [ s!"ZC_MAGIC_STATIC_ASSERT({p}_DIV >= 2u && {p}_SHIFT < 32u && {p}_IS_ADD_SHIFT == 0u,",
        s!"                       \"{p}: valid divisor, mode flag, and UB-safe 32-bit mul-shift\");",
        s!"ZC_MAGIC_STATIC_ASSERT((uint64_t){p}_MULT * (uint64_t){p}_DIV >=",
        s!"                           ((uint64_t)1u << (32u + {p}_SHIFT)),",
        s!"                       \"{p}: GM lower bound M * d >= 2^(32 + s)\");",
        s!"ZC_MAGIC_STATIC_ASSERT(((uint64_t){p}_MULT * (uint64_t){p}_DIV -",
        s!"                            ((uint64_t)1u << (32u + {p}_SHIFT))) <=",
        s!"                           ((((uint64_t)1u << (32u + {p}_SHIFT)) - (uint64_t)1u) / (uint64_t)0xFFFFFFFFu),",
        s!"                       \"{p}: GM overflow-proof sharp upper bound err <= (2^(32 + s) - 1) / (2^32 - 1)\");" ]
  [ s!"/* Divisor d = {e.d} ({modeComment}, mult = {hexM}, shift = {e.shift}) */",
    s!"#define {p}_DIV          {e.d}u",
    s!"#define {p}_MULT         {hexM}",
    s!"#define {p}_SHIFT        {e.shift}u",
    s!"#define {p}_IS_ADD_SHIFT {modeVal}" ]
  ++ assertLines
  ++ [ s!"static const ZcMagicGenEntry {p} = \{",
       s!"    {p}_DIV, {p}_MULT, {p}_SHIFT, {p}_IS_ADD_SHIFT",
       "};",
       "" ]

private def emitMagicLookupCases (es : List MagicEntry) : List String :=
  es.map (fun e => s!"        case {e.d}u: return &ZC_MAGIC_GEN_D{e.d};")

private def emitMagicAtCases (es : List MagicEntry) : List String :=
  let rec go (idx : Nat) : List MagicEntry → List String
    | [] => []
    | e :: rest =>
      s!"        case {idx}u: return &ZC_MAGIC_GEN_D{e.d};" :: go (idx + 1) rest
  go 0 es

private def emitStrideEntryBlock (s : StrideEntry) : List String :=
  let m := strideMacroName s
  let lines := s.strideBytes / s.lineBytes
  [ s!"/* SoA profile: N = {s.nElems}, elem = {s.elemBytes}B, line = {s.lineBytes}B -> {s.strideBytes}B ({lines} odd lines, {s.strideElems} elems) */",
    s!"#define {m}       {s.strideBytes}u",
    s!"#define {m}_ELEMS {s.strideElems}u",
    s!"#define {m}_LINES {lines}u",
    s!"ZC_MAGIC_STATIC_ASSERT((uint64_t){m} >= (uint64_t){s.nElems}u * (uint64_t){s.elemBytes}u,",
    s!"                       \"{m}: stride_bytes >= n_elems * elem_bytes\");",
    s!"ZC_MAGIC_STATIC_ASSERT(({m} % {s.lineBytes}u) == 0u,",
    s!"                       \"{m}: stride_bytes aligned to cache line\");",
    s!"ZC_MAGIC_STATIC_ASSERT((({m} / {s.lineBytes}u) % 2u) == 1u,",
    s!"                       \"{m}: odd cache-line count (coprime to all 2^k cache sets)\");",
    s!"ZC_MAGIC_STATIC_ASSERT((uint64_t){m} < (uint64_t){s.nElems}u * (uint64_t){s.elemBytes}u + (uint64_t)2u * (uint64_t){s.lineBytes}u,",
    s!"                       \"{m}: minimal < 2*L padding overhead\");",
    s!"ZC_MAGIC_STATIC_ASSERT((uint64_t){m}_ELEMS * (uint64_t){s.elemBytes}u == (uint64_t){m},",
    s!"                       \"{m}: exact element stride\");",
    s!"ZC_MAGIC_STATIC_ASSERT((uint64_t){m}_LINES * (uint64_t){s.lineBytes}u == (uint64_t){m},",
    s!"                       \"{m}: exact cache-line count\");",
    s!"static const ZcSoaStrideGenEntry {m}_ENTRY = \{",
    s!"    {s.nElems}u, {s.elemBytes}u, {s.lineBytes}u, {m}, {m}_ELEMS",
    "};",
    "" ]

private def emitStrideLookupIfs (ss : List StrideEntry) : List String :=
  ss.map (fun s =>
    let m := strideMacroName s
    s!"    if (n_elems == {s.nElems}u && elem_bytes == {s.elemBytes}u && line_bytes == {s.lineBytes}u) \{ return &{m}_ENTRY; }")

private def emitStrideAtCases (ss : List StrideEntry) : List String :=
  let rec go (idx : Nat) : List StrideEntry → List String
    | [] => []
    | s :: rest =>
      let m := strideMacroName s
      s!"        case {idx}u: return &{m}_ENTRY;" :: go (idx + 1) rest
  go 0 ss

/-- Deterministic pure-Lean C11 header emitter for certified Granlund–Montgomery
    magic divisors and odd-cache-line conflict-avoiding SoA stride constants. -/
def emitMagicDivGenHeader : String :=
  let magicBlocks := (certifiedMagicTable.map emitMagicEntryBlock).flatten
  let strideBlocks := (certifiedStrideTable.map emitStrideEntryBlock).flatten
  joinLines (
    [ "/*",
      " * AUTO-GENERATED BY LEAN 4.36.0 — DO NOT EDIT MANUALLY",
      " * Generator: lean4/ZcvidMagicDivGen.lean (pure Lean 4.36.0 Core, zero Mathlib,",
      " *            zero native_decide, zero sorryAx, standard kernel axioms only)",
      " *",
      " * Exact reproducibility commands:",
      " *   lean --run lean4/ZcvidMagicDivGen.lean --out csrc/zcvid_magic_div_gen.h",
      " *   lean --run lean4/ZcvidMagicDivGen.lean --check csrc/zcvid_magic_div_gen.h",
      " *   lean --run lean4/ZcvidMagicDivGen.lean > csrc/zcvid_magic_div_gen.h",
      " *",
      " * Machine-checked kernel theorems (proved in ZcvidMagicDivGen):",
      " *   (1) magicEntry_sound: universal exact u32 div & mod for all x < 2^32",
      " *       in both 32-bit mul-shift and 33-bit overflow-safe add-shift modes",
      " *   (2) all_magic_entries_sound: every emitted divisor entry is kernel-verified",
      " *   (3) strideEntry_conflict_free_sound: capacity, L-alignment, odd cache-line",
      " *       count, zero set-associative collisions for all 2^k sets, field disjointness",
      " *   (4) all_stride_entries_sound: every emitted SoA stride entry is kernel-verified",
      " *",
      " * Pure ISO C11, header-only, zero dynamic heap allocation, strict-aliasing safe.",
      " */",
      "",
      "#ifndef ZCVID_MAGIC_DIV_GEN_H",
      "#define ZCVID_MAGIC_DIV_GEN_H",
      "",
      "#include <stddef.h>",
      "#include <stdint.h>",
      "",
      "#ifdef __cplusplus",
      "#define ZC_MAGIC_STATIC_ASSERT(cond, msg) static_assert(cond, msg)",
      "extern \"C\" {",
      "#else",
      "#define ZC_MAGIC_STATIC_ASSERT(cond, msg) _Static_assert(cond, msg)",
      "#endif",
      "",
      "/* =========================================================================",
      " * 1. Certified Granlund-Montgomery 32-Bit Unsigned Magic Divisors",
      " * ========================================================================= */",
      "",
      "typedef struct {",
      "    uint32_t d;",
      "    uint32_t mult;",
      "    uint32_t shift;",
      "    uint32_t is_add_shift; /* 0 = 32-bit mul-shift, 1 = 33-bit add-shift */",
      "} ZcMagicGenEntry;",
      "",
      s!"#define ZC_MAGIC_GEN_COUNT {certifiedMagicTable.length}u",
      "" ]
    ++ magicBlocks
    ++ [ "/* O(1) certified magic-divisor lookup (returns NULL if d is not in table). */",
         "static inline const ZcMagicGenEntry *zc_magic_gen_lookup(uint32_t d) {",
         "    switch (d) {" ]
    ++ emitMagicLookupCases certifiedMagicTable
    ++ [ "        default: return NULL;",
         "    }",
         "}",
         "",
         "/* Indexed accessor over all ZC_MAGIC_GEN_COUNT certified magic entries. */",
         "static inline const ZcMagicGenEntry *zc_magic_gen_at(size_t idx) {",
         "    switch (idx) {" ]
    ++ emitMagicAtCases certifiedMagicTable
    ++ [ "        default: return NULL;",
         "    }",
         "}",
         "",
         "/* Exact unsigned 32-bit division certified by ZcvidMagicDivGen.magicEntry_sound. */",
         "static inline uint32_t zc_magic_gen_div_u32(uint32_t x, ZcMagicGenEntry m) {",
         "    if (m.d == 0u) {",
         "        return 0u;",
         "    }",
         "    if (m.d == 1u) {",
         "        return x;",
         "    }",
         "    uint32_t q0 = (uint32_t)(((uint64_t)x * (uint64_t)m.mult) >> 32u);",
         "    if (m.is_add_shift != 0u) {",
         "        uint32_t t = q0 + ((x - q0) >> 1u);",
         "        uint32_t post = (m.shift > 0u) ? (m.shift - 1u) : 0u;",
         "        return (post >= 32u) ? 0u : (t >> post);",
         "    }",
         "    return (m.shift >= 32u) ? 0u : (q0 >> m.shift);",
         "}",
         "",
         "/* Exact unsigned 32-bit modulo certified by ZcvidMagicDivGen.magicEntry_sound. */",
         "static inline uint32_t zc_magic_gen_mod_u32(uint32_t x, ZcMagicGenEntry m) {",
         "    if (m.d <= 1u) {",
         "        return 0u;",
         "    }",
         "    uint32_t q = zc_magic_gen_div_u32(x, m);",
         "    return x - q * m.d;",
         "}",
         "",
         "/* Combined exact unsigned 32-bit quotient and remainder. */",
         "static inline uint32_t zc_magic_gen_divmod_u32(uint32_t x, ZcMagicGenEntry m, uint32_t *out_rem) {",
         "    if (m.d == 0u) {",
         "        if (out_rem != NULL) {",
         "            *out_rem = 0u;",
         "        }",
         "        return 0u;",
         "    }",
         "    if (m.d == 1u) {",
         "        if (out_rem != NULL) {",
         "            *out_rem = 0u;",
         "        }",
         "        return x;",
         "    }",
         "    uint32_t q = zc_magic_gen_div_u32(x, m);",
         "    if (out_rem != NULL) {",
         "        *out_rem = x - q * m.d;",
         "    }",
         "    return q;",
         "}",
         "",
         "/* =========================================================================",
         " * 2. Certified Odd-Cache-Line Conflict-Avoiding SoA Stride Constants",
         " * ========================================================================= */",
         "",
         "typedef struct {",
         "    uint32_t n_elems;",
         "    uint32_t elem_bytes;",
         "    uint32_t line_bytes;",
         "    uint32_t stride_bytes;",
         "    uint32_t stride_elems;",
         "} ZcSoaStrideGenEntry;",
         "",
         s!"#define ZC_SOA_STRIDE_GEN_COUNT {certifiedStrideTable.length}u",
         "" ]
    ++ strideBlocks
    ++ [ "/* Lookup a certified SoA stride entry by (n_elems, elem_bytes, line_bytes). */",
         "static inline const ZcSoaStrideGenEntry *zc_soa_stride_gen_lookup(",
         "    uint32_t n_elems, uint32_t elem_bytes, uint32_t line_bytes) {" ]
    ++ emitStrideLookupIfs certifiedStrideTable
    ++ [ "    return NULL;",
         "}",
         "",
         "/* Indexed accessor over all ZC_SOA_STRIDE_GEN_COUNT certified SoA stride entries. */",
         "static inline const ZcSoaStrideGenEntry *zc_soa_stride_gen_at(size_t idx) {",
         "    switch (idx) {" ]
    ++ emitStrideAtCases certifiedStrideTable
    ++ [ "        default: return NULL;",
         "    }",
         "}",
         "",
         "/* Exact mirror of Lean ZcvidMagicDivGen.cacheSet. */",
         "static inline size_t zc_soa_stride_gen_cache_set(size_t addr, size_t line_bytes, size_t num_sets) {",
         "    if (line_bytes == 0u || num_sets == 0u) {",
         "        return 0u;",
         "    }",
         "    return (addr / line_bytes) % num_sets;",
         "}",
         "",
         "#ifdef __cplusplus",
         "}",
         "#endif",
         "",
         "#endif /* ZCVID_MAGIC_DIV_GEN_H */" ]
  )


-- ============================================================================
-- SECTION 5: Complete `#print axioms` Audit (All Public Theorems)
-- ============================================================================

#print axioms pow2_pos
#print axioms div_eq_of_bounds
#print axioms div_pow2_split
#print axioms mul_pow2_add_div
#print axioms gm_upper_bound_div_iff
#print axioms div_pow2_eq_zero_of_ge32
#print axioms lt_of_mul_lt_mul_right
#print axioms le_of_mul_le_mul_right
#print axioms magic_div_exact_general
#print axioms magic_div_exact
#print axioms magic_div_mulhi_shift_exact
#print axioms mulhi_le_self
#print axioms addshift_halving_add_eq
#print axioms addshift_no_overflow
#print axioms addshift_eq_full_div
#print axioms magic_div_addshift_exact
#print axioms magicEntry_sound
#print axioms checkMagicEntry_sound
#print axioms all_magic_entries_sound
#print axioms certifiedMagicTable_strictly_increasing
#print axioms certifiedMagicTable_length
#print axioms certifiedMagicTable_has_both_modes
#print axioms cert_7_and_1404_require_addshift
#print axioms odd_dvd_pow2_mul
#print axioms odd_cacheline_stride_element_injective
#print axioms soa_fields_byte_disjoint
#print axioms strideEntry_conflict_free_sound
#print axioms checkStrideEntry_sound
#print axioms all_stride_entries_sound
#print axioms certifiedStrideTable_length
#print axioms certifiedStrideTable_distinct_keys
#print axioms witness_stride_4096_f32_l128

end ZcvidMagicDivGen

private def normalizeLF (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c != '\r'))

def main (args : List String) : IO UInt32 := do
  let generated := normalizeLF ZcvidMagicDivGen.emitMagicDivGenHeader
  match args with
  | ["--out", path] =>
      IO.FS.writeFile path generated
      return 0
  | ["--check", path] =>
      let existing ← IO.FS.readFile path
      if existing == generated then
        return 0
      else
        IO.eprintln s!"Mismatch between emitted header and {path}"
        return 1
  | [] =>
      IO.print generated
      return 0
  | _ =>
      IO.eprintln "Usage: lean --run lean4/ZcvidMagicDivGen.lean [--out <path> | --check <path>]"
      return 2
