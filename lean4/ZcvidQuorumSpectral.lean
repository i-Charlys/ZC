/-!
# ZcvidQuorumSpectral.lean — Formal Verification of ZC Quorums, U_8 Codebook & Spectral Certificates
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies the three systems primitives in `csrc/zcvid_quorum_spectral.h`:

1. **`quorum_and_comm_assoc`**:
   Bitwise quorum overlap is symmetric (`(a &&& b) ≠ 0 ↔ (b &&& a) ≠ 0`) and associative.
2. **`quorum11_all_nonzero_and_10bit`**:
   The 121 punctured masks `H11_punc` match `H11_full.map (· >>> 1)`, are strictly increasing
   (all 121 distinct), and lie strictly inside `1..1023`.
3. **`quorum11_all_pairs_intersect`**:
   All `121 * 121 = 14,641` pairs `(a, b) ∈ H11_punc × H11_punc` satisfy `(a &&& b) ≠ 0`
   (zero split-brain in 1 CPU `AND` instruction).
4. **`u8_distinct_sperner_sf3`**:
   All 27 8-bit signatures of `U_8` are distinct (`< 256`), Sperner (no mask is a subset
   of another), and 3-sunflower-free.
5. **`collatz_wielandt_strict_contraction_step`** & **`collatz_wielandt_strict_contraction_iter`**:
   Exact integer Collatz–Wielandt strict contraction theorem: from the exact verifier condition
   `∀ i, (M v)_i < D * v_i` with `0 < v_i ≤ V`, proves exponential contraction
   `V^k * (M^k v)_i ≤ (D * V - 1)^k * v_i` and `(M^k v)_i < D^k * v_i` for every `k ≥ 1`.
6. **`collatz_wielandt_lower_bound_iter`**:
   From `∀ i, R * v_i ≤ (M v)_i`, proves `∀ k i, R^k * v_i ≤ (M^k v)_i`.
7. **`c49a_block62_collatz_wielandt_cert`**:
   Instantiates `collatz_wielandt_lower_bound_iter` on the exact C49a Block62 transfer matrix
   (`N00 = 168365940900`, `N01 = N10 = 275947560000`, `N11 = 440987625000`,
   `R_lb = 548431130518`, `v = [617893916, 1000000000]`).
-/

namespace ZcvidQuorumSpectral

/-! ## Section 1: Exact Verified Constants (`H11_full`, `H11_punc`, `U8`) -/

/-- The 121 full 11-bit `H_11` masks (strictly sorted). -/
def H11_full : List Nat :=
  [ 127,  223,  233,  254,  285,  375,  379,  431,  443,  446,  463,
    466,  487,  501,  508,  570,  583,  637,  671,  687,  701,  731,
    750,  755,  757,  758,  815,  823,  859,  862,  875,  877,  886,
    892,  919,  926,  932,  947,  953,  973,  974,  981,  985,  995,
   1002, 1016, 1087, 1135, 1140, 1166, 1211, 1213, 1239, 1245, 1255,
   1267, 1274, 1315, 1342, 1359, 1367, 1374, 1389, 1401, 1402, 1431,
   1435, 1453, 1461, 1462, 1483, 1497, 1500, 1510, 1514, 1516, 1521,
   1567, 1591, 1629, 1630, 1643, 1646, 1651, 1657, 1681, 1703, 1707,
   1718, 1724, 1739, 1741, 1750, 1754, 1765, 1772, 1784, 1807, 1819,
   1838, 1845, 1849, 1852, 1864, 1875, 1877, 1893, 1894, 1906, 1927,
   1933, 1946, 1948, 1961, 1962, 1970, 1987, 1990, 2004, 2017, 2032 ]

/-- The 121 punctured 10-bit quorum masks `H_11 \ {0}` (`h >>> 1`, strictly sorted). -/
def H11_punc : List Nat :=
  [  63,  111,  116,  127,  142,  187,  189,  215,  221,  223,  231,
    233,  243,  250,  254,  285,  291,  318,  335,  343,  350,  365,
    375,  377,  378,  379,  407,  411,  429,  431,  437,  438,  443,
    446,  459,  463,  466,  473,  476,  486,  487,  490,  492,  497,
    501,  508,  543,  567,  570,  583,  605,  606,  619,  622,  627,
    633,  637,  657,  671,  679,  683,  687,  694,  700,  701,  715,
    717,  726,  730,  731,  741,  748,  750,  755,  757,  758,  760,
    783,  795,  814,  815,  821,  823,  825,  828,  840,  851,  853,
    859,  862,  869,  870,  875,  877,  882,  886,  892,  903,  909,
    919,  922,  924,  926,  932,  937,  938,  946,  947,  953,  963,
    966,  973,  974,  980,  981,  985,  993,  995, 1002, 1008, 1016 ]

/-- The 27 canonical 8-bit signatures of the hemi-icosahedral hub `U_8`. -/
def U8 : List Nat :=
  [  31,  47,  55,  59,  61,  62,  77,  78,  83,
     85,  90,  99, 102, 105, 116, 120, 135, 139,
    150, 153, 156, 165, 170, 172, 177, 178, 192 ]

/-! ## Section 2: Quorum Bitwise Algebra & Structural List Helpers -/

/-- Theorem 1 (`quorum_and_comm_assoc`):
    Bitwise quorum intersection is symmetric and associative. -/
theorem quorum_and_comm_assoc (a b c : Nat) :
    ((a &&& b) ≠ 0 ↔ (b &&& a) ≠ 0) ∧
    ((a &&& b) &&& c = a &&& (b &&& c)) := by
  constructor
  · rw [Nat.and_comm]
  · exact Nat.and_assoc a b c

/-- Strictly increasing check for `List Nat`. -/
def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlySorted (y :: rest)

/-- Upper-triangular pairwise property checker: checks `p a b` for every `i < j`. -/
def checkOrderedPairs (p : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (p x) && checkOrderedPairs p xs

/-- Ordered-triple property checker: checks `p a b c` for every `i < j < k`. -/
def checkOrderedTriples (p : Nat → Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => checkOrderedPairs (p x) xs && checkOrderedTriples p xs

private theorem mem_all_true {p : Nat → Bool} :
    ∀ {xs : List Nat}, xs.all p = true → ∀ a, a ∈ xs → p a = true
  | [], _, _, h => nomatch h
  | x :: xs, hall, a, hmem => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases hmem with
    | head => exact hall.1
    | tail _ ht => exact mem_all_true hall.2 a ht

/-- Bridge from `checkOrderedPairs` (upper triangle) to all distinct pairs for a symmetric predicate. -/
private theorem checkOrderedPairs_symm_sound
    {p : Nat → Nat → Bool}
    (hsymm : ∀ a b, p a b = true → p b a = true) :
    ∀ {xs : List Nat}, checkOrderedPairs p xs = true →
      ∀ a, a ∈ xs → ∀ b, b ∈ xs → a ≠ b → p a b = true
  | [], _, _, ha, _, _, _ => nomatch ha
  | x :: xs, hcheck, a, ha, b, hb, hne => by
    simp only [checkOrderedPairs, Bool.and_eq_true] at hcheck
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hne rfl)
      | tail _ hbt => exact mem_all_true hcheck.1 b hbt
    | tail _ hat =>
      cases hb with
      | head => exact hsymm x a (mem_all_true hcheck.1 a hat)
      | tail _ hbt => exact checkOrderedPairs_symm_sound hsymm hcheck.2 a hat b hbt hne

/-- Bridge from `checkOrderedTriples` to all distinct triples for a permutation-invariant predicate. -/
private theorem checkOrderedTriples_symm_sound
    {p : Nat → Nat → Nat → Bool}
    (hswap12 : ∀ a b c, p a b c = true → p b a c = true)
    (hswap23 : ∀ a b c, p a b c = true → p a c b = true) :
    ∀ {xs : List Nat}, checkOrderedTriples p xs = true →
      ∀ a, a ∈ xs → ∀ b, b ∈ xs → ∀ c, c ∈ xs →
        a ≠ b → a ≠ c → b ≠ c → p a b c = true
  | [], _, _, ha, _, _, _, _, _, _, _ => nomatch ha
  | x :: xs, hcheck, a, ha, b, hb, c, hc, hab, hac, hbc => by
    simp only [checkOrderedTriples, Bool.and_eq_true] at hcheck
    have hpx : ∀ u, u ∈ xs → ∀ v, v ∈ xs → u ≠ v → p x u v = true :=
      checkOrderedPairs_symm_sound (fun u v h => hswap23 x u v h) hcheck.1
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hab rfl)
      | tail _ hbt =>
        cases hc with
        | head => exact False.elim (hac rfl)
        | tail _ hct => exact hpx b hbt c hct hbc
    | tail _ hat =>
      cases hb with
      | head =>
        cases hc with
        | head => exact False.elim (hbc rfl)
        | tail _ hct => exact hswap12 x a c (hpx a hat c hct hac)
      | tail _ hbt =>
        cases hc with
        | head =>
          have h1 : p x a b = true := hpx a hat b hbt hab
          have h2 : p a x b = true := hswap12 x a b h1
          exact hswap23 a x b h2
        | tail _ hct =>
          exact checkOrderedTriples_symm_sound hswap12 hswap23 hcheck.2 a hat b hbt c hct hab hac hbc

/-- Strictly sorted lists contain no duplicates (`List.Nodup`). -/
private theorem isStrictlySorted_lt_mem :
    ∀ {xs : List Nat} {x : Nat},
      isStrictlySorted (x :: xs) = true → ∀ y, y ∈ xs → x < y
  | [], _, _, _, hy => nomatch hy
  | [_], _, h, y, hy => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hy with
    | head => exact h.1
    | tail _ ht => nomatch ht
  | z :: w :: rest, x, h, y, hy => by
    have hstep : x < z ∧ isStrictlySorted (z :: w :: rest) = true := by
      unfold isStrictlySorted at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    cases hy with
    | head => exact hstep.1
    | tail _ ht =>
      have hzw : z < y := isStrictlySorted_lt_mem hstep.2 y ht
      omega

private theorem isStrictlySorted_nodup :
    ∀ {xs : List Nat}, isStrictlySorted xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | x :: y :: rest, h => by
    have hlt : ∀ z, z ∈ (y :: rest) → x < z := isStrictlySorted_lt_mem h
    have hnotmem : x ∉ (y :: rest) := fun hx => by
      have := hlt x hx
      omega
    simp only [isStrictlySorted, Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨hnotmem, isStrictlySorted_nodup h.2⟩

/-! ## Section 3: Quorum11 Verification (`H11_punc`: 121 Quorums, 14,641 Intersecting Pairs) -/

private def maskIntersectsB (a b : Nat) : Bool :=
  decide ((a &&& b) ≠ 0)

private def maskIn10BitB (a : Nat) : Bool :=
  decide (1 ≤ a ∧ a ≤ 1023)

private theorem h11_punc_meta_check :
    H11_punc.length = 121 ∧
    H11_full.length = 121 ∧
    H11_punc = H11_full.map (fun x => x >>> 1) ∧
    isStrictlySorted H11_punc = true ∧
    H11_punc.all maskIn10BitB = true := by
  decide

/-- Theorem 2 (`quorum11_all_nonzero_and_10bit`):
    `H11_punc` has 121 distinct 10-bit nonzero masks matching `H11_full >>> 1`. -/
theorem quorum11_all_nonzero_and_10bit :
    H11_punc.length = 121 ∧
    H11_punc.Nodup ∧
    H11_punc = H11_full.map (fun x => x >>> 1) ∧
    (∀ a, a ∈ H11_punc → 1 ≤ a ∧ a ≤ 1023) := by
  obtain ⟨hlen, _, hmap, hsort, hrange⟩ := h11_punc_meta_check
  refine ⟨hlen, isStrictlySorted_nodup hsort, hmap, ?_⟩
  intro a ha
  have h1 := mem_all_true hrange a ha
  simp only [maskIn10BitB, decide_eq_true_eq] at h1
  exact h1

private theorem h11_punc_upper_tri_intersect :
    checkOrderedPairs maskIntersectsB H11_punc = true := by
  decide

/-- Theorem 3 (`quorum11_all_pairs_intersect`):
    Every pair `(a, b)` among all `121 * 121 = 14,641` pairs of `H11_punc`
    shares at least one node (`(a &&& b) ≠ 0`, zero split-brain). -/
theorem quorum11_all_pairs_intersect :
    ∀ a, a ∈ H11_punc → ∀ b, b ∈ H11_punc → (a &&& b) ≠ 0 := by
  intro a ha b hb
  by_cases hab : a = b
  · subst hab
    rw [Nat.and_self]
    have hrange := (quorum11_all_nonzero_and_10bit.2.2.2 a ha).1
    omega
  · have hsymm : ∀ x y, maskIntersectsB x y = true → maskIntersectsB y x = true := by
      intro x y hxy
      simp only [maskIntersectsB, decide_eq_true_eq] at hxy ⊢
      rw [Nat.and_comm]
      exact hxy
    have hres := checkOrderedPairs_symm_sound hsymm h11_punc_upper_tri_intersect a ha b hb hab
    simp only [maskIntersectsB, decide_eq_true_eq] at hres
    exact hres

/-! ## Section 4: `U_8` Codebook Verification (27 Distinct, Sperner, 3-Sunflower-Free Masks) -/

private def maskIn8BitB (a : Nat) : Bool :=
  decide (a < 256)

private def isSpernerPairB (a b : Nat) : Bool :=
  let ab := a &&& b
  decide (ab ≠ a ∧ ab ≠ b)

private def isNo3SfB (a b c : Nat) : Bool :=
  let ab := a &&& b
  let ac := a &&& c
  let bc := b &&& c
  decide (¬(ab = ac ∧ ab = bc))

private theorem u8_meta_and_sperner_check :
    U8.length = 27 ∧
    isStrictlySorted U8 = true ∧
    U8.all maskIn8BitB = true ∧
    checkOrderedPairs isSpernerPairB U8 = true := by
  decide

private theorem u8_ordered_triples_sf3_check :
    checkOrderedTriples isNo3SfB U8 = true := by
  decide

/-- Theorem 4 (`u8_distinct_sperner_sf3`):
    `U_8` consists of 27 distinct 8-bit masks that form a Sperner, 3-sunflower-free codebook. -/
theorem u8_distinct_sperner_sf3 :
    U8.length = 27 ∧
    U8.Nodup ∧
    (∀ a, a ∈ U8 → a < 256) ∧
    (∀ a, a ∈ U8 → ∀ b, b ∈ U8 → a ≠ b → (a &&& b) ≠ a ∧ (a &&& b) ≠ b) ∧
    (∀ a, a ∈ U8 → ∀ b, b ∈ U8 → ∀ c, c ∈ U8 →
      a ≠ b → a ≠ c → b ≠ c → ¬((a &&& b) = (a &&& c) ∧ (a &&& b) = (b &&& c))) := by
  obtain ⟨hlen, hsort, hbyte, hsperner⟩ := u8_meta_and_sperner_check
  refine ⟨hlen, isStrictlySorted_nodup hsort, ?_, ?_, ?_⟩
  · intro a ha
    have h1 := mem_all_true hbyte a ha
    simp only [maskIn8BitB, decide_eq_true_eq] at h1
    exact h1
  · intro a ha b hb hab
    have hsymm : ∀ x y, isSpernerPairB x y = true → isSpernerPairB y x = true := by
      intro x y hxy
      simp only [isSpernerPairB, decide_eq_true_eq] at hxy ⊢
      rw [Nat.and_comm]
      exact ⟨hxy.2, hxy.1⟩
    have hres := checkOrderedPairs_symm_sound hsymm hsperner a ha b hb hab
    simp only [isSpernerPairB, decide_eq_true_eq] at hres
    exact hres
  · intro a ha b hb c hc hab hac hbc
    have hswap12 : ∀ x y z, isNo3SfB x y z = true → isNo3SfB y x z = true := by
      intro x y z hxyz
      simp only [isNo3SfB, decide_eq_true_eq] at hxyz ⊢
      intro hbad
      apply hxyz
      have h1 : (x &&& y) = (y &&& z) := by rw [Nat.and_comm x y]; exact hbad.1
      have h2 : (x &&& y) = (x &&& z) := by rw [Nat.and_comm x y]; exact hbad.2
      exact ⟨h2, h1⟩
    have hswap23 : ∀ x y z, isNo3SfB x y z = true → isNo3SfB x z y = true := by
      intro x y z hxyz
      simp only [isNo3SfB, decide_eq_true_eq] at hxyz ⊢
      intro hbad
      apply hxyz
      have h1 : (x &&& y) = (x &&& z) := hbad.1.symm
      have h2 : (y &&& z) = (z &&& y) := Nat.and_comm y z
      exact ⟨h1, by rw [h1, h2]; exact hbad.2⟩
    have hres := checkOrderedTriples_symm_sound hswap12 hswap23
      u8_ordered_triples_sf3_check a ha b hb c hc hab hac hbc
    simp only [isNo3SfB, decide_eq_true_eq] at hres
    exact hres

/-! ## Section 5: Exact Integer Collatz–Wielandt Spectral Stability Theorems -/

/-- Exact finite sum `∑_{j=0}^{k-1} f j` over `Nat`. -/
def sumNat : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumNat k (fun j => f j.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

private theorem sumNat_mono :
    ∀ (k : Nat) (f g : Fin k → Nat), (∀ j, f j ≤ g j) → sumNat k f ≤ sumNat k g
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, f, g, h => by
    unfold sumNat
    have h1 := sumNat_mono k (fun j => f j.castSucc) (fun j => g j.castSucc) (fun j => h j.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

private theorem sumNat_mul_left :
    ∀ (k : Nat) (c : Nat) (f : Fin k → Nat),
      sumNat k (fun j => c * f j) = c * sumNat k f
  | 0, c, _ => by
    unfold sumNat
    simp
  | k + 1, c, f => by
    unfold sumNat
    rw [sumNat_mul_left k c (fun j => f j.castSucc)]
    rw [Nat.mul_add]

/-- Nonnegative integer matrix-vector multiplication `(M v)_i = ∑_j M i j * v j`. -/
def matVec (n : Nat) (M : Fin n → Fin n → Nat) (v : Fin n → Nat) (i : Fin n) : Nat :=
  sumNat n (fun j => M i j * v j)

/-- `k`-fold matrix power applied to vector `v`: `M^k v`. -/
def matPowVec (n : Nat) (M : Fin n → Fin n → Nat) : Nat → (Fin n → Nat) → (Fin n → Nat)
  | 0, v => v
  | k + 1, v => matVec n M (matPowVec n M k v)

/-- Monotonicity of nonnegative matrix-vector multiplication (`u ≤ w → M u ≤ M w`). -/
theorem matVec_mono
    (n : Nat) (M : Fin n → Fin n → Nat) (u w : Fin n → Nat)
    (hle : ∀ j, u j ≤ w j) :
    ∀ i, matVec n M u i ≤ matVec n M w i := by
  intro i
  unfold matVec
  apply sumNat_mono
  intro j
  exact Nat.mul_le_mul_left (M i j) (hle j)

/-- Scalar linearity of nonnegative matrix-vector multiplication (`M (c * v) = c * M v`). -/
theorem matVec_scale_left
    (n : Nat) (M : Fin n → Fin n → Nat) (c : Nat) (v : Fin n → Nat) :
    ∀ i, matVec n M (fun j => c * v j) i = c * matVec n M v i := by
  intro i
  unfold matVec
  have hfun : (fun j => M i j * (c * v j)) = (fun j => c * (M i j * v j)) := by
    funext j
    rw [← Nat.mul_assoc, Nat.mul_comm (M i j) c, Nat.mul_assoc]
  rw [hfun]
  exact sumNat_mul_left n c (fun j => M i j * v j)

/-- Helper: if `∀ i, C * (M v)_i ≤ B * v_i`, then `∀ k i, C^k * (M^k v)_i ≤ B^k * v_i`. -/
private theorem matPowVec_scaled_upper_bound
    (n : Nat) (M : Fin n → Fin n → Nat) (v : Fin n → Nat) (C B : Nat)
    (hstep : ∀ i, C * matVec n M v i ≤ B * v i) :
    ∀ k i, C ^ k * matPowVec n M k v i ≤ B ^ k * v i := by
  intro k
  induction k with
  | zero =>
    intro i
    simp [matPowVec]
  | succ k ih =>
    intro i
    have hmul : C ^ (k + 1) * matPowVec n M (k + 1) v i =
        C * (C ^ k * matVec n M (matPowVec n M k v) i) := by
      rw [Nat.pow_succ, Nat.mul_comm (C ^ k) C, Nat.mul_assoc]
      rfl
    rw [hmul]
    rw [← matVec_scale_left n M (C ^ k) (matPowVec n M k v) i]
    have hmono : matVec n M (fun j => C ^ k * matPowVec n M k v j) i ≤
        matVec n M (fun j => B ^ k * v j) i :=
      matVec_mono n M _ _ ih i
    rw [matVec_scale_left n M (B ^ k) v i] at hmono
    have h1 : C * matVec n M (fun j => C ^ k * matPowVec n M k v j) i ≤
        C * (B ^ k * matVec n M v i) :=
      Nat.mul_le_mul_left C hmono
    have hcomm : C * (B ^ k * matVec n M v i) = B ^ k * (C * matVec n M v i) := by
      rw [← Nat.mul_assoc, Nat.mul_comm C (B ^ k), Nat.mul_assoc]
    have h2 : B ^ k * (C * matVec n M v i) ≤ B ^ k * (B * v i) :=
      Nat.mul_le_mul_left (B ^ k) (hstep i)
    have hrhs : B ^ k * (B * v i) = B ^ (k + 1) * v i := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.le_trans h1 (by rw [hcomm]; exact Nat.le_trans h2 (Nat.le_of_eq hrhs))

/-- Theorem 5 (`collatz_wielandt_strict_contraction_step`):
    From the exact C verifier condition `∀ i, (M v)_i < D * v_i` with `1 ≤ v_i ≤ V`,
    proves single-step rational contraction `V * (M v)_i ≤ (D * V - 1) * v_i` AND
    exact `k`-step exponential contraction `V^k * (M^k v)_i ≤ (D * V - 1)^k * v_i`
    and `(M^k v)_i < D^k * v_i` for every `k ≥ 1`. -/
theorem collatz_wielandt_strict_contraction_step
    (n : Nat) (M : Fin n → Fin n → Nat) (D V : Nat) (v : Fin n → Nat)
    (hD : 1 ≤ D) (hV : 1 ≤ V)
    (hv_pos : ∀ i, 0 < v i)
    (hv_le : ∀ i, v i ≤ V)
    (hcert : ∀ i, matVec n M v i < D * v i) :
    (∀ i, V * matVec n M v i ≤ (D * V - 1) * v i) ∧
    (∀ k i, V ^ k * matPowVec n M k v i ≤ (D * V - 1) ^ k * v i) ∧
    (∀ k i, 1 ≤ k → matPowVec n M k v i < D ^ k * v i) := by
  have hstep : ∀ i, V * matVec n M v i ≤ (D * V - 1) * v i := by
    intro i
    have h1 : matVec n M v i + 1 ≤ D * v i := hcert i
    have h2 : V * (matVec n M v i + 1) ≤ V * (D * v i) := Nat.mul_le_mul_left V h1
    have h3 : V * matVec n M v i + V ≤ (D * V) * v i := by
      rw [Nat.mul_add, Nat.mul_one] at h2
      have hcomm : V * (D * v i) = (D * V) * v i := by
        rw [← Nat.mul_assoc, Nat.mul_comm V D]
      rw [hcomm] at h2
      exact h2
    have hvi : v i ≤ V := hv_le i
    have hdv_pos : 1 ≤ D * V := by
      have : 1 * 1 ≤ D * V := Nat.mul_le_mul hD hV
      simpa using this
    have h4 : (D * V - 1) * v i + v i = (D * V) * v i := by
      have : (D * V - 1 + 1) * v i = (D * V) * v i := by
        rw [Nat.sub_add_cancel hdv_pos]
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  have hiter : ∀ k i, V ^ k * matPowVec n M k v i ≤ (D * V - 1) ^ k * v i :=
    matPowVec_scaled_upper_bound n M v V (D * V - 1) hstep
  refine ⟨hstep, hiter, ?_⟩
  intro k i hk
  have hdv_pos : 1 ≤ D * V := by
    have : 1 * 1 ≤ D * V := Nat.mul_le_mul hD hV
    simpa using this
  have hbase_lt : D * V - 1 < D * V := by omega
  have hpow_lt : (D * V - 1) ^ k < (D * V) ^ k := by
    cases k with
    | zero => omega
    | succ m =>
      clear hk
      induction m with
      | zero => simpa using hbase_lt
      | succ m ihm =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have h1 : (D * V - 1) ^ (m + 1) * (D * V - 1) ≤ (D * V - 1) ^ (m + 1) * (D * V) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hbase_lt)
        have h2 : (D * V - 1) ^ (m + 1) * (D * V) < (D * V) ^ (m + 1) * (D * V) :=
          Nat.mul_lt_mul_of_pos_right ihm (by omega)
        exact Nat.lt_of_le_of_lt h1 h2
  have hstrict : (D * V - 1) ^ k * v i < (D * V) ^ k * v i :=
    Nat.mul_lt_mul_of_pos_right hpow_lt (hv_pos i)
  have hvk_eq : (D * V) ^ k * v i = V ^ k * (D ^ k * v i) := by
    rw [Nat.mul_pow, Nat.mul_comm (D ^ k) (V ^ k), Nat.mul_assoc]
  have hlt_scaled : V ^ k * matPowVec n M k v i < V ^ k * (D ^ k * v i) := by
    rw [← hvk_eq]
    exact Nat.lt_of_le_of_lt (hiter k i) hstrict
  exact Nat.lt_of_mul_lt_mul_left hlt_scaled

/-- Theorem 6 (`collatz_wielandt_lower_bound_iter`):
    Exact integer Collatz–Wielandt lower bound: if `∀ i, R * v_i ≤ (M v)_i`,
    then for every iteration `k` and coordinate `i`, `R^k * v_i ≤ (M^k v)_i`. -/
theorem collatz_wielandt_lower_bound_iter
    (n : Nat) (M : Fin n → Fin n → Nat) (R : Nat) (v : Fin n → Nat)
    (hlb : ∀ i, R * v i ≤ matVec n M v i) :
    ∀ k i, R ^ k * v i ≤ matPowVec n M k v i := by
  intro k
  induction k with
  | zero =>
    intro i
    simp [matPowVec]
  | succ k ih =>
    intro i
    have h1 : R ^ (k + 1) * v i = R ^ k * (R * v i) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h1]
    have h2 : R ^ k * (R * v i) ≤ R ^ k * matVec n M v i :=
      Nat.mul_le_mul_left (R ^ k) (hlb i)
    have h3 : R ^ k * matVec n M v i = matVec n M (fun j => R ^ k * v j) i :=
      (matVec_scale_left n M (R ^ k) v i).symm
    have h4 : matVec n M (fun j => R ^ k * v j) i ≤ matVec n M (matPowVec n M k v) i :=
      matVec_mono n M _ _ ih i
    exact Nat.le_trans h2 (by rw [h3]; exact h4)

/-! ## Section 6: Exact C49a Block62 Spectral Lower-Bound Certificate -/

/-- Exact 2x2 Block62 transfer matrix `[[N10, N00], [N11, N01]]`. -/
def block62Mat : Fin 2 → Fin 2 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 275947560000
  | ⟨0, _⟩, ⟨1, _⟩ => 168365940900
  | ⟨1, _⟩, ⟨0, _⟩ => 440987625000
  | ⟨1, _⟩, ⟨1, _⟩ => 275947560000

/-- Exact integer Perron witness `v = [617893916, 1000000000]`. -/
def block62Vec : Fin 2 → Nat
  | ⟨0, _⟩ => 617893916
  | ⟨1, _⟩ => 1000000000

/-- Theorem 7 (`c49a_block62_collatz_wielandt_cert`):
    Certifies `∀ k i, 548431130518^k * v_i ≤ (block62Mat^k v)_i` with zero floats. -/
theorem c49a_block62_collatz_wielandt_cert :
    ∀ k i, 548431130518 ^ k * block62Vec i ≤ matPowVec 2 block62Mat k block62Vec i := by
  apply collatz_wielandt_lower_bound_iter
  intro i
  match i with
  | ⟨0, _⟩ =>
    unfold matVec sumNat sumNat sumNat block62Mat block62Vec
    dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
    omega
  | ⟨1, _⟩ =>
    unfold matVec sumNat sumNat sumNat block62Mat block62Vec
    dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
    omega

/-! ## Section 7: Axiom Audits -/

#print axioms quorum_and_comm_assoc
#print axioms quorum11_all_nonzero_and_10bit
#print axioms quorum11_all_pairs_intersect
#print axioms u8_distinct_sperner_sf3
#print axioms collatz_wielandt_strict_contraction_step
#print axioms collatz_wielandt_lower_bound_iter
#print axioms c49a_block62_collatz_wielandt_cert

#print axioms matVec_mono
#print axioms matVec_scale_left

end ZcvidQuorumSpectral
