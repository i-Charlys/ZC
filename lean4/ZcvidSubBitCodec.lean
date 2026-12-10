/-!
# ZcvidSubBitCodec.lean — Formal Verification of the ZC Sub-1-Bit & Algebraic Operator Codec
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies the core mathematical invariants of `csrc/zcvid_subbit_codec.h`:

1. **`bitnet158_pack_capacity`**:
   5 ternary weights (`3^5 = 243`) fit inside a single byte (`2^8 = 256`).
2. **`fp4_pack_capacity`**:
   2 FP4 E2M1 nibbles (`16^2 = 256`) pack tightly into a single byte (`2^8 = 256`).
3. **`ternary5_pack_unpack_roundtrip`** & **`ternary5_unpack_pack_roundtrip`**:
   Exact bijection between `[0, 3)^5` and `[0, 243)`, plus strict LUT range bounds (`< 3`).
4. **`vq05_compression_ratio`**:
   Packing 16 weights into 1 byte yields exact `0.5 bpw` (64x smaller than FP32).
5. **`xnor_popcount_dot_identity`**:
   Over `List Bool` of equal length `n`, the bipolar `{-1, +1}` inner product satisfies
   `signDot b a = 2 * countEq b a - n`, certifying 64-MAC/word XNOR+popcount GEMV.
6. **`factorized_matvec_equiv`** & **`littlebit_scaled_factor_equiv`**:
   Exact associativity `(B1 * B2) * x = B1 * (B2 * x)` and full scaled NanoQuant/LittleBit
   equivalence `(diag(s_r) * B1 * diag(s_z) * B2 * diag(s_c)) * x`, certifying
   zero-materialization `O(r * (m + n))` inference is mathematically identical to dense `W * x`.
7. **`factorized_subbit_storage_strictly_less`** & **`littlebit_4096_exact_quarter_bpw`**:
   For `m, n, r > 0` with `r * (m + n) < m * n`, factorized 1-bit storage uses strictly
   fewer than `1 bpw`; for `m = 4096, n = 4096, r = 512`, `C = 1` is exact `0.25 bpw`
   and `C = 2` (LittleBit-2) is exact `0.50 bpw`.
8. **`dual_sign_residual_linearity`** & **`multifactor_operator_linearity`**:
   `(W1 + W2) * x = W1 * x + W2 * x` and `C`-factor sum linearity for LittleBit-2 /
   NanoQuant residuals and composable `ZcLinearOp` sums.
-/

namespace ZcvidSubBitCodec

/-! ## Section 1: Packing Capacity Theorems (BitNet 1.58-bit, FP4 E2M1, VQ 0.5-bit) -/

/-- Theorem 1: 5 ternary weights (`3^5 = 243`) fit into one 8-bit byte (`2^8 = 256`). -/
theorem bitnet158_pack_capacity : 3 ^ 5 ≤ 2 ^ 8 := by
  omega

/-- Theorem 2: 2 FP4 E2M1 nibbles (`16^2 = 256`) pack tightly into one 8-bit byte. -/
theorem fp4_pack_capacity : 16 ^ 2 ≤ 2 ^ 8 := by
  omega

/-- Theorem 3: Packing 16 weights into 1 byte (8 bits) gives exact 0.5 bpw and
    64x compression relative to 32-bit FP32 (`16 * 32 = 512` bits). -/
theorem vq05_compression_ratio :
    2 * 8 = 16 ∧ 64 * 8 = 16 * 32 := by
  omega

/-! ## Section 2: Mixed-Radix Base-3 Packing Bijection (BitNet 1.58-bit) -/

/-- Pack 5 trits `t0..t4 ∈ {0, 1, 2}` into a single mixed-radix byte `< 243`. -/
def packTernary5 (t0 t1 t2 t3 t4 : Nat) : Nat :=
  t0 + 3 * (t1 + 3 * (t2 + 3 * (t3 + 3 * t4)))

/-- Unpack a mixed-radix byte `b < 243` into 5 trits `(t0, t1, t2, t3, t4)`. -/
def unpackTernary5 (b : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (b % 3, (b / 3) % 3, (b / 9) % 3, (b / 27) % 3, (b / 81) % 3)

/-- Theorem 4: Exact forward roundtrip & range bound (`< 243`) for 5-trit packing. -/
theorem ternary5_pack_unpack_roundtrip
    (t0 t1 t2 t3 t4 : Nat)
    (h0 : t0 < 3) (h1 : t1 < 3) (h2 : t2 < 3) (h3 : t3 < 3) (h4 : t4 < 3) :
    unpackTernary5 (packTernary5 t0 t1 t2 t3 t4) = (t0, t1, t2, t3, t4) ∧
    packTernary5 t0 t1 t2 t3 t4 < 243 := by
  unfold packTernary5 unpackTernary5
  refine ⟨?_, ?_⟩
  · congr 1
    · omega
    · congr 1
      · omega
      · congr 1
        · omega
        · congr 1 <;> omega
  · omega

/-- Inverse direction of the bijection: unpacking then repacking recovers every `b < 243`. -/
theorem ternary5_unpack_pack_roundtrip (b : Nat) (hb : b < 243) :
    let (t0, t1, t2, t3, t4) := unpackTernary5 b
    packTernary5 t0 t1 t2 t3 t4 = b := by
  unfold packTernary5 unpackTernary5
  dsimp only
  omega

/-- Every unpacked trit from any byte `b` is strictly `< 3` (safe for `{-1, 0, +1}` mapping). -/
theorem ternary5_unpack_bounds (b : Nat) :
    let (t0, t1, t2, t3, t4) := unpackTernary5 b
    t0 < 3 ∧ t1 < 3 ∧ t2 < 3 ∧ t3 < 3 ∧ t4 < 3 := by
  unfold unpackTernary5
  dsimp only
  omega

/-! ## Section 3: Exact XNOR + Popcount Bipolar Inner Product Identity -/

/-- Map a Boolean bit (`true = 1`, `false = 0`) to bipolar sign `{-1, +1}`. -/
def signBool (b : Bool) : Int :=
  if b then 1 else -1

/-- Bitwise XNOR on single Booleans (`~(b ^ a)`). -/
def xnorBool (b a : Bool) : Bool :=
  !(b != a)

/-- Bipolar inner product `∑_j sign(b_j) * sign(a_j)` over two equal-length bit vectors. -/
def signDot : List Bool → List Bool → Int
  | [], _ => 0
  | _, [] => 0
  | b :: bs, a :: as => signBool b * signBool a + signDot bs as

/-- Popcount of bitwise XNOR (`count_eq(b, a)`). -/
def countEq : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, a :: as => (if xnorBool b a then 1 else 0) + countEq bs as

/-- Single-bit XNOR identity: `sign(b) * sign(a) = 2 * I[xnor(b, a)] - 1`. -/
theorem sign_mul_xnor_bit (b a : Bool) :
    signBool b * signBool a = 2 * (if xnorBool b a then (1 : Int) else 0) - 1 := by
  cases b <;> cases a <;> rfl

/-- Theorem 5: `xnor_popcount_dot_identity` — over any two equal-length bit vectors,
    `∑_j sign(b_j) * sign(a_j) = 2 * popcount(XNOR(b, a)) - n`. -/
theorem xnor_popcount_dot_identity :
    ∀ (b a : List Bool), b.length = a.length →
      signDot b a = 2 * (countEq b a : Int) - (b.length : Int)
  | [], [], _ => by
      rfl
  | [], _ :: _, h => by
      simp at h
  | _ :: _, [], h => by
      simp at h
  | x :: xs, y :: ys, h => by
      have hlen : xs.length = ys.length := by
        simp at h
        exact h
      have ih := xnor_popcount_dot_identity xs ys hlen
      have hbit := sign_mul_xnor_bit x y
      simp only [signDot, countEq, List.length_cons]
      by_cases hxy : xnorBool x y = true
      · simp only [hxy, ↓reduceIte] at hbit ⊢
        omega
      · have hxyf : xnorBool x y = false := by
          cases hx : xnorBool x y
          · rfl
          · exact False.elim (hxy hx)
        simp only [hxyf, Bool.false_eq_true, ↓reduceIte] at hbit ⊢
        omega

/-! ## Section 4: Finite Sums & Exact Matrix-Vector Algebra (Zero-Materialization Proof) -/

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int` (pure Core, zero Mathlib). -/
def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Pointwise congruence for `sumNat`. -/
theorem sumNat_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    have h1 : sumNat n f = sumNat n g := ih (fun i hi => h i (by omega))
    have h2 : f n = g n := h n (by omega)
    rw [h1, h2]

/-- Additivity of `sumNat`. -/
theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    omega

/-- Left scalar distributivity into `sumNat`. -/
theorem sumNat_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    c * sumNat n f = sumNat n (fun i => c * f i) := by
  induction n with
  | zero =>
    simp [sumNat]
  | succ n ih =>
    simp only [sumNat, Int.mul_add]
    rw [ih]

/-- Right scalar distributivity into `sumNat`. -/
theorem sumNat_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumNat n f * c = sumNat n (fun i => f i * c) := by
  induction n with
  | zero =>
    simp [sumNat]
  | succ n ih =>
    simp only [sumNat, Int.add_mul]
    rw [ih]

/-- Fubini / exchange of summation order for finite double sums. -/
theorem sumNat_comm (m n : Nat) (f : Nat → Nat → Int) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ihn =>
      simp only [sumNat] at ihn ⊢
      omega
  | succ m ihm =>
    simp only [sumNat]
    rw [ihm]
    rw [← sumNat_add]

/-- Dense matrix-vector product `(W * x)_i = ∑_{j=0}^{n-1} W(i, j) * x(j)`. -/
def matVec (W : Nat → Nat → Int) (n : Nat) (x : Nat → Int) (i : Nat) : Int :=
  sumNat n (fun j => W i j * x j)

/-- Dense matrix-matrix product `(A * B)_{i, j} = ∑_{k=0}^{r-1} A(i, k) * B(k, j)`. -/
def matMul (A B : Nat → Nat → Int) (r : Nat) (i j : Nat) : Int :=
  sumNat r (fun k => A i k * B k j)

/-- Theorem 6: `factorized_matvec_equiv` — exact associativity `(B1 * B2) * x = B1 * (B2 * x)`
    certifying that zero-materialization factorized GEMV in `O(r * (m + n))` is
    mathematically identical to dense `W * x` where `W = B1 * B2`. -/
theorem factorized_matvec_equiv
    (B1 B2 : Nat → Nat → Int) (x : Nat → Int) (r n i : Nat) :
    matVec (matMul B1 B2 r) n x i = matVec B1 r (matVec B2 n x) i := by
  unfold matVec matMul
  have hL :
      sumNat n (fun j => sumNat r (fun k => B1 i k * B2 k j) * x j) =
      sumNat n (fun j => sumNat r (fun k => B1 i k * (B2 k j * x j))) := by
    apply sumNat_congr
    intro j _hj
    rw [sumNat_mul_right]
    apply sumNat_congr
    intro k _hk
    rw [Int.mul_assoc]
  have hR :
      sumNat r (fun k => B1 i k * sumNat n (fun j => B2 k j * x j)) =
      sumNat r (fun k => sumNat n (fun j => B1 i k * (B2 k j * x j))) := by
    apply sumNat_congr
    intro k _hk
    rw [sumNat_mul_left]
  rw [hL, hR]
  exact sumNat_comm n r (fun j k => B1 i k * (B2 k j * x j))

/-- Full 5-factor NanoQuant / LittleBit materialized entry:
    `W_{i,j} = s_r[i] * (∑_{k=0}^{r-1} B1[i,k] * s_z[k] * B2[k,j]) * s_c[j]`. -/
def littleBitDense (s_r s_z s_c : Nat → Int) (B1 B2 : Nat → Nat → Int) (r : Nat)
    (i j : Nat) : Int :=
  s_r i * sumNat r (fun k => B1 i k * (s_z k * B2 k j)) * s_c j

/-- Zero-materialization NanoQuant / LittleBit 3-stage operator:
    1. `x_scaled[j] = s_c[j] * x[j]`
    2. `z[k] = s_z[k] * (B2 * x_scaled)[k]`
    3. `y[i] = s_r[i] * (B1 * z)[i]` -/
def littleBitFactorized (s_r s_z s_c : Nat → Int) (B1 B2 : Nat → Nat → Int)
    (r n : Nat) (x : Nat → Int) (i : Nat) : Int :=
  let xScaled := fun j => s_c j * x j
  let z := fun k => s_z k * matVec B2 n xScaled k
  s_r i * matVec B1 r z i

/-- Corollary: Full 5-factor scaled NanoQuant / LittleBit zero-materialization inference
    is mathematically identical to dense `littleBitDense * x`. -/
theorem littlebit_scaled_factor_equiv
    (s_r s_z s_c : Nat → Int) (B1 B2 : Nat → Nat → Int)
    (x : Nat → Int) (r n i : Nat) :
    matVec (littleBitDense s_r s_z s_c B1 B2 r) n x i =
    littleBitFactorized s_r s_z s_c B1 B2 r n x i := by
  unfold littleBitDense littleBitFactorized
  unfold matVec
  dsimp only
  have h1 :
      sumNat n (fun j => s_r i * sumNat r (fun k => B1 i k * (s_z k * B2 k j)) * s_c j * x j) =
      sumNat n (fun j => s_r i * sumNat r (fun k => B1 i k * (s_z k * (B2 k j * (s_c j * x j))))) := by
    apply sumNat_congr
    intro j _hj
    have hstep :
        s_r i * sumNat r (fun k => B1 i k * (s_z k * B2 k j)) * s_c j * x j =
        s_r i * (sumNat r (fun k => B1 i k * (s_z k * B2 k j)) * (s_c j * x j)) := by
      rw [Int.mul_assoc, Int.mul_assoc]
    rw [hstep, sumNat_mul_right]
    congr 1
    apply sumNat_congr
    intro k _hk
    rw [Int.mul_assoc, Int.mul_assoc]
  rw [h1, ← sumNat_mul_left]
  congr 1
  have hR :
      sumNat r (fun k => B1 i k * (s_z k * sumNat n (fun j => B2 k j * (s_c j * x j)))) =
      sumNat r (fun k => sumNat n (fun j => B1 i k * (s_z k * (B2 k j * (s_c j * x j))))) := by
    apply sumNat_congr
    intro k _hk
    rw [sumNat_mul_left, sumNat_mul_left]
  rw [hR]
  exact sumNat_comm n r (fun j k => B1 i k * (s_z k * (B2 k j * (s_c j * x j))))

/-! ## Section 5: Sub-1-Bit Factorized Storage & Compression Bounds -/

/-- Total 1-bit binary weight storage for `C` rank-`r` factors of an `m × n` matrix. -/
def factorizedBits (C m n r : Nat) : Nat :=
  C * (r * (m + n))

/-- Theorem 7: `factorized_subbit_storage_strictly_less` — whenever `r * (m + n) < m * n`,
    a single factorized binary operator uses strictly fewer than `m * n` bits (`< 1 bpw`),
    and its storage is strictly positive when `m, n, r > 0`. -/
theorem factorized_subbit_storage_strictly_less
    (m n r : Nat) (hm : m > 0) (hn : n > 0) (hr : r > 0)
    (hsub : r * (m + n) < m * n) :
    0 < factorizedBits 1 m n r ∧ factorizedBits 1 m n r < m * n := by
  unfold factorizedBits
  refine ⟨?_, ?_⟩
  · have hmn : m + n > 0 := by omega
    have hprod : r * (m + n) > 0 := Nat.mul_pos hr hmn
    omega
  · omega

/-- Concrete instantiation for `m = 4096, n = 4096, r = 512`:
    - `C = 1` (LittleBit): `4 * r * (m + n) = m * n` (exact `0.25 bpw`, 128x vs FP32)
    - `C = 2` (LittleBit-2 / NanoQuant): `2 * (2 * r * (m + n)) = m * n` (exact `0.50 bpw`, 64x vs FP32). -/
theorem littlebit_4096_exact_quarter_bpw :
    4 * factorizedBits 1 4096 4096 512 = 4096 * 4096 ∧
    2 * factorizedBits 2 4096 4096 512 = 4096 * 4096 ∧
    factorizedBits 1 4096 4096 512 < 4096 * 4096 := by
  unfold factorizedBits
  omega

/-! ## Section 6: Dual-Sign Residual & Composable Multi-Factor Linearity -/

/-- Pointwise sum of two linear operators `W1 + W2`. -/
def matAdd (W1 W2 : Nat → Nat → Int) (i j : Nat) : Int :=
  W1 i j + W2 i j

/-- Theorem 8: `dual_sign_residual_linearity` — `(W1 + W2) * x = W1 * x + W2 * x`,
    certifying LittleBit-2 dual-factor residual sums and `ZcLinearOp` (`base + residual`). -/
theorem dual_sign_residual_linearity
    (W1 W2 : Nat → Nat → Int) (x : Nat → Int) (n i : Nat) :
    matVec (matAdd W1 W2) n x i = matVec W1 n x i + matVec W2 n x i := by
  unfold matVec matAdd
  have h :
      sumNat n (fun j => (W1 i j + W2 i j) * x j) =
      sumNat n (fun j => W1 i j * x j + W2 i j * x j) := by
    apply sumNat_congr
    intro j _hj
    rw [Int.add_mul]
  rw [h]
  exact sumNat_add n (fun j => W1 i j * x j) (fun j => W2 i j * x j)

/-- Sum of `C` linear operators `(∑_{c=0}^{C-1} Ws c)_{i,j}`. -/
def matSum (C : Nat) (Ws : Nat → Nat → Nat → Int) (i j : Nat) : Int :=
  sumNat C (fun c => Ws c i j)

/-- Theorem 9: `multifactor_operator_linearity` — general `C`-factor NanoQuant operator sum
    `(∑_{c=0}^{C-1} W_c) * x = ∑_{c=0}^{C-1} (W_c * x)`. -/
theorem multifactor_operator_linearity
    (C : Nat) (Ws : Nat → Nat → Nat → Int) (x : Nat → Int) (n i : Nat) :
    matVec (matSum C Ws) n x i = sumNat C (fun c => matVec (Ws c) n x i) := by
  unfold matVec matSum
  have h :
      sumNat n (fun j => sumNat C (fun c => Ws c i j) * x j) =
      sumNat n (fun j => sumNat C (fun c => Ws c i j * x j)) := by
    apply sumNat_congr
    intro j _hj
    exact sumNat_mul_right C (fun c => Ws c i j) (x j)
  rw [h]
  exact sumNat_comm n C (fun j c => Ws c i j * x j)

/-! ## Axiom Audit (`#print axioms`) -/

#print axioms ZcvidSubBitCodec.bitnet158_pack_capacity
#print axioms ZcvidSubBitCodec.fp4_pack_capacity
#print axioms ZcvidSubBitCodec.vq05_compression_ratio
#print axioms ZcvidSubBitCodec.ternary5_pack_unpack_roundtrip
#print axioms ZcvidSubBitCodec.ternary5_unpack_pack_roundtrip
#print axioms ZcvidSubBitCodec.ternary5_unpack_bounds
#print axioms ZcvidSubBitCodec.xnor_popcount_dot_identity
#print axioms ZcvidSubBitCodec.factorized_matvec_equiv
#print axioms ZcvidSubBitCodec.littlebit_scaled_factor_equiv
#print axioms ZcvidSubBitCodec.factorized_subbit_storage_strictly_less
#print axioms ZcvidSubBitCodec.littlebit_4096_exact_quarter_bpw
#print axioms ZcvidSubBitCodec.dual_sign_residual_linearity
#print axioms ZcvidSubBitCodec.multifactor_operator_linearity

#print axioms sign_mul_xnor_bit
#print axioms sumNat_congr
#print axioms sumNat_add
#print axioms sumNat_mul_left
#print axioms sumNat_mul_right
#print axioms sumNat_comm

end ZcvidSubBitCodec
