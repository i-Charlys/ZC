/-!
# ZcvidCldsmAlgebra.lean — Certified Linear Dual-Semiring Machine (CLDSM)
# Pure Lean 4.36.0 Core (0 imports, 0 warnings, 0 `sorry`, standard axioms only).

Formally certifies the algebraic laws implemented in `csrc/zcvid_cldms.h`:

1. **Pillar A — Chamber-Conditioned Tropical-Ring DBSP**:
   - `tropical_dbsp_intrachamber_exact`: Farkas slack certificate `s + (2σ - 1) dz ≥ 0`
     guarantees `relu (z + dz) - relu z = σ * dz` (exact linear ring homomorphism).
   - `tropical_dbsp_wall_crossing_0_to_1` & `tropical_dbsp_wall_crossing_1_to_0`:
     exact closed-form boundary hinges and reflected positive Farkas slack on wall flips.
2. **Pillar B — Adelic 3-Place Silicon Arithmetic**:
   - `adelic_hensel_newton_step` (& modular corollary): 2-adic quadratic lifting
     `m ∣ (p * inv - 1) → m^2 ∣ (p * (inv * (2 - p * inv)) - 1)`.
   - `montgomery_reduction_divisible` & `montgomery_reduction_congruent`:
     exact divisibility `(a + m * p) % R = 0` and modular congruence
     `((a + m * p) / R) * R % p = a % p`.
   - `xor_swizzle_involution` & `xor_swizzle_col_bijective`:
     0-padding conflict-free SRAM bank swizzle `(c ^^^ r) ^^^ r = c` and bijection.
   - `wht_2pt_involution` & `wht_2pt_parseval`:
     0-mul Walsh-Hadamard butterfly exact involution & Parseval energy conservation.
3. **Pillar C — Dual-RNS Homomorphic PolyMAC, DBSP/IVC Bilinear Folding & Grothendieck K0**:
   - `polymac_homomorphic_additive` & `polymac_shard_order_independent`:
     exact additivity & shard-order independence of keyed PolyMAC over `Z_p`.
   - `bilinear_leibniz_is_ivc_folding` (& `r = 1` DBSP Leibniz corollary):
     `(a + r*da)*(b + r*db) = a*b + r*(a*db + da*b) + r*r*(da*db)`.
   - `grothendieck_k0_cow_homomorphism`:
     faithful group embedding of CoW refcount updates `(inc, dec)` into DBSP Z-set `Int`.
-/

namespace ZcvidCldsmAlgebra

/-! ## Section 1: Pillar A — Chamber-Conditioned Tropical-Ring DBSP -/

/-- Exact integer ReLU (tropical max-plus addition with 0). -/
def relu (z : Int) : Int :=
  if z ≥ 0 then z else 0

/--
**Theorem 1 (`tropical_dbsp_intrachamber_exact`)**:
If `σ ∈ {0, 1}`, Farkas chamber slack `s = (2*σ - 1)*z ≥ 0`, and the trial slack
`s + (2*σ - 1)*dz ≥ 0`, then the tropical ReLU update is a pure linear ring
homomorphism: `relu (z + dz) - relu z = σ * dz`.
-/
theorem tropical_dbsp_intrachamber_exact
    (σ z dz s : Int)
    (hσ : σ = 0 ∨ σ = 1)
    (hs_def : s = (2 * σ - 1) * z)
    (hs_nonneg : s ≥ 0)
    (htrial_nonneg : s + (2 * σ - 1) * dz ≥ 0) :
    relu (z + dz) - relu z = σ * dz := by
  rcases hσ with rfl | rfl
  · -- σ = 0: z ≤ 0 and z + dz ≤ 0
    unfold relu
    split <;> split <;> omega
  · -- σ = 1: z ≥ 0 and z + dz ≥ 0
    unfold relu
    split <;> split <;> omega

/--
**Theorem 2 (`tropical_dbsp_wall_crossing_0_to_1`)**:
When transitioning from inactive chamber `σ = 0` (`z ≤ 0`, `s = -z ≥ 0`) across
the tropical hyperplane (`s - dz < 0`), the new pre-activation is strictly positive,
the output hinge is `relu (z + dz) - relu z = dz - s = z + dz`, and the reflected
Farkas slack `s' = -(s - dz)` is strictly positive and equals `(2*1 - 1) * (z + dz)`.
-/
theorem tropical_dbsp_wall_crossing_0_to_1
    (z dz s : Int)
    (hs_def : s = (2 * (0 : Int) - 1) * z)
    (hs_nonneg : s ≥ 0)
    (hcross : s + (2 * (0 : Int) - 1) * dz < 0) :
    z + dz > 0 ∧
    relu (z + dz) = z + dz ∧
    relu (z + dz) - relu z = dz - s ∧
    -(s + (2 * (0 : Int) - 1) * dz) = (2 * (1 : Int) - 1) * (z + dz) ∧
    -(s + (2 * (0 : Int) - 1) * dz) > 0 := by
  unfold relu
  split <;> split <;> omega

/--
**Theorem 3 (`tropical_dbsp_wall_crossing_1_to_0`)**:
When transitioning from active chamber `σ = 1` (`z ≥ 0`, `s = z ≥ 0`) across
the tropical hyperplane (`s + dz < 0`), the new pre-activation is strictly negative,
the output hinge is `relu (z + dz) - relu z = -s`, and the reflected Farkas slack
`s' = -(s + dz)` is strictly positive and equals `(2*0 - 1) * (z + dz)`.
-/
theorem tropical_dbsp_wall_crossing_1_to_0
    (z dz s : Int)
    (hs_def : s = (2 * (1 : Int) - 1) * z)
    (hs_nonneg : s ≥ 0)
    (hcross : s + (2 * (1 : Int) - 1) * dz < 0) :
    z + dz < 0 ∧
    relu (z + dz) = 0 ∧
    relu (z + dz) - relu z = -s ∧
    -(s + (2 * (1 : Int) - 1) * dz) = (2 * (0 : Int) - 1) * (z + dz) ∧
    -(s + (2 * (1 : Int) - 1) * dz) > 0 := by
  unfold relu
  split <;> split <;> omega

/-! ## Section 2: Pillar B — Adelic 3-Place Silicon Arithmetic -/

/-- Exact polynomial identity underlying 2-adic Newton-Hensel quadratic lifting. -/
theorem hensel_residual_square (p inv : Int) :
    p * (inv * (2 - p * inv)) - 1 = -((p * inv - 1) * (p * inv - 1)) := by
  have h1 : p * (inv * (2 - p * inv)) = (p * inv) * (2 - p * inv) := by
    rw [Int.mul_assoc]
  rw [h1]
  have h2 : (p * inv) * (2 - p * inv) = (p * inv) * 2 - (p * inv) * (p * inv) :=
    Int.mul_sub (p * inv) 2 (p * inv)
  have h3 : (p * inv - 1) * (p * inv - 1) =
      (p * inv) * (p * inv) - (p * inv) * 1 - 1 * (p * inv - 1) := by
    rw [Int.sub_mul, Int.mul_sub]
  rw [h2, h3]
  omega

/--
**Theorem 4 (`adelic_hensel_newton_step`)**:
Exact quadratic Hensel lifting unifying Coprime SRAM Stride and Montgomery inverses:
if `m ∣ (p * inv - 1)` (i.e. `p * inv ≡ 1 [MOD m]`), then one Newton-Hensel step
`inv' = inv * (2 - p * inv)` satisfies `(m * m) ∣ (p * inv' - 1)`
(i.e. `p * inv' ≡ 1 [MOD m^2]`).
-/
theorem adelic_hensel_newton_step (p inv m : Int)
    (h : m ∣ (p * inv - 1)) :
    (m * m) ∣ (p * (inv * (2 - p * inv)) - 1) := by
  rcases h with ⟨k, hk⟩
  refine ⟨-(k * k), ?_⟩
  rw [hensel_residual_square, hk]
  have hmul : (m * k) * (m * k) = (m * m) * (k * k) := by
    calc
      (m * k) * (m * k) = m * (k * (m * k)) := Int.mul_assoc m k (m * k)
      _ = m * ((k * m) * k) := by rw [← Int.mul_assoc k m k]
      _ = m * ((m * k) * k) := by rw [Int.mul_comm k m]
      _ = m * (m * (k * k)) := by rw [Int.mul_assoc m k k]
      _ = (m * m) * (k * k) := (Int.mul_assoc m m (k * k)).symm
  rw [hmul, Int.mul_neg]

/-- Modular `%` form of `adelic_hensel_newton_step` for positive modulus `m > 0`. -/
theorem adelic_hensel_newton_step_mod (p inv m : Int)
    (hm : m > 0)
    (hmod : (p * inv - 1) % m = 0) :
    (p * (inv * (2 - p * inv)) - 1) % (m * m) = 0 := by
  have hdvd : m ∣ (p * inv - 1) := Int.dvd_of_emod_eq_zero hmod
  have hlift : (m * m) ∣ (p * (inv * (2 - p * inv)) - 1) :=
    adelic_hensel_newton_step p inv m hdvd
  have _ : m * m > 0 := Int.mul_pos hm hm
  exact Int.emod_eq_zero_of_dvd hlift

/--
**Theorem 5 (`montgomery_reduction_divisible`)**:
If `R ∣ (p * p_neg_inv + 1)` and `m = (a * p_neg_inv) % R` (with `R > 0`),
then `(a + m * p) % R = 0` — guaranteeing that `>> 32` is an exact division by `R`.
-/
theorem montgomery_reduction_divisible (a p R p_neg_inv : Int)
    (_hR : R > 0)
    (hinv : R ∣ (p * p_neg_inv + 1)) :
    (a + ((a * p_neg_inv) % R) * p) % R = 0 := by
  rcases hinv with ⟨k, hk⟩
  have hdivmod : a * p_neg_inv = R * ((a * p_neg_inv) / R) + (a * p_neg_inv) % R :=
    (Int.mul_ediv_add_emod (a * p_neg_inv) R).symm
  have hm_eq : (a * p_neg_inv) % R = a * p_neg_inv - R * ((a * p_neg_inv) / R) := by
    omega
  have hdvd : R ∣ (a + ((a * p_neg_inv) % R) * p) := by
    refine ⟨a * k - ((a * p_neg_inv) / R) * p, ?_⟩
    rw [hm_eq, Int.sub_mul]
    have h1 : (a * p_neg_inv) * p = a * (p * p_neg_inv) := by
      calc
        (a * p_neg_inv) * p = a * (p_neg_inv * p) := Int.mul_assoc a p_neg_inv p
        _ = a * (p * p_neg_inv) := by rw [Int.mul_comm p_neg_inv p]
    have h2 : a + a * (p * p_neg_inv) = a * (p * p_neg_inv + 1) := by
      rw [Int.mul_add, Int.mul_one, Int.add_comm]
    have h3 : a * (R * k) = R * (a * k) := by
      calc
        a * (R * k) = (a * R) * k := (Int.mul_assoc a R k).symm
        _ = (R * a) * k := by rw [Int.mul_comm a R]
        _ = R * (a * k) := Int.mul_assoc R a k
    have h4 : (R * ((a * p_neg_inv) / R)) * p = R * (((a * p_neg_inv) / R) * p) :=
      Int.mul_assoc R ((a * p_neg_inv) / R) p
    rw [h1, h4, Int.mul_sub]
    have h5 : a + (a * (p * p_neg_inv) - R * (((a * p_neg_inv) / R) * p)) =
        (a + a * (p * p_neg_inv)) - R * (((a * p_neg_inv) / R) * p) := by
      omega
    rw [h5, h2, hk, h3]
  exact Int.emod_eq_zero_of_dvd hdvd

/--
**Theorem 6 (`montgomery_reduction_congruent`)**:
Whenever `(a + m * p) % R = 0` (for `R > 0`), the reduced quotient `u = (a + m * p) / R`
satisfies exact modular congruence `u * R % p = a % p` (i.e. `u ≡ a * R^{-1} [MOD p]`).
-/
theorem montgomery_reduction_congruent (a m p R : Int)
    (_hR : R > 0)
    (hdiv : (a + m * p) % R = 0) :
    (((a + m * p) / R) * R) % p = a % p := by
  have hexact : R * ((a + m * p) / R) = a + m * p := by
    have h := Int.mul_ediv_add_emod (a + m * p) R
    rw [hdiv, Int.add_zero] at h
    exact h
  have hmul : ((a + m * p) / R) * R = a + m * p := by
    rw [Int.mul_comm, hexact]
  rw [hmul, Int.add_mul_emod_self_right]

/--
**Theorem 7 (`xor_swizzle_involution`)**:
0-padding SRAM XOR bank swizzling is an exact involution: `(c ^^^ r) ^^^ r = c`.
-/
theorem xor_swizzle_involution (c r : Nat) :
    (c ^^^ r) ^^^ r = c := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/--
**Theorem 8 (`xor_swizzle_col_bijective`)**:
For every row mask `r`, the column swizzle `c ↦ c ^^^ r` is both injective and
surjective (a conflict-free bijection on bank indices with 0 padding bytes).
-/
theorem xor_swizzle_col_bijective (r : Nat) :
    (∀ c1 c2 : Nat, c1 ^^^ r = c2 ^^^ r → c1 = c2) ∧
    (∀ y : Nat, ∃ c : Nat, c ^^^ r = y) := by
  constructor
  · intro c1 c2 h
    have h1 := congrArg (fun x => x ^^^ r) h
    simpa [xor_swizzle_involution] using h1
  · intro y
    exact ⟨y ^^^ r, xor_swizzle_involution y r⟩

/-- 2-point 0-mul Walsh-Hadamard butterfly. -/
def wht2 (a b : Int) : Int × Int :=
  (a + b, a - b)

/--
**Theorem 9 (`wht_2pt_involution`)**:
Applying the 0-mul 2-point Walsh-Hadamard butterfly twice yields exact scaling by 2:
`wht2 (wht2 a b) = (2 * a, 2 * b)`.
-/
theorem wht_2pt_involution (a b : Int) :
    let uv := wht2 a b
    wht2 uv.1 uv.2 = (2 * a, 2 * b) := by
  dsimp [wht2]
  apply Prod.ext <;> omega

/--
**Theorem 10 (`wht_2pt_parseval`)**:
Exact Parseval energy conservation for the 0-mul Walsh-Hadamard butterfly:
`(a + b)^2 + (a - b)^2 = 2 * (a^2 + b^2)`.
-/
theorem wht_2pt_parseval (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, h2]
  omega

/-! ## Section 3: Pillar C — Homomorphic PolyMAC, Bilinear Folding & Grothendieck K0 -/

/-- Exact integer polynomial evaluation `∑_j v[j] * k^j` (Horner order). -/
def polyEval (k : Int) : List Int → Int
  | []      => 0
  | x :: xs => x + k * polyEval k xs

/-- Pointwise vector addition on equal-length lists. -/
def vecAdd : List Int → List Int → List Int
  | [],      _       => []
  | _,       []      => []
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

/-- Exact integer linearity of `polyEval` under `vecAdd`. -/
theorem polyEval_vecAdd_exact (k : Int) :
    ∀ (a b : List Int), a.length = b.length →
      polyEval k (vecAdd a b) = polyEval k a + polyEval k b
  | [], [], _ => by simp [polyEval, vecAdd]
  | x :: xs, y :: ys, hlen => by
    simp only [List.length_cons] at hlen
    have htail : xs.length = ys.length := by omega
    have ih := polyEval_vecAdd_exact k xs ys htail
    simp only [vecAdd, polyEval, ih, Int.mul_add]
    omega
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/--
**Theorem 11 (`polymac_homomorphic_additive`)**:
Keyed PolyMAC evaluation over `Z_p` is an exact additive homomorphism:
`H_k(a + b) ≡ H_k(a) + H_k(b) (mod p)`.
-/
theorem polymac_homomorphic_additive (k p : Int) (a b : List Int)
    (hlen : a.length = b.length) :
    polyEval k (vecAdd a b) % p = (polyEval k a + polyEval k b) % p := by
  rw [polyEval_vecAdd_exact k a b hlen]

/-- Shifted shard evaluation at global offset `offset`: `k^offset * polyEval k shard`. -/
def polyShardEval (k : Int) (offset : Nat) (shard : List Int) : Int :=
  (k ^ offset) * polyEval k shard

/-- Exact split identity for `polyEval` across concatenation `s1 ++ s2`. -/
theorem polyEval_append (k : Int) :
    ∀ (s1 s2 : List Int),
      polyEval k (s1 ++ s2) = polyEval k s1 + (k ^ s1.length) * polyEval k s2
  | [], s2 => by
    simp [polyEval]
  | x :: xs, s2 => by
    have ih := polyEval_append k xs s2
    simp only [List.cons_append, polyEval, List.length_cons, ih, Int.mul_add]
    have hpow : k * (k ^ xs.length * polyEval k s2) =
        k ^ (xs.length + 1) * polyEval k s2 := by
      rw [← Int.mul_assoc]
      have hp : k * k ^ xs.length = k ^ (xs.length + 1) := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hp]
    rw [hpow]
    omega

/--
**Theorem 12 (`polymac_shard_order_independent`)**:
For any 3-way shard split `s1 ++ s2 ++ s3`, evaluating each shard independently at its
offset and accumulating tags in ANY order (e.g. `(tag(s3) + tag(s1)) + tag(s2)`)
equals the full PolyMAC `polyEval k (s1 ++ s2 ++ s3) % p` bit-for-bit.
-/
theorem polymac_shard_order_independent (k p : Int) (s1 s2 s3 : List Int) :
    polyEval k (s1 ++ s2 ++ s3) % p =
      ((polyShardEval k (s1.length + s2.length) s3 +
        polyShardEval k 0 s1) +
       polyShardEval k s1.length s2) % p := by
  have hsplit1 : polyEval k ((s1 ++ s2) ++ s3) =
      polyEval k (s1 ++ s2) + (k ^ (s1 ++ s2).length) * polyEval k s3 :=
    polyEval_append k (s1 ++ s2) s3
  have hsplit2 : polyEval k (s1 ++ s2) =
      polyEval k s1 + (k ^ s1.length) * polyEval k s2 :=
    polyEval_append k s1 s2
  have hlen : (s1 ++ s2).length = s1.length + s2.length := List.length_append
  rw [hsplit1, hsplit2, hlen]
  dsimp [polyShardEval]
  simp only [Int.pow_zero, Int.one_mul]
  have hcomm :
      (polyEval k s1 + k ^ s1.length * polyEval k s2) +
        k ^ (s1.length + s2.length) * polyEval k s3 =
      (k ^ (s1.length + s2.length) * polyEval k s3 + polyEval k s1) +
        k ^ s1.length * polyEval k s2 := by
    omega
  rw [hcomm]

/--
**Theorem 13 (`bilinear_leibniz_is_ivc_folding`)**:
Unified Bilinear Folding Identity bridging DBSP Incremental Joins (`r = 1`) and
Nova / LatticeFold IVC Folding (arbitrary Fiat-Shamir challenge `r`):
`(a + r*da)*(b + r*db) = a*b + r*(a*db + da*b) + r*r*(da*db)`.
-/
theorem bilinear_leibniz_is_ivc_folding (a da b db r : Int) :
    (a + r * da) * (b + r * db) =
      a * b + r * (a * db + da * b) + r * r * (da * db) := by
  have h1 : (a + r * da) * (b + r * db) =
      a * b + a * (r * db) + (r * da) * b + (r * da) * (r * db) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : a * (r * db) = r * (a * db) := by
    calc
      a * (r * db) = (a * r) * db := (Int.mul_assoc a r db).symm
      _ = (r * a) * db := by rw [Int.mul_comm a r]
      _ = r * (a * db) := Int.mul_assoc r a db
  have h3 : (r * da) * b = r * (da * b) := Int.mul_assoc r da b
  have h4 : (r * da) * (r * db) = r * r * (da * db) := by
    calc
      (r * da) * (r * db) = r * (da * (r * db)) := Int.mul_assoc r da (r * db)
      _ = r * ((da * r) * db) := by rw [← Int.mul_assoc da r db]
      _ = r * ((r * da) * db) := by rw [Int.mul_comm da r]
      _ = r * (r * (da * db)) := by rw [Int.mul_assoc r da db]
      _ = (r * r) * (da * db) := (Int.mul_assoc r r (da * db)).symm
  rw [h1, h2, h3, h4, Int.mul_add]
  omega

/-- Corollary (`r = 1`): exact DBSP Leibniz delta-join rule. -/
theorem bilinear_leibniz_r1_dbsp (a da b db : Int) :
    (a + da) * (b + db) - a * b = a * db + da * b + da * db := by
  have h := bilinear_leibniz_is_ivc_folding a da b db 1
  simp only [Int.one_mul] at h
  omega

/-- CoW refcount update pair `(inc, dec)` in the commutative monoid `Nat × Nat`. -/
structure CowRefDelta where
  inc : Nat
  dec : Nat

/-- Monoid addition of CoW refcount updates. -/
def cowAdd (x y : CowRefDelta) : CowRefDelta :=
  ⟨x.inc + y.inc, x.dec + y.dec⟩

/-- Grothendieck `K0` embedding of CoW refcount updates into DBSP Z-set group `Int`. -/
def grothendieckK0 (x : CowRefDelta) : Int :=
  (x.inc : Int) - (x.dec : Int)

/--
**Theorem 14 (`grothendieck_k0_cow_homomorphism`)**:
The map `φ(inc, dec) = (inc : Int) - (dec : Int)` is a faithful surjective monoid-to-group
homomorphism from CoW refcount updates into the DBSP Z-set group `Int`:
  1. Additive homomorphism: `φ(x + y) = φ(x) + φ(y)`
  2. Faithful equivalence kernel: `φ(x) = φ(y) ↔ x.inc + y.dec = y.inc + x.dec`
  3. Surjective onto `Int`: every DBSP Z-set weight `w : Int` is realized by a CoW delta.
-/
theorem grothendieck_k0_cow_homomorphism :
    (∀ x y : CowRefDelta,
      grothendieckK0 (cowAdd x y) = grothendieckK0 x + grothendieckK0 y) ∧
    (∀ x y : CowRefDelta,
      grothendieckK0 x = grothendieckK0 y ↔ x.inc + y.dec = y.inc + x.dec) ∧
    (∀ w : Int, ∃ x : CowRefDelta, grothendieckK0 x = w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    dsimp [grothendieckK0, cowAdd]
    omega
  · intro x y
    dsimp [grothendieckK0]
    omega
  · intro w
    by_cases hw : w ≥ 0
    · refine ⟨⟨w.toNat, 0⟩, ?_⟩
      dsimp [grothendieckK0]
      omega
    · refine ⟨⟨0, (-w).toNat⟩, ?_⟩
      dsimp [grothendieckK0]
      omega

end ZcvidCldsmAlgebra

#print axioms ZcvidCldsmAlgebra.tropical_dbsp_intrachamber_exact
#print axioms ZcvidCldsmAlgebra.tropical_dbsp_wall_crossing_0_to_1
#print axioms ZcvidCldsmAlgebra.tropical_dbsp_wall_crossing_1_to_0
#print axioms ZcvidCldsmAlgebra.adelic_hensel_newton_step
#print axioms ZcvidCldsmAlgebra.adelic_hensel_newton_step_mod
#print axioms ZcvidCldsmAlgebra.montgomery_reduction_divisible
#print axioms ZcvidCldsmAlgebra.montgomery_reduction_congruent
#print axioms ZcvidCldsmAlgebra.xor_swizzle_involution
#print axioms ZcvidCldsmAlgebra.xor_swizzle_col_bijective
#print axioms ZcvidCldsmAlgebra.wht_2pt_involution
#print axioms ZcvidCldsmAlgebra.wht_2pt_parseval
#print axioms ZcvidCldsmAlgebra.polymac_homomorphic_additive
#print axioms ZcvidCldsmAlgebra.polymac_shard_order_independent
#print axioms ZcvidCldsmAlgebra.bilinear_leibniz_is_ivc_folding
#print axioms ZcvidCldsmAlgebra.bilinear_leibniz_r1_dbsp
#print axioms ZcvidCldsmAlgebra.grothendieck_k0_cow_homomorphism
#print axioms ZcvidCldsmAlgebra.hensel_residual_square
#print axioms ZcvidCldsmAlgebra.polyEval_vecAdd_exact
#print axioms ZcvidCldsmAlgebra.polyEval_append
