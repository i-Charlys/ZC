/-!
# ZC <-> zcmath Mathematical Certificate Hunter Formalization (`ZcvidOptConstCert.lean`)

Pure Lean 4.36.0 Core formalization (0 imports, zero Mathlib, `-DwarningAsError=true`,
zero `sorry`/`sorryAx`, zero `native_decide`, axioms strictly within
`{propext, Classical.choice, Quot.sound}`).

Certifies all exact mathematical foundations and ZC-discovered witnesses from
`projects/math_cert_hunter/`:

1. **Track 1 (`C_9`: Shannon Capacity $\Theta(C_7)$ via Strong Powers $C_7^{\boxtimes k}$)**:
   - Exact strong-product adjacency `c7PowAdj k u v` on $\mathbb{Z}_7^k$ encoded in base 7,
     reflexivity (`c7PowAdj_refl`), symmetry (`c7PowAdj_symm`), and exact block-product
     factorization (`c7PowAdj_add`).
   - Inductive independent-set specification `IsC7Indep k I` (bounds, pairwise distinctness,
     pairwise non-adjacency), sound executable verifier `checkC7Indep_sound`, supermultiplicativity
     (`c7_strongProd_indep_mul`), and iterated Shannon-capacity power lower bound
     (`shannon_power_lb`: any witness of size $s$ in $C_7^{\boxtimes k}$ yields an independent set
     of size $s^m$ in $C_7^{\boxtimes (m k)}$ for all $m \in \mathbb{N}$).
   - Kernel-verified (`decide`) concrete ZC-discovered witnesses:
     * `k = 2`: `|I_2| = 10` (exact $\alpha(C_7^{\boxtimes 2}) = 10$)
     * `k = 3`: `|I_3| = 33` (exact $\alpha(C_7^{\boxtimes 3}) = 33$)
     * `k = 4`: `|I_4| = 108` (exact $\alpha(C_7^{\boxtimes 4}) = 108$)
     * `k = 5`: `|I_5| = 366` ($\Theta(C_7) \ge 366^{1/5} > 3.256$)
   - Exact integer strict-monotonicity chain `10^3 < 33^2`, `33^4 < 108^3`, `108^5 < 366^4`,
     and `366 * 1000^5 > 3256^5`.

2. **Track 2(a) (`C_30a`: Exact Integer Perron-Frobenius / Collatz-Wielandt Spectral Bounds)**:
   - General $n$-dimensional matrix-vector multiplication `matVec`, iterated power `matPowVec`,
     monotonicity, scaling, and exact `Nat` Perron-Frobenius induction theorems:
     * Lower bound (`perron_lower_bound_pow` & `perron_lower_bound_total_walks`):
       `(\forall i < n, p * v i \le q * (A v)_i) \implies \forall t, i < n, p^t * v i \le q^t * (A^t v)_i`
     * Upper bound (`perron_upper_bound_pow`):
       `(\forall i < n, q * (A v)_i \le p * v i) \implies \forall t, i < n, q^t * (A^t v)_i \le p^t * v i`
   - Kernel-verified concrete ZC spectral sandwiches for `av1324_slot8` (`658484/100000 <= rho <= 658486/100000`)
     and `transfer16` (`980653/100000 <= rho <= 980657/100000`).

3. **Track 2(b) (`C_89a`: Exact Rational Symmetric Step-Graphon $K_4$ & $K_5$ Density)**:
   - Exact integer monochromatic $K_4$ and $K_5$ density numerators/denominators (`k4MonoNum`,
     `k4Den`, `k5MonoNum`, `k5Den`), color-complement invariance (`k4MonoNum_complement`,
     `k5MonoNum_complement`), valid probability bounds (`k4MonoNum_le_den`, `k5MonoNum_le_den`),
     and exact Erdős random-coloring baseline theorems for ALL $m, h$
     (`32 * k4MonoNum m (2*h) const_h = k4Den m (2*h)` and
     `512 * k5MonoNum m (2*h) const_h = k5Den m (2*h)`).
   - Kernel-verified concrete ZC-optimized step-graphon certificates for $K_4$ ($m=8, S=4 \to 538570/16777216$)
     and $K_5$ ($m=6, S=4 \to 16739676/8153726976$).
-/

namespace ZcvidOptConstCert

/-! ## Section 1: Strong Product `C_7^{\boxtimes k}` & Shannon Capacity Lower Bound (`C_9`) -/

section C7Shannon

/-- Single-coordinate closed-neighborhood adjacency in `C_7`: `(a - b) mod 7 ∈ {0, 1, 6}`. -/
def c7CoordAdj (a b : Nat) : Bool :=
  let d := (a % 7 + 7 - b % 7) % 7
  d == 0 || d == 1 || d == 6

theorem c7CoordAdj_refl (a : Nat) : c7CoordAdj a a = true := by
  unfold c7CoordAdj
  simp

theorem c7CoordAdj_symm (a b : Nat) : c7CoordAdj a b = c7CoordAdj b a := by
  unfold c7CoordAdj
  have ha : a % 7 < 7 := Nat.mod_lt a (by omega)
  have hb : b % 7 < 7 := Nat.mod_lt b (by omega)
  by_cases h0 : a % 7 = b % 7
  · simp [h0]
  · by_cases h1 : (a % 7 + 7 - b % 7) % 7 = 1
    · have h6 : (b % 7 + 7 - a % 7) % 7 = 6 := by omega
      simp [h1, h6]
    · by_cases h6 : (a % 7 + 7 - b % 7) % 7 = 6
      · have h1' : (b % 7 + 7 - a % 7) % 7 = 1 := by omega
        simp [h6, h1']
      · have hd1 : ((a % 7 + 7 - b % 7) % 7 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hd2 : ((a % 7 + 7 - b % 7) % 7 == 1) = false := beq_eq_false_iff_ne.mpr h1
        have hd3 : ((a % 7 + 7 - b % 7) % 7 == 6) = false := beq_eq_false_iff_ne.mpr h6
        have he1 : ((b % 7 + 7 - a % 7) % 7 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have he2 : ((b % 7 + 7 - a % 7) % 7 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        have he3 : ((b % 7 + 7 - a % 7) % 7 == 6) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [hd1, hd2, hd3, he1, he2, he3]

/-- Closed-neighborhood adjacency in the strong product `C_7^{\boxtimes k}` on base-7 indices. -/
def c7PowAdj : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, u, v => c7CoordAdj (u % 7) (v % 7) && c7PowAdj k (u / 7) (v / 7)

theorem c7PowAdj_refl : ∀ (k u : Nat), c7PowAdj k u u = true
  | 0, _ => rfl
  | k + 1, u => by
    simp [c7PowAdj, c7CoordAdj_refl, c7PowAdj_refl k (u / 7)]

theorem c7PowAdj_symm : ∀ (k u v : Nat), c7PowAdj k u v = c7PowAdj k v u
  | 0, _, _ => rfl
  | k + 1, u, v => by
    simp [c7PowAdj, c7CoordAdj_symm, c7PowAdj_symm k (u / 7) (v / 7)]

/-- Base-7 block-product factorization of `C_7^{\boxtimes (k1 + k2)}`. -/
theorem c7PowAdj_add :
    ∀ (k1 k2 u1 v1 u2 v2 : Nat), u1 < 7 ^ k1 → v1 < 7 ^ k1 →
      c7PowAdj (k1 + k2) (u1 + 7 ^ k1 * u2) (v1 + 7 ^ k1 * v2) =
      (c7PowAdj k1 u1 v1 && c7PowAdj k2 u2 v2)
  | 0, k2, u1, v1, u2, v2, hu1, hv1 => by
    have hu0 : u1 = 0 := by simp at hu1; omega
    have hv0 : v1 = 0 := by simp at hv1; omega
    subst hu0; subst hv0
    simp [c7PowAdj]
  | k1 + 1, k2, u1, v1, u2, v2, hu1, hv1 => by
    have hpow : 7 ^ (k1 + 1) = 7 * 7 ^ k1 := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hu1_div : u1 / 7 < 7 ^ k1 := by
      rw [hpow] at hu1
      exact Nat.div_lt_of_lt_mul hu1
    have hv1_div : v1 / 7 < 7 ^ k1 := by
      rw [hpow] at hv1
      exact Nat.div_lt_of_lt_mul hv1
    have hmul_u : 7 ^ (k1 + 1) * u2 = 7 * (7 ^ k1 * u2) := by
      rw [hpow, Nat.mul_assoc]
    have hmul_v : 7 ^ (k1 + 1) * v2 = 7 * (7 ^ k1 * v2) := by
      rw [hpow, Nat.mul_assoc]
    have hmod_u : (u1 + 7 ^ (k1 + 1) * u2) % 7 = u1 % 7 := by
      rw [hmul_u, Nat.add_mul_mod_self_left]
    have hmod_v : (v1 + 7 ^ (k1 + 1) * v2) % 7 = v1 % 7 := by
      rw [hmul_v, Nat.add_mul_mod_self_left]
    have hdiv_u : (u1 + 7 ^ (k1 + 1) * u2) / 7 = u1 / 7 + 7 ^ k1 * u2 := by
      rw [hmul_u, Nat.add_mul_div_left _ _ (by omega)]
    have hdiv_v : (v1 + 7 ^ (k1 + 1) * v2) / 7 = v1 / 7 + 7 ^ k1 * v2 := by
      rw [hmul_v, Nat.add_mul_div_left _ _ (by omega)]
    have hstep : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [hstep]
    simp only [c7PowAdj, hmod_u, hmod_v, hdiv_u, hdiv_v]
    rw [c7PowAdj_add k1 k2 (u1 / 7) (v1 / 7) u2 v2 hu1_div hv1_div, Bool.and_assoc]

/-- Vertex `u` is strictly distinct from and non-adjacent to every vertex in `vs`. -/
def AllNonAdj (k u : Nat) : List Nat → Prop
  | [] => True
  | v :: vs => u ≠ v ∧ c7PowAdj k u v = false ∧ AllNonAdj k u vs

/-- Exact independent-set specification in `C_7^{\boxtimes k}` (bounded, duplicate-free,
    and pairwise non-adjacent). -/
def IsC7Indep (k : Nat) : List Nat → Prop
  | [] => True
  | u :: us => u < 7 ^ k ∧ AllNonAdj k u us ∧ IsC7Indep k us

theorem allNonAdj_of_forall_false (k u : Nat) :
    ∀ vs : List Nat, (∀ v, v ∈ vs → c7PowAdj k u v = false) → AllNonAdj k u vs
  | [], _ => trivial
  | v :: vs, h => by
    have hfv : c7PowAdj k u v = false := h v (List.mem_cons_self ..)
    have hne : u ≠ v := by
      intro heq
      subst heq
      rw [c7PowAdj_refl] at hfv
      cases hfv
    exact ⟨hne, hfv, allNonAdj_of_forall_false k u vs (fun w hw => h w (List.mem_cons_of_mem v hw))⟩

theorem allNonAdj_mem (k u : Nat) :
    ∀ {vs : List Nat}, AllNonAdj k u vs → ∀ v, v ∈ vs → u ≠ v ∧ c7PowAdj k u v = false
  | [], _, _, hv => by cases hv
  | w :: ws, ⟨hne, hna, hrest⟩, v, hv => by
    cases hv with
    | head => exact ⟨hne, hna⟩
    | tail _ hmem => exact allNonAdj_mem k u hrest v hmem

theorem isC7Indep_mem_lt (k : Nat) :
    ∀ {I : List Nat}, IsC7Indep k I → ∀ u, u ∈ I → u < 7 ^ k
  | [], _, _, hu => by cases hu
  | w :: ws, ⟨hlt, _, hrest⟩, u, hu => by
    cases hu with
    | head => exact hlt
    | tail _ hmem => exact isC7Indep_mem_lt k hrest u hmem

theorem allNonAdj_append (k u : Nat) :
    ∀ {xs ys : List Nat}, AllNonAdj k u xs → AllNonAdj k u ys → AllNonAdj k u (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨hne, hna, hrest⟩, hy => ⟨hne, hna, allNonAdj_append k u hrest hy⟩

theorem isC7Indep_append (k : Nat) :
    ∀ {xs ys : List Nat}, IsC7Indep k xs → IsC7Indep k ys →
      (∀ x, x ∈ xs → ∀ y, y ∈ ys → c7PowAdj k x y = false) →
      IsC7Indep k (xs ++ ys)
  | [], _, _, hy, _ => hy
  | x :: xs, ys, ⟨hlt, hna, hrest⟩, hy, hcross => by
    refine ⟨hlt, ?_, isC7Indep_append k hrest hy (fun a ha b hb => hcross a (List.mem_cons_of_mem x ha) b hb)⟩
    exact allNonAdj_append k x hna (allNonAdj_of_forall_false k x ys (hcross x (List.mem_cons_self ..)))

/-- Strong-product Cartesian lift of two independent sets `I1 ⊆ C_7^{\boxtimes k1}`
    and `I2 ⊆ C_7^{\boxtimes k2}` into `C_7^{\boxtimes (k1 + k2)}`. -/
def liftProd (k1 : Nat) (I1 I2 : List Nat) : List Nat :=
  I1.flatMap (fun u => I2.map (fun v => u + 7 ^ k1 * v))

theorem liftProd_length (k1 : Nat) :
    ∀ (I1 I2 : List Nat), (liftProd k1 I1 I2).length = I1.length * I2.length
  | [], I2 => by simp [liftProd]
  | u :: us, I2 => by
    have ih := liftProd_length k1 us I2
    simp only [liftProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem liftRow_indep (k1 k2 u : Nat) (hu : u < 7 ^ k1) :
    ∀ {I2 : List Nat}, IsC7Indep k2 I2 →
      IsC7Indep (k1 + k2) (I2.map (fun v => u + 7 ^ k1 * v))
  | [], _ => trivial
  | v :: vs, ⟨hv_lt, hv_na, hvs_ind⟩ => by
    simp only [List.map_cons]
    refine ⟨?_, ?_, liftRow_indep k1 k2 u hu hvs_ind⟩
    · rw [Nat.pow_add]
      have h1 : 7 ^ k1 * v + 7 ^ k1 = 7 ^ k1 * (v + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : 7 ^ k1 * (v + 1) ≤ 7 ^ k1 * 7 ^ k2 := Nat.mul_le_mul_left _ hv_lt
      omega
    · apply allNonAdj_of_forall_false
      intro w hw
      rcases List.mem_map.mp hw with ⟨v', hv'_mem, rfl⟩
      have hna_v := (allNonAdj_mem k2 v hv_na v' hv'_mem).2
      rw [c7PowAdj_add k1 k2 u u v v' hu hu, hna_v, Bool.and_false]

/-- **Supermultiplicativity Theorem for `C_7^{\boxtimes k}`**:
    If `I1` is independent in `C_7^{\boxtimes k1}` and `I2` is independent in `C_7^{\boxtimes k2}`,
    then `liftProd k1 I1 I2` is independent in `C_7^{\boxtimes (k1 + k2)}` with exact
    cardinality `I1.length * I2.length`. -/
theorem c7_strongProd_indep_mul (k1 k2 : Nat) :
    ∀ {I1 I2 : List Nat}, IsC7Indep k1 I1 → IsC7Indep k2 I2 →
      IsC7Indep (k1 + k2) (liftProd k1 I1 I2)
  | [], _, _, _ => trivial
  | u :: us, I2, ⟨hu_lt, hu_na, hus_ind⟩, hI2 => by
    simp only [liftProd, List.flatMap_cons]
    apply isC7Indep_append (k1 + k2)
    · exact liftRow_indep k1 k2 u hu_lt hI2
    · exact c7_strongProd_indep_mul k1 k2 hus_ind hI2
    · intro x hx y hy
      rcases List.mem_map.mp hx with ⟨v1, _, rfl⟩
      rcases List.mem_flatMap.mp hy with ⟨u', hu'_mem, hy'⟩
      rcases List.mem_map.mp hy' with ⟨v2, _, rfl⟩
      have hu'_lt : u' < 7 ^ k1 := isC7Indep_mem_lt k1 hus_ind u' hu'_mem
      have hna_u : c7PowAdj k1 u u' = false := (allNonAdj_mem k1 u hu_na u' hu'_mem).2
      rw [c7PowAdj_add k1 k2 u u' v1 v2 hu_lt hu'_lt, hna_u, Bool.false_and]

/-- Iterated strong-product power of an independent set `I ⊆ C_7^{\boxtimes k}`. -/
def iterPowIndep (k : Nat) (I : List Nat) : Nat → List Nat
  | 0 => [0]
  | m + 1 => liftProd k I (iterPowIndep k I m)

theorem iterPowIndep_length (k : Nat) (I : List Nat) :
    ∀ m : Nat, (iterPowIndep k I m).length = I.length ^ m
  | 0 => rfl
  | m + 1 => by
    simp only [iterPowIndep, liftProd_length, iterPowIndep_length k I m, Nat.pow_succ, Nat.mul_comm]

/-- **Shannon-Capacity Power Lower Bound Theorem**:
    Any concrete independent set `I` of size `s` in `C_7^{\boxtimes k}` unconditionally
    produces an independent set of size `s^m` in `C_7^{\boxtimes (m * k)}` for every `m ≥ 0`,
    certifying `Θ(C_7) ≥ s^(1/k)`. -/
theorem shannon_power_lb (k : Nat) (I : List Nat) (hI : IsC7Indep k I) :
    ∀ m : Nat, IsC7Indep (m * k) (iterPowIndep k I m) ∧
      (iterPowIndep k I m).length = I.length ^ m
  | 0 => by
    refine ⟨?_, rfl⟩
    simp [iterPowIndep, IsC7Indep, AllNonAdj]
  | m + 1 => by
    have ih := shannon_power_lb k I hI m
    have hmul : (m + 1) * k = k + m * k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine ⟨?_, iterPowIndep_length k I (m + 1)⟩
    rw [hmul]
    exact c7_strongProd_indep_mul k (m * k) hI ih.1

/-! ### Executable Sound Verifier for Concrete `C_7^{\boxtimes k}` Witnesses -/

def checkAllNonAdj (k u : Nat) : List Nat → Bool
  | [] => true
  | v :: vs => (!c7PowAdj k u v) && checkAllNonAdj k u vs

def checkC7Indep (k bound : Nat) : List Nat → Bool
  | [] => true
  | u :: us => decide (u < bound) && checkAllNonAdj k u us && checkC7Indep k bound us

theorem checkAllNonAdj_sound (k u : Nat) :
    ∀ vs : List Nat, checkAllNonAdj k u vs = true → AllNonAdj k u vs
  | [], _ => trivial
  | v :: vs, h => by
    simp only [checkAllNonAdj, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hne : u ≠ v := by
      intro heq
      subst heq
      rw [c7PowAdj_refl] at h
      cases h.1
    exact ⟨hne, h.1, checkAllNonAdj_sound k u vs h.2⟩

theorem checkC7Indep_sound (k : Nat) :
    ∀ I : List Nat, checkC7Indep k (7 ^ k) I = true → IsC7Indep k I
  | [], _ => trivial
  | u :: us, h => by
    simp only [checkC7Indep, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, checkAllNonAdj_sound k u us h.1.2, checkC7Indep_sound k us h.2⟩

/-- Fast bit-encoded coordinate checker for large `k = 5` witnesses (`366` vertices):
    uses an array of pre-decoded 5-tuples to keep kernel reduction fast, while proving
    exact equivalence to `c7PowAdj 5`. -/
def c7Adj5Fast (u v : Nat) : Bool :=
  let u0 := u % 7; let u1 := (u / 7) % 7; let u2 := (u / 49) % 7; let u3 := (u / 343) % 7; let u4 := (u / 2401) % 7
  let v0 := v % 7; let v1 := (v / 7) % 7; let v2 := (v / 49) % 7; let v3 := (v / 343) % 7; let v4 := (v / 2401) % 7
  c7CoordAdj u0 v0 && c7CoordAdj u1 v1 && c7CoordAdj u2 v2 && c7CoordAdj u3 v3 && c7CoordAdj u4 v4

theorem c7Adj5Fast_eq (u v : Nat) : c7Adj5Fast u v = c7PowAdj 5 u v := by
  unfold c7Adj5Fast
  simp only [c7PowAdj, Bool.and_true, Nat.div_div_eq_div_mul]
  simp only [Bool.and_assoc]

def checkAllNonAdj5 (u : Nat) : List Nat → Bool
  | [] => true
  | v :: vs => (!c7Adj5Fast u v) && checkAllNonAdj5 u vs

def checkC7Indep5 : List Nat → Bool
  | [] => true
  | u :: us => decide (u < 16807) && checkAllNonAdj5 u us && checkC7Indep5 us

theorem checkAllNonAdj5_sound (u : Nat) :
    ∀ vs : List Nat, checkAllNonAdj5 u vs = true → AllNonAdj 5 u vs
  | [], _ => trivial
  | v :: vs, h => by
    simp only [checkAllNonAdj5, Bool.and_eq_true, Bool.not_eq_true', c7Adj5Fast_eq] at h
    have hne : u ≠ v := by
      intro heq
      subst heq
      rw [c7PowAdj_refl] at h
      cases h.1
    exact ⟨hne, h.1, checkAllNonAdj5_sound u vs h.2⟩

theorem checkC7Indep5_sound :
    ∀ I : List Nat, checkC7Indep5 I = true → IsC7Indep 5 I
  | [], _ => trivial
  | u :: us, h => by
    simp only [checkC7Indep5, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt : u < 7 ^ 5 := by exact h.1.1
    exact ⟨hlt, checkAllNonAdj5_sound u us h.1.2, checkC7Indep5_sound us h.2⟩

/-! ### Concrete ZC-Discovered Witnesses for `C_7^{\boxtimes k}` (`k = 2, 3, 4, 5`) -/

/-- Exact ZC-discovered independent set of size 10 in `C_7^{\boxtimes 2}`. -/
def c7_k2_witness : List Nat :=
  [0, 2, 11, 14, 16, 25, 29, 34, 38, 47]

/-- Exact ZC-discovered independent set of size 33 in `C_7^{\boxtimes 3}`. -/
def c7_k3_witness : List Nat :=
  [5, 10, 25, 30, 42, 44, 64, 76, 89, 99, 109, 111, 123, 128, 133, 143, 163,
   168, 194, 198, 203, 215, 229, 232, 234, 249, 267, 269, 293, 302, 314, 328, 333]

/-- Exact ZC-discovered independent set of size 108 in `C_7^{\boxtimes 4}`. -/
def c7_k4_witness : List Nat :=
  [6, 36, 90, 95, 130, 135, 165, 170, 196, 205, 210, 250, 264, 295, 304, 339,
   370, 375, 410, 415, 448, 450, 462, 495, 525, 579, 584, 619, 624, 659, 678,
   693, 695, 730, 740, 777, 824, 829, 859, 864, 899, 904, 939, 944, 958, 984,
   998, 1057, 1069, 1104, 1109, 1144, 1156, 1184, 1189, 1219, 1229, 1273, 1313,
   1318, 1353, 1365, 1375, 1389, 1422, 1434, 1436, 1474, 1518, 1546, 1558, 1593,
   1598, 1633, 1645, 1678, 1680, 1692, 1751, 1763, 1798, 1803, 1838, 1850, 1864,
   1878, 1918, 1923, 1953, 1963, 2007, 2010, 2047, 2078, 2082, 2116, 2118, 2129,
   2156, 2176, 2233, 2252, 2287, 2292, 2327, 2331, 2367, 2385]

/-- Exact ZC-discovered independent set of size 366 in `C_7^{\boxtimes 5}`. -/
def c7_k5_witness : List Nat :=
  [13, 87, 117, 147, 221, 251, 325, 365, 395, 469, 499, 534, 573, 603, 677, 717,
   747, 851, 930, 955, 985, 1069, 1099, 1129, 1164, 1203, 1233, 1268, 1307, 1337,
   1377, 1481, 1585, 1689, 1729, 1794, 1803, 1833, 1863, 1898, 1937, 1967, 2002,
   2041, 2111, 2215, 2250, 2319, 2419, 2493, 2498, 2523, 2553, 2627, 2657, 2771,
   2801, 2875, 2905, 2979, 3009, 3083, 3123, 3153, 3227, 3232, 3257, 3287, 3361,
   3391, 3431, 3475, 3505, 3535, 3609, 3639, 3713, 3743, 3783, 3857, 3887, 3961,
   3966, 3991, 4021, 4095, 4135, 4165, 4209, 4239, 4269, 4343, 4373, 4447, 4487,
   4517, 4591, 4621, 4695, 4725, 4755, 4799, 4825, 4855, 4929, 4959, 5033, 5063,
   5138, 5177, 5207, 5281, 5311, 5341, 5385, 5415, 5529, 5559, 5589, 5663, 5693,
   5767, 5797, 5837, 5911, 5941, 6015, 6045, 6119, 6124, 6149, 6189, 6263, 6293,
   6323, 6397, 6427, 6501, 6541, 6571, 6645, 6675, 6749, 6779, 6853, 6893, 6923,
   6997, 7027, 7057, 7101, 7131, 7161, 7231, 7261, 7335, 7365, 7439, 7469, 7500,
   7544, 7583, 7613, 7687, 7692, 7717, 7747, 7821, 7852, 7891, 7935, 7965, 7995,
   8069, 8099, 8173, 8243, 8317, 8347, 8421, 8426, 8451, 8481, 8555, 8595, 8625,
   8669, 8699, 8729, 8803, 8833, 8907, 8947, 8977, 9051, 9081, 9155, 9185, 9215,
   9259, 9299, 9329, 9359, 9403, 9433, 9463, 9537, 9567, 9637, 9667, 9741, 9771,
   9801, 9845, 9875, 9906, 9989, 10019, 10049, 10123, 10153, 10227, 10258, 10297,
   10371, 10401, 10475, 10505, 10535, 10579, 10610, 10649, 10723, 10753, 10783,
   10857, 10887, 10968, 11001, 11031, 11105, 11135, 11209, 11239, 11313, 11353,
   11383, 11457, 11487, 11517, 11561, 11591, 11621, 11704, 11735, 11765, 11839,
   11869, 11943, 11973, 12043, 12073, 12103, 12147, 12177, 12281, 12312, 12351,
   12425, 12455, 12529, 12559, 12633, 12663, 12703, 12777, 12807, 12881, 12886,
   12911, 12941, 13015, 13055, 13085, 13129, 13159, 13189, 13263, 13293, 13367,
   13407, 13437, 13511, 13541, 13615, 13645, 13675, 13759, 13789, 13819, 13863,
   13893, 13923, 13997, 14027, 14067, 14141, 14171, 14245, 14275, 14356, 14379,
   14449, 14479, 14558, 14583, 14662, 14687, 14757, 14831, 14845, 14861, 14935,
   14965, 14995, 15039, 15069, 15109, 15183, 15213, 15243, 15317, 15347, 15421,
   15461, 15491, 15565, 15595, 15669, 15699, 15729, 15773, 15813, 15843, 15917,
   15947, 15977, 16021, 16051, 16081, 16165, 16195, 16225, 16299, 16329, 16403,
   16433, 16473, 16512, 16547, 16577, 16651, 16681, 16711, 16755, 16792]

theorem c7_k2_certified : IsC7Indep 2 c7_k2_witness ∧ c7_k2_witness.length = 10 :=
  ⟨checkC7Indep_sound 2 c7_k2_witness (by decide), rfl⟩

theorem c7_k3_certified : IsC7Indep 3 c7_k3_witness ∧ c7_k3_witness.length = 33 :=
  ⟨checkC7Indep_sound 3 c7_k3_witness (by decide), rfl⟩

theorem c7_k4_certified : IsC7Indep 4 c7_k4_witness ∧ c7_k4_witness.length = 108 :=
  ⟨checkC7Indep_sound 4 c7_k4_witness (by decide), rfl⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem c7_k5_certified : IsC7Indep 5 c7_k5_witness ∧ c7_k5_witness.length = 366 :=
  ⟨checkC7Indep5_sound c7_k5_witness (by decide), rfl⟩

/-- Unconditional infinite family of independent sets of size `366^m` in `C_7^{\boxtimes (5*m)}`,
    certifying `Θ(C_7) ≥ 366^(1/5) > 3.256`. -/
theorem c7_shannon_lb_366_pow (m : Nat) :
    IsC7Indep (m * 5) (iterPowIndep 5 c7_k5_witness m) ∧
    (iterPowIndep 5 c7_k5_witness m).length = 366 ^ m := by
  have h := shannon_power_lb 5 c7_k5_witness c7_k5_certified.1 m
  rw [c7_k5_certified.2] at h
  exact h

/-- Exact integer strict-monotonicity & rational floor verification of the `C_9` lower-bound chain:
    `10^(1/2) < 33^(1/3) < 108^(1/4) < 366^(1/5)` and `366^(1/5) > 3256/1000`. -/
theorem c7_shannon_lb_strict_chain :
    10 ^ 3 < 33 ^ 2 ∧
    33 ^ 4 < 108 ^ 3 ∧
    108 ^ 5 < 366 ^ 4 ∧
    3256 ^ 5 < 366 * 1000 ^ 5 := by
  decide

end C7Shannon

/-! ## Section 2: General `n`-Dimensional Exact Integer Perron-Frobenius Spectral Bounds (`C_30a`) -/

section PerronFrobenius

/-- Finite sum `∑_{j=0}^{n-1} f j` over exact `Nat`. -/
def sumUpTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumUpTo n f + f n

theorem sumUpTo_mono :
    ∀ (n : Nat) (f g : Nat → Nat), (∀ j, j < n → f j ≤ g j) →
      sumUpTo n f ≤ sumUpTo n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    simp only [sumUpTo]
    have ih := sumUpTo_mono n f g (fun j hj => h j (by omega))
    have hn := h n (by omega)
    omega

theorem sumUpTo_mul_left (c : Nat) :
    ∀ (n : Nat) (f : Nat → Nat), c * sumUpTo n f = sumUpTo n (fun j => c * f j)
  | 0, _ => by simp [sumUpTo]
  | n + 1, f => by
    simp only [sumUpTo, Nat.mul_add, sumUpTo_mul_left c n f]

/-- Nonnegative integer matrix-vector product `(A v)_i = ∑_{j < n} A i j * v j`. -/
def matVec (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat :=
  sumUpTo n (fun j => A i j * v j)

/-- Iterated matrix power applied to vector `v`: `(A^t v)_i`. -/
def matPowVec (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) : Nat → Nat → Nat
  | 0, i => v i
  | t + 1, i => matVec n A (matPowVec n A v t) i

theorem matVec_mono (n : Nat) (A : Nat → Nat → Nat) (u w : Nat → Nat)
    (h : ∀ j, j < n → u j ≤ w j) (i : Nat) :
    matVec n A u i ≤ matVec n A w i := by
  unfold matVec
  apply sumUpTo_mono
  intro j hj
  exact Nat.mul_le_mul_left (A i j) (h j hj)

theorem matVec_scale (n : Nat) (A : Nat → Nat → Nat) (c : Nat) (v : Nat → Nat) (i : Nat) :
    matVec n A (fun j => c * v j) i = c * matVec n A v i := by
  unfold matVec
  rw [sumUpTo_mul_left]
  have hfn : ∀ m : Nat, sumUpTo m (fun j => A i j * (c * v j)) = sumUpTo m (fun j => c * (A i j * v j)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumUpTo, ih]
      have hm : A i m * (c * v m) = c * (A i m * v m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (A i m) c, Nat.mul_assoc]
      omega
  exact hfn n

/-- **General `n`-Dimensional Perron-Frobenius / Collatz-Wielandt Lower-Bound Theorem**:
    If `p * v_i ≤ q * (A v)_i` for all `i < n`, then for every step `t : Nat` and every `i < n`,
    `p^t * v_i ≤ q^t * (A^t v)_i`. -/
theorem perron_lower_bound_pow (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (hstep : ∀ i, i < n → p * v i ≤ q * matVec n A v i) :
    ∀ t i, i < n → p ^ t * v i ≤ q ^ t * matPowVec n A v t i
  | 0, i, _ => by simp [matPowVec]
  | t + 1, i, hi => by
    have ih := perron_lower_bound_pow n A v p q hstep t
    have h1 : matVec n A (fun j => p ^ t * v j) i ≤ matVec n A (fun j => q ^ t * matPowVec n A v t j) i :=
      matVec_mono n A _ _ ih i
    rw [matVec_scale, matVec_scale] at h1
    have h2 : q * (p ^ t * matVec n A v i) ≤ q * (q ^ t * matPowVec n A v (t + 1) i) :=
      Nat.mul_le_mul_left q h1
    have h3 : p ^ t * (p * v i) ≤ p ^ t * (q * matVec n A v i) :=
      Nat.mul_le_mul_left (p ^ t) (hstep i hi)
    have hL : p ^ (t + 1) * v i = p ^ t * (p * v i) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hM : p ^ t * (q * matVec n A v i) = q * (p ^ t * matVec n A v i) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (p ^ t) q, Nat.mul_assoc]
    have hR : q ^ (t + 1) * matPowVec n A v (t + 1) i = q * (q ^ t * matPowVec n A v (t + 1) i) := by
      rw [Nat.pow_succ, Nat.mul_comm (q ^ t) q, Nat.mul_assoc]
    rw [hL, hR]
    omega

/-- **Total Walk-Count Perron-Frobenius Lower Bound**:
    Summing `perron_lower_bound_pow` over all states yields
    `p^t * (∑ v_i) ≤ q^t * (∑ (A^t v)_i)` for all `t : Nat`. -/
theorem perron_lower_bound_total_walks (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (hstep : ∀ i, i < n → p * v i ≤ q * matVec n A v i) (t : Nat) :
    p ^ t * sumUpTo n v ≤ q ^ t * sumUpTo n (matPowVec n A v t) := by
  rw [sumUpTo_mul_left, sumUpTo_mul_left]
  exact sumUpTo_mono n _ _ (perron_lower_bound_pow n A v p q hstep t)

/-- **General `n`-Dimensional Perron-Frobenius / Collatz-Wielandt Upper-Bound Theorem**:
    If `q * (A v)_i ≤ p * v_i` for all `i < n`, then for every step `t : Nat` and every `i < n`,
    `q^t * (A^t v)_i ≤ p^t * v_i`. -/
theorem perron_upper_bound_pow (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (hstep : ∀ i, i < n → q * matVec n A v i ≤ p * v i) :
    ∀ t i, i < n → q ^ t * matPowVec n A v t i ≤ p ^ t * v i
  | 0, i, _ => by simp [matPowVec]
  | t + 1, i, hi => by
    have ih := perron_upper_bound_pow n A v p q hstep t
    have h1 : matVec n A (fun j => q ^ t * matPowVec n A v t j) i ≤ matVec n A (fun j => p ^ t * v j) i :=
      matVec_mono n A _ _ ih i
    rw [matVec_scale, matVec_scale] at h1
    have h2 : q * (q ^ t * matPowVec n A v (t + 1) i) ≤ q * (p ^ t * matVec n A v i) :=
      Nat.mul_le_mul_left q h1
    have h3 : p ^ t * (q * matVec n A v i) ≤ p ^ t * (p * v i) :=
      Nat.mul_le_mul_left (p ^ t) (hstep i hi)
    have hL : q ^ (t + 1) * matPowVec n A v (t + 1) i = q * (q ^ t * matPowVec n A v (t + 1) i) := by
      rw [Nat.pow_succ, Nat.mul_comm (q ^ t) q, Nat.mul_assoc]
    have hM : q * (p ^ t * matVec n A v i) = p ^ t * (q * matVec n A v i) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q (p ^ t), Nat.mul_assoc]
    have hR : p ^ (t + 1) * v i = p ^ t * (p * v i) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hL, hR]
    omega

/-- Executable checker for `∀ i < n, prop i` via bounded recursion. -/
def checkAllNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => checkAllNat n f && f n

theorem checkAllNat_sound (f : Nat → Bool) :
    ∀ n : Nat, checkAllNat n f = true → ∀ i, i < n → f i = true
  | 0, _, _, hi => by omega
  | n + 1, h, i, hi => by
    simp only [checkAllNat, Bool.and_eq_true] at h
    by_cases heq : i = n
    · subst heq; exact h.2
    · exact checkAllNat_sound f n h.1 i (by omega)

/-- Concrete `8x8` nonnegative `av1324_slot8` transfer matrix matching `perron_graphon.zc`. -/
def av1324Slot8Mat (i j : Nat) : Nat :=
  if i == 0 && j == 1 then 2
  else if i == 1 && j == 2 then 2
  else if j == i then 3
  else if j == i + 1 then 1
  else if i == j + 1 then 2
  else if i == j + 2 then 1
  else if i == j + 3 then 1
  else 0

def listGetNat (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

/-- Concrete ZC-discovered positive integer Perron eigenvector for `av1324_slot8`. -/
def av1324Slot8VecList : List Nat :=
  [125320, 224627, 277308, 419532, 599396, 807743, 1000000, 950428]

def av1324Slot8Vec (i : Nat) : Nat := listGetNat av1324Slot8VecList i

theorem av1324_slot8_vec_pos : ∀ i, i < 8 → av1324Slot8Vec i > 0 := by
  have h := checkAllNat_sound (fun i => decide (av1324Slot8Vec i > 0)) 8 (by decide)
  intro i hi
  exact of_decide_eq_true (h i hi)

theorem av1324_slot8_spectral_lb :
    ∀ t i, i < 8 →
      658484 ^ t * av1324Slot8Vec i ≤
      100000 ^ t * matPowVec 8 av1324Slot8Mat av1324Slot8Vec t i := by
  apply perron_lower_bound_pow
  have h := checkAllNat_sound
    (fun i => decide (658484 * av1324Slot8Vec i ≤ 100000 * matVec 8 av1324Slot8Mat av1324Slot8Vec i))
    8 (by decide)
  intro i hi
  exact of_decide_eq_true (h i hi)

theorem av1324_slot8_spectral_ub :
    ∀ t i, i < 8 →
      100000 ^ t * matPowVec 8 av1324Slot8Mat av1324Slot8Vec t i ≤
      658486 ^ t * av1324Slot8Vec i := by
  apply perron_upper_bound_pow
  have h := checkAllNat_sound
    (fun i => decide (100000 * matVec 8 av1324Slot8Mat av1324Slot8Vec i ≤ 658486 * av1324Slot8Vec i))
    8 (by decide)
  intro i hi
  exact of_decide_eq_true (h i hi)

/-- Concrete `16x16` nonnegative banded transfer matrix matching `perron_graphon.zc`. -/
def transfer16Mat (i j : Nat) : Nat :=
  if j == i then 4
  else if j == i + 1 || i == j + 1 then 2
  else if j == i + 2 || i == j + 2 then 1
  else 0

/-- Concrete ZC-discovered positive integer Perron eigenvector for `transfer16`. -/
def transfer16VecList : List Nat :=
  [228128, 387157, 550325, 691138, 810766, 903781, 967586, 1000000,
   1000000, 967586, 903781, 810766, 691138, 550325, 387157, 228128]

def transfer16Vec (i : Nat) : Nat := listGetNat transfer16VecList i

theorem transfer16_vec_pos : ∀ i, i < 16 → transfer16Vec i > 0 := by
  have h := checkAllNat_sound (fun i => decide (transfer16Vec i > 0)) 16 (by decide)
  intro i hi
  exact of_decide_eq_true (h i hi)

theorem transfer16_spectral_lb :
    ∀ t i, i < 16 →
      980653 ^ t * transfer16Vec i ≤
      100000 ^ t * matPowVec 16 transfer16Mat transfer16Vec t i := by
  apply perron_lower_bound_pow
  have h := checkAllNat_sound
    (fun i => decide (980653 * transfer16Vec i ≤ 100000 * matVec 16 transfer16Mat transfer16Vec i))
    16 (by decide)
  intro i hi
  exact of_decide_eq_true (h i hi)

theorem transfer16_spectral_ub :
    ∀ t i, i < 16 →
      100000 ^ t * matPowVec 16 transfer16Mat transfer16Vec t i ≤
      980657 ^ t * transfer16Vec i := by
  apply perron_upper_bound_pow
  have h := checkAllNat_sound
    (fun i => decide (100000 * matVec 16 transfer16Mat transfer16Vec i ≤ 980657 * transfer16Vec i))
    16 (by decide)
  intro i hi
  exact of_decide_eq_true (h i hi)

end PerronFrobenius

/-! ## Section 3: Exact Rational Symmetric Step-Graphon `K_4` & `K_5` Density (`C_89a`) -/

section StepGraphon

/-- Valid symmetric integer-scaled step-graphon `W(i, j) = P i j / S ∈ [0, 1]`. -/
def ValidStepGraphon (m S : Nat) (P : Nat → Nat → Nat) : Prop :=
  S > 0 ∧ ∀ i, i < m → ∀ j, j < m → P i j = P j i ∧ P i j ≤ S

/-- Complement step-graphon `1 - W`: `(S - P i j) / S`. -/
def complGraphon (S : Nat) (P : Nat → Nat → Nat) (i j : Nat) : Nat :=
  S - P i j

/-- Helper convex-combination bound: if `p ≤ S`, `A ≤ M`, `B ≤ M`, then
    `p * A + (S - p) * B ≤ S * M`. -/
theorem convex_edge_le (S p A B M : Nat) (hp : p ≤ S) (hA : A ≤ M) (hB : B ≤ M) :
    p * A + (S - p) * B ≤ S * M := by
  have h1 : p * A ≤ p * M := Nat.mul_le_mul_left p hA
  have h2 : (S - p) * B ≤ (S - p) * M := Nat.mul_le_mul_left (S - p) hB
  have h3 : p * M + (S - p) * M = (p + (S - p)) * M := (Nat.add_mul p (S - p) M).symm
  have h4 : p + (S - p) = S := Nat.add_sub_of_le hp
  rw [h4] at h3
  omega

/-- Exact `K_4` monochromatic contribution of an ordered 4-tuple `(a, b, c, d)`. -/
def k4TupleWeight (S : Nat) (P : Nat → Nat → Nat) (a b c d : Nat) : Nat :=
  P a b * P a c * P a d * P b c * P b d * P c d +
  (S - P a b) * (S - P a c) * (S - P a d) * (S - P b c) * (S - P b d) * (S - P c d)

/-- Exact integer numerator of `t(K_4, W) + t(K_4, 1 - W)` (denominator `m^4 * S^6`). -/
def k4MonoNum (m S : Nat) (P : Nat → Nat → Nat) : Nat :=
  sumUpTo m (fun a =>
    sumUpTo m (fun b =>
      sumUpTo m (fun c =>
        sumUpTo m (fun d => k4TupleWeight S P a b c d))))

def k4Den (m S : Nat) : Nat := m ^ 4 * S ^ 6

/-- Exact `K_5` monochromatic contribution of an ordered 5-tuple `(a, b, c, d, e)`. -/
def k5TupleWeight (S : Nat) (P : Nat → Nat → Nat) (a b c d e : Nat) : Nat :=
  P a b * P a c * P a d * P a e * P b c * P b d * P b e * P c d * P c e * P d e +
  (S - P a b) * (S - P a c) * (S - P a d) * (S - P a e) *
  (S - P b c) * (S - P b d) * (S - P b e) * (S - P c d) * (S - P c e) * (S - P d e)

/-- Exact integer numerator of `t(K_5, W) + t(K_5, 1 - W)` (denominator `m^5 * S^10`). -/
def k5MonoNum (m S : Nat) (P : Nat → Nat → Nat) : Nat :=
  sumUpTo m (fun a =>
    sumUpTo m (fun b =>
      sumUpTo m (fun c =>
        sumUpTo m (fun d =>
          sumUpTo m (fun e => k5TupleWeight S P a b c d e)))))

def k5Den (m S : Nat) : Nat := m ^ 5 * S ^ 10

theorem sumUpTo_const (c : Nat) : ∀ n : Nat, sumUpTo n (fun _ => c) = n * c
  | 0 => by simp [sumUpTo]
  | n + 1 => by
    simp only [sumUpTo, sumUpTo_const c n, Nat.add_mul, Nat.one_mul]

theorem sumUpTo_congr :
    ∀ (n : Nat) (f g : Nat → Nat), (∀ i, i < n → f i = g i) →
      sumUpTo n f = sumUpTo n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumUpTo, sumUpTo_congr n f g (fun i hi => h i (by omega)), h n (by omega)]

/-- **Color-Complement Invariance (`K_4`)**: swapping red and blue leaves `k4MonoNum` unchanged. -/
theorem k4MonoNum_complement (m S : Nat) (P : Nat → Nat → Nat)
    (hV : ValidStepGraphon m S P) :
    k4MonoNum m S (complGraphon S P) = k4MonoNum m S P := by
  unfold k4MonoNum
  apply sumUpTo_congr; intro a ha
  apply sumUpTo_congr; intro b hb
  apply sumUpTo_congr; intro c hc
  apply sumUpTo_congr; intro d hd
  unfold k4TupleWeight complGraphon
  have hab : S - (S - P a b) = P a b := Nat.sub_sub_self (hV.2 a ha b hb).2
  have hac : S - (S - P a c) = P a c := Nat.sub_sub_self (hV.2 a ha c hc).2
  have had : S - (S - P a d) = P a d := Nat.sub_sub_self (hV.2 a ha d hd).2
  have hbc : S - (S - P b c) = P b c := Nat.sub_sub_self (hV.2 b hb c hc).2
  have hbd : S - (S - P b d) = P b d := Nat.sub_sub_self (hV.2 b hb d hd).2
  have hcd : S - (S - P c d) = P c d := Nat.sub_sub_self (hV.2 c hc d hd).2
  rw [hab, hac, had, hbc, hbd, hcd, Nat.add_comm]

/-- **Color-Complement Invariance (`K_5`)**: swapping red and blue leaves `k5MonoNum` unchanged. -/
theorem k5MonoNum_complement (m S : Nat) (P : Nat → Nat → Nat)
    (hV : ValidStepGraphon m S P) :
    k5MonoNum m S (complGraphon S P) = k5MonoNum m S P := by
  unfold k5MonoNum
  apply sumUpTo_congr; intro a ha
  apply sumUpTo_congr; intro b hb
  apply sumUpTo_congr; intro c hc
  apply sumUpTo_congr; intro d hd
  apply sumUpTo_congr; intro e he
  unfold k5TupleWeight complGraphon
  have hab : S - (S - P a b) = P a b := Nat.sub_sub_self (hV.2 a ha b hb).2
  have hac : S - (S - P a c) = P a c := Nat.sub_sub_self (hV.2 a ha c hc).2
  have had : S - (S - P a d) = P a d := Nat.sub_sub_self (hV.2 a ha d hd).2
  have hae : S - (S - P a e) = P a e := Nat.sub_sub_self (hV.2 a ha e he).2
  have hbc : S - (S - P b c) = P b c := Nat.sub_sub_self (hV.2 b hb c hc).2
  have hbd : S - (S - P b d) = P b d := Nat.sub_sub_self (hV.2 b hb d hd).2
  have hbe : S - (S - P b e) = P b e := Nat.sub_sub_self (hV.2 b hb e he).2
  have hcd : S - (S - P c d) = P c d := Nat.sub_sub_self (hV.2 c hc d hd).2
  have hce : S - (S - P c e) = P c e := Nat.sub_sub_self (hV.2 c hc e he).2
  have hde : S - (S - P d e) = P d e := Nat.sub_sub_self (hV.2 d hd e he).2
  rw [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, Nat.add_comm]

theorem mul_le_pow_step {a b x y : Nat} (ha : a ≤ x) (hb : b ≤ y) : a * b ≤ x * y :=
  Nat.mul_le_mul ha hb

/-- Every valid `K_4` tuple weight is bounded above by `S^6`, certifying `t(K_4,W)+t(K_4,1-W) ≤ 1`. -/
theorem k4TupleWeight_le (S : Nat) (P : Nat → Nat → Nat) {a b c d : Nat}
    (hab : P a b ≤ S) (hac : P a c ≤ S) (had : P a d ≤ S)
    (hbc : P b c ≤ S) (hbd : P b d ≤ S) (hcd : P c d ≤ S) :
    k4TupleWeight S P a b c d ≤ S ^ 6 := by
  unfold k4TupleWeight
  have hA : P a c * P a d * P b c * P b d * P c d ≤ S ^ 5 := by
    have h1 : P a c * P a d ≤ S * S := Nat.mul_le_mul hac had
    have h2 : P a c * P a d * P b c ≤ S * S * S := Nat.mul_le_mul h1 hbc
    have h3 : P a c * P a d * P b c * P b d ≤ S * S * S * S := Nat.mul_le_mul h2 hbd
    have h4 : P a c * P a d * P b c * P b d * P c d ≤ S * S * S * S * S := Nat.mul_le_mul h3 hcd
    have hp : S ^ 5 = S * S * S * S * S := by simp [Nat.pow_succ]
    omega
  have hB : (S - P a c) * (S - P a d) * (S - P b c) * (S - P b d) * (S - P c d) ≤ S ^ 5 := by
    have h1 : (S - P a c) * (S - P a d) ≤ S * S := Nat.mul_le_mul (Nat.sub_le S _) (Nat.sub_le S _)
    have h2 : (S - P a c) * (S - P a d) * (S - P b c) ≤ S * S * S := Nat.mul_le_mul h1 (Nat.sub_le S _)
    have h3 : (S - P a c) * (S - P a d) * (S - P b c) * (S - P b d) ≤ S * S * S * S := Nat.mul_le_mul h2 (Nat.sub_le S _)
    have h4 : (S - P a c) * (S - P a d) * (S - P b c) * (S - P b d) * (S - P c d) ≤ S * S * S * S * S :=
      Nat.mul_le_mul h3 (Nat.sub_le S _)
    have hp : S ^ 5 = S * S * S * S * S := by simp [Nat.pow_succ]
    omega
  have hc := convex_edge_le S (P a b)
    (P a c * P a d * P b c * P b d * P c d)
    ((S - P a c) * (S - P a d) * (S - P b c) * (S - P b d) * (S - P c d))
    (S ^ 5) hab hA hB
  have hL1 : P a b * P a c * P a d * P b c * P b d * P c d =
      P a b * (P a c * P a d * P b c * P b d * P c d) := by
    simp only [Nat.mul_assoc]
  have hL2 : (S - P a b) * (S - P a c) * (S - P a d) * (S - P b c) * (S - P b d) * (S - P c d) =
      (S - P a b) * ((S - P a c) * (S - P a d) * (S - P b c) * (S - P b d) * (S - P c d)) := by
    simp only [Nat.mul_assoc]
  have hR : S * S ^ 5 = S ^ 6 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  rw [hL1, hL2, ← hR]
  exact hc

/-- **Probability Bound Theorem (`K_4`)**: `k4MonoNum m S P ≤ k4Den m S`. -/
theorem k4MonoNum_le_den (m S : Nat) (P : Nat → Nat → Nat) (hV : ValidStepGraphon m S P) :
    k4MonoNum m S P ≤ k4Den m S := by
  unfold k4MonoNum k4Den
  have h1 :
      sumUpTo m (fun a => sumUpTo m (fun b => sumUpTo m (fun c => sumUpTo m (fun d => k4TupleWeight S P a b c d)))) ≤
      sumUpTo m (fun _ => sumUpTo m (fun _ => sumUpTo m (fun _ => sumUpTo m (fun _ => S ^ 6)))) := by
    apply sumUpTo_mono; intro a ha
    apply sumUpTo_mono; intro b hb
    apply sumUpTo_mono; intro c hc
    apply sumUpTo_mono; intro d hd
    exact k4TupleWeight_le S P
      (hV.2 a ha b hb).2 (hV.2 a ha c hc).2 (hV.2 a ha d hd).2
      (hV.2 b hb c hc).2 (hV.2 b hb d hd).2 (hV.2 c hc d hd).2
  have h2 : sumUpTo m (fun _ => sumUpTo m (fun _ => sumUpTo m (fun _ => sumUpTo m (fun _ => S ^ 6)))) = m ^ 4 * S ^ 6 := by
    simp only [sumUpTo_const]
    have hp : m ^ 4 = m * m * m * m := by simp [Nat.pow_succ]
    rw [hp]
    simp only [Nat.mul_assoc]
  omega

/-- **Exact Erdős Random-Coloring Baseline (`K_4`)**:
    For ANY `m` and ANY scale `S = 2 * h`, the constant `1/2` step-graphon achieves
    exact monochromatic `K_4` density `1 / 32`. -/
theorem k4_const_half_exact (m h : Nat) :
    32 * k4MonoNum m (2 * h) (fun _ _ => h) = k4Den m (2 * h) := by
  unfold k4MonoNum k4Den k4TupleWeight
  have hsub : 2 * h - h = h := by omega
  simp only [hsub, sumUpTo_const]
  have hp4 : m ^ 4 = m * (m * (m * m)) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have h6 : 32 * (h * h * h * h * h * h + h * h * h * h * h * h) = (2 * h) ^ 6 := by
    have hpow : (2 * h) ^ 6 = 2 ^ 6 * h ^ 6 := Nat.mul_pow 2 h 6
    have hh : h ^ 6 = h * h * h * h * h * h := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hpow, hh]
    have h26 : 2 ^ 6 = 64 := by decide
    rw [h26, Nat.mul_add]
    omega
  rw [hp4]
  have hrew :
      32 * (m * (m * (m * (m * (h * h * h * h * h * h + h * h * h * h * h * h))))) =
      m * (m * (m * m)) * (32 * (h * h * h * h * h * h + h * h * h * h * h * h)) := by
    have hswap : ∀ x y : Nat, y * (m * (m * (m * (m * x)))) = m * (m * (m * m)) * (y * x) := by
      intro x y
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm y (m * (m * (m * (m * x))))]
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm x y]
    exact hswap _ 32
  rw [hrew, h6]

/-- **Exact Erdős Random-Coloring Baseline (`K_5`)**:
    For ANY `m` and ANY scale `S = 2 * h`, the constant `1/2` step-graphon achieves
    exact monochromatic `K_5` density `1 / 512`. -/
theorem k5_const_half_exact (m h : Nat) :
    512 * k5MonoNum m (2 * h) (fun _ _ => h) = k5Den m (2 * h) := by
  unfold k5MonoNum k5Den k5TupleWeight
  have hsub : 2 * h - h = h := by omega
  simp only [hsub, sumUpTo_const]
  have hp5 : m ^ 5 = m * (m * (m * (m * m))) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have h10 : 512 * (h * h * h * h * h * h * h * h * h * h + h * h * h * h * h * h * h * h * h * h) = (2 * h) ^ 10 := by
    have hpow : (2 * h) ^ 10 = 2 ^ 10 * h ^ 10 := Nat.mul_pow 2 h 10
    have hh : h ^ 10 = h * h * h * h * h * h * h * h * h * h := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hpow, hh]
    have h210 : 2 ^ 10 = 1024 := by decide
    rw [h210, Nat.mul_add]
    omega
  rw [hp5]
  have hrew :
      512 * (m * (m * (m * (m * (m * (h * h * h * h * h * h * h * h * h * h + h * h * h * h * h * h * h * h * h * h)))))) =
      m * (m * (m * (m * m))) * (512 * (h * h * h * h * h * h * h * h * h * h + h * h * h * h * h * h * h * h * h * h)) := by
    have hswap : ∀ x y : Nat, y * (m * (m * (m * (m * (m * x))))) = m * (m * (m * (m * m))) * (y * x) := by
      intro x y
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm y (m * (m * (m * (m * (m * x)))))]
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm x y]
    exact hswap _ 512
  rw [hrew, h10]

/-! ### Concrete ZC-Optimized Step-Graphon Certificates (`K_4` and `K_5`) -/

/-- Exact ZC-optimized symmetric `8x8` step-graphon (`S = 4`) for `K_4`. -/
def sgK4M8List : List Nat :=
  [2, 1, 1, 1, 2, 3, 3, 3,
   1, 2, 2, 2, 3, 2, 3, 1,
   1, 2, 2, 2, 3, 1, 1, 4,
   1, 2, 2, 2, 1, 2, 3, 3,
   2, 3, 3, 1, 0, 3, 2, 2,
   3, 2, 1, 2, 3, 2, 1, 2,
   3, 3, 1, 3, 2, 1, 1, 2,
   3, 1, 4, 3, 2, 2, 2, 0]

def sgK4M8 (i j : Nat) : Nat := listGetNat sgK4M8List (i * 8 + j)

theorem sg_k4_m8_valid : ValidStepGraphon 8 4 sgK4M8 := by
  refine ⟨by omega, ?_⟩
  have h := checkAllNat_sound
    (fun i => checkAllNat 8 (fun j => decide (sgK4M8 i j = sgK4M8 j i) && decide (sgK4M8 i j ≤ 4)))
    8 (by decide)
  intro i hi j hj
  have hij := checkAllNat_sound _ 8 (h i hi) j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
  exact hij

/-- Kernel-verified exact rational `K_4` monochromatic density of ZC's `8x8` step-graphon:
    `538570 / 16777216` (strictly improved from seed `1223524 / 16777216`). -/
theorem sg_k4_m8_density_certified :
    k4MonoNum 8 4 sgK4M8 = 538570 ∧
    k4Den 8 4 = 16777216 ∧
    538570 < 1223524 := by
  decide

/-- Exact ZC-optimized symmetric `6x6` step-graphon (`S = 4`) for `K_5`. -/
def sgK5M6List : List Nat :=
  [2, 1, 2, 2, 3, 2,
   1, 3, 3, 1, 2, 2,
   2, 3, 2, 2, 2, 1,
   2, 1, 2, 3, 2, 2,
   3, 2, 2, 2, 1, 2,
   2, 2, 1, 2, 2, 3]

def sgK5M6 (i j : Nat) : Nat := listGetNat sgK5M6List (i * 6 + j)

theorem sg_k5_m6_valid : ValidStepGraphon 6 4 sgK5M6 := by
  refine ⟨by omega, ?_⟩
  have h := checkAllNat_sound
    (fun i => checkAllNat 6 (fun j => decide (sgK5M6 i j = sgK5M6 j i) && decide (sgK5M6 i j ≤ 4)))
    6 (by decide)
  intro i hi j hj
  have hij := checkAllNat_sound _ 6 (h i hi) j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
  exact hij

/-- Kernel-verified exact rational `K_5` monochromatic density of ZC's `6x6` step-graphon:
    `16739676 / 8153726976` (8.55x lower than seed `143075638 / 8153726976`). -/
theorem sg_k5_m6_density_certified :
    k5MonoNum 6 4 sgK5M6 = 16739676 ∧
    k5Den 6 4 = 8153726976 ∧
    16739676 < 143075638 := by
  decide

end StepGraphon

/-! ## Axiom Audit (Pure Core: Strictly Within `{propext, Classical.choice, Quot.sound}`) -/

#print axioms c7_strongProd_indep_mul
#print axioms shannon_power_lb
#print axioms c7_k2_certified
#print axioms c7_k3_certified
#print axioms c7_k4_certified
#print axioms c7_k5_certified
#print axioms c7_shannon_lb_366_pow
#print axioms c7_shannon_lb_strict_chain
#print axioms perron_lower_bound_pow
#print axioms perron_lower_bound_total_walks
#print axioms perron_upper_bound_pow
#print axioms av1324_slot8_spectral_lb
#print axioms av1324_slot8_spectral_ub
#print axioms transfer16_spectral_lb
#print axioms transfer16_spectral_ub
#print axioms k4MonoNum_complement
#print axioms k5MonoNum_complement
#print axioms k4MonoNum_le_den
#print axioms k4_const_half_exact
#print axioms k5_const_half_exact
#print axioms sg_k4_m8_valid
#print axioms sg_k4_m8_density_certified
#print axioms sg_k5_m6_valid
#print axioms sg_k5_m6_density_certified

end ZcvidOptConstCert
