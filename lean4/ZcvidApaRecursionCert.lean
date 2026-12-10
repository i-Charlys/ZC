/-!
# ZcvidApaRecursionCert.lean — Wave 6 Pillar 1 Formal Verification Certificate
# Pure Lean 4.36.0 Core (0 imports, 0 Mathlib, 0 `sorry`, 0 `native_decide`, standard axioms only).

Mechanically certifies all 7 classes of Certified Algebraic Recursion Lifting (APA):

Proved theorems (28 audited theorems):
  Section 1 — Unipotent / Nilpotent Matrix Collapse `(I + N)^n = ∑_{j<k} C(n,j) N^j` & Hensel `oddInvPow2`
    1.  `pascal_identity`                — `C(n + 1, j + 1) = C(n, j) + C(n, j + 1)`
    2.  `nilpotent_pow_zero_of_ge`       — `N^k = 0 → ∀ j ≥ k, N^j = 0`
    3.  `binom_expansion_ring`           — `(1 + N)^n = ∑_{j=0}^{n} C(n, j) • N^j`
    4.  `unipotent_truncated_binomial`   — `N^k = 0 → (1 + N)^n = ∑_{j < k} C(n, j) • N^j`
    5.  `hensel_odd_inv_step`            — `m ∣ (d*x - 1) → (m*m) ∣ (d*(x*(2 - d*x)) - 1)`

  Section 2 — 2-adic Chebyshev Hensel Contraction (`x_{n+1} = x_n^2 - 2`)
    6.  `cheb_even_step1_div4`           — `2 ∣ x0 → 4 ∣ (chebIter 1 x0 - 2)`
    7.  `cheb_even_hensel_step`          — `r ≥ 2 ∧ 2^r ∣ (x - 2) → 2^(r + 2) ∣ (chebStep x - 2)`
    8.  `cheb_even_iter_div`             — `2 ∣ x0 ∧ n ≥ 1 → 2^(2 * n) ∣ (chebIter n x0 - 2)`
    9.  `cheb_even_mod_2p64`             — `2 ∣ x0 ∧ n ≥ 32 → (chebIter n x0) % 2^64 = 2`
    10. `cheb_odd_step1_div8`            — `x0 % 2 = 1 → 8 ∣ (chebIter 1 x0 + 1)`
    11. `cheb_odd_hensel_step`           — `r ≥ 2 ∧ 2^r ∣ (x + 1) → 2^(r + 1) ∣ (chebStep x + 1)`
    12. `cheb_odd_iter_div`              — `x0 % 2 = 1 ∧ n ≥ 1 → 2^(n + 2) ∣ (chebIter n x0 + 1)`
    13. `cheb_odd_mod_2p64`              — `x0 % 2 = 1 ∧ n ≥ 63 → (chebIter n x0) % 2^64 = 2^64 - 1`

  Section 3 — Projective Riccati `PGL_2` Step & Scaling Invariance
    14. `pgl2_mul_vec_assoc`             — `(M1 * M2) * v = M1 * (M2 * v)`
    15. `pgl2_pow_step_invariant`        — `M^n * v0 = iterate (M * ·) n v0`
    16. `pgl2_projective_scale_invariant` — `M * (s • v) = s • (M * v)` (renormalization soundness)

  Section 4 — Abstract Semiring Matrix Exponentiation (`M^(a+b) = M^a * M^b`) — Standard & Tropical `(min, +)`
    17. `semiring_mat2_pow_add`          — `∀ Semiring S, M^(a + b) = M^a * M^b`
    18. `std_int_and_trop_min_pow_add`   — concrete instantiations for `Int ( +, * )` & `TropMin ( min, + )`

  Section 5 — Rank-1 Two-Sided Linear Monoid `(L, R, S)` Associativity, Identity & Homomorphism
    19. `twosided_monoid_assoc_and_id`   — `(e3 ∘ e2) ∘ e1 = e3 ∘ (e2 ∘ e1)` ∧ `id ∘ e = e` ∧ `e ∘ id = e`
    20. `twosided_monoid_apply_hom`      — `apply (e2 ∘ e1) X = apply e2 (apply e1 X)`

  Section 6 — DAG-Stratified Carleman Finite Closure (Exact `4 × 4` Linear Lift)
    21. `carleman_mat4_mul_vec_assoc`    — `(M1 * M2) * v = M1 * (M2 * v)` for `4 × 4` integer matrices
    22. `carleman_step_exact`            — `M * lift(x, y) = lift(step(x, y))`
    23. `carleman_finite_closure`        — `∀ n : Nat, M^n * lift(x0, y0) = lift(step^n (x0, y0))`

  Section 7 — `F_p` Chebyshev / `SL_2(Z/pZ)` Trace-Matrix Doubling & `O(log n)` Reduction
    24. `sl2_trace_doubling_int`         — `tr(A * A) = (tr A)^2 - 2 * det(A)` for every `A : Mat2 Int`
    25. `cheb_comp_det_mod_one`          — `det(M(x)^k mod p) ≡ 1 (mod p)` for all `p > 0, k : Nat`
    26. `cheb_fp_trace_doubling`         — `tr(M^(2k)) ≡ (tr(M^k))^2 - 2 (mod p)`
    27. `cheb_fp_step_eq_trace_doubling` — `chebStepMod p (tr(M^k)) = tr(M^(2k)) % p`
    28. `cheb_fp_iter_eq_pow2_trace`     — `chebIterMod p n x = tr(M^(2^n)) % p` for all `p > 0, n : Nat`
-/

namespace ZcvidApaRecursionCert

-- ============================================================================
-- SECTION 1: Unipotent / Nilpotent Matrix Collapse & Hensel Inverse
-- ============================================================================

/-- Unital ring abstraction (not necessarily commutative — models `d × d` matrices). -/
structure RingOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

/-- Exact Pascal binomial coefficient `C(n, j)`. -/
def natBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => natBinom n j + natBinom n (j + 1)

/-- Theorem 1: Pascal's identity `C(n + 1, j + 1) = C(n, j) + C(n, j + 1)`. -/
theorem pascal_identity (n j : Nat) :
    natBinom (n + 1) (j + 1) = natBinom n j + natBinom n (j + 1) := rfl

private theorem natBinom_gt_zero : ∀ (n j : Nat), n < j → natBinom n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j' => rfl
  | succ k ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j' =>
      dsimp [natBinom]
      rw [ih j' (by omega), ih (j' + 1) (by omega)]

/-- Natural-number scalar multiplication `k • x` in any `RingOps R`. -/
def ringSmul {R : Type} (ops : RingOps R) : Nat → R → R
  | 0, _ => ops.zero
  | k + 1, x => ops.add (ringSmul ops k x) x

/-- Matrix/ring power `x^n`. -/
def ringPow {R : Type} (ops : RingOps R) (x : R) : Nat → R
  | 0 => ops.one
  | n + 1 => ops.mul (ringPow ops x n) x

/-- Finite sum `∑_{j < len} f j`. -/
def ringSum {R : Type} (ops : RingOps R) (f : Nat → R) : Nat → R
  | 0 => ops.zero
  | n + 1 => ops.add (ringSum ops f n) (f n)

private theorem ringSmul_zero {R : Type} (ops : RingOps R) (k : Nat) :
    ringSmul ops k ops.zero = ops.zero := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp [ringSmul]
    rw [ih, ops.zero_add]

private theorem ringSmul_add {R : Type} (ops : RingOps R) (a b : Nat) (x : R) :
    ringSmul ops (a + b) x = ops.add (ringSmul ops a x) (ringSmul ops b x) := by
  induction b with
  | zero =>
    simp [ringSmul, ops.add_zero]
  | succ m ih =>
    have h : a + (m + 1) = (a + m) + 1 := by omega
    rw [h]
    dsimp [ringSmul]
    rw [ih, ops.add_assoc]

private theorem ringSmul_mul_right {R : Type} (ops : RingOps R) (k : Nat) (x y : R) :
    ops.mul (ringSmul ops k x) y = ringSmul ops k (ops.mul x y) := by
  induction k with
  | zero =>
    dsimp [ringSmul]
    exact ops.zero_mul y
  | succ m ih =>
    dsimp [ringSmul]
    rw [ops.right_distrib, ih]

private theorem ringSum_add {R : Type} (ops : RingOps R) (f g : Nat → R) (n : Nat) :
    ringSum ops (fun j => ops.add (f j) (g j)) n =
      ops.add (ringSum ops f n) (ringSum ops g n) := by
  induction n with
  | zero =>
    dsimp [ringSum]
    exact (ops.zero_add ops.zero).symm
  | succ m ih =>
    dsimp [ringSum]
    rw [ih]
    -- (A + B) + (C + D) = (A + C) + (B + D)
    rw [ops.add_assoc, ops.add_assoc]
    have hswap :
        ops.add (ringSum ops g m) (ops.add (f m) (g m)) =
          ops.add (f m) (ops.add (ringSum ops g m) (g m)) := by
      rw [← ops.add_assoc, ops.add_comm (ringSum ops g m) (f m), ops.add_assoc]
    rw [hswap, ← ops.add_assoc]

private theorem ringSum_mul_right {R : Type} (ops : RingOps R) (f : Nat → R) (n : Nat) (y : R) :
    ops.mul (ringSum ops f n) y = ringSum ops (fun j => ops.mul (f j) y) n := by
  induction n with
  | zero =>
    dsimp [ringSum]
    exact ops.zero_mul y
  | succ m ih =>
    dsimp [ringSum]
    rw [ops.right_distrib, ih]

private theorem ringSum_congr {R : Type} (ops : RingOps R) (f g : Nat → R) (n : Nat)
    (h : ∀ j, j < n → f j = g j) :
    ringSum ops f n = ringSum ops g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [ringSum]
    rw [ih (fun j hj => h j (by omega)), h m (by omega)]

private theorem ringSum_shift_zero {R : Type} (ops : RingOps R) (f : Nat → R) (n : Nat) :
    ringSum ops (fun j => match j with | 0 => ops.zero | j' + 1 => f j') (n + 1) =
      ringSum ops f n := by
  induction n with
  | zero =>
    dsimp [ringSum]
    exact ops.zero_add ops.zero
  | succ m ih =>
    change ops.add
      (ringSum ops (fun j => match j with | 0 => ops.zero | j' + 1 => f j') (m + 1))
      (f m) = ops.add (ringSum ops f m) (f m)
    rw [ih]

/-- Theorem 2: Nilpotency persistence — if `N^k = 0`, then `N^j = 0` for all `j ≥ k`. -/
theorem nilpotent_pow_zero_of_ge {R : Type} (ops : RingOps R) (N : R) (k : Nat)
    (hnilp : ringPow ops N k = ops.zero) :
    ∀ j : Nat, k ≤ j → ringPow ops N j = ops.zero := by
  intro j hkj
  have hdiff : j = k + (j - k) := by omega
  rw [hdiff]
  generalize j - k = d
  induction d with
  | zero => simpa using hnilp
  | succ m ih =>
    have h1 : k + (m + 1) = (k + m) + 1 := by omega
    rw [h1]
    dsimp [ringPow]
    rw [ih, ops.zero_mul]

/-- Theorem 3: Exact binomial expansion `(1 + N)^n = ∑_{j < n + 1} C(n, j) • N^j`
    in ANY unital ring (including matrix rings `Mat_{d×d}`). -/
theorem binom_expansion_ring {R : Type} (ops : RingOps R) (N : R) :
    ∀ n : Nat,
      ringPow ops (ops.add ops.one N) n =
        ringSum ops (fun j => ringSmul ops (natBinom n j) (ringPow ops N j)) (n + 1) := by
  intro n
  induction n with
  | zero =>
    dsimp [ringPow, ringSum, natBinom, ringSmul]
    rw [ops.zero_add, ops.zero_add]
  | succ m ih =>
    dsimp [ringPow]
    rw [ih, ops.left_distrib]
    rw [ops.mul_one]
    rw [ringSum_mul_right]
    -- Rewrite RHS sum up to `m + 2` as sum of `C(m, j) • N^j` and shifted `C(m, j-1) • N^j`
    have h_part1 :
        ringSum ops (fun j => ringSmul ops (natBinom m j) (ringPow ops N j)) (m + 1) =
          ringSum ops (fun j => ringSmul ops (natBinom m j) (ringPow ops N j)) (m + 2) := by
      dsimp [ringSum]
      have hz : natBinom m (m + 1) = 0 := natBinom_gt_zero m (m + 1) (by omega)
      rw [hz]
      dsimp [ringSmul]
      exact (ops.add_zero _).symm
    have h_part2 :
        ringSum ops (fun j => ops.mul (ringSmul ops (natBinom m j) (ringPow ops N j)) N) (m + 1) =
          ringSum ops (fun j => match j with
            | 0 => ops.zero
            | j' + 1 => ringSmul ops (natBinom m j') (ringPow ops N (j' + 1))) (m + 2) := by
      rw [ringSum_shift_zero]
      apply ringSum_congr
      intro j _
      rw [ringSmul_mul_right]
      rfl
    rw [h_part1, h_part2, ← ringSum_add]
    apply ringSum_congr
    intro j _
    cases j with
    | zero =>
      simp [natBinom, ringSmul, ops.add_zero]
    | succ j' =>
      dsimp [natBinom]
      rw [ringSmul_add, ops.add_comm]

private theorem ringSum_truncate_zero {R : Type} (ops : RingOps R) (f : Nat → R) (a b : Nat)
    (hab : a ≤ b) (hz : ∀ j, a ≤ j → f j = ops.zero) :
    ringSum ops f b = ringSum ops f a := by
  have hdiff : b = a + (b - a) := by omega
  rw [hdiff]
  generalize b - a = d
  induction d with
  | zero => simp
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1]
    dsimp [ringSum]
    rw [hz (a + m) (by omega), ops.add_zero, ih]

/-- Theorem 4: Truncated Binomial Theorem for Nilpotent Matrices (`(I + N)^n = ∑_{j < k} C(n, j) N^j`).
    Certifies Class 1a O(1) unipotent collapse for ALL `n : Nat` (including `n = 10^18`). -/
theorem unipotent_truncated_binomial {R : Type} (ops : RingOps R) (N : R) (k n : Nat)
    (hnilp : ringPow ops N k = ops.zero) :
    ringPow ops (ops.add ops.one N) n =
      ringSum ops (fun j => ringSmul ops (natBinom n j) (ringPow ops N j)) k := by
  rw [binom_expansion_ring ops N n]
  by_cases hkn : k ≤ n + 1
  · exact ringSum_truncate_zero ops _ k (n + 1) hkn (fun j hj => by
      rw [nilpotent_pow_zero_of_ge ops N k hnilp j hj, ringSmul_zero])
  · have hnk : n + 1 ≤ k := by omega
    exact (ringSum_truncate_zero ops _ (n + 1) k hnk (fun j hj => by
      rw [natBinom_gt_zero n j (by omega)]
      rfl)).symm

/-- Theorem 5: Quadratic Hensel lifting step for `oddInvPow2` (`x' = x * (2 - d * x)`).
    Doubles 2-adic precision every iteration: `2^3 → 2^6 → 2^12 → 2^24 → 2^48 → 2^96 ≥ 2^64`. -/
theorem hensel_odd_inv_step (d x m : Int) (h : m ∣ (d * x - 1)) :
    (m * m) ∣ (d * (x * (2 - d * x)) - 1) := by
  rcases h with ⟨q, hq⟩
  refine ⟨-(q * q), ?_⟩
  have h1 : d * (x * (2 - d * x)) - 1 = -((d * x - 1) * (d * x - 1)) := by
    have ha : d * (x * (2 - d * x)) = (d * x) * (2 - d * x) := by rw [Int.mul_assoc]
    rw [ha]
    have hb : (d * x) * (2 - d * x) = 2 * (d * x) - (d * x) * (d * x) := by
      rw [Int.mul_sub, Int.mul_comm (d * x) 2]
    have hc : (d * x - 1) * (d * x - 1) = (d * x) * (d * x) - 2 * (d * x) + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    omega
  rw [h1, hq]
  have h2 : (m * q) * (m * q) = (m * m) * (q * q) := by
    rw [Int.mul_assoc, ← Int.mul_assoc q m q, Int.mul_comm q m, Int.mul_assoc m q q, ← Int.mul_assoc]
  rw [h2]
  rw [Int.mul_neg]

-- ============================================================================
-- SECTION 2: 2-adic Chebyshev Hensel Contraction (`x_{n+1} = x_n^2 - 2`)
-- ============================================================================

/-- Single Chebyshev iteration step `x ↦ x^2 - 2`. -/
def chebStep (x : Int) : Int := x * x - 2

/-- `n`-fold Chebyshev iteration `chebIter n x0`. -/
def chebIter : Nat → Int → Int
  | 0, x => x
  | n + 1, x => chebStep (chebIter n x)

private theorem int_pow2_add (a b : Nat) :
    ((2 : Int) ^ (a + b)) = ((2 : Int) ^ a) * ((2 : Int) ^ b) := by
  induction b with
  | zero => simp
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem int_pow2_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [Int.pow_succ]
    omega

private theorem int_pow2_dvd_mono {a b : Nat} (hab : a ≤ b) :
    ((2 : Int) ^ a) ∣ ((2 : Int) ^ b) := by
  have h : b = a + (b - a) := by omega
  rw [h, int_pow2_add]
  exact ⟨(2 : Int) ^ (b - a), rfl⟩

/-- Theorem 6: Even seed step 1 — `2 ∣ x0 → 4 ∣ (chebIter 1 x0 - 2)`. -/
theorem cheb_even_step1_div4 (x0 : Int) (heven : (2 : Int) ∣ x0) :
    (4 : Int) ∣ (chebIter 1 x0 - 2) := by
  rcases heven with ⟨k, hk⟩
  refine ⟨k * k - 1, ?_⟩
  dsimp [chebIter, chebStep]
  rw [hk]
  have h1 : (2 * k) * (2 * k) = 4 * (k * k) := by
    rw [Int.mul_assoc, ← Int.mul_assoc k 2 k, Int.mul_comm k 2, Int.mul_assoc 2 k k, ← Int.mul_assoc]
    rfl
  rw [h1, Int.mul_sub, Int.mul_one]
  omega

/-- Theorem 7: Even 2-adic Hensel contraction (`v_2(x - 2)` increases by `≥ 2` per step). -/
theorem cheb_even_hensel_step (x : Int) (r : Nat) (hr : 2 ≤ r)
    (hdvd : ((2 : Int) ^ r) ∣ (x - 2)) :
    ((2 : Int) ^ (r + 2)) ∣ (chebStep x - 2) := by
  rcases hdvd with ⟨u, hu⟩
  have h2r : r = 2 + (r - 2) := by omega
  have hx : x = 2 + ((2 : Int) ^ r) * u := by omega
  have hfact : chebStep x - 2 = (x - 2) * (x + 2) := by
    dsimp [chebStep]
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  rw [hfact, hu]
  have hx2 : x + 2 = 4 * (1 + ((2 : Int) ^ (r - 2)) * u) := by
    rw [hx]
    have hpow : ((2 : Int) ^ r) = 4 * ((2 : Int) ^ (r - 2)) := by
      conv => lhs; rw [h2r]
      rw [int_pow2_add]
      rfl
    rw [hpow, Int.mul_add, Int.mul_one, Int.mul_assoc]
    omega
  rw [hx2]
  refine ⟨u * (1 + ((2 : Int) ^ (r - 2)) * u), ?_⟩
  have hpow2 : ((2 : Int) ^ (r + 2)) = ((2 : Int) ^ r) * 4 := by
    rw [int_pow2_add]
    rfl
  rw [hpow2]
  rw [Int.mul_assoc, ← Int.mul_assoc u 4 _, Int.mul_comm u 4, Int.mul_assoc 4 u _, ← Int.mul_assoc]

/-- Theorem 8: Iterated even 2-adic contraction (`v_2(x_n - 2) ≥ 2n` for all `n ≥ 1`). -/
theorem cheb_even_iter_div (x0 : Int) (heven : (2 : Int) ∣ x0) :
    ∀ n : Nat, 1 ≤ n → ((2 : Int) ^ (2 * n)) ∣ (chebIter n x0 - 2) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      exact cheb_even_step1_div4 x0 heven
    | succ m' =>
      have ih' := ih (by omega)
      have hstep := cheb_even_hensel_step (chebIter (m' + 1) x0) (2 * (m' + 1)) (by omega) ih'
      have hexp : 2 * (m' + 1) + 2 = 2 * (m' + 2) := by omega
      rw [hexp] at hstep
      exact hstep

/-- Theorem 9: Exact `mod 2^64` collapse for even seeds (`n ≥ 32 → x_n mod 2^64 = 2`). -/
theorem cheb_even_mod_2p64 (x0 : Int) (heven : (2 : Int) ∣ x0) (n : Nat) (hn : 32 ≤ n) :
    (chebIter n x0) % ((2 : Int) ^ 64) = 2 := by
  have h1 : ((2 : Int) ^ (2 * n)) ∣ (chebIter n x0 - 2) := cheb_even_iter_div x0 heven n (by omega)
  have h2 : ((2 : Int) ^ 64) ∣ ((2 : Int) ^ (2 * n)) := int_pow2_dvd_mono (by omega)
  have h3 : ((2 : Int) ^ 64) ∣ (chebIter n x0 - 2) := Int.dvd_trans h2 h1
  rcases h3 with ⟨q, hq⟩
  have hx : chebIter n x0 = 2 + ((2 : Int) ^ 64) * q := by omega
  rw [hx, Int.add_mul_emod_self_left]
  decide

/-- Theorem 10: Odd seed step 1 — `x0 % 2 = 1 → 8 ∣ (chebIter 1 x0 + 1)`. -/
theorem cheb_odd_step1_div8 (x0 : Int) (hodd : x0 % 2 = 1) :
    (8 : Int) ∣ (chebIter 1 x0 + 1) := by
  let k : Int := x0 / 2
  have hk_eq : x0 = 2 * k + 1 := by omega
  have hquad : chebIter 1 x0 + 1 = 4 * (k * (k + 1)) := by
    dsimp [chebIter, chebStep]
    rw [hk_eq]
    have h1 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have h2 : (2 * k) * (2 * k) = 4 * (k * k) := by
        rw [Int.mul_assoc, ← Int.mul_assoc k 2 k, Int.mul_comm k 2, Int.mul_assoc 2 k k, ← Int.mul_assoc]
        rfl
      omega
    have h3 : 4 * (k * (k + 1)) = 4 * (k * k) + 4 * k := by
      rw [Int.mul_add, Int.mul_one, Int.mul_add]
    omega
  rw [hquad]
  have heven_prod : (2 : Int) ∣ (k * (k + 1)) := by
    by_cases hke : k % 2 = 0
    · refine ⟨(k / 2) * (k + 1), ?_⟩
      have hk2 : k = 2 * (k / 2) := by omega
      calc k * (k + 1) = (2 * (k / 2)) * (k + 1) := by conv => lhs; arg 1; rw [hk2]
        _ = 2 * ((k / 2) * (k + 1)) := Int.mul_assoc 2 (k / 2) (k + 1)
    · refine ⟨k * ((k + 1) / 2), ?_⟩
      have hk2 : k + 1 = 2 * ((k + 1) / 2) := by omega
      conv => lhs; rw [hk2]
      rw [← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
  rcases heven_prod with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hq, ← Int.mul_assoc]
  rfl

/-- Theorem 11: Odd 2-adic Hensel contraction (`v_2(x + 1)` increases by `≥ 1` per step). -/
theorem cheb_odd_hensel_step (x : Int) (r : Nat) (hr : 2 ≤ r)
    (hdvd : ((2 : Int) ^ r) ∣ (x + 1)) :
    ((2 : Int) ^ (r + 1)) ∣ (chebStep x + 1) := by
  rcases hdvd with ⟨u, hu⟩
  have h1r : r = 1 + (r - 1) := by omega
  have hx : x = -1 + ((2 : Int) ^ r) * u := by omega
  have hfact : chebStep x + 1 = (x + 1) * (x - 1) := by
    dsimp [chebStep]
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  rw [hfact, hu]
  have hx1 : x - 1 = 2 * (-1 + ((2 : Int) ^ (r - 1)) * u) := by
    rw [hx]
    have hpow : ((2 : Int) ^ r) = 2 * ((2 : Int) ^ (r - 1)) := by
      conv => lhs; rw [h1r]
      rw [int_pow2_add]
      rfl
    rw [hpow, Int.mul_add, Int.mul_assoc]
    omega
  rw [hx1]
  refine ⟨u * (-1 + ((2 : Int) ^ (r - 1)) * u), ?_⟩
  rw [Int.pow_succ]
  rw [Int.mul_assoc, ← Int.mul_assoc u 2 _, Int.mul_comm u 2, Int.mul_assoc 2 u _, ← Int.mul_assoc]

/-- Theorem 12: Iterated odd 2-adic contraction (`v_2(x_n + 1) ≥ n + 2` for all `n ≥ 1`). -/
theorem cheb_odd_iter_div (x0 : Int) (hodd : x0 % 2 = 1) :
    ∀ n : Nat, 1 ≤ n → ((2 : Int) ^ (n + 2)) ∣ (chebIter n x0 + 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      exact cheb_odd_step1_div8 x0 hodd
    | succ m' =>
      have ih' := ih (by omega)
      have hstep := cheb_odd_hensel_step (chebIter (m' + 1) x0) ((m' + 1) + 2) (by omega) ih'
      have hexp : (m' + 1) + 2 + 1 = (m' + 2) + 2 := by omega
      rw [hexp] at hstep
      exact hstep

/-- Theorem 13: Exact `mod 2^64` collapse for odd seeds (`n ≥ 63 → x_n mod 2^64 = 2^64 - 1`).
    Together with Theorem 9, certifies Class 1b O(1) 2-instruction collapse! -/
theorem cheb_odd_mod_2p64 (x0 : Int) (hodd : x0 % 2 = 1) (n : Nat) (hn : 63 ≤ n) :
    (chebIter n x0) % ((2 : Int) ^ 64) = (2 : Int) ^ 64 - 1 := by
  have h1 : ((2 : Int) ^ (n + 2)) ∣ (chebIter n x0 + 1) := cheb_odd_iter_div x0 hodd n (by omega)
  have h2 : ((2 : Int) ^ 64) ∣ ((2 : Int) ^ (n + 2)) := int_pow2_dvd_mono (by omega)
  have h3 : ((2 : Int) ^ 64) ∣ (chebIter n x0 + 1) := Int.dvd_trans h2 h1
  rcases h3 with ⟨q, hq⟩
  have hx : chebIter n x0 = ((2 : Int) ^ 64 - 1) + ((2 : Int) ^ 64) * (q - 1) := by
    rw [Int.mul_sub, Int.mul_one]
    omega
  rw [hx, Int.add_mul_emod_self_left]
  decide

-- ============================================================================
-- SECTION 3: Projective Riccati `PGL_2` Step & Scaling Invariance
-- ============================================================================

/-- `2 × 2` matrix over `α`. -/
structure Mat2 (α : Type) where
  a : α
  b : α
  c : α
  d : α

def mat2IdInt : Mat2 Int := ⟨1, 0, 0, 1⟩

def mat2MulInt (m1 m2 : Mat2 Int) : Mat2 Int :=
  ⟨m1.a * m2.a + m1.b * m2.c, m1.a * m2.b + m1.b * m2.d,
   m1.c * m2.a + m1.d * m2.c, m1.c * m2.b + m1.d * m2.d⟩

def mat2ApplyInt (m : Mat2 Int) (v : Int × Int) : Int × Int :=
  (m.a * v.1 + m.b * v.2, m.c * v.1 + m.d * v.2)

def mat2PowInt (m : Mat2 Int) : Nat → Mat2 Int
  | 0 => mat2IdInt
  | n + 1 => mat2MulInt m (mat2PowInt m n)

def iterProjStep (m : Mat2 Int) : Nat → Int × Int → Int × Int
  | 0, v => v
  | n + 1, v => mat2ApplyInt m (iterProjStep m n v)

theorem pgl2_mul_vec_assoc (m1 m2 : Mat2 Int) (v : Int × Int) :
    mat2ApplyInt (mat2MulInt m1 m2) v = mat2ApplyInt m1 (mat2ApplyInt m2 v) := by
  apply Prod.ext
  · dsimp [mat2ApplyInt, mat2MulInt]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  · dsimp [mat2ApplyInt, mat2MulInt]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega

/-- Theorem 15: Projective Riccati `n`-step invariance `M^n * (p0, q0) = iterate (M * ·) n (p0, q0)`. -/
theorem pgl2_pow_step_invariant (m : Mat2 Int) (v0 : Int × Int) :
    ∀ n : Nat, mat2ApplyInt (mat2PowInt m n) v0 = iterProjStep m n v0 := by
  intro n
  induction n with
  | zero =>
    dsimp [mat2PowInt, mat2IdInt, mat2ApplyInt, iterProjStep]
    apply Prod.ext <;> simp
  | succ k ih =>
    dsimp [mat2PowInt, iterProjStep]
    rw [pgl2_mul_vec_assoc, ih]

/-- Theorem 16: Homogeneous projective scaling invariance `M * (s • v) = s • (M * v)`.
    Certifies projective renormalization (scaling `M` by `1/scale` preserves `[p:q]`). -/
theorem pgl2_projective_scale_invariant (m : Mat2 Int) (s : Int) (v : Int × Int) :
    mat2ApplyInt m (s * v.1, s * v.2) =
      (s * (mat2ApplyInt m v).1, s * (mat2ApplyInt m v).2) := by
  apply Prod.ext
  · dsimp [mat2ApplyInt]
    rw [Int.mul_add, ← Int.mul_assoc m.a s v.1, Int.mul_comm m.a s, Int.mul_assoc,
        ← Int.mul_assoc m.b s v.2, Int.mul_comm m.b s, Int.mul_assoc]
  · dsimp [mat2ApplyInt]
    rw [Int.mul_add, ← Int.mul_assoc m.c s v.1, Int.mul_comm m.c s, Int.mul_assoc,
        ← Int.mul_assoc m.d s v.2, Int.mul_comm m.d s, Int.mul_assoc]

-- ============================================================================
-- SECTION 4: Abstract Semiring Matrix Exponentiation (Standard & Tropical)
-- ============================================================================

/-- Abstract semiring `(S, ⊕, ⊗, 0, 1)` (unifies Standard `(+, *)` and Tropical `(min, +)`). -/
structure Semiring (S : Type) where
  zero : S
  one : S
  add : S → S → S
  mul : S → S → S
  add_assoc : ∀ a b c : S, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : S, add a b = add b a
  zero_add : ∀ a : S, add zero a = a
  add_zero : ∀ a : S, add a zero = a
  mul_assoc : ∀ a b c : S, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : S, mul one a = a
  mul_one : ∀ a : S, mul a one = a
  zero_mul : ∀ a : S, mul zero a = zero
  mul_zero : ∀ a : S, mul a zero = zero
  left_distrib : ∀ a b c : S, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : S, mul (add a b) c = add (mul a c) (mul b c)

def mat2SId {S : Type} (sr : Semiring S) : Mat2 S := ⟨sr.one, sr.zero, sr.zero, sr.one⟩

def mat2SMul {S : Type} (sr : Semiring S) (x y : Mat2 S) : Mat2 S :=
  ⟨sr.add (sr.mul x.a y.a) (sr.mul x.b y.c),
   sr.add (sr.mul x.a y.b) (sr.mul x.b y.d),
   sr.add (sr.mul x.c y.a) (sr.mul x.d y.c),
   sr.add (sr.mul x.c y.b) (sr.mul x.d y.d)⟩

def mat2SPow {S : Type} (sr : Semiring S) (m : Mat2 S) : Nat → Mat2 S
  | 0 => mat2SId sr
  | n + 1 => mat2SMul sr (mat2SPow sr m n) m

private theorem sr_add4 {S : Type} (sr : Semiring S) (a b c d : S) :
    sr.add (sr.add a b) (sr.add c d) = sr.add (sr.add a c) (sr.add b d) := by
  rw [sr.add_assoc, sr.add_assoc]
  have h : sr.add b (sr.add c d) = sr.add c (sr.add b d) := by
    rw [← sr.add_assoc, sr.add_comm b c, sr.add_assoc]
  rw [h, ← sr.add_assoc]

private theorem mat2S_mul_assoc {S : Type} (sr : Semiring S) (x y z : Mat2 S) :
    mat2SMul sr (mat2SMul sr x y) z = mat2SMul sr x (mat2SMul sr y z) := by
  cases x; cases y; cases z
  dsimp [mat2SMul]
  congr 1
  · rw [sr.right_distrib, sr.right_distrib, sr.left_distrib, sr.left_distrib,
        sr.mul_assoc, sr.mul_assoc, sr.mul_assoc, sr.mul_assoc]
    exact sr_add4 sr _ _ _ _
  · rw [sr.right_distrib, sr.right_distrib, sr.left_distrib, sr.left_distrib,
        sr.mul_assoc, sr.mul_assoc, sr.mul_assoc, sr.mul_assoc]
    exact sr_add4 sr _ _ _ _
  · rw [sr.right_distrib, sr.right_distrib, sr.left_distrib, sr.left_distrib,
        sr.mul_assoc, sr.mul_assoc, sr.mul_assoc, sr.mul_assoc]
    exact sr_add4 sr _ _ _ _
  · rw [sr.right_distrib, sr.right_distrib, sr.left_distrib, sr.left_distrib,
        sr.mul_assoc, sr.mul_assoc, sr.mul_assoc, sr.mul_assoc]
    exact sr_add4 sr _ _ _ _

private theorem mat2S_mul_one {S : Type} (sr : Semiring S) (x : Mat2 S) :
    mat2SMul sr x (mat2SId sr) = x := by
  cases x
  dsimp [mat2SMul, mat2SId]
  congr 1 <;> simp [sr.mul_one, sr.mul_zero, sr.add_zero, sr.zero_add]

/-- Theorem 17: Abstract Semiring Matrix Exponentiation Law `M^(a + b) = M^a * M^b`.
    Certifies O(log n) binary exponentiation over ANY semiring `S`. -/
theorem semiring_mat2_pow_add {S : Type} (sr : Semiring S) (m : Mat2 S) (a b : Nat) :
    mat2SPow sr m (a + b) = mat2SMul sr (mat2SPow sr m a) (mat2SPow sr m b) := by
  induction b with
  | zero =>
    simp [mat2SPow, mat2S_mul_one]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    dsimp [mat2SPow]
    rw [ih, mat2S_mul_assoc]

/-- Standard integer semiring `(Int, +, *, 0, 1)`. -/
def stdIntSemiring : Semiring Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Tropical `(min, +)` semiring carrier: `none = +∞`, `some v = v`. -/
abbrev TropMin := Option Int

def tropMinAdd : TropMin → TropMin → TropMin
  | none, y => y
  | x, none => x
  | some a, some b => some (if a ≤ b then a else b)

def tropMinMul : TropMin → TropMin → TropMin
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

/-- Concrete Tropical `(min, +)` semiring instance (proved without Mathlib). -/
def tropMinSemiring : Semiring TropMin where
  zero := none
  one := some 0
  add := tropMinAdd
  mul := tropMinMul
  add_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [tropMinAdd]
    rename_i x y z
    by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ z <;> by_cases h3 : x ≤ z <;> simp [h1, h2, h3] <;> omega
  add_comm := by
    intro a b
    cases a <;> cases b <;> simp [tropMinAdd]
    rename_i x y
    by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x <;> simp [h1, h2] <;> omega
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [tropMinMul, Int.add_assoc]
  one_mul := by intro a; cases a <;> simp [tropMinMul]
  mul_one := by intro a; cases a <;> simp [tropMinMul]
  zero_mul := by intro a; rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [tropMinAdd, tropMinMul]
    rename_i x y z
    by_cases h1 : y ≤ z
    · simp [h1]
    · simp [h1]
  right_distrib := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [tropMinAdd, tropMinMul]
    rename_i x y z
    by_cases h1 : x ≤ y
    · simp [h1]
    · simp [h1]

/-- Theorem 18: Concrete `M^(a+b) = M^a * M^b` instantiation for BOTH Standard `(+, *)`
    and Tropical `(min, +)` semirings! -/
theorem std_int_and_trop_min_pow_add
    (mInt : Mat2 Int) (mTrop : Mat2 TropMin) (a b : Nat) :
    mat2SPow stdIntSemiring mInt (a + b) =
        mat2SMul stdIntSemiring (mat2SPow stdIntSemiring mInt a) (mat2SPow stdIntSemiring mInt b) ∧
    mat2SPow tropMinSemiring mTrop (a + b) =
        mat2SMul tropMinSemiring (mat2SPow tropMinSemiring mTrop a) (mat2SPow tropMinSemiring mTrop b) :=
  ⟨semiring_mat2_pow_add stdIntSemiring mInt a b,
   semiring_mat2_pow_add tropMinSemiring mTrop a b⟩

-- ============================================================================
-- SECTION 5: Rank-1 Two-Sided Linear Monoid `(L, R, S)`
-- ============================================================================

/-- Element `(L, R, S)` of the Rank-1 Two-Sided Linear Monoid over ANY (possibly
    non-commutative) unital ring `R`, acting by `X ↦ L * X * R + S`. -/
structure TwoSided (R : Type) where
  L : R
  R_ : R
  S : R

def twoSidedId {R : Type} (ops : RingOps R) : TwoSided R :=
  ⟨ops.one, ops.one, ops.zero⟩

/-- Associative composition `(L2, R2, S2) ∘ (L1, R1, S1) = (L2*L1, R1*R2, L2*S1*R2 + S2)`. -/
def twoSidedCompose {R : Type} (ops : RingOps R) (e2 e1 : TwoSided R) : TwoSided R :=
  ⟨ops.mul e2.L e1.L,
   ops.mul e1.R_ e2.R_,
   ops.add (ops.mul (ops.mul e2.L e1.S) e2.R_) e2.S⟩

/-- Action `apply (L, R, S) X = L * X * R + S`. -/
def twoSidedApply {R : Type} (ops : RingOps R) (e : TwoSided R) (X : R) : R :=
  ops.add (ops.mul (ops.mul e.L X) e.R_) e.S

/-- Theorem 19: Rank-1 Two-Sided `(L, R, S)` Monoid Associativity & Left/Right Identity
    over ANY (even non-commutative!) unital ring `R`. -/
theorem twosided_monoid_assoc_and_id {R : Type} (ops : RingOps R)
    (e3 e2 e1 : TwoSided R) :
    twoSidedCompose ops (twoSidedCompose ops e3 e2) e1 =
        twoSidedCompose ops e3 (twoSidedCompose ops e2 e1) ∧
    twoSidedCompose ops (twoSidedId ops) e1 = e1 ∧
    twoSidedCompose ops e1 (twoSidedId ops) = e1 := by
  refine ⟨?_, ?_, ?_⟩
  · cases e3 with
    | mk L3 R3 S3 =>
      cases e2 with
      | mk L2 R2 S2 =>
        cases e1 with
        | mk L1 R1 S1 =>
          dsimp [twoSidedCompose]
          congr 1
          · exact ops.mul_assoc L3 L2 L1
          · exact (ops.mul_assoc R1 R2 R3).symm
          · rw [ops.left_distrib, ops.right_distrib, ← ops.add_assoc]
            have h1 : ops.mul (ops.mul (ops.mul L3 L2) S1) (ops.mul R2 R3) =
                ops.mul (ops.mul L3 (ops.mul (ops.mul L2 S1) R2)) R3 := by
              rw [ops.mul_assoc, ops.mul_assoc, ops.mul_assoc, ops.mul_assoc, ops.mul_assoc]
            rw [h1]
  · cases e1
    dsimp [twoSidedCompose, twoSidedId]
    congr 1
    · exact ops.one_mul _
    · exact ops.mul_one _
    · rw [ops.one_mul, ops.mul_one, ops.add_zero]
  · cases e1
    dsimp [twoSidedCompose, twoSidedId]
    congr 1
    · exact ops.mul_one _
    · exact ops.one_mul _
    · rw [ops.mul_zero, ops.zero_mul, ops.zero_add]

/-- Theorem 20: Monoid Action Homomorphism `apply (e2 ∘ e1) X = apply e2 (apply e1 X)`.
    Certifies both O(log n) exponentiation and parallel prefix scan of `X_n = L_n X_{n-1} R_n + S_n`. -/
theorem twosided_monoid_apply_hom {R : Type} (ops : RingOps R)
    (e2 e1 : TwoSided R) (X : R) :
    twoSidedApply ops (twoSidedCompose ops e2 e1) X =
      twoSidedApply ops e2 (twoSidedApply ops e1 X) := by
  dsimp [twoSidedApply, twoSidedCompose]
  rw [ops.left_distrib, ops.right_distrib, ← ops.add_assoc]
  have h1 :
      ops.mul (ops.mul (ops.mul e2.L e1.L) X) (ops.mul e1.R_ e2.R_) =
        ops.mul (ops.mul e2.L (ops.mul (ops.mul e1.L X) e1.R_)) e2.R_ := by
    rw [ops.mul_assoc, ops.mul_assoc, ops.mul_assoc, ops.mul_assoc, ops.mul_assoc]
  rw [h1]

-- ============================================================================
-- SECTION 6: DAG-Stratified Carleman Finite Closure (Exact 4×4 Linear Lift)
-- ============================================================================

/-- Parameters for a 2-stratum DAG-stratified polynomial recurrence:
    - Stratum 1 (linear): `x_{k+1} = a * x_k + b`
    - Stratum 2 (quadratic in Stratum 1, linear in Stratum 2):
      `y_{k+1} = c * y_k + d * x_k^2 + e * x_k + f`
    Because Stratum 1 is affine and the stratum dependency graph is acyclic,
    lifting into the finite monomial basis `(1, x, x^2, y)` closes EXACTLY into
    a `4 × 4` linear recurrence with zero truncation error. -/
structure CarlemanParams where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

/-- Nonlinear 2-stratum state step `(x, y) ↦ (a*x + b, c*y + d*x^2 + e*x + f)`. -/
def carlemanStep (p : CarlemanParams) (st : Int × Int) : Int × Int :=
  (p.a * st.1 + p.b, p.c * st.2 + p.d * (st.1 * st.1) + p.e * st.1 + p.f)

/-- `n`-fold iteration of the 2-stratum polynomial recurrence. -/
def carlemanIter (p : CarlemanParams) : Nat → Int × Int → Int × Int
  | 0, st => st
  | n + 1, st => carlemanStep p (carlemanIter p n st)

/-- 4D integer state vector `(v0, v1, v2, v3)`. -/
structure Vec4 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
deriving DecidableEq, Repr

/-- `4 × 4` integer matrix stored row-wise. -/
structure Mat4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4
deriving DecidableEq, Repr

def vec4Dot (u v : Vec4) : Int :=
  u.v0 * v.v0 + u.v1 * v.v1 + u.v2 * v.v2 + u.v3 * v.v3

def mat4MulVec (M : Mat4) (v : Vec4) : Vec4 :=
  ⟨vec4Dot M.r0 v, vec4Dot M.r1 v, vec4Dot M.r2 v, vec4Dot M.r3 v⟩

def mat4Id : Mat4 :=
  ⟨⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩⟩

def mat4Col0 (M : Mat4) : Vec4 := ⟨M.r0.v0, M.r1.v0, M.r2.v0, M.r3.v0⟩
def mat4Col1 (M : Mat4) : Vec4 := ⟨M.r0.v1, M.r1.v1, M.r2.v1, M.r3.v1⟩
def mat4Col2 (M : Mat4) : Vec4 := ⟨M.r0.v2, M.r1.v2, M.r2.v2, M.r3.v2⟩
def mat4Col3 (M : Mat4) : Vec4 := ⟨M.r0.v3, M.r1.v3, M.r2.v3, M.r3.v3⟩

def mat4Mul (A B : Mat4) : Mat4 :=
  let c0 := mat4Col0 B
  let c1 := mat4Col1 B
  let c2 := mat4Col2 B
  let c3 := mat4Col3 B
  ⟨⟨vec4Dot A.r0 c0, vec4Dot A.r0 c1, vec4Dot A.r0 c2, vec4Dot A.r0 c3⟩,
   ⟨vec4Dot A.r1 c0, vec4Dot A.r1 c1, vec4Dot A.r1 c2, vec4Dot A.r1 c3⟩,
   ⟨vec4Dot A.r2 c0, vec4Dot A.r2 c1, vec4Dot A.r2 c2, vec4Dot A.r2 c3⟩,
   ⟨vec4Dot A.r3 c0, vec4Dot A.r3 c1, vec4Dot A.r3 c2, vec4Dot A.r3 c3⟩⟩

def mat4Pow (M : Mat4) : Nat → Mat4
  | 0 => mat4Id
  | n + 1 => mat4Mul M (mat4Pow M n)

/-- Exact Carleman state lift `(x, y) ↦ (1, x, x^2, y)`. -/
def carlemanLift (st : Int × Int) : Vec4 :=
  ⟨1, st.1, st.1 * st.1, st.2⟩

/-- Exact `4 × 4` Carleman transition matrix for `carlemanStep p`:
    ```
    [ 1,      0,        0,      0 ] [ 1   ]   [ 1                               ]
    [ b,      a,        0,      0 ] [ x   ] = [ a*x + b                         ]
    [ b^2,    2*a*b,    a^2,    0 ] [ x^2 ]   [ (a*x + b)^2                     ]
    [ f,      e,        d,      c ] [ y   ]   [ c*y + d*x^2 + e*x + f           ]
    ``` -/
def carlemanMat (p : CarlemanParams) : Mat4 :=
  ⟨⟨1, 0, 0, 0⟩,
   ⟨p.b, p.a, 0, 0⟩,
   ⟨p.b * p.b, 2 * p.a * p.b, p.a * p.a, 0⟩,
   ⟨p.f, p.e, p.d, p.c⟩⟩

private theorem vec4Dot_mat4MulVec (r : Vec4) (B : Mat4) (v : Vec4) :
    vec4Dot ⟨vec4Dot r (mat4Col0 B), vec4Dot r (mat4Col1 B),
             vec4Dot r (mat4Col2 B), vec4Dot r (mat4Col3 B)⟩ v =
      vec4Dot r (mat4MulVec B v) := by
  dsimp [vec4Dot, mat4MulVec, mat4Col0, mat4Col1, mat4Col2, mat4Col3]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

/-- Theorem 21: `4 × 4` Matrix-Vector Action Associativity `(M1 * M2) * v = M1 * (M2 * v)`. -/
theorem carleman_mat4_mul_vec_assoc (M1 M2 : Mat4) (v : Vec4) :
    mat4MulVec (mat4Mul M1 M2) v = mat4MulVec M1 (mat4MulVec M2 v) := by
  dsimp [mat4MulVec, mat4Mul]
  congr 1
  · exact vec4Dot_mat4MulVec M1.r0 M2 v
  · exact vec4Dot_mat4MulVec M1.r1 M2 v
  · exact vec4Dot_mat4MulVec M1.r2 M2 v
  · exact vec4Dot_mat4MulVec M1.r3 M2 v

/-- Theorem 22: Single-Step Exact Carleman Linearization
    `carlemanMat p * lift(x, y) = lift(carlemanStep p (x, y))`. -/
theorem carleman_step_exact (p : CarlemanParams) (st : Int × Int) :
    mat4MulVec (carlemanMat p) (carlemanLift st) = carlemanLift (carlemanStep p st) := by
  rcases st with ⟨x, y⟩
  dsimp [mat4MulVec, carlemanMat, carlemanLift, carlemanStep, vec4Dot]
  congr 1
  · omega
  · omega
  · have hsq : (p.a * x + p.b) * (p.a * x + p.b) =
        p.b * p.b * 1 + 2 * p.a * p.b * x + p.a * p.a * (x * x) + 0 * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : (p.a * x) * (p.a * x) = p.a * p.a * (x * x) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x p.a x, Int.mul_comm x p.a,
            Int.mul_assoc p.a x x, ← Int.mul_assoc]
      have t2 : (p.a * x) * p.b = p.a * p.b * x := by
        rw [Int.mul_assoc, Int.mul_comm x p.b, ← Int.mul_assoc]
      have t3 : p.b * (p.a * x) = p.a * p.b * x := by
        rw [← Int.mul_assoc, Int.mul_comm p.b p.a]
      have t4 : 2 * p.a * p.b * x = p.a * p.b * x + p.a * p.b * x := by
        rw [Int.mul_assoc 2 p.a p.b, Int.mul_assoc 2 (p.a * p.b) x]
        omega
      rw [t1, t2, t3, t4]
      omega
    exact hsq.symm
  · omega

/-- Theorem 23: **DAG-Stratified Carleman Finite Closure Theorem**.
    For ALL `n : Nat`, ALL parameters `p`, and ALL initial states `(x0, y0)`,
    the `n`-th power of the `4 × 4` linear Carleman matrix applied to `lift(x0, y0)`
    equals `lift(carlemanIter p n (x0, y0))` EXACTLY — certifying exact finite-dimensional
    `O(log n)` matrix-exponentiation collapse of nonlinear DAG-stratified recurrences! -/
theorem carleman_finite_closure (p : CarlemanParams) (st0 : Int × Int) :
    ∀ n : Nat,
      mat4MulVec (mat4Pow (carlemanMat p) n) (carlemanLift st0) =
        carlemanLift (carlemanIter p n st0) := by
  intro n
  induction n with
  | zero =>
    dsimp [mat4Pow, mat4Id, mat4MulVec, vec4Dot, carlemanIter, carlemanLift]
    congr 1 <;> omega
  | succ k ih =>
    dsimp [mat4Pow, carlemanIter]
    rw [carleman_mat4_mul_vec_assoc, ih, carleman_step_exact]

-- ============================================================================
-- SECTION 7: `F_p` Chebyshev / `SL_2(Z/pZ)` Trace-Matrix Doubling Identity
-- ============================================================================

/-- Determinant `a * d - b * c` of a `2 × 2` integer matrix. -/
def mat2DetInt (m : Mat2 Int) : Int :=
  m.a * m.d - m.b * m.c

/-- Trace `a + d` of a `2 × 2` integer matrix. -/
def mat2TraceInt (m : Mat2 Int) : Int :=
  m.a + m.d

/-- Entrywise reduction modulo `p` representing `Mat_2(Z / pZ)`. -/
def mat2Mod (p : Int) (m : Mat2 Int) : Mat2 Int :=
  ⟨m.a % p, m.b % p, m.c % p, m.d % p⟩

/-- Matrix multiplication in `Mat_2(Z / pZ)`. -/
def mat2MulMod (p : Int) (m1 m2 : Mat2 Int) : Mat2 Int :=
  mat2Mod p (mat2MulInt m1 m2)

/-- Matrix power `M^k (mod p)` in `Mat_2(Z / pZ)`. -/
def mat2PowMod (p : Int) (m : Mat2 Int) : Nat → Mat2 Int
  | 0 => mat2Mod p mat2IdInt
  | n + 1 => mat2MulMod p m (mat2PowMod p m n)

/-- Companion matrix `M(x) = [[x, -1], [1, 0]]` over `Int` (`det = 1`, `tr = x`). -/
def chebCompMat (x : Int) : Mat2 Int :=
  ⟨x, -1, 1, 0⟩

/-- Companion matrix `M(x) = [[x, p - 1], [1, 0]] (mod p)` in `SL_2(Z / pZ)`. -/
def chebCompMatMod (p x : Int) : Mat2 Int :=
  mat2Mod p ⟨x, p - 1, 1, 0⟩

/-- Single modular Chebyshev squaring step `t ↦ (t^2 - 2) % p`. -/
def chebStepMod (p t : Int) : Int :=
  (t * t - 2) % p

/-- `n`-fold modular Chebyshev iteration modulo `p`. -/
def chebIterMod (p : Int) : Nat → Int → Int
  | 0, x => x % p
  | n + 1, x => chebStepMod p (chebIterMod p n x)

private theorem mat2_mul_int_assoc (x y z : Mat2 Int) :
    mat2MulInt (mat2MulInt x y) z = mat2MulInt x (mat2MulInt y z) := by
  cases x; cases y; cases z
  dsimp [mat2MulInt]
  congr 1 <;> (simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega)

private theorem mat2_mul_int_one_left (m : Mat2 Int) :
    mat2MulInt mat2IdInt m = m := by
  cases m
  dsimp [mat2MulInt, mat2IdInt]
  congr 1 <;> omega

private theorem mat2_mul_int_one_right (m : Mat2 Int) :
    mat2MulInt m mat2IdInt = m := by
  cases m
  dsimp [mat2MulInt, mat2IdInt]
  congr 1 <;> omega

private theorem mat2_pow_int_add (m : Mat2 Int) (a b : Nat) :
    mat2PowInt m (a + b) = mat2MulInt (mat2PowInt m a) (mat2PowInt m b) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add]
    dsimp [mat2PowInt]
    exact (mat2_mul_int_one_left _).symm
  | succ k ih =>
    have h1 : (k + 1) + b = (k + b) + 1 := by omega
    rw [h1]
    dsimp [mat2PowInt]
    rw [ih, mat2_mul_int_assoc]

private theorem mat2_det_mul (x y : Mat2 Int) :
    mat2DetInt (mat2MulInt x y) = mat2DetInt x * mat2DetInt y := by
  cases x with | mk xa xb xc xd =>
  cases y with | mk ya yb yc yd =>
  dsimp [mat2DetInt, mat2MulInt]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have e1 : xa * ya * (xc * yb) = xa * xc * (ya * yb) := by
    rw [Int.mul_assoc, ← Int.mul_assoc ya xc yb, Int.mul_comm ya xc,
        Int.mul_assoc xc ya yb, ← Int.mul_assoc]
  have e2 : xa * ya * (xd * yd) = xa * xd * (ya * yd) := by
    rw [Int.mul_assoc, ← Int.mul_assoc ya xd yd, Int.mul_comm ya xd,
        Int.mul_assoc xd ya yd, ← Int.mul_assoc]
  have e3 : xb * yc * (xc * yb) = xb * xc * (yb * yc) := by
    rw [Int.mul_assoc, ← Int.mul_assoc yc xc yb, Int.mul_comm yc xc,
        Int.mul_assoc xc yc yb, Int.mul_comm yc yb, ← Int.mul_assoc]
  have e4 : xb * yc * (xd * yd) = xb * xd * (yc * yd) := by
    rw [Int.mul_assoc, ← Int.mul_assoc yc xd yd, Int.mul_comm yc xd,
        Int.mul_assoc xd yc yd, ← Int.mul_assoc]
  have e5 : xa * yb * (xc * ya) = xa * xc * (ya * yb) := by
    rw [Int.mul_assoc, ← Int.mul_assoc yb xc ya, Int.mul_comm yb xc,
        Int.mul_assoc xc yb ya, Int.mul_comm yb ya, ← Int.mul_assoc]
  have e6 : xa * yb * (xd * yc) = xa * xd * (yb * yc) := by
    rw [Int.mul_assoc, ← Int.mul_assoc yb xd yc, Int.mul_comm yb xd,
        Int.mul_assoc xd yb yc, ← Int.mul_assoc]
  have e7 : xb * yd * (xc * ya) = xb * xc * (ya * yd) := by
    rw [Int.mul_assoc, ← Int.mul_assoc yd xc ya, Int.mul_comm yd xc,
        Int.mul_assoc xc yd ya, Int.mul_comm yd ya, ← Int.mul_assoc]
  have e8 : xb * yd * (xd * yc) = xb * xd * (yc * yd) := by
    rw [Int.mul_assoc, ← Int.mul_assoc yd xd yc, Int.mul_comm yd xd,
        Int.mul_assoc xd yd yc, Int.mul_comm yd yc, ← Int.mul_assoc]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  omega

private theorem mat2_det_chebComp_pow (x : Int) :
    ∀ k : Nat, mat2DetInt (mat2PowInt (chebCompMat x) k) = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp [mat2PowInt]
    rw [mat2_det_mul, ih]
    dsimp [chebCompMat, mat2DetInt]
    omega

private theorem int_add_mul_emod (a b c d p : Int) :
    ((a % p) * (b % p) + (c % p) * (d % p)) % p = (a * b + c * d) % p := by
  rw [Int.add_emod, ← Int.mul_emod a b p, ← Int.mul_emod c d p, ← Int.add_emod]

private theorem mat2_mod_mul_hom (p : Int) (m1 m2 : Mat2 Int) :
    mat2MulMod p (mat2Mod p m1) (mat2Mod p m2) = mat2Mod p (mat2MulInt m1 m2) := by
  cases m1; cases m2
  dsimp [mat2MulMod, mat2Mod, mat2MulInt]
  congr 1 <;> exact int_add_mul_emod _ _ _ _ p

private theorem chebCompMatMod_eq_mod (p x : Int) :
    chebCompMatMod p x = mat2Mod p (chebCompMat x) := by
  dsimp [chebCompMatMod, chebCompMat, mat2Mod]
  congr 1
  have hsub : p - 1 = (-1) + p * 1 := by omega
  rw [hsub, Int.add_mul_emod_self_left]

private theorem mat2_pow_mod_eq (p : Int) (m : Mat2 Int) :
    ∀ k : Nat, mat2PowMod p (mat2Mod p m) k = mat2Mod p (mat2PowInt m k) := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
    dsimp [mat2PowMod, mat2PowInt]
    rw [ih, mat2_mod_mul_hom]

private theorem mat2_det_mod_eq (p : Int) (m : Mat2 Int) :
    mat2DetInt (mat2Mod p m) % p = mat2DetInt m % p := by
  cases m
  dsimp [mat2DetInt, mat2Mod]
  rw [Int.sub_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.sub_emod]

private theorem mat2_trace_mod_eq (p : Int) (m : Mat2 Int) :
    mat2TraceInt (mat2Mod p m) % p = mat2TraceInt m % p := by
  cases m
  dsimp [mat2TraceInt, mat2Mod]
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]

/-- Theorem 24: Exact Cayley-Hamilton Trace-Doubling Identity for ALL `2 × 2` integer matrices:
    `tr(A^2) = (tr A)^2 - 2 * det(A)`. -/
theorem sl2_trace_doubling_int (A : Mat2 Int) :
    mat2TraceInt (mat2MulInt A A) =
      mat2TraceInt A * mat2TraceInt A - 2 * mat2DetInt A := by
  cases A with | mk a b c d =>
  dsimp [mat2TraceInt, mat2DetInt, mat2MulInt]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub]
  have h1 : d * a = a * d := Int.mul_comm d a
  have h2 : c * b = b * c := Int.mul_comm c b
  rw [h1, h2]
  omega

/-- Theorem 25: `SL_2(Z/pZ)` Determinant Invariance for Modular Chebyshev Companion Powers:
    for ANY modulus `p > 0`, `x : Int`, and exponent `k : Nat`,
    `det(M(x)^k mod p) ≡ 1 (mod p)`. -/
theorem cheb_comp_det_mod_one (p x : Int) (_hp : 0 < p) (k : Nat) :
    mat2DetInt (mat2PowMod p (chebCompMatMod p x) k) % p = 1 % p := by
  rw [chebCompMatMod_eq_mod, mat2_pow_mod_eq, mat2_det_mod_eq, mat2_det_chebComp_pow]

/-- Theorem 26: **`F_p` Chebyshev Trace-Matrix Doubling Identity**:
    for ANY modulus `p > 0`, seed `x : Int`, and step index `k : Nat`,
    `tr(M(x)^(2k) mod p) ≡ (tr(M(x)^k mod p))^2 - 2 (mod p)`. -/
theorem cheb_fp_trace_doubling (p x : Int) (_hp : 0 < p) (k : Nat) :
    let Mk  := mat2PowMod p (chebCompMatMod p x) k
    let M2k := mat2PowMod p (chebCompMatMod p x) (2 * k)
    mat2TraceInt M2k % p = (mat2TraceInt Mk * mat2TraceInt Mk - 2) % p := by
  dsimp only
  rw [chebCompMatMod_eq_mod, mat2_pow_mod_eq, mat2_pow_mod_eq]
  have h2k : 2 * k = k + k := by omega
  rw [h2k, mat2_pow_int_add, mat2_trace_mod_eq, sl2_trace_doubling_int,
      mat2_det_chebComp_pow, Int.mul_one]
  rw [Int.sub_emod (mat2TraceInt (mat2Mod p _) * mat2TraceInt (mat2Mod p _)) 2 p,
      Int.mul_emod (mat2TraceInt (mat2Mod p _)) (mat2TraceInt (mat2Mod p _)) p,
      mat2_trace_mod_eq,
      ← Int.mul_emod (mat2TraceInt (mat2PowInt (chebCompMat x) k))
                     (mat2TraceInt (mat2PowInt (chebCompMat x) k)) p,
      ← Int.sub_emod]

/-- Theorem 27: Direct Modular Chebyshev Step Equality:
    `chebStepMod p (tr(M(x)^k mod p)) = tr(M(x)^(2k) mod p) % p`. -/
theorem cheb_fp_step_eq_trace_doubling (p x : Int) (hp : 0 < p) (k : Nat) :
    chebStepMod p (mat2TraceInt (mat2PowMod p (chebCompMatMod p x) k)) =
      mat2TraceInt (mat2PowMod p (chebCompMatMod p x) (2 * k)) % p :=
  (cheb_fp_trace_doubling p x hp k).symm

/-- Theorem 28: **Certified `O(log n)` Square-and-Multiply Reduction over `F_p`**:
    `n` iterations of `t ↦ (t^2 - 2) mod p` equal the trace of the `2^n`-th power
    of the `SL_2(Z/pZ)` companion matrix `M(x)` modulo `p` for ALL `p > 0` and ALL `n : Nat`. -/
theorem cheb_fp_iter_eq_pow2_trace (p x : Int) (hp : 0 < p) :
    ∀ n : Nat,
      chebIterMod p n x =
        mat2TraceInt (mat2PowMod p (chebCompMatMod p x) (2 ^ n)) % p := by
  intro n
  induction n with
  | zero =>
    dsimp [chebIterMod]
    rw [chebCompMatMod_eq_mod, mat2_pow_mod_eq]
    dsimp [mat2PowInt, mat2IdInt, chebCompMat, mat2MulInt, mat2TraceInt, mat2Mod]
    simp only [Int.mul_one, Int.add_zero]
    rw [Int.emod_emod]
  | succ m ih =>
    dsimp [chebIterMod]
    rw [ih]
    have hstep_mod : ∀ t : Int, chebStepMod p (t % p) = chebStepMod p t := by
      intro t
      dsimp [chebStepMod]
      rw [Int.sub_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]
    rw [hstep_mod, cheb_fp_step_eq_trace_doubling p x hp (2 ^ m)]
    have hexp : 2 * 2 ^ m = 2 ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hexp]

-- ============================================================================
-- AXIOM AUDIT (strictly within {propext, Classical.choice, Quot.sound})
-- ============================================================================

#print axioms pascal_identity
#print axioms nilpotent_pow_zero_of_ge
#print axioms binom_expansion_ring
#print axioms unipotent_truncated_binomial
#print axioms hensel_odd_inv_step
#print axioms cheb_even_step1_div4
#print axioms cheb_even_hensel_step
#print axioms cheb_even_iter_div
#print axioms cheb_even_mod_2p64
#print axioms cheb_odd_step1_div8
#print axioms cheb_odd_hensel_step
#print axioms cheb_odd_iter_div
#print axioms cheb_odd_mod_2p64
#print axioms pgl2_mul_vec_assoc
#print axioms pgl2_pow_step_invariant
#print axioms pgl2_projective_scale_invariant
#print axioms semiring_mat2_pow_add
#print axioms std_int_and_trop_min_pow_add
#print axioms twosided_monoid_assoc_and_id
#print axioms twosided_monoid_apply_hom
#print axioms carleman_mat4_mul_vec_assoc
#print axioms carleman_step_exact
#print axioms carleman_finite_closure
#print axioms sl2_trace_doubling_int
#print axioms cheb_comp_det_mod_one
#print axioms cheb_fp_trace_doubling
#print axioms cheb_fp_step_eq_trace_doubling
#print axioms cheb_fp_iter_eq_pow2_trace

end ZcvidApaRecursionCert
