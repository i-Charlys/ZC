/-!
# ZcvidApaRecursionCert.lean — Wave 6 Pillar 1 Formal Verification Certificate
# Pure Lean 4.36.0 Core (0 imports, 0 Mathlib, 0 `sorry`, 0 `native_decide`, standard axioms only).

Mechanically certifies all 5 classes of Certified Algebraic Recursion Lifting (APA):

Proved theorems (20 audited theorems):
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

end ZcvidApaRecursionCert
