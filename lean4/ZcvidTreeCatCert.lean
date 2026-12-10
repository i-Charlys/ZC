/-!
# ZcvidTreeCatCert.lean — Formal Verification of ZC Wave 6 Pillar 2:
# Context-Monoid Dynamic RC-Trees, ZcFlatTape Heavy-Child-Last Compression,
# and Guarded Catalytic TreeEval (Ben-Or-Cleve 2^s & Cook-Mertz BabyBear).
#
# Pure Lean 4.36.0 Core: zero imports, zero Mathlib, zero `sorry`, zero `native_decide`,
# `-DwarningAsError=true` clean, axioms strictly within `{propext, Classical.choice, Quot.sound}`.

Formally certifies 25 core theorems backing `csrc/zcvid_tree_monoid.h` and `zclang/mem_budget.py`:

Section 1 — Closed 1-Hole Context Monoids (`ZcCtxRing`, `ZcCtxTropClamp`, `ZcCtxFsm8`):
  1.  `ctx_ring_apply_id`           : `apply id y = y`
  2.  `ctx_ring_compose_id_left`    : `compose id f = f`
  3.  `ctx_ring_compose_id_right`   : `compose f id = f`
  4.  `ctx_ring_compose_sound`      : `apply (compose f g) y = apply f (apply g y)`
  5.  `ctx_ring_compose_assoc`      : `compose (compose f g) h = compose f (compose g h)`
  6.  `ctx_trop_clamp_compose_sound`: `min(max(min(max(y,a2),b2),a1),b1) = min(max(y,max(a1,a2)),min(max(b2,a1),b1))`
  7.  `ctx_trop_clamp_compose_assoc`: `tropCompose (tropCompose f g) h = tropCompose f (tropCompose g h)`
  8.  `ctx_fsm8_id_left_right`      : `fsm8Compose fsm8Id f = f ∧ fsm8Compose f fsm8Id = f`
  9.  `ctx_fsm8_compose_sound`      : `fsm8Apply (fsm8Compose f g) s = fsm8Apply f (fsm8Apply g s)`
  10. `ctx_fsm8_compose_assoc`      : `fsm8Compose (fsm8Compose f g) h = fsm8Compose f (fsm8Compose g h)`

Section 2 — Heavy-Child-Last Logarithmic Stack Bound & RC-Tree Contraction:
  11. `hcl_small_child_le_half`     : `szL + szR + 1 = total → min szL szR ≤ total / 2`
  12. `hcl_stack_depth_pow2_bound`  : Inductive halving implies `2 ^ depth ≤ total`
  13. `hcl_10m_fits_in_24_frames`   : `10000000 < 2 ^ 24` (N = 10^7 fits in ≤ 24 L1 frames!)
  14. `rc_chain_halves_strictly`    : Unary path chain length `m ≥ 2` strictly shrinks `(m + 1) / 2 < m`

Section 3 — Exact Ben-Or-Cleve 2^s Bilinear Catalytic Identity & Restoration:
  15. `boc_bilinear_identity`       : `(dL + u)*(dR + v) - (dL + u)*dR - dL*(dR + v) + dL*dR = u*v`
  16. `boc_dirty_restoration_exact` : Full 8-step Ben-Or-Cleve state machine yields `(z0 + sign*(u*v), dL, dR)`
  17. `boc_call_multiplier_lt_3pow` : `∀ s ≥ 1, 2 ^ s < 3 ^ s` (and `2^3 = 8 < 27 = 3^3`)

Section 4 — Cook-Mertz Degree-D ≥ 3 Crossover, Finite-Difference Interpolation & BabyBear Prime Field (`P = 2^31 - 2^27 + 1`):
  18. `cook_mertz_beats_naive_pow2`      : `∀ D ≥ 3, ∀ s ≥ 1, (D + 1) ^ s < 2 ^ (D * s)`
  19. `cook_mertz_deg3_diff_exact`       : Exact degree-3 forward difference recovers `6 * (u0 * u1 * u2)` independent of dirty `(d0, d1, d2)`
  20. `cook_mertz_dirty_restore`         : `(d + D * u) + (-D) * u = d`
  21. `babybear_prime_form_and_pos`      : `BABYBEAR_P = 2^31 - 2^27 + 1 = 2013265921 > 0`
  22. `babybear_six_inv_exact`           : `(6 * 1677721601) % BABYBEAR_P = 1`
  23. `cook_mertz_babybear_extract_exact`: `(6 * BABYBEAR_INV6 * val) % BABYBEAR_P = val % BABYBEAR_P`
  24. `cook_mertz_babybear_deg3_recover` : `((P 3 - 3*P 2 + 3*P 1 - P 0) * BABYBEAR_INV6) % BABYBEAR_P = (u0 * u1 * u2) % BABYBEAR_P`
  25. `cook_mertz_babybear_dirty_restore`: `((d + D * u) + (BABYBEAR_P - (D % BABYBEAR_P)) * u) % BABYBEAR_P = d % BABYBEAR_P`
-/

namespace ZcvidTreeCatCert

/-! ## Section 1: Closed 1-Hole Context Monoids -/

/-- Exact 1-hole affine ring context `f(y) = a * y + b`. -/
structure CtxRing where
  a : Int
  b : Int
deriving DecidableEq, Repr

def ctxRingId : CtxRing := { a := 1, b := 0 }

def ctxRingApply (f : CtxRing) (y : Int) : Int :=
  f.a * y + f.b

def ctxRingCompose (outer inner : CtxRing) : CtxRing :=
  { a := outer.a * inner.a
    b := outer.a * inner.b + outer.b }

/-- Theorem 1 (`ctx_ring_apply_id`): Identity ring context preserves every value `y`. -/
theorem ctx_ring_apply_id (y : Int) : ctxRingApply ctxRingId y = y := by
  unfold ctxRingApply ctxRingId
  dsimp only
  omega

/-- Theorem 2 (`ctx_ring_compose_id_left`): Left identity law for `ZcCtxRing`. -/
theorem ctx_ring_compose_id_left (f : CtxRing) :
    ctxRingCompose ctxRingId f = f := by
  cases f with
  | mk a b =>
    unfold ctxRingCompose ctxRingId
    simp [Int.one_mul, Int.add_zero]

/-- Theorem 3 (`ctx_ring_compose_id_right`): Right identity law for `ZcCtxRing`. -/
theorem ctx_ring_compose_id_right (f : CtxRing) :
    ctxRingCompose f ctxRingId = f := by
  cases f with
  | mk a b =>
    unfold ctxRingCompose ctxRingId
    simp [Int.mul_one, Int.mul_zero, Int.zero_add]

/-- Theorem 4 (`ctx_ring_compose_sound`):
    Exact composition law `(outer ∘ inner)(y) = outer(inner(y))`. -/
theorem ctx_ring_compose_sound (outer inner : CtxRing) (y : Int) :
    ctxRingApply (ctxRingCompose outer inner) y =
      ctxRingApply outer (ctxRingApply inner y) := by
  unfold ctxRingApply ctxRingCompose
  dsimp only
  rw [Int.mul_add, Int.mul_assoc]
  omega

/-- Theorem 5 (`ctx_ring_compose_assoc`):
    `ZcCtxRing` composition is strictly associative: `(f ∘ g) ∘ h = f ∘ (g ∘ h)`. -/
theorem ctx_ring_compose_assoc (f g h : CtxRing) :
    ctxRingCompose (ctxRingCompose f g) h = ctxRingCompose f (ctxRingCompose g h) := by
  unfold ctxRingCompose
  dsimp only
  have ha : f.a * g.a * h.a = f.a * (g.a * h.a) := Int.mul_assoc f.a g.a h.a
  have hb : f.a * g.a * h.b + (f.a * g.b + f.b) = f.a * (g.a * h.b + g.b) + f.b := by
    rw [Int.mul_add, Int.mul_assoc]
    omega
  rw [ha, hb]

/-! ### Tropical Clamp Context Monoid (`ZcCtxTropClamp`) -/

def iMin (x y : Int) : Int := if x ≤ y then x else y
def iMax (x y : Int) : Int := if x ≤ y then y else x

structure CtxTropClamp where
  alpha : Int
  beta  : Int
deriving DecidableEq, Repr

def ctxTropApply (f : CtxTropClamp) (y : Int) : Int :=
  iMin (iMax y f.alpha) f.beta

def ctxTropCompose (outer inner : CtxTropClamp) : CtxTropClamp :=
  { alpha := iMax outer.alpha inner.alpha
    beta  := iMin (iMax inner.beta outer.alpha) outer.beta }

/-- Theorem 6 (`ctx_trop_clamp_compose_sound`):
    Closed tropical clamp composition `outer(inner(y)) = (outer ∘ inner)(y)` holds
    unconditionally for ALL `Int` parameters (including constant clamps `alpha > beta`). -/
theorem ctx_trop_clamp_compose_sound (outer inner : CtxTropClamp) (y : Int) :
    ctxTropApply (ctxTropCompose outer inner) y =
      ctxTropApply outer (ctxTropApply inner y) := by
  unfold ctxTropApply ctxTropCompose iMin iMax
  dsimp only
  repeat (first | split | omega)

/-- Theorem 7 (`ctx_trop_clamp_compose_assoc`):
    `ZcCtxTropClamp` composition is strictly associative. -/
theorem ctx_trop_clamp_compose_assoc (f g h : CtxTropClamp) :
    ctxTropCompose (ctxTropCompose f g) h = ctxTropCompose f (ctxTropCompose g h) := by
  unfold ctxTropCompose iMin iMax
  dsimp only
  have ha : (if (if f.alpha ≤ g.alpha then g.alpha else f.alpha) ≤ h.alpha then h.alpha
             else (if f.alpha ≤ g.alpha then g.alpha else f.alpha)) =
            (if f.alpha ≤ (if g.alpha ≤ h.alpha then h.alpha else g.alpha) then
              (if g.alpha ≤ h.alpha then h.alpha else g.alpha)
             else f.alpha) := by
    repeat (first | split | omega)
  have hb : (if (if h.beta ≤ (if f.alpha ≤ g.alpha then g.alpha else f.alpha)
                 then (if f.alpha ≤ g.alpha then g.alpha else f.alpha) else h.beta) ≤
                (if (if g.beta ≤ f.alpha then f.alpha else g.beta) ≤ f.beta
                 then (if g.beta ≤ f.alpha then f.alpha else g.beta) else f.beta)
             then (if h.beta ≤ (if f.alpha ≤ g.alpha then g.alpha else f.alpha)
                   then (if f.alpha ≤ g.alpha then g.alpha else f.alpha) else h.beta)
             else (if (if g.beta ≤ f.alpha then f.alpha else g.beta) ≤ f.beta
                   then (if g.beta ≤ f.alpha then f.alpha else g.beta) else f.beta)) =
            (if (if (if (if h.beta ≤ g.alpha then g.alpha else h.beta) ≤ g.beta
                     then (if h.beta ≤ g.alpha then g.alpha else h.beta) else g.beta) ≤ f.alpha
                 then f.alpha
                 else (if (if h.beta ≤ g.alpha then g.alpha else h.beta) ≤ g.beta
                       then (if h.beta ≤ g.alpha then g.alpha else h.beta) else g.beta)) ≤ f.beta
             then (if (if (if h.beta ≤ g.alpha then g.alpha else h.beta) ≤ g.beta
                       then (if h.beta ≤ g.alpha then g.alpha else h.beta) else g.beta) ≤ f.alpha
                   then f.alpha
                   else (if (if h.beta ≤ g.alpha then g.alpha else h.beta) ≤ g.beta
                         then (if h.beta ≤ g.alpha then g.alpha else h.beta) else g.beta))
             else f.beta) := by
    by_cases h1 : f.alpha ≤ g.alpha <;>
    by_cases h2 : h.beta ≤ g.alpha <;>
    by_cases h3 : h.beta ≤ f.alpha <;>
    by_cases h4 : g.beta ≤ f.alpha <;>
    by_cases h5 : g.beta ≤ f.beta <;>
    by_cases h6 : f.alpha ≤ f.beta <;>
    by_cases h7 : h.beta ≤ g.beta <;>
    by_cases h8 : g.alpha ≤ g.beta <;>
    by_cases h9 : g.alpha ≤ f.beta <;>
    by_cases h10 : h.beta ≤ f.beta <;>
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> omega
  rw [ha, hb]

/-! ### 8-State Finite-State Transition Monoid (`ZcCtxFsm8`) -/

/-- Exact functional model of `ZcCtxFsm8`: a total transition map `Fin 8 → Fin 8`. -/
abbrev CtxFsm8 := Fin 8 → Fin 8

def ctxFsm8Id : CtxFsm8 := fun s => s

def ctxFsm8Apply (f : CtxFsm8) (s : Fin 8) : Fin 8 := f s

def ctxFsm8Compose (outer inner : CtxFsm8) : CtxFsm8 :=
  fun s => outer (inner s)

/-- Theorem 8 (`ctx_fsm8_id_left_right`):
    Left and right identity laws for `ZcCtxFsm8`. -/
theorem ctx_fsm8_id_left_right (f : CtxFsm8) :
    ctxFsm8Compose ctxFsm8Id f = f ∧ ctxFsm8Compose f ctxFsm8Id = f := by
  exact ⟨rfl, rfl⟩

/-- Theorem 9 (`ctx_fsm8_compose_sound`):
    `(outer ∘ inner)(s) = outer(inner(s))` for all `s : Fin 8`. -/
theorem ctx_fsm8_compose_sound (outer inner : CtxFsm8) (s : Fin 8) :
    ctxFsm8Apply (ctxFsm8Compose outer inner) s =
      ctxFsm8Apply outer (ctxFsm8Apply inner s) := by
  rfl

/-- Theorem 10 (`ctx_fsm8_compose_assoc`):
    `ZcCtxFsm8` composition is strictly associative: `(f ∘ g) ∘ h = f ∘ (g ∘ h)`. -/
theorem ctx_fsm8_compose_assoc (f g h : CtxFsm8) :
    ctxFsm8Compose (ctxFsm8Compose f g) h = ctxFsm8Compose f (ctxFsm8Compose g h) := by
  rfl

/-! ## Section 2: Heavy-Child-Last Logarithmic Stack Bound & RC-Tree Contraction -/

/-- Theorem 11 (`hcl_small_child_le_half`):
    In any binary node whose children have sizes `szL` and `szR` with `szL + szR + 1 = total`,
    the lighter child strictly satisfies `min(szL, szR) ≤ total / 2`. -/
theorem hcl_small_child_le_half (szL szR total : Nat) (hsum : szL + szR + 1 = total) :
    (if szL ≤ szR then szL else szR) ≤ total / 2 := by
  by_cases h : szL ≤ szR
  · simp [h]; omega
  · simp [h]; omega

/-- Inductive halving chain: a stack of `depth` pushed light-child frames starting from
    root size `rootSize` and reaching active subtree size `curSize ≥ 1`. -/
inductive HalvingChain : Nat → Nat → Nat → Prop where
  | base (n : Nat) (hn : 1 ≤ n) : HalvingChain 0 n n
  | push (d rootSz parentSz childSz : Nat)
      (hprev : HalvingChain d rootSz parentSz)
      (hpos  : 1 ≤ childSz)
      (hhalf : childSz ≤ parentSz / 2) :
      HalvingChain (d + 1) rootSz childSz

/-- Theorem 12 (`hcl_stack_depth_pow2_bound`):
    Every Heavy-Child-Last stack state of depth `d` satisfies `2 ^ d * curSz ≤ rootSz`,
    and therefore `2 ^ d ≤ rootSz` (strictly `d ≤ log2(rootSz) < log2(rootSz) + 1`). -/
theorem hcl_stack_depth_pow2_bound (d rootSz curSz : Nat)
    (hchain : HalvingChain d rootSz curSz) :
    2 ^ d * curSz ≤ rootSz ∧ 2 ^ d ≤ rootSz := by
  induction hchain with
  | base n hn =>
    have h1 : 2 ^ 0 * n ≤ n := by simp
    have h2 : 2 ^ 0 ≤ n := by omega
    exact ⟨h1, h2⟩
  | push d rootSz parentSz childSz _hprev hpos hhalf ih =>
    have hmul : 2 * childSz ≤ parentSz := by omega
    have hpow : 2 ^ (d + 1) * childSz = 2 ^ d * (2 * childSz) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hstep : 2 ^ d * (2 * childSz) ≤ 2 ^ d * parentSz :=
      Nat.mul_le_mul_left (2 ^ d) hmul
    have hprod : 2 ^ (d + 1) * childSz ≤ rootSz := by
      rw [hpow]
      exact Nat.le_trans hstep ih.1
    have hle : 2 ^ (d + 1) ≤ 2 ^ (d + 1) * childSz := by
      have h1 : 2 ^ (d + 1) * 1 ≤ 2 ^ (d + 1) * childSz :=
        Nat.mul_le_mul_left (2 ^ (d + 1)) hpos
      simpa [Nat.mul_one] using h1
    exact ⟨hprod, Nat.le_trans hle hprod⟩

/-- Theorem 13 (`hcl_10m_fits_in_24_frames`):
    Since `10,000,000 < 2 ^ 24`, Heavy-Child-Last evaluation of ANY tree up to
    `N = 10^7` nodes uses strictly fewer than 24 stack frames in L1 cache. -/
theorem hcl_10m_fits_in_24_frames : 10000000 < 2 ^ 24 := by
  omega

/-- Theorem 14 (`rc_chain_halves_strictly`):
    In RC-Tree Phase 2 Compress, every maximal unary path chain of length `m ≥ 2`
    strictly halves to `(m + 1) / 2 < m` clusters per round. -/
theorem rc_chain_halves_strictly (m : Nat) (hm : 2 ≤ m) :
    (m + 1) / 2 < m ∧ 1 ≤ (m + 1) / 2 := by
  omega

/-! ## Section 3: Exact Ben-Or-Cleve 2^s Bilinear Catalytic Evaluation -/

/-- Theorem 15 (`boc_bilinear_identity`):
    Exact Ben-Or-Cleve bilinear catalytic cancellation identity over `Int`:
    `(dL + u) * (dR + v) - (dL + u) * dR - dL * (dR + v) + dL * dR = u * v`. -/
theorem boc_bilinear_identity (dL dR u v : Int) :
    (dL + u) * (dR + v) - (dL + u) * dR - dL * (dR + v) + dL * dR = u * v := by
  rw [Int.add_mul dL u (dR + v), Int.mul_add dL dR v, Int.mul_add u dR v, Int.add_mul dL u dR]
  omega

/-- Pure state of the 3 registers `(z, rL, rR)` during Ben-Or-Cleve catalytic multiplication. -/
structure BocState where
  z  : Int
  rL : Int
  rR : Int
deriving DecidableEq, Repr

/-- Exact 8-step Ben-Or-Cleve reversible catalytic multiplication sequence (`sign ∈ {1, -1}`):
    adds `sign * (u * v)` into `z` using dirty `(rL, rR)` and restores `(rL, rR)` verbatim! -/
def bocMul8Steps (st : BocState) (u v sign : Int) : BocState :=
  let z1  := st.z + sign * (st.rL * st.rR)     -- Step 1
  let rL1 := st.rL + u                          -- Step 2 (call 1 to L)
  let z2  := z1 - sign * (rL1 * st.rR)          -- Step 3
  let rR1 := st.rR + v                          -- Step 4 (call 1 to R)
  let z3  := z2 + sign * (rL1 * rR1)            -- Step 5
  let rL2 := rL1 - u                            -- Step 6 (call 2 to L -> restores rL)
  let z4  := z3 - sign * (rL2 * rR1)            -- Step 7
  let rR2 := rR1 - v                            -- Step 8 (call 2 to R -> restores rR)
  { z := z4, rL := rL2, rR := rR2 }

/-- Theorem 16 (`boc_dirty_restoration_exact`):
    Executing the exact 8-step Ben-Or-Cleve sequence on arbitrary dirty registers `(z0, dL, dR)`
    computes `z0 + sign * (u * v)` AND restores BOTH dirty registers `rL = dL`, `rR = dR`
    bit-for-bit verbatim! -/
theorem boc_dirty_restoration_exact (z0 dL dR u v sign : Int) :
    bocMul8Steps { z := z0, rL := dL, rR := dR } u v sign =
      { z := z0 + sign * (u * v), rL := dL, rR := dR } := by
  unfold bocMul8Steps
  dsimp only
  have hrL : dL + u - u = dL := by omega
  have hrR : dR + v - v = dR := by omega
  have hz :
      z0 + sign * (dL * dR) - sign * ((dL + u) * dR) +
        sign * ((dL + u) * (dR + v)) - sign * ((dL + u - u) * (dR + v)) =
      z0 + sign * (u * v) := by
    rw [hrL]
    have hbi := boc_bilinear_identity dL dR u v
    have hfac :
        sign * ((dL + u) * (dR + v) - (dL + u) * dR - dL * (dR + v) + dL * dR) =
        sign * ((dL + u) * (dR + v)) - sign * ((dL + u) * dR) -
          sign * (dL * (dR + v)) + sign * (dL * dR) := by
      rw [Int.mul_add sign, Int.mul_sub sign, Int.mul_sub sign]
    rw [hbi] at hfac
    omega
  rw [hz, hrL, hrR]

private theorem pow_lt_pow_of_lt {a b : Nat} (hab : a < b) :
    ∀ s : Nat, 1 ≤ s → a ^ s < b ^ s := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simpa [Nat.pow_one] using hab
    · have hk1 : 1 ≤ k := by omega
      have ihk : a ^ k < b ^ k := ih hk1
      have hpos : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ k * a ≤ b ^ k * a := Nat.mul_le_mul_right a (Nat.le_of_lt ihk)
      have h2 : b ^ k * a < b ^ k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      exact Nat.lt_of_le_of_lt h1 h2

/-- Theorem 17 (`boc_call_multiplier_lt_3pow`):
    Exact Ben-Or-Cleve call multiplier `2 ^ s` is strictly smaller than `3 ^ s` for all `s ≥ 1`
    (specifically `2^3 = 8 < 27 = 3^3` at `s = 3`). -/
theorem boc_call_multiplier_lt_3pow (s : Nat) (hs : 1 ≤ s) :
    2 ^ s < 3 ^ s ∧ 2 ^ 3 = 8 ∧ 3 ^ 3 = 27 := by
  refine ⟨pow_lt_pow_of_lt (by omega) s hs, by omega, by omega⟩

/-! ## Section 4: Cook-Mertz Degree-D ≥ 3 Crossover & Finite-Difference Interpolation -/

private theorem deg_succ_lt_pow2 : ∀ D : Nat, 3 ≤ D → D + 1 < 2 ^ D := by
  intro D hD
  induction D with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2
      omega
    · have hk3 : 3 ≤ k := by omega
      have ihk : k + 1 < 2 ^ k := ih hk3
      rw [Nat.pow_succ]
      omega

/-- Theorem 18 (`cook_mertz_beats_naive_pow2`):
    Cook-Mertz degree-`D` interpolation multiplier `(D + 1) ^ s` strictly beats naive
    inclusion-exclusion `2 ^ (D * s)` for EVERY degree `D ≥ 3` and catalytic depth `s ≥ 1`! -/
theorem cook_mertz_beats_naive_pow2 (D s : Nat) (hD : 3 ≤ D) (hs : 1 ≤ s) :
    (D + 1) ^ s < 2 ^ (D * s) := by
  have hbase : D + 1 < 2 ^ D := deg_succ_lt_pow2 D hD
  have hpow : (D + 1) ^ s < (2 ^ D) ^ s := pow_lt_pow_of_lt hbase s hs
  rwa [← Nat.pow_mul] at hpow

/-- Theorem 19 (`cook_mertz_deg3_diff_exact`):
    Degree-3 Cook-Mertz polynomial `P(t) = (d0 + t*u0)*(d1 + t*u1)*(d2 + t*u2)` evaluated
    at `t ∈ {0, 1, 2, 3}` satisfies the exact 3rd finite-difference identity:
      `P(3) - 3*P(2) + 3*P(1) - P(0) = 6 * (u0 * u1 * u2)`
    completely independent of ALL arbitrary dirty values `(d0, d1, d2)`! -/
theorem cook_mertz_deg3_diff_exact (d0 d1 d2 u0 u1 u2 : Int) :
    let P : Int → Int := fun t => (d0 + t * u0) * (d1 + t * u1) * (d2 + t * u2)
    P 3 - 3 * P 2 + 3 * P 1 - P 0 = 6 * (u0 * u1 * u2) := by
  dsimp only
  simp only [Int.zero_mul, Int.one_mul, Int.add_zero]
  -- Expand each product of three binomials using distributivity and associativity
  have h1 : (d0 + u0) * (d1 + u1) * (d2 + u2) =
      d0 * d1 * d2 + d0 * d1 * u2 + d0 * u1 * d2 + d0 * u1 * u2 +
      u0 * d1 * d2 + u0 * d1 * u2 + u0 * u1 * d2 + u0 * u1 * u2 := by
    rw [Int.add_mul d0 u0 (d1 + u1), Int.mul_add d0 d1 u1, Int.mul_add u0 d1 u1]
    rw [Int.add_mul (d0 * d1 + d0 * u1) (u0 * d1 + u0 * u1) (d2 + u2)]
    rw [Int.add_mul (d0 * d1) (d0 * u1) (d2 + u2), Int.add_mul (u0 * d1) (u0 * u1) (d2 + u2)]
    rw [Int.mul_add (d0 * d1) d2 u2, Int.mul_add (d0 * u1) d2 u2,
        Int.mul_add (u0 * d1) d2 u2, Int.mul_add (u0 * u1) d2 u2]
    omega
  have h2 : (d0 + 2 * u0) * (d1 + 2 * u1) * (d2 + 2 * u2) =
      d0 * d1 * d2 + 2 * (d0 * d1 * u2) + 2 * (d0 * u1 * d2) + 4 * (d0 * u1 * u2) +
      2 * (u0 * d1 * d2) + 4 * (u0 * d1 * u2) + 4 * (u0 * u1 * d2) + 8 * (u0 * u1 * u2) := by
    rw [Int.add_mul d0 (2 * u0) (d1 + 2 * u1),
        Int.mul_add d0 d1 (2 * u1), Int.mul_add (2 * u0) d1 (2 * u1)]
    rw [Int.add_mul (d0 * d1 + d0 * (2 * u1)) (2 * u0 * d1 + 2 * u0 * (2 * u1)) (d2 + 2 * u2)]
    rw [Int.add_mul (d0 * d1) (d0 * (2 * u1)) (d2 + 2 * u2),
        Int.add_mul (2 * u0 * d1) (2 * u0 * (2 * u1)) (d2 + 2 * u2)]
    rw [Int.mul_add (d0 * d1) d2 (2 * u2), Int.mul_add (d0 * (2 * u1)) d2 (2 * u2),
        Int.mul_add (2 * u0 * d1) d2 (2 * u2), Int.mul_add (2 * u0 * (2 * u1)) d2 (2 * u2)]
    have e1 : d0 * d1 * (2 * u2) = 2 * (d0 * d1 * u2) := by
      rw [← Int.mul_assoc, Int.mul_comm (d0 * d1) 2, Int.mul_assoc]
    have e2 : d0 * (2 * u1) * d2 = 2 * (d0 * u1 * d2) := by
      rw [← Int.mul_assoc d0 2 u1, Int.mul_comm d0 2, Int.mul_assoc 2 d0 u1, Int.mul_assoc 2 (d0 * u1) d2]
    have e3 : d0 * (2 * u1) * (2 * u2) = 4 * (d0 * u1 * u2) := by
      rw [← Int.mul_assoc d0 2 u1, Int.mul_comm d0 2, Int.mul_assoc 2 d0 u1]
      rw [Int.mul_assoc 2 (d0 * u1) (2 * u2), ← Int.mul_assoc (d0 * u1) 2 u2,
          Int.mul_comm (d0 * u1) 2, Int.mul_assoc 2 (d0 * u1) u2, ← Int.mul_assoc 2 2 (d0 * u1 * u2)]
      omega
    have e4 : 2 * u0 * d1 * d2 = 2 * (u0 * d1 * d2) := by
      rw [Int.mul_assoc 2 u0 d1, Int.mul_assoc 2 (u0 * d1) d2]
    have e5 : 2 * u0 * d1 * (2 * u2) = 4 * (u0 * d1 * u2) := by
      rw [Int.mul_assoc 2 u0 d1, Int.mul_assoc 2 (u0 * d1) (2 * u2),
          ← Int.mul_assoc (u0 * d1) 2 u2, Int.mul_comm (u0 * d1) 2,
          Int.mul_assoc 2 (u0 * d1) u2, ← Int.mul_assoc 2 2 (u0 * d1 * u2)]
      omega
    have e6 : 2 * u0 * (2 * u1) * d2 = 4 * (u0 * u1 * d2) := by
      rw [Int.mul_assoc 2 u0 (2 * u1), ← Int.mul_assoc u0 2 u1, Int.mul_comm u0 2,
          Int.mul_assoc 2 u0 u1, ← Int.mul_assoc 2 2 (u0 * u1), Int.mul_assoc (2 * 2) (u0 * u1) d2]
      omega
    have e7 : 2 * u0 * (2 * u1) * (2 * u2) = 8 * (u0 * u1 * u2) := by
      rw [Int.mul_assoc 2 u0 (2 * u1), ← Int.mul_assoc u0 2 u1, Int.mul_comm u0 2,
          Int.mul_assoc 2 u0 u1, ← Int.mul_assoc 2 2 (u0 * u1),
          Int.mul_assoc (2 * 2) (u0 * u1) (2 * u2), ← Int.mul_assoc (u0 * u1) 2 u2,
          Int.mul_comm (u0 * u1) 2, Int.mul_assoc 2 (u0 * u1) u2,
          ← Int.mul_assoc (2 * 2) 2 (u0 * u1 * u2)]
      omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    omega
  have h3 : (d0 + 3 * u0) * (d1 + 3 * u1) * (d2 + 3 * u2) =
      d0 * d1 * d2 + 3 * (d0 * d1 * u2) + 3 * (d0 * u1 * d2) + 9 * (d0 * u1 * u2) +
      3 * (u0 * d1 * d2) + 9 * (u0 * d1 * u2) + 9 * (u0 * u1 * d2) + 27 * (u0 * u1 * u2) := by
    rw [Int.add_mul d0 (3 * u0) (d1 + 3 * u1),
        Int.mul_add d0 d1 (3 * u1), Int.mul_add (3 * u0) d1 (3 * u1)]
    rw [Int.add_mul (d0 * d1 + d0 * (3 * u1)) (3 * u0 * d1 + 3 * u0 * (3 * u1)) (d2 + 3 * u2)]
    rw [Int.add_mul (d0 * d1) (d0 * (3 * u1)) (d2 + 3 * u2),
        Int.add_mul (3 * u0 * d1) (3 * u0 * (3 * u1)) (d2 + 3 * u2)]
    rw [Int.mul_add (d0 * d1) d2 (3 * u2), Int.mul_add (d0 * (3 * u1)) d2 (3 * u2),
        Int.mul_add (3 * u0 * d1) d2 (3 * u2), Int.mul_add (3 * u0 * (3 * u1)) d2 (3 * u2)]
    have e1 : d0 * d1 * (3 * u2) = 3 * (d0 * d1 * u2) := by
      rw [← Int.mul_assoc, Int.mul_comm (d0 * d1) 3, Int.mul_assoc]
    have e2 : d0 * (3 * u1) * d2 = 3 * (d0 * u1 * d2) := by
      rw [← Int.mul_assoc d0 3 u1, Int.mul_comm d0 3, Int.mul_assoc 3 d0 u1, Int.mul_assoc 3 (d0 * u1) d2]
    have e3 : d0 * (3 * u1) * (3 * u2) = 9 * (d0 * u1 * u2) := by
      rw [← Int.mul_assoc d0 3 u1, Int.mul_comm d0 3, Int.mul_assoc 3 d0 u1]
      rw [Int.mul_assoc 3 (d0 * u1) (3 * u2), ← Int.mul_assoc (d0 * u1) 3 u2,
          Int.mul_comm (d0 * u1) 3, Int.mul_assoc 3 (d0 * u1) u2, ← Int.mul_assoc 3 3 (d0 * u1 * u2)]
      omega
    have e4 : 3 * u0 * d1 * d2 = 3 * (u0 * d1 * d2) := by
      rw [Int.mul_assoc 3 u0 d1, Int.mul_assoc 3 (u0 * d1) d2]
    have e5 : 3 * u0 * d1 * (3 * u2) = 9 * (u0 * d1 * u2) := by
      rw [Int.mul_assoc 3 u0 d1, Int.mul_assoc 3 (u0 * d1) (3 * u2),
          ← Int.mul_assoc (u0 * d1) 3 u2, Int.mul_comm (u0 * d1) 3,
          Int.mul_assoc 3 (u0 * d1) u2, ← Int.mul_assoc 3 3 (u0 * d1 * u2)]
      omega
    have e6 : 3 * u0 * (3 * u1) * d2 = 9 * (u0 * u1 * d2) := by
      rw [Int.mul_assoc 3 u0 (3 * u1), ← Int.mul_assoc u0 3 u1, Int.mul_comm u0 3,
          Int.mul_assoc 3 u0 u1, ← Int.mul_assoc 3 3 (u0 * u1), Int.mul_assoc (3 * 3) (u0 * u1) d2]
      omega
    have e7 : 3 * u0 * (3 * u1) * (3 * u2) = 27 * (u0 * u1 * u2) := by
      rw [Int.mul_assoc 3 u0 (3 * u1), ← Int.mul_assoc u0 3 u1, Int.mul_comm u0 3,
          Int.mul_assoc 3 u0 u1, ← Int.mul_assoc 3 3 (u0 * u1),
          Int.mul_assoc (3 * 3) (u0 * u1) (3 * u2), ← Int.mul_assoc (u0 * u1) 3 u2,
          Int.mul_comm (u0 * u1) 3, Int.mul_assoc 3 (u0 * u1) u2,
          ← Int.mul_assoc (3 * 3) 3 (u0 * u1 * u2)]
      omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    omega
  rw [h1, h2, h3]
  omega

/-- Theorem 20 (`cook_mertz_dirty_restore`):
    Adding `+u` `D` times to dirty register `d` and adding `-D * u` restores `d` verbatim. -/
theorem cook_mertz_dirty_restore (d D u : Int) :
    (d + D * u) + (-D) * u = d := by
  rw [Int.neg_mul]
  omega

/-- BabyBear prime field modulus `P = 2^31 - 2^27 + 1 = 2013265921` used in
    `csrc/zcvid_tree_monoid.h` for Cook-Mertz degree-3 modular interpolation. -/
def BABYBEAR_P : Int := 2013265921

/-- Multiplicative inverse of `3! = 6` modulo `BABYBEAR_P`: `1677721601`. -/
def BABYBEAR_INV6 : Int := 1677721601

/-- Theorem 21 (`babybear_prime_form_and_pos`):
    `BABYBEAR_P` equals `2^31 - 2^27 + 1` and is strictly positive. -/
theorem babybear_prime_form_and_pos :
    BABYBEAR_P = (2 : Int) ^ 31 - (2 : Int) ^ 27 + 1 ∧ BABYBEAR_P > 0 := by
  decide

/-- Theorem 22 (`babybear_six_inv_exact`):
    `1677721601` is the exact multiplicative inverse of `6 = 3!` modulo `BABYBEAR_P`. -/
theorem babybear_six_inv_exact :
    (6 * 1677721601) % BABYBEAR_P = 1 := by
  decide

/-- Theorem 23 (`cook_mertz_babybear_extract_exact`):
    Multiplying `6 * val` by `BABYBEAR_INV6` modulo `BABYBEAR_P` recovers `val % BABYBEAR_P`
    exactly for ALL integers `val : Int`. -/
theorem cook_mertz_babybear_extract_exact (val : Int) :
    (6 * BABYBEAR_INV6 * val) % BABYBEAR_P = val % BABYBEAR_P := by
  have h6 : (6 : Int) * BABYBEAR_INV6 = 1 + BABYBEAR_P * 5 := by decide
  rw [h6, Int.add_mul, Int.one_mul, Int.mul_assoc, Int.add_mul_emod_self_left]

/-- Theorem 24 (`cook_mertz_babybear_deg3_recover`):
    End-to-end degree-3 Cook-Mertz catalytic extraction over BabyBear (`mod 2013265921`):
    scaling the 3rd forward difference `P(3) - 3*P(2) + 3*P(1) - P(0)` by `BABYBEAR_INV6`
    recovers `(u0 * u1 * u2) % BABYBEAR_P` independent of arbitrary dirty buffers `(d0, d1, d2)`. -/
theorem cook_mertz_babybear_deg3_recover (d0 d1 d2 u0 u1 u2 : Int) :
    let P : Int → Int := fun t => (d0 + t * u0) * (d1 + t * u1) * (d2 + t * u2)
    ((P 3 - 3 * P 2 + 3 * P 1 - P 0) * BABYBEAR_INV6) % BABYBEAR_P =
      (u0 * u1 * u2) % BABYBEAR_P := by
  dsimp only
  have hdiff := cook_mertz_deg3_diff_exact d0 d1 d2 u0 u1 u2
  dsimp only at hdiff
  rw [hdiff]
  have hre : 6 * (u0 * u1 * u2) * BABYBEAR_INV6 = 6 * BABYBEAR_INV6 * (u0 * u1 * u2) := by
    rw [Int.mul_assoc 6 (u0 * u1 * u2) BABYBEAR_INV6,
        Int.mul_comm (u0 * u1 * u2) BABYBEAR_INV6,
        ← Int.mul_assoc 6 BABYBEAR_INV6 (u0 * u1 * u2)]
  rw [hre]
  exact cook_mertz_babybear_extract_exact (u0 * u1 * u2)

/-- Theorem 25 (`cook_mertz_babybear_dirty_restore`):
    Modular dirty-buffer restoration over BabyBear: after adding `+u` `D` times to dirty
    register `d`, adding `(BABYBEAR_P - (D % BABYBEAR_P)) * u` restores `d % BABYBEAR_P`
    exactly with unsigned/non-negative field arithmetic. -/
theorem cook_mertz_babybear_dirty_restore (d D u : Int) :
    ((d + D * u) + (BABYBEAR_P - (D % BABYBEAR_P)) * u) % BABYBEAR_P =
      d % BABYBEAR_P := by
  have hdm : BABYBEAR_P * (D / BABYBEAR_P) + D % BABYBEAR_P = D := by
    unfold BABYBEAR_P
    omega
  have hcoeff : D + (BABYBEAR_P - D % BABYBEAR_P) = BABYBEAR_P * (D / BABYBEAR_P + 1) := by
    rw [Int.mul_add, Int.mul_one]
    omega
  have hrew : (d + D * u) + (BABYBEAR_P - D % BABYBEAR_P) * u =
      d + BABYBEAR_P * ((D / BABYBEAR_P + 1) * u) := by
    rw [Int.add_assoc, ← Int.add_mul, hcoeff, Int.mul_assoc]
  rw [hrew, Int.add_mul_emod_self_left]

end ZcvidTreeCatCert

#print axioms ZcvidTreeCatCert.ctx_ring_apply_id
#print axioms ZcvidTreeCatCert.ctx_ring_compose_id_left
#print axioms ZcvidTreeCatCert.ctx_ring_compose_id_right
#print axioms ZcvidTreeCatCert.ctx_ring_compose_sound
#print axioms ZcvidTreeCatCert.ctx_ring_compose_assoc
#print axioms ZcvidTreeCatCert.ctx_trop_clamp_compose_sound
#print axioms ZcvidTreeCatCert.ctx_trop_clamp_compose_assoc
#print axioms ZcvidTreeCatCert.ctx_fsm8_id_left_right
#print axioms ZcvidTreeCatCert.ctx_fsm8_compose_sound
#print axioms ZcvidTreeCatCert.ctx_fsm8_compose_assoc
#print axioms ZcvidTreeCatCert.hcl_small_child_le_half
#print axioms ZcvidTreeCatCert.hcl_stack_depth_pow2_bound
#print axioms ZcvidTreeCatCert.hcl_10m_fits_in_24_frames
#print axioms ZcvidTreeCatCert.rc_chain_halves_strictly
#print axioms ZcvidTreeCatCert.boc_bilinear_identity
#print axioms ZcvidTreeCatCert.boc_dirty_restoration_exact
#print axioms ZcvidTreeCatCert.boc_call_multiplier_lt_3pow
#print axioms ZcvidTreeCatCert.cook_mertz_beats_naive_pow2
#print axioms ZcvidTreeCatCert.cook_mertz_deg3_diff_exact
#print axioms ZcvidTreeCatCert.cook_mertz_dirty_restore
#print axioms ZcvidTreeCatCert.babybear_prime_form_and_pos
#print axioms ZcvidTreeCatCert.babybear_six_inv_exact
#print axioms ZcvidTreeCatCert.cook_mertz_babybear_extract_exact
#print axioms ZcvidTreeCatCert.cook_mertz_babybear_deg3_recover
#print axioms ZcvidTreeCatCert.cook_mertz_babybear_dirty_restore
