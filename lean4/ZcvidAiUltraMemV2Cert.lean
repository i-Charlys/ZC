/-!
# ZcvidAiUltraMemV2Cert.lean — Wave 2 Formal Verification of Sub-1-Bit AI & Ultra-Memory 0.01%
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies 11 core mathematical invariants across:
  - `csrc/zcvid_subbit_codec.h` (BITCOS sparse ternary & T-MAC 16-entry LUT decomposition)
  - `csrc/zcvid_ai_fabric.h` (PolarQuant L=4 recursive polar KV-cache compression)
  - `csrc/zcvid_ai_infer.h` (Dge delayed page-aligned KV eviction, Pre-`lm_head` sparse
    grammar-masked argmax equivalence, Roofline `M_cross` monotonicity & low-ridge guard)
  - `csrc/zcvid_ultra_mem.h` (PGM-Index exact integer Q32.32 `ε`-window containment,
    FlatTape bidirectional `O(1)` open↔close jump bracket validity)
-/

namespace ZcvidAiUltraMemV2Cert

/-! ## Section 1: BITCOS (2026) Sparse Ternary Lossless Decode & Bit-Budget Superiority -/

/-- Branchless BITCOS ternary decode: `w = p - 2 * n`. -/
def bitcosDecode (p n : Nat) : Int :=
  (p : Int) - 2 * (n : Int)

/-- BITCOS ternary pack: maps `w ∈ {-1, 0, +1}` to `(p, n) ∈ {(0,0), (1,0), (1,1)}`. -/
def bitcosPack (w : Int) : Nat × Nat :=
  if w = 0 then (0, 0)
  else if w < 0 then (1, 1)
  else (1, 0)

/-- Theorem 1 (`bitcos_branchless_decode_bounds`):
    Whenever `p ≤ 1` and `n ≤ p`, branchless `w = p - 2 * n` lies strictly in `{-1, 0, +1}`. -/
theorem bitcos_branchless_decode_bounds (p n : Nat) (hp : p ≤ 1) (hn : n ≤ p) :
    -1 ≤ bitcosDecode p n ∧ bitcosDecode p n ≤ 1 := by
  unfold bitcosDecode
  omega

/-- Theorem 2 (`bitcos_pack_unpack_roundtrip`):
    Packing any ternary weight `w ∈ {-1, 0, +1}` and decoding `p - 2 * n` recovers `w`
    identically while maintaining the invariant `p ≤ 1 ∧ n ≤ p`. -/
theorem bitcos_pack_unpack_roundtrip (w : Int) (hlo : -1 ≤ w) (hhi : w ≤ 1) :
    let (p, n) := bitcosPack w
    bitcosDecode p n = w ∧ p ≤ 1 ∧ n ≤ p := by
  unfold bitcosPack bitcosDecode
  by_cases h0 : w = 0
  · subst h0
    simp
  · by_cases hneg : w < 0
    · simp only [h0, hneg, ↓reduceIte]
      omega
    · simp only [h0, hneg, ↓reduceIte]
      omega

/-- Theorem 3 (`bitcos_beats_five_trit_budget`):
    BITCOS uses `2 * N - Z` bits for `N` ternary weights with `Z` zeros (`2 - z` bpw).
    Whenever zero-density `z > 0.375` (`8 * Z > 3 * N`), BITCOS strictly beats `1.625` bpw
    (`8 * (2 * N - Z) < 13 * N`); whenever `z > 0.40` (`5 * Z > 2 * N`), it strictly beats
    exact 5-trit `1.60` bpw (`5 * (2 * N - Z) < 8 * N`). -/
theorem bitcos_beats_five_trit_budget (N Z : Nat) (hZ : Z ≤ N) (hsparse : 8 * Z > 3 * N) :
    8 * (2 * N - Z) < 13 * N := by
  omega

/-- Corollary 3b (`bitcos_beats_exact_five_trit`):
    For `z > 0.40` (`5 * Z > 2 * N`), BITCOS strictly beats 5-trit `8/5 = 1.60` bpw. -/
theorem bitcos_beats_exact_five_trit (N Z : Nat) (hZ : Z ≤ N) (hsparse : 5 * Z > 2 * N) :
    5 * (2 * N - Z) < 8 * N := by
  omega

/-! ## Section 2: T-MAC 16-Entry LUT Ternary Decomposition -/

/-- Exact 4-element subset-sum LUT lookup for 4 binary mask bits `m0..m3 ∈ {0, 1}`. -/
def tmacLut4 (m0 m1 m2 m3 : Nat) (x0 x1 x2 x3 : Int) : Int :=
  (m0 : Int) * x0 + (m1 : Int) * x1 + (m2 : Int) * x2 + (m3 : Int) * x3

/-- Theorem 4 (`tmac_ternary_lut_decomposition`):
    Splitting 4 ternary weights `w_i = p_i - n_i` into positive and negative 4-bit masks
    decomposes the 4-way dot product exactly as `LUT[pos] - LUT[neg]`. -/
theorem tmac_ternary_lut_decomposition
    (p0 p1 p2 p3 n0 n1 n2 n3 : Nat) (x0 x1 x2 x3 : Int) :
    ((p0 : Int) - (n0 : Int)) * x0 +
    ((p1 : Int) - (n1 : Int)) * x1 +
    ((p2 : Int) - (n2 : Int)) * x2 +
    ((p3 : Int) - (n3 : Int)) * x3 =
    tmacLut4 p0 p1 p2 p3 x0 x1 x2 x3 - tmacLut4 n0 n1 n2 n3 x0 x1 x2 x3 := by
  unfold tmacLut4
  have h0 : ((p0 : Int) - (n0 : Int)) * x0 = (p0 : Int) * x0 - (n0 : Int) * x0 := Int.sub_mul _ _ _
  have h1 : ((p1 : Int) - (n1 : Int)) * x1 = (p1 : Int) * x1 - (n1 : Int) * x1 := Int.sub_mul _ _ _
  have h2 : ((p2 : Int) - (n2 : Int)) * x2 = (p2 : Int) * x2 - (n2 : Int) * x2 := Int.sub_mul _ _ _
  have h3 : ((p3 : Int) - (n3 : Int)) * x3 = (p3 : Int) * x3 - (n3 : Int) * x3 := Int.sub_mul _ _ _
  omega

/-! ## Section 3: PolarQuant L=4 Recursive Polar KV-Cache Compression -/

/-- Theorem 5 (`polarquant_dim_conservation_and_bitrate`):
    For `d = 128` under `L = 4` recursive pairwise halving (`128 -> 64 -> 32 -> 16 -> 8`):
      1. Dimension conservation: `8` final radii + `64` L1 angles + `(32 + 16 + 8) = 56` L2–L4 angles `= 128`.
      2. Exact bit budget: `8 * 8 + 64 * 4 + 56 * 2 = 432` bits (`54` bytes) = exact `3.375 = 27/8` b/coord.
      3. Strictly `> 4.2×` compression vs FP16 (`16 * 128 = 2048` bits): `432 * 42 < 2048 * 10`. -/
theorem polarquant_dim_conservation_and_bitrate :
    8 + 64 + (32 + 16 + 8) = 128 ∧
    8 * 8 + 64 * 4 + (32 + 16 + 8) * 2 = 432 ∧
    432 * 8 = 27 * 128 ∧
    432 * 42 < 16 * 128 * 10 := by
  omega

/-! ## Section 4: Dge Delayed Page-Aligned KV Eviction Safety & Conservation -/

/-- Effective number of whole pages evicted by `Dge` at decode step `k`. -/
def dgeEvictCount (decode_step num_pages sink_pages recent_pages target_max : Nat) : Nat :=
  if decode_step < 2 then 0
  else if num_pages ≤ target_max then 0
  else if sink_pages + recent_pages ≥ num_pages then 0
  else
    let evictable := num_pages - (sink_pages + recent_pages)
    let needed    := num_pages - target_max
    if needed ≤ evictable then needed else evictable

/-- Theorem 6 (`dge_delayed_eviction_guard`):
    `Dge` strictly defers eviction until `decode_step ≥ 2`, returning `0` evicted pages
    for `decode_step < 2` regardless of sequence length or target budget. -/
theorem dge_delayed_eviction_guard
    (k num_pages sink_pages recent_pages target_max : Nat) (hk : k < 2) :
    dgeEvictCount k num_pages sink_pages recent_pages target_max = 0 := by
  unfold dgeEvictCount
  simp [hk]

private theorem sub_mul16_mod16 (a e : Nat) (h : 16 * e ≤ a) :
    (a - 16 * e) % 16 = a % 16 := by
  omega

/-- Theorem 7 (`dge_page_aligned_conservation`):
    Evicting `e` whole 16-token pages (with `16 * e ≤ token_len`) preserves exact tail-slot
    alignment `(token_len - 16 * e) % 16 = token_len % 16` (0 fragmentation), never exceeds
    the evictable region (`e = 0 ∨ sink + recent + e ≤ num_pages`), and reduces remaining
    pages safely (`e ≤ num_pages`). -/
theorem dge_page_aligned_conservation
    (token_len num_pages sink_pages recent_pages target_max k : Nat)
    (h_tok : 16 * dgeEvictCount k num_pages sink_pages recent_pages target_max ≤ token_len) :
    let e := dgeEvictCount k num_pages sink_pages recent_pages target_max
    (token_len - 16 * e) % 16 = token_len % 16 ∧
    e ≤ num_pages ∧
    (e = 0 ∨ sink_pages + recent_pages + e ≤ num_pages) := by
  intro e
  refine ⟨sub_mul16_mod16 token_len e h_tok, ?_, ?_⟩
  · dsimp only [e, dgeEvictCount]
    by_cases h1 : k < 2
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : num_pages ≤ target_max
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : sink_pages + recent_pages ≥ num_pages
        · simp only [h3, ↓reduceIte]; omega
        · simp only [h3, ↓reduceIte]
          by_cases h4 : num_pages - target_max ≤ num_pages - (sink_pages + recent_pages)
          · simp only [h4, ↓reduceIte]; omega
          · simp only [h4, ↓reduceIte]; omega
  · dsimp only [e, dgeEvictCount]
    by_cases h1 : k < 2
    · simp only [h1, ↓reduceIte]; exact Or.inl trivial
    · simp only [h1, ↓reduceIte]
      by_cases h2 : num_pages ≤ target_max
      · simp only [h2, ↓reduceIte]; exact Or.inl trivial
      · simp only [h2, ↓reduceIte]
        by_cases h3 : sink_pages + recent_pages ≥ num_pages
        · simp only [h3, ↓reduceIte]; exact Or.inl trivial
        · simp only [h3, ↓reduceIte]
          by_cases h4 : num_pages - target_max ≤ num_pages - (sink_pages + recent_pages)
          · simp only [h4, ↓reduceIte]; exact Or.inr (by omega)
          · simp only [h4, ↓reduceIte]; exact Or.inr (by omega)

/-! ## Section 5: Pre-`lm_head` Sparse Grammar-Masked Argmax Equivalence -/

/-- Masked dense logit at token `v`: equals `score v` if legal, else `negInf`. -/
def maskedLogit (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) (v : Nat) : Int :=
  if legal v then score v else negInf

/-- Dense argmax over `[0, n)` returning `(best_idx, best_val)` with lowest-index tie-breaking. -/
def argmaxDense (f : Nat → Int) (negInf : Int) : Nat → Nat × Int
  | 0 => (0, negInf)
  | n + 1 =>
    let (bi, bv) := argmaxDense f negInf n
    if f n > bv then (n, f n) else (bi, bv)

/-- Sparse pre-`lm_head` argmax over `[0, n)`: evaluates `score v` ONLY when `legal v = true`! -/
def argmaxSparse (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) : Nat → Nat × Int
  | 0 => (0, negInf)
  | n + 1 =>
    let (bi, bv) := argmaxSparse score legal negInf n
    if legal n then
      if score n > bv then (n, score n) else (bi, bv)
    else
      (bi, bv)

/-- Helper: best value tracked by `argmaxSparse` is always `≥ negInf`. -/
private theorem argmaxSparse_ge_negInf (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) (n : Nat) :
    negInf ≤ (argmaxSparse score legal negInf n).2 := by
  induction n with
  | zero =>
    unfold argmaxSparse
    omega
  | succ k ih =>
    unfold argmaxSparse
    dsimp only
    by_cases hleg : legal k = true
    · simp only [hleg, ↓reduceIte]
      by_cases hgt : score k > (argmaxSparse score legal negInf k).2
      · simp only [hgt, ↓reduceIte]
        omega
      · simp only [hgt, ↓reduceIte]
        exact ih
    · simp only [hleg, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Theorem 8 (`pre_lm_head_sparse_argmax_equiv`):
    Evaluating ONLY legal rows of `lm_head` (`argmaxSparse`) yields the EXACT same
    `(best_token, best_logit)` as running dense `lm_head` over all `V` tokens and masking
    illegal tokens to `negInf` (`argmaxDense (maskedLogit ...)`). -/
theorem pre_lm_head_sparse_argmax_equiv
    (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) (n : Nat) :
    argmaxSparse score legal negInf n =
    argmaxDense (maskedLogit score legal negInf) negInf n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    unfold argmaxSparse argmaxDense
    rw [ih]
    dsimp only
    by_cases hleg : legal k = true
    · simp [maskedLogit, hleg]
    · have hge : negInf ≤ (argmaxSparse score legal negInf k).2 :=
        argmaxSparse_ge_negInf score legal negInf k
      rw [ih] at hge
      have hm : maskedLogit score legal negInf k = negInf := by
        unfold maskedLogit
        simp [hleg]
      rw [hm]
      have hnotgt : ¬ (negInf > (argmaxDense (maskedLogit score legal negInf) negInf k).2) := by
        omega
      simp [hleg, hnotgt]

/-! ## Section 6: Roofline `M_cross = floor(I_ridge * bpw / 16)` Monotonicity & Guard -/

/-- Exact integer Roofline crossover batch size `M_cross = floor(I_ridge * bpw / 16)`. -/
def rooflineMCross (i_ridge bpw : Nat) : Nat :=
  (i_ridge * bpw) / 16

/-- Theorem 9 (`roofline_m_cross_monotone`):
    `rooflineMCross` is monotone non-decreasing in both `I_ridge` and `bpw`, and for
    low-ridge CPU/UMA or ultra-low-bit regimes (`I_ridge * bpw < 32`), `M_cross ≤ 1`
    (disabling wide speculative draft trees!). -/
theorem roofline_m_cross_monotone
    (i1 i2 b1 b2 : Nat) (hi : i1 ≤ i2) (hb : b1 ≤ b2) :
    rooflineMCross i1 b1 ≤ rooflineMCross i2 b2 := by
  unfold rooflineMCross
  have hmul : i1 * b1 ≤ i2 * b2 := Nat.mul_le_mul hi hb
  exact Nat.div_le_div_right hmul

theorem roofline_low_ridge_disables_wide_draft (i_ridge bpw : Nat) (hlow : i_ridge * bpw < 32) :
    rooflineMCross i_ridge bpw ≤ 1 := by
  unfold rooflineMCross
  omega

/-! ## Section 7: PGM-Index (PVLDB 2020) Exact Integer Q32.32 `ε`-Window Containment -/

/-- Q32.32 fixed-point integer position prediction used in `zc_pgm_query`. -/
def pgmPred (y0 dk slope_fp : Nat) : Nat :=
  y0 + (dk * slope_fp) / (2 ^ 32)

/-- Theorem 10 (`pgm_exact_eps_window_containment`):
    For any point `(k, y)` in a segment anchored at `(key0, y0)` with `dk = k - key0` and
    fixed-point slope `slope_fp` satisfying the exact shrinking-cone inequalities
      `dy_lo * 2^32 ≤ dk * slope_fp < (dy_hi + 1) * 2^32`
    where `dy_lo = y - (y0 + eps)` (saturated at 0) and `dy_hi = (y - y0) + eps`,
    the true rank `y` is GUARANTEED to lie inside `[pred - eps, pred + eps]`
    (equivalently `pred ≤ y + eps ∧ y ≤ pred + eps`) with ZERO float rounding error! -/
theorem pgm_exact_eps_window_containment
    (y0 y eps dk slope_fp : Nat)
    (hy : y0 ≤ y)
    (hlo : (y - (y0 + eps)) * (2 ^ 32) ≤ dk * slope_fp)
    (hhi : dk * slope_fp < ((y - y0) + eps + 1) * (2 ^ 32)) :
    pgmPred y0 dk slope_fp ≤ y + eps ∧ y ≤ pgmPred y0 dk slope_fp + eps := by
  unfold pgmPred
  omega

/-! ## Section 8: FlatTape Bidirectional `O(1)` Open↔Close Jump Bracket Validity -/

/-- `O(1)` subtree skip index on a `FlatTape` container node with forward jump `close_idx`. -/
def flatTapeSkip (close_idx : Nat) : Nat :=
  close_idx + 1

/-- Theorem 11 (`flattape_bracket_jump_valid`):
    For any balanced `FlatTape` container with `open_idx < close_idx < len` and bidirectional
    jump table `aux_open = close_idx`, `aux_close = open_idx`:
      1. Forward→backward roundtrip recovers `open_idx`.
      2. `skip_subtree` advances strictly past the entire container (`flatTapeSkip > close_idx > open_idx`)
         while staying within `[0, len]`. -/
theorem flattape_bracket_jump_valid
    (open_idx close_idx len : Nat)
    (hlt : open_idx < close_idx)
    (hbnd : close_idx < len)
    (aux : Nat → Nat)
    (hfwd : aux open_idx = close_idx)
    (hbwd : aux close_idx = open_idx) :
    aux (aux open_idx) = open_idx ∧
    open_idx < flatTapeSkip (aux open_idx) ∧
    close_idx < flatTapeSkip (aux open_idx) ∧
    flatTapeSkip (aux open_idx) ≤ len := by
  unfold flatTapeSkip
  rw [hfwd, hbwd]
  omega

/-! ## Axiom Audits (strictly within `{propext, Classical.choice, Quot.sound}`) -/

#print axioms bitcos_branchless_decode_bounds
#print axioms bitcos_pack_unpack_roundtrip
#print axioms bitcos_beats_five_trit_budget
#print axioms bitcos_beats_exact_five_trit
#print axioms tmac_ternary_lut_decomposition
#print axioms polarquant_dim_conservation_and_bitrate
#print axioms dge_delayed_eviction_guard
#print axioms dge_page_aligned_conservation
#print axioms pre_lm_head_sparse_argmax_equiv
#print axioms roofline_m_cross_monotone
#print axioms roofline_low_ridge_disables_wide_draft
#print axioms pgm_exact_eps_window_containment
#print axioms flattape_bracket_jump_valid

end ZcvidAiUltraMemV2Cert
