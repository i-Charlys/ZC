/-!
# ZcvidGgufLlmCert.lean — Wave 3 Flagship B Formal Verification
# Zero-Copy GGUF v3 Parser + Compact BPE + Live 19 KB Grammar Bitmask LLM Engine
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies 10 core mathematical invariants of `csrc/zcvid_gguf.h`:
  1. `gguf_align_up_ge_and_aligned`        — Alignment rounding safety & tight slack `< a`
  2. `gguf_align_up_monotone`              — Alignment monotonicity (`v1 ≤ v2 → alignUp v1 a ≤ alignUp v2 a`)
  3. `gguf_tensor_extent_bounds_safety`    — Overflow-free GGUF v3 tensor extent bounds (`data_off + tensor_off + tensor_bytes ≤ buf_len`)
  4. `gguf_u4_blk32_bytes_exact`           — Exact SoA `[q4 | scales | zeros]` byte layout for `ZC_GGUF_TYPE_U4_BLK32`
  5. `grammar_mask_19kb_vocab_capacity`    — 19 KB bitmask capacity (`19 * 1024 * 8 = 155648 ≥ 152064`) & word/bit indexing bounds
  6. `bpe_merge_preserves_bounds_and_length` — BPE merge preserves token-ID bounds, conserves decoded byte length, and strictly decreases length
  7. `bpe_byte_fallback_coverage`          — Canonical `0..255` byte-fallback guarantees total coverage & unit length
  8. `bridge_grammar_mask_soundness`       — Pre-`lm_head` grammar bitmask soundness (forbidden token NEVER selected; selected token globally optimal among legal tokens)
  9. `sparse_vs_dense_legal_argmax_equiv`  — Exact sparse pre-`lm_head` vs dense post-masked argmax equivalence
 10. `sparse_lm_head_dram_savings_exact`   — Exact DRAM bytes saved & ≥90% bandwidth reduction at ≤10% legal density
-/

namespace ZcvidGgufLlmCert

/-! ## Section 1: GGUF v3 Alignment & Overflow-Free Tensor Extent Bounds -/

/-- Exact upward alignment to multiple of `a` (`a > 0`), matching `zc_gguf_align_up_u64`. -/
def alignUp (v a : Nat) : Nat :=
  if a = 0 then v
  else
    let rem := v % a
    if rem = 0 then v else v + (a - rem)

/-- Theorem 1 (`gguf_align_up_ge_and_aligned`):
    For any `a > 0`, `alignUp v a` satisfies `v ≤ alignUp v a`, is divisible by `a`,
    and adds strictly less than `a` bytes of padding (`alignUp v a < v + a`). -/
theorem gguf_align_up_ge_and_aligned (v a : Nat) (ha : a > 0) :
    v ≤ alignUp v a ∧ alignUp v a % a = 0 ∧ alignUp v a < v + a := by
  unfold alignUp
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte]
  by_cases hrem : v % a = 0
  · simp only [hrem, ↓reduceIte]
    exact ⟨Nat.le_refl v, trivial, by omega⟩
  · simp only [hrem, ↓reduceIte]
    have hlt : v % a < a := Nat.mod_lt v ha
    have hdiv : (v + (a - v % a)) % a = 0 := by
      have h1 : v + (a - v % a) = (v / a + 1) * a := by
        have hdm := Nat.div_add_mod v a
        have hm1 : (v / a + 1) * a = a * (v / a) + a := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      rw [h1]
      exact Nat.mul_mod_left (v / a + 1) a
    exact ⟨by omega, hdiv, by omega⟩

/-- Helper characterization: `alignUp v a = ((v + a - 1) / a) * a` for `a > 0`. -/
private theorem alignUp_eq_ceil_mul (v a : Nat) (ha : a > 0) :
    alignUp v a = ((v + a - 1) / a) * a := by
  have hge := gguf_align_up_ge_and_aligned v a ha
  rcases hge with ⟨h1, h2, h3⟩
  have hq : alignUp v a = (alignUp v a / a) * a := by
    have hdm := Nat.div_add_mod (alignUp v a) a
    rw [h2, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  have hdiv_eq : alignUp v a / a = (v + a - 1) / a := by
    have hlo : (alignUp v a / a) * a ≤ v + a - 1 := by omega
    have hhi : v + a - 1 < (alignUp v a / a + 1) * a := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hge1 : alignUp v a / a ≤ (v + a - 1) / a := by
      exact (Nat.le_div_iff_mul_le ha).2 hlo
    have hlt1 : (v + a - 1) / a < alignUp v a / a + 1 := by
      exact (Nat.div_lt_iff_lt_mul ha).2 hhi
    omega
  rw [hq, hdiv_eq]

/-- Theorem 2 (`gguf_align_up_monotone`):
    For any `a > 0`, `alignUp` is monotone non-decreasing: `v1 ≤ v2 → alignUp v1 a ≤ alignUp v2 a`. -/
theorem gguf_align_up_monotone (v1 v2 a : Nat) (ha : a > 0) (hle : v1 ≤ v2) :
    alignUp v1 a ≤ alignUp v2 a := by
  rw [alignUp_eq_ceil_mul v1 a ha, alignUp_eq_ceil_mul v2 a ha]
  have h1 : v1 + a - 1 ≤ v2 + a - 1 := by omega
  have hdiv : (v1 + a - 1) / a ≤ (v2 + a - 1) / a := Nat.div_le_div_right h1
  exact Nat.mul_le_mul_right a hdiv

/-- Theorem 3 (`gguf_tensor_extent_bounds_safety`):
    The exact subtraction-based bounds guard in `zc_gguf_parse_buffer`:
      `data_off ≤ buf_len`, `tensor_off ≤ buf_len - data_off`,
      `tensor_bytes ≤ (buf_len - data_off) - tensor_off`
    guarantees `data_off + tensor_off + tensor_bytes ≤ buf_len` AND that every byte
    index `i < tensor_bytes` lies strictly inside `[0, buf_len)` with zero overflow. -/
theorem gguf_tensor_extent_bounds_safety
    (buf_len data_off tensor_off tensor_bytes : Nat)
    (h_data : data_off ≤ buf_len)
    (h_off : tensor_off ≤ buf_len - data_off)
    (h_sz : tensor_bytes ≤ (buf_len - data_off) - tensor_off) :
    data_off + tensor_off + tensor_bytes ≤ buf_len ∧
    (∀ i : Nat, i < tensor_bytes → data_off + tensor_off + i < buf_len) := by
  refine ⟨by omega, ?_⟩
  intro i hi
  omega

/-- Theorem 4 (`gguf_u4_blk32_bytes_exact`):
    For `ZC_GGUF_TYPE_U4_BLK32` (`ng = (cols + 31) / 32`), the 32-element groups cover all
    `cols` weights (`32 * ng ≥ cols`) and the total byte size `rows * (ng * 24)` equals the
    exact SoA sum of `[q4 (16B) | scales (4B) | zeros (4B)]`. -/
theorem gguf_u4_blk32_bytes_exact (rows cols : Nat) :
    let ng := (cols + 31) / 32
    cols ≤ 32 * ng ∧
    rows * (ng * 24) = rows * (ng * 16) + rows * (ng * 4) + rows * (ng * 4) := by
  intro ng
  refine ⟨by omega, ?_⟩
  have h1 : ng * 24 = ng * 16 + ng * 4 + ng * 4 := by omega
  rw [h1, Nat.mul_add, Nat.mul_add]

/-! ## Section 2: 19 KB Grammar Bitmask Capacity & Indexing Safety -/

/-- Theorem 5 (`grammar_mask_19kb_vocab_capacity`):
    A 19 KB (`19 * 1024 = 19456` bytes) grammar bitmask fits exactly `2432` 64-bit words
    (`155648` bits), strictly covering Qwen2.5 (`152064`) and Llama-3 (`128256`) vocabularies,
    and every token ID `tok < 152064` indexes strictly in-bounds (`tok / 64 < 2432 ∧ tok % 64 < 64`). -/
theorem grammar_mask_19kb_vocab_capacity :
    19 * 1024 = 19456 ∧
    19456 % 8 = 0 ∧
    19456 / 8 = 2432 ∧
    19 * 1024 * 8 ≥ 152064 ∧
    (∀ tok : Nat, tok < 152064 → tok / 64 < 2432 ∧ tok % 64 < 64) := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro tok htok
  omega

/-! ## Section 3: Compact BPE Token-ID Bounds & Decode-Length Conservation -/

/-- Total decoded byte length of a token sequence under vocabulary token lengths `tokLen`. -/
def decodedLen (tokLen : Nat → Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => tokLen t + decodedLen tokLen ts

/-- Predicate: every token ID in `ts` is strictly below `vocabSize`. -/
def allInBounds (vocabSize : Nat) : List Nat → Prop
  | [] => True
  | t :: ts => t < vocabSize ∧ allInBounds vocabSize ts

private theorem decodedLen_append (tokLen : Nat → Nat) (xs ys : List Nat) :
    decodedLen tokLen (xs ++ ys) = decodedLen tokLen xs + decodedLen tokLen ys := by
  induction xs with
  | nil =>
    simp [decodedLen]
  | cons a rest ih =>
    simp [decodedLen, ih, Nat.add_assoc]

private theorem allInBounds_append (vocabSize : Nat) (xs ys : List Nat) :
    allInBounds vocabSize (xs ++ ys) ↔ allInBounds vocabSize xs ∧ allInBounds vocabSize ys := by
  induction xs with
  | nil =>
    simp [allInBounds]
  | cons a rest ih =>
    simp [allInBounds, ih, and_assoc]

/-- Theorem 6 (`bpe_merge_preserves_bounds_and_length`):
    Applying a valid BPE merge rule `(l, r → m)` with `m < vocabSize` and
    `tokLen m = tokLen l + tokLen r` to any adjacent pair in `pre ++ [l, r] ++ suf`:
      1. Preserves `allInBounds vocabSize`
      2. Conserves exact decoded byte length (`decodedLen` invariant!)
      3. Strictly decreases token count by 1 (proving termination of `zc_bpe_encode`!). -/
theorem bpe_merge_preserves_bounds_and_length
    (vocabSize l r m : Nat) (tokLen : Nat → Nat) (pre suf : List Nat)
    (h_in : allInBounds vocabSize (pre ++ [l, r] ++ suf))
    (hm_bnd : m < vocabSize)
    (hm_len : tokLen m = tokLen l + tokLen r) :
    allInBounds vocabSize (pre ++ [m] ++ suf) ∧
    decodedLen tokLen (pre ++ [m] ++ suf) = decodedLen tokLen (pre ++ [l, r] ++ suf) ∧
    (pre ++ [m] ++ suf).length + 1 = (pre ++ [l, r] ++ suf).length := by
  rw [List.append_assoc] at h_in
  have h1 : allInBounds vocabSize pre ∧ allInBounds vocabSize ([l, r] ++ suf) :=
    (allInBounds_append vocabSize pre ([l, r] ++ suf)).1 h_in
  have h2 : allInBounds vocabSize [l, r] ∧ allInBounds vocabSize suf :=
    (allInBounds_append vocabSize [l, r] suf).1 h1.2
  have hbnd : allInBounds vocabSize (pre ++ [m] ++ suf) := by
    rw [List.append_assoc]
    apply (allInBounds_append vocabSize pre ([m] ++ suf)).2
    refine ⟨h1.1, ?_⟩
    apply (allInBounds_append vocabSize [m] suf).2
    exact ⟨⟨hm_bnd, trivial⟩, h2.2⟩
  have hlen : decodedLen tokLen (pre ++ [m] ++ suf) = decodedLen tokLen (pre ++ [l, r] ++ suf) := by
    rw [List.append_assoc, List.append_assoc]
    rw [decodedLen_append, decodedLen_append, decodedLen_append, decodedLen_append]
    simp only [decodedLen, hm_len]
    omega
  have hdec : (pre ++ [m] ++ suf).length + 1 = (pre ++ [l, r] ++ suf).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  exact ⟨hbnd, hlen, hdec⟩

/-- Theorem 7 (`bpe_byte_fallback_coverage`):
    With canonical single-byte fallback tokens `0..255` (`vocabSize ≥ 256` and
    `∀ b < 256, tokLen b = 1`), any input byte stream `bs` (`∀ b ∈ bs, b < 256`)
    initializes a valid in-bounds token sequence whose decoded byte length equals `bs.length`. -/
theorem bpe_byte_fallback_coverage
    (vocabSize : Nat) (tokLen : Nat → Nat) (bs : List Nat)
    (hv : 256 ≤ vocabSize)
    (hlen1 : ∀ b : Nat, b < 256 → tokLen b = 1)
    (hbytes : allInBounds 256 bs) :
    allInBounds vocabSize bs ∧ decodedLen tokLen bs = bs.length := by
  induction bs with
  | nil =>
    exact ⟨trivial, rfl⟩
  | cons b rest ih =>
    rcases hbytes with ⟨hb, hrest⟩
    rcases ih hrest with ⟨ih_bnd, ih_len⟩
    refine ⟨⟨by omega, ih_bnd⟩, ?_⟩
    simp only [decodedLen, List.length_cons, hlen1 b hb, ih_len]
    omega

/-! ## Section 4: Bridge-Transmitted Grammar Bitmask Soundness & Sparse/Dense Argmax Parity -/

/-- Masked dense logit at token `v`: equals `score v` if `legal v = true`, else `negInf`. -/
def maskedLogit (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) (v : Nat) : Int :=
  if legal v then score v else negInf

/-- Dense argmax over `[0, n)` returning `(best_idx, best_val)` with lowest-index tie-breaking. -/
def argmaxDense (f : Nat → Int) (negInf : Int) : Nat → Nat × Int
  | 0 => (0, negInf)
  | n + 1 =>
    let (bi, bv) := argmaxDense f negInf n
    if f n > bv then (n, f n) else (bi, bv)

/-- Sparse pre-`lm_head` argmax over `[0, n)`: evaluates `score v` ONLY when `legal v = true`. -/
def argmaxSparse (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) : Nat → Nat × Int
  | 0 => (0, negInf)
  | n + 1 =>
    let (bi, bv) := argmaxSparse score legal negInf n
    if legal n then
      if score n > bv then (n, score n) else (bi, bv)
    else
      (bi, bv)

private theorem argmaxSparse_ge_negInf
    (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) (n : Nat) :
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

/-- Core inductive invariant for `argmaxSparse`:
    1. Its best score dominates every legal token in `[0, n)`.
    2. Whenever the best score strictly exceeds `negInf`, the winning index `bi` is `< n`,
       satisfies `legal bi = true`, and has `score bi = bv`. -/
private theorem argmaxSparse_inv
    (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) (n : Nat) :
    (∀ v : Nat, v < n → legal v = true → score v ≤ (argmaxSparse score legal negInf n).2) ∧
    ((argmaxSparse score legal negInf n).2 > negInf →
      (argmaxSparse score legal negInf n).1 < n ∧
      legal (argmaxSparse score legal negInf n).1 = true ∧
      score (argmaxSparse score legal negInf n).1 = (argmaxSparse score legal negInf n).2) := by
  induction n with
  | zero =>
    unfold argmaxSparse
    refine ⟨?_, ?_⟩
    · intro v hv _
      omega
    · intro hgt
      omega
  | succ k ih =>
    rcases ih with ⟨ih_dom, ih_win⟩
    unfold argmaxSparse
    dsimp only
    by_cases hleg : legal k = true
    · simp only [hleg, ↓reduceIte]
      by_cases hgt : score k > (argmaxSparse score legal negInf k).2
      · simp only [hgt, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro v hv hvleg
          by_cases hvk : v = k
          · subst hvk; omega
          · have hlt : v < k := by omega
            have hle := ih_dom v hlt hvleg
            omega
        · intro _
          exact ⟨by omega, hleg, trivial⟩
      · simp only [hgt, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro v hv hvleg
          by_cases hvk : v = k
          · subst hvk; omega
          · exact ih_dom v (by omega) hvleg
        · intro hpos
          rcases ih_win hpos with ⟨h1, h2, h3⟩
          exact ⟨by omega, h2, h3⟩
    · simp only [hleg, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro v hv hvleg
        by_cases hvk : v = k
        · subst hvk
          exact False.elim (hleg hvleg)
        · exact ih_dom v (by omega) hvleg
      · intro hpos
        rcases ih_win hpos with ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, h3⟩

/-- Theorem 8 (`bridge_grammar_mask_soundness`):
    Whenever a bridge-transmitted grammar bitmask permits at least one token `v0 < n`
    with finite logit `score v0 > negInf`, the selected token `t* = (argmaxSparse ...).1` is:
      1. Strictly in-bounds (`t* < n`),
      2. Strictly legal (`legal t* = true` — a forbidden token is NEVER selected!),
      3. Globally optimal among all legal tokens (`∀ v < n, legal v = true → score v ≤ score t*`). -/
theorem bridge_grammar_mask_soundness
    (score : Nat → Int) (legal : Nat → Bool) (negInf : Int) (n v0 : Nat)
    (hv0_lt : v0 < n) (hv0_leg : legal v0 = true) (hv0_fin : score v0 > negInf) :
    let res := argmaxSparse score legal negInf n
    res.1 < n ∧
    legal res.1 = true ∧
    (∀ v : Nat, v < n → legal v = true → score v ≤ score res.1) := by
  intro res
  have hinv := argmaxSparse_inv score legal negInf n
  rcases hinv with ⟨hdom, hwin⟩
  have hge0 : score v0 ≤ (argmaxSparse score legal negInf n).2 := hdom v0 hv0_lt hv0_leg
  have hpos : (argmaxSparse score legal negInf n).2 > negInf := by omega
  rcases hwin hpos with ⟨h1, h2, h3⟩
  dsimp only [res]
  refine ⟨h1, h2, ?_⟩
  intro v hv hvleg
  have hvle : score v ≤ (argmaxSparse score legal negInf n).2 := hdom v hv hvleg
  rw [h3]
  exact hvle

/-- Theorem 9 (`sparse_vs_dense_legal_argmax_equiv`):
    Evaluating ONLY legal rows of `lm_head` (`argmaxSparse`) produces the EXACT same
    `(best_token, best_logit)` pair as dense `lm_head` + post-masking (`argmaxDense (maskedLogit ...)`). -/
theorem sparse_vs_dense_legal_argmax_equiv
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

/-- Theorem 10 (`sparse_lm_head_dram_savings_exact`):
    For `legal ≤ vocab` tokens and `row_bytes = dim * 4`, sparse pre-`lm_head` reads
    `legal * row_bytes ≤ vocab * row_bytes`, saves `(vocab - legal) * row_bytes` bytes,
    and at `≤ 10%` legal density (`10 * legal ≤ vocab`), saves `≥ 90%` of DRAM bandwidth. -/
theorem sparse_lm_head_dram_savings_exact
    (vocab legal dim : Nat) (hle : legal ≤ vocab) (h10 : 10 * legal ≤ vocab) :
    let row_bytes := dim * 4
    let dense := vocab * row_bytes
    let sparse := legal * row_bytes
    sparse ≤ dense ∧
    dense - sparse = (vocab - legal) * row_bytes ∧
    (dense - sparse) * 10 ≥ dense * 9 := by
  intro row_bytes dense sparse
  have hle_b : sparse ≤ dense := Nat.mul_le_mul_right row_bytes hle
  have hsub : dense - sparse = (vocab - legal) * row_bytes :=
    (Nat.sub_mul vocab legal row_bytes).symm
  have h9 : (vocab - legal) * 10 ≥ vocab * 9 := by omega
  have h9_mul : (vocab - legal) * 10 * row_bytes ≥ vocab * 9 * row_bytes :=
    Nat.mul_le_mul_right row_bytes h9
  have h_lhs : (dense - sparse) * 10 = (vocab - legal) * 10 * row_bytes := by
    rw [hsub, Nat.mul_assoc, Nat.mul_comm row_bytes 10, ← Nat.mul_assoc]
  have h_rhs : dense * 9 = vocab * 9 * row_bytes := by
    dsimp only [dense]
    rw [Nat.mul_assoc, Nat.mul_comm row_bytes 9, ← Nat.mul_assoc]
  exact ⟨hle_b, hsub, by omega⟩

end ZcvidGgufLlmCert

#print axioms ZcvidGgufLlmCert.gguf_align_up_ge_and_aligned
#print axioms ZcvidGgufLlmCert.gguf_align_up_monotone
#print axioms ZcvidGgufLlmCert.gguf_tensor_extent_bounds_safety
#print axioms ZcvidGgufLlmCert.gguf_u4_blk32_bytes_exact
#print axioms ZcvidGgufLlmCert.grammar_mask_19kb_vocab_capacity
#print axioms ZcvidGgufLlmCert.bpe_merge_preserves_bounds_and_length
#print axioms ZcvidGgufLlmCert.bpe_byte_fallback_coverage
#print axioms ZcvidGgufLlmCert.bridge_grammar_mask_soundness
#print axioms ZcvidGgufLlmCert.sparse_vs_dense_legal_argmax_equiv
#print axioms ZcvidGgufLlmCert.sparse_lm_head_dram_savings_exact
