/-!
# Brique 8 — Algebraic Layout & Cache-Conflict-Free AoS ↔ SoA / AoSoA Tensor Compilation

Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO `sorry`, ZERO custom axioms).
Compiles with 0 errors and 0 warnings; every public theorem is audited via
`#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`
(or zero axioms for `by decide` witnesses).

## Architecture (7 Sections)
1. **Flat Byte-Addressed Memory Algebra (`FlatMem`)**:
   Read-after-write, disjoint-write commutation, overwrite laws.
2. **Exact AoS, SoA, and AoSoA Offset Injectivity, Disjointness & Unification**:
   - `aosOffset`, `soaOffset`, `aosoaOffset` index/pair/byte injectivity;
   - `soa_fields_disjoint`, `aosoa_fields_disjoint` (`restrict` soundness);
   - Algebraic unification: AoS (`tileK = 1`) and SoA (`N ≤ tileK`) are boundary
     instances of the tiled AoSoA layout family.
3. **Observational Equivalence, Read-Write Commutation & Bijective Repacking**:
   - Arbitrary traces of elementwise `write` and read-modify-write (`rmw`, e.g.,
     FMA kick-drift particle updates) commute identically across AoS ↔ SoA ↔ AoSoA
     (`aos_soa_read_write_equiv`, `aos_aosoa_read_write_equiv`,
     `soa_aosoa_read_write_equiv`);
   - Exact roundtrip repacking identity (`repack_aos_soa_roundtrip`).
4. **SIMD Tile Alignment & Vectorization Decomposition (`tile_decomp_bijection`)**:
   - Partitioning `0..N` into `N / K` aligned tiles of width `K` + scalar epilogue
     `0..(N % K)` visits every index `i < N` **exactly once** with `tile_base % K = 0`;
   - Exact functional equivalence between tiled-vector+epilogue execution and
     scalar `0..N` execution (`tiled_loop_equiv_scalar_loop`);
   - SIMD pointer alignment preservation under cache-line-multiple strides.
5. **Number-Theoretic Set-Associative Cache-Conflict-Free Stride Theory**:
   - `pow2_stride_total_collision`: why `stride = m * (S * L)` forces ALL parallel
     streams into the exact same L1/L2 cache set;
   - Explicit elementary proof of `odd_coprime_pow2` (`q % 2 = 1 → Nat.gcd q (2^s) = 1`);
   - `odd_cacheline_stride_injective` & `odd_cacheline_stride_element_injective`:
     odd-cache-line strides map up to `2^s` streams to strictly distinct cache sets
     at every loop iteration `i` (ZERO set-associative conflict misses);
   - Constructive Hensel-lifted inverse `oddInvPow2` proving `odd_cacheline_stride_surjective`
     (100% uniform cache-set coverage);
   - Cross-architecture bonus (`even_two_odd_stride_half_sets_injective`): a 128B
     odd-line stride (`16512 = 129 * 128 = 2 * 129 * 64`) remains conflict-free for
     up to `2^(s-1)` streams even on 64B-line caches.
6. **Minimal Conflict-Free Padding Formula & End-to-End Master Theorem**:
   - `conflictFreeStride rawBytes L`: `>= rawBytes`, `L`-aligned, odd line count
     (`conflict_free_stride_is_odd_lines`), overhead strictly `< 2 * L`, provably
     minimal among all odd-line strides, SIMD-aligned, and unified
     `brique8_end_to_end_soundness`.
7. **Concrete Hardware Witnesses (`by decide`) & Complete `#print axioms` Audit**.
-/

namespace ZcvidAlgebraicLayout

-- ============================================================================
-- SECTION 1: Flat Byte-Addressed Memory Algebra
-- ============================================================================

/-- Abstract flat byte-addressed memory (`Nat → Nat`). -/
abbrev FlatMem := Nat → Nat

/-- Read a cell from flat memory. -/
def memRead (m : FlatMem) (addr : Nat) : Nat := m addr

/-- Functional point update in flat memory. -/
def memWrite (m : FlatMem) (addr val : Nat) : FlatMem :=
  fun a => if a = addr then val else m a

theorem memRead_memWrite_same (m : FlatMem) (addr val : Nat) :
    memRead (memWrite m addr val) addr = val := by
  simp [memRead, memWrite]

theorem memRead_memWrite_ne (m : FlatMem) (a1 a2 val : Nat) (h : a2 ≠ a1) :
    memRead (memWrite m a1 val) a2 = memRead m a2 := by
  simp [memRead, memWrite, h]

theorem memWrite_comm (m : FlatMem) (a1 a2 v1 v2 : Nat) (h : a1 ≠ a2) :
    memWrite (memWrite m a1 v1) a2 v2 = memWrite (memWrite m a2 v2) a1 v1 := by
  funext a
  simp only [memWrite]
  by_cases h1 : a = a1
  · subst h1
    have h12 : a ≠ a2 := h
    simp [h12]
  · by_cases h2 : a = a2
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem memWrite_overwrite (m : FlatMem) (addr v1 v2 : Nat) :
    memWrite (memWrite m addr v1) addr v2 = memWrite m addr v2 := by
  funext a
  simp only [memWrite]
  by_cases h : a = addr <;> simp [h]

-- ============================================================================
-- SECTION 2: AoS, SoA, and AoSoA Addressing, Injectivity & Field Disjointness
-- ============================================================================

/-- Array-of-Structures (AoS) byte offset of field at `fieldOff` in element `i`. -/
def aosOffset (stride fieldOff i : Nat) : Nat :=
  i * stride + fieldOff

/-- Structure-of-Arrays (SoA) byte offset of element `i` in field array at `fieldBase`. -/
def soaOffset (fieldBase elemSize i : Nat) : Nat :=
  fieldBase + i * elemSize

/-- Tiled Array-of-Structures-of-Arrays (AoSoA) byte offset of element `i`
    in a tile of width `tileK` and byte stride `tileBytes`. -/
def aosoaOffset (tileK tileBytes fieldTileOff elemSize i : Nat) : Nat :=
  (i / tileK) * tileBytes + fieldTileOff + (i % tileK) * elemSize

/-- Uniform-field AoS address map `(f, i) ↦ byte offset`. -/
def aosAddr (base stride elemSize f i : Nat) : Nat :=
  base + aosOffset stride (f * elemSize) i

/-- Uniform-field SoA address map `(f, i) ↦ byte offset`. -/
def soaAddr (base fieldStride elemSize f i : Nat) : Nat :=
  soaOffset (base + f * fieldStride) elemSize i

/-- Uniform-field AoSoA address map `(f, i) ↦ byte offset`. -/
def aosoaAddr (base tileK tileBytes tileFieldStride elemSize f i : Nat) : Nat :=
  base + aosoaOffset tileK tileBytes (f * tileFieldStride) elemSize i

/-- Two half-open byte intervals `[s1, s1 + l1)` and `[s2, s2 + l2)` are disjoint. -/
def byteRangesDisjoint (s1 l1 s2 l2 : Nat) : Prop :=
  s1 + l1 ≤ s2 ∨ s2 + l2 ≤ s1

/-- Auxiliary cancellation for `q1 * d + r1 = q2 * d + r2` when `r1 < d` and `r2 < d`. -/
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

theorem aosOffset_injective_index {stride fieldOff i1 i2 : Nat}
    (hs : 0 < stride)
    (heq : aosOffset stride fieldOff i1 = aosOffset stride fieldOff i2) :
    i1 = i2 := by
  unfold aosOffset at heq
  have hmul : i1 * stride = i2 * stride := by omega
  exact Nat.eq_of_mul_eq_mul_right hs hmul

theorem aosOffset_injective_pair {stride fOff1 fOff2 i1 i2 : Nat}
    (hf1 : fOff1 < stride) (hf2 : fOff2 < stride)
    (heq : aosOffset stride fOff1 i1 = aosOffset stride fOff2 i2) :
    i1 = i2 ∧ fOff1 = fOff2 := by
  unfold aosOffset at heq
  exact mul_add_unique hf1 hf2 heq

theorem aosAddr_byte_injective {base stride elemSize F f1 f2 i1 i2 b1 b2 : Nat}
    (hfit : F * elemSize ≤ stride)
    (hf1 : f1 < F) (hf2 : f2 < F)
    (hb1 : b1 < elemSize) (hb2 : b2 < elemSize)
    (heq : aosAddr base stride elemSize f1 i1 + b1 =
           aosAddr base stride elemSize f2 i2 + b2) :
    i1 = i2 ∧ f1 = f2 ∧ b1 = b2 := by
  unfold aosAddr aosOffset at heq
  have hr1 : f1 * elemSize + b1 < stride := by
    have h1 : (f1 + 1) * elemSize ≤ F * elemSize := Nat.mul_le_mul_right elemSize hf1
    have h2 : (f1 + 1) * elemSize = f1 * elemSize + elemSize := Nat.succ_mul f1 elemSize
    omega
  have hr2 : f2 * elemSize + b2 < stride := by
    have h1 : (f2 + 1) * elemSize ≤ F * elemSize := Nat.mul_le_mul_right elemSize hf2
    have h2 : (f2 + 1) * elemSize = f2 * elemSize + elemSize := Nat.succ_mul f2 elemSize
    omega
  have hre : i1 * stride + (f1 * elemSize + b1) = i2 * stride + (f2 * elemSize + b2) := by
    omega
  have ⟨hi, hfb⟩ := mul_add_unique hr1 hr2 hre
  have ⟨hf, hb⟩ := mul_add_unique hb1 hb2 hfb
  exact ⟨hi, hf, hb⟩

theorem soaOffset_injective_index {fieldBase elemSize i1 i2 : Nat}
    (he : 0 < elemSize)
    (heq : soaOffset fieldBase elemSize i1 = soaOffset fieldBase elemSize i2) :
    i1 = i2 := by
  unfold soaOffset at heq
  have hmul : i1 * elemSize = i2 * elemSize := by omega
  exact Nat.eq_of_mul_eq_mul_right he hmul

/-- **SoA Pair Injectivity (Arbitrary Disjoint Field Bases)**:
    For any two valid `(fieldBase, i)` pairs whose field ranges are either identical or
    disjoint, equal `soaOffset` implies identical field base and identical element index. -/
theorem soaOffset_injective_pair {fieldBase1 fieldBase2 elemSize N i1 i2 : Nat}
    (he : 0 < elemSize) (hi1 : i1 < N) (hi2 : i2 < N)
    (hdisj : fieldBase1 = fieldBase2 ∨
             byteRangesDisjoint fieldBase1 (N * elemSize) fieldBase2 (N * elemSize))
    (heq : soaOffset fieldBase1 elemSize i1 = soaOffset fieldBase2 elemSize i2) :
    fieldBase1 = fieldBase2 ∧ i1 = i2 := by
  rcases hdisj with hsame | hsep
  · subst hsame
    exact ⟨rfl, soaOffset_injective_index he heq⟩
  · exfalso
    unfold soaOffset at heq
    have hb1 : i1 * elemSize < N * elemSize := by
      have h1 : (i1 + 1) * elemSize ≤ N * elemSize := Nat.mul_le_mul_right elemSize hi1
      have h2 : (i1 + 1) * elemSize = i1 * elemSize + elemSize := Nat.succ_mul i1 elemSize
      omega
    have hb2 : i2 * elemSize < N * elemSize := by
      have h1 : (i2 + 1) * elemSize ≤ N * elemSize := Nat.mul_le_mul_right elemSize hi2
      have h2 : (i2 + 1) * elemSize = i2 * elemSize + elemSize := Nat.succ_mul i2 elemSize
      omega
    rcases hsep with h12 | h21 <;> omega

/-- **SoA Field-Range Disjointness (`restrict` soundness)**:
    Distinct fields `f1 ≠ f2` occupy strictly disjoint byte intervals. -/
theorem soa_field_ranges_disjoint {base fieldStride elemSize N f1 f2 : Nat}
    (hfit : N * elemSize ≤ fieldStride)
    (hne : f1 ≠ f2) :
    byteRangesDisjoint (base + f1 * fieldStride) (N * elemSize)
                       (base + f2 * fieldStride) (N * elemSize) := by
  unfold byteRangesDisjoint
  by_cases hlt : f1 < f2
  · left
    have h1 : (f1 + 1) * fieldStride ≤ f2 * fieldStride := Nat.mul_le_mul_right fieldStride hlt
    have h2 : (f1 + 1) * fieldStride = f1 * fieldStride + fieldStride := Nat.succ_mul f1 fieldStride
    omega
  · right
    have hgt : f2 < f1 := by omega
    have h1 : (f2 + 1) * fieldStride ≤ f1 * fieldStride := Nat.mul_le_mul_right fieldStride hgt
    have h2 : (f2 + 1) * fieldStride = f2 * fieldStride + fieldStride := Nat.succ_mul f2 fieldStride
    omega

/-- **Field Disjointness Theorem (SoA)**:
    Distinct fields `f1 ≠ f2` never share any byte across any elements `i1, i2 < N`. -/
theorem soa_fields_disjoint {base fieldStride elemSize N f1 f2 i1 i2 b1 b2 : Nat}
    (hfit : N * elemSize ≤ fieldStride)
    (hi1 : i1 < N) (hi2 : i2 < N)
    (hb1 : b1 < elemSize) (hb2 : b2 < elemSize)
    (hne : f1 ≠ f2) :
    soaAddr base fieldStride elemSize f1 i1 + b1 ≠
    soaAddr base fieldStride elemSize f2 i2 + b2 := by
  intro heq
  unfold soaAddr soaOffset at heq
  have h1 : i1 * elemSize + b1 < fieldStride := by
    have hstep : (i1 + 1) * elemSize ≤ N * elemSize := Nat.mul_le_mul_right elemSize hi1
    have hexp : (i1 + 1) * elemSize = i1 * elemSize + elemSize := Nat.succ_mul i1 elemSize
    omega
  have h2 : i2 * elemSize + b2 < fieldStride := by
    have hstep : (i2 + 1) * elemSize ≤ N * elemSize := Nat.mul_le_mul_right elemSize hi2
    have hexp : (i2 + 1) * elemSize = i2 * elemSize + elemSize := Nat.succ_mul i2 elemSize
    omega
  have hre : f1 * fieldStride + (i1 * elemSize + b1) =
             f2 * fieldStride + (i2 * elemSize + b2) := by omega
  have ⟨hf, _⟩ := mul_add_unique h1 h2 hre
  exact hne hf

theorem soaAddr_byte_injective {base fieldStride elemSize N f1 f2 i1 i2 b1 b2 : Nat}
    (hfit : N * elemSize ≤ fieldStride)
    (hi1 : i1 < N) (hi2 : i2 < N)
    (hb1 : b1 < elemSize) (hb2 : b2 < elemSize)
    (heq : soaAddr base fieldStride elemSize f1 i1 + b1 =
           soaAddr base fieldStride elemSize f2 i2 + b2) :
    f1 = f2 ∧ i1 = i2 ∧ b1 = b2 := by
  unfold soaAddr soaOffset at heq
  have h1 : i1 * elemSize + b1 < fieldStride := by
    have hstep : (i1 + 1) * elemSize ≤ N * elemSize := Nat.mul_le_mul_right elemSize hi1
    have hexp : (i1 + 1) * elemSize = i1 * elemSize + elemSize := Nat.succ_mul i1 elemSize
    omega
  have h2 : i2 * elemSize + b2 < fieldStride := by
    have hstep : (i2 + 1) * elemSize ≤ N * elemSize := Nat.mul_le_mul_right elemSize hi2
    have hexp : (i2 + 1) * elemSize = i2 * elemSize + elemSize := Nat.succ_mul i2 elemSize
    omega
  have hre : f1 * fieldStride + (i1 * elemSize + b1) =
             f2 * fieldStride + (i2 * elemSize + b2) := by omega
  have ⟨hf, hib⟩ := mul_add_unique h1 h2 hre
  have ⟨hi, hb⟩ := mul_add_unique hb1 hb2 hib
  exact ⟨hf, hi, hb⟩

theorem aosoaOffset_injective_index {tileK tileBytes fieldTileOff elemSize i1 i2 : Nat}
    (hK : 0 < tileK) (he : 0 < elemSize)
    (hfit : fieldTileOff + tileK * elemSize ≤ tileBytes)
    (heq : aosoaOffset tileK tileBytes fieldTileOff elemSize i1 =
           aosoaOffset tileK tileBytes fieldTileOff elemSize i2) :
    i1 = i2 := by
  unfold aosoaOffset at heq
  have hm1 : i1 % tileK < tileK := Nat.mod_lt i1 hK
  have hm2 : i2 % tileK < tileK := Nat.mod_lt i2 hK
  have hr1 : fieldTileOff + (i1 % tileK) * elemSize < tileBytes := by
    have h1 : (i1 % tileK + 1) * elemSize ≤ tileK * elemSize := Nat.mul_le_mul_right elemSize hm1
    have h2 : (i1 % tileK + 1) * elemSize = (i1 % tileK) * elemSize + elemSize :=
      Nat.succ_mul (i1 % tileK) elemSize
    omega
  have hr2 : fieldTileOff + (i2 % tileK) * elemSize < tileBytes := by
    have h1 : (i2 % tileK + 1) * elemSize ≤ tileK * elemSize := Nat.mul_le_mul_right elemSize hm2
    have h2 : (i2 % tileK + 1) * elemSize = (i2 % tileK) * elemSize + elemSize :=
      Nat.succ_mul (i2 % tileK) elemSize
    omega
  have hre : (i1 / tileK) * tileBytes + (fieldTileOff + (i1 % tileK) * elemSize) =
             (i2 / tileK) * tileBytes + (fieldTileOff + (i2 % tileK) * elemSize) := by omega
  have ⟨hd, hr⟩ := mul_add_unique hr1 hr2 hre
  have hmul : (i1 % tileK) * elemSize = (i2 % tileK) * elemSize := by omega
  have hmod : i1 % tileK = i2 % tileK := Nat.eq_of_mul_eq_mul_right he hmul
  have hdiv1 : i1 = tileK * (i1 / tileK) + i1 % tileK := (Nat.div_add_mod i1 tileK).symm
  have hdiv2 : i2 = tileK * (i2 / tileK) + i2 % tileK := (Nat.div_add_mod i2 tileK).symm
  rw [hdiv1, hdiv2, hd, hmod]

/-- **AoSoA Pair Injectivity (Arbitrary Disjoint Per-Tile Field Offsets)**:
    For any two valid `(fieldTileOff, i)` pairs whose within-tile field ranges are either
    identical or disjoint, equal `aosoaOffset` implies identical field offset and index. -/
theorem aosoaOffset_injective_pair
    {tileK tileBytes fieldTileOff1 fieldTileOff2 elemSize i1 i2 : Nat}
    (hK : 0 < tileK) (he : 0 < elemSize)
    (hfit1 : fieldTileOff1 + tileK * elemSize ≤ tileBytes)
    (hfit2 : fieldTileOff2 + tileK * elemSize ≤ tileBytes)
    (hdisj : fieldTileOff1 = fieldTileOff2 ∨
             byteRangesDisjoint fieldTileOff1 (tileK * elemSize) fieldTileOff2 (tileK * elemSize))
    (heq : aosoaOffset tileK tileBytes fieldTileOff1 elemSize i1 =
           aosoaOffset tileK tileBytes fieldTileOff2 elemSize i2) :
    fieldTileOff1 = fieldTileOff2 ∧ i1 = i2 := by
  unfold aosoaOffset at heq
  have hm1 : i1 % tileK < tileK := Nat.mod_lt i1 hK
  have hm2 : i2 % tileK < tileK := Nat.mod_lt i2 hK
  have hl1 : (i1 % tileK) * elemSize < tileK * elemSize := by
    have h1 : (i1 % tileK + 1) * elemSize ≤ tileK * elemSize := Nat.mul_le_mul_right elemSize hm1
    have h2 : (i1 % tileK + 1) * elemSize = (i1 % tileK) * elemSize + elemSize :=
      Nat.succ_mul (i1 % tileK) elemSize
    omega
  have hl2 : (i2 % tileK) * elemSize < tileK * elemSize := by
    have h1 : (i2 % tileK + 1) * elemSize ≤ tileK * elemSize := Nat.mul_le_mul_right elemSize hm2
    have h2 : (i2 % tileK + 1) * elemSize = (i2 % tileK) * elemSize + elemSize :=
      Nat.succ_mul (i2 % tileK) elemSize
    omega
  have hre : (i1 / tileK) * tileBytes + (fieldTileOff1 + (i1 % tileK) * elemSize) =
             (i2 / tileK) * tileBytes + (fieldTileOff2 + (i2 % tileK) * elemSize) := by omega
  have ⟨hd, hr⟩ := mul_add_unique (by omega : fieldTileOff1 + (i1 % tileK) * elemSize < tileBytes)
                                  (by omega : fieldTileOff2 + (i2 % tileK) * elemSize < tileBytes)
                                  hre
  rcases hdisj with hsame | hsep
  · subst hsame
    have hmul : (i1 % tileK) * elemSize = (i2 % tileK) * elemSize := by omega
    have hmod : i1 % tileK = i2 % tileK := Nat.eq_of_mul_eq_mul_right he hmul
    have hdiv1 : i1 = tileK * (i1 / tileK) + i1 % tileK := (Nat.div_add_mod i1 tileK).symm
    have hdiv2 : i2 = tileK * (i2 / tileK) + i2 % tileK := (Nat.div_add_mod i2 tileK).symm
    exact ⟨rfl, by rw [hdiv1, hdiv2, hd, hmod]⟩
  · exfalso
    rcases hsep with h12 | h21 <;> omega

/-- **AoSoA Per-Tile Field-Range Disjointness (`restrict` soundness)**:
    Within any tile `t`, distinct fields `f1 ≠ f2` occupy strictly disjoint byte ranges. -/
theorem aosoa_field_ranges_disjoint
    {base tileK tileBytes tileFieldStride elemSize t f1 f2 : Nat}
    (hfieldFit : tileK * elemSize ≤ tileFieldStride)
    (hne : f1 ≠ f2) :
    byteRangesDisjoint (base + t * tileBytes + f1 * tileFieldStride) (tileK * elemSize)
                       (base + t * tileBytes + f2 * tileFieldStride) (tileK * elemSize) := by
  unfold byteRangesDisjoint
  by_cases hlt : f1 < f2
  · left
    have h1 : (f1 + 1) * tileFieldStride ≤ f2 * tileFieldStride :=
      Nat.mul_le_mul_right tileFieldStride hlt
    have h2 : (f1 + 1) * tileFieldStride = f1 * tileFieldStride + tileFieldStride :=
      Nat.succ_mul f1 tileFieldStride
    omega
  · right
    have hgt : f2 < f1 := by omega
    have h1 : (f2 + 1) * tileFieldStride ≤ f1 * tileFieldStride :=
      Nat.mul_le_mul_right tileFieldStride hgt
    have h2 : (f2 + 1) * tileFieldStride = f2 * tileFieldStride + tileFieldStride :=
      Nat.succ_mul f2 tileFieldStride
    omega

/-- **Field Disjointness Theorem (AoSoA)**:
    Distinct fields `f1 ≠ f2` occupy strictly disjoint byte addresses across all tiles and lanes. -/
theorem aosoa_fields_disjoint
    {base tileK tileBytes tileFieldStride elemSize F f1 f2 i1 i2 b1 b2 : Nat}
    (hK : 0 < tileK)
    (hfieldFit : tileK * elemSize ≤ tileFieldStride)
    (htileFit : F * tileFieldStride ≤ tileBytes)
    (hf1 : f1 < F) (hf2 : f2 < F)
    (hb1 : b1 < elemSize) (hb2 : b2 < elemSize)
    (hne : f1 ≠ f2) :
    aosoaAddr base tileK tileBytes tileFieldStride elemSize f1 i1 + b1 ≠
    aosoaAddr base tileK tileBytes tileFieldStride elemSize f2 i2 + b2 := by
  intro heq
  unfold aosoaAddr aosoaOffset at heq
  have hm1 : i1 % tileK < tileK := Nat.mod_lt i1 hK
  have hm2 : i2 % tileK < tileK := Nat.mod_lt i2 hK
  have hlane1 : (i1 % tileK) * elemSize + b1 < tileFieldStride := by
    have h1 : (i1 % tileK + 1) * elemSize ≤ tileK * elemSize := Nat.mul_le_mul_right elemSize hm1
    have h2 : (i1 % tileK + 1) * elemSize = (i1 % tileK) * elemSize + elemSize :=
      Nat.succ_mul (i1 % tileK) elemSize
    omega
  have hlane2 : (i2 % tileK) * elemSize + b2 < tileFieldStride := by
    have h1 : (i2 % tileK + 1) * elemSize ≤ tileK * elemSize := Nat.mul_le_mul_right elemSize hm2
    have h2 : (i2 % tileK + 1) * elemSize = (i2 % tileK) * elemSize + elemSize :=
      Nat.succ_mul (i2 % tileK) elemSize
    omega
  have hinTile1 : f1 * tileFieldStride + ((i1 % tileK) * elemSize + b1) < tileBytes := by
    have h1 : (f1 + 1) * tileFieldStride ≤ F * tileFieldStride :=
      Nat.mul_le_mul_right tileFieldStride hf1
    have h2 : (f1 + 1) * tileFieldStride = f1 * tileFieldStride + tileFieldStride :=
      Nat.succ_mul f1 tileFieldStride
    omega
  have hinTile2 : f2 * tileFieldStride + ((i2 % tileK) * elemSize + b2) < tileBytes := by
    have h1 : (f2 + 1) * tileFieldStride ≤ F * tileFieldStride :=
      Nat.mul_le_mul_right tileFieldStride hf2
    have h2 : (f2 + 1) * tileFieldStride = f2 * tileFieldStride + tileFieldStride :=
      Nat.succ_mul f2 tileFieldStride
    omega
  have hre : (i1 / tileK) * tileBytes + (f1 * tileFieldStride + ((i1 % tileK) * elemSize + b1)) =
             (i2 / tileK) * tileBytes + (f2 * tileFieldStride + ((i2 % tileK) * elemSize + b2)) := by
    omega
  have ⟨_, hinner⟩ := mul_add_unique hinTile1 hinTile2 hre
  have ⟨hf, _⟩ := mul_add_unique hlane1 hlane2 hinner
  exact hne hf

theorem aosoaAddr_byte_injective
    {base tileK tileBytes tileFieldStride elemSize F f1 f2 i1 i2 b1 b2 : Nat}
    (hK : 0 < tileK)
    (hfieldFit : tileK * elemSize ≤ tileFieldStride)
    (htileFit : F * tileFieldStride ≤ tileBytes)
    (hf1 : f1 < F) (hf2 : f2 < F)
    (hb1 : b1 < elemSize) (hb2 : b2 < elemSize)
    (heq : aosoaAddr base tileK tileBytes tileFieldStride elemSize f1 i1 + b1 =
           aosoaAddr base tileK tileBytes tileFieldStride elemSize f2 i2 + b2) :
    f1 = f2 ∧ i1 = i2 ∧ b1 = b2 := by
  unfold aosoaAddr aosoaOffset at heq
  have hm1 : i1 % tileK < tileK := Nat.mod_lt i1 hK
  have hm2 : i2 % tileK < tileK := Nat.mod_lt i2 hK
  have hlane1 : (i1 % tileK) * elemSize + b1 < tileFieldStride := by
    have h1 : (i1 % tileK + 1) * elemSize ≤ tileK * elemSize := Nat.mul_le_mul_right elemSize hm1
    have h2 : (i1 % tileK + 1) * elemSize = (i1 % tileK) * elemSize + elemSize :=
      Nat.succ_mul (i1 % tileK) elemSize
    omega
  have hlane2 : (i2 % tileK) * elemSize + b2 < tileFieldStride := by
    have h1 : (i2 % tileK + 1) * elemSize ≤ tileK * elemSize := Nat.mul_le_mul_right elemSize hm2
    have h2 : (i2 % tileK + 1) * elemSize = (i2 % tileK) * elemSize + elemSize :=
      Nat.succ_mul (i2 % tileK) elemSize
    omega
  have hinTile1 : f1 * tileFieldStride + ((i1 % tileK) * elemSize + b1) < tileBytes := by
    have h1 : (f1 + 1) * tileFieldStride ≤ F * tileFieldStride :=
      Nat.mul_le_mul_right tileFieldStride hf1
    have h2 : (f1 + 1) * tileFieldStride = f1 * tileFieldStride + tileFieldStride :=
      Nat.succ_mul f1 tileFieldStride
    omega
  have hinTile2 : f2 * tileFieldStride + ((i2 % tileK) * elemSize + b2) < tileBytes := by
    have h1 : (f2 + 1) * tileFieldStride ≤ F * tileFieldStride :=
      Nat.mul_le_mul_right tileFieldStride hf2
    have h2 : (f2 + 1) * tileFieldStride = f2 * tileFieldStride + tileFieldStride :=
      Nat.succ_mul f2 tileFieldStride
    omega
  have hre : (i1 / tileK) * tileBytes + (f1 * tileFieldStride + ((i1 % tileK) * elemSize + b1)) =
             (i2 / tileK) * tileBytes + (f2 * tileFieldStride + ((i2 % tileK) * elemSize + b2)) := by
    omega
  have ⟨hdiv, hinner⟩ := mul_add_unique hinTile1 hinTile2 hre
  have ⟨hf, hlb⟩ := mul_add_unique hlane1 hlane2 hinner
  have ⟨hmod, hb⟩ := mul_add_unique hb1 hb2 hlb
  have hdiv1 : i1 = tileK * (i1 / tileK) + i1 % tileK := (Nat.div_add_mod i1 tileK).symm
  have hdiv2 : i2 = tileK * (i2 / tileK) + i2 % tileK := (Nat.div_add_mod i2 tileK).symm
  exact ⟨hf, by rw [hdiv1, hdiv2, hdiv, hmod], hb⟩

/-- **Algebraic Unification (Boundary 1)**: AoSoA with `tileK = 1` reduces identically to AoS. -/
theorem aosoa_eq_aos_of_tile_one (tileBytes fieldTileOff elemSize i : Nat) :
    aosoaOffset 1 tileBytes fieldTileOff elemSize i =
    aosOffset tileBytes fieldTileOff i := by
  simp [aosoaOffset, aosOffset, Nat.mod_one]

/-- **Algebraic Unification (Boundary 2)**: AoSoA with `i < tileK` reduces identically to SoA. -/
theorem aosoa_eq_soa_of_lt_tile {tileK tileBytes fieldTileOff elemSize i : Nat}
    (hlt : i < tileK) :
    aosoaOffset tileK tileBytes fieldTileOff elemSize i =
    soaOffset fieldTileOff elemSize i := by
  simp [aosoaOffset, soaOffset, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

-- ============================================================================
-- SECTION 3: Observational Equivalence, Read-Write Commutation & Repacking
-- ============================================================================

/-- An abstract layout mapping `(field, index) ↦ address`. -/
abbrev LayoutMap := Nat → Nat → Nat

/-- Injectivity of a layout on the valid tensor domain `f < F ∧ i < N`. -/
def LayoutInjective (L : LayoutMap) (F N : Nat) : Prop :=
  ∀ f1 f2 i1 i2, f1 < F → f2 < F → i1 < N → i2 < N →
    L f1 i1 = L f2 i2 → f1 = f2 ∧ i1 = i2

/-- Observational equivalence relation between two flat memories under layouts `L1, L2`. -/
def LayoutRel (L1 L2 : LayoutMap) (F N : Nat) (m1 m2 : FlatMem) : Prop :=
  ∀ f i, f < F → i < N → memRead m1 (L1 f i) = memRead m2 (L2 f i)

/-- Tensor operations: direct field write, same-index read-modify-write (e.g., FMA
    kick-drift particle updates `dst[i] := fn(dst[i], src[i])`), and cross-index pairwise
    read-modify-write (e.g., N-body pairwise force accumulation `dst[i] := fn(dst[i], src[j])`). -/
inductive FieldOp where
  | write (f i val : Nat)
  | rmw (dstF srcF i : Nat) (fn : Nat → Nat → Nat)
  | rmwPair (dstF dstI srcF srcI : Nat) (fn : Nat → Nat → Nat)

/-- Domain validity predicate for a single `FieldOp`. -/
def FieldOp.valid (F N : Nat) : FieldOp → Prop
  | .write f i _ => f < F ∧ i < N
  | .rmw dstF srcF i _ => dstF < F ∧ srcF < F ∧ i < N
  | .rmwPair dstF dstI srcF srcI _ => dstF < F ∧ dstI < N ∧ srcF < F ∧ srcI < N

/-- Execute one `FieldOp` under layout `L`. -/
def execOp (L : LayoutMap) (m : FlatMem) : FieldOp → FlatMem
  | .write f i val => memWrite m (L f i) val
  | .rmw dstF srcF i fn =>
      let cur := memRead m (L dstF i)
      let src := memRead m (L srcF i)
      memWrite m (L dstF i) (fn cur src)
  | .rmwPair dstF dstI srcF srcI fn =>
      let cur := memRead m (L dstF dstI)
      let src := memRead m (L srcF srcI)
      memWrite m (L dstF dstI) (fn cur src)

/-- Execute a finite program (trace of elementwise operations) under layout `L`. -/
def execOps (L : LayoutMap) (m : FlatMem) : List FieldOp → FlatMem
  | [] => m
  | op :: rest => execOps L (execOp L m op) rest

theorem aosAddr_layoutInjective {base stride elemSize F N : Nat}
    (he : 0 < elemSize) (hfit : F * elemSize ≤ stride) :
    LayoutInjective (aosAddr base stride elemSize) F N := by
  intro f1 f2 i1 i2 hf1 hf2 _ _ heq
  have h0 : aosAddr base stride elemSize f1 i1 + 0 =
            aosAddr base stride elemSize f2 i2 + 0 := by omega
  have ⟨hi, hf, _⟩ := aosAddr_byte_injective hfit hf1 hf2 he he h0
  exact ⟨hf, hi⟩

theorem soaAddr_layoutInjective {base fieldStride elemSize F N : Nat}
    (he : 0 < elemSize) (hfit : N * elemSize ≤ fieldStride) :
    LayoutInjective (soaAddr base fieldStride elemSize) F N := by
  intro f1 f2 i1 i2 _ _ hi1 hi2 heq
  have h0 : soaAddr base fieldStride elemSize f1 i1 + 0 =
            soaAddr base fieldStride elemSize f2 i2 + 0 := by omega
  have ⟨hf, hi, _⟩ := soaAddr_byte_injective hfit hi1 hi2 he he h0
  exact ⟨hf, hi⟩

theorem aosoaAddr_layoutInjective
    {base tileK tileBytes tileFieldStride elemSize F N : Nat}
    (hK : 0 < tileK) (he : 0 < elemSize)
    (hfieldFit : tileK * elemSize ≤ tileFieldStride)
    (htileFit : F * tileFieldStride ≤ tileBytes) :
    LayoutInjective (aosoaAddr base tileK tileBytes tileFieldStride elemSize) F N := by
  intro f1 f2 i1 i2 hf1 hf2 _ _ heq
  have h0 : aosoaAddr base tileK tileBytes tileFieldStride elemSize f1 i1 + 0 =
            aosoaAddr base tileK tileBytes tileFieldStride elemSize f2 i2 + 0 := by omega
  have ⟨hf, hi, _⟩ :=
    aosoaAddr_byte_injective hK hfieldFit htileFit hf1 hf2 he he h0
  exact ⟨hf, hi⟩

theorem layoutWrite_preserves_rel {L1 L2 : LayoutMap} {F N f i val : Nat}
    {m1 m2 : FlatMem}
    (hinj1 : LayoutInjective L1 F N) (hinj2 : LayoutInjective L2 F N)
    (hrel : LayoutRel L1 L2 F N m1 m2)
    (hf : f < F) (hi : i < N) :
    LayoutRel L1 L2 F N (memWrite m1 (L1 f i) val) (memWrite m2 (L2 f i) val) := by
  intro f' i' hf' hi'
  by_cases hsame : f' = f ∧ i' = i
  · rcases hsame with ⟨rfl, rfl⟩
    rw [memRead_memWrite_same, memRead_memWrite_same]
  · have hne1 : L1 f' i' ≠ L1 f i := by
      intro heq
      exact hsame (hinj1 f' f i' i hf' hf hi' hi heq)
    have hne2 : L2 f' i' ≠ L2 f i := by
      intro heq
      exact hsame (hinj2 f' f i' i hf' hf hi' hi heq)
    rw [memRead_memWrite_ne _ _ _ _ hne1, memRead_memWrite_ne _ _ _ _ hne2]
    exact hrel f' i' hf' hi'

theorem execOp_preserves_rel {L1 L2 : LayoutMap} {F N : Nat} {m1 m2 : FlatMem}
    {op : FieldOp}
    (hinj1 : LayoutInjective L1 F N) (hinj2 : LayoutInjective L2 F N)
    (hrel : LayoutRel L1 L2 F N m1 m2)
    (hval : op.valid F N) :
    LayoutRel L1 L2 F N (execOp L1 m1 op) (execOp L2 m2 op) := by
  cases op with
  | write f i val =>
      rcases hval with ⟨hf, hi⟩
      exact layoutWrite_preserves_rel hinj1 hinj2 hrel hf hi
  | rmw dstF srcF i fn =>
      rcases hval with ⟨hdst, hsrc, hi⟩
      simp only [execOp]
      have hcur : memRead m1 (L1 dstF i) = memRead m2 (L2 dstF i) := hrel dstF i hdst hi
      have hsrcEq : memRead m1 (L1 srcF i) = memRead m2 (L2 srcF i) := hrel srcF i hsrc hi
      rw [hcur, hsrcEq]
      exact layoutWrite_preserves_rel hinj1 hinj2 hrel hdst hi
  | rmwPair dstF dstI srcF srcI fn =>
      rcases hval with ⟨hdstF, hdstI, hsrcF, hsrcI⟩
      simp only [execOp]
      have hcur : memRead m1 (L1 dstF dstI) = memRead m2 (L2 dstF dstI) := hrel dstF dstI hdstF hdstI
      have hsrcEq : memRead m1 (L1 srcF srcI) = memRead m2 (L2 srcF srcI) := hrel srcF srcI hsrcF hsrcI
      rw [hcur, hsrcEq]
      exact layoutWrite_preserves_rel hinj1 hinj2 hrel hdstF hdstI

/-- **General Layout Read-Write Commutation Theorem**:
    Any valid program of elementwise field updates commutes identically between any
    two injective memory layouts. -/
theorem execOps_preserves_rel {L1 L2 : LayoutMap} {F N : Nat} {m1 m2 : FlatMem}
    (ops : List FieldOp)
    (hinj1 : LayoutInjective L1 F N) (hinj2 : LayoutInjective L2 F N)
    (hrel : LayoutRel L1 L2 F N m1 m2)
    (hvals : ∀ op ∈ ops, op.valid F N) :
    LayoutRel L1 L2 F N (execOps L1 m1 ops) (execOps L2 m2 ops) := by
  induction ops generalizing m1 m2 with
  | nil => exact hrel
  | cons op rest ih =>
      have hop : op.valid F N := hvals op (List.Mem.head rest)
      have hrest : ∀ o ∈ rest, o.valid F N := fun o ho => hvals o (List.Mem.tail op ho)
      exact ih (execOp_preserves_rel hinj1 hinj2 hrel hop) hrest

/-- **Observational Equivalence / Read-Write Commutation Theorem (AoS ↔ SoA)**:
    Translating any sequence of elementwise field writes and read-modify-writes from
    AoS to SoA preserves exact read/write state for every valid `(f, i)`. -/
theorem aos_soa_read_write_equiv
    {baseAos stride baseSoa fieldStride elemSize F N : Nat}
    {mAos mSoa : FlatMem} (ops : List FieldOp)
    (he : 0 < elemSize)
    (hAosFit : F * elemSize ≤ stride)
    (hSoaFit : N * elemSize ≤ fieldStride)
    (hinit : LayoutRel (aosAddr baseAos stride elemSize)
                       (soaAddr baseSoa fieldStride elemSize) F N mAos mSoa)
    (hvals : ∀ op ∈ ops, op.valid F N) :
    LayoutRel (aosAddr baseAos stride elemSize)
              (soaAddr baseSoa fieldStride elemSize) F N
              (execOps (aosAddr baseAos stride elemSize) mAos ops)
              (execOps (soaAddr baseSoa fieldStride elemSize) mSoa ops) :=
  execOps_preserves_rel ops
    (aosAddr_layoutInjective he hAosFit)
    (soaAddr_layoutInjective he hSoaFit)
    hinit hvals

/-- **Observational Equivalence (AoS ↔ AoSoA)**. -/
theorem aos_aosoa_read_write_equiv
    {baseAos stride baseAosoa tileK tileBytes tileFieldStride elemSize F N : Nat}
    {mAos mAosoa : FlatMem} (ops : List FieldOp)
    (hK : 0 < tileK) (he : 0 < elemSize)
    (hAosFit : F * elemSize ≤ stride)
    (hFieldFit : tileK * elemSize ≤ tileFieldStride)
    (hTileFit : F * tileFieldStride ≤ tileBytes)
    (hinit : LayoutRel (aosAddr baseAos stride elemSize)
                       (aosoaAddr baseAosoa tileK tileBytes tileFieldStride elemSize) F N
                       mAos mAosoa)
    (hvals : ∀ op ∈ ops, op.valid F N) :
    LayoutRel (aosAddr baseAos stride elemSize)
              (aosoaAddr baseAosoa tileK tileBytes tileFieldStride elemSize) F N
              (execOps (aosAddr baseAos stride elemSize) mAos ops)
              (execOps (aosoaAddr baseAosoa tileK tileBytes tileFieldStride elemSize) mAosoa ops) :=
  execOps_preserves_rel ops
    (aosAddr_layoutInjective he hAosFit)
    (aosoaAddr_layoutInjective hK he hFieldFit hTileFit)
    hinit hvals

/-- **Observational Equivalence (SoA ↔ AoSoA)**. -/
theorem soa_aosoa_read_write_equiv
    {baseSoa fieldStride baseAosoa tileK tileBytes tileFieldStride elemSize F N : Nat}
    {mSoa mAosoa : FlatMem} (ops : List FieldOp)
    (hK : 0 < tileK) (he : 0 < elemSize)
    (hSoaFit : N * elemSize ≤ fieldStride)
    (hFieldFit : tileK * elemSize ≤ tileFieldStride)
    (hTileFit : F * tileFieldStride ≤ tileBytes)
    (hinit : LayoutRel (soaAddr baseSoa fieldStride elemSize)
                       (aosoaAddr baseAosoa tileK tileBytes tileFieldStride elemSize) F N
                       mSoa mAosoa)
    (hvals : ∀ op ∈ ops, op.valid F N) :
    LayoutRel (soaAddr baseSoa fieldStride elemSize)
              (aosoaAddr baseAosoa tileK tileBytes tileFieldStride elemSize) F N
              (execOps (soaAddr baseSoa fieldStride elemSize) mSoa ops)
              (execOps (aosoaAddr baseAosoa tileK tileBytes tileFieldStride elemSize) mAosoa ops) :=
  execOps_preserves_rel ops
    (soaAddr_layoutInjective he hSoaFit)
    (aosoaAddr_layoutInjective hK he hFieldFit hTileFit)
    hinit hvals

/-- Functional repacking of a single field `f` across indices `0..k-1` from `Lsrc` to `Ldst`. -/
def repackField (Lsrc Ldst : LayoutMap) (mSrc mDst : FlatMem) (f : Nat) : Nat → FlatMem
  | 0 => mDst
  | k + 1 =>
      let m' := repackField Lsrc Ldst mSrc mDst f k
      memWrite m' (Ldst f k) (memRead mSrc (Lsrc f k))

/-- Functional repacking of all fields `0..F-1`, elements `0..N-1` from `Lsrc` to `Ldst`. -/
def repackLayout (Lsrc Ldst : LayoutMap) (mSrc mDst : FlatMem) (N : Nat) : Nat → FlatMem
  | 0 => mDst
  | F + 1 =>
      let m' := repackLayout Lsrc Ldst mSrc mDst N F
      repackField Lsrc Ldst mSrc m' F N

private theorem repackField_read_same {Lsrc Ldst : LayoutMap} {F N f k : Nat}
    {mSrc mDst : FlatMem}
    (hinj : LayoutInjective Ldst F N) (hf : f < F) (hk : k ≤ N) :
    ∀ i, i < k → memRead (repackField Lsrc Ldst mSrc mDst f k) (Ldst f i) =
                  memRead mSrc (Lsrc f i) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      simp only [repackField]
      by_cases hik : i = k
      · subst hik
        exact memRead_memWrite_same _ _ _
      · have hne : Ldst f i ≠ Ldst f k := by
          intro heq
          have ⟨_, hiEq⟩ := hinj f f i k hf hf (by omega) (by omega) heq
          exact hik hiEq
        rw [memRead_memWrite_ne _ _ _ _ hne]
        exact ih (by omega) i (by omega)

private theorem repackField_read_other {Lsrc Ldst : LayoutMap} {F N f f' i k : Nat}
    {mSrc mDst : FlatMem}
    (hinj : LayoutInjective Ldst F N)
    (hf : f < F) (hf' : f' < F) (hi : i < N) (hk : k ≤ N) (hnef : f' ≠ f) :
    memRead (repackField Lsrc Ldst mSrc mDst f k) (Ldst f' i) =
    memRead mDst (Ldst f' i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [repackField]
      have hne : Ldst f' i ≠ Ldst f k := by
        intro heq
        have ⟨hfEq, _⟩ := hinj f' f i k hf' hf hi (by omega) heq
        exact hnef hfEq
      rw [memRead_memWrite_ne _ _ _ _ hne]
      exact ih (by omega)

theorem repackLayout_establishes_rel {Lsrc Ldst : LayoutMap} {F N : Nat}
    {mSrc mDst : FlatMem}
    (hinj : LayoutInjective Ldst F N) :
    LayoutRel Lsrc Ldst F N mSrc (repackLayout Lsrc Ldst mSrc mDst N F) := by
  have hgen : ∀ k, k ≤ F → ∀ f i, f < k → i < N →
      memRead mSrc (Lsrc f i) = memRead (repackLayout Lsrc Ldst mSrc mDst N k) (Ldst f i) := by
    intro k hk
    induction k with
    | zero => intro f _ hf; omega
    | succ k ih =>
        intro f i hf hi
        simp only [repackLayout]
        by_cases hfk : f = k
        · subst hfk
          exact (repackField_read_same hinj (by omega) (Nat.le_refl N) i hi).symm
        · rw [repackField_read_other hinj (by omega) (by omega) hi (Nat.le_refl N) hfk]
          exact ih (by omega) f i (by omega) hi
  intro f i hf hi
  exact hgen F (Nat.le_refl F) f i hf hi

/-- **Exact AoS → SoA → AoS Roundtrip Bijection**:
    Repacking AoS into SoA and back into AoS recovers the exact original values at
    every valid `(f, i)`. -/
theorem repack_aos_soa_roundtrip
    {baseAos stride baseSoa fieldStride elemSize F N : Nat}
    {mAos mSoaScratch mAosOut : FlatMem}
    (he : 0 < elemSize)
    (hAosFit : F * elemSize ≤ stride)
    (hSoaFit : N * elemSize ≤ fieldStride) :
    let LA := aosAddr baseAos stride elemSize
    let LS := soaAddr baseSoa fieldStride elemSize
    let mSoa := repackLayout LA LS mAos mSoaScratch N F
    let mBack := repackLayout LS LA mSoa mAosOut N F
    ∀ f i, f < F → i < N → memRead mBack (LA f i) = memRead mAos (LA f i) := by
  intro LA LS mSoa mBack f i hf hi
  have h1 : LayoutRel LA LS F N mAos mSoa :=
    repackLayout_establishes_rel (soaAddr_layoutInjective he hSoaFit)
  have h2 : LayoutRel LS LA F N mSoa mBack :=
    repackLayout_establishes_rel (aosAddr_layoutInjective he hAosFit)
  exact (h2 f i hf hi).symm.trans (h1 f i hf hi).symm

/-- Byte-level injectivity of a layout over `(f, i, b)` for `f < F, i < N, b < elemSize`. -/
def LayoutByteInjective (L : LayoutMap) (F N elemSize : Nat) : Prop :=
  ∀ f1 f2 i1 i2 b1 b2, f1 < F → f2 < F → i1 < N → i2 < N → b1 < elemSize → b2 < elemSize →
    L f1 i1 + b1 = L f2 i2 + b2 → f1 = f2 ∧ i1 = i2 ∧ b1 = b2

/-- Byte-level observational equivalence across all `elemSize` bytes of every `(f, i)`. -/
def LayoutByteRel (L1 L2 : LayoutMap) (F N elemSize : Nat) (m1 m2 : FlatMem) : Prop :=
  ∀ f i b, f < F → i < N → b < elemSize →
    memRead m1 (L1 f i + b) = memRead m2 (L2 f i + b)

/-- Multi-byte `memcpy`-style write of `k` bytes `[0..k-1]` at `addr` into flat memory. -/
def memWriteBytes (m : FlatMem) (addr : Nat) (bytes : Nat → Nat) : Nat → FlatMem
  | 0 => m
  | k + 1 => memWrite (memWriteBytes m addr bytes k) (addr + k) (bytes k)

/-- **Multi-Byte Element Write Commutation (`memcpy` Soundness for AoS ↔ SoA)**:
    Writing all `elemSize` bytes of element `(f, i)` (e.g., 4-byte `float` via C11 `memcpy`)
    preserves exact byte-level equivalence between AoS and SoA memories. -/
theorem aos_soa_multibyte_write_equiv
    {baseAos stride baseSoa fieldStride elemSize F N f i : Nat}
    {mAos mSoa : FlatMem} (bytes : Nat → Nat)
    (hAosFit : F * elemSize ≤ stride)
    (hSoaFit : N * elemSize ≤ fieldStride)
    (hf : f < F) (hi : i < N)
    (hrel : LayoutByteRel (aosAddr baseAos stride elemSize)
                          (soaAddr baseSoa fieldStride elemSize) F N elemSize mAos mSoa) :
    LayoutByteRel (aosAddr baseAos stride elemSize)
                  (soaAddr baseSoa fieldStride elemSize) F N elemSize
                  (memWriteBytes mAos (aosAddr baseAos stride elemSize f i) bytes elemSize)
                  (memWriteBytes mSoa (soaAddr baseSoa fieldStride elemSize f i) bytes elemSize) := by
  let LA := aosAddr baseAos stride elemSize
  let LS := soaAddr baseSoa fieldStride elemSize
  have hinjA : LayoutByteInjective LA F N elemSize := by
    intro f1 f2 i1 i2 b1 b2 hf1 hf2 _ _ hb1 hb2 heq
    have ⟨hiEq, hfEq, hbEq⟩ := aosAddr_byte_injective hAosFit hf1 hf2 hb1 hb2 heq
    exact ⟨hfEq, hiEq, hbEq⟩
  have hinjS : LayoutByteInjective LS F N elemSize := by
    intro f1 f2 i1 i2 b1 b2 _ _ hi1 hi2 hb1 hb2 heq
    exact soaAddr_byte_injective hSoaFit hi1 hi2 hb1 hb2 heq
  have hstep : ∀ k, k ≤ elemSize →
      LayoutByteRel LA LS F N elemSize
        (memWriteBytes mAos (LA f i) bytes k)
        (memWriteBytes mSoa (LS f i) bytes k) := by
    intro k hk
    induction k with
    | zero => exact hrel
    | succ k ih =>
        have hprev := ih (by omega)
        intro f' i' b' hf' hi' hb'
        simp only [memWriteBytes]
        by_cases hsame : f' = f ∧ i' = i ∧ b' = k
        · rcases hsame with ⟨rfl, rfl, rfl⟩
          rw [memRead_memWrite_same, memRead_memWrite_same]
        · have hneA : LA f' i' + b' ≠ LA f i + k := by
            intro heq
            exact hsame (hinjA f' f i' i b' k hf' hf hi' hi hb' (by omega) heq)
          have hneS : LS f' i' + b' ≠ LS f i + k := by
            intro heq
            exact hsame (hinjS f' f i' i b' k hf' hf hi' hi hb' (by omega) heq)
          rw [memRead_memWrite_ne _ _ _ _ hneA, memRead_memWrite_ne _ _ _ _ hneS]
          exact hprev f' i' b' hf' hi' hb'
  exact hstep elemSize (Nat.le_refl elemSize)

-- ============================================================================
-- SECTION 4: SIMD Tile Alignment & Vectorization Decomposition
-- ============================================================================

/-- Index visited by vector tile `t` and lane `lane` for SIMD width `K`. -/
def tileIndex (K t lane : Nat) : Nat := t * K + lane

/-- Index visited by scalar epilogue slot `e` after `N / K` full tiles of width `K`. -/
def epilogueIndex (N K e : Nat) : Nat := (N / K) * K + e

/-- Every vector tile base `t * K` is strictly aligned to SIMD width `K`. -/
theorem tile_base_aligned (t K : Nat) : (t * K) % K = 0 :=
  Nat.mul_mod_left t K

theorem tile_index_lt {N K t lane : Nat}
    (ht : t < N / K) (hlane : lane < K) :
    tileIndex K t lane < N := by
  unfold tileIndex
  have h1 : (t + 1) * K ≤ (N / K) * K := Nat.mul_le_mul_right K ht
  have h2 : (t + 1) * K = t * K + K := Nat.succ_mul t K
  have h3 : (N / K) * K ≤ N := by
    have hdm := Nat.div_add_mod N K
    have hmul : (N / K) * K = K * (N / K) := Nat.mul_comm (N / K) K
    omega
  omega

theorem epilogue_index_lt {N K e : Nat} (he : e < N % K) :
    epilogueIndex N K e < N := by
  unfold epilogueIndex
  have hdm := Nat.div_add_mod N K
  have hmul : (N / K) * K = K * (N / K) := Nat.mul_comm (N / K) K
  omega

theorem tile_index_injective {K t1 t2 l1 l2 : Nat}
    (hl1 : l1 < K) (hl2 : l2 < K)
    (heq : tileIndex K t1 l1 = tileIndex K t2 l2) :
    t1 = t2 ∧ l1 = l2 :=
  mul_add_unique hl1 hl2 heq

theorem tile_epilogue_disjoint {N K t lane e : Nat}
    (ht : t < N / K) (hlane : lane < K) :
    tileIndex K t lane ≠ epilogueIndex N K e := by
  unfold tileIndex epilogueIndex
  have h1 : (t + 1) * K ≤ (N / K) * K := Nat.mul_le_mul_right K ht
  have h2 : (t + 1) * K = t * K + K := Nat.succ_mul t K
  omega

/-- Exact count conservation: `(N / K)` tiles of width `K` + `N % K` epilogue elements = `N`. -/
theorem tile_decomp_count (N K : Nat) : (N / K) * K + (N % K) = N := by
  have hmul : (N / K) * K = K * (N / K) := Nat.mul_comm (N / K) K
  rw [hmul]
  exact Nat.div_add_mod N K

/-- **SIMD Tile Alignment & Vectorization Decomposition Bijection Theorem**:
    Partitioning `0..N` into `N / K` aligned tiles of width `K` (`tile_base % K = 0`)
    plus scalar epilogue `0..(N % K)` visits every `i < N` **exactly once**,
    with strict mutual exclusion between the tiled body and scalar epilogue. -/
theorem tile_decomp_bijection {N K i : Nat} (hK : 0 < K) (hi : i < N) :
    (i < (N / K) * K ∧
      (∃ t lane, t < N / K ∧ lane < K ∧ (t * K) % K = 0 ∧ i = tileIndex K t lane ∧
        ∀ t' l', l' < K → i = tileIndex K t' l' → t' = t ∧ l' = lane) ∧
      (∀ e, i ≠ epilogueIndex N K e)) ∨
    ((N / K) * K ≤ i ∧
      (∃ e, e < N % K ∧ i = epilogueIndex N K e ∧
        ∀ e', i = epilogueIndex N K e' → e' = e) ∧
      (∀ t lane, t < N / K → lane < K → i ≠ tileIndex K t lane)) := by
  by_cases hbody : i < (N / K) * K
  · left
    refine ⟨hbody, ?_, ?_⟩
    · refine ⟨i / K, i % K, ?_, Nat.mod_lt i hK, tile_base_aligned (i / K) K, ?_, ?_⟩
      · by_cases hlt : i / K < N / K
        · exact hlt
        · have hge : (N / K) * K ≤ (i / K) * K := Nat.mul_le_mul_right K (by omega)
          have hdm := Nat.div_add_mod i K
          have hmul : (i / K) * K = K * (i / K) := Nat.mul_comm (i / K) K
          omega
      · unfold tileIndex
        have hdm := Nat.div_add_mod i K
        have hmul : (i / K) * K = K * (i / K) := Nat.mul_comm (i / K) K
        omega
      · intro t' l' hl' heq
        have hself : i = tileIndex K (i / K) (i % K) := by
          unfold tileIndex
          have hdm := Nat.div_add_mod i K
          have hmul : (i / K) * K = K * (i / K) := Nat.mul_comm (i / K) K
          omega
        exact tile_index_injective hl' (Nat.mod_lt i hK) (heq.symm.trans hself)
    · intro e heq
      unfold epilogueIndex at heq
      omega
  · right
    have hge : (N / K) * K ≤ i := by omega
    refine ⟨hge, ?_, ?_⟩
    · refine ⟨i - (N / K) * K, ?_, ?_, ?_⟩
      · have hcnt := tile_decomp_count N K
        omega
      · unfold epilogueIndex
        omega
      · intro e' heq
        unfold epilogueIndex at heq
        omega
    · intro t lane ht hlane heq
      have hlt : tileIndex K t lane < (N / K) * K := by
        unfold tileIndex
        have h1 : (t + 1) * K ≤ (N / K) * K := Nat.mul_le_mul_right K ht
        have h2 : (t + 1) * K = t * K + K := Nat.succ_mul t K
        omega
      omega

/-- **SIMD Vector-Tile Address Alignment Preservation**:
    If `base` and `fieldStride` are multiples of `K * elemSize` (e.g., 32B for AVX2
    8×f32 or 16B/32B for NEON), then every vector tile `t` starts at an aligned byte address. -/
theorem simd_tile_addr_aligned {base fieldStride elemSize K f t : Nat}
    (hBase : base % (K * elemSize) = 0)
    (hStride : fieldStride % (K * elemSize) = 0) :
    soaAddr base fieldStride elemSize f (t * K) % (K * elemSize) = 0 := by
  unfold soaAddr soaOffset
  have h1 : (f * fieldStride) % (K * elemSize) = 0 := by
    rw [Nat.mul_mod, hStride, Nat.mul_zero, Nat.zero_mod]
  have h2 : (t * K * elemSize) % (K * elemSize) = 0 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_mod_left t (K * elemSize)
  rw [Nat.add_mod, h2, Nat.add_zero, Nat.mod_mod, Nat.add_mod, hBase, h1]
  simp

/-- Execute an elementwise step `step i` over `start .. start + len - 1`. -/
def execRange (step : Nat → FlatMem → FlatMem) (start : Nat) : Nat → FlatMem → FlatMem
  | 0, m => m
  | len + 1, m => step (start + len) (execRange step start len m)

/-- Execute `numTiles` vector tiles of width `K`, each applying `step` to lanes `0..K-1`. -/
def execTiles (step : Nat → FlatMem → FlatMem) (K : Nat) : Nat → FlatMem → FlatMem
  | 0, m => m
  | numTiles + 1, m =>
      execRange step (numTiles * K) K (execTiles step K numTiles m)

private theorem execRange_append (step : Nat → FlatMem → FlatMem) (start a b : Nat) (m : FlatMem) :
    execRange step (start + a) b (execRange step start a m) =
    execRange step start (a + b) m := by
  induction b with
  | zero => rfl
  | succ b ih =>
      show step ((start + a) + b) (execRange step (start + a) b (execRange step start a m)) =
           step (start + (a + b)) (execRange step start (a + b) m)
      rw [ih, Nat.add_assoc]

private theorem execTiles_eq_execRange (step : Nat → FlatMem → FlatMem) (K numTiles : Nat)
    (m : FlatMem) :
    execTiles step K numTiles m = execRange step 0 (numTiles * K) m := by
  induction numTiles with
  | zero => simp [execTiles, execRange]
  | succ t ih =>
      simp only [execTiles]
      rw [ih]
      have happ := execRange_append step 0 (t * K) K m
      simp only [Nat.zero_add] at happ
      rw [happ]
      have hmul : t * K + K = (t + 1) * K := (Nat.succ_mul t K).symm
      rw [hmul]

/-- **Vectorized Tile + Scalar Epilogue Functional Equivalence**:
    Executing `N / K` vector tiles of width `K` followed by the `N % K` scalar epilogue
    produces the **exact same `FlatMem`** as the scalar `0..N` loop. -/
theorem tiled_loop_equiv_scalar_loop (step : Nat → FlatMem → FlatMem) (N K : Nat) (m : FlatMem) :
    execRange step ((N / K) * K) (N % K) (execTiles step K (N / K) m) =
    execRange step 0 N m := by
  rw [execTiles_eq_execRange]
  have happ := execRange_append step 0 ((N / K) * K) (N % K) m
  simp only [Nat.zero_add] at happ
  rw [happ, tile_decomp_count N K]

-- ============================================================================
-- SECTION 5: Number-Theoretic Set-Associative Cache-Conflict-Free Stride Theory
-- ============================================================================

/-- Cache set index of byte address `addr` in a cache with line size `L` and `S` sets. -/
def cacheSet (L S addr : Nat) : Nat :=
  (addr / L) % S

theorem add_mul_div_left_exact {base k L : Nat} (hL : 0 < L) :
    (base + k * L) / L = base / L + k := by
  have hcomm : k * L = L * k := Nat.mul_comm k L
  rw [hcomm, Nat.add_mul_div_left base k hL]

theorem cacheSet_add_lines {base k L S : Nat} (hL : 0 < L) :
    cacheSet L S (base + k * L) = (base / L + k) % S := by
  unfold cacheSet
  rw [add_mul_div_left_exact hL]

/-- **Power-of-Two Total-Collision Obstruction**:
    If `stride = m * (S * L)` (e.g., `float x[4096]` = 16384B on a 128-set 128B or
    64-set 64B cache), then EVERY parallel stream `base + f * stride` maps to the
    **EXACT SAME cache set** as `base`. -/
theorem pow2_stride_total_collision {base f m S L : Nat} (hL : 0 < L) :
    cacheSet L S (base + f * (m * (S * L))) = cacheSet L S base := by
  have hre : base + f * (m * (S * L)) = base + (f * m * S) * L := by
    have h1 : f * (m * (S * L)) = (f * m) * (S * L) := (Nat.mul_assoc f m (S * L)).symm
    have h2 : (f * m) * (S * L) = (f * m * S) * L := (Nat.mul_assoc (f * m) S L).symm
    rw [h1, h2]
  rw [hre, cacheSet_add_lines hL]
  unfold cacheSet
  rw [Nat.add_mod, Nat.mul_mod_left (f * m) S, Nat.add_zero, Nat.mod_mod]

/-- Corollary: Under power-of-two `m * S * L` strides, any two streams `f1, f2` collide. -/
theorem pow2_stride_all_streams_collide {base f1 f2 m S L : Nat} (hL : 0 < L) :
    cacheSet L S (base + f1 * (m * (S * L))) =
    cacheSet L S (base + f2 * (m * (S * L))) := by
  rw [pow2_stride_total_collision hL, pow2_stride_total_collision hL]

/-- Corollary: Collision persists at EVERY element index `i` across all parallel arrays. -/
theorem pow2_stride_element_collision {base f1 f2 m S L elemSize i : Nat} (hL : 0 < L) :
    cacheSet L S (soaAddr base (m * (S * L)) elemSize f1 i) =
    cacheSet L S (soaAddr base (m * (S * L)) elemSize f2 i) := by
  unfold soaAddr soaOffset
  have h1 : base + f1 * (m * (S * L)) + i * elemSize =
            (base + i * elemSize) + f1 * (m * (S * L)) := by omega
  have h2 : base + f2 * (m * (S * L)) + i * elemSize =
            (base + i * elemSize) + f2 * (m * (S * L)) := by omega
  rw [h1, h2]
  exact pow2_stride_all_streams_collide hL

/-- Helper: if `2 ∣ x * q` and `q` is odd, then `2 ∣ x`. -/
private theorem two_dvd_left_of_odd_right {x q : Nat}
    (hq : q % 2 = 1) (hdvd : 2 ∣ x * q) : 2 ∣ x := by
  have hmod : (x * q) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmul : (x % 2) * (q % 2) % 2 = 0 := by
    rw [← Nat.mul_mod]
    exact hmod
  rw [hq, Nat.mul_one] at hmul
  have hx : x % 2 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero hx

/-- Every divisor of `2 ^ s` is either `1` or even (`2 ∣ d`). -/
theorem dvd_pow2_eq_one_or_even (s : Nat) :
    ∀ d, d ∣ 2 ^ s → d = 1 ∨ 2 ∣ d := by
  induction s with
  | zero =>
      intro d hd
      left
      exact Nat.eq_one_of_dvd_one hd
  | succ s ih =>
      intro d hd
      by_cases hpar : d % 2 = 0
      · right
        exact Nat.dvd_of_mod_eq_zero hpar
      · have hdodd : d % 2 = 1 := by omega
        rcases hd with ⟨m, hm⟩
        have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
        rw [hpow] at hm
        have h2dm : 2 ∣ m * d := by
          refine ⟨2 ^ s, ?_⟩
          have hcomm1 : m * d = d * m := Nat.mul_comm m d
          have hcomm2 : 2 * 2 ^ s = 2 ^ s * 2 := Nat.mul_comm 2 (2 ^ s)
          omega
        have h2m : 2 ∣ m := two_dvd_left_of_odd_right hdodd h2dm
        rcases h2m with ⟨m', hm'⟩
        have hd_prev : d ∣ 2 ^ s := by
          refine ⟨m', ?_⟩
          rw [hm'] at hm
          have hassoc : d * (2 * m') = (d * m') * 2 := by
            have h1 : 2 * m' = m' * 2 := Nat.mul_comm 2 m'
            rw [h1, Nat.mul_assoc]
          rw [hassoc] at hm
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) hm
        exact ih d hd_prev

/-- **Explicit Coprimality Theorem (`odd_coprime_pow2`)**:
    Every odd natural number `q` is coprime to every power of two `2 ^ s`. -/
theorem odd_coprime_pow2 (q s : Nat) (hq : q % 2 = 1) :
    Nat.gcd q (2 ^ s) = 1 := by
  have hd_pow : Nat.gcd q (2 ^ s) ∣ 2 ^ s := Nat.gcd_dvd_right q (2 ^ s)
  have hd_q : Nat.gcd q (2 ^ s) ∣ q := Nat.gcd_dvd_left q (2 ^ s)
  rcases dvd_pow2_eq_one_or_even s (Nat.gcd q (2 ^ s)) hd_pow with h1 | h2
  · exact h1
  · have h2q : 2 ∣ q := Nat.dvd_trans h2 hd_q
    have hq0 : q % 2 = 0 := Nat.mod_eq_zero_of_dvd h2q
    omega

/-- **Divisibility Cancellation for Odd Multipliers Modulo `2 ^ s`**:
    If `q` is odd and `2 ^ s ∣ x * q`, then `2 ^ s ∣ x`. -/
theorem odd_dvd_pow2_mul (s q : Nat) (hq : q % 2 = 1) :
    ∀ x, 2 ^ s ∣ x * q → 2 ^ s ∣ x := by
  induction s with
  | zero =>
      intro x _
      exact Nat.one_dvd x
  | succ s ih =>
      intro x hdvd
      have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
      rw [hpow] at hdvd
      rcases hdvd with ⟨k, hk⟩
      have h2xq : 2 ∣ x * q := by
        refine ⟨2 ^ s * k, ?_⟩
        have h1 : 2 ^ s * 2 * k = 2 * (2 ^ s * k) := by
          have hc : 2 ^ s * 2 = 2 * 2 ^ s := Nat.mul_comm (2 ^ s) 2
          rw [hc, Nat.mul_assoc]
        omega
      have h2x : 2 ∣ x := two_dvd_left_of_odd_right hq h2xq
      rcases h2x with ⟨x', hx'⟩
      have hprev : 2 ^ s ∣ x' * q := by
        refine ⟨k, ?_⟩
        rw [hx'] at hk
        have hl : 2 * x' * q = 2 * (x' * q) := Nat.mul_assoc 2 x' q
        have hr : 2 ^ s * 2 * k = 2 * (2 ^ s * k) := by
          have hc : 2 ^ s * 2 = 2 * 2 ^ s := Nat.mul_comm (2 ^ s) 2
          rw [hc, Nat.mul_assoc]
        have heq : 2 * (x' * q) = 2 * (2 ^ s * k) := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) heq
      rcases ih x' hprev with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hpow, hx', hm]
      have h1 : 2 * (2 ^ s * m) = (2 * 2 ^ s) * m := (Nat.mul_assoc 2 (2 ^ s) m).symm
      have h2 : 2 * 2 ^ s = 2 ^ s * 2 := Nat.mul_comm 2 (2 ^ s)
      rw [h1, h2]

/-- Modular subtraction lemma: if `(c + a) % m = (c + b) % m` and `a ≤ b`, then `m ∣ b - a`. -/
private theorem dvd_sub_of_add_mod_eq {c a b m : Nat}
    (hle : a ≤ b) (hmod : (c + a) % m = (c + b) % m) :
    m ∣ b - a := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.mod_zero] at hmod
    have heq : b - a = 0 := by omega
    rw [heq]
    exact Nat.dvd_zero 0
  · have hca := Nat.div_add_mod (c + a) m
    have hcb := Nat.div_add_mod (c + b) m
    have hdivLe : (c + a) / m ≤ (c + b) / m := Nat.div_le_div_right (by omega)
    refine ⟨(c + b) / m - (c + a) / m, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega

/-- **Coprime / Odd-Cache-Line Conflict-Free Theorem (`odd_cacheline_stride_injective`)**:
    If `stride = q * L` with `q` odd (`q % 2 = 1`, hence `gcd(q, 2^s) = 1`),
    then all streams `f < 2^s` map to **strictly distinct cache sets** in any
    `2^s`-set cache — ZERO set-associative conflict misses! -/
theorem odd_cacheline_stride_injective {base L q s f1 f2 : Nat}
    (hL : 0 < L) (hq : q % 2 = 1)
    (hf1 : f1 < 2 ^ s) (hf2 : f2 < 2 ^ s)
    (hset : cacheSet L (2 ^ s) (base + f1 * (q * L)) =
            cacheSet L (2 ^ s) (base + f2 * (q * L))) :
    f1 = f2 := by
  have h1 : base + f1 * (q * L) = base + (f1 * q) * L := by
    rw [Nat.mul_assoc]
  have h2 : base + f2 * (q * L) = base + (f2 * q) * L := by
    rw [Nat.mul_assoc]
  rw [h1, h2, cacheSet_add_lines hL, cacheSet_add_lines hL] at hset
  by_cases hle : f1 ≤ f2
  · have hmulLe : f1 * q ≤ f2 * q := Nat.mul_le_mul_right q hle
    have hdvd : 2 ^ s ∣ f2 * q - f1 * q := dvd_sub_of_add_mod_eq hmulLe hset
    rw [← Nat.sub_mul] at hdvd
    have hsub : 2 ^ s ∣ f2 - f1 := odd_dvd_pow2_mul s q hq (f2 - f1) hdvd
    rcases hsub with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
        have hge : 2 ^ s ≤ 2 ^ s * (k' + 1) := by
          have : 2 ^ s * 1 ≤ 2 ^ s * (k' + 1) := Nat.mul_le_mul_left (2 ^ s) (by omega)
          omega
        omega
  · have hle2 : f2 ≤ f1 := by omega
    have hmulLe : f2 * q ≤ f1 * q := Nat.mul_le_mul_right q hle2
    have hdvd : 2 ^ s ∣ f1 * q - f2 * q := dvd_sub_of_add_mod_eq hmulLe hset.symm
    rw [← Nat.sub_mul] at hdvd
    have hsub : 2 ^ s ∣ f1 - f2 := odd_dvd_pow2_mul s q hq (f1 - f2) hdvd
    rcases hsub with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
        have hge : 2 ^ s ≤ 2 ^ s * (k' + 1) := by
          have : 2 ^ s * 1 ≤ 2 ^ s * (k' + 1) := Nat.mul_le_mul_left (2 ^ s) (by omega)
          omega
        omega

/-- **Simultaneous Element-Level Conflict-Freedom**:
    At EVERY loop index `i`, all streams `f < 2^s` simultaneously hit strictly distinct
    cache sets under an odd-cache-line stride `q * L`. -/
theorem odd_cacheline_stride_element_injective {base L q s elemSize i f1 f2 : Nat}
    (hL : 0 < L) (hq : q % 2 = 1)
    (hf1 : f1 < 2 ^ s) (hf2 : f2 < 2 ^ s)
    (hset : cacheSet L (2 ^ s) (soaAddr base (q * L) elemSize f1 i) =
            cacheSet L (2 ^ s) (soaAddr base (q * L) elemSize f2 i)) :
    f1 = f2 := by
  unfold soaAddr soaOffset at hset
  have h1 : base + f1 * (q * L) + i * elemSize = (base + i * elemSize) + f1 * (q * L) := by
    omega
  have h2 : base + f2 * (q * L) + i * elemSize = (base + i * elemSize) + f2 * (q * L) := by
    omega
  rw [h1, h2] at hset
  exact odd_cacheline_stride_injective hL hq hf1 hf2 hset

/-- Constructive Hensel-lifted modular inverse of odd `q` modulo `2 ^ s`. -/
def oddInvPow2 (q : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | s + 1 =>
      let x := oddInvPow2 q s
      if ((q * x) / 2 ^ s) % 2 = 0 then x else x + 2 ^ s

/-- `oddInvPow2 q s` is already canonically reduced (`< 2 ^ s`) for all `s ≥ 1`. -/
theorem oddInvPow2_lt (q s : Nat) (hs : 1 ≤ s) :
    oddInvPow2 q s < 2 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
      cases s with
      | zero =>
          simp [oddInvPow2]
      | succ s' =>
          have hprev : oddInvPow2 q (s' + 1) < 2 ^ (s' + 1) := ih (by omega)
          have hpow : 2 ^ (s' + 2) = 2 ^ (s' + 1) * 2 := Nat.pow_succ 2 (s' + 1)
          simp only [oddInvPow2]
          by_cases hk : (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1)) % 2 = 0
          · simp only [hk, ↓reduceIte]
            omega
          · simp only [hk, ↓reduceIte]
            omega

theorem oddInvPow2_spec (q s : Nat) (hq : q % 2 = 1) :
    (q * oddInvPow2 q s) % 2 ^ s = 1 % 2 ^ s := by
  induction s with
  | zero => simp [oddInvPow2, Nat.mod_one]
  | succ s ih =>
      cases s with
      | zero =>
          simp [oddInvPow2, hq]
      | succ s' =>
          simp only [oddInvPow2]
          have hpowSucc : 2 ^ (s' + 2) = 2 ^ (s' + 1) * 2 := Nat.pow_succ 2 (s' + 1)
          have hgt1 : 1 < 2 ^ (s' + 1) := by
            have hp : 0 < 2 ^ s' := Nat.two_pow_pos s'
            have hs : 2 ^ (s' + 1) = 2 ^ s' * 2 := Nat.pow_succ 2 s'
            omega
          have hmod1 : 1 % 2 ^ (s' + 1) = 1 := Nat.mod_eq_of_lt hgt1
          rw [hmod1] at ih
          have hgt1' : 1 < 2 ^ (s' + 2) := by omega
          rw [Nat.mod_eq_of_lt hgt1']
          have hdm : q * oddInvPow2 q (s' + 1) =
              2 ^ (s' + 1) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1)) + 1 := by
            have h := Nat.div_add_mod (q * oddInvPow2 q (s' + 1)) (2 ^ (s' + 1))
            omega
          by_cases hk : (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1)) % 2 = 0
          · simp only [hk, ↓reduceIte]
            have hke : q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) =
                2 * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) / 2) := by omega
            have hmul : q * oddInvPow2 q (s' + 1) =
                (2 ^ (s' + 1) * 2) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) / 2) + 1 := by
              calc q * oddInvPow2 q (s' + 1)
                  = 2 ^ (s' + 1) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1)) + 1 := hdm
                _ = 2 ^ (s' + 1) * (2 * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) / 2)) + 1 :=
                      congrArg (fun t => 2 ^ (s' + 1) * t + 1) hke
                _ = (2 ^ (s' + 1) * 2) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) / 2) + 1 := by
                      rw [Nat.mul_assoc]
            rw [hpowSucc, hmul]
            rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
            exact Nat.mod_eq_of_lt (by omega)
          · simp only [hk, ↓reduceIte]
            have hsum : q * (oddInvPow2 q (s' + 1) + 2 ^ (s' + 1)) =
                2 ^ (s' + 1) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) + q) + 1 := by
              calc q * (oddInvPow2 q (s' + 1) + 2 ^ (s' + 1))
                  = q * oddInvPow2 q (s' + 1) + q * 2 ^ (s' + 1) := Nat.mul_add _ _ _
                _ = (2 ^ (s' + 1) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1)) + 1) +
                    q * 2 ^ (s' + 1) := congrArg (fun t => t + q * 2 ^ (s' + 1)) hdm
                _ = (2 ^ (s' + 1) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1)) + 1) +
                    2 ^ (s' + 1) * q := by rw [Nat.mul_comm q (2 ^ (s' + 1))]
                _ = (2 ^ (s' + 1) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1)) +
                    2 ^ (s' + 1) * q) + 1 := by omega
                _ = 2 ^ (s' + 1) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) + q) + 1 := by
                      rw [← Nat.mul_add]
            have h2kq : q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) + q =
                2 * ((q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) + q) / 2) := by omega
            have hmul : q * (oddInvPow2 q (s' + 1) + 2 ^ (s' + 1)) =
                (2 ^ (s' + 1) * 2) * ((q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) + q) / 2) + 1 := by
              calc q * (oddInvPow2 q (s' + 1) + 2 ^ (s' + 1))
                  = 2 ^ (s' + 1) * (q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) + q) + 1 := hsum
                _ = 2 ^ (s' + 1) * (2 * ((q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) + q) / 2)) + 1 :=
                      congrArg (fun t => 2 ^ (s' + 1) * t + 1) h2kq
                _ = (2 ^ (s' + 1) * 2) * ((q * oddInvPow2 q (s' + 1) / 2 ^ (s' + 1) + q) / 2) + 1 := by
                      rw [Nat.mul_assoc]
            rw [hpowSucc, hmul]
            rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
            exact Nat.mod_eq_of_lt (by omega)

/-- **Uniform Cache-Set Surjectivity (Optimal 100% Set Utilization)**:
    For every target cache set `target < 2^s`, there exists a stream index `f < 2^s`
    mapping to `target` under odd-line stride `q * L`. -/
theorem odd_cacheline_stride_surjective {base L q s target : Nat}
    (hL : 0 < L) (hq : q % 2 = 1) (ht : target < 2 ^ s) :
    ∃ f, f < 2 ^ s ∧ cacheSet L (2 ^ s) (base + f * (q * L)) = target := by
  let S := 2 ^ s
  have hS : 0 < S := Nat.two_pow_pos s
  let b := base / L % S
  let delta := (target + S - b) % S
  let inv := oddInvPow2 q s
  let f := (delta * inv) % S
  refine ⟨f, Nat.mod_lt _ hS, ?_⟩
  have hre : base + f * (q * L) = base + (f * q) * L := by rw [Nat.mul_assoc]
  rw [hre, cacheSet_add_lines hL]
  have hfq : (f * q) % S = delta % S := by
    have h1 : (f * q) % S = ((delta * inv) * q) % S := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1, Nat.mul_assoc]
    have hcomm : inv * q = q * inv := Nat.mul_comm inv q
    rw [hcomm, Nat.mul_mod, oddInvPow2_spec q s hq, ← Nat.mul_mod, Nat.mul_one]
  rw [Nat.add_mod, hfq]
  have hdelta_mod : delta % S = (target + S - b) % S := Nat.mod_mod _ S
  rw [hdelta_mod]
  have hb_lt : b < S := Nat.mod_lt (base / L) hS
  have hsimp : b + (target + S - b) = target + S := by omega
  calc (base / L % S + (target + S - b) % S) % S
      = (b % S + (target + S - b) % S) % S := by rw [Nat.mod_mod]
    _ = (b + (target + S - b)) % S := (Nat.add_mod b (target + S - b) S).symm
    _ = (target + S) % S := by rw [hsimp]
    _ = target % S := Nat.add_mod_right target S
    _ = target := Nat.mod_eq_of_lt ht

/-- **Cross-Architecture Bonus Theorem (128B Odd Stride on 64B-Line Caches)**:
    If `stride = (2 * q) * L` with `q` odd (e.g., `16512 = 129 * 128 = (2 * 129) * 64`),
    then up to `2 ^ s` streams still map to strictly distinct sets in a `2 ^ (s + 1)`-set
    cache (zero conflicts for up to half the cache sets — e.g. 32 streams on a 64-set L1D). -/
theorem even_two_odd_stride_half_sets_injective {base L q s f1 f2 : Nat}
    (hL : 0 < L) (hq : q % 2 = 1)
    (hf1 : f1 < 2 ^ s) (hf2 : f2 < 2 ^ s)
    (hset : cacheSet L (2 ^ (s + 1)) (base + f1 * ((2 * q) * L)) =
            cacheSet L (2 ^ (s + 1)) (base + f2 * ((2 * q) * L))) :
    f1 = f2 := by
  have h1 : base + f1 * ((2 * q) * L) = base + (2 * (f1 * q)) * L := by
    have ha : f1 * ((2 * q) * L) = (f1 * (2 * q)) * L := (Nat.mul_assoc f1 (2 * q) L).symm
    have hb : f1 * (2 * q) = 2 * (f1 * q) := by
      have hc : f1 * 2 = 2 * f1 := Nat.mul_comm f1 2
      rw [← Nat.mul_assoc, hc, Nat.mul_assoc]
    rw [ha, hb]
  have h2 : base + f2 * ((2 * q) * L) = base + (2 * (f2 * q)) * L := by
    have ha : f2 * ((2 * q) * L) = (f2 * (2 * q)) * L := (Nat.mul_assoc f2 (2 * q) L).symm
    have hb : f2 * (2 * q) = 2 * (f2 * q) := by
      have hc : f2 * 2 = 2 * f2 := Nat.mul_comm f2 2
      rw [← Nat.mul_assoc, hc, Nat.mul_assoc]
    rw [ha, hb]
  rw [h1, h2, cacheSet_add_lines hL, cacheSet_add_lines hL] at hset
  have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
  by_cases hle : f1 ≤ f2
  · have hmulLe : 2 * (f1 * q) ≤ 2 * (f2 * q) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q hle)
    have hdvd : 2 ^ (s + 1) ∣ 2 * (f2 * q) - 2 * (f1 * q) :=
      dvd_sub_of_add_mod_eq hmulLe hset
    rw [hpow] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hdiv2 : 2 ^ s ∣ (f2 - f1) * q := by
      refine ⟨k, ?_⟩
      have hl : 2 * (f2 * q) - 2 * (f1 * q) = 2 * ((f2 - f1) * q) := by
        rw [← Nat.mul_sub_left_distrib, Nat.sub_mul]
      have hr : 2 ^ s * 2 * k = 2 * (2 ^ s * k) := by
        have hc : 2 ^ s * 2 = 2 * 2 ^ s := Nat.mul_comm (2 ^ s) 2
        rw [hc, Nat.mul_assoc]
      have heq : 2 * ((f2 - f1) * q) = 2 * (2 ^ s * k) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) heq
    have hsub : 2 ^ s ∣ f2 - f1 := odd_dvd_pow2_mul s q hq (f2 - f1) hdiv2
    rcases hsub with ⟨m, hm⟩
    cases m with
    | zero => omega
    | succ m' =>
        have hge : 2 ^ s ≤ 2 ^ s * (m' + 1) := by
          have : 2 ^ s * 1 ≤ 2 ^ s * (m' + 1) := Nat.mul_le_mul_left (2 ^ s) (by omega)
          omega
        omega
  · have hle2 : f2 ≤ f1 := by omega
    have hmulLe : 2 * (f2 * q) ≤ 2 * (f1 * q) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q hle2)
    have hdvd : 2 ^ (s + 1) ∣ 2 * (f1 * q) - 2 * (f2 * q) :=
      dvd_sub_of_add_mod_eq hmulLe hset.symm
    rw [hpow] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hdiv2 : 2 ^ s ∣ (f1 - f2) * q := by
      refine ⟨k, ?_⟩
      have hl : 2 * (f1 * q) - 2 * (f2 * q) = 2 * ((f1 - f2) * q) := by
        rw [← Nat.mul_sub_left_distrib, Nat.sub_mul]
      have hr : 2 ^ s * 2 * k = 2 * (2 ^ s * k) := by
        have hc : 2 ^ s * 2 = 2 * 2 ^ s := Nat.mul_comm (2 ^ s) 2
        rw [hc, Nat.mul_assoc]
      have heq : 2 * ((f1 - f2) * q) = 2 * (2 ^ s * k) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) heq
    have hsub : 2 ^ s ∣ f1 - f2 := odd_dvd_pow2_mul s q hq (f1 - f2) hdiv2
    rcases hsub with ⟨m, hm⟩
    cases m with
    | zero => omega
    | succ m' =>
        have hge : 2 ^ s ≤ 2 ^ s * (m' + 1) := by
          have : 2 ^ s * 1 ≤ 2 ^ s * (m' + 1) := Nat.mul_le_mul_left (2 ^ s) (by omega)
          omega
        omega

-- ============================================================================
-- SECTION 6: Minimal Conflict-Free Padding Formula & End-to-End Soundness
-- ============================================================================

/-- Minimal odd-cache-line stride in bytes for a field of `rawBytes` on cache-line size `L`. -/
def conflictFreeStride (rawBytes L : Nat) : Nat :=
  let lines := (rawBytes + L - 1) / L
  (if lines % 2 = 0 then lines + 1 else lines) * L

theorem conflictFreeStride_ge (rawBytes L : Nat) (hL : 0 < L) :
    rawBytes ≤ conflictFreeStride rawBytes L := by
  unfold conflictFreeStride
  dsimp only
  have hceil : rawBytes ≤ (rawBytes + L - 1) / L * L := by
    have hdm := Nat.div_add_mod (rawBytes + L - 1) L
    have hmod : (rawBytes + L - 1) % L < L := Nat.mod_lt _ hL
    have hcomm : (rawBytes + L - 1) / L * L = L * ((rawBytes + L - 1) / L) := Nat.mul_comm _ L
    omega
  by_cases heven : ((rawBytes + L - 1) / L) % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hle : (rawBytes + L - 1) / L * L ≤ ((rawBytes + L - 1) / L + 1) * L :=
      Nat.mul_le_mul_right L (by omega)
    omega
  · simp only [heven, ↓reduceIte]
    exact hceil

theorem conflictFreeStride_aligned (rawBytes L : Nat) :
    conflictFreeStride rawBytes L % L = 0 := by
  unfold conflictFreeStride
  exact Nat.mul_mod_left _ L

/-- **Minimal Conflict-Free Padding Odd-Lines Theorem**:
    The cache-line count `conflictFreeStride rawBytes L / L` is ALWAYS odd. -/
theorem conflict_free_stride_is_odd_lines (rawBytes L : Nat) (hL : 0 < L) :
    (conflictFreeStride rawBytes L / L) % 2 = 1 := by
  unfold conflictFreeStride
  dsimp only
  rw [Nat.mul_div_cancel _ hL]
  by_cases heven : ((rawBytes + L - 1) / L) % 2 = 0
  · simp only [heven, ↓reduceIte]
    omega
  · simp only [heven, ↓reduceIte]
    omega

/-- **Strict `< 2 * L` Padding Overhead Bound**:
    Conflict-free padding adds strictly fewer than 2 cache lines (`< 2 * L` bytes) per field. -/
theorem conflictFreeStride_overhead_lt (rawBytes L : Nat) (hL : 0 < L) :
    conflictFreeStride rawBytes L < rawBytes + 2 * L := by
  unfold conflictFreeStride
  dsimp only
  have hdm := Nat.div_add_mod (rawBytes + L - 1) L
  have hcomm : (rawBytes + L - 1) / L * L = L * ((rawBytes + L - 1) / L) := Nat.mul_comm _ L
  have hle : (rawBytes + L - 1) / L * L ≤ rawBytes + L - 1 := by omega
  by_cases heven : ((rawBytes + L - 1) / L) % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hexp : ((rawBytes + L - 1) / L + 1) * L = (rawBytes + L - 1) / L * L + L :=
      Nat.succ_mul _ L
    omega
  · simp only [heven, ↓reduceIte]
    omega

/-- **Optimality / Minimality**:
    `conflictFreeStride rawBytes L` is the unique minimum `L`-aligned stride `≥ rawBytes`
    with an odd cache-line count. -/
theorem conflictFreeStride_minimal {rawBytes L stride : Nat} (hL : 0 < L)
    (hge : rawBytes ≤ stride)
    (halign : stride % L = 0)
    (hodd : (stride / L) % 2 = 1) :
    conflictFreeStride rawBytes L ≤ stride := by
  unfold conflictFreeStride
  dsimp only
  have hsq : stride = (stride / L) * L := by
    have hdm := Nat.div_add_mod stride L
    have hcomm : (stride / L) * L = L * (stride / L) := Nat.mul_comm _ L
    omega
  have hlines_le_q : (rawBytes + L - 1) / L ≤ stride / L := by
    have hdm := Nat.div_add_mod (rawBytes + L - 1) L
    have hcomm : (rawBytes + L - 1) / L * L = L * ((rawBytes + L - 1) / L) := Nat.mul_comm _ L
    by_cases hgt : stride / L < (rawBytes + L - 1) / L
    · have h1 : (stride / L + 1) * L ≤ (rawBytes + L - 1) / L * L := Nat.mul_le_mul_right L hgt
      have h2 : (stride / L + 1) * L = (stride / L) * L + L := Nat.succ_mul _ L
      omega
    · omega
  rw [hsq]
  by_cases heven : ((rawBytes + L - 1) / L) % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hlt : (rawBytes + L - 1) / L < stride / L := by omega
    exact Nat.mul_le_mul_right L hlt
  · simp only [heven, ↓reduceIte]
    exact Nat.mul_le_mul_right L hlines_le_q

/-- **SIMD Alignment Inheritance**:
    Whenever SIMD vector byte width `A` divides cache-line size `L` (e.g., `16 ∣ 64`,
    `32 ∣ 64`, `32 ∣ 128`, `64 ∣ 128`), `conflictFreeStride rawBytes L` is automatically
    `A`-byte aligned. -/
theorem conflictFreeStride_simd_aligned {rawBytes L A : Nat} (hdvd : A ∣ L) :
    conflictFreeStride rawBytes L % A = 0 := by
  rcases hdvd with ⟨m, rfl⟩
  unfold conflictFreeStride
  dsimp only
  let q := if (rawBytes + A * m - 1) / (A * m) % 2 = 0
           then (rawBytes + A * m - 1) / (A * m) + 1
           else (rawBytes + A * m - 1) / (A * m)
  change (q * (A * m)) % A = 0
  have hre : q * (A * m) = (q * m) * A := by
    have h1 : A * m = m * A := Nat.mul_comm A m
    rw [h1, Nat.mul_assoc]
  rw [hre]
  exact Nat.mul_mod_left (q * m) A

/-- **Brique 8 End-to-End Compilation Soundness Master Theorem**:
    Compiling an AoS tensor (`F ≤ 2^s` fields, `N` elements of size `elemSize > 0`)
    to conflict-free SoA with `stride := conflictFreeStride (N * elemSize) L`
    simultaneously guarantees:
    1. Strict byte-level field disjointness (`restrict` soundness);
    2. Exact AoS ↔ SoA observational equivalence over all valid operation sequences;
    3. Zero set-associative cache conflicts across all `F` streams at every element `i`;
    4. Overhead strictly `< 2 * L` bytes per field (and provably minimal);
    5. Exact SIMD alignment for every vector tile `t` whenever `(K * elemSize) ∣ L`. -/
theorem brique8_end_to_end_soundness
    {baseAos aosStride baseSoa elemSize F N L s K : Nat}
    {mAos mSoa : FlatMem} (ops : List FieldOp)
    (he : 0 < elemSize) (hL : 0 < L)
    (hAosFit : F * elemSize ≤ aosStride)
    (hFsets : F ≤ 2 ^ s)
    (hBaseAlign : baseSoa % (K * elemSize) = 0)
    (hSimdDvd : K * elemSize ∣ L)
    (hinit : LayoutRel (aosAddr baseAos aosStride elemSize)
                       (soaAddr baseSoa (conflictFreeStride (N * elemSize) L) elemSize)
                       F N mAos mSoa)
    (hvals : ∀ op ∈ ops, op.valid F N) :
    let stride := conflictFreeStride (N * elemSize) L
    -- (1) Field byte disjointness
    (∀ f1 f2 i1 i2 b1 b2, i1 < N → i2 < N → b1 < elemSize → b2 < elemSize → f1 ≠ f2 →
      soaAddr baseSoa stride elemSize f1 i1 + b1 ≠
      soaAddr baseSoa stride elemSize f2 i2 + b2) ∧
    -- (2) AoS ↔ SoA observational equivalence across arbitrary traces
    LayoutRel (aosAddr baseAos aosStride elemSize)
              (soaAddr baseSoa stride elemSize) F N
              (execOps (aosAddr baseAos aosStride elemSize) mAos ops)
              (execOps (soaAddr baseSoa stride elemSize) mSoa ops) ∧
    -- (3) Zero set-associative cache conflicts at every element index i
    (∀ i f1 f2, f1 < F → f2 < F →
      cacheSet L (2 ^ s) (soaAddr baseSoa stride elemSize f1 i) =
      cacheSet L (2 ^ s) (soaAddr baseSoa stride elemSize f2 i) → f1 = f2) ∧
    -- (4) Strict < 2*L padding overhead
    (stride < N * elemSize + 2 * L) ∧
    -- (5) Every vector tile base is (K * elemSize)-aligned
    (∀ f t, soaAddr baseSoa stride elemSize f (t * K) % (K * elemSize) = 0) := by
  intro stride
  have hge : N * elemSize ≤ stride := conflictFreeStride_ge (N * elemSize) L hL
  have hodd : (stride / L) % 2 = 1 := conflict_free_stride_is_odd_lines (N * elemSize) L hL
  have hmul : stride = (stride / L) * L := by
    have halign : stride % L = 0 := conflictFreeStride_aligned (N * elemSize) L
    have hdm := Nat.div_add_mod stride L
    have hcomm : (stride / L) * L = L * (stride / L) := Nat.mul_comm (stride / L) L
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f1 f2 i1 i2 b1 b2 hi1 hi2 hb1 hb2 hne
    exact soa_fields_disjoint hge hi1 hi2 hb1 hb2 hne
  · exact aos_soa_read_write_equiv ops he hAosFit hge hinit hvals
  · intro i f1 f2 hf1 hf2 hset
    rw [hmul] at hset
    exact odd_cacheline_stride_element_injective hL hodd (by omega) (by omega) hset
  · exact conflictFreeStride_overhead_lt (N * elemSize) L hL
  · intro f t
    have hStrideAlign : stride % (K * elemSize) = 0 :=
      conflictFreeStride_simd_aligned hSimdDvd
    exact simd_tile_addr_aligned hBaseAlign hStrideAlign

-- ============================================================================
-- SECTION 7: Concrete Hardware Witnesses (`by decide`) & `#print axioms` Audit
-- ============================================================================

/-- Apple Silicon / 128B cache-line witness: 4096 floats (16384B) → 16512B (129 lines). -/
theorem witness_cf_stride_4096_128B :
    conflictFreeStride (4096 * 4) 128 = 16512 := by decide

/-- x86-64 / Neoverse 64B cache-line witness: 4096 floats (16384B) → 16448B (257 lines). -/
theorem witness_cf_stride_4096_64B :
    conflictFreeStride (4096 * 4) 64 = 16448 := by decide

/-- Power-of-two total-collision witness: 6 streams at stride 16384B all hit set 0 (128B, 128 sets). -/
theorem witness_pow2_collision_6_streams :
    (List.range 6).map (fun f => cacheSet 128 128 (f * 16384)) = [0, 0, 0, 0, 0, 0] := by decide

/-- Conflict-free 128B witness: 6 streams at stride 16512B hit 6 distinct sets `[0, 1, 2, 3, 4, 5]`. -/
theorem witness_cf_distinct_6_streams_128B :
    (List.range 6).map (fun f => cacheSet 128 128 (f * 16512)) = [0, 1, 2, 3, 4, 5] := by decide

/-- Cross-arch 64B witness: stride 16512B hits 6 distinct sets `[0, 2, 4, 6, 8, 10]` on 64-set L1D. -/
theorem witness_cf_distinct_6_streams_64B_from_128B :
    (List.range 6).map (fun f => cacheSet 64 64 (f * 16512)) = [0, 2, 4, 6, 8, 10] := by decide

/-- Non-multiple-of-8 tile decomposition witness (`N = 1023, K = 8`). -/
theorem witness_tile_decomp_1023_8 :
    (1023 / 8) * 8 + (1023 % 8) = 1023 ∧ 1023 / 8 = 127 ∧ 1023 % 8 = 7 := by decide

end ZcvidAlgebraicLayout

-- Complete `#print axioms` audit across all public theorems:
#print axioms ZcvidAlgebraicLayout.memRead_memWrite_same
#print axioms ZcvidAlgebraicLayout.memRead_memWrite_ne
#print axioms ZcvidAlgebraicLayout.memWrite_comm
#print axioms ZcvidAlgebraicLayout.memWrite_overwrite
#print axioms ZcvidAlgebraicLayout.aosOffset_injective_index
#print axioms ZcvidAlgebraicLayout.aosOffset_injective_pair
#print axioms ZcvidAlgebraicLayout.aosAddr_byte_injective
#print axioms ZcvidAlgebraicLayout.soaOffset_injective_index
#print axioms ZcvidAlgebraicLayout.soaOffset_injective_pair
#print axioms ZcvidAlgebraicLayout.soa_field_ranges_disjoint
#print axioms ZcvidAlgebraicLayout.soa_fields_disjoint
#print axioms ZcvidAlgebraicLayout.soaAddr_byte_injective
#print axioms ZcvidAlgebraicLayout.aosoaOffset_injective_index
#print axioms ZcvidAlgebraicLayout.aosoaOffset_injective_pair
#print axioms ZcvidAlgebraicLayout.aosoa_field_ranges_disjoint
#print axioms ZcvidAlgebraicLayout.aosoa_fields_disjoint
#print axioms ZcvidAlgebraicLayout.aosoaAddr_byte_injective
#print axioms ZcvidAlgebraicLayout.aosoa_eq_aos_of_tile_one
#print axioms ZcvidAlgebraicLayout.aosoa_eq_soa_of_lt_tile
#print axioms ZcvidAlgebraicLayout.aosAddr_layoutInjective
#print axioms ZcvidAlgebraicLayout.soaAddr_layoutInjective
#print axioms ZcvidAlgebraicLayout.aosoaAddr_layoutInjective
#print axioms ZcvidAlgebraicLayout.layoutWrite_preserves_rel
#print axioms ZcvidAlgebraicLayout.execOp_preserves_rel
#print axioms ZcvidAlgebraicLayout.execOps_preserves_rel
#print axioms ZcvidAlgebraicLayout.aos_soa_read_write_equiv
#print axioms ZcvidAlgebraicLayout.aos_aosoa_read_write_equiv
#print axioms ZcvidAlgebraicLayout.soa_aosoa_read_write_equiv
#print axioms ZcvidAlgebraicLayout.repackLayout_establishes_rel
#print axioms ZcvidAlgebraicLayout.repack_aos_soa_roundtrip
#print axioms ZcvidAlgebraicLayout.aos_soa_multibyte_write_equiv
#print axioms ZcvidAlgebraicLayout.tile_base_aligned
#print axioms ZcvidAlgebraicLayout.tile_index_lt
#print axioms ZcvidAlgebraicLayout.epilogue_index_lt
#print axioms ZcvidAlgebraicLayout.tile_index_injective
#print axioms ZcvidAlgebraicLayout.tile_epilogue_disjoint
#print axioms ZcvidAlgebraicLayout.tile_decomp_count
#print axioms ZcvidAlgebraicLayout.tile_decomp_bijection
#print axioms ZcvidAlgebraicLayout.simd_tile_addr_aligned
#print axioms ZcvidAlgebraicLayout.tiled_loop_equiv_scalar_loop
#print axioms ZcvidAlgebraicLayout.add_mul_div_left_exact
#print axioms ZcvidAlgebraicLayout.cacheSet_add_lines
#print axioms ZcvidAlgebraicLayout.pow2_stride_total_collision
#print axioms ZcvidAlgebraicLayout.pow2_stride_all_streams_collide
#print axioms ZcvidAlgebraicLayout.pow2_stride_element_collision
#print axioms ZcvidAlgebraicLayout.dvd_pow2_eq_one_or_even
#print axioms ZcvidAlgebraicLayout.odd_coprime_pow2
#print axioms ZcvidAlgebraicLayout.odd_dvd_pow2_mul
#print axioms ZcvidAlgebraicLayout.odd_cacheline_stride_injective
#print axioms ZcvidAlgebraicLayout.odd_cacheline_stride_element_injective
#print axioms ZcvidAlgebraicLayout.oddInvPow2_lt
#print axioms ZcvidAlgebraicLayout.oddInvPow2_spec
#print axioms ZcvidAlgebraicLayout.odd_cacheline_stride_surjective
#print axioms ZcvidAlgebraicLayout.even_two_odd_stride_half_sets_injective
#print axioms ZcvidAlgebraicLayout.conflictFreeStride_ge
#print axioms ZcvidAlgebraicLayout.conflictFreeStride_aligned
#print axioms ZcvidAlgebraicLayout.conflict_free_stride_is_odd_lines
#print axioms ZcvidAlgebraicLayout.conflictFreeStride_overhead_lt
#print axioms ZcvidAlgebraicLayout.conflictFreeStride_minimal
#print axioms ZcvidAlgebraicLayout.conflictFreeStride_simd_aligned
#print axioms ZcvidAlgebraicLayout.brique8_end_to_end_soundness
#print axioms ZcvidAlgebraicLayout.witness_cf_stride_4096_128B
#print axioms ZcvidAlgebraicLayout.witness_cf_stride_4096_64B
#print axioms ZcvidAlgebraicLayout.witness_pow2_collision_6_streams
#print axioms ZcvidAlgebraicLayout.witness_cf_distinct_6_streams_128B
#print axioms ZcvidAlgebraicLayout.witness_cf_distinct_6_streams_64B_from_128B
#print axioms ZcvidAlgebraicLayout.witness_tile_decomp_1023_8
