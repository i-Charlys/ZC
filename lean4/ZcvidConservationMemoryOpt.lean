/-!
# Tight Characterization of Non-Relocating Fixed-Anchor Dynamic Arrays under Conservation Laws

Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO `native_decide`, ZERO `sorry`, standard axioms only).

Formalizes and proves the exact matching upper and adversarial lower bounds for
non-relocating fixed-anchor contiguous dynamic arrays under a linear conservation law
`s_0(t) + s_1(t) + ... + s_{k-1}(t) ≤ M`:

1. **Model**:
   - Each array `i : Fin k` is statically assigned to an arena `arena i : Fin p`,
     a fixed starting anchor coordinate `anchor i : Nat`, and a fixed growth direction
     `dir i : Dir` (`Right` occupies `[anchor, anchor + s)`, `Left` occupies `[anchor - s, anchor)`).
   - Validity (`ValidMultiLayout` / `ValidSingleLayout`) requires that for **every**
     conserved size vector `s` with `∑ s_i ≤ M`, every occupied interval lies inside `[0, cap)`
     and no two distinct arrays in the same arena ever share a byte coordinate.

2. **Theorem A (`conservation_bipolar_upper_bound`)**:
   - Pairing `k` arrays into `(k + 1) / 2` bipolar lanes of capacity `M` each
     (total RAM `= ((k + 1) / 2) * M`, 0 relocations) is valid for ALL conserved size vectors,
     strictly saving `(k / 2) * M` units vs naive static allocation `k * M`.

3. **Theorem B (`conservation_single_arena_exact_lower_bound` & `conservation_single_arena_lower_bound`)**:
   - For ANY single contiguous arena `[0, C)` hosting `m ≥ 1` fixed-anchor monotonic arrays
     valid under `∑ s_i ≤ M` (`M ≥ 2`):
     * `m = 1`: `C ≥ M`
     * `m` even: `C ≥ (m / 2) * M = ((m + 1) / 2) * M`
     * `m ≥ 3` odd: `C ≥ ((m + 1) / 2) * M - 1`
     * Universal clean corollary: `C ≥ ((m + 1) / 2) * (M - 1)`.
   - Also proves the **exact matching constructive upper bound** (`conservation_single_arena_exact_upper_bound`)
     achieving `exactSingleOpt m M` to 0 bytes for every `m ≥ 1` and `M ≥ 2`.

4. **Theorem C (`conservation_global_exact_lower_bound` & `conservation_global_lower_bound`)**:
   - Summing Theorem B across ANY partition of `k` arrays into `p` disjoint arenas proves:
     * `totalRAM ≥ exactSingleOpt k M` (matching Theorem A to **0 bytes** for every even `k` and `k = 1`,
       and within **1 byte** for every odd `k ≥ 3`!), and
     * `totalRAM ≥ ((k + 1) / 2) * (M - 1)`.

5. **Theorem D (`weighted_matching_ram_formula` & `max_weight_matching_minimizes_ram`)**:
   - For general pairwise AARA joint peaks `M_{u,v} ≤ B_u + B_v` with savings
     `w(u, v) = B_u + B_v - M_{u,v}`, proves `totalMatchedRAM + totalSavings = naiveRAM`
     and `totalMatchedRAM = naiveRAM - totalSavings`, establishing that maximum-weight
     matching strictly minimizes total non-relocating bipolar RAM.
-/

namespace ZcvidConservationMemoryOpt

-- ============================================================================
-- 1. Core Model: Growth Direction, Fixed-Anchor Intervals & Conservation Sums
-- ============================================================================

/-- Fixed growth direction of a monotonic contiguous array from its anchor. -/
inductive Dir where
  | Left
  | Right
deriving Repr, DecidableEq

/-- Lower endpoint of the half-open interval occupied at size `s`. -/
def intervalLo (anchor : Nat) (dir : Dir) (s : Nat) : Nat :=
  match dir with
  | .Right => anchor
  | .Left  => anchor - s

/-- Upper (exclusive) endpoint of the half-open interval occupied at size `s`. -/
def intervalHi (anchor : Nat) (dir : Dir) (s : Nat) : Nat :=
  match dir with
  | .Right => anchor + s
  | .Left  => anchor

/-- A byte/slot coordinate `x` is currently occupied by `(anchor, dir)` at size `s`. -/
def occupies (anchor : Nat) (dir : Dir) (s : Nat) (x : Nat) : Prop :=
  intervalLo anchor dir s ≤ x ∧ x < intervalHi anchor dir s

/-- Array `(anchor, dir)` at size `s` stays completely inside `[0, cap)`. -/
def inBounds (anchor : Nat) (dir : Dir) (s : Nat) (cap : Nat) : Prop :=
  match dir with
  | .Right => anchor + s ≤ cap
  | .Left  => s ≤ anchor ∧ anchor ≤ cap

/-- Two arrays occupy pairwise disjoint coordinates at sizes `s1`, `s2`. -/
def intervalsDisjoint (a1 : Nat) (d1 : Dir) (s1 : Nat) (a2 : Nat) (d2 : Dir) (s2 : Nat) : Prop :=
  ∀ x : Nat, ¬ (occupies a1 d1 s1 x ∧ occupies a2 d2 s2 x)

/-- Sum of a `Nat`-valued function over `Fin k`. -/
def finSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _     => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

/-- Single-arena fixed-anchor layout for `m` dynamic arrays. -/
structure SingleArenaLayout (m : Nat) where
  cap    : Nat
  anchor : Fin m → Nat
  dir    : Fin m → Dir

/-- Multi-arena fixed-anchor layout assigning `k` dynamic arrays across `p` disjoint arenas. -/
structure MultiArenaLayout (k p : Nat) where
  cap    : Fin p → Nat
  arena  : Fin k → Fin p
  anchor : Fin k → Nat
  dir    : Fin k → Dir

/-- Validity of a single-arena layout under the conservation law `∑ s_i ≤ M`. -/
def ValidSingleLayout {m : Nat} (L : SingleArenaLayout m) (M : Nat) : Prop :=
  ∀ s : Fin m → Nat, finSum s ≤ M →
    (∀ i : Fin m, inBounds (L.anchor i) (L.dir i) (s i) L.cap) ∧
    (∀ i j : Fin m, i ≠ j →
      intervalsDisjoint (L.anchor i) (L.dir i) (s i) (L.anchor j) (L.dir j) (s j))

/-- Validity of a multi-arena layout under the conservation law `∑ s_i ≤ M`. -/
def ValidMultiLayout {k p : Nat} (L : MultiArenaLayout k p) (M : Nat) : Prop :=
  ∀ s : Fin k → Nat, finSum s ≤ M →
    (∀ i : Fin k, inBounds (L.anchor i) (L.dir i) (s i) (L.cap (L.arena i))) ∧
    (∀ i j : Fin k, i ≠ j → L.arena i = L.arena j →
      intervalsDisjoint (L.anchor i) (L.dir i) (s i) (L.anchor j) (L.dir j) (s j))

/-- Exact optimal capacity for `m` fixed-anchor monotonic arrays under `∑ s_i ≤ M`. -/
def exactSingleOpt (m M : Nat) : Nat :=
  if m ≤ 1 then m * M
  else if m % 2 = 0 then (m / 2) * M
  else ((m + 1) / 2) * M - 1

-- ============================================================================
-- 2. Auxiliary `finSum` Lemmas & Adversary Probe Vectors
-- ============================================================================

theorem finSum_zero (k : Nat) : finSum (fun _ : Fin k => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
      simp only [finSum, ih, Nat.add_zero]

theorem finSum_const (k c : Nat) : finSum (fun _ : Fin k => c) = k * c := by
  induction k with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum, ih]
      rw [Nat.succ_mul]
      omega

theorem finSum_ge_single {k : Nat} (s : Fin k → Nat) (i : Fin k) : s i ≤ finSum s := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          simp only [finSum]
          omega
      | succ j =>
          simp only [finSum]
          have h := ih (fun r => s r.succ) j
          omega

theorem finSum_ge_pair {k : Nat} (s : Fin k → Nat) {i j : Fin k} (hne : i ≠ j) :
    s i + s j ≤ finSum s := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => exact False.elim (hne rfl)
          | succ j' =>
              simp only [finSum]
              have h := finSum_ge_single (fun r => s r.succ) j'
              omega
      | succ i' =>
          cases j using Fin.cases with
          | zero =>
              simp only [finSum]
              have h := finSum_ge_single (fun r => s r.succ) i'
              omega
          | succ j' =>
              have hne' : i' ≠ j' := fun h => hne (congrArg Fin.succ h)
              simp only [finSum]
              have h := ih (fun r => s r.succ) hne'
              omega

theorem finSum_le_finSum {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h0 := h 0
      have hrest := ih (fun r => f r.succ) (fun r => g r.succ) (fun r => h r.succ)
      omega

theorem finSum_add {k : Nat} (f g : Fin k → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => rfl
  | succ n ih =>
      simp only [finSum, ih]
      omega

theorem finSum_mul_right {k : Nat} (f : Fin k → Nat) (c : Nat) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction k with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum, ih, Nat.add_mul]

/-- Single-array adversary probe vector: `v` at `i`, `0` elsewhere. -/
def probeSingle {k : Nat} (i : Fin k) (v : Nat) : Fin k → Nat :=
  fun r => if r = i then v else 0

theorem probeSingle_self {k : Nat} (i : Fin k) (v : Nat) :
    probeSingle i v i = v := by
  simp [probeSingle]

theorem finSum_probeSingle {k : Nat} (i : Fin k) (v : Nat) :
    finSum (probeSingle i v) = v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          simp only [finSum, probeSingle]
          have hrest : (fun r : Fin n => if r.succ = (0 : Fin (n + 1)) then v else 0) =
              (fun _ : Fin n => 0) := by
            funext r
            have hne : r.succ ≠ (0 : Fin (n + 1)) := by
              intro h
              have hv : r.val + 1 = 0 := congrArg Fin.val h
              omega
            simp [hne]
          rw [hrest, finSum_zero, Nat.add_zero]
          simp
      | succ i' =>
          simp only [finSum, probeSingle]
          have h0ne : (0 : Fin (n + 1)) ≠ i'.succ := by
            intro h
            have hv : 0 = i'.val + 1 := congrArg Fin.val h
            omega
          simp only [h0ne, ↓reduceIte, Nat.zero_add]
          have htail : (fun r : Fin n => if r.succ = i'.succ then v else 0) = probeSingle i' v := by
            funext r
            by_cases h : r = i'
            · subst h; simp [probeSingle]
            · have h2 : r.succ ≠ i'.succ := fun hs => h (Fin.succ_inj.mp hs)
              simp [probeSingle, h, h2]
          rw [htail, ih i']

/-- Two-array adversary probe vector: `v1` at `i`, `v2` at `j` (`i ≠ j`), `0` elsewhere. -/
def probePair {k : Nat} (i j : Fin k) (v1 v2 : Nat) : Fin k → Nat :=
  fun r => if r = i then v1 else if r = j then v2 else 0

theorem probePair_fst {k : Nat} (i j : Fin k) (v1 v2 : Nat) :
    probePair i j v1 v2 i = v1 := by
  simp [probePair]

theorem probePair_snd {k : Nat} {i j : Fin k} (hne : i ≠ j) (v1 v2 : Nat) :
    probePair i j v1 v2 j = v2 := by
  have hne' : j ≠ i := fun h => hne h.symm
  simp [probePair, hne']

theorem finSum_probePair {k : Nat} {i j : Fin k} (hne : i ≠ j) (v1 v2 : Nat) :
    finSum (probePair i j v1 v2) = v1 + v2 := by
  have hEq : probePair i j v1 v2 = fun r => probeSingle i v1 r + probeSingle j v2 r := by
    funext r
    unfold probePair probeSingle
    by_cases h1 : r = i
    · subst h1
      simp [hne]
    · by_cases h2 : r = j
      · subst h2
        simp [h1]
      · simp [h1, h2]
  rw [hEq, finSum_add, finSum_probeSingle, finSum_probeSingle]

-- ============================================================================
-- 3. Theorem A: Bipolar Lane Pairing Upper Bound
-- ============================================================================

/-- Canonical bipolar pairing layout: `(k + 1) / 2` lanes of capacity `M`,
    even indices grow `Right` from `0`, odd indices grow `Left` from `M`. -/
def bipolarLayout (k M : Nat) : MultiArenaLayout k ((k + 1) / 2) where
  cap    := fun _ => M
  arena  := fun i => ⟨i.val / 2, by omega⟩
  anchor := fun i => if i.val % 2 = 0 then 0 else M
  dir    := fun i => if i.val % 2 = 0 then .Right else .Left

/-- **Theorem A (`conservation_bipolar_upper_bound`)**:
    Pairing `k` dynamic arrays into `(k + 1) / 2` bipolar lanes of capacity `M`
    is valid for EVERY conserved size vector `∑ s_i ≤ M` (0 relocations),
    uses total RAM `((k + 1) / 2) * M`, and strictly saves `(k / 2) * M`
    compared to naive static allocation `k * M`. -/
theorem conservation_bipolar_upper_bound (k M : Nat) :
    ValidMultiLayout (bipolarLayout k M) M ∧
    finSum (bipolarLayout k M).cap = ((k + 1) / 2) * M ∧
    finSum (bipolarLayout k M).cap + (k / 2) * M = k * M := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    refine ⟨?_, ?_⟩
    · intro i
      have hsi : s i ≤ M := Nat.le_trans (finSum_ge_single s i) hs
      unfold bipolarLayout inBounds
      by_cases hev : i.val % 2 = 0
      · simp [hev]; omega
      · simp [hev]; omega
    · intro i j hne hlane x hx
      unfold bipolarLayout at hlane hx
      have hdiv : i.val / 2 = j.val / 2 := congrArg Fin.val hlane
      have hvalne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      have hsum : s i + s j ≤ M := Nat.le_trans (finSum_ge_pair s hne) hs
      rcases hx with ⟨hxi, hxj⟩
      unfold occupies intervalLo intervalHi at hxi hxj
      by_cases hi : i.val % 2 = 0
      · have hj : j.val % 2 ≠ 0 := by omega
        simp only [hi, hj, ↓reduceIte] at hxi hxj
        omega
      · have hj : j.val % 2 = 0 := by omega
        simp only [hi, hj, ↓reduceIte] at hxi hxj
        omega
  · unfold bipolarLayout
    exact finSum_const ((k + 1) / 2) M
  · unfold bipolarLayout
    rw [finSum_const ((k + 1) / 2) M, ← Nat.add_mul]
    have hsplit : (k + 1) / 2 + k / 2 = k := by omega
    rw [hsplit]

-- ============================================================================
-- 4. Pairwise Adversary Separation Lemmas for Any Single Arena
-- ============================================================================

private theorem single_inBounds_zero {m M : Nat} {L : SingleArenaLayout m}
    (hvalid : ValidSingleLayout L M) (i : Fin m) : L.anchor i ≤ L.cap := by
  have h0 : finSum (fun _ : Fin m => 0) ≤ M := by
    rw [finSum_zero]
    exact Nat.zero_le M
  have hb := (hvalid (fun _ => 0) h0).1 i
  unfold inBounds at hb
  cases hd : L.dir i <;> rw [hd] at hb <;> omega

private theorem single_left_ge_M {m M : Nat} {L : SingleArenaLayout m}
    (hvalid : ValidSingleLayout L M) (i : Fin m) (hd : L.dir i = .Left) :
    M ≤ L.anchor i := by
  have hsum : finSum (probeSingle i M) ≤ M := by
    rw [finSum_probeSingle]
    exact Nat.le_refl M
  have hb := (hvalid (probeSingle i M) hsum).1 i
  rw [probeSingle_self, hd] at hb
  exact hb.1

private theorem single_right_le_cap {m M : Nat} {L : SingleArenaLayout m}
    (hvalid : ValidSingleLayout L M) (i : Fin m) (hd : L.dir i = .Right) :
    L.anchor i + M ≤ L.cap := by
  have hsum : finSum (probeSingle i M) ≤ M := by
    rw [finSum_probeSingle]
    exact Nat.le_refl M
  have hb := (hvalid (probeSingle i M) hsum).1 i
  rw [probeSingle_self, hd] at hb
  exact hb

/-- Key encoding `(anchor i, dir i)` into `Nat` with `Left` ordered before `Right` on ties. -/
private def anchorKey {m : Nat} (L : SingleArenaLayout m) (i : Fin m) : Nat :=
  2 * L.anchor i + match L.dir i with | .Left => 0 | .Right => 1

/-- Separation lemma for ANY two distinct arrays `i ≠ j` ordered by `anchorKey L i ≤ anchorKey L j`. -/
private theorem single_pair_separation {m M : Nat} {L : SingleArenaLayout m}
    (hM : 2 ≤ M) (hvalid : ValidSingleLayout L M)
    {i j : Fin m} (hne : i ≠ j) (hle : anchorKey L i ≤ anchorKey L j) :
    L.anchor i ≤ L.anchor j ∧
    (L.dir i = .Right → L.dir j = .Right → L.anchor i + (M - 1) ≤ L.anchor j) ∧
    (L.dir i = .Right → L.dir j = .Left  → L.anchor i + M ≤ L.anchor j) ∧
    (L.dir i = .Left  → L.dir j = .Left  → L.anchor i + (M - 1) ≤ L.anchor j) := by
  have hanchorLe : L.anchor i ≤ L.anchor j := by
    unfold anchorKey at hle
    cases hi : L.dir i <;> cases hj : L.dir j <;> rw [hi, hj] at hle <;> dsimp at hle <;> omega
  refine ⟨hanchorLe, ?_, ?_, ?_⟩
  · -- Case (Right, Right): probe s_i = M - 1, s_j = 1
    intro hdi hdj
    by_cases hok : L.anchor i + (M - 1) ≤ L.anchor j
    · exact hok
    · exfalso
      let s := probePair i j (M - 1) 1
      have hsum : finSum s ≤ M := by
        unfold s
        rw [finSum_probePair hne]
        omega
      have hdisj := (hvalid s hsum).2 i j hne
      apply hdisj (L.anchor j)
      constructor
      · unfold occupies intervalLo intervalHi s
        rw [hdi, probePair_fst]
        dsimp
        omega
      · unfold occupies intervalLo intervalHi s
        rw [hdj, probePair_snd hne]
        dsimp
        omega
  · -- Case (Right, Left): since anchorKey i ≤ anchorKey j, strictly anchor i < anchor j!
    -- Probe s_i = M - 1, s_j = 1.
    intro hdi hdj
    have hstrict : L.anchor i < L.anchor j := by
      unfold anchorKey at hle
      rw [hdi, hdj] at hle
      dsimp at hle
      omega
    by_cases hok : L.anchor i + M ≤ L.anchor j
    · exact hok
    · exfalso
      let s := probePair i j (M - 1) 1
      have hsum : finSum s ≤ M := by
        unfold s
        rw [finSum_probePair hne]
        omega
      have hdisj := (hvalid s hsum).2 i j hne
      apply hdisj (L.anchor j - 1)
      constructor
      · unfold occupies intervalLo intervalHi s
        rw [hdi, probePair_fst]
        dsimp
        omega
      · unfold occupies intervalLo intervalHi s
        rw [hdj, probePair_snd hne]
        dsimp
        omega
  · -- Case (Left, Left): probe s_i = 1, s_j = M - 1.
    intro hdi hdj
    have haiM : M ≤ L.anchor i := single_left_ge_M hvalid i hdi
    have hajM : M ≤ L.anchor j := single_left_ge_M hvalid j hdj
    by_cases hok : L.anchor i + (M - 1) ≤ L.anchor j
    · exact hok
    · exfalso
      let s := probePair i j 1 (M - 1)
      have hsum : finSum s ≤ M := by
        unfold s
        rw [finSum_probePair hne]
        omega
      have hdisj := (hvalid s hsum).2 i j hne
      apply hdisj (L.anchor i - 1)
      constructor
      · unfold occupies intervalLo intervalHi s
        rw [hdi, probePair_fst]
        dsimp
        omega
      · unfold occupies intervalLo intervalHi s
        rw [hdj, probePair_snd hne]
        dsimp
        omega

-- ============================================================================
-- 5. Self-Contained Sorting of `Fin m` by `anchorKey` (Pure Lean Core)
-- ============================================================================

private def allFins : (m : Nat) → List (Fin m)
  | 0     => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFins n).map Fin.succ

private theorem allFins_length (m : Nat) : (allFins m).length = m := by
  induction m with
  | zero => rfl
  | succ n ih =>
      simp only [allFins, List.length_cons, List.length_map, ih]

private def NoDup {α : Type} : List α → Prop
  | []      => True
  | x :: xs => (∀ y, y ∈ xs → x ≠ y) ∧ NoDup xs

private theorem noDup_map_inj {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ xs : List α, NoDup xs → NoDup (xs.map f)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
      refine ⟨?_, noDup_map_inj f hinj xs hxs⟩
      intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      intro heq
      exact hx z hz (hinj x z heq)

private theorem allFins_noDup (m : Nat) : NoDup (allFins m) := by
  induction m with
  | zero => trivial
  | succ n ih =>
      refine ⟨?_, noDup_map_inj Fin.succ (fun _ _ h => Fin.succ_inj.mp h) (allFins n) ih⟩
      intro y hy
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      intro h
      have hv : 0 = z.val + 1 := congrArg Fin.val h
      omega

private def insertBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | []      => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

private def sortBy {α : Type} (key : α → Nat) : List α → List α
  | []      => []
  | x :: xs => insertBy key x (sortBy key xs)

private def SortedBy {α : Type} (key : α → Nat) : List α → Prop
  | []           => True
  | [_]          => True
  | x :: y :: xs => key x ≤ key y ∧ SortedBy key (y :: xs)

private theorem insertBy_length {α : Type} (key : α → Nat) (x : α) (xs : List α) :
    (insertBy key x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold insertBy
      split
      · rfl
      · simp only [List.length_cons, ih]

private theorem sortBy_length {α : Type} (key : α → Nat) (xs : List α) :
    (sortBy key xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [sortBy, insertBy_length, ih, List.length_cons]

private theorem mem_insertBy {α : Type} (key : α → Nat) (x a : α) (xs : List α) :
    a ∈ insertBy key x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil =>
      simp [insertBy]
  | cons y ys ih =>
      unfold insertBy
      split
      · simp
      · simp only [List.mem_cons, ih]
        constructor
        · intro h
          rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h
          rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

private theorem mem_sortBy {α : Type} (key : α → Nat) (a : α) (xs : List α) :
    a ∈ sortBy key xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [sortBy]
  | cons x xs ih =>
      simp only [sortBy, mem_insertBy, List.mem_cons, ih]

private theorem noDup_insertBy {α : Type} (key : α → Nat) (x : α) (xs : List α)
    (hfresh : ∀ y, y ∈ xs → x ≠ y) (hnd : NoDup xs) :
    NoDup (insertBy key x xs) := by
  induction xs with
  | nil => exact And.intro (fun _ hy => nomatch hy) trivial
  | cons y ys ih =>
      unfold insertBy
      split
      · exact ⟨hfresh, hnd⟩
      · refine ⟨?_, ih (fun z hz => hfresh z (List.mem_cons_of_mem y hz)) hnd.2⟩
        intro z hz
        rcases (mem_insertBy key x z ys).mp hz with rfl | hzy
        · exact fun heq => hfresh y List.mem_cons_self heq.symm
        · exact hnd.1 z hzy

private theorem noDup_sortBy {α : Type} (key : α → Nat) (xs : List α) (hnd : NoDup xs) :
    NoDup (sortBy key xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      apply noDup_insertBy
      · intro y hy
        exact hnd.1 y ((mem_sortBy key y xs).mp hy)
      · exact ih hnd.2

private theorem sorted_insertBy {α : Type} (key : α → Nat) (x : α) :
    ∀ xs : List α, SortedBy key xs → SortedBy key (insertBy key x xs)
  | [], _ => trivial
  | [y], _ => by
      unfold insertBy
      split
      · rename_i hle
        exact ⟨hle, trivial⟩
      · rename_i hgt
        exact ⟨by omega, trivial⟩
  | y :: z :: zs, ⟨hyz, hrest⟩ => by
      unfold insertBy
      split
      · rename_i hle
        exact ⟨hle, hyz, hrest⟩
      · rename_i hgt
        have hih := sorted_insertBy key x (z :: zs) hrest
        unfold insertBy at hih ⊢
        by_cases hxz : key x ≤ key z
        · simp only [hxz, ↓reduceIte] at hih ⊢
          exact ⟨by omega, hih⟩
        · simp only [hxz, ↓reduceIte] at hih ⊢
          exact ⟨hyz, hih⟩

private theorem sorted_sortBy {α : Type} (key : α → Nat) (xs : List α) :
    SortedBy key (sortBy key xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact sorted_insertBy key x (sortBy key xs) ih

-- ============================================================================
-- 6. Theorem B: Exact Sharp Single-Arena Lower Bound + Constructive Upper Bound
-- ============================================================================

/-- Sharp prefix potential function `F(n, M) = (n / 2) * M - (if n % 2 = 0 then 1 else 0)`. -/
private def sharpPot (n M : Nat) : Nat :=
  (n / 2) * M - if n % 2 = 0 then 1 else 0

private theorem sharpPot_step_same (n M : Nat) (hM : 2 ≤ M) :
    sharpPot (n + 1) M ≤ sharpPot n M + (M - 1) := by
  unfold sharpPot
  by_cases hev : n % 2 = 0
  · have hmod : (n + 1) % 2 = 1 := by omega
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    simp only [hev, hmod, hdiv, ↓reduceIte]
    have hpos : 0 < (n / 2) * M ∨ n / 2 = 0 := by
      cases hq : n / 2 with
      | zero => exact Or.inr rfl
      | succ q' =>
          left
          have : (q' + 1) * M = q' * M + M := Nat.succ_mul q' M
          omega
    rcases hpos with hgt | hq0
    · omega
    · rw [hq0]; omega
  · have hmod : (n + 1) % 2 = 0 := by omega
    have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
    simp only [hev, hmod, hdiv, ↓reduceIte, Nat.add_mul, Nat.one_mul]
    omega

private theorem sharpPot_step_two_pos (n M : Nat) (hn : 1 ≤ n) (hM : 2 ≤ M) :
    sharpPot (n + 2) M = sharpPot n M + M := by
  unfold sharpPot
  have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
  have hmod : (n + 2) % 2 = n % 2 := by omega
  rw [hdiv, hmod, Nat.add_mul, Nat.one_mul]
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hqpos : 1 ≤ n / 2 := by omega
    have hge : 1 ≤ (n / 2) * M := by
      have h1 : 1 * M ≤ (n / 2) * M := Nat.mul_le_mul_right M hqpos
      omega
    omega
  · simp only [hev, ↓reduceIte, Nat.sub_zero]

/-- Prefix invariant: given a valid sorted distinct prefix ending at `x` with `n ≥ 1` elements,
    if `L.dir x = Right` then `sharpPot n M ≤ L.anchor x`,
    if `L.dir x = Left` then `(if n = 1 then M else sharpPot (n + 1) M) ≤ L.anchor x`. -/
private def PrefixBound {m : Nat} (L : SingleArenaLayout m) (M : Nat) (n : Nat) (x : Fin m) : Prop :=
  match L.dir x with
  | .Right => sharpPot n M ≤ L.anchor x
  | .Left  => (if n = 1 then M else sharpPot (n + 1) M) ≤ L.anchor x

private theorem prefixBound_step {m M : Nat} {L : SingleArenaLayout m}
    (hM : 2 ≤ M) (hvalid : ValidSingleLayout L M)
    (n : Nat) (hn : 1 ≤ n) {x y : Fin m} (hne : x ≠ y)
    (hle : anchorKey L x ≤ anchorKey L y) (hpx : PrefixBound L M n x) :
    PrefixBound L M (n + 1) y := by
  have ⟨hanc, hRR, hRL, hLL⟩ := single_pair_separation hM hvalid hne hle
  unfold PrefixBound at hpx ⊢
  cases hdx : L.dir x with
  | Left =>
      rw [hdx] at hpx
      cases hdy : L.dir y with
      | Left =>
          have hsep := hLL hdx hdy
          have hne1 : n + 1 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte]
          by_cases hn1 : n = 1
          · subst hn1
            simp only [↓reduceIte] at hpx
            unfold sharpPot
            have h1 : (1 + 1 + 1) / 2 = 1 := by decide
            have h2 : (1 + 1 + 1) % 2 = 1 := by decide
            rw [h1, h2]
            simp only [Nat.one_mul]
            omega
          · simp only [hn1, ↓reduceIte] at hpx
            have hst := sharpPot_step_same (n + 1) M hM
            omega
      | Right =>
          by_cases hn1 : n = 1
          · subst hn1
            simp only [↓reduceIte] at hpx
            unfold sharpPot
            have h1 : (1 + 1) / 2 = 1 := by decide
            have h2 : (1 + 1) % 2 = 0 := by decide
            rw [h1, h2]
            simp only [↓reduceIte, Nat.one_mul]
            omega
          · simp only [hn1, ↓reduceIte] at hpx
            omega
  | Right =>
      rw [hdx] at hpx
      cases hdy : L.dir y with
      | Left =>
          have hsep := hRL hdx hdy
          have hne1 : n + 1 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte]
          have hst := sharpPot_step_two_pos n M hn hM
          have heq : n + 1 + 1 = n + 2 := by omega
          rw [heq]
          omega
      | Right =>
          have hsep := hRR hdx hdy
          have hst := sharpPot_step_same n M hM
          omega

private theorem prefixBound_walk {m M : Nat} {L : SingleArenaLayout m}
    (hM : 2 ≤ M) (hvalid : ValidSingleLayout L M) :
    ∀ (rest : List (Fin m)) (n : Nat) (x : Fin m),
      1 ≤ n →
      PrefixBound L M n x →
      NoDup (x :: rest) →
      SortedBy (anchorKey L) (x :: rest) →
      exactSingleOpt (n + rest.length) M ≤ L.cap
  | [], n, x, hn, hpx, _, _ => by
      simp only [List.length_nil, Nat.add_zero]
      have hcap := single_inBounds_zero hvalid x
      unfold PrefixBound at hpx
      cases hdx : L.dir x with
      | Left =>
          rw [hdx] at hpx
          unfold exactSingleOpt
          by_cases hn1 : n = 1
          · subst hn1
            simp only [Nat.le_refl, ↓reduceIte, Nat.one_mul] at hpx ⊢
            omega
          · have hgt1 : ¬ (n ≤ 1) := by omega
            simp only [hn1, hgt1, ↓reduceIte] at hpx ⊢
            unfold sharpPot at hpx
            by_cases hev : n % 2 = 0
            · have hm : (n + 1) % 2 = 1 := by omega
              have hd : (n + 1) / 2 = n / 2 := by omega
              have hne0 : (n + 1) % 2 ≠ 0 := by omega
              simp only [hev, hne0, hd, ↓reduceIte] at hpx ⊢
              omega
            · have hm : (n + 1) % 2 = 0 := by omega
              simp only [hev, hm, ↓reduceIte] at hpx ⊢
              omega
      | Right =>
          rw [hdx] at hpx
          have hright := single_right_le_cap hvalid x hdx
          have hst := sharpPot_step_two_pos n M hn hM
          unfold exactSingleOpt
          by_cases hn1 : n = 1
          · subst hn1
            simp only [Nat.le_refl, ↓reduceIte, Nat.one_mul]
            omega
          · have hgt1 : ¬ (n ≤ 1) := by omega
            simp only [hgt1, ↓reduceIte]
            unfold sharpPot at hpx hst
            by_cases hev : n % 2 = 0
            · simp only [hev, ↓reduceIte] at hpx ⊢
              have hge : 1 ≤ (n / 2) * M := by
                have hq : 1 ≤ n / 2 := by omega
                have h1 := Nat.mul_le_mul_right M hq
                omega
              omega
            · have hd : (n + 1) / 2 = n / 2 + 1 := by omega
              simp only [hev, hd, ↓reduceIte, Nat.add_mul, Nat.one_mul] at hpx ⊢
              omega
  | y :: ys, n, x, hn, hpx, hnd, hsort => by
      have hne : x ≠ y := hnd.1 y List.mem_cons_self
      have hle : anchorKey L x ≤ anchorKey L y := hsort.1
      have hpy : PrefixBound L M (n + 1) y :=
        prefixBound_step hM hvalid n hn hne hle hpx
      have hrec := prefixBound_walk hM hvalid ys (n + 1) y (by omega) hpy hnd.2 hsort.2
      have hlen : n + (y :: ys).length = (n + 1) + ys.length := by
        simp only [List.length_cons]
        omega
      rw [hlen]
      exact hrec

/-- **Theorem B (Sharp Exact Form, `conservation_single_arena_exact_lower_bound`)**:
    For ANY single contiguous arena hosting `m` fixed-anchor monotonic arrays valid under
    `∑ s_i ≤ M` (`M ≥ 2`), the arena capacity satisfies `exactSingleOpt m M ≤ L.cap`, i.e.:
    - `m = 1`: `M ≤ L.cap`
    - `m` even: `(m / 2) * M ≤ L.cap`
    - `m ≥ 3` odd: `((m + 1) / 2) * M - 1 ≤ L.cap`. -/
theorem conservation_single_arena_exact_lower_bound {m M : Nat} (hM : 2 ≤ M)
    (L : SingleArenaLayout m) (hvalid : ValidSingleLayout L M) :
    exactSingleOpt m M ≤ L.cap := by
  let sorted := sortBy (anchorKey L) (allFins m)
  have hlen : sorted.length = m := by
    unfold sorted
    rw [sortBy_length, allFins_length]
  have hnd : NoDup sorted := noDup_sortBy (anchorKey L) (allFins m) (allFins_noDup m)
  have hsort : SortedBy (anchorKey L) sorted := sorted_sortBy (anchorKey L) (allFins m)
  cases hs : sorted with
  | nil =>
      rw [hs] at hlen
      simp only [List.length_nil] at hlen
      subst hlen
      simp [exactSingleOpt]
  | cons x xs =>
      rw [hs] at hlen hnd hsort
      have hm : 1 + xs.length = m := by
        simp only [List.length_cons] at hlen
        omega
      have hpx : PrefixBound L M 1 x := by
        unfold PrefixBound
        cases hdx : L.dir x with
        | Left =>
            simp only [↓reduceIte]
            exact single_left_ge_M hvalid x hdx
        | Right =>
            unfold sharpPot
            simp
      have hres := prefixBound_walk hM hvalid xs 1 x (Nat.le_refl 1) hpx hnd hsort
      rw [hm] at hres
      exact hres

/-- Elementary comparison: `((m + 1) / 2) * (M - 1) ≤ exactSingleOpt m M` for every `m, M`. -/
theorem ceil_half_pred_le_exactSingleOpt (m M : Nat) :
    ((m + 1) / 2) * (M - 1) ≤ exactSingleOpt m M := by
  unfold exactSingleOpt
  by_cases hm1 : m ≤ 1
  · simp only [hm1, ↓reduceIte]
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · simp
    · simp only [Nat.one_mul]
      omega
  · simp only [hm1, ↓reduceIte]
    by_cases hev : m % 2 = 0
    · have hd : (m + 1) / 2 = m / 2 := by omega
      simp only [hev, hd, ↓reduceIte]
      exact Nat.mul_le_mul_left (m / 2) (by omega)
    · simp only [hev, ↓reduceIte]
      have hq : 1 ≤ (m + 1) / 2 := by omega
      cases M with
      | zero => simp
      | succ M' =>
          have hsub : M' + 1 - 1 = M' := by omega
          rw [hsub]
          have hmul : ((m + 1) / 2) * (M' + 1) = ((m + 1) / 2) * M' + (m + 1) / 2 :=
            Nat.mul_succ _ _
          omega

/-- **Theorem B (`conservation_single_arena_lower_bound`)**:
    For ANY single contiguous arena `[0, C)` hosting `m` fixed-anchor monotonic arrays
    valid under `∑ s_i ≤ M` (`M ≥ 2`):
    - `m = 1` → `M ≤ C`
    - `m = 2` → `M ≤ C` (tight, achieved by 1 bipolar lane)
    - General `m` → `((m + 1) / 2) * (M - 1) ≤ C` (and `exactSingleOpt m M ≤ C`). -/
theorem conservation_single_arena_lower_bound {m M : Nat} (hM : 2 ≤ M)
    (L : SingleArenaLayout m) (hvalid : ValidSingleLayout L M) :
    ((m + 1) / 2) * (M - 1) ≤ L.cap ∧
    (m = 1 → M ≤ L.cap) ∧
    (m = 2 → M ≤ L.cap) := by
  have hexact := conservation_single_arena_exact_lower_bound hM L hvalid
  refine ⟨Nat.le_trans (ceil_half_pred_le_exactSingleOpt m M) hexact, ?_, ?_⟩
  · intro hm1
    subst hm1
    simpa [exactSingleOpt] using hexact
  · intro hm2
    subst hm2
    simpa [exactSingleOpt] using hexact

-- ============================================================================
-- 6b. Exact Matching Single-Arena Construction (Achieves `exactSingleOpt m M` to 0 Bytes!)
-- ============================================================================

/-- Constructive single-arena layout achieving `exactSingleOpt m M` bytes exactly
    for EVERY `m : Nat` and `M ≥ 2`:
    - `m = 0`: empty arena of capacity `0`.
    - `m = 1`: `[0 R]` in `[0, M)`.
    - `m` even (`2q`): `q` packed bipolar pairs `[0 R, M L, M R, 2M L, ..., qM L]` in `[0, qM)`.
    - `m ≥ 3` odd (`2q + 1`): `(q - 1)` bipolar pairs in `[0, (q - 1) * M)` followed by the
      tight triple `[(q - 1) * M R, (q * M - 1) R, ((q + 1) * M - 1) L]` in `[0, (q + 1) * M - 1)`. -/
def exactSingleLayout (m M : Nat) : SingleArenaLayout m where
  cap := exactSingleOpt m M
  anchor := fun i =>
    if m ≤ 1 then 0
    else if m % 2 = 0 then
      if i.val % 2 = 0 then (i.val / 2) * M else (i.val / 2 + 1) * M
    else
      if i.val + 3 ≤ m then
        if i.val % 2 = 0 then (i.val / 2) * M else (i.val / 2 + 1) * M
      else if i.val + 2 = m then
        (m / 2) * M - 1
      else
        ((m + 1) / 2) * M - 1
  dir := fun i =>
    if m ≤ 1 then .Right
    else if m % 2 = 0 then
      if i.val % 2 = 0 then .Right else .Left
    else
      if i.val + 3 ≤ m then
        if i.val % 2 = 0 then .Right else .Left
      else if i.val + 2 = m then
        .Right
      else
        .Left

/-- **Matching Single-Arena Tightness (`conservation_single_arena_exact_upper_bound`)**:
    For EVERY `m : Nat` and `M ≥ 2`, `exactSingleLayout m M` is valid under `∑ s_i ≤ M`
    and uses capacity literally equal to `exactSingleOpt m M` (0-byte gap!). -/
theorem conservation_single_arena_exact_upper_bound (m M : Nat) (hM : 2 ≤ M) :
    ValidSingleLayout (exactSingleLayout m M) M ∧
    (exactSingleLayout m M).cap = exactSingleOpt m M := by
  refine ⟨?_, rfl⟩
  intro s hs
  refine ⟨?_, ?_⟩
  · -- inBounds
    intro i
    have hsi : s i ≤ M := Nat.le_trans (finSum_ge_single s i) hs
    unfold exactSingleLayout exactSingleOpt inBounds
    by_cases hm1 : m ≤ 1
    · have hiLt : i.val < m := i.isLt
      have hm1eq : m = 1 := by omega
      simp only [hm1eq, Nat.le_refl, ↓reduceIte, Nat.one_mul]
      omega
    · simp only [hm1, ↓reduceIte]
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hblk : i.val / 2 + 1 ≤ m / 2 := by omega
        have hmul : (i.val / 2 + 1) * M ≤ (m / 2) * M := Nat.mul_le_mul_right M hblk
        have hexp : (i.val / 2 + 1) * M = (i.val / 2) * M + M := by
          rw [Nat.add_mul, Nat.one_mul]
        by_cases iev : i.val % 2 = 0
        · simp only [iev, ↓reduceIte]; omega
        · simp only [iev, ↓reduceIte]; omega
      · simp only [hev, ↓reduceIte]
        have hmge3 : 3 ≤ m := by omega
        have hhalf : (m + 1) / 2 = m / 2 + 1 := by omega
        have hhalfMul : ((m + 1) / 2) * M = (m / 2) * M + M := by
          rw [hhalf, Nat.add_mul, Nat.one_mul]
        have hqge1 : 1 ≤ m / 2 := by omega
        have hqM : M ≤ (m / 2) * M := by
          have := Nat.mul_le_mul_right M hqge1; omega
        by_cases hpre : i.val + 3 ≤ m
        · simp only [hpre, ↓reduceIte]
          have hblk : i.val / 2 + 1 ≤ m / 2 := by omega
          have hmul : (i.val / 2 + 1) * M ≤ (m / 2) * M := Nat.mul_le_mul_right M hblk
          have hexp : (i.val / 2 + 1) * M = (i.val / 2) * M + M := by
            rw [Nat.add_mul, Nat.one_mul]
          by_cases iev : i.val % 2 = 0
          · simp only [iev, ↓reduceIte]; omega
          · simp only [iev, ↓reduceIte]; omega
        · simp only [hpre, ↓reduceIte]
          by_cases hmid : i.val + 2 = m
          · simp only [hmid, ↓reduceIte]; omega
          · simp only [hmid, ↓reduceIte]; omega
  · -- pairwise disjointness
    intro i j hne x hx
    have hsum : s i + s j ≤ M := Nat.le_trans (finSum_ge_pair s hne) hs
    have hvalne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases hx with ⟨hxi, hxj⟩
    unfold exactSingleLayout occupies intervalLo intervalHi at hxi hxj
    by_cases hm1 : m ≤ 1
    · omega
    · simp only [hm1, ↓reduceIte] at hxi hxj
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte] at hxi hxj
        by_cases hsame : i.val / 2 = j.val / 2
        · by_cases iev : i.val % 2 = 0
          · have jev : j.val % 2 ≠ 0 := by omega
            simp only [iev, jev, ↓reduceIte] at hxi hxj
            rw [← hsame, Nat.add_mul, Nat.one_mul] at hxj
            omega
          · have jev : j.val % 2 = 0 := by omega
            simp only [iev, jev, ↓reduceIte] at hxi hxj
            rw [hsame, Nat.add_mul, Nat.one_mul] at hxi
            omega
        · by_cases hlt : i.val / 2 < j.val / 2
          · have hsep : (i.val / 2 + 1) * M ≤ (j.val / 2) * M :=
              Nat.mul_le_mul_right M (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hsep
            by_cases iev : i.val % 2 = 0 <;> by_cases jev : j.val % 2 = 0 <;>
              simp only [iev, jev, ↓reduceIte] at hxi hxj <;>
              (try rw [Nat.add_mul, Nat.one_mul] at hxi) <;>
              (try rw [Nat.add_mul, Nat.one_mul] at hxj) <;>
              omega
          · have hsep : (j.val / 2 + 1) * M ≤ (i.val / 2) * M :=
              Nat.mul_le_mul_right M (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hsep
            by_cases iev : i.val % 2 = 0 <;> by_cases jev : j.val % 2 = 0 <;>
              simp only [iev, jev, ↓reduceIte] at hxi hxj <;>
              (try rw [Nat.add_mul, Nat.one_mul] at hxi) <;>
              (try rw [Nat.add_mul, Nat.one_mul] at hxj) <;>
              omega
      · -- Odd m ≥ 3
        simp only [hev, ↓reduceIte] at hxi hxj
        have hmge3 : 3 ≤ m := by omega
        have hhalf : (m + 1) / 2 = m / 2 + 1 := by omega
        have hhalfMul : ((m + 1) / 2) * M = (m / 2) * M + M := by
          rw [hhalf, Nat.add_mul, Nat.one_mul]
        have hqge1 : 1 ≤ m / 2 := by omega
        have hqM : M ≤ (m / 2) * M := by
          have := Nat.mul_le_mul_right M hqge1; omega
        -- Notice: index `m - 3` has `i.val + 3 = m` and `i.val % 2 = 0` and `i.val / 2 = m / 2 - 1`.
        -- Every index `r` with `r < m - 3` occupies inside `[0, (m / 2 - 1) * M)`.
        -- The final triple `{m - 3, m - 2, m - 1}` occupies inside `[(m / 2 - 1) * M, (m / 2 + 1) * M - 1)`.
        have hsubM : (m / 2 - 1) * M + M = (m / 2) * M := by
          have h1 : (m / 2 - 1) + 1 = m / 2 := Nat.sub_add_cancel hqge1
          calc (m / 2 - 1) * M + M
              = (m / 2 - 1) * M + 1 * M := by rw [Nat.one_mul]
            _ = ((m / 2 - 1) + 1) * M := by rw [Nat.add_mul]
            _ = (m / 2) * M := by rw [h1]
        by_cases hiPre : i.val + 3 ≤ m
        · by_cases hjPre : j.val + 3 ≤ m
          · -- Both in `[0 .. m - 3]`
            simp only [hiPre, hjPre, ↓reduceIte] at hxi hxj
            by_cases hsame : i.val / 2 = j.val / 2
            · by_cases iev : i.val % 2 = 0
              · have jev : j.val % 2 ≠ 0 := by omega
                simp only [iev, jev, ↓reduceIte] at hxi hxj
                rw [← hsame, Nat.add_mul, Nat.one_mul] at hxj
                omega
              · have jev : j.val % 2 = 0 := by omega
                simp only [iev, jev, ↓reduceIte] at hxi hxj
                rw [hsame, Nat.add_mul, Nat.one_mul] at hxi
                omega
            · by_cases hlt : i.val / 2 < j.val / 2
              · have hsep : (i.val / 2 + 1) * M ≤ (j.val / 2) * M :=
                  Nat.mul_le_mul_right M (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hsep
                by_cases iev : i.val % 2 = 0 <;> by_cases jev : j.val % 2 = 0 <;>
                  simp only [iev, jev, ↓reduceIte] at hxi hxj <;>
                  (try rw [Nat.add_mul, Nat.one_mul] at hxi) <;>
                  (try rw [Nat.add_mul, Nat.one_mul] at hxj) <;>
                  omega
              · have hsep : (j.val / 2 + 1) * M ≤ (i.val / 2) * M :=
                  Nat.mul_le_mul_right M (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hsep
                by_cases iev : i.val % 2 = 0 <;> by_cases jev : j.val % 2 = 0 <;>
                  simp only [iev, jev, ↓reduceIte] at hxi hxj <;>
                  (try rw [Nat.add_mul, Nat.one_mul] at hxi) <;>
                  (try rw [Nat.add_mul, Nat.one_mul] at hxj) <;>
                  omega
          · -- i in `[0 .. m - 3]`, j in `{m - 2, m - 1}`
            simp only [hiPre, hjPre, ↓reduceIte] at hxi hxj
            by_cases hiLast : i.val + 3 = m
            · -- i = m - 3 (even, Right at `(m/2 - 1) * M`), j ∈ {m - 2, m - 1}
              have iev : i.val % 2 = 0 := by omega
              have hidiv : i.val / 2 = m / 2 - 1 := by omega
              simp only [iev, hidiv, ↓reduceIte] at hxi
              by_cases hjMid : j.val + 2 = m
              · simp only [hjMid, ↓reduceIte] at hxj
                -- i uses `[(m/2-1)*M, (m/2-1)*M + s_i)`, j uses `[m/2*M - 1, m/2*M - 1 + s_j)`.
                -- If `x` is in both, then `s_j ≥ 1` (since `m/2*M - 1 ≤ x < m/2*M - 1 + s_j`), so `s_i ≤ M - 1`!
                omega
              · simp only [hjMid, ↓reduceIte] at hxj
                omega
            · -- i < m - 3: occupies strictly inside `[0, (m/2 - 1) * M)`, while j occupies inside `[(m/2 - 1) * M, ...)`!
              have hblk : i.val / 2 + 1 ≤ m / 2 - 1 := by omega
              have hsep : (i.val / 2 + 1) * M ≤ (m / 2 - 1) * M := Nat.mul_le_mul_right M hblk
              rw [Nat.add_mul, Nat.one_mul] at hsep
              by_cases iev : i.val % 2 = 0 <;> by_cases hjMid : j.val + 2 = m <;>
                simp only [iev, hjMid, ↓reduceIte] at hxi hxj <;>
                (try rw [Nat.add_mul, Nat.one_mul] at hxi) <;>
                omega
        · by_cases hjPre : j.val + 3 ≤ m
          · -- Symmetric: i in `{m - 2, m - 1}`, j in `[0 .. m - 3]`
            simp only [hiPre, hjPre, ↓reduceIte] at hxi hxj
            by_cases hjLast : j.val + 3 = m
            · have jev : j.val % 2 = 0 := by omega
              have hjdiv : j.val / 2 = m / 2 - 1 := by omega
              simp only [jev, hjdiv, ↓reduceIte] at hxj
              by_cases hiMid : i.val + 2 = m
              · simp only [hiMid, ↓reduceIte] at hxi
                omega
              · simp only [hiMid, ↓reduceIte] at hxi
                omega
            · have hblk : j.val / 2 + 1 ≤ m / 2 - 1 := by omega
              have hsep : (j.val / 2 + 1) * M ≤ (m / 2 - 1) * M := Nat.mul_le_mul_right M hblk
              rw [Nat.add_mul, Nat.one_mul] at hsep
              by_cases jev : j.val % 2 = 0 <;> by_cases hiMid : i.val + 2 = m <;>
                simp only [jev, hiMid, ↓reduceIte] at hxi hxj <;>
                (try rw [Nat.add_mul, Nat.one_mul] at hxj) <;>
                omega
          · -- Both i, j in `{m - 2, m - 1}`
            simp only [hiPre, hjPre, ↓reduceIte] at hxi hxj
            by_cases hiMid : i.val + 2 = m
            · have hjMid : j.val + 2 ≠ m := by omega
              simp only [hiMid, hjMid, ↓reduceIte] at hxi hxj
              omega
            · have hjMid : j.val + 2 = m := by omega
              simp only [hiMid, hjMid, ↓reduceIte] at hxi hxj
              omega

-- ============================================================================
-- 7. Theorem C: Global Multi-Arena Lower Bound Across Any Partition of Arenas
-- ============================================================================

/-- Superadditivity of `exactSingleOpt`: splitting `a + b` arrays into two separate arenas
    NEVER beats `exactSingleOpt (a + b) M` for any `M ≥ 2`. -/
theorem exactSingleOpt_superadditive (a b M : Nat) (hM : 2 ≤ M) :
    exactSingleOpt (a + b) M ≤ exactSingleOpt a M + exactSingleOpt b M := by
  unfold exactSingleOpt
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · by_cases ha1 : a = 1
      · subst ha1
        by_cases hb1 : b = 1
        · subst hb1; simp
        · have hab : ¬ (1 + b ≤ 1) := by omega
          have hbn1 : ¬ (b ≤ 1) := by omega
          simp only [hab, hbn1, Nat.le_refl, ↓reduceIte, Nat.one_mul]
          by_cases hbev : b % 2 = 0
          · have habodd : (1 + b) % 2 ≠ 0 := by omega
            have hd : (1 + b + 1) / 2 = b / 2 + 1 := by omega
            simp only [hbev, habodd, hd, ↓reduceIte, Nat.add_mul, Nat.one_mul]
            omega
          · have habev : (1 + b) % 2 = 0 := by omega
            have hd : (1 + b) / 2 = (b + 1) / 2 := by omega
            simp only [hbev, habev, hd, ↓reduceIte]
            omega
      · by_cases hb1 : b = 1
        · subst hb1
          have hab : ¬ (a + 1 ≤ 1) := by omega
          have han1 : ¬ (a ≤ 1) := by omega
          simp only [hab, han1, Nat.le_refl, ↓reduceIte, Nat.one_mul]
          by_cases haev : a % 2 = 0
          · have habodd : (a + 1) % 2 ≠ 0 := by omega
            have hd : (a + 1 + 1) / 2 = a / 2 + 1 := by omega
            simp only [haev, habodd, hd, ↓reduceIte, Nat.add_mul, Nat.one_mul]
            omega
          · have habev : (a + 1) % 2 = 0 := by omega
            have hd : (a + 1) / 2 = (a + 1) / 2 := rfl
            simp only [haev, habev, ↓reduceIte]
            omega
        · have han1 : ¬ (a ≤ 1) := by omega
          have hbn1 : ¬ (b ≤ 1) := by omega
          have hab1 : ¬ (a + b ≤ 1) := by omega
          simp only [han1, hbn1, hab1, ↓reduceIte]
          by_cases haev : a % 2 = 0 <;> by_cases hbev : b % 2 = 0
          · have habev : (a + b) % 2 = 0 := by omega
            have hd : (a + b) / 2 = a / 2 + b / 2 := by omega
            simp only [haev, hbev, habev, hd, ↓reduceIte, Nat.add_mul]
            exact Nat.le_refl _
          · have habodd : (a + b) % 2 ≠ 0 := by omega
            have hd : (a + b + 1) / 2 = a / 2 + (b + 1) / 2 := by omega
            simp only [haev, hbev, habodd, hd, ↓reduceIte, Nat.add_mul]
            have hbpos : 1 ≤ ((b + 1) / 2) * M := by
              have hq : 1 ≤ (b + 1) / 2 := by omega
              have := Nat.mul_le_mul_right M hq; omega
            omega
          · have habodd : (a + b) % 2 ≠ 0 := by omega
            have hd : (a + b + 1) / 2 = (a + 1) / 2 + b / 2 := by omega
            simp only [haev, hbev, habodd, hd, ↓reduceIte, Nat.add_mul]
            have hapos : 1 ≤ ((a + 1) / 2) * M := by
              have hq : 1 ≤ (a + 1) / 2 := by omega
              have := Nat.mul_le_mul_right M hq; omega
            omega
          · have habev : (a + b) % 2 = 0 := by omega
            have hhd : (a + b) / 2 + 1 = (a + 1) / 2 + (b + 1) / 2 := by omega
            simp only [haev, hbev, habev, ↓reduceIte]
            have hsumM : ((a + b) / 2) * M + M = ((a + 1) / 2) * M + ((b + 1) / 2) * M := by
              calc ((a + b) / 2) * M + M
                  = ((a + b) / 2) * M + 1 * M := by rw [Nat.one_mul]
                _ = ((a + b) / 2 + 1) * M := by rw [Nat.add_mul]
                _ = ((a + 1) / 2 + (b + 1) / 2) * M := by rw [hhd]
                _ = ((a + 1) / 2) * M + ((b + 1) / 2) * M := by rw [Nat.add_mul]
            have hapos : 1 ≤ ((a + 1) / 2) * M := by
              have hq : 1 ≤ (a + 1) / 2 := by omega
              have := Nat.mul_le_mul_right M hq; omega
            have hbpos : 1 ≤ ((b + 1) / 2) * M := by
              have hq : 1 ≤ (b + 1) / 2 := by omega
              have := Nat.mul_le_mul_right M hq; omega
            omega

/-- List of all array indices assigned to a given arena `r`. -/
private def arenaMembers {k p : Nat} (L : MultiArenaLayout k p) (r : Fin p) : List (Fin k) :=
  (allFins k).filter (fun i => decide (L.arena i = r))

private theorem list_filter_noDup {α : Type} (pred : α → Bool) :
    ∀ xs : List α, NoDup xs → NoDup (xs.filter pred)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
      unfold List.filter
      cases h : pred x
      · exact list_filter_noDup pred xs hxs
      · refine ⟨?_, list_filter_noDup pred xs hxs⟩
        intro y hy
        exact hx y (List.mem_filter.mp hy).1

private theorem arenaMembers_noDup {k p : Nat} (L : MultiArenaLayout k p) (r : Fin p) :
    NoDup (arenaMembers L r) :=
  list_filter_noDup _ (allFins k) (allFins_noDup k)

private theorem arenaMembers_arena {k p : Nat} (L : MultiArenaLayout k p) (r : Fin p)
    {i : Fin k} (hi : i ∈ arenaMembers L r) : L.arena i = r := by
  unfold arenaMembers at hi
  have hdec := (List.mem_filter.mp hi).2
  exact of_decide_eq_true hdec

private theorem noDup_getElem_inj {α : Type} :
    ∀ (xs : List α), NoDup xs →
      ∀ (a b : Fin xs.length), xs[a.val] = xs[b.val] → a = b
  | [], _, a, _, _ => Fin.elim0 a
  | x :: xs, ⟨hx, hxs⟩, a, b, heq => by
      cases a using Fin.cases with
      | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ b' =>
              exfalso
              have hmem : xs[b'.val] ∈ xs := List.getElem_mem b'.isLt
              exact hx xs[b'.val] hmem heq
      | succ a' =>
          cases b using Fin.cases with
          | zero =>
              exfalso
              have hmem : xs[a'.val] ∈ xs := List.getElem_mem a'.isLt
              exact hx xs[a'.val] hmem heq.symm
          | succ b' =>
              exact congrArg Fin.succ (noDup_getElem_inj xs hxs a' b' heq)

/-- Restrict a multi-arena layout `L` to the single arena `r`, yielding a valid single-arena
    layout on `(arenaMembers L r).length` arrays! -/
private def restrictArena {k p : Nat} (L : MultiArenaLayout k p) (r : Fin p) :
    SingleArenaLayout (arenaMembers L r).length where
  cap    := L.cap r
  anchor := fun idx => L.anchor ((arenaMembers L r)[idx.val])
  dir    := fun idx => L.dir ((arenaMembers L r)[idx.val])

/-- Lift a size vector on a single arena's member list back to `Fin k` (0 outside the arena). -/
private def liftSizes {k : Nat} (members : List (Fin k)) (s : Fin members.length → Nat) :
    Fin k → Nat :=
  let rec go : (xs : List (Fin k)) → (Fin xs.length → Nat) → (Fin k → Nat)
    | [], _      => fun _ => 0
    | x :: xs, f => fun i => if i = x then f ⟨0, Nat.zero_lt_succ _⟩ else go xs (fun j => f j.succ) i
  go members s

private theorem liftSizes_apply {k : Nat} :
    ∀ (xs : List (Fin k)), NoDup xs →
      ∀ (s : Fin xs.length → Nat) (idx : Fin xs.length),
        liftSizes xs s (xs[idx.val]) = s idx
  | [], _, _, idx => Fin.elim0 idx
  | x :: xs, ⟨hx, hxs⟩, s, idx => by
      cases idx using Fin.cases with
      | zero =>
          simp [liftSizes, liftSizes.go]
      | succ j =>
          have hmem : xs[j.val] ∈ xs := List.getElem_mem j.isLt
          have hne : xs[j.val] ≠ x := fun h => hx xs[j.val] hmem h.symm
          change (if xs[j.val] = x then s 0 else liftSizes xs (fun r => s r.succ) xs[j.val]) = s j.succ
          simp only [hne, ↓reduceIte]
          exact liftSizes_apply xs hxs (fun r => s r.succ) j

private theorem liftSizes_not_mem {k : Nat} :
    ∀ (xs : List (Fin k)) (s : Fin xs.length → Nat) (i : Fin k),
      (∀ y, y ∈ xs → i ≠ y) → liftSizes xs s i = 0
  | [], _, _, _ => rfl
  | y :: ys, s, i, hnot => by
      have hiy : i ≠ y := hnot y List.mem_cons_self
      simp only [liftSizes, liftSizes.go, hiy, ↓reduceIte]
      exact liftSizes_not_mem ys (fun j => s j.succ) i (fun z hz => hnot z (List.mem_cons_of_mem y hz))

private theorem finSum_liftSizes {k : Nat} :
    ∀ (xs : List (Fin k)), NoDup xs →
      ∀ (s : Fin xs.length → Nat),
        finSum (liftSizes xs s) = finSum s
  | [], _, _ => by
      simp only [liftSizes, liftSizes.go, finSum]
      exact finSum_zero k
  | x :: xs, ⟨hx, hxs⟩, s => by
      have hdecomp :
          liftSizes (x :: xs) s =
          fun i => probeSingle x (s 0) i + liftSizes xs (fun j => s j.succ) i := by
        funext i
        simp only [liftSizes, liftSizes.go, probeSingle]
        by_cases hix : i = x
        · subst hix
          have hzero : liftSizes xs (fun j => s j.succ) i = 0 :=
            liftSizes_not_mem xs (fun j => s j.succ) i hx
          simp only [↓reduceIte]
          simp only [liftSizes] at hzero
          rw [hzero, Nat.add_zero]
          rfl
        · simp only [hix, ↓reduceIte, Nat.zero_add]
      rw [hdecomp, finSum_add, finSum_probeSingle, finSum_liftSizes xs hxs (fun j => s j.succ)]
      rfl

/-- Restriction of a valid multi-arena layout to any single arena `r` is a valid single-arena layout. -/
private theorem restrictArena_valid {k p M : Nat} {L : MultiArenaLayout k p}
    (hvalid : ValidMultiLayout L M) (r : Fin p) :
    ValidSingleLayout (restrictArena L r) M := by
  intro s hs
  let members := arenaMembers L r
  have hnd : NoDup members := arenaMembers_noDup L r
  let lifted := liftSizes members s
  have hsum : finSum lifted ≤ M := by
    unfold lifted
    rw [finSum_liftSizes members hnd s]
    exact hs
  have hv := hvalid lifted hsum
  refine ⟨?_, ?_⟩
  · intro idx
    have hb := hv.1 (members[idx.val])
    have har : L.arena (members[idx.val]) = r := arenaMembers_arena L r (List.getElem_mem idx.isLt)
    have hval : lifted (members[idx.val]) = s idx := liftSizes_apply members hnd s idx
    rw [har, hval] at hb
    exact hb
  · intro i j hne
    have hneMem : members[i.val] ≠ members[j.val] :=
      fun heq => hne (noDup_getElem_inj members hnd i j heq)
    have hari : L.arena (members[i.val]) = r := arenaMembers_arena L r (List.getElem_mem i.isLt)
    have harj : L.arena (members[j.val]) = r := arenaMembers_arena L r (List.getElem_mem j.isLt)
    have hd := hv.2 (members[i.val]) (members[j.val]) hneMem (hari.trans harj.symm)
    have hvi : lifted (members[i.val]) = s i := liftSizes_apply members hnd s i
    have hvj : lifted (members[j.val]) = s j := liftSizes_apply members hnd s j
    rw [hvi, hvj] at hd
    exact hd

/-- Counting partition lemma: the sizes of `arenaMembers L r` over all `r : Fin p` sum to `k`. -/
private theorem sum_filter_eq_length {α : Type} :
    ∀ (p : Nat) (f : α → Fin p) (xs : List α),
      finSum (fun r : Fin p => (xs.filter (fun x => decide (f x = r))).length) = xs.length
  | 0, f, [] => rfl
  | 0, f, x :: _ => Fin.elim0 (f x)
  | p + 1, f, [] => by
      simp only [List.filter_nil, List.length_nil]
      exact finSum_zero (p + 1)
  | p + 1, f, x :: xs => by
      have hstep :
          (fun r : Fin (p + 1) =>
            ((x :: xs).filter (fun y => decide (f y = r))).length) =
          (fun r : Fin (p + 1) =>
            probeSingle (f x) 1 r + (xs.filter (fun y => decide (f y = r))).length) := by
        funext r
        simp only [List.filter_cons, probeSingle]
        by_cases h : f x = r
        · subst h
          simp only [decide_true, ↓reduceIte, List.length_cons]
          omega
        · have hne : r ≠ f x := fun heq => h heq.symm
          have hdec : decide (f x = r) = false := decide_eq_false h
          simp only [hdec, hne, ↓reduceIte, Nat.zero_add]
          rfl
      rw [hstep, finSum_add, finSum_probeSingle, sum_filter_eq_length (p + 1) f xs]
      simp only [List.length_cons]
      omega

private theorem sum_arenaMembers_length {k p : Nat} (L : MultiArenaLayout k p) :
    finSum (fun r : Fin p => (arenaMembers L r).length) = k := by
  unfold arenaMembers
  rw [sum_filter_eq_length p L.arena (allFins k), allFins_length]

private theorem exactSingleOpt_finSum_le {p M : Nat} (hM : 2 ≤ M) (counts : Fin p → Nat) :
    exactSingleOpt (finSum counts) M ≤ finSum (fun r => exactSingleOpt (counts r) M) := by
  induction p with
  | zero => simp [finSum, exactSingleOpt]
  | succ n ih =>
      simp only [finSum]
      have h1 := exactSingleOpt_superadditive (counts 0)
        (finSum (fun r => counts r.succ)) M hM
      have h2 := ih (fun r => counts r.succ)
      omega

/-- **Theorem C (Exact Global Form, `conservation_global_exact_lower_bound`)**:
    For ANY partition of `k` arrays across `p` disjoint arenas, ANY fixed anchors, and ANY
    growth directions valid under `∑ s_i ≤ M` (`M ≥ 2`), total RAM satisfies:
    `exactSingleOpt k M ≤ finSum L.cap`.
    Together with Theorem A (`((k + 1) / 2) * M`), this proves bipolar lane pairing is
    globally optimal to **0 bytes** for every even `k` and `k = 1`, and within **1 byte**
    for every odd `k ≥ 3`! -/
theorem conservation_global_exact_lower_bound {k p M : Nat} (hM : 2 ≤ M)
    (L : MultiArenaLayout k p) (hvalid : ValidMultiLayout L M) :
    exactSingleOpt k M ≤ finSum L.cap := by
  have hper : ∀ r : Fin p, exactSingleOpt (arenaMembers L r).length M ≤ L.cap r := fun r =>
    conservation_single_arena_exact_lower_bound hM (restrictArena L r) (restrictArena_valid hvalid r)
  have hsum1 :
      finSum (fun r : Fin p => exactSingleOpt (arenaMembers L r).length M) ≤ finSum L.cap :=
    finSum_le_finSum _ _ hper
  have hsum2 :
      exactSingleOpt (finSum (fun r : Fin p => (arenaMembers L r).length)) M ≤
      finSum (fun r : Fin p => exactSingleOpt (arenaMembers L r).length M) :=
    exactSingleOpt_finSum_le hM (fun r => (arenaMembers L r).length)
  rw [sum_arenaMembers_length L] at hsum2
  exact Nat.le_trans hsum2 hsum1

/-- **Theorem C (`conservation_global_lower_bound`)**:
    For ANY multi-arena fixed-anchor layout of `k` arrays valid under `∑ s_i ≤ M` (`M ≥ 2`):
    `((k + 1) / 2) * (M - 1) ≤ finSum L.cap`, matching Theorem A (`((k + 1) / 2) * M`)
    within at most `(k + 1) / 2` units (and within at most 1 unit via `exactSingleOpt k M`)! -/
theorem conservation_global_lower_bound {k p M : Nat} (hM : 2 ≤ M)
    (L : MultiArenaLayout k p) (hvalid : ValidMultiLayout L M) :
    ((k + 1) / 2) * (M - 1) ≤ finSum L.cap :=
  Nat.le_trans (ceil_half_pred_le_exactSingleOpt k M)
    (conservation_global_exact_lower_bound hM L hvalid)

-- ============================================================================
-- 8. Theorem D: General Pairwise AARA Weighted Matching RAM Formula
-- ============================================================================

/-- Sum of a `List Nat`. -/
def listSum : List Nat → Nat
  | []      => 0
  | x :: xs => x + listSum xs

/-- Pairwise bipolar RAM saving from pairing `u` and `v` with joint peak `Mpair u v`:
    `w(u, v) = B(u) + B(v) - Mpair(u, v)`. -/
def pairSaving {α : Type} (B : α → Nat) (Mpair : α → α → Nat) (u v : α) : Nat :=
  B u + B v - Mpair u v

/-- A pairing/matching of vertices into matched pairs and unmatched singletons. -/
structure BipolarMatching (α : Type) where
  matched   : List (α × α)
  unmatched : List α

/-- Total RAM of a bipolar matching: each matched pair `(u, v)` allocates `Mpair u v`,
    each unmatched array `u` allocates `B u`. -/
def totalMatchedRAM {α : Type} (B : α → Nat) (Mpair : α → α → Nat)
    (m : BipolarMatching α) : Nat :=
  listSum (m.matched.map (fun p => Mpair p.1 p.2)) + listSum (m.unmatched.map B)

/-- Total naive static RAM of all vertices covered by matching `m`: `∑ B_i`. -/
def totalNaiveRAM {α : Type} (B : α → Nat) (m : BipolarMatching α) : Nat :=
  listSum (m.matched.map (fun p => B p.1 + B p.2)) + listSum (m.unmatched.map B)

/-- Total matching weight (RAM savings): `∑ w(u, v)` over matched pairs. -/
def totalMatchingSavings {α : Type} (B : α → Nat) (Mpair : α → α → Nat)
    (m : BipolarMatching α) : Nat :=
  listSum (m.matched.map (fun p => pairSaving B Mpair p.1 p.2))

private theorem listSum_matched_add {α : Type} (B : α → Nat) (Mpair : α → α → Nat) :
    ∀ pairs : List (α × α),
      (∀ p, p ∈ pairs → Mpair p.1 p.2 ≤ B p.1 + B p.2) →
      listSum (pairs.map (fun p => Mpair p.1 p.2)) +
      listSum (pairs.map (fun p => pairSaving B Mpair p.1 p.2)) =
      listSum (pairs.map (fun p => B p.1 + B p.2))
  | [], _ => rfl
  | (u, v) :: rest, hle => by
      have hhead : Mpair u v ≤ B u + B v := hle (u, v) List.mem_cons_self
      have htail := listSum_matched_add B Mpair rest (fun p hp => hle p (List.mem_cons_of_mem _ hp))
      simp only [List.map_cons, listSum]
      have hhead' : Mpair u v + pairSaving B Mpair u v = B u + B v := by
        unfold pairSaving
        omega
      omega

/-- **Theorem D (`weighted_matching_ram_formula`)**:
    For general pairwise AARA joint peaks `Mpair u v ≤ B u + B v` with savings
    `w(u, v) = B u + B v - Mpair u v`:
    1. `totalMatchedRAM B Mpair m + totalMatchingSavings B Mpair m = totalNaiveRAM B m`,
    2. `totalMatchedRAM B Mpair m = totalNaiveRAM B m - totalMatchingSavings B Mpair m`. -/
theorem weighted_matching_ram_formula {α : Type} (B : α → Nat) (Mpair : α → α → Nat)
    (m : BipolarMatching α)
    (hjoint : ∀ p, p ∈ m.matched → Mpair p.1 p.2 ≤ B p.1 + B p.2) :
    totalMatchedRAM B Mpair m + totalMatchingSavings B Mpair m = totalNaiveRAM B m ∧
    totalMatchedRAM B Mpair m = totalNaiveRAM B m - totalMatchingSavings B Mpair m := by
  have hsum := listSum_matched_add B Mpair m.matched hjoint
  unfold totalMatchedRAM totalMatchingSavings totalNaiveRAM
  constructor
  · omega
  · omega

/-- **Corollary (`max_weight_matching_minimizes_ram`)**:
    Between ANY two matchings `m1`, `m2` covering the same vertex set (`totalNaiveRAM B m1 = totalNaiveRAM B m2`),
    `m1` achieves less-or-equal total RAM if and only if `m1` has greater-or-equal
    matching weight `totalMatchingSavings`. Thus maximum-weight matching minimizes
    total non-relocating bipolar RAM! -/
theorem max_weight_matching_minimizes_ram {α : Type} (B : α → Nat) (Mpair : α → α → Nat)
    (m1 m2 : BipolarMatching α)
    (hjoint1 : ∀ p, p ∈ m1.matched → Mpair p.1 p.2 ≤ B p.1 + B p.2)
    (hjoint2 : ∀ p, p ∈ m2.matched → Mpair p.1 p.2 ≤ B p.1 + B p.2)
    (hcover : totalNaiveRAM B m1 = totalNaiveRAM B m2) :
    totalMatchedRAM B Mpair m1 ≤ totalMatchedRAM B Mpair m2 ↔
    totalMatchingSavings B Mpair m2 ≤ totalMatchingSavings B Mpair m1 := by
  have h1 := (weighted_matching_ram_formula B Mpair m1 hjoint1).1
  have h2 := (weighted_matching_ram_formula B Mpair m2 hjoint2).1
  omega

/-- **Strict Corollary (`max_weight_matching_strictly_minimizes_ram`)**:
    Between ANY two matchings `m1`, `m2` covering the same vertex set, `m1` achieves
    strictly less total RAM if and only if `m1` has strictly greater matching weight. -/
theorem max_weight_matching_strictly_minimizes_ram {α : Type} (B : α → Nat) (Mpair : α → α → Nat)
    (m1 m2 : BipolarMatching α)
    (hjoint1 : ∀ p, p ∈ m1.matched → Mpair p.1 p.2 ≤ B p.1 + B p.2)
    (hjoint2 : ∀ p, p ∈ m2.matched → Mpair p.1 p.2 ≤ B p.1 + B p.2)
    (hcover : totalNaiveRAM B m1 = totalNaiveRAM B m2) :
    totalMatchedRAM B Mpair m1 < totalMatchedRAM B Mpair m2 ↔
    totalMatchingSavings B Mpair m2 < totalMatchingSavings B Mpair m1 := by
  have h1 := (weighted_matching_ram_formula B Mpair m1 hjoint1).1
  have h2 := (weighted_matching_ram_formula B Mpair m2 hjoint2).1
  omega

-- ============================================================================
-- 9. Axiom Audit (Strictly Standard Lean Core Axioms Only, Zero `sorryAx`)
-- ============================================================================

#print axioms conservation_bipolar_upper_bound
#print axioms conservation_single_arena_exact_lower_bound
#print axioms conservation_single_arena_lower_bound
#print axioms conservation_single_arena_exact_upper_bound
#print axioms conservation_global_exact_lower_bound
#print axioms conservation_global_lower_bound
#print axioms weighted_matching_ram_formula
#print axioms max_weight_matching_minimizes_ram
#print axioms max_weight_matching_strictly_minimizes_ram

#print axioms finSum_zero
#print axioms finSum_const
#print axioms finSum_ge_single
#print axioms finSum_ge_pair
#print axioms finSum_le_finSum
#print axioms finSum_add
#print axioms finSum_mul_right
#print axioms probeSingle_self
#print axioms finSum_probeSingle
#print axioms probePair_fst
#print axioms probePair_snd
#print axioms finSum_probePair
#print axioms ceil_half_pred_le_exactSingleOpt
#print axioms exactSingleOpt_superadditive

end ZcvidConservationMemoryOpt
