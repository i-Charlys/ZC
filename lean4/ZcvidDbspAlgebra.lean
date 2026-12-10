/-!
# ZcvidDbspAlgebra.lean — ZC 2.0 Algebraic DBSP, State Partition Conservation,
#                         and Snapshot/Diff/Patch Formal Proofs
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies the algebraic laws implemented in `csrc/zcvid_dbsp.h` and
`csrc/zcvid_table_state.h`:

1. **Abelian Groups & Z-Sets (`ZSet K := K → Int`)**:
   - Pointwise Z-Set Abelian group laws (`AbGroup (ZSet K)`).
2. **DBSP Stream Operators (`delay`, `differentiate`, `integrate`, `incremental`)**:
   - `dbsp_integrate_differentiate`: `∀ s t, integrate (differentiate s) t = s t`
   - `dbsp_differentiate_integrate`: `∀ d t, differentiate (integrate d) t = d t`
   - `dbsp_linear_incremental`: for any additive operator `L`,
     `differentiate (fun t => L (integrate d t)) t = L (d t)`
   - `dbsp_bilinear_leibniz_join`: for any bilinear operator `J` (additive in both args),
     `differentiate (fun t => J (integrate da t) (integrate db t)) t =`
     `J (da t) (delay (integrate db) t) + J (delay (integrate da) t) (db t) + J (da t) (db t)`
   - `dbsp_chain_rule`: `incremental (Q2 ∘ Q1) = incremental Q2 ∘ incremental Q1`
   - Concrete Z-Set equi-join bilinearity (`zsetJoin_bilinear`).
3. **State-Partitioned Table Conservation & First-Class Time (`ZcStateTable`)**:
   - `state_partition_transition_conserves_total`: O(1) swap-remove `moveState` between
     any two partitions strictly conserves total row count.
   - `snapshot_diff_patch_roundtrip`: `applyPatch s0 (diffState s0 s1) = s1`.
   - `snapshot_diff_self_empty` & `snapshot_apply_empty`.
-/

namespace ZcvidDbspAlgebra

/-! ## Section 1: Abelian Groups & Z-Sets -/

/-- Minimal standalone Abelian group typeclass in pure Lean 4 Core. -/
class AbGroup (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  add_neg_cancel : ∀ a : A, add a (neg a) = zero

instance [AbGroup A] : Zero A := ⟨AbGroup.zero⟩
instance [AbGroup A] : Add A := ⟨AbGroup.add⟩
instance [AbGroup A] : Neg A := ⟨AbGroup.neg⟩
instance [AbGroup A] : Sub A := ⟨fun a b => AbGroup.add a (AbGroup.neg b)⟩

theorem ab_add_assoc {A : Type} [AbGroup A] (a b c : A) :
    (a + b) + c = a + (b + c) :=
  AbGroup.add_assoc a b c

theorem ab_add_comm {A : Type} [AbGroup A] (a b : A) :
    a + b = b + a :=
  AbGroup.add_comm a b

theorem ab_zero_add {A : Type} [AbGroup A] (a : A) :
    (0 : A) + a = a :=
  AbGroup.zero_add a

theorem ab_add_zero {A : Type} [AbGroup A] (a : A) :
    a + (0 : A) = a := by
  rw [ab_add_comm, ab_zero_add]

theorem ab_add_neg_cancel {A : Type} [AbGroup A] (a : A) :
    a + (-a) = (0 : A) :=
  AbGroup.add_neg_cancel a

theorem ab_neg_add_cancel {A : Type} [AbGroup A] (a : A) :
    (-a) + a = (0 : A) := by
  rw [ab_add_comm, ab_add_neg_cancel]

theorem ab_sub_eq_add_neg {A : Type} [AbGroup A] (a b : A) :
    a - b = a + (-b) :=
  rfl

theorem ab_sub_zero {A : Type} [AbGroup A] (a : A) :
    a - (0 : A) = a := by
  have h0 : -(0 : A) = (0 : A) := by
    have h := ab_zero_add (-(0 : A))
    rw [ab_add_neg_cancel] at h
    exact h.symm
  rw [ab_sub_eq_add_neg, h0, ab_add_zero]

theorem ab_add_sub_cancel {A : Type} [AbGroup A] (a b : A) :
    (a + b) - b = a := by
  rw [ab_sub_eq_add_neg, ab_add_assoc, ab_add_neg_cancel, ab_add_zero]

theorem ab_sub_add_cancel {A : Type} [AbGroup A] (a b : A) :
    (a - b) + b = a := by
  rw [ab_sub_eq_add_neg, ab_add_assoc, ab_neg_add_cancel, ab_add_zero]

theorem ab_add_left_cancel {A : Type} [AbGroup A] {a b c : A} (h : a + b = a + c) :
    b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← ab_add_assoc, ← ab_add_assoc, ab_neg_add_cancel, ab_zero_add, ab_zero_add] at h1
  exact h1

theorem ab_neg_zero {A : Type} [AbGroup A] :
    -(0 : A) = (0 : A) := by
  have h := ab_zero_add (-(0 : A))
  rw [ab_add_neg_cancel] at h
  exact h.symm

theorem ab_neg_add {A : Type} [AbGroup A] (a b : A) :
    -(a + b) = (-a) + (-b) := by
  apply ab_add_left_cancel (a := a + b)
  rw [ab_add_neg_cancel]
  symm
  calc
    (a + b) + ((-a) + (-b)) = a + (b + ((-a) + (-b))) := ab_add_assoc _ _ _
    _ = a + (b + ((-b) + (-a))) := by rw [ab_add_comm (-a) (-b)]
    _ = a + ((b + (-b)) + (-a)) := by rw [← ab_add_assoc b (-b) (-a)]
    _ = a + ((0 : A) + (-a)) := by rw [ab_add_neg_cancel]
    _ = a + (-a) := by rw [ab_zero_add]
    _ = (0 : A) := ab_add_neg_cancel a

theorem ab_add_sub_cancel_left {A : Type} [AbGroup A] (a b : A) :
    (a + b) - a = b := by
  rw [ab_add_comm a b, ab_add_sub_cancel]

/-- Concrete Z-Set over key type `K`: finite-support maps modeled as `K → Int`. -/
abbrev ZSet (K : Type) := K → Int

instance : AbGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg

instance (K : Type) : AbGroup (ZSet K) where
  zero := fun _ => 0
  add := fun f g k => f k + g k
  neg := fun f k => -f k
  add_assoc := by
    intro a b c
    funext k
    exact Int.add_assoc (a k) (b k) (c k)
  add_comm := by
    intro a b
    funext k
    exact Int.add_comm (a k) (b k)
  zero_add := by
    intro a
    funext k
    exact Int.zero_add (a k)
  add_neg_cancel := by
    intro a
    funext k
    exact Int.add_right_neg (a k)

/-! ## Section 2: DBSP Stream Operators (`delay`, `differentiate`, `integrate`, `incremental`) -/

/-- Infinite discrete-time stream `Nat → A`. -/
abbrev Stream (A : Type) := Nat → A

/-- Unit delay operator `z⁻¹`: returns `0` at `t = 0` and `s (t - 1)` at `t > 0`. -/
def delay {A : Type} [AbGroup A] (s : Stream A) : Stream A
  | 0 => 0
  | t + 1 => s t

/-- Differentiation operator `D(s)_t = s_t - z⁻¹(s)_t`. -/
def differentiate {A : Type} [AbGroup A] (s : Stream A) : Stream A :=
  fun t => s t - delay s t

/-- Integration operator `I(d)_t = ∑_{k ≤ t} d_k`. -/
def integrate {A : Type} [AbGroup A] (d : Stream A) : Stream A
  | 0 => d 0
  | t + 1 => integrate d t + d (t + 1)

/-- Incrementalization operator `Q^Δ = D ∘ Q ∘ I`. -/
def incremental {A B : Type} [AbGroup A] [AbGroup B]
    (Q : Stream A → Stream B) : Stream A → Stream B :=
  fun d => differentiate (Q (integrate d))

/-- Pointwise lifting of a stateless operator `f : A → B` to streams. -/
def lift {A B : Type} (f : A → B) (s : Stream A) : Stream B :=
  fun t => f (s t)

/-- Fundamental recurrence: `integrate d t = delay (integrate d) t + d t`. -/
theorem integrate_eq_delay_add {A : Type} [AbGroup A] (d : Stream A) (t : Nat) :
    integrate d t = delay (integrate d) t + d t := by
  cases t with
  | zero =>
    simp only [integrate, delay]
    exact (ab_zero_add (d 0)).symm
  | succ k =>
    simp only [integrate, delay]

/-! ### Theorem 1: `dbsp_integrate_differentiate` — `I(D(s)) = s` -/

theorem dbsp_integrate_differentiate {A : Type} [AbGroup A]
    (s : Stream A) (t : Nat) :
    integrate (differentiate s) t = s t := by
  induction t with
  | zero =>
    simp only [integrate, differentiate, delay]
    exact ab_sub_zero (s 0)
  | succ k ih =>
    simp only [integrate, differentiate, delay]
    rw [ih, ab_add_comm, ab_sub_add_cancel]

theorem dbsp_integrate_differentiate_stream {A : Type} [AbGroup A]
    (s : Stream A) :
    integrate (differentiate s) = s := by
  funext t
  exact dbsp_integrate_differentiate s t

/-! ### Theorem 2: `dbsp_differentiate_integrate` — `D(I(d)) = d` -/

theorem dbsp_differentiate_integrate {A : Type} [AbGroup A]
    (d : Stream A) (t : Nat) :
    differentiate (integrate d) t = d t := by
  cases t with
  | zero =>
    simp only [differentiate, integrate, delay]
    exact ab_sub_zero (d 0)
  | succ k =>
    simp only [differentiate, integrate, delay]
    exact ab_add_sub_cancel_left (integrate d k) (d (k + 1))

theorem dbsp_differentiate_integrate_stream {A : Type} [AbGroup A]
    (d : Stream A) :
    differentiate (integrate d) = d := by
  funext t
  exact dbsp_differentiate_integrate d t

/-! ### Theorem 3: `dbsp_linear_incremental` — `L^Δ(Δx) = L(Δx)` for additive `L` -/

/-- Additive (group-homomorphic) operator predicate. -/
def IsAdditive {A B : Type} [AbGroup A] [AbGroup B] (L : A → B) : Prop :=
  ∀ x y : A, L (x + y) = L x + L y

theorem additive_map_zero {A B : Type} [AbGroup A] [AbGroup B]
    {L : A → B} (hL : IsAdditive L) :
    L (0 : A) = (0 : B) := by
  have h1 : L (0 : A) + L (0 : A) = L (0 : A) + (0 : B) := by
    calc
      L (0 : A) + L (0 : A) = L ((0 : A) + (0 : A)) := (hL 0 0).symm
      _ = L (0 : A) := by rw [ab_zero_add]
      _ = L (0 : A) + (0 : B) := (ab_add_zero _).symm
  exact ab_add_left_cancel h1

theorem dbsp_linear_incremental {A B : Type} [AbGroup A] [AbGroup B]
    (L : A → B) (hL : IsAdditive L) (d : Stream A) (t : Nat) :
    differentiate (fun k => L (integrate d k)) t = L (d t) := by
  cases t with
  | zero =>
    simp only [differentiate, integrate, delay]
    exact ab_sub_zero (L (d 0))
  | succ k =>
    simp only [differentiate, integrate, delay]
    rw [hL (integrate d k) (d (k + 1))]
    exact ab_add_sub_cancel_left (L (integrate d k)) (L (d (k + 1)))

theorem dbsp_linear_incremental_stream {A B : Type} [AbGroup A] [AbGroup B]
    (L : A → B) (hL : IsAdditive L) (d : Stream A) :
    incremental (lift L) d = lift L d := by
  funext t
  exact dbsp_linear_incremental L hL d t

/-! ### Theorem 4: `dbsp_bilinear_leibniz_join` — Exact Leibniz Product Rule -/

/-- Bilinear operator predicate (additive in both arguments). -/
def IsBilinear {A B C : Type} [AbGroup A] [AbGroup B] [AbGroup C]
    (J : A → B → C) : Prop :=
  (∀ a1 a2 b, J (a1 + a2) b = J a1 b + J a2 b) ∧
  (∀ a b1 b2, J a (b1 + b2) = J a b1 + J a b2)

theorem bilinear_zero_left {A B C : Type} [AbGroup A] [AbGroup B] [AbGroup C]
    {J : A → B → C} (hJ : IsBilinear J) (b : B) :
    J (0 : A) b = (0 : C) := by
  exact additive_map_zero (L := fun a => J a b) (fun x y => hJ.1 x y b)

theorem bilinear_zero_right {A B C : Type} [AbGroup A] [AbGroup B] [AbGroup C]
    {J : A → B → C} (hJ : IsBilinear J) (a : A) :
    J a (0 : B) = (0 : C) := by
  exact additive_map_zero (L := fun b => J a b) (fun x y => hJ.2 a x y)

/-- Exact DBSP Bilinear Leibniz Rule:
    `(A ⋈ B)^Δ_t = (ΔA_t ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB_t) + (ΔA_t ⋈ ΔB_t)`. -/
theorem dbsp_bilinear_leibniz_join {A B C : Type} [AbGroup A] [AbGroup B] [AbGroup C]
    (J : A → B → C) (hJ : IsBilinear J)
    (da : Stream A) (db : Stream B) (t : Nat) :
    differentiate (fun k => J (integrate da k) (integrate db k)) t =
      J (da t) (delay (integrate db) t) +
      J (delay (integrate da) t) (db t) +
      J (da t) (db t) := by
  cases t with
  | zero =>
    simp only [differentiate, integrate, delay]
    rw [ab_sub_zero, bilinear_zero_right hJ, bilinear_zero_left hJ,
        ab_zero_add, ab_zero_add]
  | succ k =>
    simp only [differentiate, integrate, delay]
    have h_expand :
        J (integrate da k + da (k + 1)) (integrate db k + db (k + 1)) =
        J (integrate da k) (integrate db k) +
          (J (da (k + 1)) (integrate db k) +
           J (integrate da k) (db (k + 1)) +
           J (da (k + 1)) (db (k + 1))) := by
      rw [hJ.1 (integrate da k) (da (k + 1)) (integrate db k + db (k + 1))]
      rw [hJ.2 (integrate da k) (integrate db k) (db (k + 1))]
      rw [hJ.2 (da (k + 1)) (integrate db k) (db (k + 1))]
      let x := J (integrate da k) (integrate db k)
      let y := J (integrate da k) (db (k + 1))
      let z := J (da (k + 1)) (integrate db k)
      let w := J (da (k + 1)) (db (k + 1))
      change (x + y) + (z + w) = x + ((z + y) + w)
      calc
        (x + y) + (z + w) = x + (y + (z + w)) := ab_add_assoc x y (z + w)
        _ = x + ((y + z) + w) := by rw [← ab_add_assoc y z w]
        _ = x + ((z + y) + w) := by rw [ab_add_comm y z]
    rw [h_expand, ab_add_sub_cancel_left]

/-- Concrete Z-Set Equi-Join on `(join_key, row_a)` and `(join_key, row_b)`. -/
def zsetEquiJoin {K RA RB : Type} (a : ZSet (K × RA)) (b : ZSet (K × RB)) :
    ZSet (K × RA × RB) :=
  fun ⟨k, ra, rb⟩ => a (k, ra) * b (k, rb)

theorem zsetEquiJoin_bilinear {K RA RB : Type} :
    IsBilinear (@zsetEquiJoin K RA RB) := by
  constructor
  · intro a1 a2 b
    funext ⟨k, ra, rb⟩
    exact Int.add_mul (a1 (k, ra)) (a2 (k, ra)) (b (k, rb))
  · intro a b1 b2
    funext ⟨k, ra, rb⟩
    exact Int.mul_add (a (k, ra)) (b1 (k, rb)) (b2 (k, rb))

/-! ### Theorem 5: `dbsp_chain_rule` — `(Q2 ∘ Q1)^Δ = Q2^Δ ∘ Q1^Δ` -/

theorem dbsp_chain_rule {A B C : Type} [AbGroup A] [AbGroup B] [AbGroup C]
    (Q1 : Stream A → Stream B) (Q2 : Stream B → Stream C) :
    incremental (fun s => Q2 (Q1 s)) = fun d => incremental Q2 (incremental Q1 d) := by
  funext d
  unfold incremental
  rw [dbsp_integrate_differentiate_stream (Q1 (integrate d))]

/-! ## Section 3: State-Partitioned Table Conservation & Snapshot/Diff/Patch Roundtrip -/

/-- Total row count summed across partitions `0 .. n-1`. -/
def totalRows : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, counts => totalRows n counts + counts n

/-- O(1) state partition transition `src -> dst` mirroring `zc_table_move_state`. -/
def moveState (counts : Nat → Nat) (src dst : Nat) : Nat → Nat :=
  fun s =>
    if src = dst then counts s
    else if s = src then counts s - 1
    else if s = dst then counts s + 1
    else counts s

theorem totalRows_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    totalRows n f = totalRows n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold totalRows
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem totalRows_update_add (n idx : Nat) (counts : Nat → Nat) (h : idx < n) :
    totalRows n (fun s => if s = idx then counts s + 1 else counts s) =
      totalRows n counts + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold totalRows
    dsimp only
    by_cases heq : k = idx
    · subst heq
      have h_eq :
          totalRows k (fun s => if s = k then counts s + 1 else counts s) =
            totalRows k counts :=
        totalRows_congr k _ _ (fun i hi => by
          have hne : i ≠ k := by omega
          simp [hne])
      simp [h_eq]
      omega
    · have hlt : idx < k := by omega
      simp [heq, ih hlt]
      omega

theorem totalRows_update_sub (n idx : Nat) (counts : Nat → Nat)
    (h : idx < n) (hpos : counts idx > 0) :
    totalRows n (fun s => if s = idx then counts s - 1 else counts s) + 1 =
      totalRows n counts := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold totalRows
    dsimp only
    by_cases heq : k = idx
    · subst heq
      have h_eq :
          totalRows k (fun s => if s = k then counts s - 1 else counts s) =
            totalRows k counts :=
        totalRows_congr k _ _ (fun i hi => by
          have hne : i ≠ k := by omega
          simp [hne])
      simp [h_eq]
      omega
    · have hlt : idx < k := by omega
      have hrec := ih hlt
      simp [heq]
      omega

/-- Theorem 6a: Moving a row from state partition `src` to `dst` strictly conserves
    total live rows across all `n` partitions. -/
theorem state_partition_transition_conserves_total
    (n : Nat) (counts : Nat → Nat) (src dst : Nat)
    (hsrc : src < n) (hdst : dst < n) (hpos : counts src > 0) :
    totalRows n (moveState counts src dst) = totalRows n counts := by
  by_cases hsame : src = dst
  · have hfn : moveState counts src dst = counts := by
      funext s
      unfold moveState
      simp [hsame]
    rw [hfn]
  · let mid : Nat → Nat := fun s => if s = src then counts s - 1 else counts s
    have hstep : moveState counts src dst =
        (fun s => if s = dst then mid s + 1 else mid s) := by
      funext s
      unfold moveState
      dsimp only [mid]
      by_cases hs : s = src
      · subst hs
        simp [hsame]
      · by_cases hd : s = dst
        · subst hd
          simp [hsame, hs]
        · simp [hsame, hs, hd]
    rw [hstep, totalRows_update_add n dst mid hdst]
    exact totalRows_update_sub n src counts hsrc hpos

/-- Exact sparse delta patch between two snapshots `s0` and `s1`. -/
def diffState {K V : Type} [DecidableEq V] (s0 s1 : K → V) : K → Option V :=
  fun k => if s0 k = s1 k then none else some (s1 k)

/-- Apply a sparse delta patch to a base snapshot `s0`. -/
def applyPatch {K V : Type} (s0 : K → V) (p : K → Option V) : K → V :=
  fun k =>
    match p k with
    | none => s0 k
    | some v => v

/-- Theorem 6b: Exact Snapshot/Diff/Patch Roundtrip (`applyPatch s0 (diffState s0 s1) = s1`). -/
theorem snapshot_diff_patch_roundtrip {K V : Type} [DecidableEq V]
    (s0 s1 : K → V) :
    applyPatch s0 (diffState s0 s1) = s1 := by
  funext k
  unfold applyPatch diffState
  by_cases h : s0 k = s1 k
  · simp [h]
  · simp [h]

theorem snapshot_diff_self_empty {K V : Type} [DecidableEq V] (s0 : K → V) :
    diffState s0 s0 = fun _ => none := by
  funext k
  unfold diffState
  simp

theorem snapshot_apply_empty {K V : Type} (s0 : K → V) :
    applyPatch s0 (fun _ => none) = s0 := by
  funext k
  rfl

end ZcvidDbspAlgebra

#print axioms ZcvidDbspAlgebra.dbsp_integrate_differentiate
#print axioms ZcvidDbspAlgebra.dbsp_differentiate_integrate
#print axioms ZcvidDbspAlgebra.dbsp_linear_incremental
#print axioms ZcvidDbspAlgebra.dbsp_bilinear_leibniz_join
#print axioms ZcvidDbspAlgebra.zsetEquiJoin_bilinear
#print axioms ZcvidDbspAlgebra.dbsp_chain_rule
#print axioms ZcvidDbspAlgebra.state_partition_transition_conserves_total
#print axioms ZcvidDbspAlgebra.snapshot_diff_patch_roundtrip
#print axioms ZcvidDbspAlgebra.snapshot_diff_self_empty
#print axioms ZcvidDbspAlgebra.snapshot_apply_empty
#print axioms ZcvidDbspAlgebra.ab_add_assoc
#print axioms ZcvidDbspAlgebra.ab_add_comm
#print axioms ZcvidDbspAlgebra.ab_zero_add
#print axioms ZcvidDbspAlgebra.ab_add_zero
#print axioms ZcvidDbspAlgebra.ab_add_neg_cancel
#print axioms ZcvidDbspAlgebra.ab_neg_add_cancel
#print axioms ZcvidDbspAlgebra.ab_sub_eq_add_neg
#print axioms ZcvidDbspAlgebra.ab_sub_zero
#print axioms ZcvidDbspAlgebra.ab_add_sub_cancel
#print axioms ZcvidDbspAlgebra.ab_sub_add_cancel
#print axioms ZcvidDbspAlgebra.ab_add_left_cancel
#print axioms ZcvidDbspAlgebra.ab_neg_zero
#print axioms ZcvidDbspAlgebra.ab_neg_add
#print axioms ZcvidDbspAlgebra.ab_add_sub_cancel_left
#print axioms ZcvidDbspAlgebra.integrate_eq_delay_add
#print axioms ZcvidDbspAlgebra.dbsp_integrate_differentiate_stream
#print axioms ZcvidDbspAlgebra.dbsp_differentiate_integrate_stream
#print axioms ZcvidDbspAlgebra.additive_map_zero
#print axioms ZcvidDbspAlgebra.dbsp_linear_incremental_stream
#print axioms ZcvidDbspAlgebra.bilinear_zero_left
#print axioms ZcvidDbspAlgebra.bilinear_zero_right
#print axioms ZcvidDbspAlgebra.totalRows_congr
#print axioms ZcvidDbspAlgebra.totalRows_update_add
#print axioms ZcvidDbspAlgebra.totalRows_update_sub
