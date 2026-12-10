/-!
# ZC Certified E-Graph Optimization: Bramble/Chip-Firing Dispatcher & Cyclic `μ`-Calculus LFP (`ZcvidEgraphBrambleMuCert.lean`)

Pure Lean 4.36.0 Core (`Init` only — 0 imports, 0 Mathlib, 0 `sorry`, 0 `native_decide`,
`-DwarningAsError=true`, axioms strictly within `{propext, Classical.choice, Quot.sound}`).

Formalizes the exact mathematical soundness of ZC's compiler E-graph optimizer
(`zclang/egraph_opt.py` and `zclang/loop_fusion.py`), transferring Cross-Domain Bridges 04 and 08:
1. **Certified Bramble / Tree Decomposition & Chip-Firing Gonality Dispatcher (Bridge 04)**:
   - Exact Seymour–Thomas lower bound (`bramble_hits_some_bag`, `bramble_order_le_width_succ`,
     `bramble_order_le_width_plus_one`): every valid tree decomposition `td` of `G` and every
     bramble `ℬ` satisfy `order(ℬ) ≤ width(td) + 1`.
   - Exact integer chip-firing boundary-cut bound (`legal_fire_boundary_le_deg`,
     `chip_sweep_bounds_bramble_order`): any degree-`k` legal chip-firing sweep bounds every
     bramble order by `k + 1`.
   - Certified compiler dispatcher (`EGraphDispatch`, `mk_useTreewidthDP`, `mk_fallbackILP`)
     with concrete `K₄` bramble order-4 witness (`k4_bramble_order_4`), 4-ary E-node bipartite
     star treewidth-1 witness (`star4TD_valid`, `star4_bramble_order_le_2`), and the primal
     clique-expansion gap (`primal_clique_expansion_gap`).
2. **Cyclic E-Graph Monotone `μ`-Calculus / Bellman LFP Extraction (Bridge 08)**:
   - Monotonicity & antitone convergence (`bellman_monotone`, `lfpIter_antitone`).
   - Sound strictly-acyclic term extraction (`lfp_extracts_acyclic_term`), bounded-depth
     optimality (`lfp_cost_le_every_acyclic_term`), cycle-excision depth pruning
     (`eterm_prune_depth_le_n`), global arbitrary-depth optimality (`lfpIter_n_globally_optimal`),
     and exact finite stabilization in `≤ |E-classes|` rounds (`lfpIter_stabilizes_at_n`).
   - Concrete cyclic ZC algebraic E-graph witness (`zcAlgCyclicEGraph`,
     `zc_alg_cyclic_egraph_lfp_exact`) with simultaneous self-cycles `a + 0 ↔ a`, `(a + b) + 0 ↔ a + b`
     and commutativity `a + b ↔ b + a`.
3. **Quantitative Amortized Forward Simulation (Bridge 08)**:
   - Multi-step potential telescoping (`amortized_forward_simulation_star`,
     `amortized_zero_init_potential`): `C_actual + Φ(s_k, t_k) ≤ Φ(s_0, t_0) + A_amortized`.
   - Concrete ZC E-graph union-find/add-node amortized simulation witness
     (`egraphMergeSim`, `egraph_merge_amortized_bound`) matching `zclang/egraph_opt.py`.
-/

namespace ZcvidEgraphBrambleMuCert

/-! ## Section 1: Finite Simple Graphs, Brambles & Tree Decomposition Lower Bound (Bridge 04) -/

/-- Finite loopless undirected simple graph on `Fin n`. -/
structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Vertex subset represented as a Boolean indicator on `Fin n`. -/
abbrev VSet (n : Nat) := Fin n → Bool

def cardV {n : Nat} (S : VSet n) : Nat :=
  ((List.finRange n).filter S).length

theorem cardV_le {n : Nat} {A B : VSet n} (hsub : ∀ v, A v = true → B v = true) :
    cardV A ≤ cardV B := by
  simp only [cardV]
  have haux : ∀ (L : List (Fin n)), (L.filter A).length ≤ (L.filter B).length := by
    intro L
    induction L with
    | nil => simp
    | cons v vs ih =>
      simp only [List.filter_cons]
      cases hA : A v with
      | false =>
        cases hB : B v <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
      | true =>
        have hB : B v = true := hsub v hA
        simp only [hB, ite_true, List.length_cons]
        omega
  exact haux (List.finRange n)

/-- Reachability inside vertex subset `A` of `G`. -/
inductive PathIn {n : Nat} (G : SGraph n) (A : VSet n) : Fin n → Fin n → Prop where
  | refl {u : Fin n} (hu : A u = true) : PathIn G A u u
  | step {u v w : Fin n} (hu : A u = true) (huv : G.adj u v = true) (hp : PathIn G A v w) :
      PathIn G A u w

/-- A subset `A` is connected in `G` if it is nonempty and every pair is connected inside `A`. -/
def IsConnected {n : Nat} (G : SGraph n) (A : VSet n) : Prop :=
  (∃ u, A u = true) ∧ (∀ u v, A u = true → A v = true → PathIn G A u v)

/-- Two vertex subsets touch in `G` if they overlap or share a crossing edge. -/
def Touches {n : Nat} (G : SGraph n) (A B : VSet n) : Prop :=
  (∃ u, A u = true ∧ B u = true) ∨ (∃ u v, A u = true ∧ B v = true ∧ G.adj u v = true)

/-- A bramble of `G`: a finite family of connected pairwise-touching subsets. -/
structure Bramble {n : Nat} (G : SGraph n) where
  sets : List (VSet n)
  conn : ∀ A ∈ sets, IsConnected G A
  touch : ∀ A ∈ sets, ∀ B ∈ sets, Touches G A B

/-- `H` hits bramble `ℬ` if `H` intersects every member `A ∈ ℬ.sets`. -/
def IsHittingSet {n : Nat} {G : SGraph n} (ℬ : Bramble G) (H : VSet n) : Prop :=
  ∀ A ∈ ℬ.sets, ∃ v : Fin n, A v = true ∧ H v = true

/-- Bramble order is at least `k`: every hitting set has cardinality `≥ k`. -/
def BrambleOrderGe {n : Nat} {G : SGraph n} (ℬ : Bramble G) (k : Nat) : Prop :=
  ∀ H : VSet n, IsHittingSet ℬ H → k ≤ cardV H

/-- Rooted tree of bags (`VSet n`). -/
inductive BagTree (n : Nat) where
  | node : VSet n → List (BagTree n) → BagTree n

namespace BagTree

inductive MemSubtree {n : Nat} (v : Fin n) : BagTree n → Prop where
  | here {B : VSet n} {cs : List (BagTree n)} (hB : B v = true) : MemSubtree v (node B cs)
  | child {B : VSet n} {cs : List (BagTree n)} {c : BagTree n}
      (hc : c ∈ cs) (hm : MemSubtree v c) : MemSubtree v (node B cs)

inductive SubtreeOf {n : Nat} : BagTree n → BagTree n → Prop where
  | refl (t : BagTree n) : SubtreeOf t t
  | child {s : BagTree n} {B : VSet n} {cs : List (BagTree n)} {c : BagTree n}
      (hc : c ∈ cs) (hs : SubtreeOf s c) : SubtreeOf s (node B cs)

theorem subtreeOf_trans {n : Nat} {s t u : BagTree n}
    (h1 : SubtreeOf s t) (h2 : SubtreeOf t u) : SubtreeOf s u := by
  induction h2 with
  | refl => exact h1
  | child hc _ ih => exact SubtreeOf.child hc ih

mutual
def allBags {n : Nat} : BagTree n → List (VSet n)
  | node B cs => B :: allBagsList cs

def allBagsList {n : Nat} : List (BagTree n) → List (VSet n)
  | [] => []
  | c :: cs => allBags c ++ allBagsList cs
end

mutual
def maxBagSize {n : Nat} : BagTree n → Nat
  | node B cs => max (cardV B) (maxBagSizeList cs)

def maxBagSizeList {n : Nat} : List (BagTree n) → Nat
  | [] => 0
  | c :: cs => max (maxBagSize c) (maxBagSizeList cs)
end

/-- Tree decomposition width: `maxBagSize - 1`. -/
def width {n : Nat} (t : BagTree n) : Nat := maxBagSize t - 1

theorem mem_allBags_of_child {n : Nat} {B : VSet n} {cs : List (BagTree n)} {c : BagTree n}
    (hc : c ∈ cs) {B' : VSet n} (hB' : B' ∈ allBags c) : B' ∈ allBags (node B cs) := by
  simp only [allBags, List.mem_cons]
  right
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    simp only [allBagsList, List.mem_append]
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact Or.inl hB'
    · exact Or.inr (ih hmem)

mutual
theorem mem_allBags_card_le {n : Nat} : ∀ (t : BagTree n) (B' : VSet n),
    B' ∈ allBags t → cardV B' ≤ maxBagSize t
  | node B cs, B', hB' => by
    simp only [allBags, List.mem_cons] at hB'
    simp only [maxBagSize]
    rcases hB' with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (mem_allBagsList_card_le cs B' hrest) (Nat.le_max_right _ _)

theorem mem_allBagsList_card_le {n : Nat} : ∀ (cs : List (BagTree n)) (B' : VSet n),
    B' ∈ allBagsList cs → cardV B' ≤ maxBagSizeList cs
  | [], _, h => by simp [allBagsList] at h
  | c :: cs, B', h => by
    simp only [allBagsList, List.mem_append] at h
    simp only [maxBagSizeList]
    rcases h with h1 | h2
    · exact Nat.le_trans (mem_allBags_card_le c B' h1) (Nat.le_max_left _ _)
    · exact Nat.le_trans (mem_allBagsList_card_le cs B' h2) (Nat.le_max_right _ _)
end

/-- Valid tree decomposition: vertex coverage, edge coverage, and running-intersection separation. -/
def ValidTreeDecomp {n : Nat} (G : SGraph n) (t : BagTree n) : Prop :=
  (∀ v : Fin n, MemSubtree v t) ∧
  (∀ u v : Fin n, G.adj u v = true → ∃ B ∈ allBags t, B u = true ∧ B v = true) ∧
  (∀ (s : BagTree n), SubtreeOf s t →
    match s with
    | node B cs =>
      (∀ c ∈ cs, ∀ u v : Fin n, MemSubtree u c → B u = false → G.adj u v = true → MemSubtree v c) ∧
      (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ u : Fin n, MemSubtree u c₁ → MemSubtree u c₂ → B u = true))

private theorem connected_stays_in_child {n : Nat} {G : SGraph n} {B : VSet n} {c : BagTree n}
    (hsep : ∀ u v : Fin n, MemSubtree u c → B u = false → G.adj u v = true → MemSubtree v c)
    {A : VSet n} (hAconn : IsConnected G A) (hdisj : ∀ v, A v = true → B v = false)
    {u₀ : Fin n} (hu₀A : A u₀ = true) (hu₀c : MemSubtree u₀ c) :
    ∀ v : Fin n, A v = true → MemSubtree v c := by
  intro v hvA
  have hpath := hAconn.2 u₀ v hu₀A hvA
  have hwalk : ∀ {x y : Fin n}, PathIn G A x y → MemSubtree x c → MemSubtree y c := by
    intro x y hp hx
    induction hp with
    | refl _ => exact hx
    | step hu huv _ ih =>
      have hBu : B _ = false := hdisj _ hu
      exact ih (hsep _ _ hx hBu huv)
  exact hwalk hpath hu₀c

private theorem memSubtree_child_of_not_root {n : Nat} {B : VSet n} {cs : List (BagTree n)} {v : Fin n}
    (hmem : MemSubtree v (node B cs)) (hnot : B v = false) :
    ∃ c ∈ cs, MemSubtree v c := by
  cases hmem with
  | here hB => rw [hB] at hnot; cases hnot
  | child hc hm => exact ⟨_, hc, hm⟩

private theorem bramble_hits_walk {n : Nat} {G : SGraph n}
    (t : BagTree n) (ht : ValidTreeDecomp G t) (ℬ : Bramble G) :
    ∀ (s : BagTree n), SubtreeOf s t →
      (∀ A ∈ ℬ.sets, ∃ v : Fin n, A v = true ∧ MemSubtree v s) →
      ∃ B ∈ allBags s, IsHittingSet ℬ B
  | node B cs, hsub, hcover => by
    by_cases hhit : IsHittingSet ℬ B
    · exact ⟨B, by simp [allBags], hhit⟩
    · have hex_unhit : ∃ A₀ ∈ ℬ.sets, ∀ v : Fin n, A₀ v = true → B v = false := by
        by_cases h : ∃ A₀ ∈ ℬ.sets, ∀ v : Fin n, A₀ v = true → B v = false
        · exact h
        · exfalso
          apply hhit
          intro A hA
          by_cases hex : ∃ v : Fin n, A v = true ∧ B v = true
          · exact hex
          · exfalso
            apply h
            refine ⟨A, hA, fun v hv => ?_⟩
            cases hBv : B v with
            | false => rfl
            | true => exact absurd ⟨v, hv, hBv⟩ hex
      obtain ⟨A₀, hA₀_mem, hA₀_disj⟩ := hex_unhit
      obtain ⟨u₀, hu₀A₀, hu₀s⟩ := hcover A₀ hA₀_mem
      obtain ⟨c, hc_mem, hu₀c⟩ := memSubtree_child_of_not_root hu₀s (hA₀_disj u₀ hu₀A₀)
      have hnode_props := ht.2.2 (node B cs) hsub
      have hsep_c := hnode_props.1 c hc_mem
      have hA₀_in_c : ∀ v : Fin n, A₀ v = true → MemSubtree v c :=
        connected_stays_in_child hsep_c (ℬ.conn A₀ hA₀_mem) hA₀_disj hu₀A₀ hu₀c
      have hcover_c : ∀ A ∈ ℬ.sets, ∃ v : Fin n, A v = true ∧ MemSubtree v c := by
        intro A hA
        rcases ℬ.touch A₀ hA₀_mem A hA with ⟨v, hvA₀, hvA⟩ | ⟨u, v, huA₀, hvA, huv⟩
        · exact ⟨v, hvA, hA₀_in_c v hvA₀⟩
        · exact ⟨v, hvA, hsep_c u v (hA₀_in_c u huA₀) (hA₀_disj u huA₀) huv⟩
      have hsub_c : SubtreeOf c t :=
        subtreeOf_trans (SubtreeOf.child hc_mem (SubtreeOf.refl c)) hsub
      have hsz : sizeOf c < sizeOf (node B cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc_mem
        simp only [node.sizeOf_spec]; omega
      obtain ⟨B', hB'_in_c, hB'_hit⟩ := bramble_hits_walk t ht ℬ c hsub_c hcover_c
      exact ⟨B', mem_allBags_of_child hc_mem hB'_in_c, hB'_hit⟩
termination_by s => sizeOf s

/-- **Theorem 1 (Exact Seymour–Thomas Bramble-Bag Hitting Theorem)**:
    Every valid tree decomposition `t` of `G` has a bag hitting every member of bramble `ℬ`. -/
theorem bramble_hits_some_bag {n : Nat} {G : SGraph n}
    (t : BagTree n) (ht : ValidTreeDecomp G t) (ℬ : Bramble G) :
    ∃ B ∈ allBags t, IsHittingSet ℬ B :=
  bramble_hits_walk t ht ℬ t (SubtreeOf.refl t) (fun A hA => by
    obtain ⟨u, huA⟩ := (ℬ.conn A hA).1
    exact ⟨u, huA, ht.1 u⟩)

/-- **Theorem 2 (Exact Bramble-Treewidth Lower Bound)**:
    If bramble `ℬ` has order `≥ k`, then EVERY valid tree decomposition `t` of `G` has
    `k ≤ maxBagSize t`. -/
theorem bramble_order_le_width_succ {n : Nat} {G : SGraph n}
    (t : BagTree n) (ht : ValidTreeDecomp G t) (ℬ : Bramble G) (k : Nat)
    (hord : BrambleOrderGe ℬ k) :
    k ≤ maxBagSize t := by
  obtain ⟨B, hB_mem, hB_hit⟩ := bramble_hits_some_bag t ht ℬ
  exact Nat.le_trans (hord B hB_hit) (mem_allBags_card_le t B hB_mem)

/-- **Theorem 2b (`order(ℬ) ≤ width(td) + 1`)**:
    For every valid tree decomposition `t` and every bramble `ℬ` of order `≥ k`,
    `k ≤ width t + 1` (even for `maxBagSize t = 0`, where `k = 0 ≤ 1`). -/
theorem bramble_order_le_width_plus_one {n : Nat} {G : SGraph n}
    (t : BagTree n) (ht : ValidTreeDecomp G t) (ℬ : Bramble G) (k : Nat)
    (hord : BrambleOrderGe ℬ k) :
    k ≤ width t + 1 := by
  have h := bramble_order_le_width_succ t ht ℬ k hord
  simp only [width]
  omega

end BagTree

/-! ## Section 2: Chip-Firing Divisors, Boundary-Cut Bound & Certified E-Graph Dispatcher -/

abbrev Divisor (n : Nat) := Fin n → Int

def IsEffective {n : Nat} (D : Divisor n) : Prop := ∀ v : Fin n, 0 ≤ D v

def crossDeg {n : Nat} (G : SGraph n) (U : VSet n) (u : Fin n) : Nat :=
  ((List.finRange n).filter (fun v => G.adj u v && (U u != U v))).length

def fireSet {n : Nat} (G : SGraph n) (U : VSet n) (D : Divisor n) : Divisor n :=
  fun u => if U u then D u - (crossDeg G U u : Int) else D u + (crossDeg G U u : Int)

def innerBoundary {n : Nat} (G : SGraph n) (U : VSet n) : VSet n :=
  fun u => U u && (List.finRange n).any (fun v => (!U v) && G.adj u v)

def cutEdges {n : Nat} (G : SGraph n) (U : VSet n) : Nat :=
  (((List.finRange n).filter U).map (fun u => crossDeg G U u)).sum

theorem cardV_innerBoundary_le_cutEdges {n : Nat} (G : SGraph n) (U : VSet n) :
    cardV (innerBoundary G U) ≤ cutEdges G U := by
  simp only [cardV, cutEdges]
  have hle : ∀ (L : List (Fin n)),
      (L.filter (innerBoundary G U)).length ≤
      ((L.filter U).map (fun u => crossDeg G U u)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons u us ih =>
      simp only [List.filter_cons]
      cases hUu : U u with
      | false =>
        have hib : innerBoundary G U u = false := by simp [innerBoundary, hUu]
        simp only [hib, Bool.false_eq_true, ite_false]
        exact ih
      | true =>
        simp only [ite_true, List.map_cons, List.sum_cons]
        cases hib : innerBoundary G U u with
        | false => simp only [Bool.false_eq_true, ite_false]; omega
        | true =>
          simp only [ite_true, List.length_cons]
          simp only [innerBoundary, hUu, Bool.true_and, List.any_eq_true] at hib
          obtain ⟨v, hv_mem, hv_pred⟩ := hib
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv_pred
          have hpos : 0 < crossDeg G U u := by
            simp only [crossDeg]
            have hmem_f : v ∈ (List.finRange n).filter (fun w => G.adj u w && (U u != U w)) :=
              List.mem_filter.mpr ⟨hv_mem, by simp [hv_pred.2, hUu, hv_pred.1]⟩
            cases hf : (List.finRange n).filter (fun w => G.adj u w && (U u != U w)) with
            | nil => rw [hf] at hmem_f; cases hmem_f
            | cons _ _ => simp
          omega
  exact hle (List.finRange n)

/-- **Theorem 3 (Legal Chip-Firing Boundary Cut Bound)**:
    If `D ≥ 0` and `fireSet G U D ≥ 0`, then `|innerBoundary G U| ≤ deg(D)`. -/
theorem legal_fire_boundary_le_deg {n : Nat} (G : SGraph n) (U : VSet n) (D : Divisor n)
    (heff : IsEffective D) (hlegal : IsEffective (fireSet G U D)) :
    (cardV (innerBoundary G U) : Int) ≤ (((List.finRange n).map D)).sum := by
  have h1 : (cardV (innerBoundary G U) : Int) ≤ (cutEdges G U : Int) :=
    Int.ofNat_le.mpr (cardV_innerBoundary_le_cutEdges G U)
  have h2 : (cutEdges G U : Int) ≤ ((List.finRange n).map D).sum := by
    simp only [cutEdges]
    have haux : ∀ (L : List (Fin n)),
        (((L.filter U).map (fun u => crossDeg G U u)).sum : Int) ≤ (L.map D).sum := by
      intro L
      induction L with
      | nil => simp
      | cons u us ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hUu : U u with
        | false =>
          have hDu := heff u
          simp only [Bool.false_eq_true, ite_false]
          omega
        | true =>
          have hfire := hlegal u
          simp only [fireSet, hUu, ite_true] at hfire
          simp only [ite_true, List.map_cons, List.sum_cons, Int.natCast_add]
          omega
    exact haux (List.finRange n)
  exact Int.le_trans h1 h2

structure ChipSweep {n : Nat} (G : SGraph n) (k : Nat) where
  steps : List (VSet n)
  nonempty : steps ≠ []
  start_empty : ∀ v, (steps.head nonempty) v = false
  end_full : ∀ v, (steps.getLast nonempty) v = true
  step_one_vertex : ∀ i (hi : i + 1 < steps.length),
    ∃ w : Fin n, ∀ v : Fin n, steps[i + 1] v = (steps[i] v || decide (v = w))
  boundary_le : ∀ U ∈ steps, cardV (innerBoundary G U) ≤ k

def ChipSweep.ofLegalDivisors {n : Nat} (G : SGraph n) (k : Nat)
    (steps : List (VSet n)) (nonempty : steps ≠ [])
    (start_empty : ∀ v, (steps.head nonempty) v = false)
    (end_full : ∀ v, (steps.getLast nonempty) v = true)
    (step_one_vertex : ∀ i (hi : i + 1 < steps.length),
      ∃ w : Fin n, ∀ v : Fin n, steps[i + 1] v = (steps[i] v || decide (v = w)))
    (hdiv : ∀ U ∈ steps, ∃ D : Divisor n,
      IsEffective D ∧ IsEffective (fireSet G U D) ∧ ((List.finRange n).map D).sum ≤ (k : Int)) :
    ChipSweep G k where
  steps := steps
  nonempty := nonempty
  start_empty := start_empty
  end_full := end_full
  step_one_vertex := step_one_vertex
  boundary_le := by
    intro U hU
    obtain ⟨D, heff, hlegal, hdeg⟩ := hdiv U hU
    have hb := legal_fire_boundary_le_deg G U D heff hlegal
    omega

/-- **Theorem 4 (Chip-Firing Sweep Bounds Every Bramble Order)**:
    Any degree-`k` chip-firing sweep certifies `order(ℬ) ≤ k + 1` for every bramble `ℬ`. -/
theorem chip_sweep_bounds_bramble_order {n : Nat} {G : SGraph n} {k : Nat}
    (sw : ChipSweep G k) (ℬ : Bramble G) :
    ∃ H : VSet n, IsHittingSet ℬ H ∧ cardV H ≤ k + 1 := by
  by_cases hnil : ℬ.sets = []
  · refine ⟨fun _ => false, ?_, ?_⟩
    · intro A hA; rw [hnil] at hA; cases hA
    · have h0 : cardV (fun _ : Fin n => false) = 0 := by simp [cardV]
      omega
  · have hlast_hits : IsHittingSet ℬ (sw.steps.getLast sw.nonempty) := by
      intro A hA
      obtain ⟨u, huA⟩ := (ℬ.conn A hA).1
      exact ⟨u, huA, sw.end_full u⟩
    have hfirst_not : ¬ IsHittingSet ℬ (sw.steps.head sw.nonempty) := by
      intro hhit
      cases hB : ℬ.sets with
      | nil => exact hnil hB
      | cons A _ =>
        obtain ⟨v, _, hv0⟩ := hhit A (by rw [hB]; exact List.mem_cons_self)
        have hfalse := sw.start_empty v
        rw [hv0] at hfalse; cases hfalse
    have hex_trans : ∃ i, ∃ hi : i + 1 < sw.steps.length,
        ¬ IsHittingSet ℬ (sw.steps[i]'(by omega)) ∧ IsHittingSet ℬ (sw.steps[i + 1]'hi) := by
      have haux : ∀ (m : Nat) (hm : m < sw.steps.length),
          IsHittingSet ℬ (sw.steps[m]'hm) →
          ∃ i, ∃ hi : i + 1 < sw.steps.length,
            ¬ IsHittingSet ℬ (sw.steps[i]'(by omega)) ∧ IsHittingSet ℬ (sw.steps[i + 1]'hi) := by
        intro m
        induction m with
        | zero =>
          intro hm h0
          exfalso
          have hhd : sw.steps[0]'hm = sw.steps.head sw.nonempty :=
            (List.head_eq_getElem sw.nonempty).symm
          rw [hhd] at h0
          exact hfirst_not h0
        | succ m ihm =>
          intro hm hsucc
          by_cases hm_hit : IsHittingSet ℬ (sw.steps[m]'(by omega))
          · exact ihm (by omega) hm_hit
          · exact ⟨m, hm, hm_hit, hsucc⟩
      have hlen_pos : 0 < sw.steps.length := by
        cases hL : sw.steps with
        | nil => exact absurd hL sw.nonempty
        | cons _ _ => simp
      have hlast_eq : sw.steps[sw.steps.length - 1]'(by omega) = sw.steps.getLast sw.nonempty :=
        (List.getLast_eq_getElem sw.nonempty).symm
      exact haux (sw.steps.length - 1) (by omega) (hlast_eq ▸ hlast_hits)
    obtain ⟨i, hi, hnot_i, hhit_succ⟩ := hex_trans
    obtain ⟨w, hw_step⟩ := sw.step_one_vertex i hi
    let U := sw.steps[i]'(by omega)
    let H : VSet n := fun v => innerBoundary G U v || decide (v = w)
    refine ⟨H, ?_, ?_⟩
    · have hex_A₀ : ∃ A₀ ∈ ℬ.sets, ∀ v : Fin n, A₀ v = true → U v = false := by
        by_cases h : ∃ A₀ ∈ ℬ.sets, ∀ v : Fin n, A₀ v = true → U v = false
        · exact h
        · exfalso; apply hnot_i; intro A hA
          by_cases hx : ∃ v : Fin n, A v = true ∧ U v = true
          · exact hx
          · exfalso; apply h; refine ⟨A, hA, fun v hv => ?_⟩
            cases hUv : U v with | false => rfl | true => exact absurd ⟨v, hv, hUv⟩ hx
      obtain ⟨A₀, hA₀_mem, hA₀_disj⟩ := hex_A₀
      intro A hA
      obtain ⟨x, hxA, hx_succ⟩ := hhit_succ A hA
      rw [hw_step x] at hx_succ
      cases hxU : U x with
      | false =>
        have hxw : x = w := by
          have : (false || decide (x = w)) = true := by simpa [U, hxU] using hx_succ
          simp only [Bool.false_or, decide_eq_true_eq] at this
          exact this
        subst hxw
        exact ⟨x, hxA, by simp [H]⟩
      | true =>
        have hpath_inner : ∀ {a b : Fin n}, PathIn G A a b → U a = true → U b = false →
            ∃ u : Fin n, A u = true ∧ innerBoundary G U u = true := by
          intro a b hp haU hbU
          induction hp with
          | refl _ => rw [haU] at hbU; cases hbU
          | @step u_st v_st _ hu huv _ ih =>
            cases hUv : U v_st with
            | true => exact ih hUv hbU
            | false =>
              refine ⟨u_st, hu, ?_⟩
              simp only [innerBoundary, haU, Bool.true_and, List.any_eq_true]
              exact ⟨v_st, List.mem_finRange v_st, by simp [hUv, huv]⟩
        rcases ℬ.touch A hA A₀ hA₀_mem with ⟨y, hyA, hyA₀⟩ | ⟨y, z, hyA, hzA₀, hyz⟩
        · obtain ⟨u, huA, huB⟩ := hpath_inner ((ℬ.conn A hA).2 x y hxA hyA) hxU (hA₀_disj y hyA₀)
          exact ⟨u, huA, by simp [H, huB]⟩
        · cases hUy : U y with
          | false =>
            obtain ⟨u, huA, huB⟩ := hpath_inner ((ℬ.conn A hA).2 x y hxA hyA) hxU hUy
            exact ⟨u, huA, by simp [H, huB]⟩
          | true =>
            have hyB : innerBoundary G U y = true := by
              simp only [innerBoundary, hUy, Bool.true_and, List.any_eq_true]
              exact ⟨z, List.mem_finRange z, by simp [hA₀_disj z hzA₀, hyz]⟩
            exact ⟨y, hyA, by simp [H, hyB]⟩
    · have hU_mem : U ∈ sw.steps := List.getElem_mem (by omega)
      have hB_le : cardV (innerBoundary G U) ≤ k := sw.boundary_le U hU_mem
      have hcard_union : ∀ (L : List (Fin n)) (P : Fin n → Bool),
          L.Nodup →
          (L.filter (fun v => P v || decide (v = w))).length ≤ (L.filter P).length + 1 := by
        intro L P hnd
        induction L with
        | nil => simp
        | cons v vs ih =>
          have hnd_cons := List.nodup_cons.mp hnd
          simp only [List.filter_cons]
          by_cases hvw : v = w
          · subst hvw
            have heq : vs.filter (fun u => P u || decide (u = v)) = vs.filter P := by
              apply List.filter_congr
              intro u hu
              have hne : u ≠ v := fun h => hnd_cons.1 (h ▸ hu)
              simp [hne]
            rw [heq]
            cases Pv : P v <;> simp only [decide_true, Bool.or_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
          · have hih := ih hnd_cons.2
            cases Pv : P v <;> simp only [decide_eq_false hvw, Bool.or_false, Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
      have hnd_fin : (List.finRange n).Nodup := List.nodup_finRange n
      have hH_le : cardV H ≤ cardV (innerBoundary G U) + 1 :=
        hcard_union (List.finRange n) (innerBoundary G U) hnd_fin
      omega

/-- Exact DP table upper bound for treewidth `w` and domain size `c`: `c^(w + 1)`. -/
def dpTableBound (c w : Nat) : Nat := c ^ (w + 1)

/-- Certified ZC E-graph extraction dispatcher outcome for threshold `w`. -/
inductive EGraphDispatch {n : Nat} (G : SGraph n) (c w : Nat) where
  | useTreewidthDP (td : BagTree n) (hvalid : BagTree.ValidTreeDecomp G td)
      (hwidth : BagTree.maxBagSize td ≤ w + 1)
      (hcost : c ^ (BagTree.maxBagSize td) ≤ dpTableBound c w)
  | fallbackILP (ℬ : Bramble G) (hord : BrambleOrderGe ℬ (w + 2))
      (hnoTD : ∀ td : BagTree n, BagTree.ValidTreeDecomp G td → w + 2 ≤ BagTree.maxBagSize td)

def mk_useTreewidthDP {n : Nat} {G : SGraph n} {c w : Nat} (hc : 1 ≤ c)
    (td : BagTree n) (hvalid : BagTree.ValidTreeDecomp G td)
    (hwidth : BagTree.maxBagSize td ≤ w + 1) :
    EGraphDispatch G c w :=
  EGraphDispatch.useTreewidthDP td hvalid hwidth (Nat.pow_le_pow_right hc hwidth)

def mk_fallbackILP {n : Nat} {G : SGraph n} (c w : Nat)
    (ℬ : Bramble G) (hord : BrambleOrderGe ℬ (w + 2)) :
    EGraphDispatch G c w :=
  EGraphDispatch.fallbackILP ℬ hord (fun td ht => BagTree.bramble_order_le_width_succ td ht ℬ (w + 2) hord)

/-! ### Concrete Bridge 04 Witnesses: `K₄` Bramble (Order 4) vs `Star₄` Bipartite E-Node (Width 1) -/

def K4 : SGraph 4 where
  adj u v := decide (u ≠ v)
  symm := by intro u v; by_cases h : u = v <;> simp [h, Ne.symm]
  loopless := by intro u; simp

def k4Bramble : Bramble K4 where
  sets := (List.finRange 4).map (fun i => fun v => decide (v = i))
  conn := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    refine ⟨⟨i, by simp⟩, ?_⟩
    intro u v hu hv
    have hu' : u = i := of_decide_eq_true hu
    have hv' : v = i := of_decide_eq_true hv
    subst hu'; subst hv'
    exact PathIn.refl (by simp)
  touch := by
    intro A hA B hB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB
    by_cases hij : i = j
    · subst hij; exact Or.inl ⟨i, by simp, by simp⟩
    · exact Or.inr ⟨i, j, by simp, by simp, by simp [K4, hij]⟩

/-- **Theorem 5 (`K₄` Bramble Order 4 Witness)**:
    `k4Bramble` has exact order `≥ 4`, proving NO width-`≤ 2` tree decomposition of `K₄` exists. -/
theorem k4_bramble_order_4 : BrambleOrderGe k4Bramble 4 := by
  intro H hhit
  have hall : ∀ i : Fin 4, H i = true := by
    intro i
    have hmem : (fun v : Fin 4 => decide (v = i)) ∈ k4Bramble.sets :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    obtain ⟨v, hvi, hvH⟩ := hhit _ hmem
    have hEq : v = i := of_decide_eq_true hvi
    subst hEq; exact hvH
  have hcard : cardV H = 4 := by
    simp only [cardV]
    have hfilt : (List.finRange 4).filter H = List.finRange 4 :=
      List.filter_eq_self.mpr (fun i _ => hall i)
    rw [hfilt]; decide
  omega

def Star4 : SGraph 5 where
  adj u v := decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))
  symm := by intro u v; by_cases h1 : u.val = 0 <;> by_cases h2 : v.val = 0 <;> simp [h1, h2]
  loopless := by intro u; simp

def star4TD : BagTree 5 :=
  BagTree.node (fun v => decide (v.val = 0))
    [ BagTree.node (fun v => decide (v.val = 0 ∨ v.val = 1)) [],
      BagTree.node (fun v => decide (v.val = 0 ∨ v.val = 2)) [],
      BagTree.node (fun v => decide (v.val = 0 ∨ v.val = 3)) [],
      BagTree.node (fun v => decide (v.val = 0 ∨ v.val = 4)) [] ]

private theorem memSubtree_leaf_iff {n : Nat} {B : VSet n} {v : Fin n} :
    BagTree.MemSubtree v (BagTree.node B []) ↔ B v = true := by
  constructor
  · intro h
    cases h with
    | here hB => exact hB
    | child hc _ => cases hc
  · intro hB
    exact BagTree.MemSubtree.here hB

/-- **Theorem 6 (`Star₄` Width-1 Tree Decomposition Validity)**. -/
theorem star4TD_valid : BagTree.ValidTreeDecomp Star4 star4TD := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact BagTree.MemSubtree.here rfl
    | 1, _ =>
      exact BagTree.MemSubtree.child
        (c := BagTree.node (fun w => decide (w.val = 0 ∨ w.val = 1)) [])
        (by simp) (BagTree.MemSubtree.here rfl)
    | 2, _ =>
      exact BagTree.MemSubtree.child
        (c := BagTree.node (fun w => decide (w.val = 0 ∨ w.val = 2)) [])
        (by simp) (BagTree.MemSubtree.here rfl)
    | 3, _ =>
      exact BagTree.MemSubtree.child
        (c := BagTree.node (fun w => decide (w.val = 0 ∨ w.val = 3)) [])
        (by simp) (BagTree.MemSubtree.here rfl)
    | 4, _ =>
      exact BagTree.MemSubtree.child
        (c := BagTree.node (fun w => decide (w.val = 0 ∨ w.val = 4)) [])
        (by simp) (BagTree.MemSubtree.here rfl)
    | v + 5, hv => omega
  · intro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    simp only [Star4, decide_eq_true_eq] at hadj
    match u, hu, v, hv with
    | 0, _, 1, _ | 1, _, 0, _ =>
      exact ⟨fun w => decide (w.val = 0 ∨ w.val = 1), by simp [star4TD, BagTree.allBags, BagTree.allBagsList], rfl, rfl⟩
    | 0, _, 2, _ | 2, _, 0, _ =>
      exact ⟨fun w => decide (w.val = 0 ∨ w.val = 2), by simp [star4TD, BagTree.allBags, BagTree.allBagsList], rfl, rfl⟩
    | 0, _, 3, _ | 3, _, 0, _ =>
      exact ⟨fun w => decide (w.val = 0 ∨ w.val = 3), by simp [star4TD, BagTree.allBags, BagTree.allBagsList], rfl, rfl⟩
    | 0, _, 4, _ | 4, _, 0, _ =>
      exact ⟨fun w => decide (w.val = 0 ∨ w.val = 4), by simp [star4TD, BagTree.allBags, BagTree.allBagsList], rfl, rfl⟩
    | 0, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
    | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
    | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
    | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ =>
      simp at hadj
    | u + 5, hu, _, _ => omega
    | _, _, v + 5, hv => omega
  · intro s hsub
    cases hsub with
    | refl =>
      dsimp only [star4TD]
      constructor
      · intro c hc u v hu hnot hadj
        simp only [decide_eq_false_iff_not] at hnot
        simp only [Star4, decide_eq_true_eq] at hadj
        have hv0 : v.val = 0 := by
          rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact absurd h1 hnot
          · exact h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;>
          exact memSubtree_leaf_iff.mpr (by simp [hv0])
      · intro c₁ hc₁ c₂ hc₂ hne u hu₁ hu₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₁ hc₂
        rcases hc₁ with rfl | rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl hne
          | (have h1 := memSubtree_leaf_iff.mp hu₁;
             have h2 := memSubtree_leaf_iff.mp hu₂;
             simp only [decide_eq_true_eq] at h1 h2 ⊢;
             omega)
    | child hc hsub' =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        (cases hsub' with
         | refl => exact ⟨(fun _ hc' => by cases hc'), (fun _ hc' => by cases hc')⟩
         | child hc' _ => cases hc')

def star4ChipSweep : ChipSweep Star4 1 where
  steps := [
    fun _ => false,
    fun v => decide (v.val < 1),
    fun v => decide (v.val < 2),
    fun v => decide (v.val < 3),
    fun v => decide (v.val < 4),
    fun _ => true
  ]
  nonempty := by decide
  start_empty := by intro v; rfl
  end_full := by intro v; rfl
  step_one_vertex := by
    intro i hi
    match i, hi with
    | 0, _ => exact ⟨⟨0, by omega⟩, fun ⟨v, hv⟩ => by match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | v + 5, hv => omega⟩
    | 1, _ => exact ⟨⟨1, by omega⟩, fun ⟨v, hv⟩ => by match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | v + 5, hv => omega⟩
    | 2, _ => exact ⟨⟨2, by omega⟩, fun ⟨v, hv⟩ => by match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | v + 5, hv => omega⟩
    | 3, _ => exact ⟨⟨3, by omega⟩, fun ⟨v, hv⟩ => by match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | v + 5, hv => omega⟩
    | 4, _ => exact ⟨⟨4, by omega⟩, fun ⟨v, hv⟩ => by match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | v + 5, hv => omega⟩
    | i + 5, hi => simp at hi; omega
  boundary_le := by
    intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem star4_bramble_order_le_2 (ℬ : Bramble Star4) :
    ∃ H : VSet 5, IsHittingSet ℬ H ∧ cardV H ≤ 2 :=
  chip_sweep_bounds_bramble_order star4ChipSweep ℬ

def star4_dispatch_dp : EGraphDispatch Star4 2 1 :=
  mk_useTreewidthDP (by omega) star4TD star4TD_valid (by decide)

def k4_dispatch_ilp : EGraphDispatch K4 2 2 :=
  mk_fallbackILP 2 2 k4Bramble k4_bramble_order_4

/-- **Theorem 7 (Primal Clique-Expansion Guardrail)**:
    A 4-ary E-node represented as a bipartite incidence star `Star4` has treewidth `1`
    (`maxBagSize = 2`), whereas its primal clique expansion `K₄` has `maxBagSize ≥ 4`
    for EVERY valid tree decomposition! -/
theorem primal_clique_expansion_gap :
    BagTree.ValidTreeDecomp Star4 star4TD ∧
    BagTree.width star4TD = 1 ∧
    (∀ td : BagTree 4, BagTree.ValidTreeDecomp K4 td → 4 ≤ BagTree.maxBagSize td) := by
  refine ⟨star4TD_valid, by decide, fun td ht => BagTree.bramble_order_le_width_succ td ht k4Bramble 4 k4_bramble_order_4⟩

/-! ## Section 3: Cyclic E-Graph Monotone `μ`-Calculus / Bellman LFP Extractor (Bridge 08) -/

/-- Extended integer cost lattice `Nat ∪ {+∞}` (`none = +∞`). -/
abbrev CostVal := Option Nat

def costLe : CostVal → CostVal → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

theorem costLe_refl (x : CostVal) : costLe x x := by
  cases x <;> simp [costLe]

theorem costLe_trans {x y z : CostVal} (h1 : costLe x y) (h2 : costLe y z) : costLe x z := by
  cases x <;> cases y <;> cases z <;> simp [costLe] at h1 h2 ⊢
  omega

theorem costLe_antisymm {x y : CostVal} (h1 : costLe x y) (h2 : costLe y x) : x = y := by
  cases x <;> cases y <;> simp [costLe] at h1 h2 ⊢
  omega

def costMin : CostVal → CostVal → CostVal
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

theorem costLe_min_left (x y : CostVal) : costLe (costMin x y) x := by
  cases x <;> cases y <;> simp [costMin, costLe]; omega

theorem costLe_min_right (x y : CostVal) : costLe (costMin x y) y := by
  cases x <;> cases y <;> simp [costMin, costLe]; omega

theorem costLe_min_iff {z x y : CostVal} :
    costLe z (costMin x y) ↔ costLe z x ∧ costLe z y := by
  cases z <;> cases x <;> cases y <;> simp [costMin, costLe] <;> omega

theorem costMin_mono {x₁ x₂ y₁ y₂ : CostVal}
    (hx : costLe x₁ x₂) (hy : costLe y₁ y₂) :
    costLe (costMin x₁ y₁) (costMin x₂ y₂) := by
  rw [costLe_min_iff]
  exact ⟨costLe_trans (costLe_min_left x₁ y₁) hx, costLe_trans (costLe_min_right x₁ y₁) hy⟩

def costAdd : CostVal → CostVal → CostVal
  | some a, some b => some (a + b)
  | _, _ => none

theorem costAdd_mono {x₁ x₂ y₁ y₂ : CostVal}
    (hx : costLe x₁ x₂) (hy : costLe y₁ y₂) :
    costLe (costAdd x₁ y₁) (costAdd x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp [costAdd, costLe] at hx hy ⊢
  omega

/-- E-node over `n` e-classes (arbitrary cycles allowed!). -/
structure ENode (n : Nat) where
  eclass : Fin n
  selfCost : Nat
  children : List (Fin n)
  deriving DecidableEq

/-- Finite (possibly cyclic) E-graph over `n` e-classes. -/
structure EGraph (n : Nat) where
  nodes : List (ENode n)

def childrenCost {n : Nat} (f : Fin n → CostVal) : List (Fin n) → CostVal
  | [] => some 0
  | c :: cs => costAdd (f c) (childrenCost f cs)

theorem childrenCost_mono {n : Nat} {f g : Fin n → CostVal}
    (hfg : ∀ c, costLe (f c) (g c)) (cs : List (Fin n)) :
    costLe (childrenCost f cs) (childrenCost g cs) := by
  induction cs with
  | nil => exact costLe_refl (some 0)
  | cons c cs ih => exact costAdd_mono (hfg c) ih

def nodeCost {n : Nat} (f : Fin n → CostVal) (nd : ENode n) : CostVal :=
  costAdd (some nd.selfCost) (childrenCost f nd.children)

theorem nodeCost_mono {n : Nat} {f g : Fin n → CostVal}
    (hfg : ∀ c, costLe (f c) (g c)) (nd : ENode n) :
    costLe (nodeCost f nd) (nodeCost g nd) :=
  costAdd_mono (costLe_refl (some nd.selfCost)) (childrenCost_mono hfg nd.children)

def minNodesCost {n : Nat} (f : Fin n → CostVal) (c : Fin n) : List (ENode n) → CostVal
  | [] => none
  | nd :: rest =>
      if nd.eclass = c then costMin (nodeCost f nd) (minNodesCost f c rest)
      else minNodesCost f c rest

theorem minNodesCost_mono {n : Nat} {f g : Fin n → CostVal}
    (hfg : ∀ c, costLe (f c) (g c)) (c : Fin n) (nds : List (ENode n)) :
    costLe (minNodesCost f c nds) (minNodesCost g c nds) := by
  induction nds with
  | nil => exact costLe_refl none
  | cons nd rest ih =>
    simp only [minNodesCost]
    split
    · exact costMin_mono (nodeCost_mono hfg nd) ih
    · exact ih

theorem minNodesCost_le_mem {n : Nat} (f : Fin n → CostVal) (c : Fin n)
    {nds : List (ENode n)} {nd : ENode n} (hmem : nd ∈ nds) (hc : nd.eclass = c) :
    costLe (minNodesCost f c nds) (nodeCost f nd) := by
  induction nds with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [minNodesCost]
    cases hmem with
    | head =>
      simp only [hc, ite_true]
      exact costLe_min_left _ _
    | tail _ htail =>
      split
      · exact costLe_trans (costLe_min_right _ _) (ih htail)
      · exact ih htail

theorem minNodesCost_some_witness {n : Nat} (f : Fin n → CostVal) (c : Fin n)
    {nds : List (ENode n)} {m : Nat} (h : minNodesCost f c nds = some m) :
    ∃ nd ∈ nds, nd.eclass = c ∧ nodeCost f nd = some m := by
  induction nds with
  | nil => simp [minNodesCost] at h
  | cons nd rest ih =>
    simp only [minNodesCost] at h
    split at h
    · rename_i heq
      cases hnd : nodeCost f nd with
      | none =>
        rw [hnd] at h
        simp only [costMin] at h
        rcases ih h with ⟨w, hw, hwc, hwm⟩
        exact ⟨w, List.Mem.tail _ hw, hwc, hwm⟩
      | some a =>
        cases hrest : minNodesCost f c rest with
        | none =>
          rw [hnd, hrest] at h
          simp only [costMin] at h
          have ha : a = m := Option.some.inj h
          subst ha
          exact ⟨nd, List.Mem.head _, heq, hnd⟩
        | some b =>
          rw [hnd, hrest] at h
          simp only [costMin] at h
          have hm : min a b = m := Option.some.inj h
          by_cases hab : a ≤ b
          · have ha : a = m := by omega
            subst ha
            exact ⟨nd, List.Mem.head _, heq, hnd⟩
          · have hb : b = m := by omega
            subst hb
            rcases ih hrest with ⟨w, hw, hwc, hwm⟩
            exact ⟨w, List.Mem.tail _ hw, hwc, hwm⟩
    · rcases ih h with ⟨w, hw, hwc, hwm⟩
      exact ⟨w, List.Mem.tail _ hw, hwc, hwm⟩

/-- Monotone Bellman / `μ`-calculus one-step operator on an E-graph. -/
def bellmanStep {n : Nat} (G : EGraph n) (f : Fin n → CostVal) : Fin n → CostVal :=
  fun c => minNodesCost f c G.nodes

/-- **Theorem 8 (Monotonicity of the Bellman / `μ`-Calculus Operator)**. -/
theorem bellman_monotone {n : Nat} (G : EGraph n) {f g : Fin n → CostVal}
    (hfg : ∀ c, costLe (f c) (g c)) :
    ∀ c, costLe (bellmanStep G f c) (bellmanStep G g c) :=
  fun c => minNodesCost_mono hfg c G.nodes

/-- Bottom-up `k`-step Kleene LFP iterate `μ^k(+∞)`. -/
def lfpIter {n : Nat} (G : EGraph n) : Nat → (Fin n → CostVal)
  | 0 => fun _ => none
  | k + 1 => bellmanStep G (lfpIter G k)

/-- **Theorem 9 (Antitone Convergence of Kleene Iterates)**. -/
theorem lfpIter_antitone {n : Nat} (G : EGraph n) (k : Nat) :
    ∀ c, costLe (lfpIter G (k + 1) c) (lfpIter G k c) := by
  induction k with
  | zero =>
    intro c
    simp [lfpIter, costLe]
  | succ k ih =>
    intro c
    exact bellman_monotone G ih c

/-- Strictly acyclic extracted term tree (inductive well-foundedness forbids cycles!). -/
inductive ETerm (n : Nat) where
  | mk : ENode n → List (ETerm n) → ETerm n

mutual
  def ETerm.cost {n : Nat} : ETerm n → Nat
    | ETerm.mk nd subs => nd.selfCost + ETerm.costList subs

  def ETerm.costList {n : Nat} : List (ETerm n) → Nat
    | [] => 0
    | t :: ts => ETerm.cost t + ETerm.costList ts
end

mutual
  def ETerm.depth {n : Nat} : ETerm n → Nat
    | ETerm.mk _ subs => 1 + ETerm.depthList subs

  def ETerm.depthList {n : Nat} : List (ETerm n) → Nat
    | [] => 0
    | t :: ts => max (ETerm.depth t) (ETerm.depthList ts)
end

mutual
  def ETerm.size {n : Nat} : ETerm n → Nat
    | ETerm.mk _ subs => 1 + ETerm.sizeList subs

  def ETerm.sizeList {n : Nat} : List (ETerm n) → Nat
    | [] => 0
    | t :: ts => ETerm.size t + ETerm.sizeList ts
end

mutual
  inductive ETerm.Valid {n : Nat} (G : EGraph n) : ETerm n → Fin n → Prop
    | mk {nd : ENode n} {subs : List (ETerm n)} {c : Fin n} :
        nd ∈ G.nodes → nd.eclass = c →
        ETerm.ValidList G subs nd.children →
        ETerm.Valid G (ETerm.mk nd subs) c

  inductive ETerm.ValidList {n : Nat} (G : EGraph n) : List (ETerm n) → List (Fin n) → Prop
    | nil : ETerm.ValidList G [] []
    | cons {t : ETerm n} {ts : List (ETerm n)} {c : Fin n} {cs : List (Fin n)} :
        ETerm.Valid G t c → ETerm.ValidList G ts cs →
        ETerm.ValidList G (t :: ts) (c :: cs)
end

/-- **Theorem 10 (Sound Acyclic Term Extraction from Cyclic E-Graphs)**:
    Whenever `lfpIter G k c = some m`, there exists a valid strictly-acyclic term `t` of
    depth `≤ k` with exact cost `t.cost = m`. -/
theorem lfp_extracts_acyclic_term {n : Nat} (G : EGraph n) (k : Nat) :
    ∀ c m, lfpIter G k c = some m →
      ∃ t : ETerm n, ETerm.Valid G t c ∧ ETerm.depth t ≤ k ∧ ETerm.cost t = m := by
  induction k with
  | zero =>
    intro c m h
    simp [lfpIter] at h
  | succ k ih =>
    intro c m h
    rcases minNodesCost_some_witness (lfpIter G k) c h with ⟨nd, hmem, hcls, hnc⟩
    simp only [nodeCost] at hnc
    cases hcc : childrenCost (lfpIter G k) nd.children with
    | none => rw [hcc] at hnc; simp [costAdd] at hnc
    | some subCost =>
      rw [hcc] at hnc
      simp only [costAdd] at hnc
      have hm : nd.selfCost + subCost = m := Option.some.inj hnc
      have hsubs : ∀ (cs : List (Fin n)) (s : Nat),
          childrenCost (lfpIter G k) cs = some s →
          ∃ ts : List (ETerm n),
            ETerm.ValidList G ts cs ∧ ETerm.depthList ts ≤ k ∧ ETerm.costList ts = s := by
        intro cs
        induction cs with
        | nil =>
          intro s hs
          simp only [childrenCost] at hs
          have hs0 : 0 = s := Option.some.inj hs
          subst hs0
          exact ⟨[], ETerm.ValidList.nil, Nat.zero_le k, rfl⟩
        | cons ch rest ihcs =>
          intro s hs
          simp only [childrenCost] at hs
          cases hch : lfpIter G k ch with
          | none => rw [hch] at hs; simp [costAdd] at hs
          | some a =>
            cases hrest : childrenCost (lfpIter G k) rest with
            | none => rw [hch, hrest] at hs; simp [costAdd] at hs
            | some b =>
              rw [hch, hrest] at hs
              simp only [costAdd] at hs
              have hsab : a + b = s := Option.some.inj hs
              rcases ih ch a hch with ⟨t, htV, htD, htC⟩
              rcases ihcs b hrest with ⟨ts, htsV, htsD, htsC⟩
              refine ⟨t :: ts, ETerm.ValidList.cons htV htsV, ?_, ?_⟩
              · simp only [ETerm.depthList]; omega
              · simp only [ETerm.costList, htC, htsC, hsab]
      rcases hsubs nd.children subCost hcc with ⟨ts, htsV, htsD, htsC⟩
      refine ⟨ETerm.mk nd ts, ETerm.Valid.mk hmem hcls htsV, ?_, ?_⟩
      · simp only [ETerm.depth]; omega
      · simp only [ETerm.cost, htsC, hm]

/-- **Theorem 11 (Completeness / Optimality Against Every Acyclic Term of Depth `≤ k`)**. -/
theorem lfp_cost_le_every_acyclic_term {n : Nat} (G : EGraph n) :
    ∀ k c (t : ETerm n), ETerm.Valid G t c → ETerm.depth t ≤ k →
      costLe (lfpIter G k c) (some (ETerm.cost t)) := by
  intro k
  induction k with
  | zero =>
    intro c t _ hdep
    cases t with
    | mk nd subs =>
      simp only [ETerm.depth] at hdep
      omega
  | succ k ih =>
    intro c t hvalid hdep
    cases hvalid with
    | @mk nd subs _ hmem hcls hsubs =>
      simp only [ETerm.depth] at hdep
      have hdepSubs : ETerm.depthList subs ≤ k := by omega
      have hlist : ∀ (ts : List (ETerm n)) (cs : List (Fin n)),
          ETerm.ValidList G ts cs → ETerm.depthList ts ≤ k →
          costLe (childrenCost (lfpIter G k) cs) (some (ETerm.costList ts)) := by
        intro ts
        induction ts with
        | nil =>
          intro cs hvl _
          cases hvl
          simp [childrenCost, ETerm.costList, costLe]
        | cons t' ts' ihvl =>
          intro cs hvl hd
          cases hvl with
          | cons hvt hvts =>
            simp only [ETerm.depthList] at hd
            have hd1 : ETerm.depth t' ≤ k := by omega
            have hd2 : ETerm.depthList ts' ≤ k := by omega
            have h1 := ih _ t' hvt hd1
            have h2 := ihvl _ hvts hd2
            simp only [childrenCost, ETerm.costList]
            exact costAdd_mono h1 h2
      have hch := hlist subs nd.children hsubs hdepSubs
      have hnode : costLe (nodeCost (lfpIter G k) nd) (some (ETerm.cost (ETerm.mk nd subs))) := by
        simp only [nodeCost, ETerm.cost]
        exact costAdd_mono (costLe_refl (some nd.selfCost)) hch
      exact costLe_trans (minNodesCost_le_mem (lfpIter G k) c hmem hcls) hnode

def countFalse {n : Nat} (seen : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun c => !seen c)).length

private theorem countFalse_all_false (n : Nat) :
    countFalse (fun (_ : Fin n) => false) = n := by
  simp only [countFalse, Bool.not_false]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]

private theorem countFalse_insert {n : Nat} (seen : Fin n → Bool) (c : Fin n) (hc : seen c = false) :
    countFalse (fun x => seen x || decide (x = c)) + 1 = countFalse seen := by
  simp only [countFalse]
  have haux : ∀ (L : List (Fin n)), L.Nodup → c ∈ L →
      (L.filter (fun x => !(seen x || decide (x = c)))).length + 1 =
      (L.filter (fun x => !seen x)).length := by
    intro L hnd hmem
    induction L with
    | nil => cases hmem
    | cons a as ih =>
      have hnd_c := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      by_cases hac : a = c
      · subst hac
        have hrest : as.filter (fun x => !(seen x || decide (x = a))) = as.filter (fun x => !seen x) := by
          apply List.filter_congr; intro x hx
          have hne : x ≠ a := fun h => hnd_c.1 (h ▸ hx)
          simp [hne]
        rw [hrest, hc]
        simp
      · have hmem' : c ∈ as := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hac
          · exact h
        have hih := ih hnd_c.2 hmem'
        cases seen a <;>
          simp only [decide_eq_false hac, Bool.or_false, Bool.not_false, Bool.not_true,
                     Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
  exact haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange c)

private theorem eterm_prune_aux {n : Nat} (G : EGraph n) :
    ∀ (N : Nat) (t : ETerm n) (c : Fin n),
      ETerm.size t ≤ N → ETerm.Valid G t c →
      ∀ (seen : Fin n → Bool),
        (∃ a : Fin n, seen a = true ∧ ∃ u : ETerm n,
          ETerm.Valid G u a ∧ ETerm.cost u ≤ ETerm.cost t ∧ ETerm.size u ≤ ETerm.size t) ∨
        (∃ t' : ETerm n, ETerm.Valid G t' c ∧ ETerm.depth t' ≤ countFalse seen ∧
          ETerm.cost t' ≤ ETerm.cost t) := by
  intro N
  induction N with
  | zero =>
    intro t c hsz _
    cases t with
    | mk _ _ => simp [ETerm.size] at hsz
  | succ N ih =>
    intro t c hsz hvalid seen
    by_cases hseen : seen c = true
    · exact Or.inl ⟨c, hseen, t, hvalid, Nat.le_refl _, Nat.le_refl _⟩
    · have hseen_f : seen c = false := by
        cases h : seen c with | false => rfl | true => exact absurd h hseen
      cases hvalid with
      | @mk nd subs _ hmem hcls hsubs =>
        let seen' : Fin n → Bool := fun x => seen x || decide (x = c)
        have hcf : countFalse seen' + 1 = countFalse seen := countFalse_insert seen c hseen_f
        have hsz_subs : ETerm.sizeList subs ≤ N := by simp [ETerm.size] at hsz; omega
        have hchildren : ∀ (ts : List (ETerm n)) (cs : List (Fin n)),
            ETerm.ValidList G ts cs → ETerm.sizeList ts ≤ N →
            (∃ a : Fin n, seen' a = true ∧ ∃ u : ETerm n,
              ETerm.Valid G u a ∧ ETerm.cost u ≤ ETerm.costList ts ∧ ETerm.size u ≤ ETerm.sizeList ts) ∨
            (∃ ts' : List (ETerm n), ETerm.ValidList G ts' cs ∧
              ETerm.depthList ts' ≤ countFalse seen' ∧ ETerm.costList ts' ≤ ETerm.costList ts) := by
          intro ts
          induction ts with
          | nil =>
            intro cs hvl _
            cases hvl
            exact Or.inr ⟨[], ETerm.ValidList.nil, Nat.zero_le _, Nat.le_refl 0⟩
          | cons hd tl ihtl =>
            intro cs hvl hszl
            cases hvl with
            | cons hvhd hvtl =>
              simp only [ETerm.sizeList] at hszl
              rcases ih hd _ (by omega) hvhd seen' with ⟨a, ha, u, huV, huC, huS⟩ | ⟨hd', hhd'V, hhd'D, hhd'C⟩
              · exact Or.inl ⟨a, ha, u, huV, by simp only [ETerm.costList]; omega, by simp only [ETerm.sizeList]; omega⟩
              · rcases ihtl _ hvtl (by omega) with ⟨a, ha, u, huV, huC, huS⟩ | ⟨tl', htl'V, htl'D, htl'C⟩
                · exact Or.inl ⟨a, ha, u, huV, by simp only [ETerm.costList]; omega, by simp only [ETerm.sizeList]; omega⟩
                · refine Or.inr ⟨hd' :: tl', ETerm.ValidList.cons hhd'V htl'V, ?_, ?_⟩
                  · simp only [ETerm.depthList]; omega
                  · simp only [ETerm.costList]; omega
        rcases hchildren subs nd.children hsubs hsz_subs with
          ⟨a, ha, u, huV, huC, huS⟩ | ⟨subs', hsubs'V, hsubs'D, hsubs'C⟩
        · by_cases hac : a = c
          · subst hac
            rcases ih u a (by omega) huV seen with
              ⟨a', ha', u', hu'V, hu'C, hu'S⟩ | ⟨t', ht'V, ht'D, ht'C⟩
            · exact Or.inl ⟨a', ha', u', hu'V,
                by simp only [ETerm.cost]; omega, by simp only [ETerm.size]; omega⟩
            · exact Or.inr ⟨t', ht'V, ht'D, by simp only [ETerm.cost]; omega⟩
          · have ha_seen : seen a = true := by
              simp only [seen', decide_eq_false hac, Bool.or_false] at ha
              exact ha
            exact Or.inl ⟨a, ha_seen, u, huV,
              by simp only [ETerm.cost]; omega, by simp only [ETerm.size]; omega⟩
        · refine Or.inr ⟨ETerm.mk nd subs', ETerm.Valid.mk hmem hcls hsubs'V, ?_, ?_⟩
          · simp only [ETerm.depth]; omega
          · simp only [ETerm.cost]; omega

/-- **Theorem 12 (Cycle-Excision Depth Pruning)**:
    Every valid acyclic term `t` of arbitrary depth prunes to depth `≤ n` with `cost ≤ t.cost`. -/
theorem eterm_prune_depth_le_n {n : Nat} (G : EGraph n) (c : Fin n) (t : ETerm n)
    (hvalid : ETerm.Valid G t c) :
    ∃ t' : ETerm n, ETerm.Valid G t' c ∧ ETerm.depth t' ≤ n ∧ ETerm.cost t' ≤ ETerm.cost t := by
  rcases eterm_prune_aux G (ETerm.size t) t c (Nat.le_refl _) hvalid (fun _ => false) with
    ⟨_, hfalse, _⟩ | ⟨t', ht'V, ht'D, ht'C⟩
  · cases hfalse
  · rw [countFalse_all_false n] at ht'D
    exact ⟨t', ht'V, ht'D, ht'C⟩

/-- **Theorem 13 (Global Arbitrary-Depth Optimality at Step `n`)**:
    For EVERY valid acyclic term `t` of ARBITRARY depth, `lfpIter G n c ≤ some t.cost`. -/
theorem lfpIter_n_globally_optimal {n : Nat} (G : EGraph n) (c : Fin n) (t : ETerm n)
    (hvalid : ETerm.Valid G t c) :
    costLe (lfpIter G n c) (some (ETerm.cost t)) := by
  obtain ⟨t', ht'V, ht'D, ht'C⟩ := eterm_prune_depth_le_n G c t hvalid
  exact costLe_trans (lfp_cost_le_every_acyclic_term G n c t' ht'V ht'D) ht'C

/-- **Theorem 14 (Exact Finite Fixed-Point Stabilization in `≤ n` Rounds)**:
    For EVERY `n`-class (possibly cyclic!) E-graph `G`, `lfpIter G (n + 1) c = lfpIter G n c`. -/
theorem lfpIter_stabilizes_at_n {n : Nat} (G : EGraph n) (c : Fin n) :
    lfpIter G (n + 1) c = lfpIter G n c := by
  have hle1 : costLe (lfpIter G (n + 1) c) (lfpIter G n c) := lfpIter_antitone G n c
  have hle2 : costLe (lfpIter G n c) (lfpIter G (n + 1) c) := by
    cases h : lfpIter G (n + 1) c with
    | none => simp [costLe]
    | some m =>
      obtain ⟨t, htV, _, htC⟩ := lfp_extracts_acyclic_term G (n + 1) c m h
      have hopt := lfpIter_n_globally_optimal G c t htV
      rw [htC] at hopt
      exact hopt
  exact costLe_antisymm hle1 hle2

/-! ### Concrete Cyclic ZC Algebraic E-Graph (`a + 0 ↔ a` & `a + b ↔ b + a`) -/

/-- Concrete 4-class cyclic ZC algebraic E-graph:
    - class `0`: `a` (leaf cost `1`), plus self-cycle `a + 0` (`[0, 2]`, op cost `3`) and `0 + a` (`[2, 0]`, op cost `3`),
    - class `1`: `b` (leaf cost `1`),
    - class `2`: `0` (leaf cost `1`),
    - class `3`: `a + b` (`[0, 1]`, op cost `2`), commutative `b + a` (`[1, 0]`, op cost `2`),
                 plus self-cycles `(a + b) + 0` (`[3, 2]`, op cost `3`) and `0 + (a + b)` (`[2, 3]`, op cost `3`). -/
def zcAlgCyclicEGraph : EGraph 4 where
  nodes := [
    ⟨0, 1, []⟩,       -- a
    ⟨0, 3, [0, 2]⟩,   -- a + 0 <-> a (self-cycle!)
    ⟨0, 3, [2, 0]⟩,   -- 0 + a <-> a (self-cycle!)
    ⟨1, 1, []⟩,       -- b
    ⟨2, 1, []⟩,       -- 0
    ⟨3, 2, [0, 1]⟩,   -- a + b
    ⟨3, 2, [1, 0]⟩,   -- b + a (commutativity!)
    ⟨3, 3, [3, 2]⟩,   -- (a + b) + 0 <-> a + b (self-cycle!)
    ⟨3, 3, [2, 3]⟩    -- 0 + (a + b) <-> a + b (self-cycle!)
  ]

/-- **Theorem 15 (Concrete Cyclic ZC Algebraic E-Graph Exact LFP Convergence)**:
    Despite both `a + 0 ↔ a` self-cycles and `a + b ↔ b + a` commutativity, Bellman LFP
    converges in 2 rounds to exact optimal costs `(a=1, b=1, 0=1, a+b=4)` and stabilizes! -/
theorem zc_alg_cyclic_egraph_lfp_exact :
    lfpIter zcAlgCyclicEGraph 1 0 = some 1 ∧
    lfpIter zcAlgCyclicEGraph 1 3 = none ∧
    lfpIter zcAlgCyclicEGraph 2 0 = some 1 ∧
    lfpIter zcAlgCyclicEGraph 2 3 = some 4 ∧
    lfpIter zcAlgCyclicEGraph 4 0 = some 1 ∧
    lfpIter zcAlgCyclicEGraph 4 3 = some 4 := by
  decide

/-! ## Section 4: Quantitative Amortized Forward Simulation (Bridge 08) -/

/-- Cost-annotated state transition system. -/
structure CostSTS where
  State : Type
  step : State → Nat → State → Prop

/-- Multi-step execution accumulating exact total cost. -/
inductive StarCost (M : CostSTS) : M.State → Nat → M.State → Prop
  | refl (s : M.State) : StarCost M s 0 s
  | step {s₁ s₂ s₃ : M.State} {c₁ c₂ : Nat} :
      M.step s₁ c₁ s₂ → StarCost M s₂ c₂ s₃ → StarCost M s₁ (c₁ + c₂) s₃

theorem StarCost.trans {M : CostSTS} {s₁ s₂ s₃ : M.State} {c₁ c₂ : Nat}
    (h₁ : StarCost M s₁ c₁ s₂) (h₂ : StarCost M s₂ c₂ s₃) :
    StarCost M s₁ (c₁ + c₂) s₃ := by
  induction h₁ with
  | refl _ =>
    rw [Nat.zero_add]
    exact h₂
  | step hs hrest ih =>
    rw [Nat.add_assoc]
    exact StarCost.step hs (ih h₂)

/-- Quantitative amortized forward simulation with potential `pot` and stuttering measure `idx`. -/
structure AmortizedForwardSim (S T : CostSTS) where
  matchRel : S.State → T.State → Prop
  pot : S.State → T.State → Nat
  idx : S.State → Nat
  sim_step : ∀ {s s' : S.State} {t : T.State} {a : Nat},
    S.step s a s' → matchRel s t →
      (∃ t' c, StarCost T t c t' ∧ matchRel s' t' ∧ c + pot s' t' ≤ pot s t + a) ∨
      (idx s' < idx s ∧ matchRel s' t ∧ pot s' t ≤ pot s t + a)

/-- **Theorem 16 (Quantitative Amortized Forward Simulation Star Theorem)**:
    `c_actual + phi(s_k, t_k) ≤ phi(s_0, t_0) + a_amortized` along arbitrary multi-step runs. -/
theorem amortized_forward_simulation_star {S T : CostSTS} (sim : AmortizedForwardSim S T)
    {s₀ s_k : S.State} {t₀ : T.State} {A : Nat}
    (hstar : StarCost S s₀ A s_k) (hmatch : sim.matchRel s₀ t₀) :
    ∃ t_k C, StarCost T t₀ C t_k ∧ sim.matchRel s_k t_k ∧
      C + sim.pot s_k t_k ≤ sim.pot s₀ t₀ + A := by
  induction hstar generalizing t₀ with
  | refl s =>
    exact ⟨t₀, 0, StarCost.refl t₀, hmatch, by omega⟩
  | @step s₁ s₂ s₃ a₁ a₂ hstep hrest ih =>
    rcases sim.sim_step hstep hmatch with
      ⟨t₂, c₁, ht₁₂, hm₂, hpot₁⟩ | ⟨_hdec, hm₂, hpot₁⟩
    · rcases ih hm₂ with ⟨t₃, c₂, ht₂₃, hm₃, hpot₂⟩
      refine ⟨t₃, c₁ + c₂, StarCost.trans ht₁₂ ht₂₃, hm₃, by omega⟩
    · rcases ih hm₂ with ⟨t₃, c₂, ht₂₃, hm₃, hpot₂⟩
      refine ⟨t₃, c₂, ht₂₃, hm₃, by omega⟩

theorem amortized_zero_init_potential {S T : CostSTS} (sim : AmortizedForwardSim S T)
    {s₀ s_k : S.State} {t₀ : T.State} {A : Nat}
    (hstar : StarCost S s₀ A s_k) (hmatch : sim.matchRel s₀ t₀)
    (hzero : sim.pot s₀ t₀ = 0) :
    ∃ t_k C, StarCost T t₀ C t_k ∧ sim.matchRel s_k t_k ∧ C ≤ A := by
  rcases amortized_forward_simulation_star sim hstar hmatch with ⟨t_k, C, hT, hm, hpot⟩
  exact ⟨t_k, C, hT, hm, by omega⟩

/-! ### Concrete Non-Vacuity Witness: ZC E-Graph `add_node` / `union` Potential Accounting -/

/-- Specification STS for E-graph class-count mutations (`add_node`: budget 2; `union`: budget 0). -/
abbrev egraphSpecSTS : CostSTS where
  State := Nat
  step s a s' := (a = 2 ∧ s' = s + 1) ∨ (a = 0 ∧ s = s' + 1)

/-- Concrete machine STS charging `1` actual work unit for each `add_node` or `union` step. -/
abbrev egraphImplSTS : CostSTS where
  State := Nat
  step t c t' := c = 1 ∧ (t' = t + 1 ∨ t = t' + 1)

/-- Concrete `AmortizedForwardSim` with potential `Φ(s, t) = t` (active e-class count),
    directly matching `EGraph.add_node` / `EGraph.union` in `zclang/egraph_opt.py`! -/
def egraphMergeSim : AmortizedForwardSim egraphSpecSTS egraphImplSTS where
  matchRel s t := s = t
  pot _ t := t
  idx _ := 0
  sim_step := by
    intro s s' t a hstep hmatch
    subst hmatch
    rcases hstep with ⟨ha, hs'⟩ | ⟨ha, hs'⟩
    · left
      refine ⟨s + 1, 1, StarCost.step (M := egraphImplSTS) ⟨rfl, Or.inl rfl⟩ (StarCost.refl _), ?_, ?_⟩
      · exact hs'
      · rw [ha]; omega
    · left
      refine ⟨s', 1, StarCost.step (M := egraphImplSTS) ⟨rfl, Or.inr hs'⟩ (StarCost.refl _), rfl, ?_⟩
      · rw [ha]; omega

/-- **Theorem 17 (ZC E-Graph Mutation Amortized Bound)**:
    Starting from an empty E-graph (`0` e-classes), ANY sequence of `add_node` (budget 2) and
    `union` (budget 0) operations with total amortized budget `A` incurs total actual work `C ≤ A`! -/
theorem egraph_merge_amortized_bound {s_k A : Nat}
    (hstar : StarCost egraphSpecSTS 0 A s_k) :
    ∃ t_k C, StarCost egraphImplSTS 0 C t_k ∧ s_k = t_k ∧ C ≤ A :=
  amortized_zero_init_potential egraphMergeSim hstar rfl rfl

#print axioms BagTree.bramble_hits_some_bag
#print axioms BagTree.bramble_order_le_width_succ
#print axioms BagTree.bramble_order_le_width_plus_one
#print axioms cardV_innerBoundary_le_cutEdges
#print axioms legal_fire_boundary_le_deg
#print axioms ChipSweep.ofLegalDivisors
#print axioms chip_sweep_bounds_bramble_order
#print axioms mk_useTreewidthDP
#print axioms mk_fallbackILP
#print axioms k4_bramble_order_4
#print axioms star4TD_valid
#print axioms star4_bramble_order_le_2
#print axioms star4_dispatch_dp
#print axioms k4_dispatch_ilp
#print axioms primal_clique_expansion_gap
#print axioms bellman_monotone
#print axioms lfpIter_antitone
#print axioms lfp_extracts_acyclic_term
#print axioms lfp_cost_le_every_acyclic_term
#print axioms eterm_prune_depth_le_n
#print axioms lfpIter_n_globally_optimal
#print axioms lfpIter_stabilizes_at_n
#print axioms zc_alg_cyclic_egraph_lfp_exact
#print axioms amortized_forward_simulation_star
#print axioms amortized_zero_init_potential
#print axioms egraph_merge_amortized_bound

end ZcvidEgraphBrambleMuCert
