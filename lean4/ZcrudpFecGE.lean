/-!
# Problem #2: Online 2-State Gilbert-Elliott RLE Inference, Cauchy GF(256) FEC & Pacer Coupling

Machine-checked formal proofs in pure Lean 4.36.0 Core
(ZERO Mathlib dependencies, ZERO `sorry`, axioms strictly within `{propext, Classical.choice, Quot.sound}`):

1. `rle_transition_equiv`: Exact O(1)-per-run vs packet-by-packet transition counting
   equivalence `(c_gg, c_gb, c_bg, c_bb, ce_count, pkt_count, last)` for undecayed
   `rudp_ackvec_s` RLE ingestion (explicitly separated from block-boundary `>> decay_shift`).
2. `ecn_ce_loss_isolation`: Replacing any `RECV` run with `RECV_CE` preserves all four
   loss/good transition counts `(c_gg, c_gb, c_bg, c_bb)` and `last` while strictly
   incrementing `ce_count` by `len * scale`.
3. `cauchy_2x2_det_nonzero` & `mds_recovery_threshold`: Algebraic proof in an abstract
   characteristic-2 field `Char2Field` (avoiding `128^4` brute force) that every
   `2 x 2` Cauchy submatrix `(x_i + y_j)^{-1}` with distinct `x_0 ≠ x_1`, `y_0 ≠ y_1`,
   and disjoint `x_i ≠ y_j` has nonzero determinant, yields an explicit inverse, and
   recovers `losses ≤ r` erasures conditioned on submatrix invertibility.
4. `closed_loop_rate_conservation`: `R_media = (k * R_pacer) / (k + r)` satisfies
   `R_media * (k + r) ≤ k * R_pacer`, and `R_wire = ceil(R_media * (k + r) / k) ≤ R_pacer`.
5. `deadline_budget_feasibility`: `k + r ≤ N_budget` implies
   `(k + r) * B_pkt * 1000000 ≤ R_pacer * t_rem`.
-/

namespace ZcrudpFecGE

-- ============================================================================
-- 1. O(1) Undecayed RLE-vs-Packet Transition Equivalence
-- ============================================================================

/-- Four DCCP-style RLE Ack Vector packet states matching `rudp_ackvec_s`. -/
inductive AckState where
  | recv
  | recvCe
  | lost
  | lostDropped
  deriving DecidableEq, Repr

/-- Maps `RECV`/`RECV_CE` to Good (`false`) and `LOST`/`LOST_DROPPED` to Bad (`true`). -/
def isBad : AckState → Bool
  | .recv        => false
  | .recvCe      => false
  | .lost        => true
  | .lostDropped => true

/-- True iff the packet carried an ECN-CE mark (`RECV_CE`). -/
def isCe : AckState → Bool
  | .recvCe => true
  | _       => false

/-- Valid positive-length RLE run (`1 ≤ len ≤ 63` in `rudp_ackvec_s`). -/
structure Run where
  state   : AckState
  len     : Nat
  len_pos : 0 < len
  deriving Repr

/-- Undecayed Gilbert-Elliott estimator transition state. -/
structure GEState where
  c_gg      : Nat
  c_gb      : Nat
  c_bg      : Nat
  c_bb      : Nat
  ce_count  : Nat
  pkt_count : Nat
  last      : Option Bool
  deriving DecidableEq, Repr

/-- Add `w` to the transition counter `(fromBad → toBad)`. -/
def addTrans (w : Nat) (fromBad toBad : Bool) (s : GEState) : GEState :=
  match fromBad, toBad with
  | false, false => { s with c_gg := s.c_gg + w }
  | false, true  => { s with c_gb := s.c_gb + w }
  | true,  false => { s with c_bg := s.c_bg + w }
  | true,  true  => { s with c_bb := s.c_bb + w }

private theorem addTrans_zero (b1 b2 : Bool) (s : GEState) :
    addTrans 0 b1 b2 s = s := by
  cases b1 <;> cases b2 <;> simp [addTrans]

private theorem addTrans_add (w1 w2 : Nat) (b1 b2 : Bool) (s : GEState) :
    addTrans w2 b1 b2 (addTrans w1 b1 b2 s) = addTrans (w1 + w2) b1 b2 s := by
  cases b1 <;> cases b2 <;> simp [addTrans, Nat.add_assoc]

private theorem addTrans_last (w : Nat) (b1 b2 : Bool) (s : GEState) :
    (addTrans w b1 b2 s).last = s.last := by
  cases b1 <;> cases b2 <;> rfl

private theorem addTrans_ce (w : Nat) (b1 b2 : Bool) (s : GEState) :
    (addTrans w b1 b2 s).ce_count = s.ce_count := by
  cases b1 <;> cases b2 <;> rfl

private theorem addTrans_pkt (w : Nat) (b1 b2 : Bool) (s : GEState) :
    (addTrans w b1 b2 s).pkt_count = s.pkt_count := by
  cases b1 <;> cases b2 <;> rfl

/-- Single-packet GE transition step. -/
def stepPkt (scale : Nat) (s : GEState) (st : AckState) : GEState :=
  let cur := isBad st
  let s1 := match s.last with
    | none      => s
    | some prev => addTrans scale prev cur s
  let ceInc := if isCe st then scale else 0
  { s1 with
    ce_count  := s1.ce_count + ceInc
    pkt_count := s1.pkt_count + 1
    last      := some cur }

/-- Packet-by-packet ingestion over a list of packet states. -/
def evalPkts (scale : Nat) (s : GEState) (pkts : List AckState) : GEState :=
  pkts.foldl (stepPkt scale) s

/-- O(1)-per-run RLE ingestion step (exact undecayed model). -/
def stepRun (scale : Nat) (s : GEState) (r : Run) : GEState :=
  let cur := isBad r.state
  let s1 := match s.last with
    | none      => s
    | some prev => addTrans scale prev cur s
  let s2 := addTrans ((r.len - 1) * scale) cur cur s1
  let ceInc := if isCe r.state then r.len * scale else 0
  { s2 with
    ce_count  := s2.ce_count + ceInc
    pkt_count := s2.pkt_count + r.len
    last      := some cur }

/-- RLE-level ingestion over a list of runs. -/
def evalRuns (scale : Nat) (s : GEState) (runs : List Run) : GEState :=
  runs.foldl (stepRun scale) s

/-- Expand a list of RLE runs into its explicit packet list. -/
def expandRuns : List Run → List AckState
  | []      => []
  | r :: rs => List.replicate r.len r.state ++ expandRuns rs

private theorem evalPkts_append (scale : Nat) (s : GEState) (xs ys : List AckState) :
    evalPkts scale s (xs ++ ys) = evalPkts scale (evalPkts scale s xs) ys := by
  simp [evalPkts, List.foldl_append]

/-- Helper: ingesting `n` identical packets starting from a state whose `last = some (isBad st)`. -/
private theorem evalPkts_replicate_tail (scale : Nat) (n : Nat) (st : AckState) (s : GEState)
    (hlast : s.last = some (isBad st)) :
    evalPkts scale s (List.replicate n st) =
      let s1 := addTrans (n * scale) (isBad st) (isBad st) s
      let ceInc := if isCe st then n * scale else 0
      { s1 with
        ce_count  := s1.ce_count + ceInc
        pkt_count := s1.pkt_count + n
        last      := some (isBad st) } := by
  induction n generalizing s with
  | zero =>
    simp [evalPkts, addTrans_zero]
    cases s
    simp at hlast
    simp [hlast]
  | succ k ih =>
    simp only [List.replicate, evalPkts, List.foldl_cons]
    have hstep : stepPkt scale s st =
        let s1 := addTrans scale (isBad st) (isBad st) s
        let ceInc := if isCe st then scale else 0
        { s1 with
          ce_count  := s1.ce_count + ceInc
          pkt_count := s1.pkt_count + 1
          last      := some (isBad st) } := by
      simp [stepPkt, hlast]
    rw [hstep]
    have hlast' :
        ({ addTrans scale (isBad st) (isBad st) s with
          ce_count  := (addTrans scale (isBad st) (isBad st) s).ce_count +
                         (if isCe st then scale else 0)
          pkt_count := (addTrans scale (isBad st) (isBad st) s).pkt_count + 1
          last      := some (isBad st) }).last = some (isBad st) := rfl
    have hih := ih _ hlast'
    simp only [evalPkts] at hih
    rw [hih]
    have h_addTrans_comm_ce_pkt :
        ∀ (w : Nat) (t : GEState) (dc dp : Nat) (nl : Option Bool),
          addTrans w (isBad st) (isBad st)
            { t with ce_count := t.ce_count + dc, pkt_count := t.pkt_count + dp, last := nl } =
          { addTrans w (isBad st) (isBad st) t with
            ce_count  := (addTrans w (isBad st) (isBad st) t).ce_count + dc
            pkt_count := (addTrans w (isBad st) (isBad st) t).pkt_count + dp
            last      := nl } := by
      intro w t dc dp nl
      cases isBad st <;> simp [addTrans]
    rw [h_addTrans_comm_ce_pkt]
    rw [addTrans_add]
    have hmul : scale + k * scale = (k + 1) * scale := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul]
    simp only [addTrans_ce, addTrans_pkt]
    by_cases hce : isCe st = true
    · simp only [hce, ↓reduceIte, Nat.add_assoc, Nat.add_mul]
      rw [Nat.add_comm scale (k * scale)]
      simp [Nat.add_comm 1 k]
    · simp only [hce, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_assoc]
      simp [Nat.add_comm 1 k]

/-- Single-run equivalence between `stepRun` and `evalPkts` over `List.replicate`. -/
theorem stepRun_eq_evalPkts_replicate (scale : Nat) (s : GEState) (r : Run) :
    stepRun scale s r = evalPkts scale s (List.replicate r.len r.state) := by
  obtain ⟨st, len, hpos⟩ := r
  cases len with
  | zero => cases Nat.not_lt_zero 0 hpos
  | succ k =>
    simp only [List.replicate, evalPkts, List.foldl_cons]
    have htail := evalPkts_replicate_tail scale k st (stepPkt scale s st) rfl
    simp only [evalPkts] at htail
    rw [htail]
    simp only [stepRun, stepPkt, Nat.succ_sub_one]
    have hcomm :
        ∀ (w : Nat) (t : GEState) (dc dp : Nat) (nl : Option Bool),
          addTrans w (isBad st) (isBad st)
            { t with ce_count := t.ce_count + dc, pkt_count := t.pkt_count + dp, last := nl } =
          { addTrans w (isBad st) (isBad st) t with
            ce_count  := (addTrans w (isBad st) (isBad st) t).ce_count + dc
            pkt_count := (addTrans w (isBad st) (isBad st) t).pkt_count + dp
            last      := nl } := by
      intro w t dc dp nl
      cases isBad st <;> simp [addTrans]
    rw [hcomm]
    simp only [addTrans_ce, addTrans_pkt]
    by_cases hce : isCe st = true
    · simp only [hce, ↓reduceIte, Nat.add_assoc, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm scale (k * scale)]
      simp [Nat.add_comm 1 k]
    · simp only [hce, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_assoc]
      simp [Nat.add_comm 1 k]

/-- Theorem 1: Undecayed O(1)-per-run RLE ingestion produces the exact same
    `(c_gg, c_gb, c_bg, c_bb, ce_count, pkt_count, last)` state as packet-by-packet
    expansion over any list of runs. -/
theorem rle_transition_equiv (scale : Nat) (s : GEState) (runs : List Run) :
    evalRuns scale s runs = evalPkts scale s (expandRuns runs) := by
  induction runs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [evalRuns, List.foldl_cons, expandRuns]
    rw [evalPkts_append]
    rw [← stepRun_eq_evalPkts_replicate]
    exact ih (stepRun scale s r)

-- ============================================================================
-- 2. ECN-CE Loss Isolation
-- ============================================================================

/-- Replace `RECV` with `RECV_CE`, leaving `RECV_CE`, `LOST`, and `LOST_DROPPED` unchanged. -/
def markCeState : AckState → AckState
  | .recv => .recvCe
  | x     => x

/-- Lift `markCeState` to a run. -/
def markRunCe (r : Run) : Run :=
  ⟨markCeState r.state, r.len, r.len_pos⟩

private theorem isBad_markCe (st : AckState) : isBad (markCeState st) = isBad st := by
  cases st <;> rfl

/-- ECN-CE increment contributed when flipping a run to CE if it was `recv`. -/
def ceFlipDelta (scale : Nat) (r : Run) : Nat :=
  match r.state with
  | .recv => r.len * scale
  | _     => 0

theorem stepRun_markRunCe (scale : Nat) (s : GEState) (r : Run) :
    let sOrig := stepRun scale s r
    let sCe   := stepRun scale s (markRunCe r)
    sCe.c_gg = sOrig.c_gg ∧
    sCe.c_gb = sOrig.c_gb ∧
    sCe.c_bg = sOrig.c_bg ∧
    sCe.c_bb = sOrig.c_bb ∧
    sCe.pkt_count = sOrig.pkt_count ∧
    sCe.last = sOrig.last ∧
    sCe.ce_count = sOrig.ce_count + ceFlipDelta scale r := by
  cases r with
  | mk st len hpos =>
    cases st <;>
    · simp only [stepRun, markRunCe, markCeState, isBad, isCe, ceFlipDelta]
      cases s.last with
      | none => simp [addTrans]
      | some prev =>
        cases prev <;> simp [addTrans, Nat.add_assoc]

/-- Helper: transition fields & `last` depend only on `(c_gg, c_gb, c_bg, c_bb, pkt_count, last)`. -/
private theorem stepRun_state_eq_of_trans_eq (scale : Nat) (s1 s2 : GEState) (r1 r2 : Run)
    (hgg : s1.c_gg = s2.c_gg) (hgb : s1.c_gb = s2.c_gb)
    (hbg : s1.c_bg = s2.c_bg) (hbb : s1.c_bb = s2.c_bb)
    (hpkt : s1.pkt_count = s2.pkt_count) (hlast : s1.last = s2.last)
    (hbad : isBad r1.state = isBad r2.state) (hlen : r1.len = r2.len) :
    (stepRun scale s1 r1).c_gg = (stepRun scale s2 r2).c_gg ∧
    (stepRun scale s1 r1).c_gb = (stepRun scale s2 r2).c_gb ∧
    (stepRun scale s1 r1).c_bg = (stepRun scale s2 r2).c_bg ∧
    (stepRun scale s1 r1).c_bb = (stepRun scale s2 r2).c_bb ∧
    (stepRun scale s1 r1).pkt_count = (stepRun scale s2 r2).pkt_count ∧
    (stepRun scale s1 r1).last = (stepRun scale s2 r2).last := by
  simp only [stepRun, hbad, hlen, hlast]
  cases isBad r2.state <;> cases s2.last with
  | none => simp [addTrans, hgg, hgb, hbg, hbb, hpkt]
  | some p => cases p <;> simp [addTrans, hgg, hgb, hbg, hbb, hpkt]

/-- Theorem 2: Replacing any `RECV` runs with `RECV_CE` across an RLE list leaves all
    transition counts `(c_gg, c_gb, c_bg, c_bb)`, `pkt_count`, and `last` invariant,
    while incrementing `ce_count` by the sum of `r.len * scale` on the flipped runs
    (strictly greater whenever at least one `RECV` run is present and `scale > 0`). -/
theorem ecn_ce_loss_isolation (scale : Nat) (s : GEState) (runs : List Run) :
    let outOrig := evalRuns scale s runs
    let outCe   := evalRuns scale s (runs.map markRunCe)
    outCe.c_gg = outOrig.c_gg ∧
    outCe.c_gb = outOrig.c_gb ∧
    outCe.c_bg = outOrig.c_bg ∧
    outCe.c_bb = outOrig.c_bb ∧
    outCe.pkt_count = outOrig.pkt_count ∧
    outCe.last = outOrig.last ∧
    outCe.ce_count = outOrig.ce_count +
      (runs.foldl (fun acc r => acc + ceFlipDelta scale r) 0) := by
  have gen : ∀ (s1 s2 : GEState) (rs : List Run),
      s1.c_gg = s2.c_gg → s1.c_gb = s2.c_gb →
      s1.c_bg = s2.c_bg → s1.c_bb = s2.c_bb →
      s1.pkt_count = s2.pkt_count → s1.last = s2.last →
      ∀ (baseCe : Nat), s1.ce_count = s2.ce_count + baseCe →
      let oOrig := evalRuns scale s2 rs
      let oCe   := evalRuns scale s1 (rs.map markRunCe)
      oCe.c_gg = oOrig.c_gg ∧
      oCe.c_gb = oOrig.c_gb ∧
      oCe.c_bg = oOrig.c_bg ∧
      oCe.c_bb = oOrig.c_bb ∧
      oCe.pkt_count = oOrig.pkt_count ∧
      oCe.last = oOrig.last ∧
      oCe.ce_count = oOrig.ce_count +
        (rs.foldl (fun acc r => acc + ceFlipDelta scale r) baseCe) := by
    intro s1 s2 rs
    induction rs generalizing s1 s2 with
    | nil =>
      intro hgg hgb hbg hbb hpkt hlast baseCe hce
      simp [evalRuns, hgg, hgb, hbg, hbb, hpkt, hlast, hce]
    | cons r rs ih =>
      intro hgg hgb hbg hbb hpkt hlast baseCe hce
      simp only [List.map_cons, evalRuns, List.foldl_cons]
      have hbad : isBad (markRunCe r).state = isBad r.state := isBad_markCe r.state
      have hlen : (markRunCe r).len = r.len := rfl
      have htrans := stepRun_state_eq_of_trans_eq scale s1 s2 (markRunCe r) r
        hgg hgb hbg hbb hpkt hlast hbad hlen
      obtain ⟨hgg', hgb', hbg', hbb', hpkt', hlast'⟩ := htrans
      have hce' : (stepRun scale s1 (markRunCe r)).ce_count =
          (stepRun scale s2 r).ce_count + (baseCe + ceFlipDelta scale r) := by
        cases r with
        | mk st len hpos =>
          have hmce : ∀ (t : GEState) (b : Bool),
              (match t.last with | none => t | some prev => addTrans scale prev b t).ce_count =
              t.ce_count := by
            intro t b; cases t.last <;> simp [addTrans_ce]
          cases st <;>
          · simp [stepRun, markRunCe, markCeState, isCe, ceFlipDelta, addTrans_ce, hmce]
            omega
      exact ih (stepRun scale s1 (markRunCe r)) (stepRun scale s2 r)
        hgg' hgb' hbg' hbb' hpkt' hlast' (baseCe + ceFlipDelta scale r) hce'
  exact gen s s runs rfl rfl rfl rfl rfl rfl 0 (Nat.add_zero s.ce_count).symm

/-- Corollary: If `scale > 0` and at least one run has state `AckState.recv`,
    replacing `RECV` with `RECV_CE` strictly increases `ce_count`. -/
theorem ecn_ce_strictly_increments (scale : Nat) (hscale : 0 < scale) (s : GEState)
    (runs : List Run) (hr : ∃ r ∈ runs, r.state = .recv) :
    (evalRuns scale s runs).ce_count <
      (evalRuns scale s (runs.map markRunCe)).ce_count := by
  have h := ecn_ce_loss_isolation scale s runs
  have hce := h.2.2.2.2.2.2
  have hsum_pos : ∀ (acc : Nat) (rs : List Run),
      (∃ r ∈ rs, r.state = .recv) →
      0 < rs.foldl (fun a r => a + ceFlipDelta scale r) acc := by
    intro acc rs hex
    induction rs generalizing acc with
    | nil =>
      obtain ⟨r, hmem, _⟩ := hex
      cases hmem
    | cons r rs ih =>
      simp only [List.foldl_cons]
      obtain ⟨w, hwmem, hwr⟩ := hex
      cases List.mem_cons.mp hwmem with
      | inl heq =>
        subst heq
        have hpos_d : 0 < ceFlipDelta scale w := by
          simp [ceFlipDelta, hwr]
          exact Nat.mul_pos w.len_pos hscale
        have hmono : ∀ (xs : List Run) (a : Nat),
            a ≤ xs.foldl (fun u x => u + ceFlipDelta scale x) a := by
          intro xs a
          induction xs generalizing a with
          | nil => exact Nat.le_refl a
          | cons y ys ihy =>
            simp only [List.foldl_cons]
            exact Nat.le_trans (Nat.le_add_right a _) (ihy _)
        exact Nat.lt_of_lt_of_le (by omega) (hmono rs (acc + ceFlipDelta scale w))
      | inr htail =>
        exact ih (acc + ceFlipDelta scale r) ⟨w, htail, hwr⟩
  have hpos := hsum_pos 0 runs hr
  omega

-- ============================================================================
-- 3. Algebraic 2x2 Cauchy Nonsingularity over Characteristic-2 Field & MDS Recovery
-- ============================================================================

/-- Abstract characteristic-2 field axioms (e.g., `GF(256)` with `0x11D`). -/
structure Char2Field (F : Type) where
  zero         : F
  one          : F
  add          : F → F → F
  mul          : F → F → F
  inv          : F → F
  zero_ne_one  : zero ≠ one
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b, add a b = add b a
  add_zero     : ∀ a, add a zero = a
  add_self     : ∀ a, add a a = zero
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b, mul a b = mul b a
  mul_one      : ∀ a, mul a one = a
  mul_zero     : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

section Char2Algebra

variable {F : Type} (K : Char2Field F)

private theorem zero_add (a : F) : K.add K.zero a = a := by
  rw [K.add_comm, K.add_zero]

private theorem one_mul (a : F) : K.mul K.one a = a := by
  rw [K.mul_comm, K.mul_one]

private theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K.mul_zero]

private theorem right_distrib (a b c : F) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem add_eq_zero_iff (a b : F) : K.add a b = K.zero ↔ a = b := by
  constructor
  · intro h
    calc a = K.add a K.zero := (K.add_zero a).symm
         _ = K.add a (K.add b b) := by rw [K.add_self b]
         _ = K.add (K.add a b) b := (K.add_assoc a b b).symm
         _ = K.add K.zero b := by rw [h]
         _ = b := zero_add K b
  · intro h
    subst h
    exact K.add_self a

private theorem inv_mul_cancel (a : F) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm]
  exact K.mul_inv_cancel a ha

private theorem mul_ne_zero (a b : F) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro hab
  have h1 : K.mul (K.inv a) (K.mul a b) = K.zero := by
    rw [hab, K.mul_zero]
  rw [← K.mul_assoc, inv_mul_cancel K a ha, one_mul K b] at h1
  exact hb h1

private theorem add_right_cancel (a b c : F) (h : K.add a c = K.add b c) : a = b := by
  have h1 : K.add (K.add a c) c = K.add (K.add b c) c := by rw [h]
  rw [K.add_assoc, K.add_self c, K.add_zero] at h1
  rw [K.add_assoc, K.add_self c, K.add_zero] at h1
  exact h1

/-- Purely algebraic 2x2 Cauchy determinant nonsingularity in characteristic 2:
    no brute-force `128^4` enumeration required. -/
theorem cauchy_2x2_det_nonzero (x0 x1 y0 y1 : F)
    (hx : x0 ≠ x1) (hy : y0 ≠ y1)
    (h00 : x0 ≠ y0) (h01 : x0 ≠ y1) (h10 : x1 ≠ y0) (h11 : x1 ≠ y1) :
    let c00 := K.inv (K.add x0 y0)
    let c01 := K.inv (K.add x0 y1)
    let c10 := K.inv (K.add x1 y0)
    let c11 := K.inv (K.add x1 y1)
    K.add (K.mul c00 c11) (K.mul c01 c10) ≠ K.zero := by
  intro c00 c01 c10 c11 hdet
  have ha00 : K.add x0 y0 ≠ K.zero := fun h => h00 ((add_eq_zero_iff K x0 y0).mp h)
  have ha01 : K.add x0 y1 ≠ K.zero := fun h => h01 ((add_eq_zero_iff K x0 y1).mp h)
  have ha10 : K.add x1 y0 ≠ K.zero := fun h => h10 ((add_eq_zero_iff K x1 y0).mp h)
  have ha11 : K.add x1 y1 ≠ K.zero := fun h => h11 ((add_eq_zero_iff K x1 y1).mp h)
  have hcinv : K.mul c00 c11 = K.mul c01 c10 := (add_eq_zero_iff K _ _).mp hdet
  -- Cross-multiply by (x0+y0)*(x1+y1)*(x0+y1)*(x1+y0)
  have hmul :
      K.mul (K.mul (K.mul (K.add x0 y0) (K.add x1 y1)) (K.mul (K.add x0 y1) (K.add x1 y0)))
            (K.mul c00 c11) =
      K.mul (K.mul (K.mul (K.add x0 y0) (K.add x1 y1)) (K.mul (K.add x0 y1) (K.add x1 y0)))
            (K.mul c01 c10) := by
    rw [hcinv]
  have hlhs :
      K.mul (K.mul (K.mul (K.add x0 y0) (K.add x1 y1)) (K.mul (K.add x0 y1) (K.add x1 y0)))
            (K.mul c00 c11) =
      K.mul (K.add x0 y1) (K.add x1 y0) := by
    calc K.mul (K.mul (K.mul (K.add x0 y0) (K.add x1 y1)) (K.mul (K.add x0 y1) (K.add x1 y0)))
               (K.mul c00 c11)
        = K.mul (K.mul (K.add x0 y1) (K.add x1 y0))
                (K.mul (K.mul (K.add x0 y0) (K.add x1 y1)) (K.mul c00 c11)) := by
            rw [K.mul_comm (K.mul (K.add x0 y0) (K.add x1 y1)) _, K.mul_assoc]
      _ = K.mul (K.mul (K.add x0 y1) (K.add x1 y0))
                (K.mul (K.mul (K.add x0 y0) c00) (K.mul (K.add x1 y1) c11)) := by
            congr 1
            rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc (K.add x1 y1) c00 c11,
                K.mul_comm (K.add x1 y1) c00, K.mul_assoc c00 (K.add x1 y1) c11]
      _ = K.mul (K.mul (K.add x0 y1) (K.add x1 y0)) (K.mul K.one K.one) := by
            rw [K.mul_inv_cancel _ ha00, K.mul_inv_cancel _ ha11]
      _ = K.mul (K.add x0 y1) (K.add x1 y0) := by
            rw [K.mul_one, K.mul_one]
  have hrhs :
      K.mul (K.mul (K.mul (K.add x0 y0) (K.add x1 y1)) (K.mul (K.add x0 y1) (K.add x1 y0)))
            (K.mul c01 c10) =
      K.mul (K.add x0 y0) (K.add x1 y1) := by
    calc K.mul (K.mul (K.mul (K.add x0 y0) (K.add x1 y1)) (K.mul (K.add x0 y1) (K.add x1 y0)))
               (K.mul c01 c10)
        = K.mul (K.mul (K.add x0 y0) (K.add x1 y1))
                (K.mul (K.mul (K.add x0 y1) (K.add x1 y0)) (K.mul c01 c10)) := by
            rw [K.mul_assoc]
      _ = K.mul (K.mul (K.add x0 y0) (K.add x1 y1))
                (K.mul (K.mul (K.add x0 y1) c01) (K.mul (K.add x1 y0) c10)) := by
            congr 1
            rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc (K.add x1 y0) c01 c10,
                K.mul_comm (K.add x1 y0) c01, K.mul_assoc c01 (K.add x1 y0) c10]
      _ = K.mul (K.mul (K.add x0 y0) (K.add x1 y1)) (K.mul K.one K.one) := by
            rw [K.mul_inv_cancel _ ha01, K.mul_inv_cancel _ ha10]
      _ = K.mul (K.add x0 y0) (K.add x1 y1) := by
            rw [K.mul_one, K.mul_one]
  rw [hlhs, hrhs] at hmul
  -- Now (x0+y1)(x1+y0) = (x0+y0)(x1+y1), so their sum is zero.
  have hsum0 :
      K.add (K.mul (K.add x0 y1) (K.add x1 y0)) (K.mul (K.add x0 y0) (K.add x1 y1)) = K.zero :=
    (add_eq_zero_iff K _ _).mpr hmul
  -- Expand both products and cancel x0*x1 and y0*y1 in char 2 to get (x0+x1)*(y0+y1) = 0
  have hexpand :
      K.add (K.mul (K.add x0 y1) (K.add x1 y0)) (K.mul (K.add x0 y0) (K.add x1 y1)) =
      K.mul (K.add x0 x1) (K.add y0 y1) := by
    rw [right_distrib K x0 y1 (K.add x1 y0), K.left_distrib x0 x1 y0, K.left_distrib y1 x1 y0]
    rw [right_distrib K x0 y0 (K.add x1 y1), K.left_distrib x0 x1 y1, K.left_distrib y0 x1 y1]
    rw [right_distrib K x0 x1 (K.add y0 y1), K.left_distrib x0 y0 y1, K.left_distrib x1 y0 y1]
    -- Reassociate and cancel x0*x1 and y0*y1 using char-2 commutativity & add_self
    have hy10 : K.mul y1 y0 = K.mul y0 y1 := K.mul_comm y1 y0
    have hy1x1 : K.mul y1 x1 = K.mul x1 y1 := K.mul_comm y1 x1
    have hy0x1 : K.mul y0 x1 = K.mul x1 y0 := K.mul_comm y0 x1
    rw [hy10, hy1x1, hy0x1]
    -- Prove equality of the two 4-term characteristic-2 sums by adding common pairs
    -- LHS = ((a + b) + (c + d)) + ((a + c) + (b + d)) where a=x0x1, b=x0y0, c=x1y1, d=y0y1
    -- RHS = (b + x0y1) + (x1y0 + c) -- wait, in the first line:
    -- L1 = (x0*x1 + x0*y0) + (x1*y1 + y0*y1)
    -- L2 = (x0*x1 + x0*y1) + (x1*y0 + y0*y1)
    -- R  = (x0*y0 + x0*y1) + (x1*y0 + x1*y1)
    let a := K.mul x0 x1
    let b := K.mul x0 y0
    let c := K.mul x1 y1
    let d := K.mul y0 y1
    let e := K.mul x0 y1
    let f := K.mul x1 y0
    change K.add (K.add (K.add a b) (K.add c d)) (K.add (K.add a e) (K.add f d)) =
           K.add (K.add b e) (K.add f c)
    -- Group (a+d) out of both sides and cancel in F_2:
    have lhs_simp :
        K.add (K.add (K.add a b) (K.add c d)) (K.add (K.add a e) (K.add f d)) =
        K.add (K.add b c) (K.add e f) := by
      -- Group (a+d) out of both sides
      have p1 : K.add (K.add a b) (K.add c d) = K.add (K.add a d) (K.add b c) := by
        rw [K.add_assoc a b (K.add c d), K.add_comm b (K.add c d),
            K.add_assoc c d b, K.add_comm d b, ← K.add_assoc c b d,
            K.add_comm (K.add c b) d, ← K.add_assoc a d (K.add c b),
            K.add_comm c b]
      have p2 : K.add (K.add a e) (K.add f d) = K.add (K.add a d) (K.add e f) := by
        rw [K.add_assoc a e (K.add f d), K.add_comm e (K.add f d),
            K.add_assoc f d e, K.add_comm d e, ← K.add_assoc f e d,
            K.add_comm (K.add f e) d, ← K.add_assoc a d (K.add f e),
            K.add_comm f e]
      rw [p1, p2]
      let g := K.add a d
      let x := K.add b c
      let y := K.add e f
      calc K.add (K.add g x) (K.add g y)
          = K.add g (K.add x (K.add g y)) := by rw [K.add_assoc]
        _ = K.add g (K.add g (K.add x y)) := by
              congr 1; rw [← K.add_assoc, K.add_comm x g, K.add_assoc]
        _ = K.add (K.add g g) (K.add x y) := by rw [← K.add_assoc]
        _ = K.add x y := by rw [K.add_self g, zero_add K]
    rw [lhs_simp]
    -- Now (b + c) + (e + f) = (b + e) + (f + c)
    rw [K.add_assoc b c (K.add e f), K.add_comm c (K.add e f),
        K.add_assoc e f c, K.add_assoc b e (K.add f c)]
  rw [hexpand] at hsum0
  have hdx : K.add x0 x1 ≠ K.zero := fun h => hx ((add_eq_zero_iff K x0 x1).mp h)
  have hdy : K.add y0 y1 ≠ K.zero := fun h => hy ((add_eq_zero_iff K y0 y1).mp h)
  exact mul_ne_zero K (K.add x0 x1) (K.add y0 y1) hdx hdy hsum0

/-- Explicit matrix-vector product over `Char2Field`. -/
def matVec {L : Nat} (M : Fin L → Fin L → F) (v : Fin L → F) (i : Fin L) : F :=
  (List.finRange L).foldl (fun acc j => K.add acc (K.mul (M i j) (v j))) K.zero

/-- Left-invertibility predicate for an `L x L` matrix over `Char2Field F`:
    `Minv` is a left inverse of `M` when `∀ v i, matVec K Minv (matVec K M v) i = v i`. -/
def IsLeftInverse {L : Nat} (Minv M : Fin L → Fin L → F) : Prop :=
  ∀ (v : Fin L → F) (i : Fin L), matVec K Minv (matVec K M v) i = v i

/-- Theorem 3b (Threshold MDS Recovery):
    If `losses ≤ r` and the `losses × losses` erasure submatrix `M` is invertible
    (admits a left inverse `Minv`), then any erased source vector `u` satisfying `M u = rhs`
    is uniquely recovered as `u = Minv rhs`. -/
theorem mds_recovery_threshold (r losses : Nat) (_hle : losses ≤ r)
    (M Minv : Fin losses → Fin losses → F)
    (hinv : IsLeftInverse K Minv M)
    (u v rhs : Fin losses → F)
    (hu : matVec K M u = rhs) (hv : matVec K M v = rhs) :
    u = v ∧ (∀ i, u i = matVec K Minv rhs i) := by
  have hrec_u : ∀ i, u i = matVec K Minv rhs i := by
    intro i
    rw [← hu]
    exact (hinv u i).symm
  have hrec_v : ∀ i, v i = matVec K Minv rhs i := by
    intro i
    rw [← hv]
    exact (hinv v i).symm
  refine ⟨?_, hrec_u⟩
  funext i
  exact (hrec_u i).trans (hrec_v i).symm

/-- Constructive 2x2 Cauchy inverse over `Char2Field F`:
    combining `cauchy_2x2_det_nonzero` with the explicit adjugate inverse proves
    that any `2` erasures (`2 ≤ r`) under distinct `x0 ≠ x1`, `y0 ≠ y1` and disjoint
    `x_i ≠ y_j` admit exact recovery! -/
theorem cauchy_2x2_invertible (x0 x1 y0 y1 : F)
    (hx : x0 ≠ x1) (hy : y0 ≠ y1)
    (h00 : x0 ≠ y0) (h01 : x0 ≠ y1) (h10 : x1 ≠ y0) (h11 : x1 ≠ y1) :
    let M : Fin 2 → Fin 2 → F := fun i j =>
      match i.1, j.1 with
      | 0, 0 => K.inv (K.add x0 y0)
      | 0, _ => K.inv (K.add x0 y1)
      | _, 0 => K.inv (K.add x1 y0)
      | _, _ => K.inv (K.add x1 y1)
    ∃ Minv : Fin 2 → Fin 2 → F, IsLeftInverse K Minv M := by
  intro M
  let c00 := K.inv (K.add x0 y0)
  let c01 := K.inv (K.add x0 y1)
  let c10 := K.inv (K.add x1 y0)
  let c11 := K.inv (K.add x1 y1)
  let det := K.add (K.mul c00 c11) (K.mul c01 c10)
  have hdet : det ≠ K.zero := cauchy_2x2_det_nonzero K x0 x1 y0 y1 hx hy h00 h01 h10 h11
  let dInv := K.inv det
  let Minv : Fin 2 → Fin 2 → F := fun i j =>
    match i.1, j.1 with
    | 0, 0 => K.mul dInv c11
    | 0, _ => K.mul dInv c01
    | _, 0 => K.mul dInv c10
    | _, _ => K.mul dInv c00
  refine ⟨Minv, ?_⟩
  intro v i
  have hfin2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
  have hmv : ∀ (A : Fin 2 → Fin 2 → F) (w : Fin 2 → F) (r : Fin 2),
      matVec K A w r =
        K.add (K.mul (A r ⟨0, by decide⟩) (w ⟨0, by decide⟩))
              (K.mul (A r ⟨1, by decide⟩) (w ⟨1, by decide⟩)) := by
    intro A w r
    simp [matVec, hfin2, zero_add]
  have hdet_inv : K.mul dInv det = K.one := inv_mul_cancel K det hdet
  rcases i with ⟨idx, hidx⟩
  have h01_cases : idx = 0 ∨ idx = 1 := by omega
  rcases h01_cases with rfl | rfl
  · rw [hmv Minv (matVec K M v) ⟨0, hidx⟩]
    rw [hmv M v ⟨0, by decide⟩, hmv M v ⟨1, by decide⟩]
    change K.add
        (K.mul (K.mul dInv c11) (K.add (K.mul c00 (v ⟨0, by decide⟩)) (K.mul c01 (v ⟨1, by decide⟩))))
        (K.mul (K.mul dInv c01) (K.add (K.mul c10 (v ⟨0, by decide⟩)) (K.mul c11 (v ⟨1, by decide⟩))))
      = v ⟨0, by decide⟩
    rw [K.left_distrib, K.left_distrib]
    have t1 : K.mul (K.mul dInv c11) (K.mul c00 (v ⟨0, by decide⟩)) =
        K.mul (K.mul dInv (K.mul c00 c11)) (v ⟨0, by decide⟩) := by
      rw [K.mul_comm c00 _, ← K.mul_assoc (K.mul dInv c11) (v ⟨0, by decide⟩) c00]
      rw [K.mul_comm (K.mul dInv c11) (v ⟨0, by decide⟩), K.mul_assoc (v ⟨0, by decide⟩) _ c00]
      rw [K.mul_comm (v ⟨0, by decide⟩) _, K.mul_assoc dInv c11 c00, K.mul_comm c11 c00]
    have t2 : K.mul (K.mul dInv c11) (K.mul c01 (v ⟨1, by decide⟩)) =
        K.mul (K.mul dInv (K.mul c11 c01)) (v ⟨1, by decide⟩) := by
      rw [← K.mul_assoc (K.mul dInv c11) c01 (v ⟨1, by decide⟩), K.mul_assoc dInv c11 c01]
    have t3 : K.mul (K.mul dInv c01) (K.mul c10 (v ⟨0, by decide⟩)) =
        K.mul (K.mul dInv (K.mul c01 c10)) (v ⟨0, by decide⟩) := by
      rw [← K.mul_assoc (K.mul dInv c01) c10 (v ⟨0, by decide⟩), K.mul_assoc dInv c01 c10]
    have t4 : K.mul (K.mul dInv c01) (K.mul c11 (v ⟨1, by decide⟩)) =
        K.mul (K.mul dInv (K.mul c11 c01)) (v ⟨1, by decide⟩) := by
      rw [← K.mul_assoc (K.mul dInv c01) c11 (v ⟨1, by decide⟩), K.mul_assoc dInv c01 c11,
          K.mul_comm c01 c11]
    rw [t1, t2, t3, t4]
    let p0 := K.mul (K.mul dInv (K.mul c00 c11)) (v ⟨0, by decide⟩)
    let q0 := K.mul (K.mul dInv (K.mul c01 c10)) (v ⟨0, by decide⟩)
    let p1 := K.mul (K.mul dInv (K.mul c11 c01)) (v ⟨1, by decide⟩)
    change K.add (K.add p0 p1) (K.add q0 p1) = v ⟨0, by decide⟩
    have hre : K.add (K.add p0 p1) (K.add q0 p1) = K.add p0 q0 := by
      rw [K.add_assoc p0 p1 (K.add q0 p1), K.add_comm q0 p1,
          ← K.add_assoc p1 p1 q0, K.add_self p1, zero_add K]
    rw [hre]
    change K.add (K.mul (K.mul dInv (K.mul c00 c11)) (v ⟨0, by decide⟩))
                 (K.mul (K.mul dInv (K.mul c01 c10)) (v ⟨0, by decide⟩)) = v ⟨0, by decide⟩
    rw [← right_distrib K, ← K.left_distrib dInv (K.mul c00 c11) (K.mul c01 c10)]
    change K.mul (K.mul dInv det) (v ⟨0, by decide⟩) = v ⟨0, by decide⟩
    rw [hdet_inv, one_mul K]
  · rw [hmv Minv (matVec K M v) ⟨1, hidx⟩]
    rw [hmv M v ⟨0, by decide⟩, hmv M v ⟨1, by decide⟩]
    change K.add
        (K.mul (K.mul dInv c10) (K.add (K.mul c00 (v ⟨0, by decide⟩)) (K.mul c01 (v ⟨1, by decide⟩))))
        (K.mul (K.mul dInv c00) (K.add (K.mul c10 (v ⟨0, by decide⟩)) (K.mul c11 (v ⟨1, by decide⟩))))
      = v ⟨1, by decide⟩
    rw [K.left_distrib, K.left_distrib]
    have t1 : K.mul (K.mul dInv c10) (K.mul c00 (v ⟨0, by decide⟩)) =
        K.mul (K.mul dInv (K.mul c10 c00)) (v ⟨0, by decide⟩) := by
      rw [← K.mul_assoc (K.mul dInv c10) c00 (v ⟨0, by decide⟩), K.mul_assoc dInv c10 c00]
    have t2 : K.mul (K.mul dInv c10) (K.mul c01 (v ⟨1, by decide⟩)) =
        K.mul (K.mul dInv (K.mul c01 c10)) (v ⟨1, by decide⟩) := by
      rw [← K.mul_assoc (K.mul dInv c10) c01 (v ⟨1, by decide⟩), K.mul_assoc dInv c10 c01,
          K.mul_comm c10 c01]
    have t3 : K.mul (K.mul dInv c00) (K.mul c10 (v ⟨0, by decide⟩)) =
        K.mul (K.mul dInv (K.mul c10 c00)) (v ⟨0, by decide⟩) := by
      rw [← K.mul_assoc (K.mul dInv c00) c10 (v ⟨0, by decide⟩), K.mul_assoc dInv c00 c10,
          K.mul_comm c00 c10]
    have t4 : K.mul (K.mul dInv c00) (K.mul c11 (v ⟨1, by decide⟩)) =
        K.mul (K.mul dInv (K.mul c00 c11)) (v ⟨1, by decide⟩) := by
      rw [← K.mul_assoc (K.mul dInv c00) c11 (v ⟨1, by decide⟩), K.mul_assoc dInv c00 c11]
    rw [t1, t2, t3, t4]
    let p0 := K.mul (K.mul dInv (K.mul c10 c00)) (v ⟨0, by decide⟩)
    let p1 := K.mul (K.mul dInv (K.mul c01 c10)) (v ⟨1, by decide⟩)
    let q1 := K.mul (K.mul dInv (K.mul c00 c11)) (v ⟨1, by decide⟩)
    change K.add (K.add p0 p1) (K.add p0 q1) = v ⟨1, by decide⟩
    have hre : K.add (K.add p0 p1) (K.add p0 q1) = K.add q1 p1 := by
      rw [K.add_comm p0 p1, K.add_assoc p1 p0 (K.add p0 q1), ← K.add_assoc p0 p0 q1,
          K.add_self p0, zero_add K, K.add_comm p1 q1]
    rw [hre]
    change K.add (K.mul (K.mul dInv (K.mul c00 c11)) (v ⟨1, by decide⟩))
                 (K.mul (K.mul dInv (K.mul c01 c10)) (v ⟨1, by decide⟩)) = v ⟨1, by decide⟩
    rw [← right_distrib K, ← K.left_distrib dInv (K.mul c00 c11) (K.mul c01 c10)]
    change K.mul (K.mul dInv det) (v ⟨1, by decide⟩) = v ⟨1, by decide⟩
    rw [hdet_inv, one_mul K]

end Char2Algebra

-- ============================================================================
-- 4. Closed-Loop Rate Conservation
-- ============================================================================

/-- Theorem 4: Closed-loop media-pacer rate conservation.
    Setting `R_media = floor(k * R_pacer / (k + r))` guarantees
    `R_media * (k + r) ≤ k * R_pacer`, and the tight integer wire rate
    `R_wire = ceil(R_media * (k + r) / k)` satisfies
    `R_media * (k + r) ≤ k * R_wire ∧ R_wire ≤ R_pacer`. -/
theorem closed_loop_rate_conservation (k r R_pacer : Nat) (hk : 0 < k) :
    let R_media := (k * R_pacer) / (k + r)
    let R_wire  := (R_media * (k + r) + (k - 1)) / k
    R_media * (k + r) ≤ k * R_pacer ∧
    R_media * (k + r) ≤ k * R_wire ∧
    R_wire ≤ R_pacer := by
  intro R_media R_wire
  have h1 : R_media * (k + r) ≤ k * R_pacer := by
    exact Nat.div_mul_le_self (k * R_pacer) (k + r)
  have h2 : R_media * (k + r) ≤ k * R_wire := by
    have hdm := Nat.div_add_mod (R_media * (k + r) + (k - 1)) k
    have hmod : (R_media * (k + r) + (k - 1)) % k ≤ k - 1 := by
      have hlt := Nat.mod_lt (R_media * (k + r) + (k - 1)) hk
      omega
    change R_media * (k + r) ≤ k * ((R_media * (k + r) + (k - 1)) / k)
    omega
  have h3 : R_wire ≤ R_pacer := by
    have hnum : R_media * (k + r) + (k - 1) ≤ k * R_pacer + (k - 1) := by omega
    have hmono : (R_media * (k + r) + (k - 1)) / k ≤ (k * R_pacer + (k - 1)) / k :=
      Nat.div_le_div_right hnum
    have hright : (k * R_pacer + (k - 1)) / k = R_pacer := by
      rw [Nat.add_comm (k * R_pacer) (k - 1), Nat.add_mul_div_left (k - 1) R_pacer hk]
      have hlt : k - 1 < k := by omega
      rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact Nat.le_trans hmono (Nat.le_of_eq hright)
  exact ⟨h1, h2, h3⟩

-- ============================================================================
-- 5. Deadline Budget Feasibility
-- ============================================================================

/-- Theorem 5: `frame_id` deadline budget feasibility.
    If `k + r ≤ N_budget = floor(R_pacer * t_rem / (1000000 * B_pkt))`,
    then transmitting `k + r` wire packets of size `B_pkt` at rate `R_pacer`
    fits within the remaining deadline `t_rem` microseconds:
    `(k + r) * B_pkt * 1000000 ≤ R_pacer * t_rem`. -/
theorem deadline_budget_feasibility (k r B_pkt R_pacer t_rem : Nat)
    (_hB : 0 < B_pkt) :
    let N_budget := (R_pacer * t_rem) / (1000000 * B_pkt)
    k + r ≤ N_budget →
    (k + r) * B_pkt * 1000000 ≤ R_pacer * t_rem := by
  intro N_budget hle
  have h1 : (k + r) * (1000000 * B_pkt) ≤ N_budget * (1000000 * B_pkt) :=
    Nat.mul_le_mul_right (1000000 * B_pkt) hle
  have h2 : N_budget * (1000000 * B_pkt) ≤ R_pacer * t_rem :=
    Nat.div_mul_le_self (R_pacer * t_rem) (1000000 * B_pkt)
  have hassoc : (k + r) * B_pkt * 1000000 = (k + r) * (1000000 * B_pkt) := by
    rw [Nat.mul_assoc, Nat.mul_comm B_pkt 1000000]
  rw [hassoc]
  exact Nat.le_trans h1 h2

-- ============================================================================
-- Axiom Verification (Must be strictly within {propext, Classical.choice, Quot.sound})
-- ============================================================================

#print axioms ZcrudpFecGE.rle_transition_equiv
#print axioms ZcrudpFecGE.ecn_ce_loss_isolation
#print axioms ZcrudpFecGE.ecn_ce_strictly_increments
#print axioms ZcrudpFecGE.cauchy_2x2_det_nonzero
#print axioms ZcrudpFecGE.mds_recovery_threshold
#print axioms ZcrudpFecGE.cauchy_2x2_invertible
#print axioms ZcrudpFecGE.closed_loop_rate_conservation
#print axioms ZcrudpFecGE.deadline_budget_feasibility

#print axioms stepRun_eq_evalPkts_replicate
#print axioms stepRun_markRunCe

end ZcrudpFecGE
