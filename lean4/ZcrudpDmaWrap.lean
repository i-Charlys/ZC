/-
  ZcrudpDmaWrap.lean — Pure Lean 4.36.0 Core (zero Mathlib)

  Formal verification of Problem #5 grounded in zcrudp:
    1. rudp_page_pool_s State Machine (Tier 1 ReBAR / Tier 2 Pinned Ring):
       - Disjoint partition (free_stack |_| live_allocated |_| release_queue = {0..N-1})
       - DMA / protocol UAF freedom (proto_refs > 0 \/ io_refs > 0 -> live & not in free/release)
       - Generation ABA guard (gen >= 1, wrap 65535 -> 1 skipping 0, stale extent rejected)
       - Subextent bounds (len > 0 /\ offset + len <= 4096)
    2. AEAD-Before-Mutation Invariant:
       - Two-phase RX (precheckReplay /\ verifyAead /\ pass1Validate before commit)
       - Any failure leaves State' = State identically
       - Committed nonce is rejected idempotently on replay (including window advance)
    3. Modular 16-Bit Wrap-Around Comparators:
       - fecSeqAfter (1 <= d < 32768) vs ackvecGapOk (d <= 32768)
       - Two's-complement equivalence, irreflexivity, asymmetry, antipodal d = 32768 split
       - Windowed strict total order for any contiguous window W <= 32768
         (covering W = 64, 16, 512, <= 2016, <= 65)
       - Constructive non-transitivity counterexample (0, 25000, 50000)
       - Injective 32-bit SACK mapping (offset = base_offset + 1 + bit < rel_count <= 65)
-/

namespace ZcrudpDmaWrap

/-! =========================================================================
    Part 1: Modular 16-Bit Wrap-Around Comparators & 32-Bit SACK Mapping
    ========================================================================= -/

def MOD16 : Nat := 65536
def HALF16 : Nat := 32768

def u16Mod (n : Nat) : Nat := n % MOD16

def u16Diff (a b : Nat) : Nat := (u16Mod a + MOD16 - u16Mod b) % MOD16

def fecSeqAfter (a b : Nat) : Prop :=
  1 ≤ u16Diff a b ∧ u16Diff a b < HALF16

def ackvecGapOk (seq expected : Nat) : Prop :=
  u16Diff seq expected ≤ HALF16

def i16Signed (d : Nat) : Int :=
  if d < HALF16 then (d : Int) else (d : Int) - (MOD16 : Int)

theorem u16Diff_lt (a b : Nat) : u16Diff a b < MOD16 := by
  unfold u16Diff MOD16
  omega

theorem u16Diff_self (a : Nat) : u16Diff a a = 0 := by
  unfold u16Diff u16Mod MOD16
  have h : a % 65536 < 65536 := Nat.mod_lt a (by decide)
  omega

theorem u16Diff_add_cancel (a b : Nat) :
    u16Mod (u16Mod b + u16Diff a b) = u16Mod a := by
  unfold u16Diff u16Mod MOD16
  have ha : a % 65536 < 65536 := Nat.mod_lt a (by decide)
  have hb : b % 65536 < 65536 := Nat.mod_lt b (by decide)
  omega

theorem u16Diff_sym_sum (a b : Nat) (hne : u16Mod a ≠ u16Mod b) :
    u16Diff a b + u16Diff b a = MOD16 := by
  unfold u16Diff u16Mod MOD16 at *
  have ha : a % 65536 < 65536 := Nat.mod_lt a (by decide)
  have hb : b % 65536 < 65536 := Nat.mod_lt b (by decide)
  omega

theorem fecSeqAfter_iff_i16Pos (a b : Nat) :
    fecSeqAfter a b ↔ i16Signed (u16Diff a b) > 0 := by
  unfold fecSeqAfter i16Signed HALF16 MOD16
  have hlt : u16Diff a b < 65536 := u16Diff_lt a b
  by_cases hc : u16Diff a b < 32768
  · simp [hc]
    omega
  · simp [hc]
    omega

theorem fecSeqAfter_irrefl (a : Nat) : ¬ fecSeqAfter a a := by
  unfold fecSeqAfter
  rw [u16Diff_self]
  omega

theorem fecSeqAfter_asym (a b : Nat) : fecSeqAfter a b → ¬ fecSeqAfter b a := by
  intro hab hba
  unfold fecSeqAfter HALF16 at *
  have hne : u16Mod a ≠ u16Mod b := by
    intro heq
    have hd : u16Diff a b = 0 := by
      unfold u16Diff
      rw [heq]
      have hb : u16Mod b < MOD16 := Nat.mod_lt b (by decide)
      unfold MOD16 at *
      omega
    omega
  have hsum := u16Diff_sym_sum a b hne
  unfold MOD16 at hsum
  omega

theorem antipodal_split (a b : Nat) (hant : u16Diff a b = HALF16) :
    ¬ fecSeqAfter a b ∧ ¬ fecSeqAfter b a ∧ ackvecGapOk a b := by
  have hne : u16Mod a ≠ u16Mod b := by
    intro heq
    have hd : u16Diff a b = 0 := by
      unfold u16Diff
      rw [heq]
      have hb : u16Mod b < MOD16 := Nat.mod_lt b (by decide)
      unfold MOD16 at *
      omega
    unfold HALF16 at hant
    omega
  have hsum := u16Diff_sym_sum a b hne
  have hba : u16Diff b a = HALF16 := by
    unfold HALF16 MOD16 at *
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold fecSeqAfter HALF16 at *
    omega
  · unfold fecSeqAfter HALF16 at *
    omega
  · unfold ackvecGapOk HALF16 at *
    omega

theorem ackvecGapOk_self (a : Nat) : ackvecGapOk a a := by
  unfold ackvecGapOk HALF16
  rw [u16Diff_self]
  omega

theorem ackvecGapOk_antipodal_vs_above (a b : Nat) :
    (u16Diff a b = HALF16 → ackvecGapOk a b) ∧
    (u16Diff a b = HALF16 + 1 → ¬ ackvecGapOk a b) := by
  unfold ackvecGapOk HALF16
  constructor <;> intro h <;> omega

theorem non_transitivity_counterexample :
    fecSeqAfter 25000 0 ∧ fecSeqAfter 50000 25000 ∧ ¬ fecSeqAfter 50000 0 := by
  unfold fecSeqAfter u16Diff u16Mod MOD16 HALF16
  decide

def inWindow (base W x : Nat) : Prop :=
  x < MOD16 ∧ u16Diff x base < W

theorem u16Diff_inWindow_sub {base W x y : Nat}
    (hx : inWindow base W x) (hy : inWindow base W y) (hW : W ≤ HALF16) :
    u16Diff x base ≥ u16Diff y base →
    u16Diff x y = u16Diff x base - u16Diff y base := by
  intro hge
  unfold inWindow at hx hy
  unfold u16Diff u16Mod MOD16 HALF16 at *
  have hxb : x % 65536 < 65536 := Nat.mod_lt x (by decide)
  have hyb : y % 65536 < 65536 := Nat.mod_lt y (by decide)
  have hbb : base % 65536 < 65536 := Nat.mod_lt base (by decide)
  omega

theorem window_irrefl (x : Nat) : ¬ fecSeqAfter x x :=
  fecSeqAfter_irrefl x

theorem window_asym (x y : Nat) : fecSeqAfter x y → ¬ fecSeqAfter y x :=
  fecSeqAfter_asym x y

theorem window_trans {base W x y z : Nat}
    (hx : inWindow base W x) (hy : inWindow base W y) (hz : inWindow base W z)
    (hW : W ≤ HALF16)
    (hxy : fecSeqAfter x y) (hyz : fecSeqAfter y z) :
    fecSeqAfter x z := by
  have hdx : u16Diff x base < W := hx.2
  have hdy : u16Diff y base < W := hy.2
  have hdz : u16Diff z base < W := hz.2
  have h_yx_le : u16Diff y base < u16Diff x base := by
    by_cases hle : u16Diff y base ≥ u16Diff x base
    · have hsub := u16Diff_inWindow_sub hy hx hW hle
      have hyx_pos : 1 ≤ u16Diff y x ∨ u16Diff y x = 0 := by omega
      cases hyx_pos with
      | inl hpos =>
        have hyx_lt : u16Diff y x < HALF16 := by omega
        exact absurd ⟨hpos, hyx_lt⟩ (fecSeqAfter_asym x y hxy)
      | inr hz0 =>
        have hxy0 : u16Diff x y = 0 := by
          unfold u16Diff u16Mod MOD16 at *
          have hxb : x % 65536 < 65536 := Nat.mod_lt x (by decide)
          have hyb : y % 65536 < 65536 := Nat.mod_lt y (by decide)
          omega
        unfold fecSeqAfter at hxy
        omega
    · omega
  have h_zy_le : u16Diff z base < u16Diff y base := by
    by_cases hle : u16Diff z base ≥ u16Diff y base
    · have hsub := u16Diff_inWindow_sub hz hy hW hle
      have hzy_pos : 1 ≤ u16Diff z y ∨ u16Diff z y = 0 := by omega
      cases hzy_pos with
      | inl hpos =>
        have hzy_lt : u16Diff z y < HALF16 := by omega
        exact absurd ⟨hpos, hzy_lt⟩ (fecSeqAfter_asym y z hyz)
      | inr hz0 =>
        have hyz0 : u16Diff y z = 0 := by
          unfold u16Diff u16Mod MOD16 at *
          have hyb : y % 65536 < 65536 := Nat.mod_lt y (by decide)
          have hzb : z % 65536 < 65536 := Nat.mod_lt z (by decide)
          omega
        unfold fecSeqAfter at hyz
        omega
    · omega
  have h_zx : u16Diff x base ≥ u16Diff z base := by omega
  have hsub := u16Diff_inWindow_sub hx hz hW h_zx
  unfold fecSeqAfter
  omega

theorem window_trichotomy {base W x y : Nat}
    (hx : inWindow base W x) (hy : inWindow base W y) (hW : W ≤ HALF16) :
    x = y ∨ fecSeqAfter x y ∨ fecSeqAfter y x := by
  have hdx : u16Diff x base < W := hx.2
  have hdy : u16Diff y base < W := hy.2
  by_cases hlt : u16Diff x base < u16Diff y base
  · right; right
    have hsub := u16Diff_inWindow_sub hy hx hW (by omega)
    unfold fecSeqAfter
    omega
  · by_cases hgt : u16Diff y base < u16Diff x base
    · right; left
      have hsub := u16Diff_inWindow_sub hx hy hW (by omega)
      unfold fecSeqAfter
      omega
    · left
      have heq : u16Diff x base = u16Diff y base := by omega
      have hxlt : x < MOD16 := hx.1
      have hylt : y < MOD16 := hy.1
      unfold u16Diff u16Mod MOD16 at *
      have hbb : base % 65536 < 65536 := Nat.mod_lt base (by decide)
      omega

theorem zcrudp_windows_strict_total_order (W : Nat)
    (hW_cases : W = 64 ∨ W = 16 ∨ W = 512 ∨ W ≤ 2016 ∨ W ≤ 65) :
    ∀ base x y z,
      inWindow base W x → inWindow base W y → inWindow base W z →
      (¬ fecSeqAfter x x) ∧
      (fecSeqAfter x y → ¬ fecSeqAfter y x) ∧
      (fecSeqAfter x y → fecSeqAfter y z → fecSeqAfter x z) ∧
      (x = y ∨ fecSeqAfter x y ∨ fecSeqAfter y x) := by
  have hW : W ≤ HALF16 := by
    unfold HALF16
    rcases hW_cases with h | h | h | h | h <;> omega
  intro base x y z hx hy hz
  exact ⟨window_irrefl x, window_asym x y, window_trans hx hy hz hW, window_trichotomy hx hy hW⟩

def sackOffset (ack tailSeq bit : Nat) : Nat :=
  u16Diff ack tailSeq + 1 + bit

def sackValid (ack tailSeq relCount bit : Nat) : Prop :=
  bit < 32 ∧ relCount ≤ 65 ∧ sackOffset ack tailSeq bit < relCount

theorem sackValid_bounds {ack tailSeq relCount bit : Nat}
    (hv : sackValid ack tailSeq relCount bit) :
    sackOffset ack tailSeq bit < 65 ∧ sackOffset ack tailSeq bit < HALF16 := by
  unfold sackValid HALF16 at *
  omega

theorem sackOffset_injective {ack tailSeq b1 b2 : Nat}
    (heq : sackOffset ack tailSeq b1 = sackOffset ack tailSeq b2) : b1 = b2 := by
  unfold sackOffset at heq
  omega

theorem sackSeq_injective {ack b1 b2 : Nat}
    (hb1 : b1 < 32) (hb2 : b2 < 32)
    (heq : u16Mod (ack + 1 + b1) = u16Mod (ack + 1 + b2)) : b1 = b2 := by
  unfold u16Mod MOD16 at heq
  omega

theorem u16Diff_add_off (n off : Nat) (hoff : off < MOD16) :
    u16Diff (u16Mod (n + off)) n = off := by
  unfold u16Diff u16Mod MOD16 at *
  have hn : n % 65536 < 65536 := Nat.mod_lt n (by decide)
  omega

theorem sackSeq_matches_and_inWindow {ack tailSeq relCount bit : Nat}
    (hv : sackValid ack tailSeq relCount bit) :
    u16Mod (tailSeq + sackOffset ack tailSeq bit) = u16Mod (ack + 1 + bit) ∧
    inWindow tailSeq 65 (u16Mod (ack + 1 + bit)) := by
  have hbounds := sackValid_bounds hv
  have hcancel := u16Diff_add_cancel ack tailSeq
  unfold sackOffset at *
  have hstep : u16Mod (tailSeq + (u16Diff ack tailSeq + 1 + bit)) =
      u16Mod (u16Mod (u16Mod tailSeq + u16Diff ack tailSeq) + 1 + bit) := by
    unfold u16Mod MOD16
    omega
  have hmatch : u16Mod (tailSeq + (u16Diff ack tailSeq + 1 + bit)) = u16Mod (ack + 1 + bit) := by
    rw [hstep, hcancel]
    unfold u16Mod MOD16
    omega
  refine ⟨hmatch, ?_⟩
  unfold inWindow
  constructor
  · unfold u16Mod MOD16
    exact Nat.mod_lt _ (by decide)
  · rw [← hmatch]
    have hlt : u16Diff ack tailSeq + 1 + bit < MOD16 := by
      unfold MOD16; omega
    rw [u16Diff_add_off tailSeq (u16Diff ack tailSeq + 1 + bit) hlt]
    exact hbounds.1

/-! =========================================================================
    Part 2: AEAD-Before-Mutation & 2048-Packet Sliding Anti-Replay Guard
    ========================================================================= -/

def REPLAY_WINDOW : Nat := 2048

structure AeadRxGuard where
  sessionId : Nat
  rxHighestNonce : Nat
  rxBitmap : Nat → Bool
  rxInitialized : Bool
  initialized : Bool

inductive RxOutcome where
  | ok : RxOutcome
  | errInvalid : RxOutcome
  | errAuth : RxOutcome
  deriving DecidableEq

def precheckReplay (g : AeadRxGuard) (pktSeq : Nat) : Bool :=
  if !g.rxInitialized then true
  else if pktSeq > g.rxHighestNonce then true
  else
    let diff := g.rxHighestNonce - pktSeq
    (diff < REPLAY_WINDOW) && !(g.rxBitmap (pktSeq % REPLAY_WINDOW))

def clearBetween (bm : Nat → Bool) (cur : Nat) : Nat → (Nat → Bool)
  | 0 => bm
  | n + 1 =>
    clearBetween (fun idx => if idx = cur % REPLAY_WINDOW then false else bm idx) (cur + 1) n

def commitReplay (g : AeadRxGuard) (pktSeq : Nat) : AeadRxGuard :=
  if !g.rxInitialized then
    { g with
      rxInitialized := true
      rxHighestNonce := pktSeq
      rxBitmap := fun idx => decide (idx = pktSeq % REPLAY_WINDOW) }
  else if pktSeq > g.rxHighestNonce then
    let shift := pktSeq - g.rxHighestNonce
    let bm' :=
      if shift ≥ REPLAY_WINDOW then
        fun idx => decide (idx = pktSeq % REPLAY_WINDOW)
      else
        let cleared := clearBetween g.rxBitmap (g.rxHighestNonce + 1) (shift - 1)
        fun idx => if idx = pktSeq % REPLAY_WINDOW then true else cleared idx
    { g with
      rxHighestNonce := pktSeq
      rxBitmap := bm' }
  else
    { g with
      rxBitmap := fun idx => if idx = pktSeq % REPLAY_WINDOW then true else g.rxBitmap idx }

def openBeforeMutate (g : AeadRxGuard) (pktSeq : Nat)
    (aeadTagOk pass1Valid : Bool) : RxOutcome × AeadRxGuard :=
  if !g.initialized then (.errInvalid, g)
  else if !precheckReplay g pktSeq then (.errAuth, g)
  else if !aeadTagOk then (.errAuth, g)
  else if !pass1Valid then (.errInvalid, g)
  else (.ok, commitReplay g pktSeq)

theorem openBeforeMutate_uninit_no_mutation (g : AeadRxGuard) (pktSeq : Nat)
    (aeadTagOk pass1Valid : Bool) (h : g.initialized = false) :
    openBeforeMutate g pktSeq aeadTagOk pass1Valid = (.errInvalid, g) := by
  unfold openBeforeMutate
  simp [h]

theorem openBeforeMutate_replay_no_mutation (g : AeadRxGuard) (pktSeq : Nat)
    (aeadTagOk pass1Valid : Bool) (hinit : g.initialized = true)
    (hrep : precheckReplay g pktSeq = false) :
    openBeforeMutate g pktSeq aeadTagOk pass1Valid = (.errAuth, g) := by
  unfold openBeforeMutate
  simp [hinit, hrep]

theorem openBeforeMutate_aead_fail_no_mutation (g : AeadRxGuard) (pktSeq : Nat)
    (pass1Valid : Bool) :
    (openBeforeMutate g pktSeq false pass1Valid).2 = g ∧
    (openBeforeMutate g pktSeq false pass1Valid).1 ≠ RxOutcome.ok := by
  unfold openBeforeMutate
  by_cases hi : g.initialized = true
  · by_cases hr : precheckReplay g pktSeq = true
    · simp [hi, hr]
    · simp [hi, hr]
  · simp [hi]

theorem openBeforeMutate_pass1_fail_no_mutation (g : AeadRxGuard) (pktSeq : Nat)
    (aeadTagOk : Bool) :
    (openBeforeMutate g pktSeq aeadTagOk false).2 = g ∧
    (openBeforeMutate g pktSeq aeadTagOk false).1 ≠ RxOutcome.ok := by
  unfold openBeforeMutate
  by_cases hi : g.initialized = true
  · by_cases hr : precheckReplay g pktSeq = true
    · by_cases ha : aeadTagOk = true
      · simp [hi, hr, ha]
      · simp [hi, hr, ha]
    · simp [hi, hr]
  · simp [hi]

theorem clearBetween_preserves_ne (bm : Nat → Bool) (cur n idx : Nat)
    (hne : ∀ k, k < n → idx ≠ (cur + k) % REPLAY_WINDOW) :
    clearBetween bm cur n idx = bm idx := by
  induction n generalizing bm cur with
  | zero => rfl
  | succ m ih =>
    unfold clearBetween
    have h0 : idx ≠ cur % REPLAY_WINDOW := by
      have := hne 0 (by omega)
      simpa using this
    have hne' : ∀ k, k < m → idx ≠ (cur + 1 + k) % REPLAY_WINDOW := by
      intro k hk
      have hcomm : cur + 1 + k = cur + (k + 1) := by omega
      rw [hcomm]
      exact hne (k + 1) (by omega)
    rw [ih _ (cur + 1) hne']
    simp [h0]

theorem mod_ne_of_lt_window {a b : Nat} (h1 : a < b) (h2 : b - a < REPLAY_WINDOW) :
    a % REPLAY_WINDOW ≠ b % REPLAY_WINDOW := by
  intro heq
  unfold REPLAY_WINDOW at h2 heq
  omega

theorem commitReplay_initialized (g : AeadRxGuard) (pktSeq : Nat) :
    (commitReplay g pktSeq).initialized = g.initialized := by
  unfold commitReplay
  by_cases hrx : g.rxInitialized = true
  · by_cases hgt : pktSeq > g.rxHighestNonce
    · by_cases hsh : pktSeq - g.rxHighestNonce ≥ REPLAY_WINDOW <;> simp [hrx, hgt, hsh]
    · simp [hrx, hgt]
  · simp [hrx]

theorem commitReplay_highest_of_precheck {g : AeadRxGuard} {pktSeq : Nat}
    (_hpre : precheckReplay g pktSeq = true) :
    (commitReplay g pktSeq).rxHighestNonce =
      if !g.rxInitialized then pktSeq
      else if pktSeq > g.rxHighestNonce then pktSeq
      else g.rxHighestNonce := by
  unfold commitReplay
  by_cases hrx : g.rxInitialized = true
  · by_cases hgt : pktSeq > g.rxHighestNonce
    · by_cases hsh : pktSeq - g.rxHighestNonce ≥ REPLAY_WINDOW <;> simp [hrx, hgt, hsh]
    · simp [hrx, hgt]
  · simp [hrx]

theorem commitReplay_sets_self (g : AeadRxGuard) (pktSeq : Nat) :
    (commitReplay g pktSeq).rxInitialized = true ∧
    pktSeq ≤ (commitReplay g pktSeq).rxHighestNonce ∧
    ((commitReplay g pktSeq).rxHighestNonce - pktSeq < REPLAY_WINDOW →
      (commitReplay g pktSeq).rxBitmap (pktSeq % REPLAY_WINDOW) = true) := by
  unfold commitReplay
  by_cases hrx : g.rxInitialized = true
  · by_cases hgt : pktSeq > g.rxHighestNonce
    · by_cases hsh : pktSeq - g.rxHighestNonce ≥ REPLAY_WINDOW <;> simp [hrx, hgt, hsh]
    · simp [hrx, hgt]
      omega
  · simp [hrx]

theorem openBeforeMutate_errAuth_of_seen {g : AeadRxGuard} {pktSeq : Nat}
    (hinit : g.initialized = true)
    (hrx : g.rxInitialized = true)
    (hle : pktSeq ≤ g.rxHighestNonce)
    (hbit : g.rxHighestNonce - pktSeq < REPLAY_WINDOW → g.rxBitmap (pktSeq % REPLAY_WINDOW) = true) :
    openBeforeMutate g pktSeq true true = (.errAuth, g) := by
  have hpre : precheckReplay g pktSeq = false := by
    unfold precheckReplay
    have hng : ¬ (pktSeq > g.rxHighestNonce) := by omega
    simp [hrx, hng]
    by_cases hw : g.rxHighestNonce - pktSeq < REPLAY_WINDOW
    · simp [hw, hbit hw]
    · simp [hw]
  unfold openBeforeMutate
  simp [hinit, hpre]

theorem openBeforeMutate_commit_idempotent_replay (g g' : AeadRxGuard) (pktSeq : Nat)
    (aeadTagOk pass1Valid : Bool)
    (hok : openBeforeMutate g pktSeq aeadTagOk pass1Valid = (.ok, g')) :
    openBeforeMutate g' pktSeq true true = (.errAuth, g') := by
  unfold openBeforeMutate at hok
  by_cases hi : g.initialized = true
  · by_cases hr : precheckReplay g pktSeq = true
    · by_cases ha : aeadTagOk = true
      · by_cases hp : pass1Valid = true
        · simp [hi, hr, ha, hp] at hok
          subst g'
          have hset := commitReplay_sets_self g pktSeq
          have hi' : (commitReplay g pktSeq).initialized = true := by
            rw [commitReplay_initialized]; exact hi
          exact openBeforeMutate_errAuth_of_seen hi' hset.1 hset.2.1 hset.2.2
        · simp [hi, hr, ha, hp] at hok
      · simp [hi, hr, ha] at hok
    · simp [hi, hr] at hok
  · simp [hi] at hok

theorem commitReplay_preserves_seen {g : AeadRxGuard} (q nextSeq : Nat)
    (hrx : g.rxInitialized = true)
    (hq_le : q ≤ g.rxHighestNonce)
    (_hq_win : g.rxHighestNonce - q < REPLAY_WINDOW)
    (hq_bit : g.rxBitmap (q % REPLAY_WINDOW) = true) :
    (commitReplay g nextSeq).rxInitialized = true ∧
    q ≤ (commitReplay g nextSeq).rxHighestNonce ∧
    ((commitReplay g nextSeq).rxHighestNonce - q < REPLAY_WINDOW →
      (commitReplay g nextSeq).rxBitmap (q % REPLAY_WINDOW) = true) := by
  unfold commitReplay
  by_cases hgt : nextSeq > g.rxHighestNonce
  · by_cases hsh : nextSeq - g.rxHighestNonce ≥ REPLAY_WINDOW
    · simp [hrx, hgt, hsh]
      refine ⟨by omega, fun hnew_win => by exfalso; omega⟩
    · simp [hrx, hgt, hsh]
      refine ⟨by omega, ?_⟩
      intro _
      by_cases heq : q % REPLAY_WINDOW = nextSeq % REPLAY_WINDOW
      · simp [heq]
      · simp [heq]
        rw [clearBetween_preserves_ne g.rxBitmap (g.rxHighestNonce + 1) (nextSeq - g.rxHighestNonce - 1) (q % REPLAY_WINDOW)]
        · exact hq_bit
        · intro k hk
          have hlt : q < g.rxHighestNonce + 1 + k := by omega
          have hdiff : g.rxHighestNonce + 1 + k - q < REPLAY_WINDOW := by omega
          exact mod_ne_of_lt_window hlt hdiff
  · simp [hrx, hgt, hq_le]
    intro _
    by_cases heq : q % REPLAY_WINDOW = nextSeq % REPLAY_WINDOW
    · simp [heq]
    · simp [heq, hq_bit]

theorem openBeforeMutate_replay_after_advance
    (g g1 g2 : AeadRxGuard) (pktSeq nextSeq : Nat)
    (hok1 : openBeforeMutate g pktSeq true true = (.ok, g1))
    (hok2 : openBeforeMutate g1 nextSeq true true = (.ok, g2)) :
    openBeforeMutate g2 pktSeq true true = (.errAuth, g2) := by
  unfold openBeforeMutate at hok1
  by_cases hi : g.initialized = true
  · by_cases hr1 : precheckReplay g pktSeq = true
    · simp [hi, hr1] at hok1
      subst g1
      have hset1 := commitReplay_sets_self g pktSeq
      have hi1 : (commitReplay g pktSeq).initialized = true := by
        rw [commitReplay_initialized]; exact hi
      have hwin1 : (commitReplay g pktSeq).rxHighestNonce - pktSeq < REPLAY_WINDOW := by
        rw [commitReplay_highest_of_precheck hr1]
        by_cases hrx : g.rxInitialized = true
        · by_cases hgt : pktSeq > g.rxHighestNonce
          · simp [hrx, hgt]; unfold REPLAY_WINDOW; omega
          · unfold precheckReplay at hr1
            simp [hrx, hgt] at hr1
            simp [hrx, hgt]
            exact hr1.1
        · simp [hrx]; unfold REPLAY_WINDOW; omega
      unfold openBeforeMutate at hok2
      by_cases hr2 : precheckReplay (commitReplay g pktSeq) nextSeq = true
      · simp [hi1, hr2] at hok2
        subst g2
        have hpres := commitReplay_preserves_seen pktSeq nextSeq hset1.1 hset1.2.1 hwin1 (hset1.2.2 hwin1)
        have hi2 : (commitReplay (commitReplay g pktSeq) nextSeq).initialized = true := by
          rw [commitReplay_initialized]; exact hi1
        exact openBeforeMutate_errAuth_of_seen hi2 hpres.1 hpres.2.1 hpres.2.2
      · simp [hi1, hr2] at hok2
    · simp [hi, hr1] at hok1
  · simp [hi] at hok1

/-! =========================================================================
    Part 3: rudp_page_pool_s State Machine, UAF Freedom, ABA Guard & Subextents
    ========================================================================= -/

def PAGE_SIZE : Nat := 4096
def MAX_PAGES : Nat := 64

structure PageExtent where
  pageId : Nat
  offset : Nat
  len : Nat
  gen : Nat
  deriving DecidableEq

structure PageDesc where
  gen : Nat
  protoRefs : Nat
  ioRefs : Nat
  allocated : Bool
  releasePending : Bool
  deriving DecidableEq

structure PagePool where
  pageCount : Nat
  descs : Nat → PageDesc
  freeStack : List Nat
  releaseQueue : List Nat

def nextGen (g : Nat) : Nat :=
  let g' := (g + 1) % MOD16
  if g' == 0 then 1 else g'

theorem nextGen_bounds {g : Nat} (_hg : g < MOD16) :
    1 ≤ nextGen g ∧ nextGen g < MOD16 := by
  unfold nextGen MOD16 at *
  by_cases hz : ((g + 1) % 65536 == 0) = true
  · simp [hz]
  · simp [hz]
    have hlt : (g + 1) % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have hne : (g + 1) % 65536 ≠ 0 := by
      intro heq
      have : ((g + 1) % 65536 == 0) = true := beq_iff_eq.mpr heq
      exact hz this
    omega

theorem nextGen_wrap_65535 : nextGen 65535 = 1 := by
  decide

theorem nextGen_ne_self {g : Nat} (h1 : 1 ≤ g) (h2 : g < MOD16) :
    nextGen g ≠ g := by
  unfold nextGen MOD16 at *
  by_cases hmax : g = 65535
  · subst hmax
    decide
  · have hmod : (g + 1) % 65536 = g + 1 := Nat.mod_eq_of_lt (by omega)
    simp [hmod]

def liveAllocated (p : PagePool) (i : Nat) : Prop :=
  i < p.pageCount ∧ (p.descs i).allocated = true ∧ (p.descs i).releasePending = false

def liveIds (p : PagePool) : List Nat :=
  (List.range p.pageCount).filter (fun i => (p.descs i).allocated && !(p.descs i).releasePending)

structure PoolInv (p : PagePool) : Prop where
  count_pos : 1 ≤ p.pageCount
  count_le : p.pageCount ≤ MAX_PAGES
  free_nodup : p.freeStack.Nodup
  rel_nodup : p.releaseQueue.Nodup
  free_bound : ∀ i, i ∈ p.freeStack → i < p.pageCount
  rel_bound : ∀ i, i ∈ p.releaseQueue → i < p.pageCount
  gen_pos : ∀ i, i < p.pageCount → 1 ≤ (p.descs i).gen ∧ (p.descs i).gen < MOD16
  rel_implies_alloc : ∀ i, i < p.pageCount →
    (p.descs i).releasePending = true → (p.descs i).allocated = true
  free_iff : ∀ i, i < p.pageCount →
    (i ∈ p.freeStack ↔ (p.descs i).allocated = false ∧ (p.descs i).releasePending = false)
  rel_iff : ∀ i, i < p.pageCount →
    (i ∈ p.releaseQueue ↔ (p.descs i).allocated = true ∧ (p.descs i).releasePending = true)
  free_no_refs : ∀ i, i ∈ p.freeStack → (p.descs i).protoRefs = 0 ∧ (p.descs i).ioRefs = 0
  rel_no_refs : ∀ i, i ∈ p.releaseQueue → (p.descs i).protoRefs = 0 ∧ (p.descs i).ioRefs = 0

theorem poolInv_disjoint {p : PagePool} (hinv : PoolInv p) (i : Nat) :
    ¬ (i ∈ p.freeStack ∧ i ∈ p.releaseQueue) ∧
    ¬ (i ∈ p.freeStack ∧ liveAllocated p i) ∧
    ¬ (i ∈ p.releaseQueue ∧ liveAllocated p i) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hf, hr⟩
    have hi := hinv.free_bound i hf
    have h1 := (hinv.free_iff i hi).mp hf
    have h2 := (hinv.rel_iff i hi).mp hr
    rw [h1.1] at h2
    exact Bool.noConfusion h2.1
  · rintro ⟨hf, hl⟩
    have hi := hinv.free_bound i hf
    have h1 := (hinv.free_iff i hi).mp hf
    exact Bool.noConfusion (h1.1.symm.trans hl.2.1)
  · rintro ⟨hr, hl⟩
    have hi := hinv.rel_bound i hr
    have h2 := (hinv.rel_iff i hi).mp hr
    exact Bool.noConfusion (h2.2.symm.trans hl.2.2)

theorem poolInv_partition_cover {p : PagePool} (hinv : PoolInv p) {i : Nat}
    (hi : i < p.pageCount) :
    i ∈ p.freeStack ∨ liveAllocated p i ∨ i ∈ p.releaseQueue := by
  cases ha : (p.descs i).allocated with
  | false =>
    cases hr : (p.descs i).releasePending with
    | false =>
      left
      exact (hinv.free_iff i hi).mpr ⟨ha, hr⟩
    | true =>
      exfalso
      have := hinv.rel_implies_alloc i hi hr
      rw [ha] at this
      exact Bool.noConfusion this
  | true =>
    cases hr : (p.descs i).releasePending with
    | false =>
      right; left
      exact ⟨hi, ha, hr⟩
    | true =>
      right; right
      exact (hinv.rel_iff i hi).mpr ⟨ha, hr⟩

theorem poolInv_uaf_freedom {p : PagePool} (hinv : PoolInv p) {i : Nat}
    (hi : i < p.pageCount)
    (href : (p.descs i).protoRefs > 0 ∨ (p.descs i).ioRefs > 0) :
    liveAllocated p i ∧ i ∉ p.freeStack ∧ i ∉ p.releaseQueue := by
  have hnf : i ∉ p.freeStack := by
    intro hf
    have h0 := hinv.free_no_refs i hf
    omega
  have hnr : i ∉ p.releaseQueue := by
    intro hr
    have h0 := hinv.rel_no_refs i hr
    omega
  rcases poolInv_partition_cover hinv hi with hf | hl | hr
  · exact absurd hf hnf
  · exact ⟨hl, hnf, hnr⟩
  · exact absurd hr hnr

/- Partition length sum: freeStack.length + (liveIds p).length + releaseQueue.length = pageCount -/
section PartitionCount

def hasNat (l : List Nat) (a : Nat) : Bool :=
  match l with
  | [] => false
  | x :: t => (a == x) || hasNat t a

theorem hasNat_cons (x : Nat) (t : List Nat) (a : Nat) :
    hasNat (x :: t) a = ((a == x) || hasNat t a) := rfl

theorem hasNat_iff_mem (a : Nat) (l : List Nat) : hasNat l a = true ↔ a ∈ l := by
  induction l with
  | nil => simp [hasNat]
  | cons x t ih =>
    unfold hasNat
    by_cases heq : a = x
    · subst heq; simp
    · have hbeq : (a == x) = false := beq_false_of_ne heq
      simp [hbeq, ih, heq]

theorem nodup_filter_self {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_nt : a ∉ t := (List.nodup_cons.mp hnd).1
    have iht := ih hnd_t
    by_cases hpa : p a = true
    · simp only [List.filter, hpa]
      exact List.nodup_cons.mpr ⟨fun ha_f => ha_nt (List.mem_filter.mp ha_f).1, iht⟩
    · have hpaf : p a = false := by cases hc : p a <;> simp_all
      simp only [List.filter, hpaf]
      exact iht

theorem nodup_reverse_self {α : Type} {l : List α} (hnd : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_nt : a ∉ t := (List.nodup_cons.mp hnd).1
    rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨ih hnd_t, by simp, ?_⟩
    intro x hx y hy
    simp at hy
    subst hy
    intro heq
    subst heq
    exact ha_nt (List.mem_reverse.mp hx)

theorem countP_false_eq_zero {α : Type} (l : List α) (f : α → Bool)
    (hf : ∀ x, x ∈ l → f x = false) : l.countP f = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : f a = false := hf a (by simp)
    have ht := ih (fun x hx => hf x (by simp [hx]))
    simp [ha, ht]

theorem nodup_length_eq_countP {xs ys : List Nat}
    (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (hsub : ∀ a, a ∈ xs → a ∈ ys) :
    xs.length = ys.countP (fun a => hasNat xs a) := by
  induction xs with
  | nil =>
    simp [hasNat]
  | cons x t ih =>
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd_x).2
    have hx_notin : x ∉ t := (List.nodup_cons.mp hnd_x).1
    have hx_in_y : x ∈ ys := hsub x (by simp)
    have hsub_t : ∀ a, a ∈ t → a ∈ ys := fun a ha => hsub a (by simp [ha])
    have ih_t := ih hnd_t hsub_t
    have hstep : ∀ (l : List Nat), l.Nodup →
        (x ∈ l → l.countP (fun a => hasNat (x :: t) a) = l.countP (fun a => hasNat t a) + 1) ∧
        (x ∉ l → l.countP (fun a => hasNat (x :: t) a) = l.countP (fun a => hasNat t a)) := by
      intro l hndl
      induction l with
      | nil =>
        refine ⟨fun h => by simp at h, fun _ => rfl⟩
      | cons b bs ihb =>
        have hnd_bs : bs.Nodup := (List.nodup_cons.mp hndl).2
        have hb_notin : b ∉ bs := (List.nodup_cons.mp hndl).1
        have ihb' := ihb hnd_bs
        constructor
        · intro hxin
          simp at hxin
          rcases hxin with rfl | hxin_bs
          · have htx : hasNat t x = false := by
              cases hc : hasNat t x with
              | false => rfl
              | true => exfalso; exact hx_notin ((hasNat_iff_mem x t).mp hc)
            rw [List.countP_cons, List.countP_cons, hasNat_cons, ihb'.2 hb_notin, beq_self_eq_true, Bool.true_or, htx]
            simp
          · have hne : x ≠ b := fun heq => by subst heq; exact hb_notin hxin_bs
            have hbe : (b == x) = false := beq_false_of_ne hne.symm
            have h1 := ihb'.1 hxin_bs
            rw [List.countP_cons, List.countP_cons, hasNat_cons, h1, hbe, Bool.false_or]
            cases htc : hasNat t b <;> simp
        · intro hxnotin
          have hne : x ≠ b := fun heq => hxnotin (by simp [heq])
          have hbe : (b == x) = false := beq_false_of_ne hne.symm
          have hx_nbs : x ∉ bs := fun h => hxnotin (by simp [h])
          have h2 := ihb'.2 hx_nbs
          rw [List.countP_cons, List.countP_cons, hasNat_cons, h2, hbe, Bool.false_or]
    rw [(hstep ys hnd_y).1 hx_in_y, ← ih_t]
    simp

theorem countP_add_disjoint {α : Type} (l : List α) (f g : α → Bool)
    (hdisj : ∀ x, x ∈ l → !(f x && g x) = true) :
    l.countP (fun x => f x || g x) = l.countP f + l.countP g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hdisj a (by simp)
    have ht := ih (fun x hx => hdisj x (by simp [hx]))
    simp [List.countP_cons] at *
    cases hfa : f a <;> cases hga : g a <;> simp_all <;> omega

theorem countP_true_eq_length {α : Type} (l : List α) (f : α → Bool)
    (htrue : ∀ x, x ∈ l → f x = true) : l.countP f = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := htrue a (by simp)
    have ht := ih (fun x hx => htrue x (by simp [hx]))
    simp [ha, ht]

end PartitionCount

theorem liveIds_nodup (p : PagePool) : (liveIds p).Nodup := by
  unfold liveIds
  exact nodup_filter_self _ List.nodup_range

theorem mem_liveIds_iff {p : PagePool} {i : Nat} :
    i ∈ liveIds p ↔ liveAllocated p i := by
  unfold liveIds liveAllocated
  simp [List.mem_filter, List.mem_range]

theorem poolInv_count_conservation {p : PagePool} (hinv : PoolInv p) :
    p.freeStack.length + (liveIds p).length + p.releaseQueue.length = p.pageCount := by
  let R := List.range p.pageCount
  have hndR : R.Nodup := List.nodup_range
  have hf_sub : ∀ a, a ∈ p.freeStack → a ∈ R := fun a ha =>
    List.mem_range.mpr (hinv.free_bound a ha)
  have hl_sub : ∀ a, a ∈ liveIds p → a ∈ R := fun a ha =>
    List.mem_range.mpr (mem_liveIds_iff.mp ha).1
  have hr_sub : ∀ a, a ∈ p.releaseQueue → a ∈ R := fun a ha =>
    List.mem_range.mpr (hinv.rel_bound a ha)
  have hlen_f := nodup_length_eq_countP hinv.free_nodup hndR hf_sub
  have hlen_l := nodup_length_eq_countP (liveIds_nodup p) hndR hl_sub
  have hlen_r := nodup_length_eq_countP hinv.rel_nodup hndR hr_sub
  let ff : Nat → Bool := fun a => hasNat p.freeStack a
  let fl : Nat → Bool := fun a => hasNat (liveIds p) a
  let fr : Nat → Bool := fun a => hasNat p.releaseQueue a
  have hdisj := poolInv_disjoint hinv
  have h_fl : ∀ x, x ∈ R → !(ff x && fl x) = true := by
    intro x _
    cases hfx : ff x with
    | false => simp
    | true =>
      cases hlx : fl x with
      | false => simp
      | true =>
        exfalso
        exact (hdisj x).2.1 ⟨(hasNat_iff_mem x p.freeStack).mp hfx,
          mem_liveIds_iff.mp ((hasNat_iff_mem x (liveIds p)).mp hlx)⟩
  have h_flr : ∀ x, x ∈ R → !((ff x || fl x) && fr x) = true := by
    intro x _
    cases hfr : fr x with
    | false => simp
    | true =>
      have hxr : x ∈ p.releaseQueue := (hasNat_iff_mem x p.releaseQueue).mp hfr
      cases hfx : ff x with
      | true =>
        exfalso
        exact (hdisj x).1 ⟨(hasNat_iff_mem x p.freeStack).mp hfx, hxr⟩
      | false =>
        cases hlx : fl x with
        | false => simp
        | true =>
          exfalso
          exact (hdisj x).2.2 ⟨hxr, mem_liveIds_iff.mp ((hasNat_iff_mem x (liveIds p)).mp hlx)⟩
  have h_all : ∀ x, x ∈ R → ((ff x || fl x) || fr x) = true := by
    intro x hx
    have hlt : x < p.pageCount := List.mem_range.mp hx
    rcases poolInv_partition_cover hinv hlt with h1 | h2 | h3
    · have : ff x = true := (hasNat_iff_mem x p.freeStack).mpr h1
      simp [this]
    · have : fl x = true := (hasNat_iff_mem x (liveIds p)).mpr (mem_liveIds_iff.mpr h2)
      simp [this]
    · have : fr x = true := (hasNat_iff_mem x p.releaseQueue).mpr h3
      simp [this]
  have hsum1 := countP_add_disjoint R ff fl h_fl
  have hsum2 := countP_add_disjoint R (fun x => ff x || fl x) fr h_flr
  have htot := countP_true_eq_length R (fun x => (ff x || fl x) || fr x) h_all
  have hRlen : R.length = p.pageCount := List.length_range
  rw [hlen_f, hlen_l, hlen_r]
  change R.countP ff + R.countP fl + R.countP fr = p.pageCount
  rw [← hsum1, ← hsum2, htot, hRlen]

/- State machine operations -/

def poolInit (n : Nat) : PagePool :=
  { pageCount := n
    descs := fun _ => { gen := 1, protoRefs := 0, ioRefs := 0, allocated := false, releasePending := false }
    freeStack := (List.range n).reverse
    releaseQueue := [] }

theorem poolInit_inv {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ MAX_PAGES) :
    PoolInv (poolInit n) := by
  unfold poolInit
  refine ⟨h1, h2, ?_, List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nodup_reverse_self List.nodup_range
  · intro i hi
    exact List.mem_range.mp (List.mem_reverse.mp hi)
  · intro i hi
    simp at hi
  · intro i _
    unfold MOD16
    dsimp
    omega
  · intro i _ hrp
    simp at hrp
  · intro i hi
    dsimp at hi
    simp [List.mem_reverse, List.mem_range, hi]
  · intro i _
    simp
  · intro i _
    simp
  · intro i hi
    simp at hi

def extentValid (p : PagePool) (e : PageExtent) : Bool :=
  (e.pageId < p.pageCount) &&
  (p.descs e.pageId).allocated &&
  !(p.descs e.pageId).releasePending &&
  ((p.descs e.pageId).gen == e.gen) &&
  (e.len > 0) &&
  (e.offset + e.len ≤ PAGE_SIZE)

def pageAlloc (p : PagePool) (len : Nat) : Option (PagePool × PageExtent) :=
  if len == 0 || len > PAGE_SIZE then none
  else match p.freeStack with
  | [] => none
  | id :: rest =>
    let d := p.descs id
    let d' : PageDesc := { gen := d.gen, protoRefs := 1, ioRefs := 0, allocated := true, releasePending := false }
    let p' : PagePool :=
      { p with
        descs := fun j => if j = id then d' else p.descs j
        freeStack := rest }
    let ext : PageExtent := { pageId := id, offset := 0, len := len, gen := d.gen }
    some (p', ext)

theorem pageAlloc_preserves_inv {p p' : PagePool} {len : Nat} {ext : PageExtent}
    (hinv : PoolInv p) (halloc : pageAlloc p len = some (p', ext)) :
    PoolInv p' ∧ extentValid p' ext = true := by
  unfold pageAlloc at halloc
  by_cases hbad : (len == 0 || len > PAGE_SIZE) = true
  · simp [hbad] at halloc
  · simp [hbad] at halloc
    cases hfs : p.freeStack with
    | nil => simp [hfs] at halloc
    | cons id rest =>
      simp [hfs] at halloc
      rcases halloc with ⟨rfl, rfl⟩
      have hid_mem : id ∈ p.freeStack := by simp [hfs]
      have hid_lt : id < p.pageCount := hinv.free_bound id hid_mem
      have hnd_cons : (id :: rest).Nodup := hfs ▸ hinv.free_nodup
      have hid_nrest : id ∉ rest := (List.nodup_cons.mp hnd_cons).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_cons).2
      have hid_not_rel : id ∉ p.releaseQueue := fun hr => (poolInv_disjoint hinv id).1 ⟨hid_mem, hr⟩
      have hinv' : PoolInv { p with
          descs := fun j => if j = id then
            { gen := (p.descs id).gen, protoRefs := 1, ioRefs := 0, allocated := true, releasePending := false }
            else p.descs j
          freeStack := rest } := by
        refine ⟨hinv.count_pos, hinv.count_le, hnd_rest, hinv.rel_nodup, ?_, hinv.rel_bound, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          exact hinv.free_bound i (by simp [hfs, hi])
        · intro i hi
          by_cases heq : i = id
          · subst heq; simpa using hinv.gen_pos i hi
          · simp [heq]; exact hinv.gen_pos i hi
        · intro i hi hrp
          by_cases heq : i = id
          · subst heq; simp at hrp
          · simp [heq] at hrp ⊢
            exact hinv.rel_implies_alloc i hi hrp
        · intro i hi
          by_cases heq : i = id
          · subst heq; simp [hid_nrest]
          · simp [heq]
            have hiff := hinv.free_iff i hi
            rw [hfs] at hiff
            simpa [heq] using hiff
        · intro i hi
          by_cases heq : i = id
          · subst heq; simp [hid_not_rel]
          · simp [heq]; exact hinv.rel_iff i hi
        · intro i hi
          have hne : i ≠ id := fun heq => hid_nrest (heq ▸ hi)
          simp [hne]; exact hinv.free_no_refs i (by simp [hfs, hi])
        · intro i hi
          have hne : i ≠ id := fun heq => hid_not_rel (heq ▸ hi)
          simp [hne]; exact hinv.rel_no_refs i hi
      refine ⟨hinv', ?_⟩
      unfold extentValid
      have hlen_pos : 0 < len := by
        by_cases hz : len = 0
        · exfalso; apply hbad; simp [hz]
        · omega
      have hlen_le : len ≤ PAGE_SIZE := by
        by_cases hgt : len > PAGE_SIZE
        · exfalso; apply hbad; simp [hgt]
        · omega
      simp [hid_lt, hlen_pos, hlen_le]

def pageSubextent (p : PagePool) (parent : PageExtent) (subOff subLen : Nat) : Option PageExtent :=
  if !extentValid p parent then none
  else if subLen == 0 || subOff + subLen > parent.len then none
  else some { pageId := parent.pageId, offset := parent.offset + subOff, len := subLen, gen := parent.gen }

theorem pageSubextent_bounds {p : PagePool} {parent sub : PageExtent} {subOff subLen : Nat}
    (hval : extentValid p parent = true)
    (hsub : pageSubextent p parent subOff subLen = some sub) :
    sub.len > 0 ∧ sub.offset + sub.len ≤ PAGE_SIZE ∧ extentValid p sub = true := by
  unfold pageSubextent at hsub
  have hnv : (!extentValid p parent) = false := by simp [hval]
  rw [hnv] at hsub
  simp only [Bool.false_eq_true, ↓reduceIte] at hsub
  by_cases hbad : (subLen == 0 || subOff + subLen > parent.len) = true
  · simp [hbad] at hsub
  · simp [hbad] at hsub
    subst sub
    have hsub_pos : subLen > 0 := by
      by_cases hz : subLen = 0
      · exfalso; apply hbad; simp [hz]
      · omega
    have hsub_le : subOff + subLen ≤ parent.len := by
      by_cases hgt : subOff + subLen > parent.len
      · exfalso; apply hbad; simp [hgt]
      · omega
    unfold extentValid at hval ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hval ⊢
    rcases hval with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, h6⟩
    have hbound : parent.offset + subOff + subLen ≤ PAGE_SIZE := by omega
    exact ⟨hsub_pos, hbound, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hsub_pos⟩, hbound⟩⟩

def enqueueIfZeroRefs (p : PagePool) (id : Nat) : PagePool :=
  let d := p.descs id
  if d.allocated && !d.releasePending && (d.protoRefs == 0) && (d.ioRefs == 0) then
    let d' : PageDesc := { d with releasePending := true }
    { p with
      descs := fun j => if j = id then d' else p.descs j
      releaseQueue := p.releaseQueue ++ [id] }
  else p

def pageRetainProto (p : PagePool) (ext : PageExtent) : Option PagePool :=
  if !extentValid p ext then none
  else
    let d := p.descs ext.pageId
    let d' := { d with protoRefs := d.protoRefs + 1 }
    some { p with descs := fun j => if j = ext.pageId then d' else p.descs j }

def pageReleaseProto (p : PagePool) (ext : PageExtent) : Option PagePool :=
  if !extentValid p ext then none
  else
    let d := p.descs ext.pageId
    if d.protoRefs == 0 then none
    else
      let d' := { d with protoRefs := d.protoRefs - 1 }
      let p1 := { p with descs := fun j => if j = ext.pageId then d' else p.descs j }
      some (enqueueIfZeroRefs p1 ext.pageId)

def pageRetainIo (p : PagePool) (ext : PageExtent) : Option PagePool :=
  if !extentValid p ext then none
  else
    let d := p.descs ext.pageId
    let d' := { d with ioRefs := d.ioRefs + 1 }
    some { p with descs := fun j => if j = ext.pageId then d' else p.descs j }

def pageReleaseIo (p : PagePool) (ext : PageExtent) : Option PagePool :=
  if !extentValid p ext then none
  else
    let d := p.descs ext.pageId
    if d.ioRefs == 0 then none
    else
      let d' := { d with ioRefs := d.ioRefs - 1 }
      let p1 := { p with descs := fun j => if j = ext.pageId then d' else p.descs j }
      some (enqueueIfZeroRefs p1 ext.pageId)

theorem update_live_preserves_inv {p : PagePool} {id : Nat} (hinv : PoolInv p)
    (hlive : liveAllocated p id) (d' : PageDesc)
    (hdg : d'.gen = (p.descs id).gen)
    (hda : d'.allocated = true) (hdr : d'.releasePending = false) :
    PoolInv { p with descs := fun j => if j = id then d' else p.descs j } := by
  have hid_nfree : id ∉ p.freeStack := fun hf => (poolInv_disjoint hinv id).2.1 ⟨hf, hlive⟩
  have hid_nrel : id ∉ p.releaseQueue := fun hr => (poolInv_disjoint hinv id).2.2 ⟨hr, hlive⟩
  refine ⟨hinv.count_pos, hinv.count_le, hinv.free_nodup, hinv.rel_nodup,
    hinv.free_bound, hinv.rel_bound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases heq : i = id
    · subst heq; simpa [hdg] using hinv.gen_pos i hi
    · simp [heq]; exact hinv.gen_pos i hi
  · intro i hi hrp
    by_cases heq : i = id
    · subst heq; simp [hdr] at hrp
    · simp [heq] at hrp ⊢
      exact hinv.rel_implies_alloc i hi hrp
  · intro i hi
    by_cases heq : i = id
    · subst heq; simp [hid_nfree, hda]
    · simp [heq]; exact hinv.free_iff i hi
  · intro i hi
    by_cases heq : i = id
    · subst heq; simp [hid_nrel, hdr]
    · simp [heq]; exact hinv.rel_iff i hi
  · intro i hi
    have hne : i ≠ id := fun heq => hid_nfree (heq ▸ hi)
    simp [hne]; exact hinv.free_no_refs i hi
  · intro i hi
    have hne : i ≠ id := fun heq => hid_nrel (heq ▸ hi)
    simp [hne]; exact hinv.rel_no_refs i hi

theorem extentValid_implies_live {p : PagePool} {ext : PageExtent}
    (hval : extentValid p ext = true) : liveAllocated p ext.pageId := by
  unfold extentValid at hval
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hval
  exact ⟨hval.1.1.1.1.1, hval.1.1.1.1.2, hval.1.1.1.2⟩

theorem retain_preserves_inv {p p' : PagePool} {ext : PageExtent}
    (hinv : PoolInv p)
    (hret : pageRetainProto p ext = some p' ∨ pageRetainIo p ext = some p') :
    PoolInv p' := by
  rcases hret with h | h
  · unfold pageRetainProto at h
    cases hv : extentValid p ext <;> simp [hv] at h
    subst p'
    have hlive := extentValid_implies_live hv
    exact update_live_preserves_inv hinv hlive _ rfl hlive.2.1 hlive.2.2
  · unfold pageRetainIo at h
    cases hv : extentValid p ext <;> simp [hv] at h
    subst p'
    have hlive := extentValid_implies_live hv
    exact update_live_preserves_inv hinv hlive _ rfl hlive.2.1 hlive.2.2

theorem enqueueIfZeroRefs_preserves_inv {p : PagePool} {id : Nat}
    (hinv : PoolInv p) (hlive : liveAllocated p id) :
    PoolInv (enqueueIfZeroRefs p id) := by
  have hid_lt : id < p.pageCount := hlive.1
  have hda : (p.descs id).allocated = true := hlive.2.1
  have hdr : (p.descs id).releasePending = false := hlive.2.2
  have hid_nfree : id ∉ p.freeStack := fun hf => (poolInv_disjoint hinv id).2.1 ⟨hf, hlive⟩
  have hid_nrel : id ∉ p.releaseQueue := fun hr => (poolInv_disjoint hinv id).2.2 ⟨hr, hlive⟩
  unfold enqueueIfZeroRefs
  by_cases hz : ((p.descs id).protoRefs == 0 && (p.descs id).ioRefs == 0) = true
  · have hpr0 : (p.descs id).protoRefs = 0 := eq_of_beq (Bool.and_eq_true_iff.mp hz).1
    have hir0 : (p.descs id).ioRefs = 0 := eq_of_beq (Bool.and_eq_true_iff.mp hz).2
    simp [hda, hdr, hpr0, hir0]
    refine ⟨hinv.count_pos, hinv.count_le, hinv.free_nodup, ?_, hinv.free_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨hinv.rel_nodup, by simp, fun a ha b hb => by
        simp at hb; subst hb; intro heq; subst heq; exact hid_nrel ha⟩
    · intro i hi
      simp at hi
      rcases hi with hi | rfl
      · exact hinv.rel_bound i hi
      · exact hid_lt
    · intro i hi
      by_cases heq : i = id
      · subst heq; simpa using hinv.gen_pos i hi
      · simp [heq]; exact hinv.gen_pos i hi
    · intro i hi hrp
      by_cases heq : i = id
      · subst heq; simp
      · simp [heq] at hrp ⊢
        exact hinv.rel_implies_alloc i hi hrp
    · intro i hi
      by_cases heq : i = id
      · subst heq; simp [hid_nfree]
      · simp [heq]; exact hinv.free_iff i hi
    · intro i hi
      by_cases heq : i = id
      · subst heq; simp
      · simp [heq]; exact hinv.rel_iff i hi
    · intro i hi
      have hne : i ≠ id := fun heq => hid_nfree (heq ▸ hi)
      simp [hne]; exact hinv.free_no_refs i hi
    · intro i hi
      simp at hi
      rcases hi with hi | rfl
      · have hne : i ≠ id := fun heq => hid_nrel (heq ▸ hi)
        simp [hne]; exact hinv.rel_no_refs i hi
      · simp
  · have hcond : ((p.descs id).allocated && !(p.descs id).releasePending &&
        ((p.descs id).protoRefs == 0) && ((p.descs id).ioRefs == 0)) = false := by
      cases h1 : ((p.descs id).protoRefs == 0) <;> cases h2 : ((p.descs id).ioRefs == 0) <;> simp_all
    simp [hcond]
    exact hinv

theorem release_preserves_inv {p p' : PagePool} {ext : PageExtent}
    (hinv : PoolInv p)
    (hrel : pageReleaseProto p ext = some p' ∨ pageReleaseIo p ext = some p') :
    PoolInv p' := by
  rcases hrel with h | h
  · unfold pageReleaseProto at h
    cases hv : extentValid p ext <;> simp [hv] at h
    by_cases hz : (p.descs ext.pageId).protoRefs = 0
    · simp [hz] at h
    · simp [hz] at h
      subst p'
      have hlive := extentValid_implies_live hv
      let d := p.descs ext.pageId
      let d' : PageDesc := { d with protoRefs := d.protoRefs - 1 }
      have hinv1 := update_live_preserves_inv hinv hlive d' rfl hlive.2.1 hlive.2.2
      have hlive1 : liveAllocated { p with descs := fun j => if j = ext.pageId then d' else p.descs j } ext.pageId := by
        unfold liveAllocated
        simp [hlive.1]
        exact ⟨hlive.2.1, hlive.2.2⟩
      exact enqueueIfZeroRefs_preserves_inv hinv1 hlive1
  · unfold pageReleaseIo at h
    cases hv : extentValid p ext <;> simp [hv] at h
    by_cases hz : (p.descs ext.pageId).ioRefs = 0
    · simp [hz] at h
    · simp [hz] at h
      subst p'
      have hlive := extentValid_implies_live hv
      let d := p.descs ext.pageId
      let d' : PageDesc := { d with ioRefs := d.ioRefs - 1 }
      have hinv1 := update_live_preserves_inv hinv hlive d' rfl hlive.2.1 hlive.2.2
      have hlive1 : liveAllocated { p with descs := fun j => if j = ext.pageId then d' else p.descs j } ext.pageId := by
        unfold liveAllocated
        simp [hlive.1]
        exact ⟨hlive.2.1, hlive.2.2⟩
      exact enqueueIfZeroRefs_preserves_inv hinv1 hlive1

def pageDrainOne (p : PagePool) : Option (PagePool × Nat) :=
  match p.releaseQueue with
  | [] => none
  | id :: rest =>
    let d := p.descs id
    let d' : PageDesc :=
      { gen := nextGen d.gen
        protoRefs := d.protoRefs
        ioRefs := d.ioRefs
        allocated := false
        releasePending := false }
    let p' : PagePool :=
      { p with
        descs := fun j => if j = id then d' else p.descs j
        freeStack := id :: p.freeStack
        releaseQueue := rest }
    some (p', id)

theorem pageDrainOne_preserves_inv_and_aba {p p' : PagePool} {id : Nat}
    (hinv : PoolInv p) (hdrain : pageDrainOne p = some (p', id)) :
    PoolInv p' ∧
    (p'.descs id).gen = nextGen (p.descs id).gen ∧
    (p'.descs id).gen ≠ (p.descs id).gen ∧
    (∀ ext : PageExtent, ext.pageId = id → ext.gen = (p.descs id).gen → extentValid p' ext = false) := by
  unfold pageDrainOne at hdrain
  cases hrq : p.releaseQueue with
  | nil => simp [hrq] at hdrain
  | cons qid rest =>
    simp [hrq] at hdrain
    rcases hdrain with ⟨rfl, rfl⟩
    have hid_mem : qid ∈ p.releaseQueue := by simp [hrq]
    have hid_lt : qid < p.pageCount := hinv.rel_bound qid hid_mem
    have hnd_cons : (qid :: rest).Nodup := hrq ▸ hinv.rel_nodup
    have hid_nrest : qid ∉ rest := (List.nodup_cons.mp hnd_cons).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_cons).2
    have hid_nfree : qid ∉ p.freeStack := fun hf => (poolInv_disjoint hinv qid).1 ⟨hf, hid_mem⟩
    have hid_norefs := hinv.rel_no_refs qid hid_mem
    have hgen_b := hinv.gen_pos qid hid_lt
    have hng_b := nextGen_bounds hgen_b.2
    have hng_ne := nextGen_ne_self hgen_b.1 hgen_b.2
    let d' : PageDesc :=
      { gen := nextGen (p.descs qid).gen
        protoRefs := (p.descs qid).protoRefs
        ioRefs := (p.descs qid).ioRefs
        allocated := false
        releasePending := false }
    let p' : PagePool :=
      { p with
        descs := fun j => if j = qid then d' else p.descs j
        freeStack := qid :: p.freeStack
        releaseQueue := rest }
    have hinv' : PoolInv p' := by
      refine ⟨hinv.count_pos, hinv.count_le, List.nodup_cons.mpr ⟨hid_nfree, hinv.free_nodup⟩,
        hnd_rest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp [p'] at hi
        rcases hi with rfl | hi
        · exact hid_lt
        · exact hinv.free_bound i hi
      · intro i hi
        dsimp [p'] at hi
        exact hinv.rel_bound i (by simp [hrq, hi])
      · intro i hi
        by_cases heq : i = qid
        · subst heq; simp [p', d', hng_b]
        · simp [p', heq]; exact hinv.gen_pos i hi
      · intro i hi hrp
        by_cases heq : i = qid
        · subst heq; simp [p', d'] at hrp
        · simp [p', heq] at hrp ⊢
          exact hinv.rel_implies_alloc i hi hrp
      · intro i hi
        by_cases heq : i = qid
        · subst heq; simp [p', d']
        · simp [p', heq]; exact hinv.free_iff i hi
      · intro i hi
        by_cases heq : i = qid
        · subst heq; simp [p', d', hid_nrest]
        · dsimp [p']
          have hiff := hinv.rel_iff i hi
          rw [hrq] at hiff
          simpa [heq] using hiff
      · intro i hi
        simp [p'] at hi
        rcases hi with rfl | hi
        · simp [p', d', hid_norefs]
        · have hne : i ≠ qid := fun heq => hid_nfree (heq ▸ hi)
          simp [p', hne]; exact hinv.free_no_refs i hi
      · intro i hi
        dsimp [p'] at hi
        have hne : i ≠ qid := fun heq => hid_nrest (heq ▸ hi)
        simp [p', hne]; exact hinv.rel_no_refs i (by simp [hrq, hi])
    refine ⟨hinv', ?_, ?_, ?_⟩
    · simp
    · simp [hng_ne]
    · intro ext heid _hegen
      unfold extentValid
      simp [heid]

theorem stale_extent_rejected_after_drain_and_realloc
    {p p1 p2 : PagePool} {id len : Nat} {oldExt newExt : PageExtent}
    (hinv : PoolInv p)
    (hold : oldExt.pageId = id ∧ oldExt.gen = (p.descs id).gen)
    (hdrain : pageDrainOne p = some (p1, id))
    (halloc : pageAlloc p1 len = some (p2, newExt)) :
    extentValid p1 oldExt = false ∧ extentValid p2 oldExt = false := by
  have hd := pageDrainOne_preserves_inv_and_aba hinv hdrain
  have h1 : extentValid p1 oldExt = false := hd.2.2.2 oldExt hold.1 hold.2
  unfold pageAlloc at halloc
  by_cases hbad : (len == 0 || len > PAGE_SIZE) = true
  · simp [hbad] at halloc
  · simp [hbad] at halloc
    cases hfs : p1.freeStack with
    | nil => simp [hfs] at halloc
    | cons aid rest =>
      simp [hfs] at halloc
      rcases halloc with ⟨rfl, _⟩
      have hne_gen : (p1.descs id).gen ≠ oldExt.gen := by
        rw [hold.2]; exact hd.2.2.1
      unfold extentValid
      by_cases hsame : aid = id
      · subst hsame
        have hbeq : ((p1.descs aid).gen == oldExt.gen) = false :=
          beq_false_of_ne hne_gen
        simp [hold.1, hbeq]
      · have hne : id ≠ aid := Ne.symm hsame
        have hid_in_p1_free : id ∈ p1.freeStack := by
          unfold pageDrainOne at hdrain
          cases hrq : p.releaseQueue with
          | nil => simp [hrq] at hdrain
          | cons qid qrest =>
            simp [hrq] at hdrain
            rcases hdrain with ⟨rfl, rfl⟩
            simp
        have hid_lt : id < p1.pageCount := hd.1.free_bound id hid_in_p1_free
        have hid_unalloc := (hd.1.free_iff id hid_lt).mp hid_in_p1_free
        simp [hold.1, hne, hid_unalloc.1]

/-! =========================================================================
    Part 4: Axiom Audit (#print axioms on every main theorem)
    ========================================================================= -/

#print axioms fecSeqAfter_iff_i16Pos
#print axioms fecSeqAfter_irrefl
#print axioms fecSeqAfter_asym
#print axioms antipodal_split
#print axioms ackvecGapOk_antipodal_vs_above
#print axioms non_transitivity_counterexample
#print axioms zcrudp_windows_strict_total_order
#print axioms sackValid_bounds
#print axioms sackOffset_injective
#print axioms sackSeq_injective
#print axioms sackSeq_matches_and_inWindow
#print axioms openBeforeMutate_uninit_no_mutation
#print axioms openBeforeMutate_replay_no_mutation
#print axioms openBeforeMutate_aead_fail_no_mutation
#print axioms openBeforeMutate_pass1_fail_no_mutation
#print axioms openBeforeMutate_commit_idempotent_replay
#print axioms openBeforeMutate_replay_after_advance
#print axioms nextGen_bounds
#print axioms nextGen_wrap_65535
#print axioms nextGen_ne_self
#print axioms poolInv_disjoint
#print axioms poolInv_partition_cover
#print axioms poolInv_uaf_freedom
#print axioms poolInv_count_conservation
#print axioms poolInit_inv
#print axioms pageAlloc_preserves_inv
#print axioms pageSubextent_bounds
#print axioms retain_preserves_inv
#print axioms release_preserves_inv
#print axioms pageDrainOne_preserves_inv_and_aba
#print axioms stale_extent_rejected_after_drain_and_realloc

#print axioms u16Diff_lt
#print axioms u16Diff_self
#print axioms u16Diff_add_cancel
#print axioms u16Diff_sym_sum
#print axioms ackvecGapOk_self
#print axioms u16Diff_inWindow_sub
#print axioms window_irrefl
#print axioms window_asym
#print axioms window_trans
#print axioms window_trichotomy
#print axioms u16Diff_add_off
#print axioms clearBetween_preserves_ne
#print axioms mod_ne_of_lt_window
#print axioms commitReplay_initialized
#print axioms commitReplay_highest_of_precheck
#print axioms commitReplay_sets_self
#print axioms openBeforeMutate_errAuth_of_seen
#print axioms commitReplay_preserves_seen
#print axioms hasNat_cons
#print axioms hasNat_iff_mem
#print axioms nodup_filter_self
#print axioms nodup_reverse_self
#print axioms countP_false_eq_zero
#print axioms nodup_length_eq_countP
#print axioms countP_add_disjoint
#print axioms countP_true_eq_length
#print axioms liveIds_nodup
#print axioms mem_liveIds_iff
#print axioms update_live_preserves_inv
#print axioms extentValid_implies_live
#print axioms enqueueIfZeroRefs_preserves_inv

end ZcrudpDmaWrap
