/-!
# ZC 3.0 Mathematical Syscall Optimization Layer
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).

Formalizes the mathematical guarantees behind `csrc/zcvid_syscall_math.h`:

1. **Theorem 1 — Exact 2-Competitive Spin-to-Sleep (Ski-Rental) & Zero-Syscall Burst Theorem**:
   - `spin_sleep_two_competitive`: spinning up to `cWake` before paying wakeup syscall cost `cWake`
     is strictly 2-competitive against any clairvoyant offline oracle.
   - `spin_sleep_burst_zero_syscalls`: whenever arrival wait `w ≤ cWake`, the online algorithm
     executes strictly `0` sleep syscalls and achieves optimal cost `onlineCost = optCost`.
   - `spin_sleep_tight_at_threshold`: at `w = cWake + 1` (for `cWake > 0`), the factor `2` is
     attained with exact equality.
   - `trace_spin_sleep_two_competitive` and `trace_spin_sleep_burst_zero_syscalls`: lift to
     arbitrary finite sequences of arrivals.

2. **Theorem 2 — Exact Integer Hardware-Clock Calibration (`CNTVCT_EL0` / `RDTSC`)**:
   - `hwclock_monotone`: multiply-shift conversion `(ticks * mult) / 2^s` is monotone in `ticks`.
   - `hwclock_enclosure`: with `mult = (1000000000 * 2^s) / freq`, integer multiply-shift never
     overestimates true elapsed nanoseconds: `ticksToNs mult s ticks * freq ≤ ticks * 1000000000`.
   - `hwclock_enclosure_lower`: exact cleared-denominator lower enclosure bounding truncation error.

3. **Theorem 3 — Farkas Disjoint-Slice, Strided Affine Non-Aliasing & Vectored I/O Soundness**:
   - `farkas_disjoint_intervals`: `r1 ≤ l2 ∨ r2 ≤ l1` certifies empty intersection of half-open
     intervals `[l1, r1)` and `[l2, r2)`.
   - `farkas_disjoint_affine_stride`: distinct residues modulo `stride > 0` imply non-aliasing of
     `base + stride * i + off1` and `base + stride * j + off2` for ALL `i, j : Int`.
   - `iovec_coalesce_total_bytes` & `iovec_coalesce_chain_total_bytes`: sum of ordered disjoint
     slice lengths in `[0, cap]` never exceeds `cap`.

4. **Corollary 4 — Tropical Min Deadline Selection & Bounded-Deficit Coalescing**:
   - `tropical_min_le_left`, `tropical_min_le_right`, `tropical_min_greatest_lower_bound`.
-/

namespace ZcvidAdaptiveSpinClock

/-! ## Theorem 1: 2-Competitive Spin-to-Sleep (Ski-Rental) & Zero-Syscall Burst -/

/-- Online spin-to-sleep cost with spin budget equal to sleep+wakeup syscall cost `cWake`.
    If work arrives at `w ≤ cWake`, we pay `w` spinning and `0` syscalls.
    Otherwise we spin for `cWake` and then pay `cWake` for one sleep+wakeup syscall. -/
def onlineCost (cWake w : Nat) : Nat :=
  if w ≤ cWake then w else cWake + cWake

/-- Clairvoyant offline optimal cost: either spin for `w` or sleep immediately for `cWake`. -/
def optCost (cWake w : Nat) : Nat :=
  min w cWake

/-- Number of sleep syscalls issued by the online spin-to-sleep poller on a single wait `w`. -/
def onlineSyscalls (cWake w : Nat) : Nat :=
  if w ≤ cWake then 0 else 1

/-- Exact 2-competitiveness of threshold spin-to-sleep for all `cWake, w : Nat`. -/
theorem spin_sleep_two_competitive (cWake w : Nat) :
    onlineCost cWake w ≤ 2 * optCost cWake w := by
  unfold onlineCost optCost
  split <;> omega

/-- Zero-syscall burst optimality: when `w ≤ cWake`, zero sleep syscalls occur and online cost
    matches the clairvoyant offline optimum exactly. -/
theorem spin_sleep_burst_zero_syscalls (cWake w : Nat) (h : w ≤ cWake) :
    onlineSyscalls cWake w = 0 ∧ onlineCost cWake w = optCost cWake w := by
  unfold onlineSyscalls onlineCost optCost
  simp [h]

/-- Tightness of the competitive ratio `2`: at `w = cWake + 1` (with `cWake > 0`),
    `onlineCost cWake (cWake + 1) = 2 * optCost cWake (cWake + 1)`. -/
theorem spin_sleep_tight_at_threshold (cWake : Nat) (_h : 0 < cWake) :
    onlineCost cWake (cWake + 1) = 2 * optCost cWake (cWake + 1) := by
  unfold onlineCost optCost
  have hnot : ¬ (cWake + 1 ≤ cWake) := by omega
  simp [hnot]
  omega

/-- Aggregate online cost over a trace of arrival wait durations. -/
def traceOnlineCost (cWake : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => onlineCost cWake w + traceOnlineCost cWake ws

/-- Aggregate offline optimal cost over a trace of arrival wait durations. -/
def traceOptCost (cWake : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => optCost cWake w + traceOptCost cWake ws

/-- Aggregate sleep syscall count over a trace of arrival wait durations. -/
def traceOnlineSyscalls (cWake : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => onlineSyscalls cWake w + traceOnlineSyscalls cWake ws

/-- Multi-arrival 2-competitiveness over arbitrary traces. -/
theorem trace_spin_sleep_two_competitive (cWake : Nat) (ws : List Nat) :
    traceOnlineCost cWake ws ≤ 2 * traceOptCost cWake ws := by
  induction ws with
  | nil =>
      simp [traceOnlineCost, traceOptCost]
  | cons w rest ih =>
      simp only [traceOnlineCost, traceOptCost]
      have h1 := spin_sleep_two_competitive cWake w
      omega

/-- Multi-arrival burst theorem: if every arrival in the burst satisfies `w ≤ cWake`,
    the entire burst incurs 0 sleep syscalls and achieves optimal total cost. -/
theorem trace_spin_sleep_burst_zero_syscalls (cWake : Nat) (ws : List Nat)
    (hburst : ∀ w ∈ ws, w ≤ cWake) :
    traceOnlineSyscalls cWake ws = 0 ∧ traceOnlineCost cWake ws = traceOptCost cWake ws := by
  induction ws with
  | nil =>
      simp [traceOnlineSyscalls, traceOnlineCost, traceOptCost]
  | cons w rest ih =>
      have hw : w ≤ cWake := hburst w (List.mem_cons_self ..)
      have hrest : ∀ u ∈ rest, u ≤ cWake := fun u hu => hburst u (List.mem_cons_of_mem w hu)
      have hhead := spin_sleep_burst_zero_syscalls cWake w hw
      have htail := ih hrest
      simp only [traceOnlineSyscalls, traceOnlineCost, traceOptCost]
      omega

/-! ## Theorem 2: Exact Integer Hardware-Clock Calibration (`CNTVCT_EL0` / `RDTSC`) -/

/-- Exact integer multiply-shift conversion from hardware counter ticks to nanoseconds. -/
def ticksToNs (mult s ticks : Nat) : Nat :=
  (ticks * mult) / (2 ^ s)

/-- Helper: `2 ^ s` is strictly positive for all `s : Nat`. -/
private theorem two_pow_pos (s : Nat) : 0 < 2 ^ s := by
  induction s with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      omega

/-- Hardware clock monotonicity: non-decreasing tick counts yield non-decreasing nanosecond timestamps. -/
theorem hwclock_monotone (mult s t1 t2 : Nat) (h : t1 ≤ t2) :
    ticksToNs mult s t1 ≤ ticksToNs mult s t2 := by
  unfold ticksToNs
  exact Nat.div_le_div_right (Nat.mul_le_mul_right mult h)

/-- Hardware clock zero preservation. -/
theorem hwclock_zero (mult s : Nat) :
    ticksToNs mult s 0 = 0 := by
  unfold ticksToNs
  simp

/-- Exact rational upper enclosure (no overestimation):
    with `mult = (1000000000 * 2^s) / freq`, integer multiply-shift satisfies
    `ticksToNs mult s ticks * freq ≤ ticks * 1000000000`, i.e., `ticksToNs ≤ ticks * 10^9 / freq`. -/
theorem hwclock_enclosure (freq s ticks : Nat) (_hfreq : 0 < freq) :
    let mult := (1000000000 * (2 ^ s)) / freq
    ticksToNs mult s ticks * freq ≤ ticks * 1000000000 := by
  intro mult
  have hpow_pos : 0 < 2 ^ s := two_pow_pos s
  -- Step 1: mult * freq ≤ 1000000000 * 2^s
  have hmult : mult * freq ≤ 1000000000 * (2 ^ s) := Nat.div_mul_le_self (1000000000 * (2 ^ s)) freq
  -- Step 2: ticksToNs mult s ticks * 2^s ≤ ticks * mult
  have hns : ticksToNs mult s ticks * (2 ^ s) ≤ ticks * mult := by
    unfold ticksToNs
    exact Nat.div_mul_le_self (ticks * mult) (2 ^ s)
  -- Step 3: multiply hns by freq on the right and combine with hmult
  have hstep1 : (ticksToNs mult s ticks * (2 ^ s)) * freq ≤ (ticks * mult) * freq :=
    Nat.mul_le_mul_right freq hns
  have hstep2 : ticks * (mult * freq) ≤ ticks * (1000000000 * (2 ^ s)) :=
    Nat.mul_le_mul_left ticks hmult
  -- Normalize associative products to cancel 2^s > 0 on the right
  have hcomb : (ticksToNs mult s ticks * freq) * (2 ^ s) ≤ (ticks * 1000000000) * (2 ^ s) := by
    have hlhs : (ticksToNs mult s ticks * freq) * (2 ^ s) = (ticksToNs mult s ticks * (2 ^ s)) * freq := by
      rw [Nat.mul_assoc, Nat.mul_comm freq (2 ^ s), ← Nat.mul_assoc]
    have hmid : (ticks * mult) * freq = ticks * (mult * freq) := Nat.mul_assoc ticks mult freq
    have hrhs : ticks * (1000000000 * (2 ^ s)) = (ticks * 1000000000) * (2 ^ s) :=
      (Nat.mul_assoc ticks 1000000000 (2 ^ s)).symm
    rw [hlhs]
    exact Nat.le_trans hstep1 (by rw [hmid, ← hrhs]; exact hstep2)
  exact Nat.le_of_mul_le_mul_right hcomb hpow_pos

/-- Cleared-denominator lower enclosure bounding truncation error:
    `ticks * 1000000000 * 2^s < (ticksToNs mult s ticks + 1) * freq * 2^s + ticks * freq`
    (equivalently, `real_ns - ticksToNs < 1 + ticks / 2^s`). -/
theorem hwclock_enclosure_lower (freq s ticks : Nat) (hfreq : 0 < freq) :
    let mult := (1000000000 * (2 ^ s)) / freq
    ticks * 1000000000 * (2 ^ s) <
      (ticksToNs mult s ticks + 1) * freq * (2 ^ s) + ticks * freq := by
  intro mult
  have hpow_pos : 0 < 2 ^ s := two_pow_pos s
  -- Division remainder bound for mult: 1000000000 * 2^s < (mult + 1) * freq
  have hrem_mult : 1000000000 * (2 ^ s) < (mult + 1) * freq := by
    have hdiv : freq * mult + (1000000000 * (2 ^ s)) % freq = 1000000000 * (2 ^ s) :=
      Nat.div_add_mod (1000000000 * (2 ^ s)) freq
    have hmod := Nat.mod_lt (1000000000 * (2 ^ s)) hfreq
    have hcomm : freq * mult = mult * freq := Nat.mul_comm freq mult
    have hdist : (mult + 1) * freq = mult * freq + freq := Nat.succ_mul mult freq
    omega
  -- Division remainder bound for ticksToNs: ticks * mult < (ticksToNs + 1) * 2^s
  have hrem_ns : ticks * mult < (ticksToNs mult s ticks + 1) * (2 ^ s) := by
    unfold ticksToNs
    have hdiv := Nat.div_add_mod (ticks * mult) (2 ^ s)
    have hmod := Nat.mod_lt (ticks * mult) hpow_pos
    have hcomm : (2 ^ s) * ((ticks * mult) / (2 ^ s)) = ((ticks * mult) / (2 ^ s)) * (2 ^ s) :=
      Nat.mul_comm _ _
    have hdist : ((ticks * mult) / (2 ^ s) + 1) * (2 ^ s) =
        ((ticks * mult) / (2 ^ s)) * (2 ^ s) + (2 ^ s) := Nat.succ_mul _ _
    omega
  -- Multiply hrem_mult by ticks (weak inequality if ticks = 0)
  have h1 : ticks * (1000000000 * (2 ^ s)) ≤ ticks * ((mult + 1) * freq) :=
    Nat.mul_le_mul_left ticks (Nat.le_of_lt hrem_mult)
  -- Expand RHS of h1: ticks * ((mult + 1) * freq) = (ticks * mult) * freq + ticks * freq
  have h1_rhs : ticks * ((mult + 1) * freq) = (ticks * mult) * freq + ticks * freq := by
    rw [Nat.add_mul mult 1 freq, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
  -- Multiply strict hrem_ns by freq > 0: (ticks * mult) * freq < (ticksToNs + 1) * 2^s * freq
  have h2 : (ticks * mult) * freq < ((ticksToNs mult s ticks + 1) * (2 ^ s)) * freq :=
    Nat.mul_lt_mul_of_pos_right hrem_ns hfreq
  have h2_rhs : ((ticksToNs mult s ticks + 1) * (2 ^ s)) * freq =
      (ticksToNs mult s ticks + 1) * freq * (2 ^ s) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s) freq, ← Nat.mul_assoc]
  have hlhs : ticks * 1000000000 * (2 ^ s) = ticks * (1000000000 * (2 ^ s)) :=
    Nat.mul_assoc ticks 1000000000 (2 ^ s)
  rw [hlhs]
  rw [h1_rhs] at h1
  rw [h2_rhs] at h2
  omega

/-! ## Theorem 3: Farkas Disjoint-Slice, Strided Affine Non-Aliasing & Vectored I/O Soundness -/

/-- Farkas disjoint half-open intervals certificate:
    If `r1 ≤ l2` (Farkas dual witnessing `x < r1 ∧ l2 ≤ x ⊢ 0 ≤ -1`) or `r2 ≤ l1`,
    then `[l1, r1)` and `[l2, r2)` share no integer element `x`. -/
theorem farkas_disjoint_intervals (l1 r1 l2 r2 : Int) (h : r1 ≤ l2 ∨ r2 ≤ l1) :
    ∀ x : Int, ¬ ((l1 ≤ x ∧ x < r1) ∧ (l2 ≤ x ∧ x < r2)) := by
  intro x hx
  cases h with
  | inl h12 => omega
  | inr h21 => omega

/-- Strided affine non-aliasing soundness (e.g., even/odd `2*i` vs `2*i+1`, RGBX channels,
    SoA lanes, strided tiles): distinct offsets within `[0, stride)` NEVER collide for ANY
    integers `i, j : Int`. -/
theorem farkas_disjoint_affine_stride (base stride off1 off2 : Int)
    (hstride : 0 < stride)
    (h1lo : 0 ≤ off1) (h1hi : off1 < stride)
    (h2lo : 0 ≤ off2) (h2hi : off2 < stride)
    (hne : off1 ≠ off2) :
    ∀ i j : Int, base + stride * i + off1 ≠ base + stride * j + off2 := by
  intro i j heq
  have hdiff : stride * (i - j) = off2 - off1 := by
    have hmul : stride * (i - j) = stride * i - stride * j := Int.mul_sub stride i j
    omega
  by_cases hzero : i - j = 0
  · rw [hzero, Int.mul_zero] at hdiff
    omega
  · by_cases hpos : 1 ≤ i - j
    · have hge : stride * 1 ≤ stride * (i - j) :=
        Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ stride)
      rw [Int.mul_one, hdiff] at hge
      omega
    · have hneg : i - j ≤ -1 := by omega
      have hle : stride * (i - j) ≤ stride * (-1) :=
        Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ stride)
      have hneg1 : stride * (-1) = -stride := by
        rw [Int.mul_neg, Int.mul_one]
      rw [hdiff, hneg1] at hle
      omega

/-- Two-slice zero-copy vectored I/O total-bytes soundness: ordered non-overlapping slices
    within `[0, cap]` have total length at most `cap`. -/
theorem iovec_coalesce_total_bytes (l1 r1 l2 r2 cap : Int)
    (h0 : 0 ≤ l1) (_h1 : l1 ≤ r1) (h2 : r1 ≤ l2) (_h3 : l2 ≤ r2) (h4 : r2 ≤ cap) :
    (r1 - l1) + (r2 - l2) ≤ cap := by
  omega

/-- Inductive chain predicate for an arbitrary list of ordered non-overlapping slices
    `(l, r)` all lying inside `[lo, cap]`. -/
def ValidOrderedSlices (lo cap : Int) : List (Int × Int) → Prop
  | [] => lo ≤ cap
  | (l, r) :: rest => lo ≤ l ∧ l ≤ r ∧ ValidOrderedSlices r cap rest

/-- Total byte length of a list of slices `(l, r)`. -/
def slicesTotalBytes : List (Int × Int) → Int
  | [] => 0
  | (l, r) :: rest => (r - l) + slicesTotalBytes rest

/-- General `K`-slice zero-copy vectored I/O total-bytes soundness:
    any finite chain of ordered disjoint slices within `[lo, cap]` has total length `≤ cap - lo`. -/
theorem iovec_coalesce_chain_total_bytes (lo cap : Int) (slices : List (Int × Int))
    (hvalid : ValidOrderedSlices lo cap slices) :
    slicesTotalBytes slices ≤ cap - lo := by
  induction slices generalizing lo with
  | nil =>
      simp only [slicesTotalBytes, ValidOrderedSlices] at *
      omega
  | cons s rest ih =>
      rcases s with ⟨l, r⟩
      simp only [ValidOrderedSlices, slicesTotalBytes] at *
      rcases hvalid with ⟨hl_lo, hlr, hrest⟩
      have htail := ih r hrest
      omega

/-- Corollary for `lo = 0`: total length of any `K` ordered disjoint slices in `[0, cap]` is `≤ cap`. -/
theorem iovec_coalesce_chain_le_cap (cap : Int) (slices : List (Int × Int))
    (hvalid : ValidOrderedSlices 0 cap slices) :
    slicesTotalBytes slices ≤ cap := by
  have h := iovec_coalesce_chain_total_bytes 0 cap slices hvalid
  omega

/-! ## Corollary 4: Tropical Min Deadline Selection (Branchless Integer Coalescing) -/

/-- Tropical addition (integer `min`) used to merge control and data flush deadlines. -/
def tropicalMin (a b : Nat) : Nat :=
  if a < b then a else b

theorem tropical_min_le_left (a b : Nat) : tropicalMin a b ≤ a := by
  unfold tropicalMin
  split <;> omega

theorem tropical_min_le_right (a b : Nat) : tropicalMin a b ≤ b := by
  unfold tropicalMin
  split <;> omega

theorem tropical_min_glb (a b x : Nat) (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ tropicalMin a b := by
  unfold tropicalMin
  split
  · exact ha
  · exact hb

/-! ## Axiom Audits (Must Be Standard Core Axioms Only, Zero `sorryAx`) -/

#print axioms spin_sleep_two_competitive
#print axioms spin_sleep_burst_zero_syscalls
#print axioms spin_sleep_tight_at_threshold
#print axioms trace_spin_sleep_two_competitive
#print axioms trace_spin_sleep_burst_zero_syscalls
#print axioms hwclock_monotone
#print axioms hwclock_enclosure
#print axioms hwclock_enclosure_lower
#print axioms farkas_disjoint_intervals
#print axioms farkas_disjoint_affine_stride
#print axioms iovec_coalesce_total_bytes
#print axioms iovec_coalesce_chain_le_cap
#print axioms tropical_min_glb

#print axioms hwclock_zero
#print axioms iovec_coalesce_chain_total_bytes
#print axioms tropical_min_le_left
#print axioms tropical_min_le_right

end ZcvidAdaptiveSpinClock
