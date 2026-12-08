/-!
# Brique 5 — Certified Compilation *Layout → Flat Byte-Array Machine*
# (CompCert-Style Forward Simulation, Alignment, Zero Stack Overflow,
#  Zero Use-After-Free & C11 Strict-Aliasing Safety)
# Pure Lean 4.36.0 Core (zero Mathlib, zero `sorry`, standard axioms only).

Formalizes the fifth and closing foundational brick of a heapless, fixed-stack
language over linearized data structures, unifying Briques 1–4:
  - Brique 1 (`ZcvidRegionDpsTypes.lean`): LIFO regions, QTT `{0,1,ω}`, DPS cursors
  - Brique 2 (`ZcvidAaraSizedStack.lean`): AARA static `(hwm, net)` stack bounds
  - Brique 3 (`ZcvidInplaceMutation.lean`): in-place mutation (PMA, Zippers, FBIP)
  - Brique 4 (`ZcvidRecursionClosures.lean`): defunctionalization, Strahler, Schorr–Waite
  - Problem #7 (`ZcvidZeroCopyValidatorGen.lean`): byte-level zero-copy spans & `int32_t` offsets

## Architecture of Brique 5
1. **Little-Endian Byte Codec & Relative `int32_t` Byte-Offset Algebra**:
   Exact byte-level encoding/decoding (`u32`, `i32`, `i64`), 8-byte alignment arithmetic,
   signed relative `int32_t` byte offsets with `INT32_MIN` null sentinel (no collision
   on self-loops `rel = 0`), and `memcpy` relocation invariance.
2. **CompCert-Style Flat Byte-Array Memory Model (`FlatMem`)**:
   Single fixed-capacity `uint8_t[]` array (`bytes : Nat → Nat`), active LIFO frame stack,
   and ghost C11 §6.5 effective-type / object-ownership map (`EffTag`, `ByteMeta`).
   Every typed access checks all four safety invariants simultaneously (`SafeTypedRead`):
   (a) 8-byte alignment, (b) no stack overflow / OOB, (c) no use-after-free (live LIFO
   region), and (d) strict-aliasing safety (disjoint object boundaries, unique `EffTag`,
   byte-level `memcpy` I/O). Includes explicit negative theorems rejecting UAF, type
   punning, misalignment, and stack overflow.
3. **Certified Linearization of Trees, Higher-Order Closures & Arbitrary Directed Graphs**:
   - Post-order packed binary trees (`24 B`/node, negative `int32_t` relative byte offsets)
     with structure-sensitive asymmetric fold and `memcpy` relocation invariance;
   - Defunctionalized higher-order closures (`24 B`/record, zero function pointers) with
     byte-level evaluation soundness and `memcpy` relocation invariance;
   - Arbitrary directed graphs (`24 B`/node, trees + shared DAGs + cycles + self-loops)
     with **byte-level Schorr–Waite $O(1)$-stack refinement** proving exact reachability
     sum AND **100% bit-for-bit byte restoration** of the entire flat memory!
4. **High-Level Source Language (`SrcProg`), Non-Monotone Static Stack Budget (`staticBudget`),
   Linear Bytecode Compiler (`compileProg`), Flat Machine (`FlatVM`), & CompCert Forward
   Simulation Theorem (`compileProg_forward_simulation`, `certified_flat_compilation_master`)**:
   Proves that compiling any well-formed program with trees, graphs, higher-order closures,
   conditionals, and nested LIFO regions into a flat linear instruction stream over a fixed
   `uint8_t[]` buffer of size `cap ≥ staticBudget P` preserves exact high-level semantics,
   8-byte alignment, zero stack overflow, zero use-after-free, strict-aliasing safety, and
   clean LIFO teardown.
5. **Unified Briques 1–5 Closure Theorem & Certified Decidable Witnesses.**
-/

namespace ZcvidCertifiedFlatComp

-- ============================================================================
-- SECTION 1: Little-Endian Byte Codec, Alignment & Signed `int32_t` Rel-Offsets
-- ============================================================================

abbrev FLAT_ALIGN : Nat := 8
abbrev FRAME_HDR_BYTES : Nat := 16
abbrev TREE_NODE_BYTES : Nat := 24
abbrev GRAPH_NODE_BYTES : Nat := 24
abbrev CLO_REC_BYTES : Nat := 24

abbrev FRAME_HDR_MAGIC : Nat := 1514358325 -- 0x5A434635 ("ZCF5")
abbrev REL_NULL_I32 : Int := -2147483648   -- INT32_MIN = -2^31

/-- Maximum flat stack capacity (`2^30` bytes = 1 GiB).
    Guarantees every signed byte difference `dst - src` satisfies
    `-2^30 ≤ dst - src ≤ 2^30`, strictly inside `(-2^31, 2^31)` and
    never colliding with `REL_NULL_I32 = -2^31` (even for self-loops `0`). -/
abbrev MAX_FLAT_CAP : Nat := 1073741824 -- 2^30

/-- Maximum graph vertex count so `24 * N ≤ 2^30`. -/
abbrev MAX_GRAPH_NODES : Nat := 16777216 -- 2^24 (24 * 2^24 = 402,653,184 < 2^30)

def FitsU32 (v : Nat) : Prop := v < 4294967296
def FitsI32 (v : Int) : Prop := (-2147483648 : Int) ≤ v ∧ v < 2147483648
def FitsI64 (v : Int) : Prop := (-9223372036854775808 : Int) ≤ v ∧ v < 9223372036854775808

def fitsI64Bool (v : Int) : Bool :=
  decide ((-9223372036854775808 : Int) ≤ v ∧ v < 9223372036854775808)

theorem fitsI64Bool_iff (v : Int) : fitsI64Bool v = true ↔ FitsI64 v := by
  unfold fitsI64Bool FitsI64
  simp

/-- Round `x` up to the next multiple of `a` (for `a > 0`). -/
def alignUp (x a : Nat) : Nat :=
  if a = 0 then x else ((x + a - 1) / a) * a

theorem alignUp_ge (x a : Nat) (ha : 0 < a) : x ≤ alignUp x a := by
  unfold alignUp
  have hne : a ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hdiv := Nat.div_add_mod (x + a - 1) a
  have hmod := Nat.mod_lt (x + a - 1) ha
  have hcomm : a * ((x + a - 1) / a) = ((x + a - 1) / a) * a := Nat.mul_comm _ _
  omega

theorem alignUp_mod_zero (x a : Nat) (ha : 0 < a) : alignUp x a % a = 0 := by
  unfold alignUp
  have hne : a ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact Nat.mul_mod_left ((x + a - 1) / a) a

theorem alignUp_mono (x y a : Nat) (ha : 0 < a) (hxy : x ≤ y) :
    alignUp x a ≤ alignUp y a := by
  unfold alignUp
  have hne : a ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hd : (x + a - 1) / a ≤ (y + a - 1) / a := Nat.div_le_div_right (by omega)
  exact Nat.mul_le_mul_right a hd

theorem alignUp_id_of_mod (x a : Nat) (ha : 0 < a) (hmod : x % a = 0) :
    alignUp x a = x := by
  unfold alignUp
  have hne : a ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hdiv := Nat.div_add_mod x a
  have hq : (x + a - 1) / a = x / a := by
    have h1 : x = a * (x / a) := by omega
    have h2 : x + a - 1 = (a - 1) + a * (x / a) := by omega
    rw [h2, Nat.add_mul_div_left _ _ ha]
    have h3 : (a - 1) / a = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rw [hq]
  have hcomm : (x / a) * a = a * (x / a) := Nat.mul_comm _ _
  omega

-- Little-endian byte encoders & decoders (exact on `Nat` bytes `< 256`)

def encodeU32LE (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

def decodeU32LE : List Nat → Nat
  | [b0, b1, b2, b3] => b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
  | _ => 0

theorem encodeU32LE_length (v : Nat) : (encodeU32LE v).length = 4 := rfl

theorem encodeU32LE_bytes_lt (v : Nat) : ∀ b ∈ encodeU32LE v, b < 256 := by
  intro b hb
  simp only [encodeU32LE, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> omega

theorem decodeU32LE_encodeU32LE (v : Nat) (hv : FitsU32 v) :
    decodeU32LE (encodeU32LE v) = v := by
  unfold FitsU32 at hv
  simp only [decodeU32LE, encodeU32LE]
  omega

def encodeI32LE (v : Int) : List Nat :=
  encodeU32LE (if 0 ≤ v then v.toNat else (v + 4294967296).toNat)

def decodeI32LE (bs : List Nat) : Int :=
  let u := decodeU32LE bs
  if u < 2147483648 then (u : Int) else (u : Int) - 4294967296

theorem encodeI32LE_length (v : Int) : (encodeI32LE v).length = 4 := rfl

theorem encodeI32LE_bytes_lt (v : Int) : ∀ b ∈ encodeI32LE v, b < 256 := by
  unfold encodeI32LE
  exact encodeU32LE_bytes_lt _

theorem decodeI32LE_encodeI32LE (v : Int) (hv : FitsI32 v) :
    decodeI32LE (encodeI32LE v) = v := by
  unfold FitsI32 at hv
  unfold decodeI32LE encodeI32LE
  by_cases h0 : 0 ≤ v
  · simp only [h0, ↓reduceIte]
    have hfit : FitsU32 v.toNat := by unfold FitsU32; omega
    rw [decodeU32LE_encodeU32LE _ hfit]
    have hlt : v.toNat < 2147483648 := by omega
    simp only [hlt, ↓reduceIte]
    omega
  · simp only [h0, ↓reduceIte]
    have hfit : FitsU32 (v + 4294967296).toNat := by unfold FitsU32; omega
    rw [decodeU32LE_encodeU32LE _ hfit]
    have hge : ¬((v + 4294967296).toNat < 2147483648) := by omega
    simp only [hge, ↓reduceIte]
    omega

def encodeU64LE (v : Nat) : List Nat :=
  encodeU32LE (v % 4294967296) ++ encodeU32LE (v / 4294967296)

def decodeU64LE (bs : List Nat) : Nat :=
  decodeU32LE (bs.take 4) + 4294967296 * decodeU32LE (bs.drop 4)

theorem encodeU64LE_length (v : Nat) : (encodeU64LE v).length = 8 := rfl

theorem encodeU64LE_bytes_lt (v : Nat) : ∀ b ∈ encodeU64LE v, b < 256 := by
  intro b hb
  unfold encodeU64LE at hb
  rw [List.mem_append] at hb
  rcases hb with h1 | h2
  · exact encodeU32LE_bytes_lt _ b h1
  · exact encodeU32LE_bytes_lt _ b h2

theorem decodeU64LE_encodeU64LE (v : Nat) (hv : v < 18446744073709551616) :
    decodeU64LE (encodeU64LE v) = v := by
  unfold decodeU64LE encodeU64LE
  have htake : (encodeU32LE (v % 4294967296) ++ encodeU32LE (v / 4294967296)).take 4 =
      encodeU32LE (v % 4294967296) := by rfl
  have hdrop : (encodeU32LE (v % 4294967296) ++ encodeU32LE (v / 4294967296)).drop 4 =
      encodeU32LE (v / 4294967296) := by rfl
  rw [htake, hdrop]
  have hlo : FitsU32 (v % 4294967296) := by unfold FitsU32; omega
  have hhi : FitsU32 (v / 4294967296) := by unfold FitsU32; omega
  rw [decodeU32LE_encodeU32LE _ hlo, decodeU32LE_encodeU32LE _ hhi]
  omega

def encodeI64LE (v : Int) : List Nat :=
  encodeU64LE (if 0 ≤ v then v.toNat else (v + 18446744073709551616).toNat)

def decodeI64LE (bs : List Nat) : Int :=
  let u := decodeU64LE bs
  if u < 9223372036854775808 then (u : Int) else (u : Int) - 18446744073709551616

theorem encodeI64LE_length (v : Int) : (encodeI64LE v).length = 8 := rfl

theorem encodeI64LE_bytes_lt (v : Int) : ∀ b ∈ encodeI64LE v, b < 256 := by
  unfold encodeI64LE
  exact encodeU64LE_bytes_lt _

theorem decodeI64LE_encodeI64LE (v : Int) (hv : FitsI64 v) :
    decodeI64LE (encodeI64LE v) = v := by
  unfold FitsI64 at hv
  unfold decodeI64LE encodeI64LE
  by_cases h0 : 0 ≤ v
  · simp only [h0, ↓reduceIte]
    have hlt : v.toNat < 18446744073709551616 := by omega
    rw [decodeU64LE_encodeU64LE _ hlt]
    have hlt2 : v.toNat < 9223372036854775808 := by omega
    simp only [hlt2, ↓reduceIte]
    omega
  · simp only [h0, ↓reduceIte]
    have hlt : (v + 18446744073709551616).toNat < 18446744073709551616 := by omega
    rw [decodeU64LE_encodeU64LE _ hlt]
    have hge : ¬((v + 18446744073709551616).toNat < 9223372036854775808) := by omega
    simp only [hge, ↓reduceIte]
    omega

-- Signed byte-relative `int32_t` offset algebra

def encodeByteRel (src : Nat) : Option Nat → Int
  | none => REL_NULL_I32
  | some dst => (dst : Int) - (src : Int)

def decodeByteRel (src : Nat) (rel : Int) : Option Nat :=
  if rel == REL_NULL_I32 then none
  else
    let target : Int := (src : Int) + rel
    if 0 ≤ target then some target.toNat else none

theorem encodeByteRel_fits_i32 (src : Nat) (dstOpt : Option Nat)
    (hsrc : src ≤ MAX_FLAT_CAP)
    (hdst : ∀ dst, dstOpt = some dst → dst ≤ MAX_FLAT_CAP) :
    FitsI32 (encodeByteRel src dstOpt) := by
  cases dstOpt with
  | none =>
    simp only [FitsI32, encodeByteRel, REL_NULL_I32]
    omega
  | some dst =>
    have hd := hdst dst rfl
    simp only [FitsI32, encodeByteRel, MAX_FLAT_CAP] at *
    omega

theorem encodeByteRel_some_ne_null (src dst : Nat)
    (hsrc : src ≤ MAX_FLAT_CAP) (hdst : dst ≤ MAX_FLAT_CAP) :
    encodeByteRel src (some dst) ≠ REL_NULL_I32 := by
  simp only [encodeByteRel, MAX_FLAT_CAP, REL_NULL_I32] at *
  omega

theorem decodeByteRel_encodeByteRel (src : Nat) (dstOpt : Option Nat)
    (hsrc : src ≤ MAX_FLAT_CAP)
    (hdst : ∀ dst, dstOpt = some dst → dst ≤ MAX_FLAT_CAP) :
    decodeByteRel src (encodeByteRel src dstOpt) = dstOpt := by
  cases dstOpt with
  | none =>
    simp [encodeByteRel, decodeByteRel]
  | some dst =>
    have hd := hdst dst rfl
    have hne : encodeByteRel src (some dst) ≠ REL_NULL_I32 :=
      encodeByteRel_some_ne_null src dst hsrc hd
    unfold decodeByteRel encodeByteRel at *
    have hbeq : (((dst : Int) - (src : Int)) == REL_NULL_I32) = false := by
      simp [hne]
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum : (src : Int) + ((dst : Int) - (src : Int)) = (dst : Int) := by omega
    rw [hsum]
    have hnn : (0 : Int) ≤ (dst : Int) := by omega
    simp only [hnn, ↓reduceIte]
    congr 1

/-- Exact relocation invariance: shifting both `src` and `dst` by any `Δ`
    (e.g., via `memcpy`/`memmove`) leaves the `int32_t` relative byte offset
    bit-for-bit identical. -/
theorem byteRel_relocation_invariant (src : Nat) (dstOpt : Option Nat) (delta : Nat) :
    encodeByteRel (src + delta) (dstOpt.map (· + delta)) = encodeByteRel src dstOpt := by
  cases dstOpt with
  | none => rfl
  | some dst =>
    simp only [Option.map_some, encodeByteRel]
    omega

-- ============================================================================
-- SECTION 2: CompCert-Style Flat Byte-Array Memory Model (`FlatMem`)
--            Alignment, LIFO Regions, No-UAF & Strict-Aliasing Effective Types
-- ============================================================================

def readBytes (f : Nat → Nat) (off : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => f off :: readBytes f (off + 1) n

def writeBytes (f : Nat → Nat) (off : Nat) : List Nat → (Nat → Nat)
  | [] => f
  | b :: bs => writeBytes (fun p => if p = off then b else f p) (off + 1) bs

def memcpyBytes (f : Nat → Nat) (dst src len : Nat) : Nat → Nat :=
  writeBytes f dst (readBytes f src len)

theorem readBytes_length (f : Nat → Nat) (off n : Nat) :
    (readBytes f off n).length = n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => simp [readBytes, ih]

theorem readBytes_append (f : Nat → Nat) (off m n : Nat) :
    readBytes f off (m + n) = readBytes f off m ++ readBytes f (off + m) n := by
  induction m generalizing off with
  | zero => simp [readBytes]
  | succ k ih =>
    have h1 : k + 1 + n = (k + n) + 1 := by omega
    rw [h1]
    simp only [readBytes, List.cons_append]
    congr 1
    have h2 : off + 1 + k = off + (k + 1) := by omega
    rw [← h2]
    exact ih (off + 1)

theorem readBytes_congr (f g : Nat → Nat) (off n : Nat)
    (h : ∀ p, off ≤ p → p < off + n → f p = g p) :
    readBytes f off n = readBytes g off n := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [readBytes]
    congr 1
    · exact h off (by omega) (by omega)
    · exact ih (off + 1) (fun p hp1 hp2 => h p (by omega) (by omega))

theorem writeBytes_outside (f : Nat → Nat) (off : Nat) (bs : List Nat) (p : Nat)
    (hout : p < off ∨ off + bs.length ≤ p) :
    writeBytes f off bs p = f p := by
  induction bs generalizing f off with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.length_cons] at hout
    simp only [writeBytes]
    have h1 : p < off + 1 ∨ (off + 1) + tl.length ≤ p := by omega
    rw [ih _ (off + 1) h1]
    have hne : p ≠ off := by omega
    simp [hne]

theorem readBytes_writeBytes_same (f : Nat → Nat) (off : Nat) (bs : List Nat) :
    readBytes (writeBytes f off bs) off bs.length = bs := by
  induction bs generalizing f off with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.length_cons, writeBytes, readBytes]
    congr 1
    · rw [writeBytes_outside _ (off + 1) tl off (Or.inl (by omega))]
      simp
    · exact ih _ (off + 1)

theorem readBytes_writeBytes_disjoint (f : Nat → Nat) (off1 off2 n : Nat) (bs : List Nat)
    (hdisj : off2 + n ≤ off1 ∨ off1 + bs.length ≤ off2) :
    readBytes (writeBytes f off1 bs) off2 n = readBytes f off2 n := by
  apply readBytes_congr
  intro p hp1 hp2
  apply writeBytes_outside
  omega

theorem writeBytes_bytes_lt (f : Nat → Nat) (off : Nat) (bs : List Nat)
    (hf : ∀ p, f p < 256) (hbs : ∀ b ∈ bs, b < 256) :
    ∀ p, writeBytes f off bs p < 256 := by
  induction bs generalizing f off with
  | nil => exact hf
  | cons b tl ih =>
    simp only [writeBytes]
    apply ih
    · intro p
      by_cases hp : p = off
      · subst hp; simp; exact hbs b List.mem_cons_self
      · simp [hp]; exact hf p
    · intro x hx
      exact hbs x (List.mem_cons_of_mem _ hx)

theorem readBytes_memcpyBytes_same (f : Nat → Nat) (dst src len : Nat) :
    readBytes (memcpyBytes f dst src len) dst len = readBytes f src len := by
  unfold memcpyBytes
  have hlen : (readBytes f src len).length = len := readBytes_length f src len
  conv => lhs; arg 3; rw [← hlen]
  exact readBytes_writeBytes_same f dst (readBytes f src len)

theorem writeBytes_append (f : Nat → Nat) (off : Nat) (bs1 bs2 : List Nat) :
    writeBytes f off (bs1 ++ bs2) = writeBytes (writeBytes f off bs1) (off + bs1.length) bs2 := by
  induction bs1 generalizing f off with
  | nil => simp [writeBytes]
  | cons b tl ih =>
    simp only [List.cons_append, List.length_cons, writeBytes]
    have h := ih (fun p => if p = off then b else f p) (off + 1)
    have hidx : off + 1 + tl.length = off + (tl.length + 1) := by omega
    rw [hidx] at h
    exact h

-- Ghost C11 §6.5 Effective-Type & Object-Ownership Metadata

inductive EffTag where
  | uninit
  | frameHdr
  | treeNode
  | graphNode
  | cloRec
  | workSlot
  deriving Repr, DecidableEq

structure ByteMeta where
  tag      : EffTag
  objStart : Nat
  objSize  : Nat
  regionId : Nat
  deriving Repr, DecidableEq

def uninitMeta : ByteMeta :=
  { tag := .uninit, objStart := 0, objSize := 0, regionId := 0 }

def stampMeta (eff : Nat → ByteMeta) (off sz : Nat) (tag : EffTag) (rid : Nat) : Nat → ByteMeta :=
  fun p =>
    if off ≤ p ∧ p < off + sz then
      { tag := tag, objStart := off, objSize := sz, regionId := rid }
    else
      eff p

def revokeRange (eff : Nat → ByteMeta) (lo hi : Nat) : Nat → ByteMeta :=
  fun p => if lo ≤ p ∧ p < hi then uninitMeta else eff p

theorem stampMeta_inside (eff : Nat → ByteMeta) (off sz : Nat) (tag : EffTag) (rid p : Nat)
    (hp1 : off ≤ p) (hp2 : p < off + sz) :
    stampMeta eff off sz tag rid p =
      { tag := tag, objStart := off, objSize := sz, regionId := rid } := by
  unfold stampMeta
  have h : off ≤ p ∧ p < off + sz := ⟨hp1, hp2⟩
  simp [h]

theorem stampMeta_outside (eff : Nat → ByteMeta) (off sz : Nat) (tag : EffTag) (rid p : Nat)
    (hout : p < off ∨ off + sz ≤ p) :
    stampMeta eff off sz tag rid p = eff p := by
  unfold stampMeta
  have h : ¬(off ≤ p ∧ p < off + sz) := by omega
  simp [h]

theorem revokeRange_inside (eff : Nat → ByteMeta) (lo hi p : Nat)
    (hp1 : lo ≤ p) (hp2 : p < hi) :
    revokeRange eff lo hi p = uninitMeta := by
  unfold revokeRange
  have h : lo ≤ p ∧ p < hi := ⟨hp1, hp2⟩
  simp [h]

theorem revokeRange_outside (eff : Nat → ByteMeta) (lo hi p : Nat)
    (hout : p < lo ∨ hi ≤ p) :
    revokeRange eff lo hi p = eff p := by
  unfold revokeRange
  have h : ¬(lo ≤ p ∧ p < hi) := by omega
  simp [h]

/-- LIFO region frame descriptor stored on the active frame stack.
    `frames` is stored innermost-first (head = top/current frame). -/
structure FrameDesc where
  base     : Nat  -- `sp` before `pushFrame` (start of this frame's header)
  regionId : Nat  -- lexical region depth `0, 1, 2, ...`
  deriving Repr, DecidableEq

/-- Concrete flat byte-array memory state.
    Zero heap: all data lives in `[0, sp) ⊆ [0, cap)`. -/
structure FlatMem where
  bytes  : Nat → Nat
  eff    : Nat → ByteMeta
  sp     : Nat
  cap    : Nat
  frames : List FrameDesc

/-- Create an empty zero-initialized flat memory of fixed capacity `cap`. -/
def FlatMem.init (cap : Nat) : FlatMem :=
  { bytes  := fun _ => 0
    eff    := fun _ => uninitMeta
    sp     := 0
    cap    := cap
    frames := [] }

/-- Active LIFO stack well-formedness: frames are strictly nested in `[0, sp]`
    with 8-byte-aligned bases and contiguous `regionId`s `0, 1, ..., d-1`. -/
def FramesWF : List FrameDesc → Nat → Prop
  | [], _ => True
  | f :: rest, upper =>
      f.base % FLAT_ALIGN = 0 ∧
      f.base + FRAME_HDR_BYTES ≤ upper ∧
      f.regionId = rest.length ∧
      FramesWF rest f.base

theorem framesWF_mono (fs : List FrameDesc) (u1 u2 : Nat)
    (hwf : FramesWF fs u1) (hle : u1 ≤ u2) : FramesWF fs u2 := by
  cases fs with
  | nil => trivial
  | cons f rest =>
    rcases hwf with ⟨halign, hle1, hrid, hrest⟩
    exact ⟨halign, by omega, hrid, hrest⟩

/-- Lookup base offset of region `rid` in `frames` (if active). -/
def frameBaseOf : List FrameDesc → Nat → Option Nat
  | [], _ => none
  | f :: rest, rid =>
      if f.regionId = rid then some f.base else frameBaseOf rest rid

theorem frameBaseOf_some_lt (fs : List FrameDesc) (u rid base : Nat)
    (hwf : FramesWF fs u) (h : frameBaseOf fs rid = some base) :
    rid < fs.length ∧ base + FRAME_HDR_BYTES ≤ u := by
  induction fs generalizing u with
  | nil => simp [frameBaseOf] at h
  | cons f rest ih =>
    rcases hwf with ⟨_, hle, hrid, hrest⟩
    simp only [frameBaseOf] at h
    by_cases heq : f.regionId = rid
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨by simp; omega, hle⟩
    · simp only [heq, ↓reduceIte] at h
      have ⟨h1, h2⟩ := ih f.base hrest h
      exact ⟨by simp; omega, by omega⟩

theorem frameBaseOf_head (f : FrameDesc) (rest : List FrameDesc) :
    frameBaseOf (f :: rest) f.regionId = some f.base := by
  simp [frameBaseOf]

theorem frameBaseOf_cons_of_lt (f : FrameDesc) (rest : List FrameDesc) (u rid : Nat)
    (hwf : FramesWF (f :: rest) u) (hlt : rid < rest.length) :
    frameBaseOf (f :: rest) rid = frameBaseOf rest rid := by
  rcases hwf with ⟨_, _, hrid, _⟩
  simp only [frameBaseOf]
  have hne : f.regionId ≠ rid := by omega
  simp [hne]

/-- Lookup upper bound (exclusive end) of region `rid` in `frames` with stack top `upper`. -/
def frameUpperOf : List FrameDesc → Nat → Nat → Nat
  | [], _, _ => 0
  | f :: rest, upper, rid =>
      if f.regionId = rid then upper else frameUpperOf rest f.base rid

theorem frameUpperOf_le_upper (fs : List FrameDesc) (u rid : Nat)
    (hwf : FramesWF fs u) : frameUpperOf fs u rid ≤ u := by
  induction fs generalizing u with
  | nil => simp [frameUpperOf]
  | cons f rest ih =>
    rcases hwf with ⟨_, hle, _, hrest⟩
    simp only [frameUpperOf]
    by_cases heq : f.regionId = rid
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have h1 := ih f.base hrest
      omega

theorem frameUpperOf_cons_of_lt (f : FrameDesc) (rest : List FrameDesc) (u rid : Nat)
    (hwf : FramesWF (f :: rest) u) (hlt : rid < rest.length) :
    frameUpperOf (f :: rest) u rid = frameUpperOf rest f.base rid := by
  rcases hwf with ⟨_, _, hrid, _⟩
  simp only [frameUpperOf]
  have hne : f.regionId ≠ rid := by omega
  simp [hne]

theorem frameUpperOf_mono_head (f : FrameDesc) (rest : List FrameDesc) (u1 u2 rid : Nat)
    (hle : u1 ≤ u2) :
    frameUpperOf (f :: rest) u1 rid ≤ frameUpperOf (f :: rest) u2 rid := by
  simp only [frameUpperOf]
  by_cases heq : f.regionId = rid
  · simp [heq, hle]
  · simp [heq]

/-- Complete memory well-formedness invariant on the flat byte array. -/
structure MemWF (m : FlatMem) : Prop where
  sp_le_cap     : m.sp ≤ m.cap
  cap_le_max    : m.cap ≤ MAX_FLAT_CAP
  sp_aligned    : m.sp % FLAT_ALIGN = 0
  bytes_valid   : ∀ p, m.bytes p < 256
  frames_wf     : FramesWF m.frames m.sp
  dead_above_sp : ∀ p, m.sp ≤ p → m.eff p = uninitMeta
  live_meta_wf  : ∀ p, (m.eff p).tag ≠ .uninit →
    let bm := m.eff p
    bm.objStart ≤ p ∧
    p < bm.objStart + bm.objSize ∧
    bm.objStart + bm.objSize ≤ frameUpperOf m.frames m.sp bm.regionId ∧
    bm.objStart % FLAT_ALIGN = 0 ∧
    bm.objSize % FLAT_ALIGN = 0 ∧
    0 < bm.objSize ∧
    bm.regionId < m.frames.length ∧
    (∃ fb, frameBaseOf m.frames bm.regionId = some fb ∧ fb ≤ bm.objStart) ∧
    (∀ q, bm.objStart ≤ q → q < bm.objStart + bm.objSize → m.eff q = bm)

theorem flatMem_init_wf (cap : Nat) (hcap : cap ≤ MAX_FLAT_CAP) :
    MemWF (FlatMem.init cap) := by
  refine ⟨by simp [FlatMem.init], hcap, by simp [FlatMem.init, FLAT_ALIGN],
    fun _ => by simp [FlatMem.init], trivial,
    fun _ _ => rfl, ?_⟩
  intro p hne
  simp [FlatMem.init, uninitMeta] at hne

/-- The unified 4-in-1 memory safety predicate for ANY typed access `[off, off + sz)`
    of effective type `tag`:
    1. Alignment (`off % 8 = 0`, `sz % 8 = 0`, `0 < sz`),
    2. No stack overflow / OOB (`off + sz ≤ m.sp ≤ m.cap`),
    3. No use-after-free (`regionId < m.frames.length` — active LIFO frame),
    4. Strict-aliasing safety (exact object boundaries & unique effective type `tag`;
       all underlying byte transfers go via C11 `uint8_t` `memcpy`). -/
def SafeTypedAccess (m : FlatMem) (off sz : Nat) (tag : EffTag) : Prop :=
  tag ≠ .uninit ∧
  off % FLAT_ALIGN = 0 ∧
  sz % FLAT_ALIGN = 0 ∧
  0 < sz ∧
  off + sz ≤ m.sp ∧
  m.sp ≤ m.cap ∧
  ∀ p, off ≤ p → p < off + sz →
    (m.eff p).tag = tag ∧
    (m.eff p).objStart = off ∧
    (m.eff p).objSize = sz ∧
    (m.eff p).regionId < m.frames.length

/-- Safety predicate with explicit owning region id `rid`. -/
def SafeTypedInRegion (m : FlatMem) (off sz : Nat) (tag : EffTag) (rid : Nat) : Prop :=
  SafeTypedAccess m off sz tag ∧
  ∀ p, off ≤ p → p < off + sz → (m.eff p).regionId = rid

theorem safeTypedInRegion_to_access {m off sz tag rid}
    (h : SafeTypedInRegion m off sz tag rid) : SafeTypedAccess m off sz tag := h.1

-- Checked flat memory operations

/-- Encode a 16-byte LIFO frame header `[prev_sp, rid, magic, 0]`. -/
def encodeFrameHdr (prevSp rid : Nat) : List Nat :=
  encodeU32LE prevSp ++ encodeU32LE rid ++ encodeU32LE FRAME_HDR_MAGIC ++ encodeU32LE 0

theorem encodeFrameHdr_length (prevSp rid : Nat) :
    (encodeFrameHdr prevSp rid).length = FRAME_HDR_BYTES := rfl

theorem encodeFrameHdr_bytes_lt (prevSp rid : Nat) :
    ∀ b ∈ encodeFrameHdr prevSp rid, b < 256 := by
  intro b hb
  unfold encodeFrameHdr at hb
  simp only [List.mem_append] at hb
  rcases hb with (((h | h) | h) | h) <;> exact encodeU32LE_bytes_lt _ b h

/-- Push a fresh LIFO region frame onto the flat byte stack (writes 16-byte header). -/
def flatPushFrame (m : FlatMem) : Option FlatMem :=
  if m.sp + FRAME_HDR_BYTES ≤ m.cap then
    let rid := m.frames.length
    let hdr := encodeFrameHdr m.sp rid
    some {
      bytes  := writeBytes m.bytes m.sp hdr
      eff    := stampMeta m.eff m.sp FRAME_HDR_BYTES .frameHdr rid
      sp     := m.sp + FRAME_HDR_BYTES
      cap    := m.cap
      frames := { base := m.sp, regionId := rid } :: m.frames
    }
  else
    none

/-- Pop the innermost LIFO region frame, revoking all bytes in `[f.base, m.sp)`
    and restoring `sp = f.base` in `O(1)`. -/
def flatPopFrame (m : FlatMem) : Option FlatMem :=
  match m.frames with
  | [] => none
  | f :: rest =>
      some {
        bytes  := m.bytes
        eff    := revokeRange m.eff f.base m.sp
        sp     := f.base
        cap    := m.cap
        frames := rest
      }

/-- Bump-allocate an aligned, typed object `[m.sp, m.sp + bs.length)` in the current
    top LIFO region frame. -/
def flatAllocObj (m : FlatMem) (tag : EffTag) (bs : List Nat) : Option (FlatMem × Nat) :=
  match m.frames with
  | [] => none
  | f :: _ =>
      if tag ≠ .uninit ∧ 0 < bs.length ∧ bs.length % FLAT_ALIGN = 0 ∧
         m.sp + bs.length ≤ m.cap then
        let off := m.sp
        some ({
          bytes  := writeBytes m.bytes off bs
          eff    := stampMeta m.eff off bs.length tag f.regionId
          sp     := off + bs.length
          cap    := m.cap
          frames := m.frames
        }, off)
      else
        none

/-- Overwrite the bytes of an already-allocated typed object `[off, off + bs.length)`
    in place, preserving `sp`, `frames`, and `eff` (used by Schorr–Waite in-place
    link reversal). -/
def flatUpdateObjBytes (m : FlatMem) (off : Nat) (bs : List Nat) : FlatMem :=
  { m with bytes := writeBytes m.bytes off bs }

-- Theorems proving preservation of `MemWF`, frame non-interference, and safety

theorem flatPushFrame_wf (m : FlatMem) (hwf : MemWF m)
    (hcap : m.sp + FRAME_HDR_BYTES ≤ m.cap) :
    ∃ m', flatPushFrame m = some m' ∧
      MemWF m' ∧
      m'.sp = m.sp + FRAME_HDR_BYTES ∧
      m'.cap = m.cap ∧
      m'.frames = { base := m.sp, regionId := m.frames.length } :: m.frames ∧
      (∀ p, p < m.sp → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) := by
  unfold flatPushFrame
  simp only [hcap, ↓reduceIte]
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · constructor
    · exact hcap
    · exact hwf.cap_le_max
    · dsimp only
      have ha := hwf.sp_aligned
      unfold FLAT_ALIGN FRAME_HDR_BYTES at *; omega
    · exact writeBytes_bytes_lt m.bytes m.sp _ hwf.bytes_valid (encodeFrameHdr_bytes_lt _ _)
    · dsimp only
      exact ⟨hwf.sp_aligned, Nat.le_refl _, rfl, hwf.frames_wf⟩
    · intro p hp
      dsimp only at hp ⊢
      rw [stampMeta_outside _ _ _ _ _ p (Or.inr (by omega))]
      exact hwf.dead_above_sp p (by omega)
    · intro p hne
      dsimp only at hne ⊢
      by_cases hin : m.sp ≤ p ∧ p < m.sp + FRAME_HDR_BYTES
      · rw [stampMeta_inside _ _ _ _ _ p hin.1 hin.2]
        dsimp only
        refine ⟨hin.1, hin.2, ?_, hwf.sp_aligned,
          by unfold FRAME_HDR_BYTES FLAT_ALIGN; omega,
          by unfold FRAME_HDR_BYTES; omega,
          by simp,
          ⟨m.sp, by simp [frameBaseOf], Nat.le_refl _⟩, ?_⟩
        · simp [frameUpperOf]
        · intro q hq1 hq2
          exact stampMeta_inside _ _ _ _ _ q hq1 hq2
      · have hout : p < m.sp ∨ m.sp + FRAME_HDR_BYTES ≤ p := by omega
        rw [stampMeta_outside _ _ _ _ _ p hout] at hne ⊢
        have hlt : p < m.sp := by
          by_cases h1 : p < m.sp
          · exact h1
          · have hd := hwf.dead_above_sp p (by omega)
            rw [hd] at hne; exact absurd rfl hne
        have hold := hwf.live_meta_wf p hne
        rcases hold with ⟨h1, h2, h3, h4, h5, h6, h7, ⟨fb, hfb, hfb_le⟩, hcoh⟩
        have hup_le_sp : frameUpperOf m.frames m.sp (m.eff p).regionId ≤ m.sp :=
          frameUpperOf_le_upper m.frames m.sp _ hwf.frames_wf
        refine ⟨h1, h2, ?_, h4, h5, h6, by simp; omega, ?_, ?_⟩
        · simp only [frameUpperOf]
          have hne_rid : m.frames.length ≠ (m.eff p).regionId := by omega
          simp [hne_rid, h3]
        · refine ⟨fb, ?_, hfb_le⟩
          simp only [frameBaseOf]
          have hne_rid : m.frames.length ≠ (m.eff p).regionId := by omega
          simp [hne_rid, hfb]
        · intro q hq1 hq2
          rw [stampMeta_outside _ _ _ _ _ q (Or.inl (by omega))]
          exact hcoh q hq1 hq2
  · intro p hp
    dsimp only
    constructor
    · rw [writeBytes_outside _ m.sp _ p (Or.inl hp)]
    · rw [stampMeta_outside _ m.sp _ _ _ p (Or.inl hp)]

theorem flatPopFrame_wf (m : FlatMem) (f : FrameDesc) (rest : List FrameDesc)
    (hwf : MemWF m) (hfs : m.frames = f :: rest) :
    ∃ m', flatPopFrame m = some m' ∧
      MemWF m' ∧
      m'.sp = f.base ∧
      m'.cap = m.cap ∧
      m'.frames = rest ∧
      (∀ p, p < f.base → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) ∧
      (∀ p, f.base ≤ p → m'.eff p = uninitMeta) := by
  have hfw := hwf.frames_wf
  rw [hfs] at hfw
  rcases hfw with ⟨hf_align, hf_le, hf_rid, hrest_wf⟩
  unfold flatPopFrame
  rw [hfs]
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · constructor
    · dsimp only; have := hwf.sp_le_cap; omega
    · exact hwf.cap_le_max
    · exact hf_align
    · exact hwf.bytes_valid
    · exact hrest_wf
    · intro p hp
      dsimp only at hp ⊢
      by_cases hlt : p < m.sp
      · exact revokeRange_inside m.eff f.base m.sp p hp hlt
      · rw [revokeRange_outside m.eff f.base m.sp p (Or.inr (by omega))]
        exact hwf.dead_above_sp p (by omega)
    · intro p hne
      dsimp only at hne ⊢
      have hp_lt : p < f.base := by
        by_cases h1 : p < f.base
        · exact h1
        · by_cases h2 : p < m.sp
          · rw [revokeRange_inside m.eff f.base m.sp p (by omega) h2] at hne
            exact absurd rfl hne
          · rw [revokeRange_outside m.eff f.base m.sp p (Or.inr (by omega))] at hne
            rw [hwf.dead_above_sp p (by omega)] at hne
            exact absurd rfl hne
      rw [revokeRange_outside m.eff f.base m.sp p (Or.inl hp_lt)] at hne ⊢
      have hold := hwf.live_meta_wf p hne
      rcases hold with ⟨h1, h2, h3, h4, h5, h6, h7, ⟨fb, hfb, hfb_le⟩, hcoh⟩
      rw [hfs] at h3 h7 hfb
      have hrid_lt : (m.eff p).regionId < rest.length := by
        by_cases heq : f.regionId = (m.eff p).regionId
        · simp only [frameBaseOf, heq, ↓reduceIte, Option.some.injEq] at hfb
          omega
        · simp only [List.length_cons] at h7; omega
      have hne_rid : f.regionId ≠ (m.eff p).regionId := by omega
      have hfb' : frameBaseOf rest (m.eff p).regionId = some fb := by
        simp only [frameBaseOf, hne_rid, ↓reduceIte] at hfb
        exact hfb
      have h3' : (m.eff p).objStart + (m.eff p).objSize ≤
          frameUpperOf rest f.base (m.eff p).regionId := by
        simp only [frameUpperOf, hne_rid, ↓reduceIte] at h3
        exact h3
      have hup_le_base : frameUpperOf rest f.base (m.eff p).regionId ≤ f.base :=
        frameUpperOf_le_upper rest f.base _ hrest_wf
      refine ⟨h1, h2, h3', h4, h5, h6, hrid_lt, ⟨fb, hfb', hfb_le⟩, ?_⟩
      intro q hq1 hq2
      rw [revokeRange_outside m.eff f.base m.sp q (Or.inl (by omega))]
      exact hcoh q hq1 hq2
  · intro p hp
    dsimp only
    exact ⟨rfl, revokeRange_outside m.eff f.base m.sp p (Or.inl hp)⟩
  · intro p hp
    dsimp only
    by_cases hlt : p < m.sp
    · exact revokeRange_inside m.eff f.base m.sp p hp hlt
    · rw [revokeRange_outside m.eff f.base m.sp p (Or.inr (by omega))]
      exact hwf.dead_above_sp p (by omega)

theorem flatAllocObj_wf (m : FlatMem) (f : FrameDesc) (rest : List FrameDesc)
    (tag : EffTag) (bs : List Nat)
    (hwf : MemWF m) (hfs : m.frames = f :: rest)
    (htag : tag ≠ .uninit) (hpos : 0 < bs.length) (halign : bs.length % FLAT_ALIGN = 0)
    (hbytes : ∀ b ∈ bs, b < 256)
    (hcap : m.sp + bs.length ≤ m.cap) :
    ∃ m', flatAllocObj m tag bs = some (m', m.sp) ∧
      MemWF m' ∧
      m'.sp = m.sp + bs.length ∧
      m'.cap = m.cap ∧
      m'.frames = m.frames ∧
      readBytes m'.bytes m.sp bs.length = bs ∧
      SafeTypedInRegion m' m.sp bs.length tag f.regionId ∧
      (∀ p, p < m.sp → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) := by
  have hfw := hwf.frames_wf
  rw [hfs] at hfw
  rcases hfw with ⟨hf_align, hf_le, hf_rid, hrest_wf⟩
  unfold flatAllocObj
  rw [hfs]
  dsimp only
  have hcond : tag ≠ .uninit ∧ 0 < bs.length ∧ bs.length % FLAT_ALIGN = 0 ∧
      m.sp + bs.length ≤ m.cap := ⟨htag, hpos, halign, hcap⟩
  rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, readBytes_writeBytes_same m.bytes m.sp bs, ?_, ?_⟩
  · constructor
    · exact hcap
    · exact hwf.cap_le_max
    · dsimp only
      have ha := hwf.sp_aligned; unfold FLAT_ALIGN at *; omega
    · exact writeBytes_bytes_lt m.bytes m.sp bs hwf.bytes_valid hbytes
    · dsimp only; exact ⟨hf_align, by omega, hf_rid, hrest_wf⟩
    · intro p hp
      dsimp only at hp ⊢
      rw [stampMeta_outside _ _ _ _ _ p (Or.inr (by omega))]
      exact hwf.dead_above_sp p (by omega)
    · intro p hne
      dsimp only at hne ⊢
      by_cases hin : m.sp ≤ p ∧ p < m.sp + bs.length
      · rw [stampMeta_inside _ _ _ _ _ p hin.1 hin.2]
        dsimp only
        refine ⟨hin.1, hin.2, ?_, hwf.sp_aligned, halign, hpos, by simp; omega,
          ⟨f.base, by simp [frameBaseOf], by omega⟩, ?_⟩
        · simp [frameUpperOf]
        · intro q hq1 hq2
          exact stampMeta_inside _ _ _ _ _ q hq1 hq2
      · have hout : p < m.sp ∨ m.sp + bs.length ≤ p := by omega
        rw [stampMeta_outside _ _ _ _ _ p hout] at hne ⊢
        have hlt : p < m.sp := by
          by_cases h1 : p < m.sp
          · exact h1
          · rw [hwf.dead_above_sp p (by omega)] at hne; exact absurd rfl hne
        have hold := hwf.live_meta_wf p hne
        rcases hold with ⟨h1, h2, h3, h4, h5, h6, h7, ⟨fb, hfb, hfb_le⟩, hcoh⟩
        have hup_le_sp : frameUpperOf m.frames m.sp (m.eff p).regionId ≤ m.sp :=
          frameUpperOf_le_upper m.frames m.sp _ hwf.frames_wf
        rw [hfs] at h3 h7 hfb hup_le_sp
        refine ⟨h1, h2, ?_, h4, h5, h6, h7, ⟨fb, hfb, hfb_le⟩, ?_⟩
        · have hm := frameUpperOf_mono_head f rest m.sp (m.sp + bs.length) (m.eff p).regionId (by omega)
          omega
        · intro q hq1 hq2
          rw [stampMeta_outside _ _ _ _ _ q (Or.inl (by omega))]
          exact hcoh q hq1 hq2
  · refine ⟨⟨htag, hwf.sp_aligned, halign, hpos, by dsimp only; omega, hcap, ?_⟩, ?_⟩
    · intro p hp1 hp2
      dsimp only
      rw [stampMeta_inside _ _ _ _ _ p hp1 hp2]
      exact ⟨rfl, rfl, rfl, by simp; omega⟩
    · intro p hp1 hp2
      dsimp only
      rw [stampMeta_inside _ _ _ _ _ p hp1 hp2]
  · intro p hp
    dsimp only
    exact ⟨writeBytes_outside _ m.sp bs p (Or.inl hp),
           stampMeta_outside _ m.sp bs.length tag f.regionId p (Or.inl hp)⟩

theorem flatUpdateObjBytes_wf (m : FlatMem) (off : Nat) (bs : List Nat)
    (hwf : MemWF m) (hbytes : ∀ b ∈ bs, b < 256) :
    MemWF (flatUpdateObjBytes m off bs) := by
  refine ⟨hwf.sp_le_cap, hwf.cap_le_max, hwf.sp_aligned,
    writeBytes_bytes_lt m.bytes off bs hwf.bytes_valid hbytes,
    hwf.frames_wf, hwf.dead_above_sp, hwf.live_meta_wf⟩

/-- Frame-preservation lemma for `SafeTypedInRegion`:
    if `m'` agrees with `m` on `eff` in `[off, off + sz)`, has `off + sz ≤ m'.sp ≤ m'.cap`,
    and keeps `rid < m'.frames.length`, then `SafeTypedInRegion` is preserved! -/
theorem safeTypedInRegion_preserve {m m' : FlatMem} {off sz : Nat} {tag : EffTag} {rid : Nat}
    (hs : SafeTypedInRegion m off sz tag rid)
    (hsp : off + sz ≤ m'.sp) (hcap : m'.sp ≤ m'.cap) (hrid : rid < m'.frames.length)
    (heff : ∀ p, off ≤ p → p < off + sz → m'.eff p = m.eff p) :
    SafeTypedInRegion m' off sz tag rid := by
  rcases hs with ⟨⟨htag, ha1, ha2, hpos, _, _, hall⟩, hreg⟩
  refine ⟨⟨htag, ha1, ha2, hpos, hsp, hcap, ?_⟩, ?_⟩
  · intro p hp1 hp2
    rw [heff p hp1 hp2]
    have ⟨ht, hs1, hs2, _⟩ := hall p hp1 hp2
    have hr := hreg p hp1 hp2
    exact ⟨ht, hs1, hs2, by omega⟩
  · intro p hp1 hp2
    rw [heff p hp1 hp2]
    exact hreg p hp1 hp2

-- ============================================================================
-- SECTION 2B: Negative / Sharpness Safety Theorems (Anti-Triviality)
-- ============================================================================

/-- Use-After-Free is impossible under `SafeTypedAccess`:
    popping the frame owning `[off, off + sz)` immediately revokes `SafeTypedAccess`. -/
theorem uaf_rejected_after_pop (m m' : FlatMem) (f : FrameDesc) (rest : List FrameDesc)
    (off sz : Nat) (tag : EffTag)
    (hwf : MemWF m) (hfs : m.frames = f :: rest)
    (hs : SafeTypedInRegion m off sz tag f.regionId)
    (hpop : flatPopFrame m = some m') :
    ¬ SafeTypedAccess m' off sz tag := by
  have ⟨m'', hpop'', _, _, _, _, _, hrev⟩ := flatPopFrame_wf m f rest hwf hfs
  rw [hpop] at hpop''
  injection hpop'' with heq
  subst heq
  intro hbad
  rcases hs with ⟨⟨htag, _, _, hpos, _, _, hall⟩, hreg⟩
  have hoff_lt : off < off + sz := by omega
  have hm_ne : (m.eff off).tag ≠ .uninit := by
    have ⟨ht, _, _, _⟩ := hall off (by omega) hoff_lt
    rw [ht]; exact htag
  have hmeta := hwf.live_meta_wf off hm_ne
  rcases hmeta with ⟨_, _, _, _, _, _, _, ⟨fb, hfb, hfb_le⟩, _⟩
  have hrid_eq : (m.eff off).regionId = f.regionId := hreg off (by omega) hoff_lt
  rw [hfs, hrid_eq] at hfb
  simp only [frameBaseOf, ↓reduceIte, Option.some.injEq] at hfb
  subst hfb
  have hrev_off := hrev off (by omega)
  have ⟨ht', _, _, _⟩ := hbad.2.2.2.2.2.2 off (by omega) hoff_lt
  rw [hrev_off] at ht'
  exact htag ht'.symm

/-- Strict-Aliasing violation (type punning `tag₁ ≠ tag₂`) is rejected by `SafeTypedAccess`. -/
theorem strict_aliasing_punning_rejected (m : FlatMem) (off sz : Nat) (tag1 tag2 : EffTag)
    (h1 : SafeTypedAccess m off sz tag1) (hne : tag1 ≠ tag2) :
    ¬ SafeTypedAccess m off sz tag2 := by
  intro h2
  have hpos := h1.2.2.2.1
  have ⟨ht1, _, _, _⟩ := h1.2.2.2.2.2.2 off (by omega) (by omega)
  have ⟨ht2, _, _, _⟩ := h2.2.2.2.2.2.2 off (by omega) (by omega)
  exact hne (ht1.symm.trans ht2)

/-- Misaligned access (`off % 8 ≠ 0`) is rejected by `SafeTypedAccess`. -/
theorem misaligned_access_rejected (m : FlatMem) (off sz : Nat) (tag : EffTag)
    (hbad : off % FLAT_ALIGN ≠ 0) :
    ¬ SafeTypedAccess m off sz tag := by
  intro h
  exact hbad h.2.1

/-- Stack overflow: bump-allocating beyond `m.cap` fails deterministically (`none`). -/
theorem stack_overflow_alloc_rejected (m : FlatMem) (tag : EffTag) (bs : List Nat)
    (hoob : m.cap < m.sp + bs.length) :
    flatAllocObj m tag bs = none := by
  unfold flatAllocObj
  cases m.frames with
  | nil => rfl
  | cons f rest =>
    have hnot : ¬(tag ≠ .uninit ∧ 0 < bs.length ∧ bs.length % FLAT_ALIGN = 0 ∧
        m.sp + bs.length ≤ m.cap) := by omega
    simp [hnot]


-- ============================================================================
-- SECTION 2C: Computable Safety Checker (`checkSafeAccess`) & 24-Byte Record Codec
-- ============================================================================

def checkSpanMeta (eff : Nat → ByteMeta) (objOff objSz : Nat) (tag : EffTag) (depth : Nat) :
    Nat → Nat → Bool
  | _, 0 => true
  | p, k + 1 =>
      let bm := eff p
      (bm.tag == tag && bm.objStart == objOff && bm.objSize == objSz && bm.regionId < depth) &&
      checkSpanMeta eff objOff objSz tag depth (p + 1) k

theorem checkSpanMeta_iff (eff : Nat → ByteMeta) (objOff objSz : Nat) (tag : EffTag) (depth : Nat)
    (start len : Nat) :
    checkSpanMeta eff objOff objSz tag depth start len = true ↔
      ∀ p, start ≤ p → p < start + len →
        (eff p).tag = tag ∧ (eff p).objStart = objOff ∧
        (eff p).objSize = objSz ∧ (eff p).regionId < depth := by
  induction len generalizing start with
  | zero =>
    simp only [checkSpanMeta, true_iff]
    intro p hp1 hp2
    omega
  | succ k ih =>
    simp only [checkSpanMeta, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ih]
    constructor
    · intro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrest⟩ p hp1 hp2
      by_cases heq : p = start
      · subst heq; exact ⟨h1, h2, h3, h4⟩
      · exact hrest p (by omega) (by omega)
    · intro hall
      have h0 := hall start (by omega) (by omega)
      refine ⟨⟨⟨⟨h0.1, h0.2.1⟩, h0.2.2.1⟩, h0.2.2.2⟩, ?_⟩
      intro p hp1 hp2
      exact hall p (by omega) (by omega)

/-- Computable runtime safety check enforcing all 4 invariants simultaneously:
    alignment, bounds/no-stack-overflow, liveness/no-UAF, and strict-aliasing. -/
def checkSafeAccess (m : FlatMem) (off sz : Nat) (tag : EffTag) : Bool :=
  (tag != .uninit) &&
  (off % FLAT_ALIGN == 0) &&
  (sz % FLAT_ALIGN == 0) &&
  (0 < sz) &&
  (off + sz ≤ m.sp) &&
  (m.sp ≤ m.cap) &&
  checkSpanMeta m.eff off sz tag m.frames.length off sz

theorem checkSafeAccess_iff (m : FlatMem) (off sz : Nat) (tag : EffTag) :
    checkSafeAccess m off sz tag = true ↔ SafeTypedAccess m off sz tag := by
  unfold checkSafeAccess SafeTypedAccess
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    checkSpanMeta_iff]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

-- Little-endian typed field readers over raw byte arrays (mirroring C11 `memcpy` loads)

def readU32At (bytes : Nat → Nat) (off : Nat) : Nat :=
  decodeU32LE (readBytes bytes off 4)

def readI32At (bytes : Nat → Nat) (off : Nat) : Int :=
  decodeI32LE (readBytes bytes off 4)

def readI64At (bytes : Nat → Nat) (off : Nat) : Int :=
  decodeI64LE (readBytes bytes off 8)

theorem readBytes_subslice_append5 (bytes : Nat → Nat) (off : Nat)
    (b0 b1 b2 b3 b4 : List Nat)
    (h0 : b0.length = 4) (h1 : b1.length = 4) (h2 : b2.length = 4)
    (h3 : b3.length = 4) (_h4 : b4.length = 8)
    (heq : readBytes bytes off 24 = b0 ++ b1 ++ b2 ++ b3 ++ b4) :
    readBytes bytes (off + 0) 4 = b0 ∧
    readBytes bytes (off + 4) 4 = b1 ∧
    readBytes bytes (off + 8) 4 = b2 ∧
    readBytes bytes (off + 12) 4 = b3 ∧
    readBytes bytes (off + 16) 8 = b4 := by
  have h24 : readBytes bytes off 24 =
      readBytes bytes off 4 ++ readBytes bytes (off + 4) 4 ++
      readBytes bytes (off + 8) 4 ++ readBytes bytes (off + 12) 4 ++
      readBytes bytes (off + 16) 8 := by
    have s1 := readBytes_append bytes off 16 8
    have s2 := readBytes_append bytes off 12 4
    have s3 := readBytes_append bytes off 8 4
    have s4 := readBytes_append bytes off 4 4
    rw [show (24 : Nat) = 16 + 8 by rfl, s1,
        show (16 : Nat) = 12 + 4 by rfl, s2,
        show (12 : Nat) = 8 + 4 by rfl, s3,
        show (8 : Nat) = 4 + 4 by rfl, s4]
  rw [h24] at heq
  have l0 : (readBytes bytes off 4).length = b0.length := by rw [readBytes_length, h0]
  have l1 : (readBytes bytes (off + 4) 4).length = b1.length := by rw [readBytes_length, h1]
  have l2 : (readBytes bytes (off + 8) 4).length = b2.length := by rw [readBytes_length, h2]
  have l3 : (readBytes bytes (off + 12) 4).length = b3.length := by rw [readBytes_length, h3]
  have ⟨habc3, hr4⟩ := List.append_inj heq (by simp [l0, l1, l2, l3])
  have ⟨habc2, hr3⟩ := List.append_inj habc3 (by simp [l0, l1, l2])
  have ⟨habc1, hr2⟩ := List.append_inj habc2 (by simp [l0, l1])
  have ⟨hr0, hr1⟩ := List.append_inj habc1 l0
  exact ⟨hr0, hr1, hr2, hr3, hr4⟩

-- ============================================================================
-- SECTION 3A: Binary Trees (`HTree`) — Post-Order Linearization, Relocation & Eval
-- ============================================================================

/-- High-level algebraic binary tree carrying 64-bit signed integer payloads. -/
inductive HTree where
  | leaf : Int → HTree
  | node : Int → HTree → HTree → HTree
  deriving Repr, DecidableEq

def HTree.nodeCount : HTree → Nat
  | .leaf _ => 1
  | .node _ l r => l.nodeCount + r.nodeCount + 1

theorem HTree.nodeCount_pos (t : HTree) : 0 < t.nodeCount := by
  cases t <;> simp [HTree.nodeCount] <;> omega

def HTree.i64Safe : HTree → Prop
  | .leaf v => FitsI64 v
  | .node v l r => FitsI64 v ∧ l.i64Safe ∧ r.i64Safe

/-- Asymmetric structure-sensitive fold on `HTree`:
    `node v l r => f v + 2 * mapEval l + 3 * mapEval r`.
    Non-commutativity (`2 * l + 3 * r`) guarantees any flat evaluator MUST
    accurately follow `left_rel` and `right_rel` byte offsets. -/
def HTree.mapEval (f : Int → Int) : HTree → Int
  | .leaf v => f v
  | .node v l r => f v + 2 * l.mapEval f + 3 * r.mapEval f

def HTree.eval (t : HTree) : Int := t.mapEval (fun x => x)

/-- Encode one 24-byte packed tree node:
    `[0..3] tag (u32), [4..7] left_rel (i32), [8..11] right_rel (i32),
     [12..15] flags (u32 = 0), [16..23] val (i64)`. -/
def encodeTreeNode (tag : Nat) (lRel rRel : Int) (val : Int) : List Nat :=
  encodeU32LE tag ++ encodeI32LE lRel ++ encodeI32LE rRel ++ encodeU32LE 0 ++ encodeI64LE val

theorem encodeTreeNode_length (tag : Nat) (lRel rRel val : Int) :
    (encodeTreeNode tag lRel rRel val).length = TREE_NODE_BYTES := rfl

theorem encodeTreeNode_bytes_lt (tag : Nat) (lRel rRel val : Int) :
    ∀ b ∈ encodeTreeNode tag lRel rRel val, b < 256 := by
  intro b hb
  unfold encodeTreeNode at hb
  simp only [List.mem_append] at hb
  rcases hb with ((((h | h) | h) | h) | h)
  · exact encodeU32LE_bytes_lt _ b h
  · exact encodeI32LE_bytes_lt _ b h
  · exact encodeI32LE_bytes_lt _ b h
  · exact encodeU32LE_bytes_lt _ b h
  · exact encodeI64LE_bytes_lt _ b h

/-- Post-order byte linearization of `HTree` into the current top LIFO region frame.
    Children are emitted strictly before their parent, so `left_rel < 0` and
    `right_rel < 0` (post-order byte separation). -/
def emitTreeFlat (m : FlatMem) : HTree → Option (FlatMem × Nat)
  | .leaf v =>
      flatAllocObj m .treeNode (encodeTreeNode 0 REL_NULL_I32 REL_NULL_I32 v)
  | .node v l r =>
      match emitTreeFlat m l with
      | none => none
      | some (m1, lOff) =>
          match emitTreeFlat m1 r with
          | none => none
          | some (m2, rOff) =>
              let pOff := m2.sp
              let lRel := encodeByteRel pOff (some lOff)
              let rRel := encodeByteRel pOff (some rOff)
              flatAllocObj m2 .treeNode (encodeTreeNode 1 lRel rRel v)

/-- Representation predicate relating a high-level `HTree` to concrete bytes
    in `FlatMem` inside `[lo, hi)` owned by active region `rid`. -/
def RepresentsTree (m : FlatMem) (rid : Nat) : Nat → Nat → Nat → HTree → Prop
  | lo, hi, rootOff, .leaf v =>
      lo = rootOff ∧
      hi = rootOff + TREE_NODE_BYTES ∧
      SafeTypedInRegion m rootOff TREE_NODE_BYTES .treeNode rid ∧
      readU32At m.bytes rootOff = 0 ∧
      readI32At m.bytes (rootOff + 4) = REL_NULL_I32 ∧
      readI32At m.bytes (rootOff + 8) = REL_NULL_I32 ∧
      readI64At m.bytes (rootOff + 16) = v
  | lo, hi, rootOff, .node v l r =>
      ∃ lHi lOff rOff,
        lo ≤ lOff ∧ lHi ≤ rOff ∧ rOff + TREE_NODE_BYTES ≤ rootOff ∧
        hi = rootOff + TREE_NODE_BYTES ∧
        RepresentsTree m rid lo lHi lOff l ∧
        RepresentsTree m rid lHi rootOff rOff r ∧
        SafeTypedInRegion m rootOff TREE_NODE_BYTES .treeNode rid ∧
        readU32At m.bytes rootOff = 1 ∧
        decodeByteRel rootOff (readI32At m.bytes (rootOff + 4)) = some lOff ∧
        decodeByteRel rootOff (readI32At m.bytes (rootOff + 8)) = some rOff ∧
        readI64At m.bytes (rootOff + 16) = v

theorem representsTree_bounds {m rid lo hi rootOff t}
    (h : RepresentsTree m rid lo hi rootOff t) :
    lo ≤ rootOff ∧ hi = rootOff + TREE_NODE_BYTES ∧ hi ≤ m.sp ∧ m.sp ≤ m.cap := by
  cases t with
  | leaf v =>
    rcases h with ⟨hlo, hhi, hs, _, _, _, _⟩
    exact ⟨by omega, hhi, by have := hs.1.2.2.2.2.1; omega, hs.1.2.2.2.2.2.1⟩
  | node v l r =>
    rcases h with ⟨_, _, _, hl1, hl2, hr, hhi, hrepL, _, hs, _, _, _, _⟩
    have hbL := representsTree_bounds hrepL
    exact ⟨by omega, hhi, by have := hs.1.2.2.2.2.1; omega, hs.1.2.2.2.2.2.1⟩

/-- Frame preservation for `RepresentsTree`: modifying bytes/meta outside `[lo, hi)`
    (e.g., allocating later objects or popping an inner frame) preserves `RepresentsTree`. -/
private theorem readU32At_congr {f g : Nat → Nat} {off : Nat}
    (h : ∀ p, off ≤ p → p < off + 4 → f p = g p) :
    readU32At f off = readU32At g off :=
  congrArg decodeU32LE (readBytes_congr f g off 4 h)

private theorem readI32At_congr {f g : Nat → Nat} {off : Nat}
    (h : ∀ p, off ≤ p → p < off + 4 → f p = g p) :
    readI32At f off = readI32At g off :=
  congrArg decodeI32LE (readBytes_congr f g off 4 h)

private theorem readI64At_congr {f g : Nat → Nat} {off : Nat}
    (h : ∀ p, off ≤ p → p < off + 8 → f p = g p) :
    readI64At f off = readI64At g off :=
  congrArg decodeI64LE (readBytes_congr f g off 8 h)

theorem representsTree_preserve {m m' : FlatMem} {rid lo hi rootOff : Nat} {t : HTree}
    (h : RepresentsTree m rid lo hi rootOff t)
    (hsp : hi ≤ m'.sp) (hcap : m'.sp ≤ m'.cap) (hrid : rid < m'.frames.length)
    (hagree : ∀ p, lo ≤ p → p < hi → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) :
    RepresentsTree m' rid lo hi rootOff t := by
  have h24 : TREE_NODE_BYTES = 24 := rfl
  induction t generalizing lo hi rootOff with
  | leaf v =>
    rcases h with ⟨hlo, hhi, hs, ht, hl, hr, hv⟩
    refine ⟨hlo, hhi,
      safeTypedInRegion_preserve hs (by omega) hcap hrid
        (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_, ?_, ?_, ?_⟩
    · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact ht
    · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hl
    · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hr
    · rw [readI64At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hv
  | node v l r ihl ihr =>
    rcases h with ⟨lHi, lOff, rOff, hl1, hl2, hr, hhi, hrepL, hrepR, hs, ht, hdl, hdr, hv⟩
    have hbL := representsTree_bounds hrepL
    have hbR := representsTree_bounds hrepR
    refine ⟨lHi, lOff, rOff, hl1, hl2, hr, hhi,
      ihl hrepL (by omega) (fun p hp1 hp2 => hagree p hp1 (by omega)),
      ihr hrepR (by omega) (fun p hp1 hp2 => hagree p (by omega) (by omega)),
      safeTypedInRegion_preserve hs (by omega) hcap hrid
        (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_, ?_, ?_, ?_⟩
    · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact ht
    · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hdl
    · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hdr
    · rw [readI64At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hv

/-- Master linearization theorem for `HTree`:
    `emitTreeFlat` allocates exactly `24 * t.nodeCount` bytes, preserves `MemWF`,
    preserves all bytes & effective types below `m.sp`, and establishes `RepresentsTree`. -/
theorem emitTreeFlat_correct (m : FlatMem) (f : FrameDesc) (rest : List FrameDesc) (t : HTree)
    (hwf : MemWF m) (hfs : m.frames = f :: rest)
    (hi64 : t.i64Safe)
    (hcap : m.sp + TREE_NODE_BYTES * t.nodeCount ≤ m.cap) :
    ∃ m' rootOff,
      emitTreeFlat m t = some (m', rootOff) ∧
      MemWF m' ∧
      m'.sp = m.sp + TREE_NODE_BYTES * t.nodeCount ∧
      m'.cap = m.cap ∧
      m'.frames = m.frames ∧
      RepresentsTree m' f.regionId m.sp m'.sp rootOff t ∧
      (∀ p, p < m.sp → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) := by
  induction t generalizing m with
  | leaf v =>
    unfold HTree.i64Safe at hi64
    unfold HTree.nodeCount at hcap
    have hbs_len : (encodeTreeNode 0 REL_NULL_I32 REL_NULL_I32 v).length = TREE_NODE_BYTES := rfl
    have ⟨m', halloc, hwf', hsp', hcap', hfs', hread, hsafe, hpres⟩ :=
      flatAllocObj_wf m f rest .treeNode (encodeTreeNode 0 REL_NULL_I32 REL_NULL_I32 v)
        hwf hfs (by decide) (by rw [hbs_len]; unfold TREE_NODE_BYTES; omega)
        (by rw [hbs_len]; unfold TREE_NODE_BYTES FLAT_ALIGN; omega)
        (encodeTreeNode_bytes_lt _ _ _ _) (by rw [hbs_len]; omega)
    rw [hbs_len] at hread hsafe
    have hslices := readBytes_subslice_append5 m'.bytes m.sp
      (encodeU32LE 0) (encodeI32LE REL_NULL_I32) (encodeI32LE REL_NULL_I32)
      (encodeU32LE 0) (encodeI64LE v) rfl rfl rfl rfl rfl hread
    rcases hslices with ⟨hs0, hs1, hs2, _, hs4⟩
    refine ⟨m', m.sp, halloc, hwf', by rw [hsp', hbs_len]; unfold HTree.nodeCount; omega, hcap', hfs', ?_, hpres⟩
    refine ⟨rfl, by rw [hsp', hbs_len], hsafe, ?_, ?_, ?_, ?_⟩
    · unfold readU32At; rw [show m.sp = m.sp + 0 by omega, hs0]; exact decodeU32LE_encodeU32LE 0 (by unfold FitsU32; omega)
    · unfold readI32At; rw [hs1]; exact decodeI32LE_encodeI32LE REL_NULL_I32 (by unfold FitsI32 REL_NULL_I32; omega)
    · unfold readI32At; rw [hs2]; exact decodeI32LE_encodeI32LE REL_NULL_I32 (by unfold FitsI32 REL_NULL_I32; omega)
    · unfold readI64At; rw [hs4]; exact decodeI64LE_encodeI64LE v hi64
  | node v l r ihl ihr =>
    rcases hi64 with ⟨hv64, hl64, hr64⟩
    have htot : TREE_NODE_BYTES * (HTree.node v l r).nodeCount =
        TREE_NODE_BYTES * l.nodeCount + TREE_NODE_BYTES * r.nodeCount + TREE_NODE_BYTES := by
      simp only [HTree.nodeCount]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [htot] at hcap ⊢
    have ⟨m1, lOff, hemitL, hwf1, hsp1, hcap1, hfs1, hrepL, hpres1⟩ :=
      ihl m hwf hfs hl64 (by omega)
    have ⟨m2, rOff, hemitR, hwf2, hsp2, hcap2, hfs2, hrepR, hpres2⟩ :=
      ihr m1 hwf1 (by rw [hfs1, hfs]) hr64 (by omega)
    have hbL := representsTree_bounds hrepL
    have hbR := representsTree_bounds hrepR
    have hsp2_le_max : m2.sp ≤ MAX_FLAT_CAP := by have := hwf2.sp_le_cap; have := hwf2.cap_le_max; omega
    have hlOff_le_max : lOff ≤ MAX_FLAT_CAP := by omega
    have hrOff_le_max : rOff ≤ MAX_FLAT_CAP := by omega
    let lRel := encodeByteRel m2.sp (some lOff)
    let rRel := encodeByteRel m2.sp (some rOff)
    let bs := encodeTreeNode 1 lRel rRel v
    have hbs_len : bs.length = TREE_NODE_BYTES := rfl
    have ⟨m3, halloc, hwf3, hsp3, hcap3, hfs3, hread, hsafe, hpres3⟩ :=
      flatAllocObj_wf m2 f rest .treeNode bs hwf2 (by rw [hfs2, hfs1, hfs])
        (by decide) (by rw [hbs_len]; unfold TREE_NODE_BYTES; omega)
        (by rw [hbs_len]; unfold TREE_NODE_BYTES FLAT_ALIGN; omega)
        (encodeTreeNode_bytes_lt _ _ _ _) (by rw [hbs_len]; omega)
    rw [hbs_len] at hread hsafe
    have hslices := readBytes_subslice_append5 m3.bytes m2.sp
      (encodeU32LE 1) (encodeI32LE lRel) (encodeI32LE rRel)
      (encodeU32LE 0) (encodeI64LE v) rfl rfl rfl rfl rfl hread
    rcases hslices with ⟨hs0, hs1, hs2, _, hs4⟩
    have hrid_lt3 : f.regionId < m3.frames.length := by
      have hfw := hwf.frames_wf; rw [hfs] at hfw; rcases hfw with ⟨_, _, hrid, _⟩
      rw [hfs3, hfs2, hfs1, hfs]; simp; omega
    have hrepL3 : RepresentsTree m3 f.regionId m.sp m1.sp lOff l := by
      apply representsTree_preserve hrepL (by omega) hwf3.sp_le_cap hrid_lt3
      intro p hp1 hp2
      have h3 := hpres3 p (by omega)
      have h2 := hpres2 p (by omega)
      exact ⟨h3.1.trans h2.1, h3.2.trans h2.2⟩
    have hrepR3 : RepresentsTree m3 f.regionId m1.sp m2.sp rOff r := by
      apply representsTree_preserve hrepR (by omega) hwf3.sp_le_cap hrid_lt3
      intro p hp1 hp2
      exact hpres3 p (by omega)
    have hlRel_fit : FitsI32 lRel := encodeByteRel_fits_i32 m2.sp (some lOff) hsp2_le_max (fun _ h => by injection h with e; subst e; exact hlOff_le_max)
    have hrRel_fit : FitsI32 rRel := encodeByteRel_fits_i32 m2.sp (some rOff) hsp2_le_max (fun _ h => by injection h with e; subst e; exact hrOff_le_max)
    refine ⟨m3, m2.sp, ?_, hwf3, by rw [hsp3, hbs_len, hsp2, hsp1]; omega,
      by rw [hcap3, hcap2, hcap1], by rw [hfs3, hfs2, hfs1], ?_, ?_⟩
    · simp only [emitTreeFlat, hemitL, hemitR]
      exact halloc
    · refine ⟨m1.sp, lOff, rOff, hbL.1, by omega, by omega, by rw [hsp3, hbs_len],
        hrepL3, hrepR3, hsafe, ?_, ?_, ?_, ?_⟩
      · unfold readU32At; rw [show m2.sp = m2.sp + 0 by omega, hs0]; exact decodeU32LE_encodeU32LE 1 (by unfold FitsU32; omega)
      · unfold readI32At; rw [hs1, decodeI32LE_encodeI32LE lRel hlRel_fit]
        exact decodeByteRel_encodeByteRel m2.sp (some lOff) hsp2_le_max (fun _ h => by injection h with e; subst e; exact hlOff_le_max)
      · unfold readI32At; rw [hs2, decodeI32LE_encodeI32LE rRel hrRel_fit]
        exact decodeByteRel_encodeByteRel m2.sp (some rOff) hsp2_le_max (fun _ h => by injection h with e; subst e; exact hrOff_le_max)
      · unfold readI64At; rw [hs4]; exact decodeI64LE_encodeI64LE v hv64
    · intro p hp
      have h3 := hpres3 p (by omega)
      have h2 := hpres2 p (by omega)
      have h1 := hpres1 p hp
      exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩

/-- Flat byte-level tree evaluator with runtime `checkSafeAccess` guard at every node.
    Follows signed `int32_t` relative byte offsets `left_rel` and `right_rel`
    directly on `m.bytes`. -/
def flatTreeMapEval (m : FlatMem) (f : Int → Int) : Nat → Nat → Option Int
  | 0, _ => none
  | fuel + 1, off =>
      if checkSafeAccess m off TREE_NODE_BYTES .treeNode then
        let tag := readU32At m.bytes off
        let v := readI64At m.bytes (off + 16)
        if tag == 0 then
          some (f v)
        else if tag == 1 then
          let lRel := readI32At m.bytes (off + 4)
          let rRel := readI32At m.bytes (off + 8)
          match decodeByteRel off lRel, decodeByteRel off rRel with
          | some lOff, some rOff =>
              match flatTreeMapEval m f fuel lOff, flatTreeMapEval m f fuel rOff with
              | some lv, some rv => some (f v + 2 * lv + 3 * rv)
              | _, _ => none
          | _, _ => none
        else none
      else none

/-- Soundness of flat byte-level tree evaluation:
    for ANY `fuel ≥ t.nodeCount`, `flatTreeMapEval` passes every `checkSafeAccess`
    check (alignment, bounds, no-UAF, strict-aliasing) and computes `t.mapEval f`! -/
theorem flatTreeMapEval_sound (m : FlatMem) (rid lo hi rootOff fuel : Nat)
    (t : HTree) (f : Int → Int)
    (hrep : RepresentsTree m rid lo hi rootOff t)
    (hfuel : t.nodeCount ≤ fuel) :
    flatTreeMapEval m f fuel rootOff = some (t.mapEval f) := by
  induction t generalizing lo hi rootOff fuel with
  | leaf v =>
    rcases hrep with ⟨_, _, hs, htag, _, _, hv⟩
    cases fuel with
    | zero => simp [HTree.nodeCount] at hfuel
    | succ k =>
      have hchk : checkSafeAccess m rootOff TREE_NODE_BYTES .treeNode = true :=
        (checkSafeAccess_iff m rootOff TREE_NODE_BYTES .treeNode).mpr hs.1
      simp [flatTreeMapEval, hchk, htag, hv, HTree.mapEval]
  | node v l r ihl ihr =>
    rcases hrep with ⟨lHi, lOff, rOff, _, _, _, _, hrepL, hrepR, hs, htag, hdl, hdr, hv⟩
    cases fuel with
    | zero => simp [HTree.nodeCount] at hfuel
    | succ k =>
      simp only [HTree.nodeCount] at hfuel
      have hchk : checkSafeAccess m rootOff TREE_NODE_BYTES .treeNode = true :=
        (checkSafeAccess_iff m rootOff TREE_NODE_BYTES .treeNode).mpr hs.1
      have hL := ihl _ _ _ k hrepL (by omega)
      have hR := ihr _ _ _ k hrepR (by omega)
      simp [flatTreeMapEval, hchk, htag, hdl, hdr, hL, hR, hv, HTree.mapEval]

/-- Exact `memcpy` relocation invariance for linearized trees:
    shifting all bytes of `[lo, hi)` by `delta` (`lo' = lo + delta`, `hi' = hi + delta`,
    `rootOff' = rootOff + delta`) preserves `RepresentsTree` with ZERO pointer fixup! -/
theorem representsTree_relocate_shift (m m' : FlatMem) (rid rid' lo hi rootOff delta : Nat)
    (t : HTree)
    (hrep : RepresentsTree m rid lo hi rootOff t)
    (_halign : delta % FLAT_ALIGN = 0)
    (hbytes : ∀ p, lo ≤ p → p < hi → m'.bytes (p + delta) = m.bytes p)
    (hsafe_shift : ∀ off, lo ≤ off → off + TREE_NODE_BYTES ≤ hi →
      SafeTypedInRegion m off TREE_NODE_BYTES .treeNode rid →
      SafeTypedInRegion m' (off + delta) TREE_NODE_BYTES .treeNode rid') :
    RepresentsTree m' rid' (lo + delta) (hi + delta) (rootOff + delta) t := by
  have h24 : TREE_NODE_BYTES = 24 := rfl
  induction t generalizing lo hi rootOff with
  | leaf v =>
    rcases hrep with ⟨hlo, hhi, hs, htag, hl, hr, hv⟩
    have hshiftBytes : ∀ k n, rootOff ≤ rootOff + k → rootOff + k + n ≤ hi →
        readBytes m'.bytes (rootOff + delta + k) n = readBytes m.bytes (rootOff + k) n := by
      intro k n _ hle
      induction n generalizing k with
      | zero => rfl
      | succ j ih =>
        simp only [readBytes]
        congr 1
        · rw [show rootOff + delta + k = (rootOff + k) + delta by omega]
          exact hbytes (rootOff + k) (by omega) (by omega)
        · rw [show rootOff + delta + k + 1 = rootOff + delta + (k + 1) by omega,
              show rootOff + k + 1 = rootOff + (k + 1) by omega]
          exact ih (k + 1) (by omega) (by omega)
    refine ⟨by omega, by omega, hsafe_shift rootOff (by omega) (by omega) hs, ?_, ?_, ?_, ?_⟩
    · unfold readU32At
      have h0 := hshiftBytes 0 4 (by omega) (by unfold TREE_NODE_BYTES at *; omega)
      simpa using congrArg decodeU32LE h0 |>.trans htag
    · unfold readI32At
      have h4 := hshiftBytes 4 4 (by omega) (by unfold TREE_NODE_BYTES at *; omega)
      exact (congrArg decodeI32LE h4).trans hl
    · unfold readI32At
      have h8 := hshiftBytes 8 4 (by omega) (by unfold TREE_NODE_BYTES at *; omega)
      exact (congrArg decodeI32LE h8).trans hr
    · unfold readI64At
      have h16 := hshiftBytes 16 8 (by omega) (by unfold TREE_NODE_BYTES at *; omega)
      exact (congrArg decodeI64LE h16).trans hv
  | node v l r ihl ihr =>
    rcases hrep with ⟨lHi, lOff, rOff, hl1, hl2, hr, hhi, hrepL, hrepR, hs, htag, hdl, hdr, hv⟩
    have hbL := representsTree_bounds hrepL
    have hbR := representsTree_bounds hrepR
    have hshiftBytes : ∀ k n, rootOff + k + n ≤ hi →
        readBytes m'.bytes (rootOff + delta + k) n = readBytes m.bytes (rootOff + k) n := by
      intro k n hle
      induction n generalizing k with
      | zero => rfl
      | succ j ih =>
        simp only [readBytes]
        congr 1
        · rw [show rootOff + delta + k = (rootOff + k) + delta by omega]
          exact hbytes (rootOff + k) (by omega) (by omega)
        · rw [show rootOff + delta + k + 1 = rootOff + delta + (k + 1) by omega,
              show rootOff + k + 1 = rootOff + (k + 1) by omega]
          exact ih (k + 1) (by omega)
    have hdecShift : ∀ (rel : Int) (target : Nat),
        decodeByteRel rootOff rel = some target →
        decodeByteRel (rootOff + delta) rel = some (target + delta) := by
      intro rel target hdec
      unfold decodeByteRel at hdec ⊢
      by_cases hnull : (rel == REL_NULL_I32) = true
      · simp [hnull] at hdec
      · simp only [Bool.not_eq_true] at hnull
        simp only [hnull, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
        by_cases hnn : 0 ≤ (rootOff : Int) + rel
        · simp only [hnn, ↓reduceIte, Option.some.injEq] at hdec
          have hnn' : 0 ≤ ((rootOff + delta : Nat) : Int) + rel := by omega
          simp only [hnn', ↓reduceIte, Option.some.injEq]
          omega
        · simp [hnn] at hdec
    refine ⟨lHi + delta, lOff + delta, rOff + delta, by omega, by omega, by omega, by omega,
      ihl _ _ _ hrepL (fun p hp1 hp2 => hbytes p hp1 (by omega))
        (fun off ho1 ho2 => hsafe_shift off ho1 (by omega)),
      ihr _ _ _ hrepR (fun p hp1 hp2 => hbytes p (by omega) (by omega))
        (fun off ho1 ho2 => hsafe_shift off (by omega) (by omega)),
      hsafe_shift rootOff (by omega) (by omega) hs, ?_, ?_, ?_, ?_⟩
    · unfold readU32At
      have h0 := hshiftBytes 0 4 (by unfold TREE_NODE_BYTES at *; omega)
      simpa using (congrArg decodeU32LE h0).trans htag
    · unfold readI32At
      have h4 := hshiftBytes 4 4 (by unfold TREE_NODE_BYTES at *; omega)
      rw [congrArg decodeI32LE h4]
      exact hdecShift _ lOff hdl
    · unfold readI32At
      have h8 := hshiftBytes 8 4 (by unfold TREE_NODE_BYTES at *; omega)
      rw [congrArg decodeI32LE h8]
      exact hdecShift _ rOff hdr
    · unfold readI64At
      have h16 := hshiftBytes 16 8 (by unfold TREE_NODE_BYTES at *; omega)
      exact (congrArg decodeI64LE h16).trans hv

-- ============================================================================
-- SECTION 3B: Higher-Order Closures (`HClos`) — Defunctionalization & Flat Eval
-- ============================================================================

/-- Composable higher-order closure algebra `Int → Int` with captured scalar
    environments (same expressiveness as Brique 4 `HoFn`). -/
inductive HClos where
  | id      : HClos
  | addK    : Int → HClos
  | mulK    : Int → HClos
  | subFrom : Int → HClos
  | comp    : HClos → HClos → HClos
  | condPos : HClos → HClos → HClos
  deriving Repr, DecidableEq

def evalHClos : HClos → Int → Int
  | .id, x          => x
  | .addK k, x      => x + k
  | .mulK k, x      => x * k
  | .subFrom k, x   => k - x
  | .comp f g, x    => evalHClos f (evalHClos g x)
  | .condPos f g, x => if 0 < x then evalHClos f x else evalHClos g x

def HClos.nodeCount : HClos → Nat
  | .id          => 1
  | .addK _      => 1
  | .mulK _      => 1
  | .subFrom _   => 1
  | .comp f g    => f.nodeCount + g.nodeCount + 1
  | .condPos f g => f.nodeCount + g.nodeCount + 1

theorem HClos.nodeCount_pos (c : HClos) : 0 < c.nodeCount := by
  cases c <;> simp [HClos.nodeCount] <;> omega

def HClos.i64Safe : HClos → Prop
  | .id          => True
  | .addK k      => FitsI64 k
  | .mulK k      => FitsI64 k
  | .subFrom k   => FitsI64 k
  | .comp f g    => f.i64Safe ∧ g.i64Safe
  | .condPos f g => f.i64Safe ∧ g.i64Safe

/-- Encode one 24-byte packed closure record (zero raw pointers, zero fn pointers):
    `[0..3] tag (u32: 0..5), [4..7] c0_rel (i32), [8..11] c1_rel (i32),
     [12..15] reserved (u32 = 0), [16..23] imm (i64)`. -/
def encodeCloRec (tag : Nat) (c0Rel c1Rel imm : Int) : List Nat :=
  encodeU32LE tag ++ encodeI32LE c0Rel ++ encodeI32LE c1Rel ++ encodeU32LE 0 ++ encodeI64LE imm

theorem encodeCloRec_length (tag : Nat) (c0Rel c1Rel imm : Int) :
    (encodeCloRec tag c0Rel c1Rel imm).length = CLO_REC_BYTES := rfl

theorem encodeCloRec_bytes_lt (tag : Nat) (c0Rel c1Rel imm : Int) :
    ∀ b ∈ encodeCloRec tag c0Rel c1Rel imm, b < 256 := by
  intro b hb
  unfold encodeCloRec at hb
  simp only [List.mem_append] at hb
  rcases hb with ((((h | h) | h) | h) | h)
  · exact encodeU32LE_bytes_lt _ b h
  · exact encodeI32LE_bytes_lt _ b h
  · exact encodeI32LE_bytes_lt _ b h
  · exact encodeU32LE_bytes_lt _ b h
  · exact encodeI64LE_bytes_lt _ b h

/-- Post-order byte linearization (Reynolds defunctionalization) of `HClos`
    into the current LIFO frame. -/
def emitClosFlat (m : FlatMem) : HClos → Option (FlatMem × Nat)
  | .id =>
      flatAllocObj m .cloRec (encodeCloRec 0 REL_NULL_I32 REL_NULL_I32 0)
  | .addK k =>
      flatAllocObj m .cloRec (encodeCloRec 1 REL_NULL_I32 REL_NULL_I32 k)
  | .mulK k =>
      flatAllocObj m .cloRec (encodeCloRec 2 REL_NULL_I32 REL_NULL_I32 k)
  | .subFrom k =>
      flatAllocObj m .cloRec (encodeCloRec 3 REL_NULL_I32 REL_NULL_I32 k)
  | .comp f g =>
      match emitClosFlat m f with
      | none => none
      | some (m1, fOff) =>
          match emitClosFlat m1 g with
          | none => none
          | some (m2, gOff) =>
              let pOff := m2.sp
              let c0Rel := encodeByteRel pOff (some fOff)
              let c1Rel := encodeByteRel pOff (some gOff)
              flatAllocObj m2 .cloRec (encodeCloRec 4 c0Rel c1Rel 0)
  | .condPos f g =>
      match emitClosFlat m f with
      | none => none
      | some (m1, fOff) =>
          match emitClosFlat m1 g with
          | none => none
          | some (m2, gOff) =>
              let pOff := m2.sp
              let c0Rel := encodeByteRel pOff (some fOff)
              let c1Rel := encodeByteRel pOff (some gOff)
              flatAllocObj m2 .cloRec (encodeCloRec 5 c0Rel c1Rel 0)

def RepresentsClos (m : FlatMem) (rid : Nat) : Nat → Nat → Nat → HClos → Prop
  | lo, hi, rootOff, .id =>
      lo = rootOff ∧ hi = rootOff + CLO_REC_BYTES ∧
      SafeTypedInRegion m rootOff CLO_REC_BYTES .cloRec rid ∧
      readU32At m.bytes rootOff = 0
  | lo, hi, rootOff, .addK k =>
      lo = rootOff ∧ hi = rootOff + CLO_REC_BYTES ∧
      SafeTypedInRegion m rootOff CLO_REC_BYTES .cloRec rid ∧
      readU32At m.bytes rootOff = 1 ∧ readI64At m.bytes (rootOff + 16) = k
  | lo, hi, rootOff, .mulK k =>
      lo = rootOff ∧ hi = rootOff + CLO_REC_BYTES ∧
      SafeTypedInRegion m rootOff CLO_REC_BYTES .cloRec rid ∧
      readU32At m.bytes rootOff = 2 ∧ readI64At m.bytes (rootOff + 16) = k
  | lo, hi, rootOff, .subFrom k =>
      lo = rootOff ∧ hi = rootOff + CLO_REC_BYTES ∧
      SafeTypedInRegion m rootOff CLO_REC_BYTES .cloRec rid ∧
      readU32At m.bytes rootOff = 3 ∧ readI64At m.bytes (rootOff + 16) = k
  | lo, hi, rootOff, .comp f g =>
      ∃ fHi fOff gOff,
        lo ≤ fOff ∧ fHi ≤ gOff ∧ gOff + CLO_REC_BYTES ≤ rootOff ∧
        hi = rootOff + CLO_REC_BYTES ∧
        RepresentsClos m rid lo fHi fOff f ∧
        RepresentsClos m rid fHi rootOff gOff g ∧
        SafeTypedInRegion m rootOff CLO_REC_BYTES .cloRec rid ∧
        readU32At m.bytes rootOff = 4 ∧
        decodeByteRel rootOff (readI32At m.bytes (rootOff + 4)) = some fOff ∧
        decodeByteRel rootOff (readI32At m.bytes (rootOff + 8)) = some gOff
  | lo, hi, rootOff, .condPos f g =>
      ∃ fHi fOff gOff,
        lo ≤ fOff ∧ fHi ≤ gOff ∧ gOff + CLO_REC_BYTES ≤ rootOff ∧
        hi = rootOff + CLO_REC_BYTES ∧
        RepresentsClos m rid lo fHi fOff f ∧
        RepresentsClos m rid fHi rootOff gOff g ∧
        SafeTypedInRegion m rootOff CLO_REC_BYTES .cloRec rid ∧
        readU32At m.bytes rootOff = 5 ∧
        decodeByteRel rootOff (readI32At m.bytes (rootOff + 4)) = some fOff ∧
        decodeByteRel rootOff (readI32At m.bytes (rootOff + 8)) = some gOff

theorem representsClos_bounds {m rid lo hi rootOff c}
    (h : RepresentsClos m rid lo hi rootOff c) :
    lo ≤ rootOff ∧ hi = rootOff + CLO_REC_BYTES ∧ hi ≤ m.sp ∧ m.sp ≤ m.cap := by
  cases c with
  | id => rcases h with ⟨h1, h2, hs, _⟩; exact ⟨by omega, h2, by have := hs.1.2.2.2.2.1; omega, hs.1.2.2.2.2.2.1⟩
  | addK _ => rcases h with ⟨h1, h2, hs, _, _⟩; exact ⟨by omega, h2, by have := hs.1.2.2.2.2.1; omega, hs.1.2.2.2.2.2.1⟩
  | mulK _ => rcases h with ⟨h1, h2, hs, _, _⟩; exact ⟨by omega, h2, by have := hs.1.2.2.2.2.1; omega, hs.1.2.2.2.2.2.1⟩
  | subFrom _ => rcases h with ⟨h1, h2, hs, _, _⟩; exact ⟨by omega, h2, by have := hs.1.2.2.2.2.1; omega, hs.1.2.2.2.2.2.1⟩
  | comp _ _ =>
    rcases h with ⟨_, _, _, h1, h2, h3, h4, hrepF, _, hs, _, _, _⟩
    have hbF := representsClos_bounds hrepF
    exact ⟨by omega, h4, by have := hs.1.2.2.2.2.1; omega, hs.1.2.2.2.2.2.1⟩
  | condPos _ _ =>
    rcases h with ⟨_, _, _, h1, h2, h3, h4, hrepF, _, hs, _, _, _⟩
    have hbF := representsClos_bounds hrepF
    exact ⟨by omega, h4, by have := hs.1.2.2.2.2.1; omega, hs.1.2.2.2.2.2.1⟩

theorem representsClos_preserve {m m' : FlatMem} {rid lo hi rootOff : Nat} {c : HClos}
    (h : RepresentsClos m rid lo hi rootOff c)
    (hsp : hi ≤ m'.sp) (hcap : m'.sp ≤ m'.cap) (hrid : rid < m'.frames.length)
    (hagree : ∀ p, lo ≤ p → p < hi → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) :
    RepresentsClos m' rid lo hi rootOff c := by
  have h24 : CLO_REC_BYTES = 24 := rfl
  induction c generalizing lo hi rootOff with
  | id =>
    rcases h with ⟨hlo, hhi, hs, ht⟩
    refine ⟨hlo, hhi, safeTypedInRegion_preserve hs (by omega) hcap hrid
      (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_⟩
    rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact ht
  | addK k =>
    rcases h with ⟨hlo, hhi, hs, ht, hk⟩
    refine ⟨hlo, hhi, safeTypedInRegion_preserve hs (by omega) hcap hrid
      (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_, ?_⟩
    · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact ht
    · rw [readI64At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hk
  | mulK k =>
    rcases h with ⟨hlo, hhi, hs, ht, hk⟩
    refine ⟨hlo, hhi, safeTypedInRegion_preserve hs (by omega) hcap hrid
      (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_, ?_⟩
    · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact ht
    · rw [readI64At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hk
  | subFrom k =>
    rcases h with ⟨hlo, hhi, hs, ht, hk⟩
    refine ⟨hlo, hhi, safeTypedInRegion_preserve hs (by omega) hcap hrid
      (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_, ?_⟩
    · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact ht
    · rw [readI64At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hk
  | comp f g ihf ihg =>
    rcases h with ⟨fHi, fOff, gOff, h1, h2, h3, hhi, hrepF, hrepG, hs, ht, hd0, hd1⟩
    have hbF := representsClos_bounds hrepF
    refine ⟨fHi, fOff, gOff, h1, h2, h3, hhi,
      ihf hrepF (by omega) (fun p hp1 hp2 => hagree p hp1 (by omega)),
      ihg hrepG (by omega) (fun p hp1 hp2 => hagree p (by omega) (by omega)),
      safeTypedInRegion_preserve hs (by omega) hcap hrid
        (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_, ?_, ?_⟩
    · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact ht
    · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hd0
    · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hd1
  | condPos f g ihf ihg =>
    rcases h with ⟨fHi, fOff, gOff, h1, h2, h3, hhi, hrepF, hrepG, hs, ht, hd0, hd1⟩
    have hbF := representsClos_bounds hrepF
    refine ⟨fHi, fOff, gOff, h1, h2, h3, hhi,
      ihf hrepF (by omega) (fun p hp1 hp2 => hagree p hp1 (by omega)),
      ihg hrepG (by omega) (fun p hp1 hp2 => hagree p (by omega) (by omega)),
      safeTypedInRegion_preserve hs (by omega) hcap hrid
        (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_, ?_, ?_⟩
    · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact ht
    · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hd0
    · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hd1

private theorem emitClosLeaf_correct (m : FlatMem) (f : FrameDesc) (rest : List FrameDesc)
    (tag : Nat) (k : Int) (hwf : MemWF m) (hfs : m.frames = f :: rest)
    (htag : FitsU32 tag) (hk : FitsI64 k) (hcap : m.sp + CLO_REC_BYTES ≤ m.cap) :
    ∃ m', flatAllocObj m .cloRec (encodeCloRec tag REL_NULL_I32 REL_NULL_I32 k) = some (m', m.sp) ∧
      MemWF m' ∧ m'.sp = m.sp + CLO_REC_BYTES ∧ m'.cap = m.cap ∧ m'.frames = m.frames ∧
      SafeTypedInRegion m' m.sp CLO_REC_BYTES .cloRec f.regionId ∧
      readU32At m'.bytes m.sp = tag ∧ readI64At m'.bytes (m.sp + 16) = k ∧
      (∀ p, p < m.sp → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) := by
  have hbs_len : (encodeCloRec tag REL_NULL_I32 REL_NULL_I32 k).length = CLO_REC_BYTES := rfl
  have ⟨m', halloc, hwf', hsp', hcap', hfs', hread, hsafe, hpres⟩ :=
    flatAllocObj_wf m f rest .cloRec (encodeCloRec tag REL_NULL_I32 REL_NULL_I32 k)
      hwf hfs (by decide) (by rw [hbs_len]; unfold CLO_REC_BYTES; omega)
      (by rw [hbs_len]; unfold CLO_REC_BYTES FLAT_ALIGN; omega)
      (encodeCloRec_bytes_lt _ _ _ _) (by rw [hbs_len]; omega)
  rw [hbs_len] at hread hsafe
  have hslices := readBytes_subslice_append5 m'.bytes m.sp
    (encodeU32LE tag) (encodeI32LE REL_NULL_I32) (encodeI32LE REL_NULL_I32)
    (encodeU32LE 0) (encodeI64LE k) rfl rfl rfl rfl rfl hread
  rcases hslices with ⟨hs0, _, _, _, hs4⟩
  refine ⟨m', halloc, hwf', by rw [hsp', hbs_len], hcap', hfs', hsafe, ?_, ?_, hpres⟩
  · unfold readU32At; rw [show m.sp = m.sp + 0 by omega, hs0]; exact decodeU32LE_encodeU32LE tag htag
  · unfold readI64At; rw [hs4]; exact decodeI64LE_encodeI64LE k hk

/-- Master linearization (defunctionalization) theorem for `HClos`. -/
theorem emitClosFlat_correct (m : FlatMem) (f : FrameDesc) (rest : List FrameDesc) (c : HClos)
    (hwf : MemWF m) (hfs : m.frames = f :: rest)
    (hi64 : c.i64Safe)
    (hcap : m.sp + CLO_REC_BYTES * c.nodeCount ≤ m.cap) :
    ∃ m' rootOff,
      emitClosFlat m c = some (m', rootOff) ∧
      MemWF m' ∧
      m'.sp = m.sp + CLO_REC_BYTES * c.nodeCount ∧
      m'.cap = m.cap ∧
      m'.frames = m.frames ∧
      RepresentsClos m' f.regionId m.sp m'.sp rootOff c ∧
      (∀ p, p < m.sp → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) := by
  induction c generalizing m with
  | id =>
    simp only [HClos.nodeCount, Nat.mul_one] at hcap ⊢
    have ⟨m', ha, hwf', hsp', hc', hf', hs, ht, _, hp⟩ :=
      emitClosLeaf_correct m f rest 0 0 hwf hfs (by unfold FitsU32; omega) (by unfold FitsI64; omega) hcap
    exact ⟨m', m.sp, ha, hwf', hsp', hc', hf', ⟨rfl, hsp', hs, ht⟩, hp⟩
  | addK k =>
    simp only [HClos.nodeCount, Nat.mul_one] at hcap ⊢
    have ⟨m', ha, hwf', hsp', hc', hf', hs, ht, hk, hp⟩ :=
      emitClosLeaf_correct m f rest 1 k hwf hfs (by unfold FitsU32; omega) hi64 hcap
    exact ⟨m', m.sp, ha, hwf', hsp', hc', hf', ⟨rfl, hsp', hs, ht, hk⟩, hp⟩
  | mulK k =>
    simp only [HClos.nodeCount, Nat.mul_one] at hcap ⊢
    have ⟨m', ha, hwf', hsp', hc', hf', hs, ht, hk, hp⟩ :=
      emitClosLeaf_correct m f rest 2 k hwf hfs (by unfold FitsU32; omega) hi64 hcap
    exact ⟨m', m.sp, ha, hwf', hsp', hc', hf', ⟨rfl, hsp', hs, ht, hk⟩, hp⟩
  | subFrom k =>
    simp only [HClos.nodeCount, Nat.mul_one] at hcap ⊢
    have ⟨m', ha, hwf', hsp', hc', hf', hs, ht, hk, hp⟩ :=
      emitClosLeaf_correct m f rest 3 k hwf hfs (by unfold FitsU32; omega) hi64 hcap
    exact ⟨m', m.sp, ha, hwf', hsp', hc', hf', ⟨rfl, hsp', hs, ht, hk⟩, hp⟩
  | comp cf cg ihf ihg =>
    rcases hi64 with ⟨hf64, hg64⟩
    have htot : CLO_REC_BYTES * (HClos.comp cf cg).nodeCount =
        CLO_REC_BYTES * cf.nodeCount + CLO_REC_BYTES * cg.nodeCount + CLO_REC_BYTES := by
      simp only [HClos.nodeCount]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [htot] at hcap ⊢
    have ⟨m1, fOff, hemitF, hwf1, hsp1, hcap1, hfs1, hrepF, hpres1⟩ := ihf m hwf hfs hf64 (by omega)
    have ⟨m2, gOff, hemitG, hwf2, hsp2, hcap2, hfs2, hrepG, hpres2⟩ := ihg m1 hwf1 (by rw [hfs1, hfs]) hg64 (by omega)
    have hbF := representsClos_bounds hrepF; have hbG := representsClos_bounds hrepG
    have hsp2_max : m2.sp ≤ MAX_FLAT_CAP := by have := hwf2.sp_le_cap; have := hwf2.cap_le_max; omega
    let c0Rel := encodeByteRel m2.sp (some fOff)
    let c1Rel := encodeByteRel m2.sp (some gOff)
    let bs := encodeCloRec 4 c0Rel c1Rel 0
    have hbs_len : bs.length = CLO_REC_BYTES := rfl
    have ⟨m3, halloc, hwf3, hsp3, hcap3, hfs3, hread, hsafe, hpres3⟩ :=
      flatAllocObj_wf m2 f rest .cloRec bs hwf2 (by rw [hfs2, hfs1, hfs])
        (by decide) (by rw [hbs_len]; unfold CLO_REC_BYTES; omega)
        (by rw [hbs_len]; unfold CLO_REC_BYTES FLAT_ALIGN; omega)
        (encodeCloRec_bytes_lt _ _ _ _) (by rw [hbs_len]; omega)
    rw [hbs_len] at hread hsafe
    have hslices := readBytes_subslice_append5 m3.bytes m2.sp
      (encodeU32LE 4) (encodeI32LE c0Rel) (encodeI32LE c1Rel)
      (encodeU32LE 0) (encodeI64LE 0) rfl rfl rfl rfl rfl hread
    rcases hslices with ⟨hs0, hs1, hs2, _, _⟩
    have hrid_lt3 : f.regionId < m3.frames.length := by
      have hfw := hwf.frames_wf; rw [hfs] at hfw; rcases hfw with ⟨_, _, hrid, _⟩
      rw [hfs3, hfs2, hfs1, hfs]; simp; omega
    have hrepF3 : RepresentsClos m3 f.regionId m.sp m1.sp fOff cf :=
      representsClos_preserve hrepF (by omega) hwf3.sp_le_cap hrid_lt3
        (fun p hp1 hp2 => let h3 := hpres3 p (by omega); let h2 := hpres2 p (by omega); ⟨h3.1.trans h2.1, h3.2.trans h2.2⟩)
    have hrepG3 : RepresentsClos m3 f.regionId m1.sp m2.sp gOff cg :=
      representsClos_preserve hrepG (by omega) hwf3.sp_le_cap hrid_lt3 (fun p hp1 hp2 => hpres3 p (by omega))
    have hc0_fit : FitsI32 c0Rel := encodeByteRel_fits_i32 m2.sp (some fOff) hsp2_max (fun _ h => by injection h with e; subst e; omega)
    have hc1_fit : FitsI32 c1Rel := encodeByteRel_fits_i32 m2.sp (some gOff) hsp2_max (fun _ h => by injection h with e; subst e; omega)
    refine ⟨m3, m2.sp, by simp only [emitClosFlat, hemitF, hemitG]; exact halloc,
      hwf3, by rw [hsp3, hbs_len, hsp2, hsp1]; omega,
      by rw [hcap3, hcap2, hcap1], by rw [hfs3, hfs2, hfs1], ?_, ?_⟩
    · refine ⟨m1.sp, fOff, gOff, hbF.1, by omega, by omega, by rw [hsp3, hbs_len],
        hrepF3, hrepG3, hsafe, ?_, ?_, ?_⟩
      · unfold readU32At; rw [show m2.sp = m2.sp + 0 by omega, hs0]; exact decodeU32LE_encodeU32LE 4 (by unfold FitsU32; omega)
      · unfold readI32At; rw [hs1, decodeI32LE_encodeI32LE c0Rel hc0_fit]
        exact decodeByteRel_encodeByteRel m2.sp (some fOff) hsp2_max (fun _ h => by injection h with e; subst e; omega)
      · unfold readI32At; rw [hs2, decodeI32LE_encodeI32LE c1Rel hc1_fit]
        exact decodeByteRel_encodeByteRel m2.sp (some gOff) hsp2_max (fun _ h => by injection h with e; subst e; omega)
    · intro p hp
      have h3 := hpres3 p (by omega); have h2 := hpres2 p (by omega); have h1 := hpres1 p hp
      exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
  | condPos cf cg ihf ihg =>
    rcases hi64 with ⟨hf64, hg64⟩
    have htot : CLO_REC_BYTES * (HClos.condPos cf cg).nodeCount =
        CLO_REC_BYTES * cf.nodeCount + CLO_REC_BYTES * cg.nodeCount + CLO_REC_BYTES := by
      simp only [HClos.nodeCount]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [htot] at hcap ⊢
    have ⟨m1, fOff, hemitF, hwf1, hsp1, hcap1, hfs1, hrepF, hpres1⟩ := ihf m hwf hfs hf64 (by omega)
    have ⟨m2, gOff, hemitG, hwf2, hsp2, hcap2, hfs2, hrepG, hpres2⟩ := ihg m1 hwf1 (by rw [hfs1, hfs]) hg64 (by omega)
    have hbF := representsClos_bounds hrepF; have hbG := representsClos_bounds hrepG
    have hsp2_max : m2.sp ≤ MAX_FLAT_CAP := by have := hwf2.sp_le_cap; have := hwf2.cap_le_max; omega
    let c0Rel := encodeByteRel m2.sp (some fOff)
    let c1Rel := encodeByteRel m2.sp (some gOff)
    let bs := encodeCloRec 5 c0Rel c1Rel 0
    have hbs_len : bs.length = CLO_REC_BYTES := rfl
    have ⟨m3, halloc, hwf3, hsp3, hcap3, hfs3, hread, hsafe, hpres3⟩ :=
      flatAllocObj_wf m2 f rest .cloRec bs hwf2 (by rw [hfs2, hfs1, hfs])
        (by decide) (by rw [hbs_len]; unfold CLO_REC_BYTES; omega)
        (by rw [hbs_len]; unfold CLO_REC_BYTES FLAT_ALIGN; omega)
        (encodeCloRec_bytes_lt _ _ _ _) (by rw [hbs_len]; omega)
    rw [hbs_len] at hread hsafe
    have hslices := readBytes_subslice_append5 m3.bytes m2.sp
      (encodeU32LE 5) (encodeI32LE c0Rel) (encodeI32LE c1Rel)
      (encodeU32LE 0) (encodeI64LE 0) rfl rfl rfl rfl rfl hread
    rcases hslices with ⟨hs0, hs1, hs2, _, _⟩
    have hrid_lt3 : f.regionId < m3.frames.length := by
      have hfw := hwf.frames_wf; rw [hfs] at hfw; rcases hfw with ⟨_, _, hrid, _⟩
      rw [hfs3, hfs2, hfs1, hfs]; simp; omega
    have hrepF3 : RepresentsClos m3 f.regionId m.sp m1.sp fOff cf :=
      representsClos_preserve hrepF (by omega) hwf3.sp_le_cap hrid_lt3
        (fun p hp1 hp2 => let h3 := hpres3 p (by omega); let h2 := hpres2 p (by omega); ⟨h3.1.trans h2.1, h3.2.trans h2.2⟩)
    have hrepG3 : RepresentsClos m3 f.regionId m1.sp m2.sp gOff cg :=
      representsClos_preserve hrepG (by omega) hwf3.sp_le_cap hrid_lt3 (fun p hp1 hp2 => hpres3 p (by omega))
    have hc0_fit : FitsI32 c0Rel := encodeByteRel_fits_i32 m2.sp (some fOff) hsp2_max (fun _ h => by injection h with e; subst e; omega)
    have hc1_fit : FitsI32 c1Rel := encodeByteRel_fits_i32 m2.sp (some gOff) hsp2_max (fun _ h => by injection h with e; subst e; omega)
    refine ⟨m3, m2.sp, by simp only [emitClosFlat, hemitF, hemitG]; exact halloc,
      hwf3, by rw [hsp3, hbs_len, hsp2, hsp1]; omega,
      by rw [hcap3, hcap2, hcap1], by rw [hfs3, hfs2, hfs1], ?_, ?_⟩
    · refine ⟨m1.sp, fOff, gOff, hbF.1, by omega, by omega, by rw [hsp3, hbs_len],
        hrepF3, hrepG3, hsafe, ?_, ?_, ?_⟩
      · unfold readU32At; rw [show m2.sp = m2.sp + 0 by omega, hs0]; exact decodeU32LE_encodeU32LE 5 (by unfold FitsU32; omega)
      · unfold readI32At; rw [hs1, decodeI32LE_encodeI32LE c0Rel hc0_fit]
        exact decodeByteRel_encodeByteRel m2.sp (some fOff) hsp2_max (fun _ h => by injection h with e; subst e; omega)
      · unfold readI32At; rw [hs2, decodeI32LE_encodeI32LE c1Rel hc1_fit]
        exact decodeByteRel_encodeByteRel m2.sp (some gOff) hsp2_max (fun _ h => by injection h with e; subst e; omega)
    · intro p hp
      have h3 := hpres3 p (by omega); have h2 := hpres2 p (by omega); have h1 := hpres1 p hp
      exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩

/-- Flat byte-level closure evaluator with runtime `checkSafeAccess` at every record. -/
def flatEvalClos (m : FlatMem) : Nat → Nat → Int → Option Int
  | 0, _, _ => none
  | fuel + 1, off, x =>
      if checkSafeAccess m off CLO_REC_BYTES .cloRec then
        let tag := readU32At m.bytes off
        let imm := readI64At m.bytes (off + 16)
        if tag == 0 then some x
        else if tag == 1 then some (x + imm)
        else if tag == 2 then some (x * imm)
        else if tag == 3 then some (imm - x)
        else if tag == 4 then
          match decodeByteRel off (readI32At m.bytes (off + 4)),
                decodeByteRel off (readI32At m.bytes (off + 8)) with
          | some fOff, some gOff =>
              match flatEvalClos m fuel gOff x with
              | some gx => flatEvalClos m fuel fOff gx
              | none => none
          | _, _ => none
        else if tag == 5 then
          match decodeByteRel off (readI32At m.bytes (off + 4)),
                decodeByteRel off (readI32At m.bytes (off + 8)) with
          | some fOff, some gOff =>
              if 0 < x then flatEvalClos m fuel fOff x else flatEvalClos m fuel gOff x
          | _, _ => none
        else none
      else none

/-- Soundness of flat byte-level closure evaluation. -/
theorem flatEvalClos_sound (m : FlatMem) (rid lo hi rootOff fuel : Nat)
    (c : HClos) (x : Int)
    (hrep : RepresentsClos m rid lo hi rootOff c)
    (hfuel : c.nodeCount ≤ fuel) :
    flatEvalClos m fuel rootOff x = some (evalHClos c x) := by
  induction c generalizing lo hi rootOff fuel x with
  | id =>
    rcases hrep with ⟨_, _, hs, ht⟩
    cases fuel with
    | zero => simp [HClos.nodeCount] at hfuel
    | succ k =>
      have hchk := (checkSafeAccess_iff m rootOff CLO_REC_BYTES .cloRec).mpr hs.1
      simp [flatEvalClos, hchk, ht, evalHClos]
  | addK imm =>
    rcases hrep with ⟨_, _, hs, ht, hk⟩
    cases fuel with
    | zero => simp [HClos.nodeCount] at hfuel
    | succ k =>
      have hchk := (checkSafeAccess_iff m rootOff CLO_REC_BYTES .cloRec).mpr hs.1
      simp [flatEvalClos, hchk, ht, hk, evalHClos]
  | mulK imm =>
    rcases hrep with ⟨_, _, hs, ht, hk⟩
    cases fuel with
    | zero => simp [HClos.nodeCount] at hfuel
    | succ k =>
      have hchk := (checkSafeAccess_iff m rootOff CLO_REC_BYTES .cloRec).mpr hs.1
      simp [flatEvalClos, hchk, ht, hk, evalHClos]
  | subFrom imm =>
    rcases hrep with ⟨_, _, hs, ht, hk⟩
    cases fuel with
    | zero => simp [HClos.nodeCount] at hfuel
    | succ k =>
      have hchk := (checkSafeAccess_iff m rootOff CLO_REC_BYTES .cloRec).mpr hs.1
      simp [flatEvalClos, hchk, ht, hk, evalHClos]
  | comp cf cg ihf ihg =>
    rcases hrep with ⟨_, fOff, gOff, _, _, _, _, hrepF, hrepG, hs, ht, hd0, hd1⟩
    cases fuel with
    | zero => simp [HClos.nodeCount] at hfuel
    | succ k =>
      simp only [HClos.nodeCount] at hfuel
      have hchk := (checkSafeAccess_iff m rootOff CLO_REC_BYTES .cloRec).mpr hs.1
      have hG := ihg _ _ _ k x hrepG (by omega)
      have hF := ihf _ _ _ k (evalHClos cg x) hrepF (by omega)
      simp [flatEvalClos, hchk, ht, hd0, hd1, hG, hF, evalHClos]
  | condPos cf cg ihf ihg =>
    rcases hrep with ⟨_, fOff, gOff, _, _, _, _, hrepF, hrepG, hs, ht, hd0, hd1⟩
    cases fuel with
    | zero => simp [HClos.nodeCount] at hfuel
    | succ k =>
      simp only [HClos.nodeCount] at hfuel
      have hchk := (checkSafeAccess_iff m rootOff CLO_REC_BYTES .cloRec).mpr hs.1
      simp only [flatEvalClos, hchk, ↓reduceIte, ht, hd0, hd1, evalHClos]
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte]; exact ihf _ _ _ k x hrepF (by omega)
      · simp only [hx, ↓reduceIte]; exact ihg _ _ _ k x hrepG (by omega)

/-- Flat byte-level tree evaluation applying a flat byte-level closure on every node. -/
def flatTreeMapClosEval (m : FlatMem) (cloFuel cloOff : Nat) : Nat → Nat → Option Int
  | 0, _ => none
  | fuel + 1, off =>
      if checkSafeAccess m off TREE_NODE_BYTES .treeNode then
        let tag := readU32At m.bytes off
        let v := readI64At m.bytes (off + 16)
        match flatEvalClos m cloFuel cloOff v with
        | none => none
        | some fv =>
            if tag == 0 then some fv
            else if tag == 1 then
              match decodeByteRel off (readI32At m.bytes (off + 4)),
                    decodeByteRel off (readI32At m.bytes (off + 8)) with
              | some lOff, some rOff =>
                  match flatTreeMapClosEval m cloFuel cloOff fuel lOff,
                        flatTreeMapClosEval m cloFuel cloOff fuel rOff with
                  | some lv, some rv => some (fv + 2 * lv + 3 * rv)
                  | _, _ => none
              | _, _ => none
            else none
      else none

theorem flatTreeMapClosEval_sound (m : FlatMem)
    (ridT loT hiT rootT fuelT ridC loC hiC rootC fuelC : Nat)
    (t : HTree) (c : HClos)
    (hrepT : RepresentsTree m ridT loT hiT rootT t)
    (hrepC : RepresentsClos m ridC loC hiC rootC c)
    (hfuelT : t.nodeCount ≤ fuelT) (hfuelC : c.nodeCount ≤ fuelC) :
    flatTreeMapClosEval m fuelC rootC fuelT rootT = some (t.mapEval (evalHClos c)) := by
  induction t generalizing loT hiT rootT fuelT with
  | leaf v =>
    rcases hrepT with ⟨_, _, hs, htag, _, _, hv⟩
    cases fuelT with
    | zero => simp [HTree.nodeCount] at hfuelT
    | succ k =>
      have hchk := (checkSafeAccess_iff m rootT TREE_NODE_BYTES .treeNode).mpr hs.1
      have hcl := flatEvalClos_sound m ridC loC hiC rootC fuelC c v hrepC hfuelC
      simp [flatTreeMapClosEval, hchk, htag, hv, hcl, HTree.mapEval]
  | node v l r ihl ihr =>
    rcases hrepT with ⟨_, lOff, rOff, _, _, _, _, hrepL, hrepR, hs, htag, hdl, hdr, hv⟩
    cases fuelT with
    | zero => simp [HTree.nodeCount] at hfuelT
    | succ k =>
      simp only [HTree.nodeCount] at hfuelT
      have hchk := (checkSafeAccess_iff m rootT TREE_NODE_BYTES .treeNode).mpr hs.1
      have hcl := flatEvalClos_sound m ridC loC hiC rootC fuelC c v hrepC hfuelC
      have hL := ihl _ _ _ k hrepL (by omega)
      have hR := ihr _ _ _ k hrepR (by omega)
      simp [flatTreeMapClosEval, hchk, htag, hv, hcl, hdl, hdr, hL, hR, HTree.mapEval]

-- ============================================================================
-- SECTION 3C: Arbitrary Directed Graphs (`HGraph`: Trees, DAGs, Cycles, Self-Loops)
--             + Byte-Level Schorr–Waite O(1)-Stack Refinement & Bit-Exact Restoration
-- ============================================================================

structure HGraphNode where
  val   : Int
  left  : Option Nat
  right : Option Nat
  deriving Repr, DecidableEq

structure HGraph where
  nodes : List HGraphNode
  deriving Repr, DecidableEq

def HGraph.numNodes (g : HGraph) : Nat := g.nodes.length

def HGraph.nodeAt (g : HGraph) (u : Nat) : HGraphNode :=
  g.nodes.getD u { val := 0, left := none, right := none }

def HGraph.valAt (g : HGraph) (u : Nat) : Int := (g.nodeAt u).val
def HGraph.leftAt (g : HGraph) (u : Nat) : Option Nat := (g.nodeAt u).left
def HGraph.rightAt (g : HGraph) (u : Nat) : Option Nat := (g.nodeAt u).right

def HGraph.wf (g : HGraph) : Prop :=
  g.numNodes ≤ MAX_GRAPH_NODES ∧
  ∀ u, u < g.numNodes →
    FitsI64 (g.valAt u) ∧
    (∀ l, g.leftAt u = some l → l < g.numNodes) ∧
    (∀ r, g.rightAt u = some r → r < g.numNodes)

/-- Graph reachability relation (handles trees, shared DAGs, cycles, self-loops). -/
inductive GReach (g : HGraph) (root : Nat) : Nat → Prop where
  | refl : root < g.numNodes → GReach g root root
  | stepLeft {u v : Nat} : GReach g root u → g.leftAt u = some v → v < g.numNodes → GReach g root v
  | stepRight {u v : Nat} : GReach g root u → g.rightAt u = some v → v < g.numNodes → GReach g root v

theorem gReach_lt {g : HGraph} {root v : Nat} (h : GReach g root v) : v < g.numNodes := by
  cases h with
  | refl hlt => exact hlt
  | stepLeft _ _ hlt => exact hlt
  | stepRight _ _ hlt => exact hlt

/-- Sum of `f (g.valAt u)` over all `u < k` whose boolean indicator `pred u = true`. -/
def sumInd (g : HGraph) (f : Int → Int) (pred : Nat → Bool) : Nat → Int
  | 0 => 0
  | k + 1 => sumInd g f pred k + (if pred k then f (g.valAt k) else 0)

theorem sumInd_congr (g : HGraph) (f : Int → Int) (p1 p2 : Nat → Bool) (k : Nat)
    (h : ∀ u, u < k → p1 u = p2 u) :
    sumInd g f p1 k = sumInd g f p2 k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [sumInd, ih (fun u hu => h u (by omega)), h j (by omega)]

theorem sumInd_false (g : HGraph) (f : Int → Int) (k : Nat) :
    sumInd g f (fun _ => false) k = 0 := by
  induction k with
  | zero => rfl
  | succ j ih => simp [sumInd, ih]

private def fnUpd {α : Type} (fn : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun i => if i = k then v else fn i

private theorem fnUpd_self {α : Type} (fn : Nat → α) (k : Nat) (v : α) :
    fnUpd fn k v k = v := by simp [fnUpd]

private theorem fnUpd_ne {α : Type} (fn : Nat → α) (k i : Nat) (v : α) (hne : i ≠ k) :
    fnUpd fn k v i = fn i := by simp [fnUpd, hne]

theorem sumInd_set_true (g : HGraph) (f : Int → Int) (pred : Nat → Bool) (u n : Nat)
    (hu : u < n) (hfalse : pred u = false) :
    sumInd g f (fnUpd pred u true) n = sumInd g f pred n + f (g.valAt u) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumInd]
    by_cases heq : k = u
    · subst heq
      have hpre : sumInd g f (fnUpd pred k true) k = sumInd g f pred k :=
        sumInd_congr g f _ _ k (fun i hi => fnUpd_ne pred k i true (by omega))
      rw [hpre, fnUpd_self, hfalse]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega
    · have hu_lt : u < k := by omega
      rw [ih hu_lt, fnUpd_ne pred u k true heq]
      omega

-- Abstract O(1)-stack Schorr-Waite over `HGraph` (accumulating `f (g.valAt u)` on first mark)

structure AbsSwState where
  left  : Nat → Option Nat
  right : Nat → Option Nat
  mark  : Nat → Bool
  tag   : Nat → Bool
  curr  : Option Nat
  prev  : Option Nat
  acc   : Int

def absSwInit (g : HGraph) (root : Nat) : AbsSwState :=
  { left  := g.leftAt
    right := g.rightAt
    mark  := fun _ => false
    tag   := fun _ => false
    curr  := if root < g.numNodes then some root else none
    prev  := none
    acc   := 0 }

def absSwDone (st : AbsSwState) : Bool :=
  match st.prev with
  | some _ => false
  | none =>
      match st.curr with
      | none => true
      | some u => st.mark u

def absSwStep (g : HGraph) (f : Int → Int) (st : AbsSwState) : AbsSwState :=
  match st.curr with
  | some u =>
      if !st.mark u then
        -- Branch 1 (Push left): mark u, accumulate f(val u), invert left -> prev
        let next := st.left u
        { left  := fnUpd st.left u st.prev
          right := st.right
          mark  := fnUpd st.mark u true
          tag   := fnUpd st.tag u false
          curr  := next
          prev  := some u
          acc   := st.acc + f (g.valAt u) }
      else
        match st.prev with
        | none => st
        | some p =>
            if !st.tag p then
              -- Branch 2 (Swing left -> right)
              let oldPrev := st.left p
              let nextR := st.right p
              { st with
                left  := fnUpd st.left p st.curr
                right := fnUpd st.right p oldPrev
                tag   := fnUpd st.tag p true
                curr  := nextR
                prev  := some p }
            else
              -- Branch 3 (Pop right)
              let oldPrev := st.right p
              { st with
                right := fnUpd st.right p st.curr
                tag   := fnUpd st.tag p false
                curr  := some p
                prev  := oldPrev }
  | none =>
      match st.prev with
      | none => st
      | some p =>
          if !st.tag p then
            let oldPrev := st.left p
            let nextR := st.right p
            { st with
              left  := fnUpd st.left p st.curr
              right := fnUpd st.right p oldPrev
              tag   := fnUpd st.tag p true
              curr  := nextR
              prev  := some p }
          else
            let oldPrev := st.right p
            { st with
              right := fnUpd st.right p st.curr
              tag   := fnUpd st.tag p false
              curr  := some p
              prev  := oldPrev }

def absSwRun (g : HGraph) (f : Int → Int) : Nat → AbsSwState → AbsSwState
  | 0, st => st
  | k + 1, st => absSwRun g f k (absSwStep g f st)

/-- High-level graph specification: exact single-visit sum over reachable vertices,
    defined via terminating Schorr–Waite and proved equal to `sumInd` over `GReach`! -/
def graphMapReachSum (g : HGraph) (f : Int → Int) (root : Nat) : Int :=
  (absSwRun g f (3 * g.numNodes) (absSwInit g root)).acc

-- Ghost invariant & exact 3N potential measure proving Schorr-Waite correctness

private def swLinksInv (g : HGraph) (st : AbsSwState) : Option Nat → List Nat → Prop
  | _, [] => True
  | child, p :: rest =>
      (if st.tag p = false then
          st.left p = rest.head? ∧ st.right p = g.rightAt p ∧ g.leftAt p = child
        else
          st.left p = g.leftAt p ∧ st.right p = rest.head? ∧ g.rightAt p = child) ∧
      swLinksInv g st (some p) rest

private theorem swLinksInv_frame {g : HGraph} {st st' : AbsSwState} {u : Nat}
    (hL : ∀ x, x ≠ u → st'.left x = st.left x)
    (hR : ∀ x, x ≠ u → st'.right x = st.right x)
    (hT : ∀ x, x ≠ u → st'.tag x = st.tag x)
    (child : Option Nat) (stk : List Nat) (hnot : u ∉ stk)
    (hinv : swLinksInv g st child stk) :
    swLinksInv g st' child stk := by
  induction stk generalizing child with
  | nil => trivial
  | cons p rest ih =>
    have hne : p ≠ u := fun h => hnot (by subst h; exact List.mem_cons_self)
    have hnot' : u ∉ rest := fun h => hnot (List.mem_cons_of_mem p h)
    rcases hinv with ⟨hp, hrest⟩
    refine ⟨?_, ih (some p) hnot' hrest⟩
    rw [hT p hne, hL p hne, hR p hne]
    exact hp

private structure AbsSwInv (g : HGraph) (f : Int → Int) (root : Nat)
    (stk : List Nat) (st : AbsSwState) : Prop where
  nodup       : stk.Nodup
  prev_eq     : st.prev = stk.head?
  stk_marked  : ∀ v ∈ stk, v < g.numNodes ∧ st.mark v = true
  off_restored : ∀ v, v ∉ stk → st.left v = g.leftAt v ∧ st.right v = g.rightAt v ∧ st.tag v = false
  links       : swLinksInv g st st.curr stk
  mark_sound  : ∀ v, st.mark v = true → GReach g root v
  curr_reach  : ∀ u, st.curr = some u → GReach g root u
  root_active : root < g.numNodes → (st.mark root = true ∨ st.curr = some root)
  done_closed : ∀ v, st.mark v = true → v ∉ stk →
                  (∀ c, g.leftAt v = some c → st.mark c = true) ∧
                  (∀ c, g.rightAt v = some c → st.mark c = true)
  left_closed : ∀ v ∈ stk, st.tag v = true → ∀ c, g.leftAt v = some c → st.mark c = true
  acc_eq      : st.acc = sumInd g f st.mark g.numNodes

private def swNodeRem (stk : List Nat) (st : AbsSwState) (v : Nat) : Nat :=
  if !st.mark v then 3
  else if stk.elem v then (if !st.tag v then 2 else 1)
  else 0

private def swPot (stk : List Nat) (st : AbsSwState) : Nat → Nat
  | 0 => 0
  | k + 1 => swPot stk st k + swNodeRem stk st k

private theorem swPot_le_3N (stk : List Nat) (st : AbsSwState) (n : Nat) :
    swPot stk st n ≤ 3 * n := by
  induction n with
  | zero => simp [swPot]
  | succ k ih =>
    have hrem : swNodeRem stk st k ≤ 3 := by
      unfold swNodeRem
      cases st.mark k <;> cases stk.elem k <;> cases st.tag k <;> simp
    simp only [swPot]; omega

private theorem swPot_point_dec (n u : Nat) (stk stk' : List Nat) (st st' : AbsSwState)
    (hu : u < n)
    (hother : ∀ v, v < n → v ≠ u → swNodeRem stk' st' v = swNodeRem stk st v)
    (hdec : swNodeRem stk' st' u + 1 = swNodeRem stk st u) :
    swPot stk' st' n + 1 = swPot stk st n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [swPot]
    by_cases heq : k = u
    · subst heq
      have hpre : ∀ m, m ≤ k → swPot stk' st' m = swPot stk st m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hle
          simp only [swPot, ihj (by omega), hother j (by omega) (by omega)]
      rw [hpre k (Nat.le_refl k)]
      omega
    · have h1 := ih (by omega) (fun v hv hne => hother v (by omega) hne)
      have h2 := hother k (by omega) heq
      omega

private theorem elem_eq_false_of_not_mem {a : Nat} {l : List Nat} (h : a ∉ l) :
    l.elem a = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hne : a ≠ x := fun heq => h (by subst heq; exact List.mem_cons_self)
    have hnot : a ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
    have hbeq : (a == x) = false := by simp [hne]
    simp only [List.elem, hbeq]
    exact ih hnot

private theorem elem_eq_true_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) :
    l.elem a = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    cases List.mem_cons.mp h with
    | inl heq => subst heq; simp [List.elem]
    | inr hm =>
      have hxs := ih hm
      simp only [List.elem]
      cases hax : (a == x)
      · exact hxs
      · rfl

private theorem elem_cons_ne {a x : Nat} {xs : List Nat} (hne : a ≠ x) :
    (x :: xs).elem a = xs.elem a := by
  have hbeq : (a == x) = false := by simp [hne]
  simp [List.elem, hbeq]

private theorem absSwStep_swing_or_pop {g : HGraph} {f : Int → Int} {root : Nat}
    {w : Nat} {rest : List Nat} {st : AbsSwState}
    (hwf : g.wf) (hinv : AbsSwInv g f root (w :: rest) st)
    (hcurr_done : ∀ u, st.curr = some u → st.mark u = true) :
    let st' :=
      if !st.tag w then
        { st with
          left  := fnUpd st.left w st.curr
          right := fnUpd st.right w (st.left w)
          tag   := fnUpd st.tag w true
          curr  := st.right w
          prev  := some w }
      else
        { st with
          right := fnUpd st.right w st.curr
          tag   := fnUpd st.tag w false
          curr  := some w
          prev  := st.right w }
    ∃ stk', AbsSwInv g f root stk' st' ∧
      swPot stk' st' g.numNodes + 1 = swPot (w :: rest) st g.numNodes := by
  have ⟨hw_lt, hw_mk⟩ := hinv.stk_marked w List.mem_cons_self
  have hw_not_rest : w ∉ rest := (List.nodup_cons.mp hinv.nodup).1
  have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hinv.nodup).2
  rcases hinv.links with ⟨hw_link, hrest_links⟩
  cases htw : st.tag w with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    simp only [htw, ↓reduceIte] at hw_link
    rcases hw_link with ⟨hLw, hRw, hgLw⟩
    refine ⟨w :: rest, ?_, ?_⟩
    · refine {
        nodup := hinv.nodup
        prev_eq := rfl
        stk_marked := hinv.stk_marked
        off_restored := ?_
        links := ?_
        mark_sound := hinv.mark_sound
        curr_reach := ?_
        root_active := ?_
        done_closed := hinv.done_closed
        left_closed := ?_
        acc_eq := hinv.acc_eq
      }
      · intro v hv
        have hne : v ≠ w := fun heq => hv (by subst heq; exact List.mem_cons_self)
        have ho := hinv.off_restored v hv
        dsimp only; simp only [fnUpd_ne _ _ _ _ hne]; exact ho
      · refine ⟨?_, ?_⟩
        · dsimp only; simp only [fnUpd_self, ↓reduceIte, Bool.true_eq_false]
          exact ⟨hgLw.symm, hLw, hRw.symm⟩
        · exact swLinksInv_frame (st := st) (st' := { st with left := fnUpd st.left w st.curr, right := fnUpd st.right w (st.left w), tag := fnUpd st.tag w true, curr := st.right w, prev := some w })
            (fun x hne => fnUpd_ne _ _ _ _ hne)
            (fun x hne => fnUpd_ne _ _ _ _ hne) (fun x hne => fnUpd_ne _ _ _ _ hne)
            (some w) rest hw_not_rest hrest_links
      · intro c hc
        dsimp only at hc
        rw [hRw] at hc
        have hw_reach := hinv.mark_sound w hw_mk
        have hc_lt := (hwf.2 w hw_lt).2.2 c hc
        exact GReach.stepRight hw_reach hc hc_lt
      · intro hrt
        rcases hinv.root_active hrt with hmr | hcr
        · exact Or.inl hmr
        · exact Or.inl (hcurr_done root hcr)
      · intro v hv htv c hc
        dsimp only at htv ⊢
        by_cases heq : v = w
        · subst v
          rw [hgLw] at hc
          exact hcurr_done c hc
        · rw [fnUpd_ne _ _ _ _ heq] at htv
          exact hinv.left_closed v hv htv c hc
    · apply swPot_point_dec g.numNodes w (w :: rest) (w :: rest) st _ hw_lt
      · intro v _ hne
        simp only [swNodeRem, fnUpd_ne _ _ _ _ hne]
      · simp [swNodeRem, hw_mk, htw, fnUpd_self]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [htw, Bool.true_eq_false, ↓reduceIte] at hw_link
    rcases hw_link with ⟨hLw, hRw, hgRw⟩
    refine ⟨rest, ?_, ?_⟩
    · refine {
        nodup := hrest_nodup
        prev_eq := hRw
        stk_marked := fun v hv => hinv.stk_marked v (List.mem_cons_of_mem w hv)
        off_restored := ?_
        links := ?_
        mark_sound := hinv.mark_sound
        curr_reach := fun u hu => by injection hu with heq; subst heq; exact hinv.mark_sound w hw_mk
        root_active := fun hrt => match hinv.root_active hrt with
          | Or.inl hmr => Or.inl hmr
          | Or.inr hcr => Or.inl (hcurr_done root hcr)
        done_closed := ?_
        left_closed := ?_
        acc_eq := hinv.acc_eq
      }
      · intro v hv
        dsimp only
        by_cases heq : v = w
        · subst v
          exact ⟨hLw, by rw [fnUpd_self]; exact hgRw.symm, fnUpd_self _ _ _⟩
        · have hv_not : v ∉ w :: rest := fun hm => by
            cases List.mem_cons.mp hm with
            | inl h => exact heq h
            | inr h => exact hv h
          have ho := hinv.off_restored v hv_not
          exact ⟨ho.1, by rw [fnUpd_ne _ _ _ _ heq]; exact ho.2.1, by rw [fnUpd_ne _ _ _ _ heq]; exact ho.2.2⟩
      · exact swLinksInv_frame (st := st) (st' := { st with right := fnUpd st.right w st.curr, tag := fnUpd st.tag w false, curr := some w, prev := st.right w })
          (fun _ _ => rfl) (fun x hne => fnUpd_ne _ _ _ _ hne)
          (fun x hne => fnUpd_ne _ _ _ _ hne) (some w) rest hw_not_rest hrest_links
      · intro v hmv hv
        by_cases heq : v = w
        · subst v
          exact ⟨hinv.left_closed w List.mem_cons_self htw, fun c hc => by rw [hgRw] at hc; exact hcurr_done c hc⟩
        · have hv_not : v ∉ w :: rest := fun hm => by
            cases List.mem_cons.mp hm with
            | inl h => exact heq h
            | inr h => exact hv h
          exact hinv.done_closed v hmv hv_not
      · intro v hv htv c hc
        dsimp only at htv ⊢
        have hne : v ≠ w := fun heq => hw_not_rest (heq ▸ hv)
        rw [fnUpd_ne _ _ _ _ hne] at htv
        exact hinv.left_closed v (List.mem_cons_of_mem w hv) htv c hc
    · apply swPot_point_dec g.numNodes w (w :: rest) rest st _ hw_lt
      · intro v _ hne
        simp only [swNodeRem, elem_cons_ne hne, fnUpd_ne _ _ _ _ hne]
      · have hel1 : (w :: rest).elem w = true := elem_eq_true_of_mem List.mem_cons_self
        have hel2 : rest.elem w = false := elem_eq_false_of_not_mem hw_not_rest
        simp only [swNodeRem, hw_mk, hel1, hel2, htw]
        simp

private theorem absSwStep_preserves_and_dec {g : HGraph} {f : Int → Int} {root : Nat}
    {stk : List Nat} {st : AbsSwState}
    (hwf : g.wf) (hinv : AbsSwInv g f root stk st) (hndone : absSwDone st = false) :
    ∃ stk', AbsSwInv g f root stk' (absSwStep g f st) ∧
      swPot stk' (absSwStep g f st) g.numNodes + 1 = swPot stk st g.numNodes := by
  cases hcurr : st.curr with
  | none =>
    cases stk with
    | nil =>
      have hp := hinv.prev_eq; simp [absSwDone, hcurr, hp] at hndone
    | cons w rest =>
      have hp := hinv.prev_eq
      have h := absSwStep_swing_or_pop hwf hinv (fun _ hu => by rw [hcurr] at hu; cases hu)
      simpa [absSwStep, hcurr, hp] using h
  | some u =>
    have hu_reach := hinv.curr_reach u hcurr
    have hu_lt := gReach_lt hu_reach
    cases hmu : st.mark u with
    | false =>
      have hu_not : u ∉ stk := fun hm => by
        have hmt := (hinv.stk_marked u hm).2; rw [hmu] at hmt; cases hmt
      have ⟨hLu, hRu, _⟩ := hinv.off_restored u hu_not
      refine ⟨u :: stk, ?_, ?_⟩
      · simp only [absSwStep, hcurr, hmu, Bool.not_false, ↓reduceIte]
        refine {
          nodup := List.nodup_cons.mpr ⟨hu_not, hinv.nodup⟩
          prev_eq := rfl
          stk_marked := ?_
          off_restored := ?_
          links := ?_
          mark_sound := ?_
          curr_reach := ?_
          root_active := ?_
          done_closed := ?_
          left_closed := ?_
          acc_eq := ?_
        }
        · intro w hw
          dsimp only
          cases List.mem_cons.mp hw with
          | inl heq => subst w; exact ⟨hu_lt, fnUpd_self _ _ _⟩
          | inr hm =>
            have ⟨hlt, hmk⟩ := hinv.stk_marked w hm
            by_cases heq : w = u
            · subst w; exact ⟨hlt, fnUpd_self _ _ _⟩
            · exact ⟨hlt, by rw [fnUpd_ne _ _ _ _ heq]; exact hmk⟩
        · intro v hv
          dsimp only
          have hne : v ≠ u := fun h => hv (by subst h; exact List.mem_cons_self)
          have hvn : v ∉ stk := fun hm => hv (List.mem_cons_of_mem u hm)
          have ho := hinv.off_restored v hvn
          simp only [fnUpd_ne _ _ _ _ hne]; exact ho
        · refine ⟨?_, ?_⟩
          · dsimp only; simp only [fnUpd_self, ↓reduceIte]; exact ⟨hinv.prev_eq, hRu, hLu.symm⟩
          · exact swLinksInv_frame (st := st) (st' := { left := fnUpd st.left u st.prev, right := st.right, mark := fnUpd st.mark u true, tag := fnUpd st.tag u false, curr := st.left u, prev := some u, acc := st.acc + f (g.valAt u) })
              (fun x hne => fnUpd_ne _ _ _ _ hne) (fun _ _ => rfl)
              (fun x hne => fnUpd_ne _ _ _ _ hne) (some u) stk hu_not (hcurr ▸ hinv.links)
        · intro v hmv
          dsimp only at hmv
          by_cases heq : v = u
          · subst v; exact hu_reach
          · rw [fnUpd_ne _ _ _ _ heq] at hmv; exact hinv.mark_sound v hmv
        · intro c hc
          dsimp only at hc
          rw [hLu] at hc
          exact GReach.stepLeft hu_reach hc ((hwf.2 u hu_lt).2.1 c hc)
        · intro hrt
          dsimp only
          rcases hinv.root_active hrt with hmr | hcr
          · by_cases heq : root = u
            · subst heq; exact Or.inl (fnUpd_self _ _ _)
            · exact Or.inl (by rw [fnUpd_ne _ _ _ _ heq]; exact hmr)
          · rw [hcurr] at hcr; injection hcr with heq; subst heq
            exact Or.inl (fnUpd_self _ _ _)
        · intro v hmv hv
          dsimp only at hmv ⊢
          have hne : v ≠ u := fun h => hv (by subst h; exact List.mem_cons_self)
          have hvn : v ∉ stk := fun hm => hv (List.mem_cons_of_mem u hm)
          rw [fnUpd_ne _ _ _ _ hne] at hmv
          have ⟨h1, h2⟩ := hinv.done_closed v hmv hvn
          constructor
          · intro c hc
            by_cases hcu : c = u
            · subst c; exact fnUpd_self _ _ _
            · rw [fnUpd_ne _ _ _ _ hcu]; exact h1 c hc
          · intro c hc
            by_cases hcu : c = u
            · subst c; exact fnUpd_self _ _ _
            · rw [fnUpd_ne _ _ _ _ hcu]; exact h2 c hc
        · intro v hv htv c hc
          dsimp only at htv ⊢
          by_cases heq : v = u
          · subst v; rw [fnUpd_self] at htv; cases htv
          · rw [fnUpd_ne _ _ _ _ heq] at htv
            have hvin : v ∈ stk := match List.mem_cons.mp hv with | Or.inl h => absurd h heq | Or.inr h => h
            by_cases hcu : c = u
            · subst c; exact fnUpd_self _ _ _
            · rw [fnUpd_ne _ _ _ _ hcu]; exact hinv.left_closed v hvin htv c hc
        · dsimp only; rw [hinv.acc_eq, sumInd_set_true g f st.mark u g.numNodes hu_lt hmu]
      · simp only [absSwStep, hcurr, hmu, Bool.not_false, ↓reduceIte]
        apply swPot_point_dec g.numNodes u stk (u :: stk) st _ hu_lt
        · intro v _ hne
          simp only [swNodeRem, elem_cons_ne hne, fnUpd_ne _ _ _ _ hne]
        · simp [swNodeRem, hmu, fnUpd_self]
    | true =>
      cases stk with
      | nil =>
        have hp := hinv.prev_eq; simp [absSwDone, hcurr, hmu, hp] at hndone
      | cons w rest =>
        have hp := hinv.prev_eq
        have h := absSwStep_swing_or_pop hwf hinv (fun x hx => by rw [hcurr] at hx; injection hx with e; subst e; exact hmu)
        simpa [absSwStep, hcurr, hmu, hp] using h

private theorem absSwStep_done_fixed (g : HGraph) (f : Int → Int) (st : AbsSwState)
    (hd : absSwDone st = true) : absSwStep g f st = st := by
  cases hp : st.prev with
  | some _ => simp [absSwDone, hp] at hd
  | none =>
    cases hc : st.curr with
    | none => simp [absSwStep, hc, hp]
    | some u =>
      simp only [absSwDone, hp, hc] at hd
      simp [absSwStep, hc, hd, hp]

private theorem absSwRun_done_fixed (g : HGraph) (f : Int → Int) (k : Nat) (st : AbsSwState)
    (hd : absSwDone st = true) : absSwRun g f k st = st := by
  induction k with
  | zero => rfl
  | succ j ih => rw [absSwRun, absSwStep_done_fixed g f st hd, ih]

private theorem absSwRun_reaches_done (g : HGraph) (f : Int → Int) (root : Nat)
    (hwf : g.wf) :
    ∀ k stk st, AbsSwInv g f root stk st → swPot stk st g.numNodes ≤ k →
      ∃ stk', AbsSwInv g f root stk' (absSwRun g f k st) ∧
        absSwDone (absSwRun g f k st) = true := by
  intro k
  induction k with
  | zero =>
    intro stk st hinv hpot
    cases hd : absSwDone st with
    | true => exact ⟨stk, hinv, hd⟩
    | false =>
      have ⟨stk', _, hdec⟩ := absSwStep_preserves_and_dec hwf hinv hd
      omega
  | succ j ih =>
    intro stk st hinv hpot
    cases hd : absSwDone st with
    | true =>
      rw [absSwRun_done_fixed g f (j + 1) st hd]
      exact ⟨stk, hinv, hd⟩
    | false =>
      have ⟨stk1, hinv1, hdec⟩ := absSwStep_preserves_and_dec hwf hinv hd
      exact ih stk1 (absSwStep g f st) hinv1 (by omega)

/-- Abstract Schorr–Waite master theorem:
    terminates in `≤ 3 * N` steps, restores 100% of `left`, `right`, and `tag = false`,
    marks `v ↔ GReach g root v`, and accumulates the exact single-visit sum over all
    reachable vertices (trees, shared DAGs, cycles, self-loops). -/
theorem absSchorrWaite_master (g : HGraph) (f : Int → Int) (root : Nat) (hwf : g.wf) :
    let stf := absSwRun g f (3 * g.numNodes) (absSwInit g root)
    absSwDone stf = true ∧
    (∀ v, stf.left v = g.leftAt v ∧ stf.right v = g.rightAt v ∧ stf.tag v = false) ∧
    (∀ v, stf.mark v = true ↔ GReach g root v) ∧
    stf.acc = sumInd g f stf.mark g.numNodes := by
  have hinit : AbsSwInv g f root [] (absSwInit g root) := {
    nodup := List.nodup_nil
    prev_eq := rfl
    stk_marked := fun _ h => by cases h
    off_restored := fun _ _ => ⟨rfl, rfl, rfl⟩
    links := trivial
    mark_sound := fun _ h => by simp [absSwInit] at h
    curr_reach := fun u hu => by
      simp only [absSwInit] at hu
      by_cases hlt : root < g.numNodes
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hu; subst hu; exact GReach.refl hlt
      · simp [hlt] at hu
    root_active := fun hrt => Or.inr (by simp [absSwInit, hrt])
    done_closed := fun _ hm _ => by simp [absSwInit] at hm
    left_closed := fun _ hm _ => by cases hm
    acc_eq := by simp [absSwInit, sumInd_false]
  }
  have ⟨stk', hinv', hd'⟩ := absSwRun_reaches_done g f root hwf (3 * g.numNodes) [] (absSwInit g root)
    hinit (swPot_le_3N [] (absSwInit g root) g.numNodes)
  have hstk_nil : stk' = [] := by
    cases stk' with
    | nil => rfl
    | cons w rest =>
      have hp := hinv'.prev_eq
      simp [absSwDone, hp] at hd'
  subst hstk_nil
  refine ⟨hd', fun v => hinv'.off_restored v (by simp), ?_, hinv'.acc_eq⟩
  intro v
  constructor
  · exact hinv'.mark_sound v
  · intro hreach
    induction hreach with
    | refl hrt =>
      rcases hinv'.root_active hrt with hmr | hcr
      · exact hmr
      · have hp := hinv'.prev_eq
        simp [absSwDone, hp, hcr] at hd'
        exact hd'
    | stepLeft _ hl _ ih =>
      exact (hinv'.done_closed _ ih (by simp)).1 _ hl
    | stepRight _ hr _ ih =>
      exact (hinv'.done_closed _ ih (by simp)).2 _ hr

-- Concrete Byte-Level Graph Layout, Linearization & Schorr-Waite Refinement on `FlatMem`

/-- Encode one 24-byte packed graph node:
    `[0..3] left_rel (i32), [4..7] right_rel (i32), [8..11] flags (u32),
     [12..15] reserved (u32 = 0), [16..23] val (i64)`. -/
def encodeGraphNode (lRel rRel : Int) (flags : Nat) (val : Int) : List Nat :=
  encodeI32LE lRel ++ encodeI32LE rRel ++ encodeU32LE flags ++ encodeU32LE 0 ++ encodeI64LE val

theorem encodeGraphNode_length (lRel rRel : Int) (flags : Nat) (val : Int) :
    (encodeGraphNode lRel rRel flags val).length = GRAPH_NODE_BYTES := rfl

theorem encodeGraphNode_bytes_lt (lRel rRel : Int) (flags : Nat) (val : Int) :
    ∀ b ∈ encodeGraphNode lRel rRel flags val, b < 256 := by
  intro b hb
  unfold encodeGraphNode at hb
  simp only [List.mem_append] at hb
  rcases hb with ((((h | h) | h) | h) | h)
  · exact encodeI32LE_bytes_lt _ b h
  · exact encodeI32LE_bytes_lt _ b h
  · exact encodeU32LE_bytes_lt _ b h
  · exact encodeU32LE_bytes_lt _ b h
  · exact encodeI64LE_bytes_lt _ b h

def swFlagsOf (mark tag : Bool) : Nat :=
  (if mark then 1 else 0) + (if tag then 2 else 0)

/-- Emit `g.nodes[idx .. N-1]` into `FlatMem` starting at `base + idx * 24`. -/
def emitGraphNodesFrom (base : Nat) (g : HGraph) : Nat → Nat → FlatMem → Option FlatMem
  | _, 0, m => some m
  | idx, rem + 1, m =>
      let off := base + idx * GRAPH_NODE_BYTES
      let lOffOpt := (g.leftAt idx).map (fun v => base + v * GRAPH_NODE_BYTES)
      let rOffOpt := (g.rightAt idx).map (fun v => base + v * GRAPH_NODE_BYTES)
      let bs := encodeGraphNode (encodeByteRel off lOffOpt) (encodeByteRel off rOffOpt) 0 (g.valAt idx)
      match flatAllocObj m .graphNode bs with
      | none => none
      | some (m1, _) => emitGraphNodesFrom base g (idx + 1) rem m1

/-- Linearize an arbitrary directed graph `g` into `24 * g.numNodes` contiguous bytes
    in the current top LIFO region frame. -/
def emitGraphFlat (m : FlatMem) (g : HGraph) : Option (FlatMem × Nat) :=
  let base := m.sp
  match emitGraphNodesFrom base g 0 g.numNodes m with
  | none => none
  | some m' => some (m', base)

/-- Representation predicate relating abstract Schorr–Waite graph state `st` to
    concrete bytes in `FlatMem` at `[base, base + 24 * g.numNodes)`. -/
def RepresentsSwGraph (m : FlatMem) (rid base : Nat) (g : HGraph) (st : AbsSwState) : Prop :=
  base % FLAT_ALIGN = 0 ∧
  base + GRAPH_NODE_BYTES * g.numNodes ≤ m.sp ∧
  m.sp ≤ m.cap ∧
  m.cap ≤ MAX_FLAT_CAP ∧
  ∀ u, u < g.numNodes →
    let off := base + u * GRAPH_NODE_BYTES
    SafeTypedInRegion m off GRAPH_NODE_BYTES .graphNode rid ∧
    readI32At m.bytes off = encodeByteRel off ((st.left u).map (fun v => base + v * GRAPH_NODE_BYTES)) ∧
    readI32At m.bytes (off + 4) = encodeByteRel off ((st.right u).map (fun v => base + v * GRAPH_NODE_BYTES)) ∧
    readU32At m.bytes (off + 8) = swFlagsOf (st.mark u) (st.tag u) ∧
    readU32At m.bytes (off + 12) = 0 ∧
    readI64At m.bytes (off + 16) = g.valAt u

theorem representsSwGraph_preserve {m m' : FlatMem} {rid base : Nat} {g : HGraph} {st : AbsSwState}
    (h : RepresentsSwGraph m rid base g st)
    (hsp : base + GRAPH_NODE_BYTES * g.numNodes ≤ m'.sp)
    (hcap : m'.sp ≤ m'.cap) (hmax : m'.cap ≤ MAX_FLAT_CAP)
    (hrid : rid < m'.frames.length)
    (hagree : ∀ p, base ≤ p → p < base + GRAPH_NODE_BYTES * g.numNodes →
      m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) :
    RepresentsSwGraph m' rid base g st := by
  have h24 : GRAPH_NODE_BYTES = 24 := rfl
  rcases h with ⟨hba, _, _, _, hall⟩
  refine ⟨hba, hsp, hcap, hmax, fun u hu => ?_⟩
  rcases hall u hu with ⟨hs, hl, hr, hfl, hres, hv⟩
  have hmul : u * GRAPH_NODE_BYTES + GRAPH_NODE_BYTES ≤ GRAPH_NODE_BYTES * g.numNodes := by
    have : (u + 1) * 24 ≤ g.numNodes * 24 := Nat.mul_le_mul_right 24 (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    have hc : 24 * g.numNodes = g.numNodes * 24 := Nat.mul_comm _ _
    dsimp only [GRAPH_NODE_BYTES]; omega
  refine ⟨safeTypedInRegion_preserve hs (by omega) hcap hrid
    (fun p hp1 hp2 => (hagree p (by omega) (by omega)).2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hl
  · rw [readI32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hr
  · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hfl
  · rw [readU32At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hres
  · rw [readI64At_congr (fun p hp1 hp2 => (hagree p (by omega) (by omega)).1)]; exact hv

private theorem emitGraphNodesFrom_correct (base : Nat) (g : HGraph)
    (f : FrameDesc) (rest : List FrameDesc)
    (hwfG : g.wf) :
    ∀ rem idx m,
      idx + rem = g.numNodes →
      MemWF m →
      m.frames = f :: rest →
      m.sp = base + idx * GRAPH_NODE_BYTES →
      base + GRAPH_NODE_BYTES * g.numNodes ≤ m.cap →
      ∃ m', emitGraphNodesFrom base g idx rem m = some m' ∧
        MemWF m' ∧
        m'.sp = base + GRAPH_NODE_BYTES * g.numNodes ∧
        m'.cap = m.cap ∧
        m'.frames = m.frames ∧
        (∀ p, p < m.sp → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) ∧
        (∀ u, idx ≤ u → u < g.numNodes →
          let off := base + u * GRAPH_NODE_BYTES
          SafeTypedInRegion m' off GRAPH_NODE_BYTES .graphNode f.regionId ∧
          readI32At m'.bytes off = encodeByteRel off ((g.leftAt u).map (fun v => base + v * GRAPH_NODE_BYTES)) ∧
          readI32At m'.bytes (off + 4) = encodeByteRel off ((g.rightAt u).map (fun v => base + v * GRAPH_NODE_BYTES)) ∧
          readU32At m'.bytes (off + 8) = 0 ∧
          readU32At m'.bytes (off + 12) = 0 ∧
          readI64At m'.bytes (off + 16) = g.valAt u) := by
  intro rem
  induction rem with
  | zero =>
    intro idx m hsum hwf hfs hsp hcap
    have heq : idx = g.numNodes := by omega
    subst heq
    have hc : g.numNodes * GRAPH_NODE_BYTES = GRAPH_NODE_BYTES * g.numNodes := Nat.mul_comm _ _
    exact ⟨m, rfl, hwf, by omega, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun u hu1 hu2 => by omega⟩
  | succ k ih =>
    intro idx m hsum hwf hfs hsp hcap
    have hidx_lt : idx < g.numNodes := by omega
    have h24 : GRAPH_NODE_BYTES = 24 := rfl
    have hmul_lt : idx * GRAPH_NODE_BYTES + GRAPH_NODE_BYTES ≤ GRAPH_NODE_BYTES * g.numNodes := by
      have : (idx + 1) * 24 ≤ g.numNodes * 24 := Nat.mul_le_mul_right 24 (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have hc : 24 * g.numNodes = g.numNodes * 24 := Nat.mul_comm _ _
      dsimp only [GRAPH_NODE_BYTES]; omega
    let off := base + idx * GRAPH_NODE_BYTES
    let lOffOpt := (g.leftAt idx).map (fun v => base + v * GRAPH_NODE_BYTES)
    let rOffOpt := (g.rightAt idx).map (fun v => base + v * GRAPH_NODE_BYTES)
    let lRel := encodeByteRel off lOffOpt
    let rRel := encodeByteRel off rOffOpt
    let bs := encodeGraphNode lRel rRel 0 (g.valAt idx)
    have hbs_len : bs.length = GRAPH_NODE_BYTES := rfl
    have ⟨m1, halloc, hwf1, hsp1, hcap1, hfs1, hread1, hsafe1, hpres1⟩ :=
      flatAllocObj_wf m f rest .graphNode bs hwf hfs (by decide)
        (by rw [hbs_len]; omega) (by rw [hbs_len]; unfold FLAT_ALIGN; omega)
        (encodeGraphNode_bytes_lt _ _ _ _) (by rw [hbs_len, hsp]; omega)
    rw [hbs_len, hsp] at hread1 hsafe1
    have hsp1' : m1.sp = base + (idx + 1) * GRAPH_NODE_BYTES := by
      rw [hsp1, hsp, hbs_len, Nat.add_mul, Nat.one_mul]; omega
    have ⟨m2, hemit2, hwf2, hsp2, hcap2, hfs2, hpres2, hnodes2⟩ :=
      ih (idx + 1) m1 (by omega) hwf1 (by rw [hfs1, hfs]) hsp1' (by rw [hcap1]; exact hcap)
    have hmax : m.cap ≤ MAX_FLAT_CAP := hwf.cap_le_max
    have hoff_max : off ≤ MAX_FLAT_CAP := by dsimp only [off]; omega
    have hl_fit : FitsI32 lRel := by
      apply encodeByteRel_fits_i32 off lOffOpt hoff_max
      intro dst hdst
      cases hl : g.leftAt idx with
      | none => simp [lOffOpt, hl] at hdst
      | some v =>
        simp only [lOffOpt, hl, Option.map_some, Option.some.injEq] at hdst
        subst hdst
        have hv_lt := (hwfG.2 idx hidx_lt).2.1 v hl
        have : v * GRAPH_NODE_BYTES ≤ GRAPH_NODE_BYTES * g.numNodes := by
          have := Nat.mul_le_mul_right 24 (Nat.le_of_lt hv_lt)
          have hc := Nat.mul_comm 24 g.numNodes
          dsimp only [GRAPH_NODE_BYTES]; omega
        omega
    have hr_fit : FitsI32 rRel := by
      apply encodeByteRel_fits_i32 off rOffOpt hoff_max
      intro dst hdst
      cases hr : g.rightAt idx with
      | none => simp [rOffOpt, hr] at hdst
      | some v =>
        simp only [rOffOpt, hr, Option.map_some, Option.some.injEq] at hdst
        subst hdst
        have hv_lt := (hwfG.2 idx hidx_lt).2.2 v hr
        have : v * GRAPH_NODE_BYTES ≤ GRAPH_NODE_BYTES * g.numNodes := by
          have := Nat.mul_le_mul_right 24 (Nat.le_of_lt hv_lt)
          have hc := Nat.mul_comm 24 g.numNodes
          dsimp only [GRAPH_NODE_BYTES]; omega
        omega
    have hslices := readBytes_subslice_append5 m1.bytes off
      (encodeI32LE lRel) (encodeI32LE rRel) (encodeU32LE 0) (encodeU32LE 0)
      (encodeI64LE (g.valAt idx)) rfl rfl rfl rfl rfl hread1
    rcases hslices with ⟨hs0, hs1, hs2, hs3, hs4⟩
    have hrid_lt2 : f.regionId < m2.frames.length := by
      have hfw := hwf.frames_wf; rw [hfs] at hfw; rcases hfw with ⟨_, _, hrid, _⟩
      rw [hfs2, hfs1, hfs]; simp; omega
    refine ⟨m2, ?_, hwf2, hsp2, by rw [hcap2, hcap1], by rw [hfs2, hfs1], ?_, ?_⟩
    · simp only [emitGraphNodesFrom]; dsimp only [off, lOffOpt, rOffOpt, lRel, rRel, bs] at halloc; rw [halloc]; exact hemit2
    · intro p hp
      have h2 := hpres2 p (by omega)
      have h1 := hpres1 p hp
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · intro u hu1 hu2
      by_cases heq : u = idx
      · subst heq
        have hagr : ∀ p, off ≤ p → p < off + 24 → m2.bytes p = m1.bytes p ∧ m2.eff p = m1.eff p :=
          fun p _ hp2 => hpres2 p (by dsimp only [off] at hp2; rw [hsp1, hsp, hbs_len]; omega)
        refine ⟨safeTypedInRegion_preserve hsafe1 (by rw [hsp2]; omega) hwf2.sp_le_cap hrid_lt2
            (fun p hp1 hp2 => (hagr p hp1 (by omega)).2), ?_, ?_, ?_, ?_, ?_⟩
        · rw [readI32At_congr (fun p hp1 hp2 => (hagr p hp1 (by omega)).1)]
          unfold readI32At; rw [show off = off + 0 by omega, hs0]; exact decodeI32LE_encodeI32LE lRel hl_fit
        · rw [readI32At_congr (fun p hp1 hp2 => (hagr p (by omega) (by omega)).1)]
          unfold readI32At; rw [hs1]; exact decodeI32LE_encodeI32LE rRel hr_fit
        · rw [readU32At_congr (fun p hp1 hp2 => (hagr p (by omega) (by omega)).1)]
          unfold readU32At; rw [hs2]; exact decodeU32LE_encodeU32LE 0 (by unfold FitsU32; omega)
        · rw [readU32At_congr (fun p hp1 hp2 => (hagr p (by omega) (by omega)).1)]
          unfold readU32At; rw [hs3]; exact decodeU32LE_encodeU32LE 0 (by unfold FitsU32; omega)
        · rw [readI64At_congr (fun p hp1 hp2 => (hagr p (by omega) (by omega)).1)]
          unfold readI64At; rw [hs4]; exact decodeI64LE_encodeI64LE _ (hwfG.2 u hu2).1
      · exact hnodes2 u (by omega) hu2

/-- Master linearization theorem for arbitrary directed graphs `HGraph`. -/
theorem emitGraphFlat_correct (m : FlatMem) (f : FrameDesc) (rest : List FrameDesc)
    (g : HGraph) (root : Nat)
    (hwf : MemWF m) (hfs : m.frames = f :: rest)
    (hwfG : g.wf)
    (hcap : m.sp + GRAPH_NODE_BYTES * g.numNodes ≤ m.cap) :
    ∃ m', emitGraphFlat m g = some (m', m.sp) ∧
      MemWF m' ∧
      m'.sp = m.sp + GRAPH_NODE_BYTES * g.numNodes ∧
      m'.cap = m.cap ∧
      m'.frames = m.frames ∧
      RepresentsSwGraph m' f.regionId m.sp g (absSwInit g root) ∧
      (∀ p, p < m.sp → m'.bytes p = m.bytes p ∧ m'.eff p = m.eff p) := by
  have ⟨m', hemit, hwf', hsp', hcap', hfs', hpres, hnodes⟩ :=
    emitGraphNodesFrom_correct m.sp g f rest hwfG g.numNodes 0 m (by omega) hwf hfs (by omega) hcap
  refine ⟨m', by simp only [emitGraphFlat, hemit], hwf', hsp', hcap', hfs', ?_, hpres⟩
  refine ⟨hwf.sp_aligned, by omega, hwf'.sp_le_cap, hwf'.cap_le_max, fun u hu => ?_⟩
  have hn := hnodes u (Nat.zero_le u) hu
  simpa [absSwInit, swFlagsOf] using hn

-- Pure Byte-Level Schorr-Waite Machine on `FlatMem` (Zero knowledge of `g`!)

structure FlatSwState where
  mem     : FlatMem
  currOff : Option Nat
  prevOff : Option Nat
  acc     : Int

/-- Helper: overwrite 16-byte prefix `[left_rel, right_rel, flags, 0]` of a 24-byte
    graph node in `FlatMem` (keeping `val` untouched!). -/
def writeGraphHdr (m : FlatMem) (off : Nat) (lRel rRel : Int) (flags : Nat) : FlatMem :=
  flatUpdateObjBytes m off (encodeI32LE lRel ++ encodeI32LE rRel ++ encodeU32LE flags ++ encodeU32LE 0)

/-- Single byte-level Schorr–Waite transition directly on `FlatMem`.
    Checks `checkSafeAccess` (alignment, bounds, no-UAF, strict-aliasing `.graphNode`)
    before every read/write and manipulates ONLY signed `int32_t` byte-relative offsets! -/
def flatSwStep (f : Int → Int) (fst : FlatSwState) : Option FlatSwState :=
  let doSwingOrPop (currOpt : Option Nat) : Option FlatSwState :=
    match fst.prevOff with
    | none => some fst
    | some pOff =>
        if checkSafeAccess fst.mem pOff GRAPH_NODE_BYTES .graphNode then
          let pFlags := readU32At fst.mem.bytes (pOff + 8)
          let pMark := pFlags % 2 == 1
          let pTag := (pFlags / 2) % 2 == 1
          let pLRel := readI32At fst.mem.bytes pOff
          let pRRel := readI32At fst.mem.bytes (pOff + 4)
          if !pTag then
            -- Swing: oldPrev = decode(pOff, pLRel), nextR = decode(pOff, pRRel)
            let oldPrev := decodeByteRel pOff pLRel
            let nextR := decodeByteRel pOff pRRel
            let newLRel := encodeByteRel pOff currOpt
            let newRRel := encodeByteRel pOff oldPrev
            let newFlags := swFlagsOf pMark true
            let mem' := writeGraphHdr fst.mem pOff newLRel newRRel newFlags
            some { mem := mem', currOff := nextR, prevOff := some pOff, acc := fst.acc }
          else
            -- Pop: oldPrev = decode(pOff, pRRel)
            let oldPrev := decodeByteRel pOff pRRel
            let newRRel := encodeByteRel pOff currOpt
            let newFlags := swFlagsOf pMark false
            let mem' := writeGraphHdr fst.mem pOff pLRel newRRel newFlags
            some { mem := mem', currOff := some pOff, prevOff := oldPrev, acc := fst.acc }
        else none
  match fst.currOff with
  | none => doSwingOrPop none
  | some uOff =>
      if checkSafeAccess fst.mem uOff GRAPH_NODE_BYTES .graphNode then
        let uFlags := readU32At fst.mem.bytes (uOff + 8)
        let uMark := uFlags % 2 == 1
        if !uMark then
          -- Push: mark u, accumulate f(val u), invert left -> prevOff
          let uLRel := readI32At fst.mem.bytes uOff
          let uRRel := readI32At fst.mem.bytes (uOff + 4)
          let uVal := readI64At fst.mem.bytes (uOff + 16)
          let next := decodeByteRel uOff uLRel
          let newLRel := encodeByteRel uOff fst.prevOff
          let mem' := writeGraphHdr fst.mem uOff newLRel uRRel (swFlagsOf true false)
          some { mem := mem', currOff := next, prevOff := some uOff, acc := fst.acc + f uVal }
        else
          doSwingOrPop (some uOff)
      else none

def flatSwRun (f : Int → Int) : Nat → FlatSwState → Option FlatSwState
  | 0, fst => some fst
  | k + 1, fst =>
      match flatSwStep f fst with
      | none => none
      | some fst' => flatSwRun f k fst'

/-- Clear `mark` and `tag` flags back to `0` on `N` graph nodes starting at `base`. -/
def flatSwClearFlags (base : Nat) : Nat → Nat → FlatMem → Option FlatMem
  | _, 0, m => some m
  | idx, rem + 1, m =>
      let off := base + idx * GRAPH_NODE_BYTES
      if checkSafeAccess m off GRAPH_NODE_BYTES .graphNode then
        let lRel := readI32At m.bytes off
        let rRel := readI32At m.bytes (off + 4)
        let m' := writeGraphHdr m off lRel rRel 0
        flatSwClearFlags base (idx + 1) rem m'
      else none

/-- Complete byte-level graph traversal + mark-reset routine on `FlatMem`. -/
def flatGraphMapReachSum (m : FlatMem) (base numNodes root : Nat) (f : Int → Int) :
    Option (FlatMem × Int) :=
  let initCurr := if root < numNodes then some (base + root * GRAPH_NODE_BYTES) else none
  match flatSwRun f (3 * numNodes) { mem := m, currOff := initCurr, prevOff := none, acc := 0 } with
  | none => none
  | some fst =>
      match flatSwClearFlags base 0 numNodes fst.mem with
      | none => none
      | some mFinal => some (mFinal, fst.acc)

-- Helper lemma for `writeGraphHdr` preserving `MemWF` and updating exactly the 16-byte header

private theorem writeGraphHdr_correct (m : FlatMem) (off : Nat) (lRel rRel : Int) (flags : Nat)
    (hwf : MemWF m) (hl : FitsI32 lRel) (hr : FitsI32 rRel) (hfl : FitsU32 flags) :
    let m' := writeGraphHdr m off lRel rRel flags
    MemWF m' ∧ m'.sp = m.sp ∧ m'.cap = m.cap ∧ m'.frames = m.frames ∧ m'.eff = m.eff ∧
    readI32At m'.bytes off = lRel ∧
    readI32At m'.bytes (off + 4) = rRel ∧
    readU32At m'.bytes (off + 8) = flags ∧
    readU32At m'.bytes (off + 12) = 0 ∧
    (∀ p, p < off ∨ off + 16 ≤ p → m'.bytes p = m.bytes p) := by
  let bs := encodeI32LE lRel ++ encodeI32LE rRel ++ encodeU32LE flags ++ encodeU32LE 0
  have hbs_len : bs.length = 16 := rfl
  have hbs_lt : ∀ b ∈ bs, b < 256 := by
    intro b hb
    simp only [bs, List.mem_append] at hb
    rcases hb with (((h | h) | h) | h)
    · exact encodeI32LE_bytes_lt _ b h
    · exact encodeI32LE_bytes_lt _ b h
    · exact encodeU32LE_bytes_lt _ b h
    · exact encodeU32LE_bytes_lt _ b h
  have hwf' := flatUpdateObjBytes_wf m off bs hwf hbs_lt
  have hread : readBytes (writeBytes m.bytes off bs) off 16 = bs := by
    simpa [hbs_len] using readBytes_writeBytes_same m.bytes off bs
  have h16 : readBytes (writeBytes m.bytes off bs) off 16 =
      readBytes (writeBytes m.bytes off bs) off 4 ++
      readBytes (writeBytes m.bytes off bs) (off + 4) 4 ++
      readBytes (writeBytes m.bytes off bs) (off + 8) 4 ++
      readBytes (writeBytes m.bytes off bs) (off + 12) 4 := by
    rw [show (16 : Nat) = 12 + 4 by rfl, readBytes_append,
        show (12 : Nat) = 8 + 4 by rfl, readBytes_append,
        show (8 : Nat) = 4 + 4 by rfl, readBytes_append]
  rw [h16] at hread
  have l0 : (readBytes (writeBytes m.bytes off bs) off 4).length = (encodeI32LE lRel).length := by rw [readBytes_length]; rfl
  have l1 : (readBytes (writeBytes m.bytes off bs) (off + 4) 4).length = (encodeI32LE rRel).length := by rw [readBytes_length]; rfl
  have l2 : (readBytes (writeBytes m.bytes off bs) (off + 8) 4).length = (encodeU32LE flags).length := by rw [readBytes_length]; rfl
  have ⟨h012, hs3⟩ := List.append_inj hread (by simp [l0, l1, l2])
  have ⟨h01, hs2⟩ := List.append_inj h012 (by simp [l0, l1])
  have ⟨hs0, hs1⟩ := List.append_inj h01 l0
  refine ⟨hwf', rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold writeGraphHdr flatUpdateObjBytes readI32At; dsimp only; rw [hs0]; exact decodeI32LE_encodeI32LE lRel hl
  · unfold writeGraphHdr flatUpdateObjBytes readI32At; dsimp only; rw [hs1]; exact decodeI32LE_encodeI32LE rRel hr
  · unfold writeGraphHdr flatUpdateObjBytes readU32At; dsimp only; rw [hs2]; exact decodeU32LE_encodeU32LE flags hfl
  · unfold writeGraphHdr flatUpdateObjBytes readU32At; dsimp only; rw [hs3]; exact decodeU32LE_encodeU32LE 0 (by unfold FitsU32; omega)
  · intro p hout
    exact writeBytes_outside m.bytes off bs p (by rw [hbs_len]; exact hout)

private theorem nodeOff_lt_cap {base u N sp cap : Nat}
    (hu : u < N) (hsp : base + GRAPH_NODE_BYTES * N ≤ sp) (hcap : sp ≤ cap) (hmax : cap ≤ MAX_FLAT_CAP) :
    base + u * GRAPH_NODE_BYTES + GRAPH_NODE_BYTES ≤ sp ∧ base + u * GRAPH_NODE_BYTES ≤ MAX_FLAT_CAP := by
  dsimp only [GRAPH_NODE_BYTES] at hsp ⊢
  have h1 : (u + 1) * 24 ≤ N * 24 := Nat.mul_le_mul_right 24 (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hc : 24 * N = N * 24 := Nat.mul_comm _ _
  omega

theorem safeTypedInRegion_rid_lt {m : FlatMem} {off sz : Nat} {tag : EffTag} {rid : Nat}
    (hs : SafeTypedInRegion m off sz tag rid) : rid < m.frames.length := by
  have hpos := hs.1.2.2.2.1
  have h1 := hs.1.2.2.2.2.2.2 off (Nat.le_refl _) (by omega)
  have h2 := hs.2 off (Nat.le_refl _) (by omega)
  omega

/-- **CompCert Byte-Level Refinement Theorem for Schorr–Waite:**
    Every single step of the pure byte-array Schorr–Waite machine `flatSwStep`
    passes all `checkSafeAccess` checks (8-byte alignment, bounds, no-UAF,
    strict-aliasing `.graphNode`), preserves `MemWF`, preserves every byte outside
    `[base, base + 24 * N)`, preserves all `eff` metadata, and simulates `absSwStep`! -/
theorem flatSwStep_refines_absSwStep (g : HGraph) (f : Int → Int) (rid base : Nat)
    (st : AbsSwState) (fst : FlatSwState)
    (hwf : MemWF fst.mem)
    (hrep : RepresentsSwGraph fst.mem rid base g st)
    (hcurr_bnd : ∀ u, st.curr = some u → u < g.numNodes)
    (hprev_bnd : ∀ p, st.prev = some p → p < g.numNodes)
    (hlinks_bnd : ∀ u, u < g.numNodes →
      (∀ l, st.left u = some l → l < g.numNodes) ∧ (∀ r, st.right u = some r → r < g.numNodes))
    (hcurr_eq : fst.currOff = st.curr.map (fun u => base + u * GRAPH_NODE_BYTES))
    (hprev_eq : fst.prevOff = st.prev.map (fun p => base + p * GRAPH_NODE_BYTES))
    (hacc_eq : fst.acc = st.acc) :
    ∃ fst', flatSwStep f fst = some fst' ∧
      MemWF fst'.mem ∧
      fst'.mem.sp = fst.mem.sp ∧
      fst'.mem.cap = fst.mem.cap ∧
      fst'.mem.frames = fst.mem.frames ∧
      fst'.mem.eff = fst.mem.eff ∧
      (∀ p, p < base ∨ base + GRAPH_NODE_BYTES * g.numNodes ≤ p →
        fst'.mem.bytes p = fst.mem.bytes p) ∧
      RepresentsSwGraph fst'.mem rid base g (absSwStep g f st) ∧
      fst'.currOff = (absSwStep g f st).curr.map (fun u => base + u * GRAPH_NODE_BYTES) ∧
      fst'.prevOff = (absSwStep g f st).prev.map (fun p => base + p * GRAPH_NODE_BYTES) ∧
      fst'.acc = (absSwStep g f st).acc := by
  dsimp only [GRAPH_NODE_BYTES] at hrep hcurr_eq hprev_eq ⊢
  rcases hrep with ⟨hba, hsp, hcap, hmax, hall⟩
  -- Helper: swing-or-pop case (shared between curr = none and curr = some u marked)
  have hSwingOrPop : ∀ (hcase : st.curr = none ∨ ∃ u, st.curr = some u ∧ st.mark u = true),
      ∃ fst', (match fst.prevOff with
        | none => some fst
        | some pOff =>
            if checkSafeAccess fst.mem pOff GRAPH_NODE_BYTES .graphNode then
              let pFlags := readU32At fst.mem.bytes (pOff + 8)
              let pMark := pFlags % 2 == 1
              let pTag := (pFlags / 2) % 2 == 1
              let pLRel := readI32At fst.mem.bytes pOff
              let pRRel := readI32At fst.mem.bytes (pOff + 4)
              if !pTag then
                let oldPrev := decodeByteRel pOff pLRel
                let nextR := decodeByteRel pOff pRRel
                let newLRel := encodeByteRel pOff fst.currOff
                let newRRel := encodeByteRel pOff oldPrev
                let newFlags := swFlagsOf pMark true
                let mem' := writeGraphHdr fst.mem pOff newLRel newRRel newFlags
                some { mem := mem', currOff := nextR, prevOff := some pOff, acc := fst.acc }
              else
                let oldPrev := decodeByteRel pOff pRRel
                let newRRel := encodeByteRel pOff fst.currOff
                let newFlags := swFlagsOf pMark false
                let mem' := writeGraphHdr fst.mem pOff pLRel newRRel newFlags
                some { mem := mem', currOff := some pOff, prevOff := oldPrev, acc := fst.acc }
            else none) = some fst' ∧
        MemWF fst'.mem ∧ fst'.mem.sp = fst.mem.sp ∧ fst'.mem.cap = fst.mem.cap ∧
        fst'.mem.frames = fst.mem.frames ∧ fst'.mem.eff = fst.mem.eff ∧
        (∀ p, p < base ∨ base + GRAPH_NODE_BYTES * g.numNodes ≤ p →
          fst'.mem.bytes p = fst.mem.bytes p) ∧
        RepresentsSwGraph fst'.mem rid base g (absSwStep g f st) ∧
        fst'.currOff = (absSwStep g f st).curr.map (fun u => base + u * GRAPH_NODE_BYTES) ∧
        fst'.prevOff = (absSwStep g f st).prev.map (fun p => base + p * GRAPH_NODE_BYTES) ∧
        fst'.acc = (absSwStep g f st).acc := by
    intro hcase
    cases hp : st.prev with
    | none =>
      have hpOff : fst.prevOff = none := by rw [hprev_eq, hp]; rfl
      have habs : absSwStep g f st = st := by
        rcases hcase with hnone | ⟨u, hcu, hmu⟩
        · simp [absSwStep, hnone, hp]
        · simp [absSwStep, hcu, hmu, hp]
      refine ⟨fst, by simp [hpOff], hwf, rfl, rfl, rfl, rfl, fun _ _ => rfl,
        by rw [habs]; exact ⟨hba, hsp, hcap, hmax, hall⟩,
        by rw [habs]; exact hcurr_eq, by rw [habs]; exact hprev_eq, by rw [habs]; exact hacc_eq⟩
    | some p =>
      have hp_lt := hprev_bnd p hp
      have hpOff : fst.prevOff = some (base + p * 24) := by rw [hprev_eq, hp]; rfl
      have ⟨hs_p, hLp, hRp, hFlp, _, _⟩ := hall p hp_lt
      have hchk_p := (checkSafeAccess_iff fst.mem (base + p * 24) 24 .graphNode).mpr hs_p.1
      have hp_bnd := nodeOff_lt_cap hp_lt hsp hcap hmax
      have hpL_dec : decodeByteRel (base + p * 24) (readI32At fst.mem.bytes (base + p * 24)) =
          (st.left p).map (fun v => base + v * 24) := by
        rw [hLp]; apply decodeByteRel_encodeByteRel _ _ hp_bnd.2
        intro dst hd; cases hl : st.left p with
        | none => simp [hl] at hd
        | some v => simp only [hl, Option.map_some, Option.some.injEq] at hd; subst hd
                    exact (nodeOff_lt_cap ((hlinks_bnd p hp_lt).1 v hl) hsp hcap hmax).2
      have hpR_dec : decodeByteRel (base + p * 24) (readI32At fst.mem.bytes (base + p * 24 + 4)) =
          (st.right p).map (fun v => base + v * 24) := by
        rw [hRp]; apply decodeByteRel_encodeByteRel _ _ hp_bnd.2
        intro dst hd; cases hr : st.right p with
        | none => simp [hr] at hd
        | some v => simp only [hr, Option.map_some, Option.some.injEq] at hd; subst hd
                    exact (nodeOff_lt_cap ((hlinks_bnd p hp_lt).2 v hr) hsp hcap hmax).2
      have hcurr_fit : FitsI32 (encodeByteRel (base + p * 24) fst.currOff) := by
        apply encodeByteRel_fits_i32 _ _ hp_bnd.2
        intro dst hd; rw [hcurr_eq] at hd
        cases hc : st.curr with
        | none => simp [hc] at hd
        | some v => simp only [hc, Option.map_some, Option.some.injEq] at hd; subst hd
                    exact (nodeOff_lt_cap (hcurr_bnd v hc) hsp hcap hmax).2
      have hmark_dec : (swFlagsOf (st.mark p) (st.tag p) % 2 == 1) = st.mark p := by
        cases st.mark p <;> cases st.tag p <;> rfl
      have htag_dec : ((swFlagsOf (st.mark p) (st.tag p) / 2) % 2 == 1) = st.tag p := by
        cases st.mark p <;> cases st.tag p <;> rfl
      cases htp : st.tag p with
      | false =>
        have habs : absSwStep g f st =
            { st with left := fnUpd st.left p st.curr, right := fnUpd st.right p (st.left p),
                      tag := fnUpd st.tag p true, curr := st.right p, prev := some p } := by
          rcases hcase with hnone | ⟨u, hcu, hmu⟩
          · simp [absSwStep, hnone, hp, htp]
          · simp [absSwStep, hcu, hmu, hp, htp]
        have hRnew_fit : FitsI32 (encodeByteRel (base + p * 24) ((st.left p).map (fun v => base + v * 24))) := by
          apply encodeByteRel_fits_i32 _ _ hp_bnd.2
          intro dst hd; cases hl : st.left p with
          | none => simp [hl] at hd
          | some v => simp only [hl, Option.map_some, Option.some.injEq] at hd; subst hd
                      exact (nodeOff_lt_cap ((hlinks_bnd p hp_lt).1 v hl) hsp hcap hmax).2
        have hfl_fit : FitsU32 (swFlagsOf (st.mark p) true) := by
          cases st.mark p <;> simp [FitsU32, swFlagsOf]
        have hwr := writeGraphHdr_correct fst.mem (base + p * 24)
          (encodeByteRel (base + p * 24) fst.currOff)
          (encodeByteRel (base + p * 24) ((st.left p).map (fun v => base + v * 24)))
          (swFlagsOf (st.mark p) true) hwf hcurr_fit hRnew_fit hfl_fit
        rcases hwr with ⟨hwf', hsp', hcap', hfs', heff', hrl, hrr, hrfl, hrres, hout⟩
        have hp_in_rng : base + p * 24 + 16 ≤ base + GRAPH_NODE_BYTES * g.numNodes := by
          have h1 : (p + 1) * 24 ≤ g.numNodes * 24 := Nat.mul_le_mul_right 24 (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hc : 24 * g.numNodes = g.numNodes * 24 := Nat.mul_comm _ _
          have hgn : GRAPH_NODE_BYTES * g.numNodes = 24 * g.numNodes := rfl
          omega
        refine ⟨{ mem := writeGraphHdr fst.mem (base + p * 24)
                    (encodeByteRel (base + p * 24) fst.currOff)
                    (encodeByteRel (base + p * 24) ((st.left p).map (fun v => base + v * 24)))
                    (swFlagsOf (st.mark p) true),
                  currOff := (st.right p).map (fun v => base + v * 24),
                  prevOff := some (base + p * 24), acc := fst.acc }, ?_, hwf', hsp', hcap', hfs', heff',
          fun q hq => hout q (by omega), ?_, ?_, ?_, by rw [habs]; exact hacc_eq⟩
        · dsimp only
          simp only [hpOff, hchk_p, ↓reduceIte, hFlp, hpL_dec, hpR_dec]
          rw [hmark_dec, htag_dec, htp]
          simp
        · rw [habs]
          refine ⟨hba, by dsimp only; rw [hsp']; exact hsp, by dsimp only; rw [hsp', hcap']; exact hcap,
            by dsimp only; rw [hcap']; exact hmax, fun v hv => ?_⟩
          have ⟨hsv, hLv, hRv, hFlv, hResv, hVv⟩ := hall v hv
          have hv_bnd := nodeOff_lt_cap hv hsp hcap hmax
          have hrid_lt : rid < fst.mem.frames.length := safeTypedInRegion_rid_lt hsv
          have hsv' : SafeTypedInRegion (writeGraphHdr fst.mem (base + p * 24)
              (encodeByteRel (base + p * 24) fst.currOff)
              (encodeByteRel (base + p * 24) ((st.left p).map (fun v => base + v * 24)))
              (swFlagsOf (st.mark p) true)) (base + v * 24) 24 .graphNode rid :=
            safeTypedInRegion_preserve hsv (by rw [hsp']; exact hv_bnd.1) (by rw [hsp', hcap']; exact hcap)
              (by rw [hfs']; exact hrid_lt) (fun q _ _ => by rw [heff'])
          by_cases hvp : v = p
          · subst hvp
            refine ⟨hsv', by dsimp only; rw [fnUpd_self, hrl, hcurr_eq],
              by dsimp only; rw [fnUpd_self, hrr],
              by dsimp only; rw [fnUpd_self, hrfl], hrres, ?_⟩
            rw [readI64At_congr (fun q hq1 hq2 => hout q (Or.inr (by omega)))]; exact hVv
          · have hdisj : ∀ q, base + v * 24 ≤ q → q < base + v * 24 + 24 →
                q < base + p * 24 ∨ base + p * 24 + 16 ≤ q := by
              intro q hq1 hq2
              by_cases hlt : v < p
              · left; have := Nat.mul_le_mul_right 24 (show v + 1 ≤ p by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
              · right; have := Nat.mul_le_mul_right 24 (show p + 1 ≤ v by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            refine ⟨hsv',
              by dsimp only [GRAPH_NODE_BYTES]; rw [fnUpd_ne _ _ _ _ hvp, readI32At_congr (fun q hq1 hq2 => hout q (hdisj q hq1 (by omega)))]; exact hLv,
              by dsimp only [GRAPH_NODE_BYTES]; rw [fnUpd_ne _ _ _ _ hvp, readI32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hRv,
              by dsimp only [GRAPH_NODE_BYTES]; rw [fnUpd_ne _ _ _ _ hvp, readU32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hFlv,
              by dsimp only [GRAPH_NODE_BYTES]; rw [readU32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hResv,
              by dsimp only [GRAPH_NODE_BYTES]; rw [readI64At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hVv⟩
        · simp [habs]
        · simp [habs]
      | true =>
        have habs : absSwStep g f st =
            { st with right := fnUpd st.right p st.curr, tag := fnUpd st.tag p false,
                      curr := some p, prev := st.right p } := by
          rcases hcase with hnone | ⟨u, hcu, hmu⟩
          · simp [absSwStep, hnone, hp, htp]
          · simp [absSwStep, hcu, hmu, hp, htp]
        have hLp_fit : FitsI32 (readI32At fst.mem.bytes (base + p * 24)) := by
          rw [hLp]; apply encodeByteRel_fits_i32 _ _ hp_bnd.2
          intro dst hd; cases hl : st.left p with
          | none => simp [hl] at hd
          | some v => simp only [hl, Option.map_some, Option.some.injEq] at hd; subst hd
                      exact (nodeOff_lt_cap ((hlinks_bnd p hp_lt).1 v hl) hsp hcap hmax).2
        have hfl_fit : FitsU32 (swFlagsOf (st.mark p) false) := by
          cases st.mark p <;> simp [FitsU32, swFlagsOf]
        have hwr := writeGraphHdr_correct fst.mem (base + p * 24)
          (readI32At fst.mem.bytes (base + p * 24))
          (encodeByteRel (base + p * 24) fst.currOff)
          (swFlagsOf (st.mark p) false) hwf hLp_fit hcurr_fit hfl_fit
        rcases hwr with ⟨hwf', hsp', hcap', hfs', heff', hrl, hrr, hrfl, hrres, hout⟩
        have hp_in_rng : base + p * 24 + 16 ≤ base + GRAPH_NODE_BYTES * g.numNodes := by
          have h1 : (p + 1) * 24 ≤ g.numNodes * 24 := Nat.mul_le_mul_right 24 (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hc : 24 * g.numNodes = g.numNodes * 24 := Nat.mul_comm _ _
          have hgn : GRAPH_NODE_BYTES * g.numNodes = 24 * g.numNodes := rfl
          omega
        refine ⟨{ mem := writeGraphHdr fst.mem (base + p * 24)
                    (readI32At fst.mem.bytes (base + p * 24))
                    (encodeByteRel (base + p * 24) fst.currOff)
                    (swFlagsOf (st.mark p) false),
                  currOff := some (base + p * 24),
                  prevOff := (st.right p).map (fun v => base + v * 24), acc := fst.acc },
          ?_, hwf', hsp', hcap', hfs', heff',
          fun q hq => hout q (by omega), ?_, ?_, ?_, by rw [habs]; exact hacc_eq⟩
        · dsimp only
          simp only [hpOff, hchk_p, ↓reduceIte, hFlp, hpR_dec]
          rw [hmark_dec, htag_dec, htp]
          simp
        · rw [habs]
          refine ⟨hba, by dsimp only; rw [hsp']; exact hsp, by dsimp only; rw [hsp', hcap']; exact hcap,
            by dsimp only; rw [hcap']; exact hmax, fun v hv => ?_⟩
          have ⟨hsv, hLv, hRv, hFlv, hResv, hVv⟩ := hall v hv
          have hv_bnd := nodeOff_lt_cap hv hsp hcap hmax
          have hrid_lt : rid < fst.mem.frames.length := safeTypedInRegion_rid_lt hsv
          have hsv' : SafeTypedInRegion (writeGraphHdr fst.mem (base + p * 24)
              (readI32At fst.mem.bytes (base + p * 24))
              (encodeByteRel (base + p * 24) fst.currOff)
              (swFlagsOf (st.mark p) false)) (base + v * 24) 24 .graphNode rid :=
            safeTypedInRegion_preserve hsv (by rw [hsp']; exact hv_bnd.1) (by rw [hsp', hcap']; exact hcap)
              (by rw [hfs']; exact hrid_lt) (fun q _ _ => by rw [heff'])
          by_cases hvp : v = p
          · subst hvp
            refine ⟨hsv', by dsimp only; rw [hrl]; exact hLp,
              by dsimp only; rw [fnUpd_self, hrr, hcurr_eq],
              by dsimp only; rw [fnUpd_self, hrfl], hrres, ?_⟩
            rw [readI64At_congr (fun q hq1 hq2 => hout q (Or.inr (by omega)))]; exact hVv
          · have hdisj : ∀ q, base + v * 24 ≤ q → q < base + v * 24 + 24 →
                q < base + p * 24 ∨ base + p * 24 + 16 ≤ q := by
              intro q hq1 hq2
              by_cases hlt : v < p
              · left; have := Nat.mul_le_mul_right 24 (show v + 1 ≤ p by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
              · right; have := Nat.mul_le_mul_right 24 (show p + 1 ≤ v by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            refine ⟨hsv',
              by dsimp only [GRAPH_NODE_BYTES]; rw [readI32At_congr (fun q hq1 hq2 => hout q (hdisj q hq1 (by omega)))]; exact hLv,
              by dsimp only [GRAPH_NODE_BYTES]; rw [fnUpd_ne _ _ _ _ hvp, readI32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hRv,
              by dsimp only [GRAPH_NODE_BYTES]; rw [fnUpd_ne _ _ _ _ hvp, readU32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hFlv,
              by dsimp only [GRAPH_NODE_BYTES]; rw [readU32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hResv,
              by dsimp only [GRAPH_NODE_BYTES]; rw [readI64At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hVv⟩
        · simp [habs]
        · simp [habs]
  -- Now dispatch on `st.curr`
  cases hc : st.curr with
  | none =>
    have hcOff : fst.currOff = none := by rw [hcurr_eq, hc]; rfl
    simpa [flatSwStep, hcOff] using hSwingOrPop (Or.inl hc)
  | some u =>
    have hu_lt := hcurr_bnd u hc
    have hcOff : fst.currOff = some (base + u * 24) := by rw [hcurr_eq, hc]; rfl
    have ⟨hs_u, hLu, hRu, hFlu, _, hVu⟩ := hall u hu_lt
    have hchk_u := (checkSafeAccess_iff fst.mem (base + u * 24) 24 .graphNode).mpr hs_u.1
    have hmark_u : (swFlagsOf (st.mark u) (st.tag u) % 2 == 1) = st.mark u := by
      cases st.mark u <;> cases st.tag u <;> rfl
    cases hmu : st.mark u with
    | true =>
      have h := hSwingOrPop (Or.inr ⟨u, hc, hmu⟩)
      have hflagTrue : (readU32At fst.mem.bytes (base + u * 24 + 8) % 2 == 1) = true := by
        rw [hFlu, hmark_u, hmu]
      have hstepEq : flatSwStep f fst =
          (match fst.prevOff with
          | none => some fst
          | some pOff =>
              if checkSafeAccess fst.mem pOff GRAPH_NODE_BYTES .graphNode then
                let pFlags := readU32At fst.mem.bytes (pOff + 8)
                let pMark := pFlags % 2 == 1
                let pTag := (pFlags / 2) % 2 == 1
                let pLRel := readI32At fst.mem.bytes pOff
                let pRRel := readI32At fst.mem.bytes (pOff + 4)
                if !pTag then
                  let oldPrev := decodeByteRel pOff pLRel
                  let nextR := decodeByteRel pOff pRRel
                  let newLRel := encodeByteRel pOff fst.currOff
                  let newRRel := encodeByteRel pOff oldPrev
                  let newFlags := swFlagsOf pMark true
                  let mem' := writeGraphHdr fst.mem pOff newLRel newRRel newFlags
                  some { mem := mem', currOff := nextR, prevOff := some pOff, acc := fst.acc }
                else
                  let oldPrev := decodeByteRel pOff pRRel
                  let newRRel := encodeByteRel pOff fst.currOff
                  let newFlags := swFlagsOf pMark false
                  let mem' := writeGraphHdr fst.mem pOff pLRel newRRel newFlags
                  some { mem := mem', currOff := some pOff, prevOff := oldPrev, acc := fst.acc }
              else none) := by
        unfold flatSwStep
        rw [hcOff]
        dsimp only
        rw [ite_eq_left_iff.mpr (fun hn => absurd hchk_u hn)]
        rw [hflagTrue]
        rfl
      rw [hstepEq]
      exact h
    | false =>
      have hu_bnd := nodeOff_lt_cap hu_lt hsp hcap hmax
      have huL_dec : decodeByteRel (base + u * 24) (readI32At fst.mem.bytes (base + u * 24)) =
          (st.left u).map (fun v => base + v * 24) := by
        rw [hLu]; apply decodeByteRel_encodeByteRel _ _ hu_bnd.2
        intro dst hd; cases hl : st.left u with
        | none => simp [hl] at hd
        | some v => simp only [hl, Option.map_some, Option.some.injEq] at hd; subst hd
                    exact (nodeOff_lt_cap ((hlinks_bnd u hu_lt).1 v hl) hsp hcap hmax).2
      have hprev_fit : FitsI32 (encodeByteRel (base + u * 24) fst.prevOff) := by
        apply encodeByteRel_fits_i32 _ _ hu_bnd.2
        intro dst hd; rw [hprev_eq] at hd
        cases hp : st.prev with
        | none => simp [hp] at hd
        | some v => simp only [hp, Option.map_some, Option.some.injEq] at hd; subst hd
                    exact (nodeOff_lt_cap (hprev_bnd v hp) hsp hcap hmax).2
      have hRu_fit : FitsI32 (readI32At fst.mem.bytes (base + u * 24 + 4)) := by
        rw [hRu]; apply encodeByteRel_fits_i32 _ _ hu_bnd.2
        intro dst hd; cases hr : st.right u with
        | none => simp [hr] at hd
        | some v => simp only [hr, Option.map_some, Option.some.injEq] at hd; subst hd
                    exact (nodeOff_lt_cap ((hlinks_bnd u hu_lt).2 v hr) hsp hcap hmax).2
      have hwr := writeGraphHdr_correct fst.mem (base + u * 24)
        (encodeByteRel (base + u * 24) fst.prevOff)
        (readI32At fst.mem.bytes (base + u * 24 + 4))
        (swFlagsOf true false) hwf hprev_fit hRu_fit (by simp [FitsU32, swFlagsOf])
      rcases hwr with ⟨hwf', hsp', hcap', hfs', heff', hrl, hrr, hrfl, hrres, hout⟩
      have habs : absSwStep g f st =
          { left := fnUpd st.left u st.prev, right := st.right,
            mark := fnUpd st.mark u true, tag := fnUpd st.tag u false,
            curr := st.left u, prev := some u, acc := st.acc + f (g.valAt u) } := by
        simp [absSwStep, hc, hmu]
      have hu_in_rng : base + u * 24 + 16 ≤ base + GRAPH_NODE_BYTES * g.numNodes := by
        have h1 : (u + 1) * 24 ≤ g.numNodes * 24 := Nat.mul_le_mul_right 24 (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hc : 24 * g.numNodes = g.numNodes * 24 := Nat.mul_comm _ _
        have hgn : GRAPH_NODE_BYTES * g.numNodes = 24 * g.numNodes := rfl
        omega
      refine ⟨{ mem := writeGraphHdr fst.mem (base + u * 24)
                  (encodeByteRel (base + u * 24) fst.prevOff)
                  (readI32At fst.mem.bytes (base + u * 24 + 4)) (swFlagsOf true false),
                currOff := (st.left u).map (fun v => base + v * 24),
                prevOff := some (base + u * 24), acc := fst.acc + f (g.valAt u) },
        ?_, hwf', hsp', hcap', hfs', heff',
        fun q hq => hout q (by omega), ?_, ?_, ?_, by rw [habs, hacc_eq]⟩
      · simp only [flatSwStep, hcOff, hchk_u, ↓reduceIte, hFlu, huL_dec, hVu]
        rw [hmark_u, hmu]
        simp
      · rw [habs]
        refine ⟨hba, by dsimp only; rw [hsp']; exact hsp, by dsimp only; rw [hsp', hcap']; exact hcap,
          by dsimp only; rw [hcap']; exact hmax, fun v hv => ?_⟩
        have ⟨hsv, hLv, hRv, hFlv, hResv, hVv⟩ := hall v hv
        have hv_bnd := nodeOff_lt_cap hv hsp hcap hmax
        have hrid_lt : rid < fst.mem.frames.length := safeTypedInRegion_rid_lt hsv
        have hsv' : SafeTypedInRegion (writeGraphHdr fst.mem (base + u * 24)
            (encodeByteRel (base + u * 24) fst.prevOff)
            (readI32At fst.mem.bytes (base + u * 24 + 4)) (swFlagsOf true false))
            (base + v * 24) 24 .graphNode rid :=
          safeTypedInRegion_preserve hsv (by rw [hsp']; exact hv_bnd.1) (by rw [hsp', hcap']; exact hcap)
            (by rw [hfs']; exact hrid_lt) (fun q _ _ => by rw [heff'])
        by_cases hvu : v = u
        · subst hvu
          refine ⟨hsv', by dsimp only; rw [fnUpd_self, hrl, hprev_eq],
            by dsimp only; rw [hrr]; exact hRu,
            by dsimp only; rw [fnUpd_self, fnUpd_self, hrfl], hrres, ?_⟩
          rw [readI64At_congr (fun q hq1 hq2 => hout q (Or.inr (by omega)))]; exact hVv
        · have hdisj : ∀ q, base + v * 24 ≤ q → q < base + v * 24 + 24 →
              q < base + u * 24 ∨ base + u * 24 + 16 ≤ q := by
            intro q hq1 hq2
            by_cases hlt : v < u
            · left; have := Nat.mul_le_mul_right 24 (show v + 1 ≤ u by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            · right; have := Nat.mul_le_mul_right 24 (show u + 1 ≤ v by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
          refine ⟨hsv',
            by dsimp only [GRAPH_NODE_BYTES]; rw [fnUpd_ne _ _ _ _ hvu, readI32At_congr (fun q hq1 hq2 => hout q (hdisj q hq1 (by omega)))]; exact hLv,
            by dsimp only [GRAPH_NODE_BYTES]; rw [readI32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hRv,
            by dsimp only [GRAPH_NODE_BYTES]; rw [fnUpd_ne _ _ _ _ hvu, fnUpd_ne _ _ _ _ hvu, readU32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hFlv,
            by dsimp only [GRAPH_NODE_BYTES]; rw [readU32At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hResv,
            by dsimp only [GRAPH_NODE_BYTES]; rw [readI64At_congr (fun q hq1 hq2 => hout q (hdisj q (by omega) (by omega)))]; exact hVv⟩
      · simp [habs]
      · simp [habs]

private theorem absSwStep_preserves_bounds (g : HGraph) (f : Int → Int) (st : AbsSwState)
    (hc : ∀ u, st.curr = some u → u < g.numNodes)
    (hp : ∀ p, st.prev = some p → p < g.numNodes)
    (hl : ∀ u, u < g.numNodes →
      (∀ l, st.left u = some l → l < g.numNodes) ∧ (∀ r, st.right u = some r → r < g.numNodes)) :
    let st' := absSwStep g f st
    (∀ u, st'.curr = some u → u < g.numNodes) ∧
    (∀ p, st'.prev = some p → p < g.numNodes) ∧
    (∀ u, u < g.numNodes →
      (∀ l, st'.left u = some l → l < g.numNodes) ∧ (∀ r, st'.right u = some r → r < g.numNodes)) := by
  have hSP : ∀ (st1 : AbsSwState),
      st1 = (match st.prev with
        | none => st
        | some p =>
            if !st.tag p then
              { st with left := fnUpd st.left p st.curr, right := fnUpd st.right p (st.left p),
                        tag := fnUpd st.tag p true, curr := st.right p, prev := some p }
            else
              { st with right := fnUpd st.right p st.curr, tag := fnUpd st.tag p false,
                        curr := some p, prev := st.right p }) →
      (∀ u, st1.curr = some u → u < g.numNodes) ∧
      (∀ p, st1.prev = some p → p < g.numNodes) ∧
      (∀ u, u < g.numNodes →
        (∀ l, st1.left u = some l → l < g.numNodes) ∧ (∀ r, st1.right u = some r → r < g.numNodes)) := by
    intro st1 h1; subst h1
    cases hpr : st.prev with
    | none => exact ⟨hc, hp, hl⟩
    | some p =>
      have hp_lt := hp p hpr
      cases htp : st.tag p with
      | false =>
        simp only [htp, Bool.not_false, ↓reduceIte]
        refine ⟨fun u hu => (hl p hp_lt).2 u hu, fun q hq => by injection hq with e; subst e; exact hp_lt,
          fun u hu => ⟨fun l hlu => ?_, fun r hru => ?_⟩⟩
        · by_cases heq : u = p
          · subst heq; rw [fnUpd_self] at hlu; exact hc l hlu
          · rw [fnUpd_ne _ _ _ _ heq] at hlu; exact (hl u hu).1 l hlu
        · by_cases heq : u = p
          · subst heq; rw [fnUpd_self] at hru; exact (hl u hu).1 r hru
          · rw [fnUpd_ne _ _ _ _ heq] at hru; exact (hl u hu).2 r hru
      | true =>
        simp only [htp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun u hu => by injection hu with e; subst e; exact hp_lt,
          fun q hq => (hl p hp_lt).2 q hq,
          fun u hu => ⟨(hl u hu).1, fun r hru => ?_⟩⟩
        by_cases heq : u = p
        · subst heq; rw [fnUpd_self] at hru; exact hc r hru
        · rw [fnUpd_ne _ _ _ _ heq] at hru; exact (hl u hu).2 r hru
  cases hcu : st.curr with
  | none => exact hSP _ (by simp [absSwStep, hcu])
  | some u =>
    have hu_lt := hc u hcu
    cases hmu : st.mark u with
    | true => exact hSP _ (by simp [absSwStep, hcu, hmu])
    | false =>
      simp only [absSwStep, hcu, hmu, Bool.not_false, ↓reduceIte]
      refine ⟨fun v hv => (hl u hu_lt).1 v hv, fun q hq => by injection hq with e; subst e; exact hu_lt,
        fun v hv => ⟨fun l hlv => ?_, (hl v hv).2⟩⟩
      by_cases heq : v = u
      · subst heq; rw [fnUpd_self] at hlv; exact hp l hlv
      · rw [fnUpd_ne _ _ _ _ heq] at hlv; exact (hl v hv).1 l hlv

private theorem flatSwRun_refines (g : HGraph) (f : Int → Int) (rid base : Nat) :
    ∀ k st fst,
      MemWF fst.mem →
      RepresentsSwGraph fst.mem rid base g st →
      (∀ u, st.curr = some u → u < g.numNodes) →
      (∀ p, st.prev = some p → p < g.numNodes) →
      (∀ u, u < g.numNodes →
        (∀ l, st.left u = some l → l < g.numNodes) ∧ (∀ r, st.right u = some r → r < g.numNodes)) →
      fst.currOff = st.curr.map (fun u => base + u * GRAPH_NODE_BYTES) →
      fst.prevOff = st.prev.map (fun p => base + p * GRAPH_NODE_BYTES) →
      fst.acc = st.acc →
      ∃ fst', flatSwRun f k fst = some fst' ∧
        MemWF fst'.mem ∧
        fst'.mem.sp = fst.mem.sp ∧ fst'.mem.cap = fst.mem.cap ∧
        fst'.mem.frames = fst.mem.frames ∧ fst'.mem.eff = fst.mem.eff ∧
        (∀ p, p < base ∨ base + GRAPH_NODE_BYTES * g.numNodes ≤ p →
          fst'.mem.bytes p = fst.mem.bytes p) ∧
        RepresentsSwGraph fst'.mem rid base g (absSwRun g f k st) ∧
        fst'.acc = (absSwRun g f k st).acc := by
  intro k
  induction k with
  | zero =>
    intro st fst hwf hrep _ _ _ _ _ hacc
    exact ⟨fst, rfl, hwf, rfl, rfl, rfl, rfl, fun _ _ => rfl, hrep, hacc⟩
  | succ j ih =>
    intro st fst hwf hrep hc hp hl hceq hpeq hacc
    have ⟨fst1, hstep, hwf1, hsp1, hcap1, hfs1, heff1, hout1, hrep1, hc1, hp1, hacc1⟩ :=
      flatSwStep_refines_absSwStep g f rid base st fst hwf hrep hc hp hl hceq hpeq hacc
    have ⟨hcb1, hpb1, hlb1⟩ := absSwStep_preserves_bounds g f st hc hp hl
    have ⟨fst2, hrun2, hwf2, hsp2, hcap2, hfs2, heff2, hout2, hrep2, hacc2⟩ :=
      ih (absSwStep g f st) fst1 hwf1 hrep1 hcb1 hpb1 hlb1 hc1 hp1 hacc1
    refine ⟨fst2, by simp only [flatSwRun, hstep]; exact hrun2, hwf2,
      by rw [hsp2, hsp1], by rw [hcap2, hcap1], by rw [hfs2, hfs1], by rw [heff2, heff1],
      fun p hp => (hout2 p hp).trans (hout1 p hp), hrep2, hacc2⟩

private theorem flatSwClearFlags_correct (base rid : Nat) (g : HGraph) (st : AbsSwState)
    (hrest : ∀ u, st.left u = g.leftAt u ∧ st.right u = g.rightAt u ∧ st.tag u = false)
    (hwfG : g.wf) :
    ∀ rem idx m,
      idx + rem = g.numNodes →
      MemWF m →
      RepresentsSwGraph m rid base g
        { st with mark := fun u => if u < idx then false else st.mark u } →
      ∃ m', flatSwClearFlags base idx rem m = some m' ∧
        MemWF m' ∧ m'.sp = m.sp ∧ m'.cap = m.cap ∧ m'.frames = m.frames ∧ m'.eff = m.eff ∧
        (∀ p, p < base ∨ base + GRAPH_NODE_BYTES * g.numNodes ≤ p → m'.bytes p = m.bytes p) ∧
        RepresentsSwGraph m' rid base g { st with mark := fun _ => false } := by
  intro rem
  induction rem with
  | zero =>
    intro idx m hsum hwf hrep
    refine ⟨m, rfl, hwf, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    rcases hrep with ⟨h1, h2, h3, h4, hall⟩
    refine ⟨h1, h2, h3, h4, fun u hu => ?_⟩
    have hlt : u < idx := by omega
    simpa [hlt] using hall u hu
  | succ k ih =>
    intro idx m hsum hwf hrep
    have hidx_lt : idx < g.numNodes := by omega
    rcases hrep with ⟨hba, hsp, hcap, hmax, hall⟩
    have ⟨hs_i, hLi, hRi, _, _, _⟩ := hall idx hidx_lt
    have hchk := (checkSafeAccess_iff m (base + idx * 24) 24 .graphNode).mpr hs_i.1
    have hi_bnd := nodeOff_lt_cap hidx_lt hsp hcap hmax
    have hLi_fit : FitsI32 (readI32At m.bytes (base + idx * 24)) := by
      rw [hLi]; apply encodeByteRel_fits_i32 _ _ hi_bnd.2
      intro dst hd; dsimp only at hd; rw [(hrest idx).1] at hd
      cases hl : g.leftAt idx with
      | none => simp [hl] at hd
      | some v => simp only [hl, Option.map_some, Option.some.injEq] at hd; subst hd
                  exact (nodeOff_lt_cap ((hwfG.2 idx hidx_lt).2.1 v hl) hsp hcap hmax).2
    have hRi_fit : FitsI32 (readI32At m.bytes (base + idx * 24 + 4)) := by
      rw [hRi]; apply encodeByteRel_fits_i32 _ _ hi_bnd.2
      intro dst hd; dsimp only at hd; rw [(hrest idx).2.1] at hd
      cases hr : g.rightAt idx with
      | none => simp [hr] at hd
      | some v => simp only [hr, Option.map_some, Option.some.injEq] at hd; subst hd
                  exact (nodeOff_lt_cap ((hwfG.2 idx hidx_lt).2.2 v hr) hsp hcap hmax).2
    have hwr := writeGraphHdr_correct m (base + idx * 24)
      (readI32At m.bytes (base + idx * 24)) (readI32At m.bytes (base + idx * 24 + 4)) 0
      hwf hLi_fit hRi_fit (by unfold FitsU32; omega)
    rcases hwr with ⟨hwf1, hsp1, hcap1, hfs1, heff1, hrl, hrr, hrfl, hrres, hout1⟩
    have hrep1 : RepresentsSwGraph (writeGraphHdr m (base + idx * 24)
        (readI32At m.bytes (base + idx * 24)) (readI32At m.bytes (base + idx * 24 + 4)) 0) rid base g
        { st with mark := fun u => if u < idx + 1 then false else st.mark u } := by
      refine ⟨hba, by rw [hsp1]; exact hsp, by rw [hsp1, hcap1]; exact hcap, by rw [hcap1]; exact hmax, fun v hv => ?_⟩
      have ⟨hsv, hLv, hRv, hFlv, hResv, hVv⟩ := hall v hv
      have hv_bnd := nodeOff_lt_cap hv hsp hcap hmax
      have hrid_lt : rid < m.frames.length := safeTypedInRegion_rid_lt hsv
      have hsv1 : SafeTypedInRegion (writeGraphHdr m (base + idx * 24)
          (readI32At m.bytes (base + idx * 24)) (readI32At m.bytes (base + idx * 24 + 4)) 0)
          (base + v * 24) 24 .graphNode rid :=
        safeTypedInRegion_preserve hsv (by rw [hsp1]; exact hv_bnd.1) (by rw [hsp1, hcap1]; exact hcap)
          (by rw [hfs1]; exact hrid_lt) (fun q _ _ => by rw [heff1])
      by_cases hvi : v = idx
      · subst hvi
        refine ⟨hsv1, by dsimp only; rw [hrl]; exact hLi, by dsimp only; rw [hrr]; exact hRi, ?_, hrres, ?_⟩
        · dsimp only; rw [hrfl, (hrest v).2.2]; simp [swFlagsOf]
        · rw [readI64At_congr (fun q hq1 hq2 => hout1 q (Or.inr (by omega)))]; exact hVv
      · have hdisj : ∀ q, base + v * 24 ≤ q → q < base + v * 24 + 24 →
            q < base + idx * 24 ∨ base + idx * 24 + 16 ≤ q := by
          intro q hq1 hq2
          by_cases hlt : v < idx
          · left; have := Nat.mul_le_mul_right 24 (show v + 1 ≤ idx by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
          · right; have := Nat.mul_le_mul_right 24 (show idx + 1 ≤ v by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hcond_eq : (if v < idx + 1 then false else st.mark v) = (if v < idx then false else st.mark v) := by
          by_cases hlt : v < idx
          · simp [hlt, show v < idx + 1 by omega]
          · simp [hlt, show ¬(v < idx + 1) by omega]
        refine ⟨hsv1,
          by dsimp only [GRAPH_NODE_BYTES]; rw [readI32At_congr (fun q hq1 hq2 => hout1 q (hdisj q hq1 (by omega)))]; exact hLv,
          by dsimp only [GRAPH_NODE_BYTES]; rw [readI32At_congr (fun q hq1 hq2 => hout1 q (hdisj q (by omega) (by omega)))]; exact hRv,
          by dsimp only [GRAPH_NODE_BYTES]; rw [hcond_eq, readU32At_congr (fun q hq1 hq2 => hout1 q (hdisj q (by omega) (by omega)))]; exact hFlv,
          by dsimp only [GRAPH_NODE_BYTES]; rw [readU32At_congr (fun q hq1 hq2 => hout1 q (hdisj q (by omega) (by omega)))]; exact hResv,
          by dsimp only [GRAPH_NODE_BYTES]; rw [readI64At_congr (fun q hq1 hq2 => hout1 q (hdisj q (by omega) (by omega)))]; exact hVv⟩
    have hidx_in_rng : base + idx * 24 + 16 ≤ base + GRAPH_NODE_BYTES * g.numNodes := by
      have h1 : (idx + 1) * 24 ≤ g.numNodes * 24 := Nat.mul_le_mul_right 24 (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      have hc : 24 * g.numNodes = g.numNodes * 24 := Nat.mul_comm _ _
      have hgn : GRAPH_NODE_BYTES * g.numNodes = 24 * g.numNodes := rfl
      omega
    have ⟨m2, hclr2, hwf2, hsp2, hcap2, hfs2, heff2, hout2, hrep2⟩ :=
      ih (idx + 1) _ (by omega) hwf1 hrep1
    refine ⟨m2, by simp only [flatSwClearFlags, hchk, ↓reduceIte]; exact hclr2,
      hwf2, by rw [hsp2, hsp1], by rw [hcap2, hcap1], by rw [hfs2, hfs1], by rw [heff2, heff1],
      fun p hp => (hout2 p hp).trans (hout1 p (by omega)), hrep2⟩

/-- Helper: two byte-valid memories whose decoded 24-byte fields agree at `off`
    are bit-for-bit identical on `[off, off + 24)`. -/
private theorem bytes_eq_of_u32_eq {f g : Nat → Nat} {off : Nat}
    (hf : ∀ p, f p < 256) (hg : ∀ p, g p < 256)
    (heq : readU32At f off = readU32At g off) :
    ∀ p, off ≤ p → p < off + 4 → f p = g p := by
  simp only [readU32At, decodeU32LE, readBytes] at heq
  have hf0 := hf off; have hf1 := hf (off + 1); have hf2 := hf (off + 1 + 1); have hf3 := hf (off + 1 + 1 + 1)
  have hg0 := hg off; have hg1 := hg (off + 1); have hg2 := hg (off + 1 + 1); have hg3 := hg (off + 1 + 1 + 1)
  intro p hp1 hp2
  have : p = off ∨ p = off + 1 ∨ p = off + 1 + 1 ∨ p = off + 1 + 1 + 1 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega

private theorem bytes_eq_of_i32_eq {f g : Nat → Nat} {off : Nat}
    (hf : ∀ p, f p < 256) (hg : ∀ p, g p < 256)
    (heq : readI32At f off = readI32At g off) :
    ∀ p, off ≤ p → p < off + 4 → f p = g p := by
  apply bytes_eq_of_u32_eq hf hg
  unfold readI32At decodeI32LE at heq
  unfold readU32At
  have hu1 : decodeU32LE (readBytes f off 4) < 4294967296 := by
    simp only [decodeU32LE, readBytes]
    have := hf off; have := hf (off + 1); have := hf (off + 1 + 1); have := hf (off + 1 + 1 + 1); omega
  have hu2 : decodeU32LE (readBytes g off 4) < 4294967296 := by
    simp only [decodeU32LE, readBytes]
    have := hg off; have := hg (off + 1); have := hg (off + 1 + 1); have := hg (off + 1 + 1 + 1); omega
  by_cases h1 : decodeU32LE (readBytes f off 4) < 2147483648 <;>
  by_cases h2 : decodeU32LE (readBytes g off 4) < 2147483648 <;>
  simp only [h1, h2, ↓reduceIte] at heq <;> omega

private theorem bytes_eq_of_i64_eq {f g : Nat → Nat} {off : Nat}
    (hf : ∀ p, f p < 256) (hg : ∀ p, g p < 256)
    (heq : readI64At f off = readI64At g off) :
    ∀ p, off ≤ p → p < off + 8 → f p = g p := by
  have hu64 : decodeU64LE (readBytes f off 8) = decodeU64LE (readBytes g off 8) := by
    unfold readI64At decodeI64LE at heq
    have hlt : ∀ h : Nat → Nat, (∀ p, h p < 256) → decodeU64LE (readBytes h off 8) < 18446744073709551616 := by
      intro h hh
      simp only [decodeU64LE, decodeU32LE, readBytes, List.take, List.drop]
      have := hh off; have := hh (off + 1); have := hh (off + 1 + 1); have := hh (off + 1 + 1 + 1)
      have := hh (off + 1 + 1 + 1 + 1); have := hh (off + 1 + 1 + 1 + 1 + 1)
      have := hh (off + 1 + 1 + 1 + 1 + 1 + 1); have := hh (off + 1 + 1 + 1 + 1 + 1 + 1 + 1); omega
    have h1 := hlt f hf; have h2 := hlt g hg
    by_cases c1 : decodeU64LE (readBytes f off 8) < 9223372036854775808 <;>
    by_cases c2 : decodeU64LE (readBytes g off 8) < 9223372036854775808 <;>
    simp only [c1, c2, ↓reduceIte] at heq <;> omega
  have hlo_hi : readU32At f off = readU32At g off ∧ readU32At f (off + 4) = readU32At g (off + 4) := by
    unfold decodeU64LE at hu64
    have ht : ∀ h : Nat → Nat, (readBytes h off 8).take 4 = readBytes h off 4 := fun _ => rfl
    have hd : ∀ h : Nat → Nat, (readBytes h off 8).drop 4 = readBytes h (off + 4) 4 := fun _ => rfl
    rw [ht, hd, ht, hd] at hu64
    have hl1 : decodeU32LE (readBytes f off 4) < 4294967296 := by
      simp only [decodeU32LE, readBytes]
      have := hf off; have := hf (off + 1); have := hf (off + 1 + 1); have := hf (off + 1 + 1 + 1); omega
    have hl2 : decodeU32LE (readBytes g off 4) < 4294967296 := by
      simp only [decodeU32LE, readBytes]
      have := hg off; have := hg (off + 1); have := hg (off + 1 + 1); have := hg (off + 1 + 1 + 1); omega
    unfold readU32At; omega
  intro p hp1 hp2
  by_cases hlt : p < off + 4
  · exact bytes_eq_of_u32_eq hf hg hlo_hi.1 p hp1 hlt
  · exact bytes_eq_of_u32_eq hf hg hlo_hi.2 p (by omega) (by omega)

/-- **Master Byte-Level Graph Traversal & 100% Bit-Exact Restoration Theorem:**
    Executing `flatGraphMapReachSum` on a linearized directed graph `g` (tree, DAG,
    cycle, or self-loop) in `FlatMem`:
    1. Passes every `checkSafeAccess` check (alignment, bounds, no-UAF, strict-aliasing),
    2. Computes the EXACT high-level `graphMapReachSum g f root` (= exact sum of `f (val v)`
       over all `v` with `GReach g root v`, each visited strictly once),
    3. Restores **EVERY SINGLE BYTE `p : Nat` OF `m.bytes` BIT-FOR-BIT IDENTICALLY**
       (`mFinal.bytes p = m.bytes p`) and preserves `mFinal.eff = m.eff`, `sp`, `frames`! -/
theorem flatGraphMapReachSum_sound_and_bit_exact_restore
    (m : FlatMem) (rid base root : Nat) (g : HGraph) (f : Int → Int)
    (hwf : MemWF m) (hwfG : g.wf)
    (hrep : RepresentsSwGraph m rid base g (absSwInit g root)) :
    ∃ mFinal, flatGraphMapReachSum m base g.numNodes root f = some (mFinal, graphMapReachSum g f root) ∧
      MemWF mFinal ∧
      mFinal.sp = m.sp ∧ mFinal.cap = m.cap ∧ mFinal.frames = m.frames ∧
      (∀ p, mFinal.bytes p = m.bytes p) ∧
      mFinal.eff = m.eff ∧
      RepresentsSwGraph mFinal rid base g (absSwInit g root) := by
  have hc0 : ∀ u, (absSwInit g root).curr = some u → u < g.numNodes := by
    intro u hu; simp only [absSwInit] at hu
    by_cases h : root < g.numNodes
    · simp only [h, ↓reduceIte, Option.some.injEq] at hu; omega
    · simp [h] at hu
  have hp0 : ∀ p, (absSwInit g root).prev = some p → p < g.numNodes := fun _ h => by simp [absSwInit] at h
  have hl0 : ∀ u, u < g.numNodes →
      (∀ l, (absSwInit g root).left u = some l → l < g.numNodes) ∧
      (∀ r, (absSwInit g root).right u = some r → r < g.numNodes) :=
    fun u hu => (hwfG.2 u hu).2
  have hcurEq : (if root < g.numNodes then some (base + root * GRAPH_NODE_BYTES) else none) =
      (absSwInit g root).curr.map (fun u => base + u * GRAPH_NODE_BYTES) := by
    by_cases h : root < g.numNodes <;> simp [absSwInit, h]
  have ⟨fst1, hrun1, hwf1, hsp1, hcap1, hfs1, heff1, hout1, hrep1, hacc1⟩ :=
    flatSwRun_refines g f rid base (3 * g.numNodes) (absSwInit g root)
      { mem := m, currOff := if root < g.numNodes then some (base + root * GRAPH_NODE_BYTES) else none,
        prevOff := none, acc := 0 } hwf hrep hc0 hp0 hl0 hcurEq rfl rfl
  have ⟨_, hrest, _, _⟩ := absSchorrWaite_master g f root hwfG
  have hrep1' : RepresentsSwGraph fst1.mem rid base g
      { absSwRun g f (3 * g.numNodes) (absSwInit g root) with
        mark := fun u => if u < 0 then false else (absSwRun g f (3 * g.numNodes) (absSwInit g root)).mark u } := by
    simpa using hrep1
  have ⟨m2, hclr, hwf2, hsp2, hcap2, hfs2, heff2, hout2, hrep2⟩ :=
    flatSwClearFlags_correct base rid g (absSwRun g f (3 * g.numNodes) (absSwInit g root)) hrest hwfG
      g.numNodes 0 fst1.mem (by omega) hwf1 hrep1'
  have hrep2_init : RepresentsSwGraph m2 rid base g (absSwInit g root) := by
    rcases hrep2 with ⟨h1, h2, h3, h4, hall2⟩
    refine ⟨h1, h2, h3, h4, fun u hu => ?_⟩
    have ⟨hs, hL, hR, hF, hZ, hV⟩ := hall2 u hu
    have hr := hrest u
    refine ⟨hs, by dsimp only at hL; rw [hr.1] at hL; exact hL,
      by dsimp only at hR; rw [hr.2.1] at hR; exact hR,
      by dsimp only at hF; rw [hr.2.2] at hF; exact hF, hZ, hV⟩
  refine ⟨m2, ?_, hwf2, by rw [hsp2, hsp1], by rw [hcap2, hcap1], by rw [hfs2, hfs1],
    ?_, by rw [heff2, heff1], hrep2_init⟩
  · simp only [flatGraphMapReachSum, hrun1, hclr, hacc1, graphMapReachSum]
  · intro p
    by_cases hin : base ≤ p ∧ p < base + GRAPH_NODE_BYTES * g.numNodes
    · dsimp only [GRAPH_NODE_BYTES] at hin
      let u := (p - base) / 24
      have hu_lt : u < g.numNodes := by
        have : p - base < 24 * g.numNodes := by omega
        have hc : 24 * g.numNodes = g.numNodes * 24 := Nat.mul_comm _ _
        rw [hc] at this
        exact Nat.div_lt_of_lt_mul (by omega)
      have hdiv := Nat.div_add_mod (p - base) 24
      have hmod := Nat.mod_lt (p - base) (by omega : 0 < 24)
      have hcomm : 24 * u = u * 24 := Nat.mul_comm _ _
      have hp_lo : base + u * 24 ≤ p := by omega
      have hp_hi : p < base + u * 24 + 24 := by omega
      rcases hrep with ⟨_, _, _, _, hall0⟩
      rcases hrep2_init with ⟨_, _, _, _, hall2⟩
      have ⟨_, hL0, hR0, hF0, hZ0, hV0⟩ := hall0 u hu_lt
      have ⟨_, hL2, hR2, hF2, hZ2, hV2⟩ := hall2 u hu_lt
      dsimp only [GRAPH_NODE_BYTES] at hL0 hR0 hF0 hZ0 hV0 hL2 hR2 hF2 hZ2 hV2
      have hbv2 := hwf2.bytes_valid; have hbv0 := hwf.bytes_valid
      by_cases c1 : p < base + u * 24 + 4
      · exact bytes_eq_of_i32_eq hbv2 hbv0 (hL2.trans hL0.symm) p hp_lo c1
      · by_cases c2 : p < base + u * 24 + 8
        · exact bytes_eq_of_i32_eq hbv2 hbv0 (hR2.trans hR0.symm) p (by omega) (by omega)
        · by_cases c3 : p < base + u * 24 + 12
          · exact bytes_eq_of_u32_eq hbv2 hbv0 (hF2.trans hF0.symm) p (by omega) (by omega)
          · by_cases c4 : p < base + u * 24 + 16
            · exact bytes_eq_of_u32_eq hbv2 hbv0 (hZ2.trans hZ0.symm) p (by omega) (by omega)
            · exact bytes_eq_of_i64_eq hbv2 hbv0 (hV2.trans hV0.symm) p (by omega) (by omega)
    · have hout : p < base ∨ base + GRAPH_NODE_BYTES * g.numNodes ≤ p := by omega
      exact (hout2 p hout).trans (hout1 p hout)

/-- Exact `memcpy` relocation invariance for linearized directed graphs (including
    shared DAGs, cycles, and self-loops): ZERO pointer fixup required! -/
theorem representsSwGraph_relocate_shift (m m' : FlatMem) (rid rid' base delta : Nat)
    (g : HGraph) (st : AbsSwState)
    (hrep : RepresentsSwGraph m rid base g st)
    (halign : delta % FLAT_ALIGN = 0)
    (hsp' : (base + delta) + GRAPH_NODE_BYTES * g.numNodes ≤ m'.sp)
    (hcap' : m'.sp ≤ m'.cap) (hmax' : m'.cap ≤ MAX_FLAT_CAP)
    (hbytes : ∀ p, base ≤ p → p < base + GRAPH_NODE_BYTES * g.numNodes →
      m'.bytes (p + delta) = m.bytes p)
    (hsafe_shift : ∀ u, u < g.numNodes →
      SafeTypedInRegion m (base + u * GRAPH_NODE_BYTES) GRAPH_NODE_BYTES .graphNode rid →
      SafeTypedInRegion m' (base + delta + u * GRAPH_NODE_BYTES) GRAPH_NODE_BYTES .graphNode rid') :
    RepresentsSwGraph m' rid' (base + delta) g st := by
  rcases hrep with ⟨hba, _, _, _, hall⟩
  refine ⟨by unfold FLAT_ALIGN at *; omega, hsp', hcap', hmax', fun u hu => ?_⟩
  have ⟨hsu, hLu, hRu, hFlu, hResu, hVu⟩ := hall u hu
  have hmul : u * 24 + 24 ≤ GRAPH_NODE_BYTES * g.numNodes := by
    have : (u + 1) * 24 ≤ g.numNodes * 24 := Nat.mul_le_mul_right 24 (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    have hc : 24 * g.numNodes = g.numNodes * 24 := Nat.mul_comm _ _
    dsimp only [GRAPH_NODE_BYTES]; omega
  have hsh : ∀ k n, k + n ≤ 24 →
      readBytes m'.bytes (base + delta + u * 24 + k) n = readBytes m.bytes (base + u * 24 + k) n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ j ih =>
      simp only [readBytes]
      congr 1
      · rw [show base + delta + u * 24 + k = (base + u * 24 + k) + delta by omega]
        exact hbytes (base + u * 24 + k) (by omega) (by omega)
      · rw [show base + delta + u * 24 + k + 1 = base + delta + u * 24 + (k + 1) by omega,
            show base + u * 24 + k + 1 = base + u * 24 + (k + 1) by omega]
        exact ih (k + 1) (by omega)
  have hrelEq : ∀ (opt : Option Nat),
      encodeByteRel (base + u * 24) (opt.map (fun v => base + v * 24)) =
      encodeByteRel (base + delta + u * 24) (opt.map (fun v => base + delta + v * 24)) := by
    intro opt
    cases opt with
    | none => rfl
    | some v => simp only [Option.map_some, encodeByteRel]; omega
  refine ⟨hsafe_shift u hu hsu, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : readI32At m'.bytes (base + delta + u * 24) = readI32At m.bytes (base + u * 24) := by
      unfold readI32At; simpa using congrArg decodeI32LE (hsh 0 4 (by omega))
    exact h0.trans (hLu.trans (hrelEq (st.left u)))
  · have h4 : readI32At m'.bytes (base + delta + u * 24 + 4) = readI32At m.bytes (base + u * 24 + 4) :=
      congrArg decodeI32LE (hsh 4 4 (by omega))
    exact h4.trans (hRu.trans (hrelEq (st.right u)))
  · have h8 : readU32At m'.bytes (base + delta + u * 24 + 8) = readU32At m.bytes (base + u * 24 + 8) :=
      congrArg decodeU32LE (hsh 8 4 (by omega))
    exact h8.trans hFlu
  · have h12 : readU32At m'.bytes (base + delta + u * 24 + 12) = readU32At m.bytes (base + u * 24 + 12) :=
      congrArg decodeU32LE (hsh 12 4 (by omega))
    exact h12.trans hResu
  · have h16 : readI64At m'.bytes (base + delta + u * 24 + 16) = readI64At m.bytes (base + u * 24 + 16) :=
      congrArg decodeI64LE (hsh 16 8 (by omega))
    exact h16.trans hVu

-- ============================================================================
-- SECTION 4: High-Level Source Language (`SrcProg`), Non-Monotone Stack Budget,
--            Linear Bytecode Compiler (`compileProg`), Flat Machine (`FlatVM`)
--            & CompCert-Style Forward Simulation Theorem
-- ============================================================================

/-- High-level structured source language combining binary trees, arbitrary
    directed graphs (trees/DAGs/cycles/self-loops), higher-order closures,
    scalar arithmetic, conditionals, sequencing, and scoped LIFO regions. -/
inductive SrcProg where
  | retConst          : Nat → Int → SrcProg
  | addReg            : Nat → Nat → Nat → SrcProg
  | subReg            : Nat → Nat → Nat → SrcProg
  | allocTree         : Nat → HTree → SrcProg
  | allocGraph        : Nat → HGraph → SrcProg
  | allocClos         : Nat → HClos → SrcProg
  | evalTree          : Nat → Nat → SrcProg
  | evalTreeMap       : Nat → Nat → Nat → SrcProg
  | evalGraphReach    : Nat → Nat → Nat → SrcProg
  | evalGraphMapReach : Nat → Nat → Nat → Nat → SrcProg
  | evalClosApply     : Nat → Nat → Nat → SrcProg
  | seq               : SrcProg → SrcProg → SrcProg
  | ifPos             : Nat → SrcProg → SrcProg → SrcProg
  | letRegion         : SrcProg → SrcProg
  deriving Repr, DecidableEq

/-- Static typing & lexical region context mapping handle slots to their
    owning lexical region depth `rid < d` (preventing UAF & type confusion). -/
structure SrcCtx where
  treeReg  : Nat → Option Nat
  graphReg : Nat → Option Nat
  cloReg   : Nat → Option Nat

def SrcCtx.empty : SrcCtx :=
  { treeReg := fun _ => none, graphReg := fun _ => none, cloReg := fun _ => none }

def SrcCtx.bindTree (ctx : SrcCtx) (s rid : Nat) : SrcCtx :=
  { ctx with treeReg := fnUpd ctx.treeReg s (some rid) }

def SrcCtx.bindGraph (ctx : SrcCtx) (s rid : Nat) : SrcCtx :=
  { ctx with graphReg := fnUpd ctx.graphReg s (some rid) }

def SrcCtx.bindClos (ctx : SrcCtx) (s rid : Nat) : SrcCtx :=
  { ctx with cloReg := fnUpd ctx.cloReg s (some rid) }

def CtxBounded (d : Nat) (ctx : SrcCtx) : Prop :=
  (∀ s rid, ctx.treeReg s = some rid → rid < d) ∧
  (∀ s rid, ctx.graphReg s = some rid → rid < d) ∧
  (∀ s rid, ctx.cloReg s = some rid → rid < d)

theorem ctxBounded_empty (d : Nat) : CtxBounded d SrcCtx.empty :=
  ⟨fun _ _ h => by simp [SrcCtx.empty] at h,
   fun _ _ h => by simp [SrcCtx.empty] at h,
   fun _ _ h => by simp [SrcCtx.empty] at h⟩

theorem ctxBounded_mono {d1 d2 : Nat} {ctx : SrcCtx} (h : CtxBounded d1 ctx) (hle : d1 ≤ d2) :
    CtxBounded d2 ctx :=
  ⟨fun s rid ht => Nat.lt_of_lt_of_le (h.1 s rid ht) hle,
   fun s rid hg => Nat.lt_of_lt_of_le (h.2.1 s rid hg) hle,
   fun s rid hc => Nat.lt_of_lt_of_le (h.2.2 s rid hc) hle⟩

/-- Static well-formedness judgment `SrcWF d ctx P ctx'`:
    - Every allocation requires an active region (`0 < d`), fresh slot (`ctx.* s = none`,
      SSA handle discipline ensuring outer region handles are never clobbered), and
      valid data (`i64Safe` / `HGraph.wf`),
    - Every handle dereference requires the handle to be bound in an active region `rid < d`
      (statically ruling out use-after-free and cross-type aliasing!),
    - `letRegion body` pushes depth `d + 1`, executes `body`, and discards all inner bindings
      upon exit (enforcing Brique 1 non-escape: no inner-region handle can survive `letRegion`!). -/
inductive SrcWF : Nat → SrcCtx → SrcProg → SrcCtx → Prop where
  | retConst {d ctx dst v} :
      SrcWF d ctx (.retConst dst v) ctx
  | addReg {d ctx dst r1 r2} :
      SrcWF d ctx (.addReg dst r1 r2) ctx
  | subReg {d ctx dst r1 r2} :
      SrcWF d ctx (.subReg dst r1 r2) ctx
  | allocTree {d ctx s t} :
      0 < d → ctx.treeReg s = none → t.i64Safe →
      SrcWF d ctx (.allocTree s t) (ctx.bindTree s (d - 1))
  | allocGraph {d ctx s g} :
      0 < d → ctx.graphReg s = none → g.wf →
      SrcWF d ctx (.allocGraph s g) (ctx.bindGraph s (d - 1))
  | allocClos {d ctx s c} :
      0 < d → ctx.cloReg s = none → c.i64Safe →
      SrcWF d ctx (.allocClos s c) (ctx.bindClos s (d - 1))
  | evalTree {d ctx dst s rid} :
      ctx.treeReg s = some rid → rid < d →
      SrcWF d ctx (.evalTree dst s) ctx
  | evalTreeMap {d ctx dst ts cs ridT ridC} :
      ctx.treeReg ts = some ridT → ridT < d →
      ctx.cloReg cs = some ridC → ridC < d →
      SrcWF d ctx (.evalTreeMap dst ts cs) ctx
  | evalGraphReach {d ctx dst gs root rid} :
      ctx.graphReg gs = some rid → rid < d →
      SrcWF d ctx (.evalGraphReach dst gs root) ctx
  | evalGraphMapReach {d ctx dst gs cs root ridG ridC} :
      ctx.graphReg gs = some ridG → ridG < d →
      ctx.cloReg cs = some ridC → ridC < d →
      SrcWF d ctx (.evalGraphMapReach dst gs cs root) ctx
  | evalClosApply {d ctx dst cs argReg ridC} :
      ctx.cloReg cs = some ridC → ridC < d →
      SrcWF d ctx (.evalClosApply dst cs argReg) ctx
  | seq {d ctx0 ctx1 ctx2 p1 p2} :
      SrcWF d ctx0 p1 ctx1 → SrcWF d ctx1 p2 ctx2 →
      SrcWF d ctx0 (.seq p1 p2) ctx2
  | ifPos {d ctx0 ctx1 ctx2 cond p1 p2} :
      SrcWF d ctx0 p1 ctx1 → SrcWF d ctx0 p2 ctx2 →
      SrcWF d ctx0 (.ifPos cond p1 p2) ctx0
  | letRegion {d ctx body ctxBody} :
      SrcWF (d + 1) ctx body ctxBody →
      SrcWF d ctx (.letRegion body) ctx

theorem srcWF_preserves_ctxBounded {d : Nat} {ctx ctx' : SrcCtx} {P : SrcProg}
    (hwf : SrcWF d ctx P ctx') (hb : CtxBounded d ctx) :
    CtxBounded d ctx' ∧
    (∀ s rid, ctx.treeReg s = some rid → ctx'.treeReg s = some rid) ∧
    (∀ s rid, ctx.graphReg s = some rid → ctx'.graphReg s = some rid) ∧
    (∀ s rid, ctx.cloReg s = some rid → ctx'.cloReg s = some rid) := by
  induction hwf with
  | @allocTree _ _ s _ hd hnone _ =>
    refine ⟨⟨?_, hb.2.1, hb.2.2⟩, ?_, fun _ _ h => h, fun _ _ h => h⟩
    · intro s' rid htr; dsimp only [SrcCtx.bindTree] at htr
      by_cases heq : s' = s
      · subst heq; rw [fnUpd_self] at htr; injection htr with e; omega
      · rw [fnUpd_ne _ _ _ _ heq] at htr; exact hb.1 s' rid htr
    · intro s' rid htr; dsimp only [SrcCtx.bindTree]
      by_cases heq : s' = s
      · subst heq; rw [hnone] at htr; cases htr
      · rw [fnUpd_ne _ _ _ _ heq]; exact htr
  | @allocGraph _ _ s _ hd hnone _ =>
    refine ⟨⟨hb.1, ?_, hb.2.2⟩, fun _ _ h => h, ?_, fun _ _ h => h⟩
    · intro s' rid hgr; dsimp only [SrcCtx.bindGraph] at hgr
      by_cases heq : s' = s
      · subst heq; rw [fnUpd_self] at hgr; injection hgr with e; omega
      · rw [fnUpd_ne _ _ _ _ heq] at hgr; exact hb.2.1 s' rid hgr
    · intro s' rid hgr; dsimp only [SrcCtx.bindGraph]
      by_cases heq : s' = s
      · subst heq; rw [hnone] at hgr; cases hgr
      · rw [fnUpd_ne _ _ _ _ heq]; exact hgr
  | @allocClos _ _ s _ hd hnone _ =>
    refine ⟨⟨hb.1, hb.2.1, ?_⟩, fun _ _ h => h, fun _ _ h => h, ?_⟩
    · intro s' rid hcl; dsimp only [SrcCtx.bindClos] at hcl
      by_cases heq : s' = s
      · subst heq; rw [fnUpd_self] at hcl; injection hcl with e; omega
      · rw [fnUpd_ne _ _ _ _ heq] at hcl; exact hb.2.2 s' rid hcl
    · intro s' rid hcl; dsimp only [SrcCtx.bindClos]
      by_cases heq : s' = s
      · subst heq; rw [hnone] at hcl; cases hcl
      · rw [fnUpd_ne _ _ _ _ heq]; exact hcl
  | seq _ _ ih1 ih2 =>
    have ⟨hb1, ht1, hg1, hc1⟩ := ih1 hb
    have ⟨hb2, ht2, hg2, hc2⟩ := ih2 hb1
    exact ⟨hb2, fun s r h => ht2 s r (ht1 s r h),
      fun s r h => hg2 s r (hg1 s r h), fun s r h => hc2 s r (hc1 s r h)⟩
  | _ => exact ⟨hb, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- Negative non-escape / anti-UAF theorem:
    a handle bound inside `letRegion` cannot be dereferenced after `letRegion` exits! -/
theorem region_escape_rejected_by_SrcWF (s dst : Nat) (t : HTree) :
    ¬ ∃ ctx', SrcWF 0 SrcCtx.empty (.seq (.letRegion (.allocTree s t)) (.evalTree dst s)) ctx' := by
  intro ⟨ctx', hwf⟩
  cases hwf with
  | seq h1 h2 =>
    cases h1 with
    | letRegion _ =>
      cases h2 with
      | evalTree hlookup _ =>
        simp [SrcCtx.empty] at hlookup

-- Non-monotone (hwm, net) static stack budget (directly instantiating Brique 2's stack monoid!)

/-- Returns `(hwmBytes, netBytes)` where `hwmBytes` is the exact peak stack growth
    above entry `sp`, and `netBytes` is the upper bound on retained stack growth on exit.
    Notice `letRegion` has `net = 0`: sequential regions reuse the exact same bytes! -/
def progBudget : SrcProg → Nat × Nat
  | .retConst _ _              => (0, 0)
  | .addReg _ _ _              => (0, 0)
  | .subReg _ _ _              => (0, 0)
  | .allocTree _ t             => (TREE_NODE_BYTES * t.nodeCount, TREE_NODE_BYTES * t.nodeCount)
  | .allocGraph _ g            => (GRAPH_NODE_BYTES * g.numNodes, GRAPH_NODE_BYTES * g.numNodes)
  | .allocClos _ c             => (CLO_REC_BYTES * c.nodeCount, CLO_REC_BYTES * c.nodeCount)
  | .evalTree _ _              => (0, 0)
  | .evalTreeMap _ _ _         => (0, 0)
  | .evalGraphReach _ _ _      => (0, 0)
  | .evalGraphMapReach _ _ _ _ => (0, 0)
  | .evalClosApply _ _ _       => (0, 0)
  | .seq p1 p2 =>
      let (h1, n1) := progBudget p1
      let (h2, n2) := progBudget p2
      (max h1 (n1 + h2), n1 + n2)
  | .ifPos _ p1 p2 =>
      let (h1, n1) := progBudget p1
      let (h2, n2) := progBudget p2
      (max h1 h2, max n1 n2)
  | .letRegion body =>
      let (hb, _) := progBudget body
      (FRAME_HDR_BYTES + hb, 0)

def staticStackBudget (p : SrcProg) : Nat := (progBudget p).1

theorem progBudget_net_le_hwm (p : SrcProg) : (progBudget p).2 ≤ (progBudget p).1 := by
  induction p with
  | seq p1 p2 ih1 ih2 =>
    simp only [progBudget] at *
    omega
  | ifPos _ p1 p2 ih1 ih2 =>
    simp only [progBudget] at *
    omega
  | letRegion body _ =>
    simp only [progBudget]; omega
  | _ => simp [progBudget]

/-- Non-monotone stack reuse theorem (Brique 2 × Brique 5):
    two sequential `letRegion` blocks share the exact same byte slice, so
    `staticStackBudget (seq (letRegion A) (letRegion B)) = 16 + max (budget A) (budget B)`. -/
theorem sequential_regions_reuse_stack (a b : SrcProg) :
    staticStackBudget (.seq (.letRegion a) (.letRegion b)) =
      FRAME_HDR_BYTES + max (staticStackBudget a) (staticStackBudget b) := by
  simp only [staticStackBudget, progBudget]
  omega

-- High-Level Operational Semantics of `SrcProg`

structure SrcState where
  regs   : Nat → Int
  trees  : Nat → Option HTree
  graphs : Nat → Option HGraph
  closs  : Nat → Option HClos

def SrcState.init : SrcState :=
  { regs := fun _ => 0, trees := fun _ => none, graphs := fun _ => none, closs := fun _ => none }

def evalSrc (st : SrcState) : SrcProg → Option SrcState
  | .retConst dst v =>
      some { st with regs := fnUpd st.regs dst v }
  | .addReg dst r1 r2 =>
      some { st with regs := fnUpd st.regs dst (st.regs r1 + st.regs r2) }
  | .subReg dst r1 r2 =>
      some { st with regs := fnUpd st.regs dst (st.regs r1 - st.regs r2) }
  | .allocTree s t =>
      some { st with trees := fnUpd st.trees s (some t) }
  | .allocGraph s g =>
      some { st with graphs := fnUpd st.graphs s (some g) }
  | .allocClos s c =>
      some { st with closs := fnUpd st.closs s (some c) }
  | .evalTree dst s =>
      match st.trees s with
      | some t => some { st with regs := fnUpd st.regs dst t.eval }
      | none => none
  | .evalTreeMap dst ts cs =>
      match st.trees ts, st.closs cs with
      | some t, some c => some { st with regs := fnUpd st.regs dst (t.mapEval (evalHClos c)) }
      | _, _ => none
  | .evalGraphReach dst gs root =>
      match st.graphs gs with
      | some g => some { st with regs := fnUpd st.regs dst (graphMapReachSum g (fun x => x) root) }
      | none => none
  | .evalGraphMapReach dst gs cs root =>
      match st.graphs gs, st.closs cs with
      | some g, some c => some { st with regs := fnUpd st.regs dst (graphMapReachSum g (evalHClos c) root) }
      | _, _ => none
  | .evalClosApply dst cs argReg =>
      match st.closs cs with
      | some c => some { st with regs := fnUpd st.regs dst (evalHClos c (st.regs argReg)) }
      | none => none
  | .seq p1 p2 =>
      match evalSrc st p1 with
      | some st1 => evalSrc st1 p2
      | none => none
  | .ifPos cond p1 p2 =>
      if 0 < st.regs cond then evalSrc st p1 else evalSrc st p2
  | .letRegion body =>
      evalSrc st body

-- Concrete Flat Byte-Array Machine (`FlatInstr`, `FlatVMState`, `stepVM`, `runVM`)

/-- Linear first-order bytecode instruction set of the Flat Byte-Array Machine.
    Structured `seq`, `ifPos`, and `letRegion` are flattened into linear code
    with relative forward jumps (`jmpIfNotPos`, `jmp`) and `pushFrame`/`popFrame`. -/
inductive FlatInstr where
  | pushFrame         : FlatInstr
  | popFrame          : FlatInstr
  | constI64          : Nat → Int → FlatInstr
  | addReg            : Nat → Nat → Nat → FlatInstr
  | subReg            : Nat → Nat → Nat → FlatInstr
  | emitTree          : Nat → HTree → FlatInstr
  | emitGraph         : Nat → HGraph → FlatInstr
  | emitClos          : Nat → HClos → FlatInstr
  | treeEval          : Nat → Nat → FlatInstr
  | treeMapEval       : Nat → Nat → Nat → FlatInstr
  | graphReachSum     : Nat → Nat → Nat → FlatInstr
  | graphMapReachSum  : Nat → Nat → Nat → Nat → FlatInstr
  | closApply         : Nat → Nat → Nat → FlatInstr
  | jmpIfNotPos       : Nat → Nat → FlatInstr -- if regs[r] ≤ 0, pc := pc + 1 + delta
  | jmp               : Nat → FlatInstr       -- pc := pc + 1 + delta
  deriving Repr, DecidableEq

/-- Flat opaque handle descriptors (ZERO raw pointers — ONLY integer offsets & sizes!). -/
structure FlatTreeHandle where
  rootOff   : Nat
  nodeCount : Nat
  deriving Repr, DecidableEq

structure FlatGraphHandle where
  base     : Nat
  numNodes : Nat
  deriving Repr, DecidableEq

structure FlatClosHandle where
  rootOff   : Nat
  nodeCount : Nat
  deriving Repr, DecidableEq

/-- Complete concrete state of the Flat Byte-Array Machine. -/
structure FlatVMState where
  mem        : FlatMem
  regs       : Nat → Int
  treeSlots  : Nat → Option FlatTreeHandle
  graphSlots : Nat → Option FlatGraphHandle
  cloSlots   : Nat → Option FlatClosHandle
  pc         : Nat
  peakSp     : Nat

def FlatVMState.init (cap : Nat) : FlatVMState :=
  { mem        := FlatMem.init cap
    regs       := fun _ => 0
    treeSlots  := fun _ => none
    graphSlots := fun _ => none
    cloSlots   := fun _ => none
    pc         := 0
    peakSp     := 0 }

/-- Single checked execution step of the Flat Byte-Array Machine.
    Every memory access is guarded by `checkSafeAccess` (= alignment + no-OOB +
    no-UAF + strict-aliasing). Any violation halts immediately with `none`! -/
def stepVM (code : List FlatInstr) (vm : FlatVMState) : Option FlatVMState :=
  match code[vm.pc]? with
  | none => none
  | some instr =>
      match instr with
      | .pushFrame =>
          match flatPushFrame vm.mem with
          | none => none
          | some m' =>
              some { vm with mem := m', pc := vm.pc + 1, peakSp := max vm.peakSp m'.sp }
      | .popFrame =>
          match flatPopFrame vm.mem with
          | none => none
          | some m' =>
              some { vm with mem := m', pc := vm.pc + 1 }
      | .constI64 dst v =>
          some { vm with regs := fnUpd vm.regs dst v, pc := vm.pc + 1 }
      | .addReg dst r1 r2 =>
          some { vm with regs := fnUpd vm.regs dst (vm.regs r1 + vm.regs r2), pc := vm.pc + 1 }
      | .subReg dst r1 r2 =>
          some { vm with regs := fnUpd vm.regs dst (vm.regs r1 - vm.regs r2), pc := vm.pc + 1 }
      | .emitTree s t =>
          match emitTreeFlat vm.mem t with
          | none => none
          | some (m', rootOff) =>
              some { vm with
                mem := m'
                treeSlots := fnUpd vm.treeSlots s (some { rootOff := rootOff, nodeCount := t.nodeCount })
                pc := vm.pc + 1
                peakSp := max vm.peakSp m'.sp }
      | .emitGraph s g =>
          match emitGraphFlat vm.mem g with
          | none => none
          | some (m', base) =>
              some { vm with
                mem := m'
                graphSlots := fnUpd vm.graphSlots s (some { base := base, numNodes := g.numNodes })
                pc := vm.pc + 1
                peakSp := max vm.peakSp m'.sp }
      | .emitClos s c =>
          match emitClosFlat vm.mem c with
          | none => none
          | some (m', rootOff) =>
              some { vm with
                mem := m'
                cloSlots := fnUpd vm.cloSlots s (some { rootOff := rootOff, nodeCount := c.nodeCount })
                pc := vm.pc + 1
                peakSp := max vm.peakSp m'.sp }
      | .treeEval dst s =>
          match vm.treeSlots s with
          | none => none
          | some h =>
              match flatTreeMapEval vm.mem (fun x => x) h.nodeCount h.rootOff with
              | none => none
              | some v => some { vm with regs := fnUpd vm.regs dst v, pc := vm.pc + 1 }
      | .treeMapEval dst ts cs =>
          match vm.treeSlots ts, vm.cloSlots cs with
          | some ht, some hc =>
              match flatTreeMapClosEval vm.mem hc.nodeCount hc.rootOff ht.nodeCount ht.rootOff with
              | none => none
              | some v => some { vm with regs := fnUpd vm.regs dst v, pc := vm.pc + 1 }
          | _, _ => none
      | .graphReachSum dst gs root =>
          match vm.graphSlots gs with
          | none => none
          | some hg =>
              match flatGraphMapReachSum vm.mem hg.base hg.numNodes root (fun x => x) with
              | none => none
              | some (m', v) =>
                  some { vm with mem := m', regs := fnUpd vm.regs dst v, pc := vm.pc + 1 }
      | .graphMapReachSum dst gs cs root =>
          match vm.graphSlots gs, vm.cloSlots cs with
          | some hg, some hc =>
              if checkSafeAccess vm.mem hc.rootOff CLO_REC_BYTES .cloRec then
                let fClo : Int → Int := fun x => (flatEvalClos vm.mem hc.nodeCount hc.rootOff x).getD 0
                match flatGraphMapReachSum vm.mem hg.base hg.numNodes root fClo with
                | none => none
                | some (m', v) =>
                    some { vm with mem := m', regs := fnUpd vm.regs dst v, pc := vm.pc + 1 }
              else none
          | _, _ => none
      | .closApply dst cs argReg =>
          match vm.cloSlots cs with
          | none => none
          | some hc =>
              match flatEvalClos vm.mem hc.nodeCount hc.rootOff (vm.regs argReg) with
              | none => none
              | some v => some { vm with regs := fnUpd vm.regs dst v, pc := vm.pc + 1 }
      | .jmpIfNotPos cond delta =>
          if 0 < vm.regs cond then
            some { vm with pc := vm.pc + 1 }
          else
            some { vm with pc := vm.pc + 1 + delta }
      | .jmp delta =>
          some { vm with pc := vm.pc + 1 + delta }

/-- Multi-step execution of the Flat Byte-Array Machine until `pc == targetPc` or fuel ends. -/
def runVM (code : List FlatInstr) : Nat → FlatVMState → Option FlatVMState
  | 0, vm => some vm
  | fuel + 1, vm =>
      if vm.pc == code.length then some vm
      else
        match stepVM code vm with
        | none => none
        | some vm' => runVM code fuel vm'

/-- Certified Linear Compiler `compileProg : SrcProg → List FlatInstr`.
    Flattens trees, graphs, closures, conditionals, sequences, and scoped LIFO
    regions into a single contiguous flat instruction stream. -/
def compileProg : SrcProg → List FlatInstr
  | .retConst dst v              => [.constI64 dst v]
  | .addReg dst r1 r2            => [.addReg dst r1 r2]
  | .subReg dst r1 r2            => [.subReg dst r1 r2]
  | .allocTree s t               => [.emitTree s t]
  | .allocGraph s g              => [.emitGraph s g]
  | .allocClos s c               => [.emitClos s c]
  | .evalTree dst s              => [.treeEval dst s]
  | .evalTreeMap dst ts cs       => [.treeMapEval dst ts cs]
  | .evalGraphReach dst gs root  => [.graphReachSum dst gs root]
  | .evalGraphMapReach dst gs cs root => [.graphMapReachSum dst gs cs root]
  | .evalClosApply dst cs arg    => [.closApply dst cs arg]
  | .seq p1 p2                   => compileProg p1 ++ compileProg p2
  | .ifPos cond p1 p2 =>
      let c1 := compileProg p1
      let c2 := compileProg p2
      [.jmpIfNotPos cond (c1.length + 1)] ++ c1 ++ [.jmp c2.length] ++ c2
  | .letRegion body =>
      [.pushFrame] ++ compileProg body ++ [.popFrame]

/-- Exact upper bound on VM step count needed to execute `compileProg p`. -/
def compileSteps : SrcProg → Nat
  | .seq p1 p2     => compileSteps p1 + compileSteps p2
  | .ifPos _ p1 p2 => 2 + max (compileSteps p1) (compileSteps p2)
  | .letRegion b   => 2 + compileSteps b
  | _              => 1

/-- Multi-step execution relation `ExecSteps code n vm vm'` that additionally
    witnesses that EVERY intermediate state maintains `MemWF` and `sp ≤ maxSp`! -/
inductive ExecSafe (code : List FlatInstr) (maxSp : Nat) : FlatVMState → FlatVMState → Prop where
  | refl {vm} :
      MemWF vm.mem → vm.mem.sp ≤ maxSp → vm.peakSp ≤ maxSp →
      ExecSafe code maxSp vm vm
  | step {vm1 vm2 vm3} :
      MemWF vm1.mem → vm1.mem.sp ≤ maxSp → vm1.peakSp ≤ maxSp →
      stepVM code vm1 = some vm2 →
      ExecSafe code maxSp vm2 vm3 →
      ExecSafe code maxSp vm1 vm3

theorem execSafe_trans {code maxSp vm1 vm2 vm3}
    (h1 : ExecSafe code maxSp vm1 vm2) (h2 : ExecSafe code maxSp vm2 vm3) :
    ExecSafe code maxSp vm1 vm3 := by
  induction h1 with
  | refl _ _ _ => exact h2
  | step hwf hsp hpk hst _ ih => exact ExecSafe.step hwf hsp hpk hst (ih h2)

theorem execSafe_end_wf {code maxSp vm1 vm2}
    (h : ExecSafe code maxSp vm1 vm2) :
    MemWF vm2.mem ∧ vm2.mem.sp ≤ maxSp ∧ vm2.peakSp ≤ maxSp := by
  induction h with
  | refl hwf hsp hpk => exact ⟨hwf, hsp, hpk⟩
  | step _ _ _ _ _ ih => exact ih

theorem execSafe_mono {code m1 m2 vm1 vm2}
    (h : ExecSafe code m1 vm1 vm2) (hle : m1 ≤ m2) :
    ExecSafe code m2 vm1 vm2 := by
  induction h with
  | refl hwf hsp hpk => exact ExecSafe.refl hwf (by omega) (by omega)
  | step hwf hsp hpk hst _ ih => exact ExecSafe.step hwf (by omega) (by omega) hst ih

/-- Lifting a `runVM` execution to exact step count: if `ExecSafe` reaches `pc = code.length`,
    we also record exact determinism with `runVM`. -/
theorem execSafe_implies_runVM {code maxSp vm1 vm2}
    (h : ExecSafe code maxSp vm1 vm2) (hend : vm2.pc = code.length) :
    ∃ fuel, runVM code fuel vm1 = some vm2 := by
  induction h with
  | refl _ _ _ =>
    exact ⟨0, rfl⟩
  | @step v1 v2 v3 _ _ _ hst _ ih =>
    have ⟨f, hf⟩ := ih hend
    have hlt : v1.pc < code.length := by
      unfold stepVM at hst
      cases hget : code[v1.pc]? with
      | none => rw [hget] at hst; cases hst
      | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
    have hne : (v1.pc == code.length) = false := by simp [Nat.ne_of_lt hlt]
    exact ⟨f + 1, by unfold runVM; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, hst, hf]⟩

-- CompCert-Style Simulation Relation `MatchState`

/-- **CompCert Forward Simulation Relation (`MatchState d ctx st vm`):**
    Ties the high-level source state `(st, d, ctx)` to the concrete flat byte-array
    machine state `vm`:
    1. `MemWF vm.mem` (alignment, byte validity, LIFO frame hierarchy, strict-aliasing coherence),
    2. Exact LIFO region nesting depth `vm.mem.frames.length = d`,
    3. Exact scalar register agreement `∀ r, vm.regs r = st.regs r`,
    4. Every live tree handle in `ctx` is represented in `vm.mem` (`RepresentsTree`) inside
       its owning active LIFO region `rid < d` with `hi ≤ frameUpperOf vm.mem.frames vm.mem.sp rid`,
    5. Every live graph handle in `ctx` is represented in `vm.mem` (`RepresentsSwGraph`) inside
       its owning active LIFO region `rid < d` with clean `mark = false, tag = false`,
    6. Every live closure handle in `ctx` is represented in `vm.mem` (`RepresentsClos`) inside
       its owning active LIFO region `rid < d`. -/
structure MatchState (d : Nat) (ctx : SrcCtx) (st : SrcState) (vm : FlatVMState) : Prop where
  mem_wf    : MemWF vm.mem
  depth_eq  : vm.mem.frames.length = d
  regs_eq   : ∀ r, vm.regs r = st.regs r
  trees_ok  : ∀ s rid, ctx.treeReg s = some rid → rid < d →
    ∃ t h lo hi,
      st.trees s = some t ∧
      vm.treeSlots s = some h ∧
      h.nodeCount = t.nodeCount ∧
      hi ≤ frameUpperOf vm.mem.frames vm.mem.sp rid ∧
      RepresentsTree vm.mem rid lo hi h.rootOff t
  graphs_ok : ∀ s rid, ctx.graphReg s = some rid → rid < d →
    ∃ g h,
      st.graphs s = some g ∧
      g.wf ∧
      vm.graphSlots s = some h ∧
      h.numNodes = g.numNodes ∧
      h.base + GRAPH_NODE_BYTES * g.numNodes ≤ frameUpperOf vm.mem.frames vm.mem.sp rid ∧
      ∀ root, RepresentsSwGraph vm.mem rid h.base g (absSwInit g root)
  closs_ok  : ∀ s rid, ctx.cloReg s = some rid → rid < d →
    ∃ c h lo hi,
      st.closs s = some c ∧
      vm.cloSlots s = some h ∧
      h.nodeCount = c.nodeCount ∧
      hi ≤ frameUpperOf vm.mem.frames vm.mem.sp rid ∧
      RepresentsClos vm.mem rid lo hi h.rootOff c

private theorem list_getElem?_slice {α : Type} (pre mid post : List α) (i : Nat)
    (hi : i < mid.length) :
    (pre ++ mid ++ post)[pre.length + i]? = mid[i]? := by
  have h1 : pre ++ mid ++ post = pre ++ (mid ++ post) := List.append_assoc pre mid post
  rw [h1]
  have hlt1 : pre.length + i < (pre ++ (mid ++ post)).length := by simp; omega
  have hlt2 : i < (mid ++ post).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hi]
  congr 1
  rw [List.getElem_append_right (by omega)]
  have hsub : pre.length + i - pre.length = i := by omega
  simp only [hsub]
  exact List.getElem_append_left hi

private theorem stepVM_code_slice (pre mid post : List FlatInstr) (vm : FlatVMState)
    (h1 : pre.length ≤ vm.pc) (h2 : vm.pc < pre.length + mid.length) :
    stepVM (pre ++ mid ++ post) vm =
      Option.map (fun vm' => { vm' with pc := vm'.pc + pre.length })
        (stepVM mid { vm with pc := vm.pc - pre.length }) := by
  let i := vm.pc - pre.length
  have hi : i < mid.length := by omega
  have hpc : vm.pc = pre.length + i := by omega
  have hget : (pre ++ mid ++ post)[vm.pc]? = mid[i]? := by
    rw [hpc]; exact list_getElem?_slice pre mid post i hi
  unfold stepVM
  rw [hget]
  dsimp only
  cases hm : mid[i]? with
  | none => rfl
  | some instr =>
    cases instr with
    | pushFrame =>
      dsimp only; cases flatPushFrame vm.mem <;> simp [hpc]; omega
    | popFrame =>
      dsimp only; cases flatPopFrame vm.mem <;> simp [hpc]; omega
    | constI64 _ _ =>
      simp [hpc]; omega
    | addReg _ _ _ =>
      simp [hpc]; omega
    | subReg _ _ _ =>
      simp [hpc]; omega
    | emitTree _ _ =>
      dsimp only; cases emitTreeFlat vm.mem _ <;> simp [hpc]; omega
    | emitGraph _ _ =>
      dsimp only; cases emitGraphFlat vm.mem _ <;> simp [hpc]; omega
    | emitClos _ _ =>
      dsimp only; cases emitClosFlat vm.mem _ <;> simp [hpc]; omega
    | treeEval dst s =>
      dsimp only
      cases vm.treeSlots s with
      | none => rfl
      | some h =>
        cases hev : flatTreeMapEval vm.mem (fun x => x) h.nodeCount h.rootOff with
        | none => simp [hev]
        | some v => simp [hev, hpc]; omega
    | treeMapEval dst ts cs =>
      dsimp only
      cases vm.treeSlots ts with
      | none => rfl
      | some ht =>
        cases vm.cloSlots cs with
        | none => rfl
        | some hc =>
          cases hev : flatTreeMapClosEval vm.mem hc.nodeCount hc.rootOff ht.nodeCount ht.rootOff with
          | none => simp [hev]
          | some v => simp [hev, hpc]; omega
    | graphReachSum dst gs root =>
      dsimp only
      cases vm.graphSlots gs with
      | none => rfl
      | some hg =>
        cases hev : flatGraphMapReachSum vm.mem hg.base hg.numNodes root (fun x => x) with
        | none => simp [hev]
        | some mv => simp [hev, hpc]; omega
    | graphMapReachSum dst gs cs root =>
      dsimp only
      cases vm.graphSlots gs with
      | none => rfl
      | some hg =>
        cases vm.cloSlots cs with
        | none => rfl
        | some hc =>
          by_cases hchk : checkSafeAccess vm.mem hc.rootOff CLO_REC_BYTES .cloRec = true
          · simp only [hchk, ↓reduceIte]
            cases flatGraphMapReachSum vm.mem hg.base hg.numNodes root (fun x => (flatEvalClos vm.mem hc.nodeCount hc.rootOff x).getD 0) with
            | none => simp
            | some mv => simp [hpc]; omega
          · simp [hchk]
    | closApply dst cs argReg =>
      dsimp only
      cases vm.cloSlots cs with
      | none => rfl
      | some hc =>
        cases hev : flatEvalClos vm.mem hc.nodeCount hc.rootOff (vm.regs argReg) with
        | none => simp [hev]
        | some v => simp [hev, hpc]; omega
    | jmpIfNotPos cond delta =>
      dsimp only
      by_cases hpos : 0 < vm.regs cond <;> simp [hpos, hpc] <;> omega
    | jmp delta =>
      simp [hpc]; omega

private theorem stepVM_single (pre post : List FlatInstr) (instr : FlatInstr) (vm : FlatVMState)
    (hpc : vm.pc = pre.length) :
    stepVM (pre ++ [instr] ++ post) vm =
      (stepVM [instr] { vm with pc := 0 }).map (fun vm' => { vm' with pc := pre.length + vm'.pc }) := by
  have h1 := stepVM_code_slice pre [instr] post vm (by omega) (by simp; omega)
  rw [h1, hpc, Nat.sub_self]
  cases stepVM [instr] { vm with pc := 0 } with
  | none => rfl
  | some vm' =>
    simp only [Option.map_some, Option.some.injEq]
    congr 1
    exact Nat.add_comm vm'.pc pre.length

/-- Helper: preserve `MatchState` across memory growth/updates that preserve `[0, oldSp)`. -/
private theorem matchState_preserve_alloc {d : Nat} {ctx : SrcCtx} {st : SrcState}
    {vm : FlatVMState} {m' : FlatMem}
    (hm : MatchState d ctx st vm)
    (hwf' : MemWF m') (hsp_le : vm.mem.sp ≤ m'.sp) (hfs' : m'.frames = vm.mem.frames)
    (hpres : ∀ p, p < vm.mem.sp → m'.bytes p = vm.mem.bytes p ∧ m'.eff p = vm.mem.eff p) :
    ∀ s rid,
      (ctx.treeReg s = some rid → rid < d →
        ∃ t h lo hi, st.trees s = some t ∧ vm.treeSlots s = some h ∧ h.nodeCount = t.nodeCount ∧
          hi ≤ frameUpperOf m'.frames m'.sp rid ∧ RepresentsTree m' rid lo hi h.rootOff t) ∧
      (ctx.graphReg s = some rid → rid < d →
        ∃ g h, st.graphs s = some g ∧ g.wf ∧ vm.graphSlots s = some h ∧ h.numNodes = g.numNodes ∧
          h.base + GRAPH_NODE_BYTES * g.numNodes ≤ frameUpperOf m'.frames m'.sp rid ∧
          ∀ root, RepresentsSwGraph m' rid h.base g (absSwInit g root)) ∧
      (ctx.cloReg s = some rid → rid < d →
        ∃ c h lo hi, st.closs s = some c ∧ vm.cloSlots s = some h ∧ h.nodeCount = c.nodeCount ∧
          hi ≤ frameUpperOf m'.frames m'.sp rid ∧ RepresentsClos m' rid lo hi h.rootOff c) := by
  have hup_mono : ∀ rid, frameUpperOf vm.mem.frames vm.mem.sp rid ≤ frameUpperOf m'.frames m'.sp rid := by
    intro rid; rw [hfs']
    cases vm.mem.frames with
    | nil => simp [frameUpperOf]
    | cons f rest => exact frameUpperOf_mono_head f rest vm.mem.sp m'.sp rid hsp_le
  have hup_le_old : ∀ rid, frameUpperOf vm.mem.frames vm.mem.sp rid ≤ vm.mem.sp :=
    fun rid => frameUpperOf_le_upper vm.mem.frames vm.mem.sp rid hm.mem_wf.frames_wf
  intro s rid
  refine ⟨fun ht hlt => ?_, fun hg hlt => ?_, fun hc hlt => ?_⟩
  · have ⟨t, h, lo, hi, h1, h2, h3, h4, h5⟩ := hm.trees_ok s rid ht hlt
    have := hup_le_old rid; have := hup_mono rid
    exact ⟨t, h, lo, hi, h1, h2, h3, by omega,
      representsTree_preserve h5 (by omega) hwf'.sp_le_cap (by rw [hfs', hm.depth_eq]; exact hlt)
        (fun p _ hp2 => hpres p (by omega))⟩
  · have ⟨g, h, h1, h2, h3, h4, h5, h6⟩ := hm.graphs_ok s rid hg hlt
    have := hup_le_old rid; have := hup_mono rid
    exact ⟨g, h, h1, h2, h3, h4, by omega, fun root =>
      representsSwGraph_preserve (h6 root) (by omega) hwf'.sp_le_cap hwf'.cap_le_max
        (by rw [hfs', hm.depth_eq]; exact hlt) (fun p _ hp2 => hpres p (by omega))⟩
  · have ⟨c, h, lo, hi, h1, h2, h3, h4, h5⟩ := hm.closs_ok s rid hc hlt
    have := hup_le_old rid; have := hup_mono rid
    exact ⟨c, h, lo, hi, h1, h2, h3, by omega,
      representsClos_preserve h5 (by omega) hwf'.sp_le_cap (by rw [hfs', hm.depth_eq]; exact hlt)
        (fun p _ hp2 => hpres p (by omega))⟩

/-- **CompCert-Style Multi-Step Forward Simulation Theorem (`compileProg_forward_simulation`):**
    For ANY well-formed source program `P` (`SrcWF d ctx P ctx'`), ANY bounded context
    `CtxBounded d ctx`, ANY matching state `MatchState d ctx st vm` placed inside any
    surrounding bytecode `pre ++ compileProg P ++ post` at `pc = pre.length`, and ANY flat
    stack capacity `vm.mem.sp + (progBudget P).1 ≤ vm.mem.cap`:
    1. High-level `evalSrc st P` succeeds with `some st'`,
    2. Flat machine `ExecSafe` executes from `pc = pre.length` to `pc = pre.length + (compileProg P).length`
       reaching `vm'` with **ZERO faults** (every memory access passes `checkSafeAccess`:
       8-byte alignment, bounds, no-UAF, strict-aliasing!),
    3. `MatchState d ctx' st' vm'` holds on exit (exact semantic equivalence!),
    4. Exact peak & net stack bounds:
       `vm.mem.sp ≤ vm'.mem.sp ≤ vm.mem.sp + (progBudget P).2` and
       `vm'.peakSp ≤ max vm.peakSp (vm.mem.sp + (progBudget P).1)`,
    5. Every outer frame `rid < d`, every byte `< vm.mem.sp`, and every outer handle slot
       bound in `ctx` is preserved bit-for-bit! -/
theorem compileProg_forward_simulation {d : Nat} {ctx ctx' : SrcCtx} {P : SrcProg}
    (hwfP : SrcWF d ctx P ctx') :
    ∀ (pre post : List FlatInstr) (st : SrcState) (vm : FlatVMState),
      CtxBounded d ctx →
      MatchState d ctx st vm →
      vm.pc = pre.length →
      vm.mem.sp + (progBudget P).1 ≤ vm.mem.cap →
      ∃ st' vm',
        evalSrc st P = some st' ∧
        ExecSafe (pre ++ compileProg P ++ post) (max vm.peakSp (vm.mem.sp + (progBudget P).1)) vm vm' ∧
        MatchState d ctx' st' vm' ∧
        vm'.pc = pre.length + (compileProg P).length ∧
        vm'.mem.cap = vm.mem.cap ∧
        vm.mem.sp ≤ vm'.mem.sp ∧
        vm'.mem.sp ≤ vm.mem.sp + (progBudget P).2 ∧
        (∀ f0 rest0, vm.mem.frames = f0 :: rest0 → vm'.mem.frames = f0 :: rest0) ∧
        (vm.mem.frames = [] → vm'.mem.frames = [] ∧ vm'.mem.sp = vm.mem.sp) ∧
        (∀ p, p < vm.mem.sp → vm'.mem.bytes p = vm.mem.bytes p ∧ vm'.mem.eff p = vm.mem.eff p) ∧
        (∀ s rid, ctx.treeReg s = some rid → st'.trees s = st.trees s ∧ vm'.treeSlots s = vm.treeSlots s) ∧
        (∀ s rid, ctx.graphReg s = some rid → st'.graphs s = st.graphs s ∧ vm'.graphSlots s = vm.graphSlots s) ∧
        (∀ s rid, ctx.cloReg s = some rid → st'.closs s = st.closs s ∧ vm'.cloSlots s = vm.cloSlots s) := by
  induction hwfP with
  | @retConst d ctx dst v =>
    intro pre post st vm _ hm hpc _
    have hstep : stepVM (pre ++ compileProg (.retConst dst v) ++ post) vm =
        some { vm with regs := fnUpd vm.regs dst v, pc := pre.length + 1 } := by
      simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]; rfl
    refine ⟨{ st with regs := fnUpd st.regs dst v },
      { vm with regs := fnUpd vm.regs dst v, pc := pre.length + 1 },
      rfl,
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
        (ExecSafe.refl hm.mem_wf (by dsimp only; omega) (by dsimp only; omega)),
      { mem_wf := hm.mem_wf, depth_eq := hm.depth_eq,
        regs_eq := fun r => by by_cases h : r = dst <;> simp [fnUpd, h, hm.regs_eq],
        trees_ok := hm.trees_ok, graphs_ok := hm.graphs_ok, closs_ok := hm.closs_ok },
      by simp [compileProg], rfl, Nat.le_refl _, by simp [progBudget],
      fun _ _ hf => hf, fun hnil => ⟨hnil, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | @addReg d ctx dst r1 r2 =>
    intro pre post st vm _ hm hpc _
    have hstep : stepVM (pre ++ compileProg (.addReg dst r1 r2) ++ post) vm =
        some { vm with regs := fnUpd vm.regs dst (vm.regs r1 + vm.regs r2), pc := pre.length + 1 } := by
      simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]; rfl
    refine ⟨{ st with regs := fnUpd st.regs dst (st.regs r1 + st.regs r2) },
      { vm with regs := fnUpd vm.regs dst (vm.regs r1 + vm.regs r2), pc := pre.length + 1 },
      rfl,
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
        (ExecSafe.refl hm.mem_wf (by dsimp only; omega) (by dsimp only; omega)),
      { mem_wf := hm.mem_wf, depth_eq := hm.depth_eq,
        regs_eq := fun r => by by_cases h : r = dst <;> simp [fnUpd, h, hm.regs_eq],
        trees_ok := hm.trees_ok, graphs_ok := hm.graphs_ok, closs_ok := hm.closs_ok },
      by simp [compileProg], rfl, Nat.le_refl _, by simp [progBudget],
      fun _ _ hf => hf, fun hnil => ⟨hnil, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | @subReg d ctx dst r1 r2 =>
    intro pre post st vm _ hm hpc _
    have hstep : stepVM (pre ++ compileProg (.subReg dst r1 r2) ++ post) vm =
        some { vm with regs := fnUpd vm.regs dst (vm.regs r1 - vm.regs r2), pc := pre.length + 1 } := by
      simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]; rfl
    refine ⟨{ st with regs := fnUpd st.regs dst (st.regs r1 - st.regs r2) },
      { vm with regs := fnUpd vm.regs dst (vm.regs r1 - vm.regs r2), pc := pre.length + 1 },
      rfl,
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
        (ExecSafe.refl hm.mem_wf (by dsimp only; omega) (by dsimp only; omega)),
      { mem_wf := hm.mem_wf, depth_eq := hm.depth_eq,
        regs_eq := fun r => by by_cases h : r = dst <;> simp [fnUpd, h, hm.regs_eq],
        trees_ok := hm.trees_ok, graphs_ok := hm.graphs_ok, closs_ok := hm.closs_ok },
      by simp [compileProg], rfl, Nat.le_refl _, by simp [progBudget],
      fun _ _ hf => hf, fun hnil => ⟨hnil, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | @allocTree d ctx s t hd hnone ht64 =>
    intro pre post st vm _ hm hpc hcap
    cases hfs : vm.mem.frames with
    | nil => have hd0 := hm.depth_eq; rw [hfs] at hd0; simp at hd0; omega
    | cons f rest =>
      have hfw := hm.mem_wf.frames_wf; rw [hfs] at hfw
      rcases hfw with ⟨_, _, hfrid, _⟩
      have hf_rid : f.regionId = d - 1 := by
        have hd0 := hm.depth_eq; rw [hfs] at hd0; simp at hd0; omega
      simp only [progBudget] at hcap ⊢
      have ⟨m', rootOff, hemit, hwf', hsp', hcap', hfs', hrep, hpres⟩ :=
        emitTreeFlat_correct vm.mem f rest t hm.mem_wf hfs ht64 hcap
      let vm' : FlatVMState := {
        vm with
        mem := m'
        treeSlots := fnUpd vm.treeSlots s (some { rootOff := rootOff, nodeCount := t.nodeCount })
        pc := pre.length + 1
        peakSp := max vm.peakSp m'.sp }
      have hstep : stepVM (pre ++ compileProg (.allocTree s t) ++ post) vm = some vm' := by
        simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]
        simp only [stepVM, List.getElem?_cons_zero, hemit, Option.map_some]; rfl
      have hpresAll := matchState_preserve_alloc hm hwf' (by omega) hfs' hpres
      refine ⟨{ st with trees := fnUpd st.trees s (some t) }, vm', rfl,
        ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
          (ExecSafe.refl hwf' (by dsimp only [vm']; omega) (by dsimp only [vm']; omega)),
        { mem_wf := hwf', depth_eq := by dsimp only [vm']; rw [hfs', hm.depth_eq], regs_eq := hm.regs_eq,
          trees_ok := ?_,
          graphs_ok := fun s' rid hg hlt => (hpresAll s' rid).2.1 hg hlt,
          closs_ok := fun s' rid hc hlt => (hpresAll s' rid).2.2 hc hlt },
        by simp [compileProg, vm'], hcap', by dsimp only [vm']; omega, by dsimp only [vm']; omega,
        fun f0 rest0 hf => by dsimp only [vm']; rw [hfs', hfs]; exact hf,
        (fun hnil => nomatch hnil), hpres,
        ?_, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
      · intro s' rid htr hlt
        dsimp only [SrcCtx.bindTree] at htr
        by_cases heq : s' = s
        · subst heq
          rw [fnUpd_self] at htr; injection htr with erid; subst erid
          refine ⟨t, { rootOff := rootOff, nodeCount := t.nodeCount }, vm.mem.sp, m'.sp,
            fnUpd_self _ _ _, fnUpd_self _ _ _, rfl, ?_, by rw [hf_rid] at hrep; exact hrep⟩
          dsimp only [vm']; rw [hfs', hfs]; simp [frameUpperOf, hf_rid]
        · rw [fnUpd_ne _ _ _ _ heq] at htr
          have ⟨t0, h0, lo0, hi0, h1, h2, h3, h4, h5⟩ := (hpresAll s' rid).1 htr hlt
          exact ⟨t0, h0, lo0, hi0, by dsimp only; rw [fnUpd_ne _ _ _ _ heq]; exact h1,
            by dsimp only [vm']; rw [fnUpd_ne _ _ _ _ heq]; exact h2, h3, h4, h5⟩
      · intro s' rid htr
        have hne : s' ≠ s := fun heq => by subst heq; rw [hnone] at htr; cases htr
        exact ⟨fnUpd_ne _ _ _ _ hne, fnUpd_ne _ _ _ _ hne⟩
  | @allocGraph d ctx s g hd hnone hgwf =>
    intro pre post st vm _ hm hpc hcap
    cases hfs : vm.mem.frames with
    | nil => have hd0 := hm.depth_eq; rw [hfs] at hd0; simp at hd0; omega
    | cons f rest =>
      have hfw := hm.mem_wf.frames_wf; rw [hfs] at hfw
      rcases hfw with ⟨_, _, hfrid, _⟩
      have hf_rid : f.regionId = d - 1 := by
        have hd0 := hm.depth_eq; rw [hfs] at hd0; simp at hd0; omega
      simp only [progBudget] at hcap ⊢
      have ⟨m', hemit, hwf', hsp', hcap', hfs', hrep0, hpres⟩ :=
        emitGraphFlat_correct vm.mem f rest g 0 hm.mem_wf hfs hgwf hcap
      let vm' : FlatVMState := {
        vm with
        mem := m'
        graphSlots := fnUpd vm.graphSlots s (some { base := vm.mem.sp, numNodes := g.numNodes })
        pc := pre.length + 1
        peakSp := max vm.peakSp m'.sp }
      have hstep : stepVM (pre ++ compileProg (.allocGraph s g) ++ post) vm = some vm' := by
        simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]
        simp only [stepVM, List.getElem?_cons_zero, hemit, Option.map_some]; rfl
      have hpresAll := matchState_preserve_alloc hm hwf' (by omega) hfs' hpres
      refine ⟨{ st with graphs := fnUpd st.graphs s (some g) }, vm', rfl,
        ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
          (ExecSafe.refl hwf' (by dsimp only [vm']; omega) (by dsimp only [vm']; omega)),
        { mem_wf := hwf', depth_eq := by dsimp only [vm']; rw [hfs', hm.depth_eq], regs_eq := hm.regs_eq,
          trees_ok := fun s' rid ht hlt => (hpresAll s' rid).1 ht hlt,
          graphs_ok := ?_,
          closs_ok := fun s' rid hc hlt => (hpresAll s' rid).2.2 hc hlt },
        by simp [compileProg, vm'], hcap', by dsimp only [vm']; omega, by dsimp only [vm']; omega,
        fun f0 rest0 hf => by dsimp only [vm']; rw [hfs', hfs]; exact hf,
        (fun hnil => nomatch hnil), hpres,
        fun _ _ _ => ⟨rfl, rfl⟩, ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
      · intro s' rid hgr hlt
        dsimp only [SrcCtx.bindGraph] at hgr
        by_cases heq : s' = s
        · subst heq
          rw [fnUpd_self] at hgr; injection hgr with erid; subst erid
          refine ⟨g, { base := vm.mem.sp, numNodes := g.numNodes },
            fnUpd_self _ _ _, hgwf, fnUpd_self _ _ _, rfl, ?_, fun root => ?_⟩
          · dsimp only [vm']; rw [hfs', hfs]; simp [frameUpperOf, hf_rid, hsp']
          · rw [hf_rid] at hrep0
            simpa [RepresentsSwGraph, absSwInit] using hrep0
        · rw [fnUpd_ne _ _ _ _ heq] at hgr
          have ⟨g0, h0, h1, h2, h3, h4, h5, h6⟩ := (hpresAll s' rid).2.1 hgr hlt
          exact ⟨g0, h0, by dsimp only; rw [fnUpd_ne _ _ _ _ heq]; exact h1, h2,
            by dsimp only [vm']; rw [fnUpd_ne _ _ _ _ heq]; exact h3, h4, h5, h6⟩
      · intro s' rid hgr
        have hne : s' ≠ s := fun heq => by subst heq; rw [hnone] at hgr; cases hgr
        exact ⟨fnUpd_ne _ _ _ _ hne, fnUpd_ne _ _ _ _ hne⟩
  | @allocClos d ctx s c hd hnone hc64 =>
    intro pre post st vm _ hm hpc hcap
    cases hfs : vm.mem.frames with
    | nil => have hd0 := hm.depth_eq; rw [hfs] at hd0; simp at hd0; omega
    | cons f rest =>
      have hfw := hm.mem_wf.frames_wf; rw [hfs] at hfw
      rcases hfw with ⟨_, _, hfrid, _⟩
      have hf_rid : f.regionId = d - 1 := by
        have hd0 := hm.depth_eq; rw [hfs] at hd0; simp at hd0; omega
      simp only [progBudget] at hcap ⊢
      have ⟨m', rootOff, hemit, hwf', hsp', hcap', hfs', hrep, hpres⟩ :=
        emitClosFlat_correct vm.mem f rest c hm.mem_wf hfs hc64 hcap
      let vm' : FlatVMState := {
        vm with
        mem := m'
        cloSlots := fnUpd vm.cloSlots s (some { rootOff := rootOff, nodeCount := c.nodeCount })
        pc := pre.length + 1
        peakSp := max vm.peakSp m'.sp }
      have hstep : stepVM (pre ++ compileProg (.allocClos s c) ++ post) vm = some vm' := by
        simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]
        simp only [stepVM, List.getElem?_cons_zero, hemit, Option.map_some]; rfl
      have hpresAll := matchState_preserve_alloc hm hwf' (by omega) hfs' hpres
      refine ⟨{ st with closs := fnUpd st.closs s (some c) }, vm', rfl,
        ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
          (ExecSafe.refl hwf' (by dsimp only [vm']; omega) (by dsimp only [vm']; omega)),
        { mem_wf := hwf', depth_eq := by dsimp only [vm']; rw [hfs', hm.depth_eq], regs_eq := hm.regs_eq,
          trees_ok := fun s' rid ht hlt => (hpresAll s' rid).1 ht hlt,
          graphs_ok := fun s' rid hg hlt => (hpresAll s' rid).2.1 hg hlt,
          closs_ok := ?_ },
        by simp [compileProg, vm'], hcap', by dsimp only [vm']; omega, by dsimp only [vm']; omega,
        fun f0 rest0 hf => by dsimp only [vm']; rw [hfs', hfs]; exact hf,
        (fun hnil => nomatch hnil), hpres,
        fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
      · intro s' rid hcl hlt
        dsimp only [SrcCtx.bindClos] at hcl
        by_cases heq : s' = s
        · subst heq
          rw [fnUpd_self] at hcl; injection hcl with erid; subst erid
          refine ⟨c, { rootOff := rootOff, nodeCount := c.nodeCount }, vm.mem.sp, m'.sp,
            fnUpd_self _ _ _, fnUpd_self _ _ _, rfl, ?_, by rw [hf_rid] at hrep; exact hrep⟩
          dsimp only [vm']; rw [hfs', hfs]; simp [frameUpperOf, hf_rid]
        · rw [fnUpd_ne _ _ _ _ heq] at hcl
          have ⟨c0, h0, lo0, hi0, h1, h2, h3, h4, h5⟩ := (hpresAll s' rid).2.2 hcl hlt
          exact ⟨c0, h0, lo0, hi0, by dsimp only; rw [fnUpd_ne _ _ _ _ heq]; exact h1,
            by dsimp only [vm']; rw [fnUpd_ne _ _ _ _ heq]; exact h2, h3, h4, h5⟩
      · intro s' rid hcl
        have hne : s' ≠ s := fun heq => by subst heq; rw [hnone] at hcl; cases hcl
        exact ⟨fnUpd_ne _ _ _ _ hne, fnUpd_ne _ _ _ _ hne⟩
  | @evalTree d ctx dst s rid htr hlt =>
    intro pre post st vm _ hm hpc _
    have ⟨t, h, lo, hi, hst, hslot, hnc, _, hrep⟩ := hm.trees_ok s rid htr hlt
    have hev := flatTreeMapEval_sound vm.mem rid lo hi h.rootOff h.nodeCount t (fun x => x) hrep (by omega)
    let vm' := { vm with regs := fnUpd vm.regs dst t.eval, pc := pre.length + 1 }
    have hstep : stepVM (pre ++ compileProg (.evalTree dst s) ++ post) vm = some vm' := by
      simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]
      simp only [stepVM, List.getElem?_cons_zero, hslot, hev, Option.map_some]; rfl
    refine ⟨{ st with regs := fnUpd st.regs dst t.eval }, vm', by simp [evalSrc, hst],
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
        (ExecSafe.refl hm.mem_wf (by dsimp only [vm']; omega) (by dsimp only [vm']; omega)),
      { mem_wf := hm.mem_wf, depth_eq := hm.depth_eq,
        regs_eq := fun r => by by_cases heq : r = dst <;> simp [vm', fnUpd, heq, hm.regs_eq],
        trees_ok := hm.trees_ok, graphs_ok := hm.graphs_ok, closs_ok := hm.closs_ok },
      by simp [compileProg, vm'], rfl, Nat.le_refl _, by simp [progBudget, vm'],
      fun _ _ hf => hf, fun hnil => ⟨hnil, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | @evalTreeMap d ctx dst ts cs ridT ridC htr hltT hcl hltC =>
    intro pre post st vm _ hm hpc _
    have ⟨t, ht, loT, hiT, hstT, hslotT, hncT, _, hrepT⟩ := hm.trees_ok ts ridT htr hltT
    have ⟨c, hc, loC, hiC, hstC, hslotC, hncC, _, hrepC⟩ := hm.closs_ok cs ridC hcl hltC
    have hev := flatTreeMapClosEval_sound vm.mem ridT loT hiT ht.rootOff ht.nodeCount
      ridC loC hiC hc.rootOff hc.nodeCount t c hrepT hrepC (by omega) (by omega)
    let vm' := { vm with regs := fnUpd vm.regs dst (t.mapEval (evalHClos c)), pc := pre.length + 1 }
    have hstep : stepVM (pre ++ compileProg (.evalTreeMap dst ts cs) ++ post) vm = some vm' := by
      simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]
      simp only [stepVM, List.getElem?_cons_zero, hslotT, hslotC, hev, Option.map_some]; rfl
    refine ⟨{ st with regs := fnUpd st.regs dst (t.mapEval (evalHClos c)) }, vm',
      by simp [evalSrc, hstT, hstC],
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
        (ExecSafe.refl hm.mem_wf (by dsimp only [vm']; omega) (by dsimp only [vm']; omega)),
      { mem_wf := hm.mem_wf, depth_eq := hm.depth_eq,
        regs_eq := fun r => by by_cases heq : r = dst <;> simp [vm', fnUpd, heq, hm.regs_eq],
        trees_ok := hm.trees_ok, graphs_ok := hm.graphs_ok, closs_ok := hm.closs_ok },
      by simp [compileProg, vm'], rfl, Nat.le_refl _, by simp [progBudget, vm'],
      fun _ _ hf => hf, fun hnil => ⟨hnil, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | @evalGraphReach d ctx dst gs root rid hgr hlt =>
    intro pre post st vm _ hm hpc _
    have ⟨g, hg, hstG, hgwf, hslotG, hnnG, _, hrepG⟩ := hm.graphs_ok gs rid hgr hlt
    have ⟨m', hrunG, hwf', hsp', hcap', hfs', hbytesEq, heffEq, _⟩ :=
      flatGraphMapReachSum_sound_and_bit_exact_restore vm.mem rid hg.base root g (fun x => x)
        hm.mem_wf hgwf (hrepG root)
    rw [← hnnG] at hrunG
    let vm' := { vm with mem := m', regs := fnUpd vm.regs dst (graphMapReachSum g (fun x => x) root), pc := pre.length + 1 }
    have hstep : stepVM (pre ++ compileProg (.evalGraphReach dst gs root) ++ post) vm = some vm' := by
      simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]
      simp only [stepVM, List.getElem?_cons_zero, hslotG, hrunG, Option.map_some]; rfl
    have hpresAll := matchState_preserve_alloc hm hwf' (by omega) hfs' (fun p _ => ⟨hbytesEq p, by rw [heffEq]⟩)
    refine ⟨{ st with regs := fnUpd st.regs dst (graphMapReachSum g (fun x => x) root) }, vm',
      by simp [evalSrc, hstG],
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
        (ExecSafe.refl hwf' (by dsimp only [vm']; omega) (by dsimp only [vm']; omega)),
      { mem_wf := hwf', depth_eq := by dsimp only [vm']; rw [hfs', hm.depth_eq],
        regs_eq := fun r => by by_cases heq : r = dst <;> simp [vm', fnUpd, heq, hm.regs_eq],
        trees_ok := fun s' r' h1 h2 => (hpresAll s' r').1 h1 h2,
        graphs_ok := fun s' r' h1 h2 => (hpresAll s' r').2.1 h1 h2,
        closs_ok := fun s' r' h1 h2 => (hpresAll s' r').2.2 h1 h2 },
      by simp [compileProg, vm'], hcap', by dsimp only [vm']; omega, by simp [progBudget, vm']; omega,
      fun _ _ hf => by dsimp only [vm']; rw [hfs', hf],
      fun hnil => ⟨by dsimp only [vm']; rw [hfs', hnil], hsp'⟩,
      fun p _ => ⟨hbytesEq p, by rw [heffEq]⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | @evalGraphMapReach d ctx dst gs cs root ridG ridC hgr hltG hcl hltC =>
    intro pre post st vm _ hm hpc _
    have ⟨g, hg, hstG, hgwf, hslotG, hnnG, _, hrepG⟩ := hm.graphs_ok gs ridG hgr hltG
    have ⟨c, hc, loC, hiC, hstC, hslotC, hncC, _, hrepC⟩ := hm.closs_ok cs ridC hcl hltC
    have hcloSafe : SafeTypedAccess vm.mem hc.rootOff CLO_REC_BYTES .cloRec := by
      cases c with
      | id => exact hrepC.2.2.1.1
      | addK _ => exact hrepC.2.2.1.1
      | mulK _ => exact hrepC.2.2.1.1
      | subFrom _ => exact hrepC.2.2.1.1
      | comp _ _ => rcases hrepC with ⟨_, _, _, _, _, _, _, _, _, hs, _, _, _⟩; exact hs.1
      | condPos _ _ => rcases hrepC with ⟨_, _, _, _, _, _, _, _, _, hs, _, _, _⟩; exact hs.1
    have hchkC := (checkSafeAccess_iff vm.mem hc.rootOff CLO_REC_BYTES .cloRec).mpr hcloSafe
    have hfEq : (fun x => (flatEvalClos vm.mem hc.nodeCount hc.rootOff x).getD 0) = evalHClos c := by
      funext x
      rw [flatEvalClos_sound vm.mem ridC loC hiC hc.rootOff hc.nodeCount c x hrepC (by omega)]
      rfl
    have ⟨m', hrunG, hwf', hsp', hcap', hfs', hbytesEq, heffEq, _⟩ :=
      flatGraphMapReachSum_sound_and_bit_exact_restore vm.mem ridG hg.base root g (evalHClos c)
        hm.mem_wf hgwf (hrepG root)
    rw [← hnnG] at hrunG
    let vm' := { vm with mem := m', regs := fnUpd vm.regs dst (graphMapReachSum g (evalHClos c) root), pc := pre.length + 1 }
    have hstep : stepVM (pre ++ compileProg (.evalGraphMapReach dst gs cs root) ++ post) vm = some vm' := by
      simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]
      simp only [stepVM, List.getElem?_cons_zero, hslotG, hslotC, hchkC, ↓reduceIte, hfEq, hrunG, Option.map_some]; rfl
    have hpresAll := matchState_preserve_alloc hm hwf' (by omega) hfs' (fun p _ => ⟨hbytesEq p, by rw [heffEq]⟩)
    refine ⟨{ st with regs := fnUpd st.regs dst (graphMapReachSum g (evalHClos c) root) }, vm',
      by simp [evalSrc, hstG, hstC],
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
        (ExecSafe.refl hwf' (by dsimp only [vm']; omega) (by dsimp only [vm']; omega)),
      { mem_wf := hwf', depth_eq := by dsimp only [vm']; rw [hfs', hm.depth_eq],
        regs_eq := fun r => by by_cases heq : r = dst <;> simp [vm', fnUpd, heq, hm.regs_eq],
        trees_ok := fun s' r' h1 h2 => (hpresAll s' r').1 h1 h2,
        graphs_ok := fun s' r' h1 h2 => (hpresAll s' r').2.1 h1 h2,
        closs_ok := fun s' r' h1 h2 => (hpresAll s' r').2.2 h1 h2 },
      by simp [compileProg, vm'], hcap', by dsimp only [vm']; omega, by simp [progBudget, vm']; omega,
      fun _ _ hf => by dsimp only [vm']; rw [hfs', hf],
      fun hnil => ⟨by dsimp only [vm']; rw [hfs', hnil], hsp'⟩,
      fun p _ => ⟨hbytesEq p, by rw [heffEq]⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | @evalClosApply d ctx dst cs argReg ridC hcl hltC =>
    intro pre post st vm _ hm hpc _
    have ⟨c, hc, loC, hiC, hstC, hslotC, hncC, _, hrepC⟩ := hm.closs_ok cs ridC hcl hltC
    have hev := flatEvalClos_sound vm.mem ridC loC hiC hc.rootOff hc.nodeCount c (vm.regs argReg) hrepC (by omega)
    let vm' := { vm with regs := fnUpd vm.regs dst (evalHClos c (vm.regs argReg)), pc := pre.length + 1 }
    have hstep : stepVM (pre ++ compileProg (.evalClosApply dst cs argReg) ++ post) vm = some vm' := by
      simp only [compileProg]; rw [stepVM_single pre post _ vm hpc]
      simp only [stepVM, List.getElem?_cons_zero, hslotC, hev, Option.map_some]; rfl
    refine ⟨{ st with regs := fnUpd st.regs dst (evalHClos c (st.regs argReg)) }, vm',
      by simp [evalSrc, hstC],
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstep
        (ExecSafe.refl hm.mem_wf (by dsimp only [vm']; omega) (by dsimp only [vm']; omega)),
      { mem_wf := hm.mem_wf, depth_eq := hm.depth_eq,
        regs_eq := fun r => by by_cases heq : r = dst <;> simp [vm', fnUpd, heq, hm.regs_eq],
        trees_ok := hm.trees_ok, graphs_ok := hm.graphs_ok, closs_ok := hm.closs_ok },
      by simp [compileProg, vm'], rfl, Nat.le_refl _, by simp [progBudget, vm'],
      fun _ _ hf => hf, fun hnil => ⟨hnil, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | @seq d ctx0 ctx1 ctx2 p1 p2 hw1 _ ih1 ih2 =>
    intro pre post st vm hcb0 hm hpc hcap
    simp only [progBudget] at hcap ⊢
    have ⟨hcb1, ht01, hg01, hc01⟩ := srcWF_preserves_ctxBounded hw1 hcb0
    have hcode1 : pre ++ compileProg (.seq p1 p2) ++ post =
        pre ++ compileProg p1 ++ (compileProg p2 ++ post) := by
      simp [compileProg, List.append_assoc]
    have hcode2 : pre ++ compileProg (.seq p1 p2) ++ post =
        (pre ++ compileProg p1) ++ compileProg p2 ++ post := by
      simp [compileProg, List.append_assoc]
    have ⟨st1, vm1, hev1, hex1, hm1, hpc1, hcap1, hsp_ge1, hsp_le1, hfr1, hnil1, hpres1, hsT1, hsG1, hsC1⟩ :=
      ih1 pre (compileProg p2 ++ post) st vm hcb0 hm hpc (by omega)
    have hmax1 := execSafe_end_wf hex1
    have ⟨st2, vm2, hev2, hex2, hm2, hpc2, hcap2, hsp_ge2, hsp_le2, hfr2, hnil2, hpres2, hsT2, hsG2, hsC2⟩ :=
      ih2 (pre ++ compileProg p1) post st1 vm1 hcb1 hm1 (by simp [hpc1]) (by omega)
    have hex1' : ExecSafe (pre ++ compileProg (.seq p1 p2) ++ post)
        (max vm.peakSp (vm.mem.sp + max (progBudget p1).1 ((progBudget p1).2 + (progBudget p2).1))) vm vm1 := by
      rw [hcode1]; exact execSafe_mono hex1 (by omega)
    have hex2' : ExecSafe (pre ++ compileProg (.seq p1 p2) ++ post)
        (max vm.peakSp (vm.mem.sp + max (progBudget p1).1 ((progBudget p1).2 + (progBudget p2).1))) vm1 vm2 := by
      rw [hcode2]; exact execSafe_mono hex2 (by omega)
    refine ⟨st2, vm2, by simp [evalSrc, hev1, hev2], execSafe_trans hex1' hex2', hm2,
      by simp [compileProg, hpc2, Nat.add_assoc], by rw [hcap2, hcap1], by omega, by omega,
      fun f0 rest0 hf => hfr2 f0 rest0 (hfr1 f0 rest0 hf),
      fun hnil => let ⟨hn1, hs1⟩ := hnil1 hnil; let ⟨hn2, hs2⟩ := hnil2 hn1; ⟨hn2, hs2.trans hs1⟩,
      fun p hp => let h2 := hpres2 p (by omega); let h1 := hpres1 p hp; ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩,
      fun s rid h => let a := hsT1 s rid h; let b := hsT2 s rid (ht01 s rid h); ⟨b.1.trans a.1, b.2.trans a.2⟩,
      fun s rid h => let a := hsG1 s rid h; let b := hsG2 s rid (hg01 s rid h); ⟨b.1.trans a.1, b.2.trans a.2⟩,
      fun s rid h => let a := hsC1 s rid h; let b := hsC2 s rid (hc01 s rid h); ⟨b.1.trans a.1, b.2.trans a.2⟩⟩
  | @ifPos d ctx0 ctx1 ctx2 cond p1 p2 hw1 hw2 ih1 ih2 =>
    intro pre post st vm hcb0 hm hpc hcap
    simp only [progBudget] at hcap ⊢
    let c1 := compileProg p1
    let c2 := compileProg p2
    let code := pre ++ compileProg (.ifPos cond p1 p2) ++ post
    have hreg : vm.regs cond = st.regs cond := hm.regs_eq cond
    by_cases hpos : 0 < st.regs cond
    · have hpos_vm : 0 < vm.regs cond := by omega
      have hstep0 : stepVM code vm = some { vm with pc := pre.length + 1 } := by
        have hslice : code = pre ++ [.jmpIfNotPos cond (c1.length + 1)] ++ (c1 ++ [.jmp c2.length] ++ c2 ++ post) := by
          simp [code, compileProg, c1, c2, List.append_assoc]
        rw [hslice, stepVM_single pre _ _ vm hpc]
        simp only [stepVM, List.getElem?_cons_zero, hpos_vm, ↓reduceIte, Option.map_some]
      let pre1 := pre ++ [.jmpIfNotPos cond (c1.length + 1)]
      let post1 := [.jmp c2.length] ++ c2 ++ post
      have hcode1 : code = pre1 ++ c1 ++ post1 := by simp [code, pre1, post1, compileProg, c1, c2, List.append_assoc]
      have ⟨st1, vm1, hev1, hex1, hm1, hpc1, hcap1, hsp_ge1, hsp_le1, hfr1, hnil1, hpres1, hsT1, hsG1, hsC1⟩ :=
        ih1 pre1 post1 st { vm with pc := pre.length + 1 } hcb0
          { mem_wf := hm.mem_wf, depth_eq := hm.depth_eq, regs_eq := hm.regs_eq,
            trees_ok := hm.trees_ok, graphs_ok := hm.graphs_ok, closs_ok := hm.closs_ok }
          (by simp [pre1]) (by dsimp only; omega)
      have hmax1 := execSafe_end_wf hex1
      have hstepJmp : stepVM code vm1 = some { vm1 with pc := pre.length + (compileProg (.ifPos cond p1 p2)).length } := by
        have hslice : code = (pre1 ++ c1) ++ [.jmp c2.length] ++ (c2 ++ post) := by
          simp [code, pre1, compileProg, c1, c2, List.append_assoc]
        rw [hslice, stepVM_single (pre1 ++ c1) (c2 ++ post) _ vm1 (by simp [hpc1, c1])]
        simp only [stepVM, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
        congr 1; simp [pre1, compileProg, c1, c2]; omega
      have hex1' : ExecSafe code (max vm.peakSp (vm.mem.sp + max (progBudget p1).1 (progBudget p2).1))
          { vm with pc := pre.length + 1 } vm1 := by
        rw [hcode1]; exact execSafe_mono hex1 (by dsimp only; omega)
      have hexEnd : ExecSafe code (max vm.peakSp (vm.mem.sp + max (progBudget p1).1 (progBudget p2).1))
          vm1 { vm1 with pc := pre.length + (compileProg (.ifPos cond p1 p2)).length } :=
        ExecSafe.step hmax1.1 (by dsimp only at hmax1; omega) (by dsimp only at hmax1; omega) hstepJmp
          (ExecSafe.refl hmax1.1 (by dsimp only at hmax1 ⊢; omega) (by dsimp only at hmax1 ⊢; omega))
      have ⟨_, ht01, hg01, hc01⟩ := srcWF_preserves_ctxBounded hw1 hcb0
      refine ⟨st1, { vm1 with pc := pre.length + (compileProg (.ifPos cond p1 p2)).length },
        by simp [evalSrc, hpos, hev1],
        ExecSafe.step hm.mem_wf (by omega) (by omega) hstep0 (execSafe_trans hex1' hexEnd),
        { mem_wf := hm1.mem_wf, depth_eq := hm1.depth_eq, regs_eq := hm1.regs_eq,
          trees_ok := fun s rid ht hlt => hm1.trees_ok s rid (ht01 s rid ht) hlt,
          graphs_ok := fun s rid hg hlt => hm1.graphs_ok s rid (hg01 s rid hg) hlt,
          closs_ok := fun s rid hc hlt => hm1.closs_ok s rid (hc01 s rid hc) hlt },
        rfl, hcap1, hsp_ge1, by dsimp only at hsp_le1 ⊢; omega, hfr1, hnil1, hpres1, hsT1, hsG1, hsC1⟩
    · have hnot_vm : ¬(0 < vm.regs cond) := by omega
      let pre2 := pre ++ [.jmpIfNotPos cond (c1.length + 1)] ++ c1 ++ [.jmp c2.length]
      have hstep0 : stepVM code vm = some { vm with pc := pre2.length } := by
        have hslice : code = pre ++ [.jmpIfNotPos cond (c1.length + 1)] ++ (c1 ++ [.jmp c2.length] ++ c2 ++ post) := by
          simp [code, compileProg, c1, c2, List.append_assoc]
        rw [hslice, stepVM_single pre _ _ vm hpc]
        simp only [stepVM, List.getElem?_cons_zero, hnot_vm, ↓reduceIte, Option.map_some, Option.some.injEq]
        congr 1; simp [pre2]; omega
      have hcode2 : code = pre2 ++ c2 ++ post := by simp [code, pre2, compileProg, c1, c2, List.append_assoc]
      have ⟨st2, vm2, hev2, hex2, hm2, hpc2, hcap2, hsp_ge2, hsp_le2, hfr2, hnil2, hpres2, hsT2, hsG2, hsC2⟩ :=
        ih2 pre2 post st { vm with pc := pre2.length } hcb0
          { mem_wf := hm.mem_wf, depth_eq := hm.depth_eq, regs_eq := hm.regs_eq,
            trees_ok := hm.trees_ok, graphs_ok := hm.graphs_ok, closs_ok := hm.closs_ok }
          rfl (by dsimp only; omega)
      have hex2' : ExecSafe code (max vm.peakSp (vm.mem.sp + max (progBudget p1).1 (progBudget p2).1))
          { vm with pc := pre2.length } vm2 := by
        rw [hcode2]; exact execSafe_mono hex2 (by dsimp only; omega)
      have ⟨_, ht02, hg02, hc02⟩ := srcWF_preserves_ctxBounded hw2 hcb0
      refine ⟨st2, vm2, by simp [evalSrc, hpos, hev2],
        ExecSafe.step hm.mem_wf (by omega) (by omega) hstep0 hex2',
        { mem_wf := hm2.mem_wf, depth_eq := hm2.depth_eq, regs_eq := hm2.regs_eq,
          trees_ok := fun s rid ht hlt => hm2.trees_ok s rid (ht02 s rid ht) hlt,
          graphs_ok := fun s rid hg hlt => hm2.graphs_ok s rid (hg02 s rid hg) hlt,
          closs_ok := fun s rid hc hlt => hm2.closs_ok s rid (hc02 s rid hc) hlt },
        by rw [hpc2]; simp [pre2, compileProg, c1, c2]; omega, hcap2, hsp_ge2, by dsimp only at hsp_le2 ⊢; omega,
        hfr2, hnil2, hpres2, hsT2, hsG2, hsC2⟩
  | @letRegion d ctx body ctxBody _ ih =>
    intro pre post st vm hcb0 hm hpc hcap
    simp only [progBudget] at hcap ⊢
    let code := pre ++ compileProg (.letRegion body) ++ post
    have ⟨m1, hpush, hwf1, hsp1, hcap1, hfs1, hpres1⟩ := flatPushFrame_wf vm.mem hm.mem_wf (by omega)
    let fNew : FrameDesc := { base := vm.mem.sp, regionId := vm.mem.frames.length }
    let vm1 : FlatVMState := { vm with mem := m1, pc := pre.length + 1, peakSp := max vm.peakSp m1.sp }
    have hstepPush : stepVM code vm = some vm1 := by
      have hslice : code = pre ++ [.pushFrame] ++ (compileProg body ++ [.popFrame] ++ post) := by
        simp [code, compileProg, List.append_assoc]
      rw [hslice, stepVM_single pre _ _ vm hpc]
      simp only [stepVM, List.getElem?_cons_zero, hpush, Option.map_some]; rfl
    have hup_le0 : ∀ rid, frameUpperOf vm.mem.frames vm.mem.sp rid ≤ vm.mem.sp :=
      fun rid => frameUpperOf_le_upper vm.mem.frames vm.mem.sp rid hm.mem_wf.frames_wf
    have hup_eq1 : ∀ rid, rid < d →
        frameUpperOf m1.frames m1.sp rid = frameUpperOf vm.mem.frames vm.mem.sp rid := by
      intro rid hlt
      rw [hfs1]; simp only [frameUpperOf]
      have hne : vm.mem.frames.length ≠ rid := by rw [hm.depth_eq]; omega
      simp [hne]
    have hm1 : MatchState (d + 1) ctx st vm1 := {
      mem_wf := hwf1
      depth_eq := by dsimp only [vm1]; rw [hfs1]; simp [hm.depth_eq]
      regs_eq := hm.regs_eq
      trees_ok := fun s rid ht _ => by
        have hlt := hcb0.1 s rid ht
        have ⟨t, h, lo, hi, h1, h2, h3, h4, h5⟩ := hm.trees_ok s rid ht hlt
        have := hup_le0 rid
        refine ⟨t, h, lo, hi, h1, h2, h3, by dsimp only [vm1]; rw [hup_eq1 rid hlt]; exact h4,
          representsTree_preserve h5 (by dsimp only [vm1]; omega) hwf1.sp_le_cap (by dsimp only [vm1]; rw [hfs1]; simp [hm.depth_eq]; omega)
            (fun p _ hp2 => hpres1 p (by omega))⟩
      graphs_ok := fun s rid hg _ => by
        have hlt := hcb0.2.1 s rid hg
        have ⟨g, h, h1, h2, h3, h4, h5, h6⟩ := hm.graphs_ok s rid hg hlt
        have := hup_le0 rid
        refine ⟨g, h, h1, h2, h3, h4, by dsimp only [vm1]; rw [hup_eq1 rid hlt]; exact h5, fun root =>
          representsSwGraph_preserve (h6 root) (by dsimp only [vm1]; omega) hwf1.sp_le_cap hwf1.cap_le_max
            (by dsimp only [vm1]; rw [hfs1]; simp [hm.depth_eq]; omega) (fun p _ hp2 => hpres1 p (by omega))⟩
      closs_ok := fun s rid hc _ => by
        have hlt := hcb0.2.2 s rid hc
        have ⟨c, h, lo, hi, h1, h2, h3, h4, h5⟩ := hm.closs_ok s rid hc hlt
        have := hup_le0 rid
        refine ⟨c, h, lo, hi, h1, h2, h3, by dsimp only [vm1]; rw [hup_eq1 rid hlt]; exact h4,
          representsClos_preserve h5 (by dsimp only [vm1]; omega) hwf1.sp_le_cap (by dsimp only [vm1]; rw [hfs1]; simp [hm.depth_eq]; omega)
            (fun p _ hp2 => hpres1 p (by omega))⟩
    }
    let preB := pre ++ [.pushFrame]
    let postB := [.popFrame] ++ post
    have hcodeB : code = preB ++ compileProg body ++ postB := by
      simp [code, preB, postB, compileProg, List.append_assoc]
    have ⟨st2, vm2, hev2, hex2, hm2, hpc2, hcap2, hsp_ge2, _, hfr2, _, hpres2, hsT2, hsG2, hsC2⟩ :=
      ih preB postB st vm1 (ctxBounded_mono hcb0 (by omega)) hm1 (by simp [preB, vm1]) (by dsimp only [vm1]; omega)
    have hmax2 := execSafe_end_wf hex2
    have hfs2 : vm2.mem.frames = fNew :: vm.mem.frames := hfr2 fNew vm.mem.frames hfs1
    have ⟨m3, hpop, hwf3, hsp3, hcap3, hfs3, hpres3, _⟩ :=
      flatPopFrame_wf vm2.mem fNew vm.mem.frames hm2.mem_wf hfs2
    let vm3 : FlatVMState := { vm2 with mem := m3, pc := pre.length + (compileProg (.letRegion body)).length }
    have hstepPop : stepVM code vm2 = some vm3 := by
      have hslice : code = (preB ++ compileProg body) ++ [.popFrame] ++ post := by
        simp [code, preB, compileProg, List.append_assoc]
      rw [hslice, stepVM_single (preB ++ compileProg body) post _ vm2 (by simp [hpc2])]
      simp only [stepVM, List.getElem?_cons_zero, hpop, Option.map_some, Option.some.injEq]
      dsimp only [vm3]; congr 1; simp [preB, compileProg]; omega
    have hbd : max vm1.peakSp (vm1.mem.sp + (progBudget body).1) ≤
        max vm.peakSp (vm.mem.sp + (FRAME_HDR_BYTES + (progBudget body).1)) := by
      dsimp only [vm1]; omega
    have hex2' : ExecSafe code (max vm.peakSp (vm.mem.sp + (FRAME_HDR_BYTES + (progBudget body).1))) vm1 vm2 := by
      rw [hcodeB]; exact execSafe_mono hex2 hbd
    have hexPop : ExecSafe code (max vm.peakSp (vm.mem.sp + (FRAME_HDR_BYTES + (progBudget body).1))) vm2 vm3 :=
      ExecSafe.step hmax2.1 (by omega) (by omega) hstepPop
        (ExecSafe.refl hwf3 (by dsimp only [vm3]; rw [hsp3]; dsimp only [fNew]; omega) (by dsimp only [vm3]; omega))
    have hpresAll3 : ∀ p, p < vm.mem.sp → m3.bytes p = vm.mem.bytes p ∧ m3.eff p = vm.mem.eff p := by
      intro p hp
      have h3 := hpres3 p hp
      have h2 := hpres2 p (by dsimp only [vm1]; omega)
      have h1 := hpres1 p hp
      exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
    have hm3 : MatchState d ctx st2 vm3 := {
      mem_wf := hwf3
      depth_eq := by dsimp only [vm3]; rw [hfs3, hm.depth_eq]
      regs_eq := hm2.regs_eq
      trees_ok := fun s rid ht hlt => by
        have ⟨t, h, lo, hi, h1, h2, h3, h4, h5⟩ := hm.trees_ok s rid ht hlt
        have ⟨hST, hVT⟩ := hsT2 s rid ht
        have := hup_le0 rid
        refine ⟨t, h, lo, hi, hST.trans h1, hVT.trans h2, h3, by dsimp only [vm3]; rw [hfs3, hsp3]; exact h4,
          representsTree_preserve h5 (by dsimp only [vm3]; rw [hsp3]; dsimp only [fNew]; omega) hwf3.sp_le_cap
            (by dsimp only [vm3]; rw [hfs3, hm.depth_eq]; exact hlt) (fun p _ hp2 => hpresAll3 p (by omega))⟩
      graphs_ok := fun s rid hg hlt => by
        have ⟨g, h, h1, h2, h3, h4, h5, h6⟩ := hm.graphs_ok s rid hg hlt
        have ⟨hSG, hVG⟩ := hsG2 s rid hg
        have := hup_le0 rid
        refine ⟨g, h, hSG.trans h1, h2, hVG.trans h3, h4, by dsimp only [vm3]; rw [hfs3, hsp3]; exact h5, fun root =>
          representsSwGraph_preserve (h6 root) (by dsimp only [vm3]; rw [hsp3]; dsimp only [fNew]; omega) hwf3.sp_le_cap hwf3.cap_le_max
            (by dsimp only [vm3]; rw [hfs3, hm.depth_eq]; exact hlt) (fun p _ hp2 => hpresAll3 p (by omega))⟩
      closs_ok := fun s rid hc hlt => by
        have ⟨c, h, lo, hi, h1, h2, h3, h4, h5⟩ := hm.closs_ok s rid hc hlt
        have ⟨hSC, hVC⟩ := hsC2 s rid hc
        have := hup_le0 rid
        refine ⟨c, h, lo, hi, hSC.trans h1, hVC.trans h2, h3, by dsimp only [vm3]; rw [hfs3, hsp3]; exact h4,
          representsClos_preserve h5 (by dsimp only [vm3]; rw [hsp3]; dsimp only [fNew]; omega) hwf3.sp_le_cap
            (by dsimp only [vm3]; rw [hfs3, hm.depth_eq]; exact hlt) (fun p _ hp2 => hpresAll3 p (by omega))⟩
    }
    refine ⟨st2, vm3, hev2,
      ExecSafe.step hm.mem_wf (by omega) (by omega) hstepPush (execSafe_trans hex2' hexPop),
      hm3, rfl, by rw [hcap3, hcap2, hcap1], by dsimp only [vm3]; rw [hsp3]; dsimp only [fNew]; omega,
      by dsimp only [vm3]; rw [hsp3]; dsimp only [fNew]; omega,
      fun _ _ hf => by dsimp only [vm3]; rw [hfs3, hf],
      fun hnil => ⟨by dsimp only [vm3]; rw [hfs3, hnil], by dsimp only [vm3]; rw [hsp3]⟩,
      hpresAll3, hsT2, hsG2, hsC2⟩

/-- **END-TO-END CERTIFIED COMPILATION MASTER THEOREM (`certified_flat_compilation_master`):**
    For ANY closed well-formed high-level program `P` (`SrcWF 0 SrcCtx.empty P ctx'`)
    combining trees, arbitrary directed graphs (DAGs, cycles, self-loops), higher-order
    closures, conditionals, and nested LIFO regions, and ANY fixed flat byte buffer of
    capacity `cap` satisfying `staticStackBudget P ≤ cap ≤ MAX_FLAT_CAP`:
    1. **Exact Semantic Preservation**: `evalSrc SrcState.init P = some st'` and `runVM (compileProg P) fuel (FlatVMState.init cap) = some vm'` with `∀ r, vm'.regs r = st'.regs r`,
    2. **Zero Stack Overflow**: every intermediate state satisfies `sp ≤ staticStackBudget P ≤ cap` and `vm'.peakSp ≤ staticStackBudget P ≤ cap`,
    3. **8-Byte Alignment**: every intermediate state maintains `MemWF` (`sp % 8 = 0`, every object start/size `% 8 = 0`) and every access passes `checkSafeAccess`,
    4. **Zero Use-After-Free**: every memory access targets a live LIFO region frame (`regionId < frames.length`),
    5. **Strict-Aliasing Safety**: every typed access matches exact `(EffTag, objStart, objSize)` boundaries via `checkSafeAccess` and byte-level `memcpy` I/O,
    6. **Clean LIFO Teardown**: at termination, `vm'.mem.frames = []` and `vm'.mem.sp = 0`! -/
theorem certified_flat_compilation_master (P : SrcProg) (ctx' : SrcCtx) (cap : Nat)
    (hwfP : SrcWF 0 SrcCtx.empty P ctx')
    (hcap : staticStackBudget P ≤ cap)
    (hmax : cap ≤ MAX_FLAT_CAP) :
    ∃ st' vm' fuel,
      evalSrc SrcState.init P = some st' ∧
      ExecSafe (compileProg P) (staticStackBudget P) (FlatVMState.init cap) vm' ∧
      runVM (compileProg P) fuel (FlatVMState.init cap) = some vm' ∧
      (∀ r, vm'.regs r = st'.regs r) ∧
      MemWF vm'.mem ∧
      vm'.peakSp ≤ staticStackBudget P ∧
      vm'.peakSp ≤ cap ∧
      vm'.mem.frames = [] ∧
      vm'.mem.sp = 0 := by
  have hm0 : MatchState 0 SrcCtx.empty SrcState.init (FlatVMState.init cap) := {
    mem_wf := flatMem_init_wf cap hmax
    depth_eq := rfl
    regs_eq := fun _ => rfl
    trees_ok := fun _ _ h _ => by simp [SrcCtx.empty] at h
    graphs_ok := fun _ _ h _ => by simp [SrcCtx.empty] at h
    closs_ok := fun _ _ h _ => by simp [SrcCtx.empty] at h
  }
  have ⟨st', vm', hev, hex, hm', hpc', _, _, _, _, hnil, _, _, _, _⟩ :=
    compileProg_forward_simulation hwfP [] [] SrcState.init (FlatVMState.init cap)
      (ctxBounded_empty 0) hm0 rfl (by simp [FlatVMState.init, FlatMem.init]; exact hcap)
  have hcode : [] ++ compileProg P ++ [] = compileProg P := by simp
  rw [hcode] at hex
  have hmaxEq : max (FlatVMState.init cap).peakSp ((FlatVMState.init cap).mem.sp + (progBudget P).1) =
      staticStackBudget P := by
    simp [FlatVMState.init, FlatMem.init, staticStackBudget]
  rw [hmaxEq] at hex
  have hend : vm'.pc = (compileProg P).length := by simpa using hpc'
  have ⟨fuel, hrun⟩ := execSafe_implies_runVM hex hend
  have ⟨hwf', _, hpk'⟩ := execSafe_end_wf hex
  have ⟨hframes0, hsp0⟩ := hnil rfl
  exact ⟨st', vm', fuel, hev, hex, hrun, hm'.regs_eq, hwf', hpk', by omega, hframes0, hsp0⟩

-- ============================================================================
-- SECTION 5: Unified Briques 1 + 2 + 3 + 4 + 5 Closure Theorem
--            & Certified Decidable Witnesses + Full `#print axioms` Audit
-- ============================================================================

/-- **Unified Heapless Fixed-Stack Language Closure Theorem (Briques 1 + 2 + 3 + 4 + 5):**
    Combines all five foundational bricks on a single caller-provided flat byte buffer
    `uint8_t[cap]` (zero `malloc`/`free`, zero raw pointers, zero C recursion):
    - **Brique 1 (LIFO Regions + QTT + DPS)**: lexical region non-escape (`SrcWF`),
    - **Brique 2 (AARA + Sized Types)**: non-monotone static high-water-mark budget `staticStackBudget P`
      with sequential region stack reuse (`max < sum`),
    - **Brique 3 (In-Place Mutation)**: zero-allocation in-place byte mutation preserving disjoint frames,
    - **Brique 4 (Defunctionalization + Strahler + Schorr–Waite)**: flat 24-byte closures &
      `O(1)`-stack Schorr–Waite traversal over `int32_t` relative offsets with 100% byte restoration,
    - **Brique 5 (CompCert Simulation Layout → Flat Machine)**: full byte-level forward simulation
      proving semantics preservation, 8-byte alignment, zero stack overflow, zero use-after-free,
      strict-aliasing safety, and clean LIFO teardown! -/
theorem briques_1_to_5_complete_heapless_soundness
    (P1 P2 : SrcProg) (ctx1 ctx2 : SrcCtx) (cap : Nat)
    (hwf1 : SrcWF 1 SrcCtx.empty P1 ctx1)
    (hwf2 : SrcWF 1 SrcCtx.empty P2 ctx2)
    (hcap : FRAME_HDR_BYTES + max (staticStackBudget P1) (staticStackBudget P2) ≤ cap)
    (hmax : cap ≤ MAX_FLAT_CAP) :
    let P := SrcProg.seq (.letRegion P1) (.letRegion P2)
    staticStackBudget P = FRAME_HDR_BYTES + max (staticStackBudget P1) (staticStackBudget P2) ∧
    ∃ st' vm' fuel,
      evalSrc SrcState.init P = some st' ∧
      runVM (compileProg P) fuel (FlatVMState.init cap) = some vm' ∧
      (∀ r, vm'.regs r = st'.regs r) ∧
      vm'.peakSp ≤ cap ∧
      vm'.mem.frames = [] ∧
      vm'.mem.sp = 0 := by
  have hbud := sequential_regions_reuse_stack P1 P2
  have hwfP : SrcWF 0 SrcCtx.empty (.seq (.letRegion P1) (.letRegion P2)) SrcCtx.empty :=
    SrcWF.seq (SrcWF.letRegion hwf1) (SrcWF.letRegion hwf2)
  have ⟨st', vm', fuel, hev, _, hrun, hregs, _, _, hpk, hfr, hsp⟩ :=
    certified_flat_compilation_master (.seq (.letRegion P1) (.letRegion P2)) SrcCtx.empty cap
      hwfP (by rw [hbud]; exact hcap) hmax
  exact ⟨hbud, st', vm', fuel, hev, hrun, hregs, hpk, hfr, hsp⟩

-- Concrete Certified Decidable Witnesses (cross-verified byte-for-byte in C11 & Python!)

/-- Witness tree: `node 10 (node 3 (leaf 1) (leaf 2)) (leaf 4)` (5 nodes = 120 B).
    Asymmetric fold: `eval = 10 + 2 * (3 + 2*1 + 3*2) + 3 * 4 = 10 + 22 + 12 = 44`. -/
def witnessTree : HTree :=
  .node 10 (.node 3 (.leaf 1) (.leaf 2)) (.leaf 4)

/-- Witness higher-order closure: `comp (addK 5) (condPos (mulK 2) (subFrom 10))` (5 records = 120 B). -/
def witnessClos : HClos :=
  .comp (.addK 5) (.condPos (.mulK 2) (.subFrom 10))

/-- Witness cyclic directed graph with diamond sharing + back-edge + self-loop + unreachable node:
    0(val=10) -> (1, 2); 1(val=20) -> (3, 2); 2(val=-5) -> (3, 0 [cycle!]);
    3(val=7) -> (3 [self-loop!], none); 4(val=999, unreachable!) -> (4, none).
    Reachable from 0: {0, 1, 2, 3}, sum = 10 + 20 + (-5) + 7 = 32!
    Mapped with `witnessClos`: f(10)=25, f(20)=45, f(-5)=20, f(7)=19 => sum = 109! -/
def witnessCyclicGraph : HGraph :=
  { nodes := [
      { val := 10,  left := some 1, right := some 2 },
      { val := 20,  left := some 3, right := some 2 },
      { val := -5,  left := some 3, right := some 0 },
      { val := 7,   left := some 3, right := none   },
      { val := 999, left := some 4, right := none   }
    ] }

/-- Witness Program 1: Nested region with tree + higher-order closure + conditional. -/
def witnessProgTreeClos : SrcProg :=
  .letRegion (
    .seq (.allocTree 0 witnessTree) (
    .seq (.allocClos 0 witnessClos) (
    .seq (.evalTree 0 0) (
    .seq (.evalTreeMap 1 0 0) (
    .addReg 2 0 1)))))

/-- Witness Program 2: Cyclic graph with diamond sharing & self-loop + closure map. -/
def witnessProgCyclicGraph : SrcProg :=
  .letRegion (
    .seq (.allocGraph 0 witnessCyclicGraph) (
    .seq (.allocClos 0 witnessClos) (
    .seq (.evalGraphReach 0 0 0) (
    .seq (.evalGraphMapReach 1 0 0 0) (
    .addReg 2 0 1)))))

/-- Witness Program 3: Sequential region stack reuse (`letRegion P1 ; letRegion P2`)
    proving `budget = 256 B < 256 + 256 = 512 B`! -/
def witnessProgReuse : SrcProg :=
  .seq witnessProgTreeClos (
  .seq (.letRegion (
    .seq (.allocGraph 0 witnessCyclicGraph) (
    .seq (.allocClos 0 witnessClos) (
    .evalGraphMapReach 3 0 0 0)))) (
  .addReg 4 2 3))

theorem witness_tree_eval_exact :
    witnessTree.eval = 44 ∧ witnessTree.mapEval (evalHClos witnessClos) = 168 := by
  decide

theorem witness_cyclic_graph_exact :
    graphMapReachSum witnessCyclicGraph (fun x => x) 0 = 32 ∧
    graphMapReachSum witnessCyclicGraph (evalHClos witnessClos) 0 = 109 := by
  decide

theorem witness_budgets_and_reuse_exact :
    staticStackBudget witnessProgTreeClos = 256 ∧
    staticStackBudget witnessProgCyclicGraph = 256 ∧
    staticStackBudget witnessProgReuse = 256 ∧
    staticStackBudget witnessProgReuse <
      staticStackBudget witnessProgTreeClos + staticStackBudget witnessProgCyclicGraph := by
  decide

theorem witnessTree_i64Safe : witnessTree.i64Safe := by
  simp only [witnessTree, HTree.i64Safe, FitsI64]
  decide

theorem witnessClos_i64Safe : witnessClos.i64Safe := by
  simp only [witnessClos, HClos.i64Safe, FitsI64]
  decide

theorem witnessCyclicGraph_wf : witnessCyclicGraph.wf := by
  refine ⟨by decide, fun u hu => ?_⟩
  have h5 : witnessCyclicGraph.numNodes = 5 := rfl
  rw [h5] at hu
  have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by simp [witnessCyclicGraph, HGraph.valAt, HGraph.nodeAt, FitsI64],
      fun l hl => by simp [witnessCyclicGraph, HGraph.leftAt, HGraph.nodeAt] at hl; subst hl; decide,
      fun r hr => by simp [witnessCyclicGraph, HGraph.rightAt, HGraph.nodeAt] at hr; (try subst hr; decide)⟩

theorem witnessProgTreeClos_wf : SrcWF 0 SrcCtx.empty witnessProgTreeClos SrcCtx.empty :=
  SrcWF.letRegion (
    SrcWF.seq (SrcWF.allocTree (by omega) rfl witnessTree_i64Safe) (
    SrcWF.seq (SrcWF.allocClos (by omega) rfl witnessClos_i64Safe) (
    SrcWF.seq (SrcWF.evalTree rfl (by omega)) (
    SrcWF.seq (SrcWF.evalTreeMap rfl (by omega) rfl (by omega)) (
    SrcWF.addReg)))))

theorem witnessProgCyclicGraph_wf : SrcWF 0 SrcCtx.empty witnessProgCyclicGraph SrcCtx.empty :=
  SrcWF.letRegion (
    SrcWF.seq (SrcWF.allocGraph (by omega) rfl witnessCyclicGraph_wf) (
    SrcWF.seq (SrcWF.allocClos (by omega) rfl witnessClos_i64Safe) (
    SrcWF.seq (SrcWF.evalGraphReach rfl (by omega)) (
    SrcWF.seq (SrcWF.evalGraphMapReach rfl (by omega) rfl (by omega)) (
    SrcWF.addReg)))))

theorem witnessProgReuse_wf : SrcWF 0 SrcCtx.empty witnessProgReuse SrcCtx.empty :=
  SrcWF.seq witnessProgTreeClos_wf (
  SrcWF.seq (SrcWF.letRegion (
    SrcWF.seq (SrcWF.allocGraph (by omega) rfl witnessCyclicGraph_wf) (
    SrcWF.seq (SrcWF.allocClos (by omega) rfl witnessClos_i64Safe) (
    SrcWF.evalGraphMapReach rfl (by omega) rfl (by omega))))) (
  SrcWF.addReg))

theorem witness_flat_vm_tree_clos_exact :
    ∃ vm' fuel,
      runVM (compileProg witnessProgTreeClos) fuel (FlatVMState.init 256) = some vm' ∧
      vm'.regs 0 = 44 ∧ vm'.regs 1 = 168 ∧ vm'.regs 2 = 212 ∧
      vm'.peakSp ≤ 256 ∧ vm'.mem.sp = 0 ∧ vm'.mem.frames = [] := by
  have ⟨st', vm', fuel, hev, _, hrun, hregs, _, hpk, _, hfr, hsp⟩ :=
    certified_flat_compilation_master witnessProgTreeClos SrcCtx.empty 256
      witnessProgTreeClos_wf (by decide) (by decide)
  have hsrc : st'.regs 0 = 44 ∧ st'.regs 1 = 168 ∧ st'.regs 2 = 212 := by
    have hval : evalSrc SrcState.init witnessProgTreeClos = some st' := hev
    have h0 : (match evalSrc SrcState.init witnessProgTreeClos with
      | some s => (s.regs 0 == 44) && (s.regs 1 == 168) && (s.regs 2 == 212)
      | none => false) = true := by decide
    rw [hval] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨h0.1.1, h0.1.2, h0.2⟩
  exact ⟨vm', fuel, hrun, (hregs 0).trans hsrc.1, (hregs 1).trans hsrc.2.1,
    (hregs 2).trans hsrc.2.2, hpk, hsp, hfr⟩

theorem witness_flat_vm_cyclic_graph_exact :
    ∃ vm' fuel,
      runVM (compileProg witnessProgCyclicGraph) fuel (FlatVMState.init 256) = some vm' ∧
      vm'.regs 0 = 32 ∧ vm'.regs 1 = 109 ∧ vm'.regs 2 = 141 ∧
      vm'.peakSp ≤ 256 ∧ vm'.mem.sp = 0 ∧ vm'.mem.frames = [] := by
  have ⟨st', vm', fuel, hev, _, hrun, hregs, _, hpk, _, hfr, hsp⟩ :=
    certified_flat_compilation_master witnessProgCyclicGraph SrcCtx.empty 256
      witnessProgCyclicGraph_wf (by decide) (by decide)
  have hsrc : st'.regs 0 = 32 ∧ st'.regs 1 = 109 ∧ st'.regs 2 = 141 := by
    have h0 : (match evalSrc SrcState.init witnessProgCyclicGraph with
      | some s => (s.regs 0 == 32) && (s.regs 1 == 109) && (s.regs 2 == 141)
      | none => false) = true := by decide
    rw [hev] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨h0.1.1, h0.1.2, h0.2⟩
  exact ⟨vm', fuel, hrun, (hregs 0).trans hsrc.1, (hregs 1).trans hsrc.2.1,
    (hregs 2).trans hsrc.2.2, hpk, hsp, hfr⟩

theorem witness_flat_vm_reuse_exact :
    ∃ vm' fuel,
      runVM (compileProg witnessProgReuse) fuel (FlatVMState.init 256) = some vm' ∧
      vm'.regs 2 = 212 ∧ vm'.regs 3 = 109 ∧ vm'.regs 4 = 321 ∧
      vm'.peakSp ≤ 256 ∧ vm'.mem.sp = 0 ∧ vm'.mem.frames = [] := by
  have ⟨st', vm', fuel, hev, _, hrun, hregs, _, hpk, _, hfr, hsp⟩ :=
    certified_flat_compilation_master witnessProgReuse SrcCtx.empty 256
      witnessProgReuse_wf (by decide) (by decide)
  have hsrc : st'.regs 2 = 212 ∧ st'.regs 3 = 109 ∧ st'.regs 4 = 321 := by
    have h0 : (match evalSrc SrcState.init witnessProgReuse with
      | some s => (s.regs 2 == 212) && (s.regs 3 == 109) && (s.regs 4 == 321)
      | none => false) = true := by decide
    rw [hev] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨h0.1.1, h0.1.2, h0.2⟩
  exact ⟨vm', fuel, hrun, (hregs 2).trans hsrc.1, (hregs 3).trans hsrc.2.1,
    (hregs 4).trans hsrc.2.2, hpk, hsp, hfr⟩

theorem witness_flat_vm_sharp_oom_at_248 :
    (runVM (compileProg witnessProgTreeClos) 32 (FlatVMState.init 248)).isNone = true := by
  decide

/-- Witness Program 4: Unbalanced `ifPos` allocating directly inside the outer region
    (`120 B` in `then` vs `0 B` in `else`), followed by `seq` reusing slot 0 (`leaf 7` = `24 B`),
    `allocClos` (`120 B`), `evalTree`, `evalClosApply`, and `subReg`.
    Exact budget = `16 + 120 + 24 + 120 = 280 B`. -/
def witnessProgUnbalancedIfPos (condVal : Int) : SrcProg :=
  .letRegion (
    .seq (.retConst 0 condVal) (
    .seq (.ifPos 0
      (.seq (.allocTree 0 witnessTree) (.evalTree 1 0))
      (.retConst 1 11)) (
    .seq (.allocTree 0 (.leaf 7)) (
    .seq (.allocClos 0 witnessClos) (
    .seq (.evalTree 2 0) (
    .seq (.evalClosApply 3 0 2) (
    .subReg 4 1 3)))))))

theorem witnessProgUnbalancedIfPos_wf (condVal : Int) :
    SrcWF 0 SrcCtx.empty (witnessProgUnbalancedIfPos condVal) SrcCtx.empty :=
  SrcWF.letRegion (
    SrcWF.seq SrcWF.retConst (
    SrcWF.seq (SrcWF.ifPos
      (SrcWF.seq (SrcWF.allocTree (by omega) rfl witnessTree_i64Safe) (SrcWF.evalTree rfl (by omega)))
      SrcWF.retConst) (
    SrcWF.seq (SrcWF.allocTree (by omega) rfl (by simp [HTree.i64Safe, FitsI64])) (
    SrcWF.seq (SrcWF.allocClos (by omega) rfl witnessClos_i64Safe) (
    SrcWF.seq (SrcWF.evalTree rfl (by omega)) (
    SrcWF.seq (SrcWF.evalClosApply rfl (by omega)) (
    SrcWF.subReg)))))))

theorem ifPos_branch_slot_escape_rejected_by_SrcWF (s dst cond : Nat) (t : HTree) :
    ¬ ∃ ctx', SrcWF 0 SrcCtx.empty
      (.letRegion (.seq (.ifPos cond (.allocTree s t) (.retConst dst 0)) (.evalTree dst s))) ctx' := by
  intro ⟨ctx', hwf⟩
  cases hwf with
  | letRegion hbody =>
    cases hbody with
    | seq h1 h2 =>
      cases h1 with
      | ifPos _ _ =>
        cases h2 with
        | evalTree hlookup _ =>
          simp [SrcCtx.empty] at hlookup

theorem witness_flat_vm_unbalanced_ifPos_both_branches :
    staticStackBudget (witnessProgUnbalancedIfPos 5) = 280 ∧
    (∃ vm1 fuel1,
      runVM (compileProg (witnessProgUnbalancedIfPos 5)) fuel1 (FlatVMState.init 280) = some vm1 ∧
      vm1.regs 1 = 44 ∧ vm1.regs 2 = 7 ∧ vm1.regs 3 = 19 ∧ vm1.regs 4 = 25 ∧
      vm1.peakSp ≤ 280 ∧ vm1.mem.sp = 0 ∧ vm1.mem.frames = []) ∧
    (∃ vm2 fuel2,
      runVM (compileProg (witnessProgUnbalancedIfPos (-3))) fuel2 (FlatVMState.init 280) = some vm2 ∧
      vm2.regs 1 = 11 ∧ vm2.regs 2 = 7 ∧ vm2.regs 3 = 19 ∧ vm2.regs 4 = -8 ∧
      vm2.peakSp ≤ 280 ∧ vm2.mem.sp = 0 ∧ vm2.mem.frames = []) := by
  have hb : staticStackBudget (witnessProgUnbalancedIfPos 5) = 280 := by decide
  have ⟨st1, vm1, fuel1, hev1, _, hrun1, hregs1, _, hpk1, _, hfr1, hsp1⟩ :=
    certified_flat_compilation_master (witnessProgUnbalancedIfPos 5) SrcCtx.empty 280
      (witnessProgUnbalancedIfPos_wf 5) (by decide) (by decide)
  have hsrc1 : st1.regs 1 = 44 ∧ st1.regs 2 = 7 ∧ st1.regs 3 = 19 ∧ st1.regs 4 = 25 := by
    have h0 : (match evalSrc SrcState.init (witnessProgUnbalancedIfPos 5) with
      | some s => (s.regs 1 == 44) && (s.regs 2 == 7) && (s.regs 3 == 19) && (s.regs 4 == 25)
      | none => false) = true := by decide
    rw [hev1] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨h0.1.1.1, h0.1.1.2, h0.1.2, h0.2⟩
  have ⟨st2, vm2, fuel2, hev2, _, hrun2, hregs2, _, hpk2, _, hfr2, hsp2⟩ :=
    certified_flat_compilation_master (witnessProgUnbalancedIfPos (-3)) SrcCtx.empty 280
      (witnessProgUnbalancedIfPos_wf (-3)) (by decide) (by decide)
  have hsrc2 : st2.regs 1 = 11 ∧ st2.regs 2 = 7 ∧ st2.regs 3 = 19 ∧ st2.regs 4 = -8 := by
    have h0 : (match evalSrc SrcState.init (witnessProgUnbalancedIfPos (-3)) with
      | some s => (s.regs 1 == 11) && (s.regs 2 == 7) && (s.regs 3 == 19) && (s.regs 4 == -8)
      | none => false) = true := by decide
    rw [hev2] at h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    exact ⟨h0.1.1.1, h0.1.1.2, h0.1.2, h0.2⟩
  exact ⟨hb,
    ⟨vm1, fuel1, hrun1, (hregs1 1).trans hsrc1.1, (hregs1 2).trans hsrc1.2.1,
      (hregs1 3).trans hsrc1.2.2.1, (hregs1 4).trans hsrc1.2.2.2, hpk1, hsp1, hfr1⟩,
    ⟨vm2, fuel2, hrun2, (hregs2 1).trans hsrc2.1, (hregs2 2).trans hsrc2.2.1,
      (hregs2 3).trans hsrc2.2.2.1, (hregs2 4).trans hsrc2.2.2.2, hpk2, hsp2, hfr2⟩⟩

end ZcvidCertifiedFlatComp

-- ============================================================================
-- SECTION 6: Exhaustive `#print axioms` Audit of All Public Theorems
--            (Must contain ZERO `sorryAx` and ONLY standard Lean axioms)
-- ============================================================================

#print axioms ZcvidCertifiedFlatComp.fitsI64Bool_iff
#print axioms ZcvidCertifiedFlatComp.alignUp_ge
#print axioms ZcvidCertifiedFlatComp.alignUp_mod_zero
#print axioms ZcvidCertifiedFlatComp.alignUp_mono
#print axioms ZcvidCertifiedFlatComp.alignUp_id_of_mod
#print axioms ZcvidCertifiedFlatComp.encodeU32LE_length
#print axioms ZcvidCertifiedFlatComp.encodeU32LE_bytes_lt
#print axioms ZcvidCertifiedFlatComp.decodeU32LE_encodeU32LE
#print axioms ZcvidCertifiedFlatComp.encodeI32LE_length
#print axioms ZcvidCertifiedFlatComp.encodeI32LE_bytes_lt
#print axioms ZcvidCertifiedFlatComp.decodeI32LE_encodeI32LE
#print axioms ZcvidCertifiedFlatComp.encodeU64LE_length
#print axioms ZcvidCertifiedFlatComp.encodeU64LE_bytes_lt
#print axioms ZcvidCertifiedFlatComp.decodeU64LE_encodeU64LE
#print axioms ZcvidCertifiedFlatComp.encodeI64LE_length
#print axioms ZcvidCertifiedFlatComp.encodeI64LE_bytes_lt
#print axioms ZcvidCertifiedFlatComp.decodeI64LE_encodeI64LE
#print axioms ZcvidCertifiedFlatComp.encodeByteRel_fits_i32
#print axioms ZcvidCertifiedFlatComp.encodeByteRel_some_ne_null
#print axioms ZcvidCertifiedFlatComp.decodeByteRel_encodeByteRel
#print axioms ZcvidCertifiedFlatComp.byteRel_relocation_invariant
#print axioms ZcvidCertifiedFlatComp.readBytes_length
#print axioms ZcvidCertifiedFlatComp.readBytes_append
#print axioms ZcvidCertifiedFlatComp.readBytes_congr
#print axioms ZcvidCertifiedFlatComp.writeBytes_outside
#print axioms ZcvidCertifiedFlatComp.readBytes_writeBytes_same
#print axioms ZcvidCertifiedFlatComp.readBytes_writeBytes_disjoint
#print axioms ZcvidCertifiedFlatComp.writeBytes_bytes_lt
#print axioms ZcvidCertifiedFlatComp.readBytes_memcpyBytes_same
#print axioms ZcvidCertifiedFlatComp.writeBytes_append
#print axioms ZcvidCertifiedFlatComp.stampMeta_inside
#print axioms ZcvidCertifiedFlatComp.stampMeta_outside
#print axioms ZcvidCertifiedFlatComp.revokeRange_inside
#print axioms ZcvidCertifiedFlatComp.revokeRange_outside
#print axioms ZcvidCertifiedFlatComp.framesWF_mono
#print axioms ZcvidCertifiedFlatComp.frameBaseOf_some_lt
#print axioms ZcvidCertifiedFlatComp.frameBaseOf_head
#print axioms ZcvidCertifiedFlatComp.frameBaseOf_cons_of_lt
#print axioms ZcvidCertifiedFlatComp.frameUpperOf_le_upper
#print axioms ZcvidCertifiedFlatComp.frameUpperOf_cons_of_lt
#print axioms ZcvidCertifiedFlatComp.frameUpperOf_mono_head
#print axioms ZcvidCertifiedFlatComp.flatMem_init_wf
#print axioms ZcvidCertifiedFlatComp.safeTypedInRegion_to_access
#print axioms ZcvidCertifiedFlatComp.encodeFrameHdr_length
#print axioms ZcvidCertifiedFlatComp.encodeFrameHdr_bytes_lt
#print axioms ZcvidCertifiedFlatComp.flatPushFrame_wf
#print axioms ZcvidCertifiedFlatComp.flatPopFrame_wf
#print axioms ZcvidCertifiedFlatComp.flatAllocObj_wf
#print axioms ZcvidCertifiedFlatComp.flatUpdateObjBytes_wf
#print axioms ZcvidCertifiedFlatComp.safeTypedInRegion_preserve
#print axioms ZcvidCertifiedFlatComp.uaf_rejected_after_pop
#print axioms ZcvidCertifiedFlatComp.strict_aliasing_punning_rejected
#print axioms ZcvidCertifiedFlatComp.misaligned_access_rejected
#print axioms ZcvidCertifiedFlatComp.stack_overflow_alloc_rejected
#print axioms ZcvidCertifiedFlatComp.checkSpanMeta_iff
#print axioms ZcvidCertifiedFlatComp.checkSafeAccess_iff
#print axioms ZcvidCertifiedFlatComp.readBytes_subslice_append5
#print axioms ZcvidCertifiedFlatComp.HTree.nodeCount_pos
#print axioms ZcvidCertifiedFlatComp.encodeTreeNode_length
#print axioms ZcvidCertifiedFlatComp.encodeTreeNode_bytes_lt
#print axioms ZcvidCertifiedFlatComp.representsTree_bounds
#print axioms ZcvidCertifiedFlatComp.representsTree_preserve
#print axioms ZcvidCertifiedFlatComp.emitTreeFlat_correct
#print axioms ZcvidCertifiedFlatComp.flatTreeMapEval_sound
#print axioms ZcvidCertifiedFlatComp.representsTree_relocate_shift
#print axioms ZcvidCertifiedFlatComp.HClos.nodeCount_pos
#print axioms ZcvidCertifiedFlatComp.encodeCloRec_length
#print axioms ZcvidCertifiedFlatComp.encodeCloRec_bytes_lt
#print axioms ZcvidCertifiedFlatComp.representsClos_bounds
#print axioms ZcvidCertifiedFlatComp.representsClos_preserve
#print axioms ZcvidCertifiedFlatComp.emitClosFlat_correct
#print axioms ZcvidCertifiedFlatComp.flatEvalClos_sound
#print axioms ZcvidCertifiedFlatComp.flatTreeMapClosEval_sound
#print axioms ZcvidCertifiedFlatComp.gReach_lt
#print axioms ZcvidCertifiedFlatComp.sumInd_congr
#print axioms ZcvidCertifiedFlatComp.sumInd_false
#print axioms ZcvidCertifiedFlatComp.sumInd_set_true
#print axioms ZcvidCertifiedFlatComp.absSchorrWaite_master
#print axioms ZcvidCertifiedFlatComp.encodeGraphNode_length
#print axioms ZcvidCertifiedFlatComp.encodeGraphNode_bytes_lt
#print axioms ZcvidCertifiedFlatComp.representsSwGraph_preserve
#print axioms ZcvidCertifiedFlatComp.emitGraphFlat_correct
#print axioms ZcvidCertifiedFlatComp.safeTypedInRegion_rid_lt
#print axioms ZcvidCertifiedFlatComp.flatSwStep_refines_absSwStep
#print axioms ZcvidCertifiedFlatComp.flatGraphMapReachSum_sound_and_bit_exact_restore
#print axioms ZcvidCertifiedFlatComp.representsSwGraph_relocate_shift
#print axioms ZcvidCertifiedFlatComp.ctxBounded_empty
#print axioms ZcvidCertifiedFlatComp.ctxBounded_mono
#print axioms ZcvidCertifiedFlatComp.srcWF_preserves_ctxBounded
#print axioms ZcvidCertifiedFlatComp.region_escape_rejected_by_SrcWF
#print axioms ZcvidCertifiedFlatComp.progBudget_net_le_hwm
#print axioms ZcvidCertifiedFlatComp.sequential_regions_reuse_stack
#print axioms ZcvidCertifiedFlatComp.execSafe_trans
#print axioms ZcvidCertifiedFlatComp.execSafe_end_wf
#print axioms ZcvidCertifiedFlatComp.execSafe_mono
#print axioms ZcvidCertifiedFlatComp.execSafe_implies_runVM
#print axioms ZcvidCertifiedFlatComp.compileProg_forward_simulation
#print axioms ZcvidCertifiedFlatComp.certified_flat_compilation_master
#print axioms ZcvidCertifiedFlatComp.briques_1_to_5_complete_heapless_soundness
#print axioms ZcvidCertifiedFlatComp.witnessTree_i64Safe
#print axioms ZcvidCertifiedFlatComp.witnessClos_i64Safe
#print axioms ZcvidCertifiedFlatComp.witnessCyclicGraph_wf
#print axioms ZcvidCertifiedFlatComp.witnessProgTreeClos_wf
#print axioms ZcvidCertifiedFlatComp.witnessProgCyclicGraph_wf
#print axioms ZcvidCertifiedFlatComp.witnessProgReuse_wf
#print axioms ZcvidCertifiedFlatComp.witness_tree_eval_exact
#print axioms ZcvidCertifiedFlatComp.witness_cyclic_graph_exact
#print axioms ZcvidCertifiedFlatComp.witness_budgets_and_reuse_exact
#print axioms ZcvidCertifiedFlatComp.witness_flat_vm_tree_clos_exact
#print axioms ZcvidCertifiedFlatComp.witness_flat_vm_cyclic_graph_exact
#print axioms ZcvidCertifiedFlatComp.witness_flat_vm_reuse_exact
#print axioms ZcvidCertifiedFlatComp.witness_flat_vm_sharp_oom_at_248
#print axioms ZcvidCertifiedFlatComp.witnessProgUnbalancedIfPos_wf
#print axioms ZcvidCertifiedFlatComp.ifPos_branch_slot_escape_rejected_by_SrcWF
#print axioms ZcvidCertifiedFlatComp.witness_flat_vm_unbalanced_ifPos_both_branches

