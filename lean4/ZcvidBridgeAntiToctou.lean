/-!
# ZcvidBridgeAntiToctou.lean — ZC Milestone 2 Cross-Process SHM Bridge Formal Proofs
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies the 5 security & correctness invariants implemented in
`csrc/zcvid_bridge_shm.h`:

1. **Split-Page MMU RO/RW Isolation (`split_page_mm_isolation`, `split_page_mm_isolation_trace`)**:
   - Consumer writes restricted to `ConsumerPage` leave `ProducerPage` completely unchanged,
     and Producer writes restricted to `ProducerPage` leave `ConsumerPage` completely unchanged.
   - Hardware MMU write-permission matrix denies cross-page writes in both directions.
2. **Anti-TOCTOU Copy-Once Immunity (`copy_once_immune_to_toctou`, `copy_once_immune_to_toctou_trace`)**:
   - Given a read-once private snapshot `priv := readShm shm`, if `validate priv = true`,
     then for ANY subsequent hostile SHM state `shm'` (or arbitrary trace of hostile mutations),
     `validate priv = true` still holds and consumer reads from `priv` never observe `shm'`.
3. **Zero-Copy Sealed `memfd` Immutability (`sealed_memfd_immutable_zero_copy`, `sealed_memfd_trace_immutable`)**:
   - Once `F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL` is set (`sealed = true`),
     every write/resize attempt is identity, so repeated zero-copy reads return identical bytes.
4. **Untrusted Ring Index Sanitization (`untrusted_ring_index_sanitized_no_oob`, `untrusted_u64_wrap_sanitized_no_oob`)**:
   - For ANY hostile `prodHead : Nat`, `consTail : Nat`, `cap : Nat` (power-of-2 > 0), and `k : Nat`,
     clamping `avail := min (prodHead - consTail) cap` and `slot := (consTail + k) % cap`
     guarantees `slot < cap` and `avail ≤ cap` (0 OOB access possible).
5. **Wire Frame Encode/Validate Roundtrip & Tamper Rejection (`frame_encode_validate_roundtrip`, `tampered_frame_rejected`)**:
   - Valid `ZcBridgeMsgHdr` framing (`magic = 0x5A434252`, matching `schemaVersion`,
     `payloadLen ≤ maxPayload`, matching FNV-1a-64 tag) always passes validation.
   - Any corrupted magic, schema version, out-of-bounds length, or mismatched integrity tag
     is deterministically rejected.
-/

namespace ZcvidBridgeAntiToctou

/-! ## Section 1: Split-Page MMU RO/RW Isolation -/

/-- The two OS-page-aligned regions in a split-page bridge channel. -/
inductive PageId where
  | producerPage
  | consumerPage
  deriving DecidableEq, Repr

/-- The two hardware-isolated endpoint roles. -/
inductive EndpointRole where
  | producer
  | consumer
  deriving DecidableEq, Repr

/-- Hardware MMU write permission matrix (PROT_READ|PROT_WRITE vs PROT_READ). -/
def mmuCanWrite (role : EndpointRole) (page : PageId) : Bool :=
  match role, page with
  | .producer, .producerPage => true
  | .producer, .consumerPage => false
  | .consumer, .producerPage => false
  | .consumer, .consumerPage => true

/-- Hardware MMU read permission matrix (both sides may read both pages). -/
def mmuCanRead (_role : EndpointRole) (_page : PageId) : Bool :=
  true

/-- Split-page physical memory state with disjoint OS-page mappings. -/
structure SplitPageMem where
  prodPage : Nat → UInt8
  consPage : Nat → UInt8

/-- MMU-checked write operation: silently faults / is a no-op if write permission is denied. -/
def mmuWrite (role : EndpointRole) (page : PageId) (off : Nat) (val : UInt8)
    (mem : SplitPageMem) : SplitPageMem :=
  if mmuCanWrite role page then
    match page with
    | .producerPage =>
      { mem with prodPage := fun i => if i == off then val else mem.prodPage i }
    | .consumerPage =>
      { mem with consPage := fun i => if i == off then val else mem.consPage i }
  else
    mem

/-- Convenience: a consumer write targeting the consumer page. -/
def consumerWrite (off : Nat) (val : UInt8) (mem : SplitPageMem) : SplitPageMem :=
  mmuWrite .consumer .consumerPage off val mem

/-- Convenience: a producer write targeting the producer page. -/
def producerWrite (off : Nat) (val : UInt8) (mem : SplitPageMem) : SplitPageMem :=
  mmuWrite .producer .producerPage off val mem

theorem mmu_cross_page_write_denied :
    mmuCanWrite .producer .consumerPage = false ∧
    mmuCanWrite .consumer .producerPage = false := by
  exact ⟨rfl, rfl⟩

/-- Consumer writes (to ANY page, under MMU enforcement) leave `prodPage` completely unchanged. -/
theorem consumer_mmu_write_preserves_prodPage (page : PageId) (off : Nat) (val : UInt8)
    (mem : SplitPageMem) :
    (mmuWrite .consumer page off val mem).prodPage = mem.prodPage := by
  cases page <;> rfl

/-- Producer writes (to ANY page, under MMU enforcement) leave `consPage` completely unchanged. -/
theorem producer_mmu_write_preserves_consPage (page : PageId) (off : Nat) (val : UInt8)
    (mem : SplitPageMem) :
    (mmuWrite .producer page off val mem).consPage = mem.consPage := by
  cases page <;> rfl

/-- Theorem 1: Split-Page MMU RO/RW Isolation (both directions). -/
theorem split_page_mm_isolation (mem : SplitPageMem) (off1 off2 : Nat)
    (val1 val2 : UInt8) (p1 p2 : PageId) :
    (mmuWrite .consumer p1 off1 val1 mem).prodPage = mem.prodPage ∧
    (mmuWrite .producer p2 off2 val2 mem).consPage = mem.consPage := by
  exact ⟨consumer_mmu_write_preserves_prodPage p1 off1 val1 mem,
         producer_mmu_write_preserves_consPage p2 off2 val2 mem⟩

/-- Multi-step sequence of MMU-enforced writes by a given role. -/
def applyRoleWrites (role : EndpointRole) (ops : List (PageId × Nat × UInt8))
    (mem : SplitPageMem) : SplitPageMem :=
  match ops with
  | [] => mem
  | (page, off, val) :: rest =>
    applyRoleWrites role rest (mmuWrite role page off val mem)

/-- Multi-step Split-Page Isolation: arbitrary traces of consumer writes never modify `prodPage`,
    and arbitrary traces of producer writes never modify `consPage`. -/
theorem split_page_mm_isolation_trace (mem : SplitPageMem)
    (consOps prodOps : List (PageId × Nat × UInt8)) :
    (applyRoleWrites .consumer consOps mem).prodPage = mem.prodPage ∧
    (applyRoleWrites .producer prodOps mem).consPage = mem.consPage := by
  constructor
  · induction consOps generalizing mem with
    | nil => rfl
    | cons op rest ih =>
      rcases op with ⟨page, off, val⟩
      simp only [applyRoleWrites]
      rw [ih (mmuWrite .consumer page off val mem)]
      exact consumer_mmu_write_preserves_prodPage page off val mem
  · induction prodOps generalizing mem with
    | nil => rfl
    | cons op rest ih =>
      rcases op with ⟨page, off, val⟩
      simp only [applyRoleWrites]
      rw [ih (mmuWrite .producer page off val mem)]
      exact producer_mmu_write_preserves_consPage page off val mem

/-! ## Section 2: Anti-TOCTOU Read-Once / Copy-Once Immunity -/

/-- Abstract shared-memory snapshot and private non-shared consumer slab. -/
structure ShmChannelState (S : Type) where
  shm  : S
  priv : S

/-- Step 1 (Read-Once / Copy-Once): consumer snapshots shared memory into private slab. -/
def copyOnce {S : Type} (readShm : S → S) (st : ShmChannelState S) : ShmChannelState S :=
  { st with priv := readShm st.shm }

/-- Hostile peer mutates shared memory arbitrarily; private non-shared memory is untouched. -/
def hostileMutateShm {S : Type} (st : ShmChannelState S) (shm' : S) : ShmChannelState S :=
  { st with shm := shm' }

/-- Consumer reads strictly from its private copy (never re-fetches `shm`). -/
def consumePrivate {S R : Type} (decode : S → R) (st : ShmChannelState S) : R :=
  decode st.priv

/-- Theorem 2: Copy-Once Anti-TOCTOU Immunity.
    Given a read-once snapshot `priv := readShm shm`, if `validate priv = true`,
    then for ANY subsequent hostile SHM state `shm'`, validation still holds on the
    post-attack state and any consumer observation `decode` is invariant to `shm'`. -/
theorem copy_once_immune_to_toctou {S R : Type}
    (readShm : S → S)
    (validate : S → Bool)
    (decode : S → R)
    (shm shm' : S)
    (initPriv : S)
    (hValid : validate (readShm shm) = true) :
    let st1 := copyOnce readShm { shm := shm, priv := initPriv }
    let st2 := hostileMutateShm st1 shm'
    validate st2.priv = true ∧
    consumePrivate decode st2 = decode (readShm shm) := by
  exact ⟨hValid, rfl⟩

/-- Apply an arbitrary finite sequence of hostile SHM mutations after copy-once. -/
def applyHostileMutations {S : Type} (st : ShmChannelState S) (muts : List S) :
    ShmChannelState S :=
  match muts with
  | [] => st
  | shm' :: rest => applyHostileMutations (hostileMutateShm st shm') rest

theorem copy_once_immune_to_toctou_trace {S R : Type}
    (readShm : S → S)
    (validate : S → Bool)
    (decode : S → R)
    (shm : S)
    (initPriv : S)
    (muts : List S)
    (hValid : validate (readShm shm) = true) :
    let st1 := copyOnce readShm { shm := shm, priv := initPriv }
    let stFinal := applyHostileMutations st1 muts
    validate stFinal.priv = true ∧
    consumePrivate decode stFinal = decode (readShm shm) := by
  have hPriv : ∀ (s : ShmChannelState S) (ms : List S),
      (applyHostileMutations s ms).priv = s.priv := by
    intro s ms
    induction ms generalizing s with
    | nil => rfl
    | cons m rest ih =>
      simp only [applyHostileMutations]
      exact ih (hostileMutateShm s m)
  dsimp only [consumePrivate]
  rw [hPriv (copyOnce readShm { shm := shm, priv := initPriv }) muts]
  exact ⟨hValid, rfl⟩

/-! ## Section 3: Zero-Copy Sealed `memfd` Immutability -/

/-- Kernel `memfd` object modeled with bytes, length, and 4-seal flag
    (`F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL`). -/
structure MemfdObj where
  bytes  : Nat → UInt8
  len    : Nat
  sealed : Bool

/-- Apply all 4 immutability seals. -/
def sealMemfd (m : MemfdObj) : MemfdObj :=
  { m with sealed := true }

/-- Kernel `write()` on memfd: rejected (`-EPERM`, state unchanged) if sealed. -/
def writeIfUnsealed (m : MemfdObj) (off : Nat) (val : UInt8) : MemfdObj :=
  if m.sealed then m
  else { m with bytes := fun i => if i == off then val else m.bytes i }

/-- Kernel `ftruncate()` on memfd: rejected (`-EPERM`, state unchanged) if sealed. -/
def resizeIfUnsealed (m : MemfdObj) (newLen : Nat) : MemfdObj :=
  if m.sealed then m
  else { m with len := newLen }

/-- Zero-copy `PROT_READ` load directly from the sealed memfd mapping. -/
def readZeroCopy (m : MemfdObj) (off : Nat) : UInt8 :=
  m.bytes off

/-- Theorem 3: Once `sealed = true`, any write or resize attempt is identity, so
    repeated zero-copy reads always observe identical bytes and identical length. -/
theorem sealed_memfd_immutable_zero_copy (m : MemfdObj)
    (hSealed : m.sealed = true) (off newLen readIdx : Nat) (val : UInt8) :
    writeIfUnsealed m off val = m ∧
    resizeIfUnsealed m newLen = m ∧
    readZeroCopy (writeIfUnsealed m off val) readIdx = readZeroCopy m readIdx := by
  simp [writeIfUnsealed, resizeIfUnsealed, readZeroCopy, hSealed]

/-- Operations a hostile peer might attempt on a shared memfd fd. -/
inductive MemfdOp where
  | writeByte (off : Nat) (val : UInt8)
  | resize (newLen : Nat)

def applyMemfdOps (m : MemfdObj) (ops : List MemfdOp) : MemfdObj :=
  match ops with
  | [] => m
  | .writeByte off val :: rest => applyMemfdOps (writeIfUnsealed m off val) rest
  | .resize newLen :: rest => applyMemfdOps (resizeIfUnsealed m newLen) rest

theorem sealed_memfd_trace_immutable (m : MemfdObj)
    (hSealed : m.sealed = true) (ops : List MemfdOp) (readIdx : Nat) :
    applyMemfdOps m ops = m ∧
    readZeroCopy (applyMemfdOps m ops) readIdx = readZeroCopy m readIdx := by
  have hEq : applyMemfdOps m ops = m := by
    induction ops with
    | nil => rfl
    | cons op rest ih =>
      cases op with
      | writeByte off val =>
        simp only [applyMemfdOps, writeIfUnsealed, hSealed, ite_true]
        exact ih
      | resize newLen =>
        simp only [applyMemfdOps, resizeIfUnsealed, hSealed, ite_true]
        exact ih
  exact ⟨hEq, by rw [hEq]⟩

/-! ## Section 4: Untrusted Ring Index Sanitization (Zero OOB) -/

/-- Local register clamping of untrusted producer availability. -/
def sanitizedAvail (prodHead consTail cap : Nat) : Nat :=
  min (prodHead - consTail) cap

/-- Local modular slot index from consumer's trusted tail. -/
def sanitizedSlot (consTail k cap : Nat) : Nat :=
  (consTail + k) % cap

/-- Power-of-two capacity predicate (`cap = 2^p`, with `p ≥ 1`). -/
def isPow2Cap (cap : Nat) : Prop :=
  ∃ p : Nat, p ≥ 1 ∧ cap = 2 ^ p

theorem pow2_cap_pos {cap : Nat} (hPow2 : isPow2Cap cap) : cap > 0 := by
  rcases hPow2 with ⟨p, _hp, hEq⟩
  rw [hEq]
  exact Nat.two_pow_pos p

/-- Theorem 4: Untrusted Ring Index Sanitization Guarantees Zero OOB.
    For ANY hostile `prodHead : Nat`, `consTail : Nat`, `cap : Nat` (power-of-2 > 0),
    and offset `k : Nat`, `slot < cap` and `avail ≤ cap`. -/
theorem untrusted_ring_index_sanitized_no_oob
    (prodHead consTail cap k : Nat)
    (hCap : isPow2Cap cap) :
    sanitizedSlot consTail k cap < cap ∧
    sanitizedAvail prodHead consTail cap ≤ cap := by
  have hPos : cap > 0 := pow2_cap_pos hCap
  constructor
  · exact Nat.mod_lt (consTail + k) hPos
  · unfold sanitizedAvail
    exact Nat.min_le_right (prodHead - consTail) cap

/-- Unsigned 64-bit wraparound variant matching C11 `uint64_t diff = raw_head - cons_tail`. -/
def sanitizedAvailU64 (rawHead consTail cap : Nat) : Nat :=
  let m := 2 ^ 64
  let diff := (rawHead % m + m - consTail % m) % m
  min diff cap

theorem untrusted_u64_wrap_sanitized_no_oob
    (rawHead consTail cap k : Nat)
    (hCap : isPow2Cap cap) :
    sanitizedSlot consTail k cap < cap ∧
    sanitizedAvailU64 rawHead consTail cap ≤ cap := by
  have hPos : cap > 0 := pow2_cap_pos hCap
  constructor
  · exact Nat.mod_lt (consTail + k) hPos
  · unfold sanitizedAvailU64
    exact Nat.min_le_right _ cap

/-! ## Section 5: 32-Byte Wire Frame Roundtrip & Tamper Rejection -/

def ZC_BRIDGE_HDR_MAGIC : UInt32 := 0x5A434252
def ZC_BRIDGE_FNV1A_OFFSET : UInt64 := 0xCBF29CE484222325
def ZC_BRIDGE_FNV1A_PRIME : UInt64 := 0x00000100000001B3

/-- Concrete 64-bit FNV-1a update matching `zc_bridge_fnv1a_update` in C11. -/
def fnv1aUpdate (h : UInt64) (bs : List UInt8) : UInt64 :=
  bs.foldl (fun acc b => (acc ^^^ b.toUInt64) * ZC_BRIDGE_FNV1A_PRIME) h

/-- Canonical little-endian serialization of `UInt16`, `UInt32`, `UInt64`. -/
def u16ToLeBytes (x : UInt16) : List UInt8 :=
  [ x.toUInt8, (x >>> 8).toUInt8 ]

def u32ToLeBytes (x : UInt32) : List UInt8 :=
  [ x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8 ]

def u64ToLeBytes (x : UInt64) : List UInt8 :=
  [ x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
    (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8 ]

/-- Wire frame matching `ZcBridgeMsgHdr` (32 bytes) + payload byte slice. -/
structure WireFrame where
  magic         : UInt32
  schemaVersion : UInt16
  flags         : UInt16
  msgType       : UInt32
  payloadLen    : UInt32
  seq           : UInt64
  payloadTag    : UInt64
  payload       : List UInt8

/-- Exact 24-byte LE header prefix + payload FNV-1a-64 tag matching `zc_bridge_compute_tag`. -/
def computeFrameTag (magic : UInt32) (schemaVersion flags : UInt16)
    (msgType payloadLen : UInt32) (seq : UInt64) (payload : List UInt8) : UInt64 :=
  let hdrPrefix : List UInt8 :=
    u32ToLeBytes magic ++
    u16ToLeBytes schemaVersion ++
    u16ToLeBytes flags ++
    u32ToLeBytes msgType ++
    u32ToLeBytes payloadLen ++
    u64ToLeBytes seq
  fnv1aUpdate (fnv1aUpdate ZC_BRIDGE_FNV1A_OFFSET hdrPrefix) payload

/-- Producer frame encoder (matches `zc_bridge_send` in `SHM_UNTRUSTED` mode). -/
def encodeFrame (schemaVersion flags : UInt16) (msgType : UInt32)
    (seq : UInt64) (payload : List UInt8) : WireFrame :=
  let plen : UInt32 := UInt32.ofNat payload.length
  let tag := computeFrameTag ZC_BRIDGE_HDR_MAGIC schemaVersion flags msgType plen seq payload
  { magic := ZC_BRIDGE_HDR_MAGIC
    schemaVersion := schemaVersion
    flags := flags
    msgType := msgType
    payloadLen := plen
    seq := seq
    payloadTag := tag
    payload := payload }

/-- Consumer frame validator (matches `zc_bridge_recv_untrusted` on private copy). -/
def validateFrame (expectedSchema : UInt16) (maxPayload : UInt32) (f : WireFrame) : Bool :=
  (f.magic == ZC_BRIDGE_HDR_MAGIC) &&
  (f.schemaVersion == expectedSchema) &&
  (Nat.ble f.payloadLen.toNat maxPayload.toNat) &&
  (f.payloadLen.toNat == f.payload.length) &&
  (f.payloadTag == computeFrameTag f.magic f.schemaVersion f.flags
                                   f.msgType f.payloadLen f.seq f.payload)

/-- Theorem 5a: Validly encoded frames within `maxPayload` always pass validation. -/
theorem frame_encode_validate_roundtrip
    (schemaVersion flags : UInt16)
    (msgType maxPayload : UInt32)
    (seq : UInt64)
    (payload : List UInt8)
    (hLen : payload.length ≤ maxPayload.toNat) :
    validateFrame schemaVersion maxPayload
      (encodeFrame schemaVersion flags msgType seq payload) = true := by
  have hBound : payload.length < UInt32.size := by
    have hMax : maxPayload.toNat < UInt32.size := maxPayload.toFin.isLt
    omega
  have hToNat : (UInt32.ofNat payload.length).toNat = payload.length := by
    simp [Nat.mod_eq_of_lt hBound]
  unfold validateFrame encodeFrame
  simp [hToNat, hLen]

/-- Theorem 5b: Any frame with corrupted magic, schema version, out-of-bounds length,
    length mismatch, or invalid integrity tag is deterministically rejected. -/
theorem tampered_frame_rejected
    (expectedSchema : UInt16)
    (maxPayload : UInt32)
    (f : WireFrame)
    (hBad : f.magic ≠ ZC_BRIDGE_HDR_MAGIC ∨
            f.schemaVersion ≠ expectedSchema ∨
            f.payloadLen.toNat > maxPayload.toNat ∨
            f.payloadLen.toNat ≠ f.payload.length ∨
            f.payloadTag ≠ computeFrameTag f.magic f.schemaVersion f.flags
                                           f.msgType f.payloadLen f.seq f.payload) :
    validateFrame expectedSchema maxPayload f = false := by
  unfold validateFrame
  rcases hBad with hMagic | hSchema | hLen | hLenEq | hTag
  · have hF : (f.magic == ZC_BRIDGE_HDR_MAGIC) = false := beq_false_of_ne hMagic
    simp [hF]
  · have hF : (f.schemaVersion == expectedSchema) = false := beq_false_of_ne hSchema
    simp [hF]
  · have hF : Nat.ble f.payloadLen.toNat maxPayload.toNat = false := by
      by_cases h : Nat.ble f.payloadLen.toNat maxPayload.toNat = true
      · have hle : f.payloadLen.toNat ≤ maxPayload.toNat := Nat.ble_eq.mp h
        omega
      · cases hVal : Nat.ble f.payloadLen.toNat maxPayload.toNat
        · rfl
        · exact absurd hVal h
    simp [hF]
  · have hF : (f.payloadLen.toNat == f.payload.length) = false := beq_false_of_ne hLenEq
    simp [hF]
  · have hF : (f.payloadTag == computeFrameTag f.magic f.schemaVersion f.flags
                                               f.msgType f.payloadLen f.seq f.payload) = false :=
      beq_false_of_ne hTag
    simp [hF]

/-- Concrete witness: flipping a single byte in a valid encoded payload invalidates
    the 64-bit FNV-1a tag and is rejected by `validateFrame`. -/
theorem concrete_payload_bitflip_rejected :
    let orig := encodeFrame 1 2 42 7 [0x41, 0x42, 0x43, 0x44]
    let tampered := { orig with payload := [0x41, 0x42, 0x43, 0x45] }
    validateFrame 1 64 orig = true ∧ validateFrame 1 64 tampered = false := by
  decide

/-! ## Section 6: Fused Single-Pass Read-Once + Tag Equivalence -/

/-- Two-pass reference: first copy every byte from shared memory, then fold tag. -/
def copyOnceBytes (bs : List UInt8) : List UInt8 :=
  bs.map id

/-- Fused single-pass read-once + fold (reads each byte once, writes private copy & updates tag). -/
def fusedReadAndFoldAux {α : Type} (step : α → UInt8 → α)
    (bs : List UInt8) (accPrivRev : List UInt8) (accTag : α) : List UInt8 × α :=
  match bs with
  | [] => (accPrivRev.reverse, accTag)
  | b :: rest => fusedReadAndFoldAux step rest (b :: accPrivRev) (step accTag b)

def fusedReadAndFold {α : Type} (step : α → UInt8 → α) (init : α)
    (bs : List UInt8) : List UInt8 × α :=
  fusedReadAndFoldAux step bs [] init

private theorem fusedReadAndFoldAux_spec {α : Type} (step : α → UInt8 → α)
    (bs accPrivRev : List UInt8) (accTag : α) :
    fusedReadAndFoldAux step bs accPrivRev accTag =
      (accPrivRev.reverse ++ bs, bs.foldl step accTag) := by
  induction bs generalizing accPrivRev accTag with
  | nil =>
    simp [fusedReadAndFoldAux]
  | cons b rest ih =>
    simp only [fusedReadAndFoldAux, List.foldl]
    rw [ih (b :: accPrivRev) (step accTag b)]
    simp [List.reverse_cons, List.append_assoc]

/-- Theorem 6: Fused single-pass read-once + tag computation is bit-for-bit identical
    to two-pass copy-once followed by separate tag pass (for both FNV-1a and PolyMAC). -/
theorem fused_read_once_tag_equiv_two_pass {α : Type}
    (step : α → UInt8 → α) (init : α) (bs : List UInt8) :
    fusedReadAndFold step init bs =
      (copyOnceBytes bs, (copyOnceBytes bs).foldl step init) := by
  unfold fusedReadAndFold copyOnceBytes
  rw [fusedReadAndFoldAux_spec]
  simp

/-! ## Section 7: Keyed Dual-RNS PolyMAC Tamper Sensitivity over Prime Modulus -/

/-- Single-lane Horner polynomial MAC evaluation modulo `P` matching C11/Rust `zc_bridge_compute_polymac`. -/
def polyEvalMod (P k init : Nat) (bs : List Nat) : Nat :=
  bs.foldl (fun acc b => (acc * k + b + 1) % P) init

/-- Prime zero-divisor property (Euclid's lemma for prime modulus `P > 1`). -/
def isPrimeMod (P : Nat) : Prop :=
  P > 1 ∧ ∀ a b : Nat, (a * b) % P = 0 → a % P = 0 ∨ b % P = 0

private theorem mul_sub_mod_zero (P a b k : Nat) (hLe : a ≤ b)
    (hEq : (a * k) % P = (b * k) % P) :
    ((b - a) * k) % P = 0 := by
  have hSplit : b * k = (b - a) * k + a * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hLe]
  have h1 : ((b - a) * k + a * k) % P = (a * k) % P := by
    rw [← hSplit, hEq]
  have h2 : (((b - a) * k) % P + (a * k) % P) % P = (a * k) % P := by
    rw [← Nat.add_mod, h1]
  by_cases hP : P = 0
  · subst hP
    simp at hEq
    rw [hSplit] at hEq
    omega
  · have hPos : P > 0 := Nat.pos_of_ne_zero hP
    have hModA : (a * k) % P < P := Nat.mod_lt _ hPos
    have hModD : ((b - a) * k) % P < P := Nat.mod_lt _ hPos
    by_cases hSum : ((b - a) * k) % P + (a * k) % P < P
    · rw [Nat.mod_eq_of_lt hSum] at h2
      omega
    · have hGe : P ≤ ((b - a) * k) % P + (a * k) % P := by omega
      have hSubLt : ((b - a) * k) % P + (a * k) % P - P < P := by omega
      have hSubEq : (((b - a) * k) % P + (a * k) % P) % P =
                    ((b - a) * k) % P + (a * k) % P - P := by
        rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hSubLt]
      omega

private theorem polyEvalMod_step_injective (P k h1 h2 b : Nat)
    (hPrime : isPrimeMod P)
    (hk : k % P ≠ 0)
    (hNe : h1 % P ≠ h2 % P) :
    ((h1 * k + b + 1) % P) % P ≠ ((h2 * k + b + 1) % P) % P := by
  intro hEq
  have hPos : P > 0 := by have := hPrime.1; omega
  rw [Nat.mod_mod, Nat.mod_mod] at hEq
  have hMulEq : (h1 * k) % P = (h2 * k) % P := by
    have hAdd1 : (h1 * k + b + 1) % P = ((h1 * k) % P + (b + 1) % P) % P := by
      rw [Nat.add_assoc, Nat.add_mod]
    have hAdd2 : (h2 * k + b + 1) % P = ((h2 * k) % P + (b + 1) % P) % P := by
      rw [Nat.add_assoc, Nat.add_mod]
    rw [hAdd1, hAdd2] at hEq
    have hA : (h1 * k) % P < P := Nat.mod_lt _ hPos
    have hB : (h2 * k) % P < P := Nat.mod_lt _ hPos
    have hC : (b + 1) % P < P := Nat.mod_lt _ hPos
    by_cases h1lt : (h1 * k) % P + (b + 1) % P < P <;>
    by_cases h2lt : (h2 * k) % P + (b + 1) % P < P
    · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hEq
      omega
    · have h2ge : P ≤ (h2 * k) % P + (b + 1) % P := by omega
      have h2sub : (h2 * k) % P + (b + 1) % P - P < P := by omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_sub_mod h2ge, Nat.mod_eq_of_lt h2sub] at hEq
      omega
    · have h1ge : P ≤ (h1 * k) % P + (b + 1) % P := by omega
      have h1sub : (h1 * k) % P + (b + 1) % P - P < P := by omega
      rw [Nat.mod_eq_sub_mod h1ge, Nat.mod_eq_of_lt h1sub, Nat.mod_eq_of_lt h2lt] at hEq
      omega
    · have h1ge : P ≤ (h1 * k) % P + (b + 1) % P := by omega
      have h1sub : (h1 * k) % P + (b + 1) % P - P < P := by omega
      have h2ge : P ≤ (h2 * k) % P + (b + 1) % P := by omega
      have h2sub : (h2 * k) % P + (b + 1) % P - P < P := by omega
      rw [Nat.mod_eq_sub_mod h1ge, Nat.mod_eq_of_lt h1sub,
          Nat.mod_eq_sub_mod h2ge, Nat.mod_eq_of_lt h2sub] at hEq
      omega
  have hMod1 : ((h1 % P) * k) % P = (h1 * k) % P := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hMod2 : ((h2 % P) * k) % P = (h2 * k) % P := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hMulModEq : ((h1 % P) * k) % P = ((h2 % P) * k) % P := by
    rw [hMod1, hMod2, hMulEq]
  have hLt1 : h1 % P < P := Nat.mod_lt _ hPos
  have hLt2 : h2 % P < P := Nat.mod_lt _ hPos
  by_cases hLe : h1 % P ≤ h2 % P
  · have hZero := mul_sub_mod_zero P (h1 % P) (h2 % P) k hLe hMulModEq
    rcases hPrime.2 (h2 % P - h1 % P) k hZero with hDiff0 | hk0
    · have hDiffLt : h2 % P - h1 % P < P := by omega
      rw [Nat.mod_eq_of_lt hDiffLt] at hDiff0
      exact hNe (by omega)
    · exact hk hk0
  · have hLe' : h2 % P ≤ h1 % P := by omega
    have hZero := mul_sub_mod_zero P (h2 % P) (h1 % P) k hLe' hMulModEq.symm
    rcases hPrime.2 (h1 % P - h2 % P) k hZero with hDiff0 | hk0
    · have hDiffLt : h1 % P - h2 % P < P := by omega
      rw [Nat.mod_eq_of_lt hDiffLt] at hDiff0
      exact hNe (by omega)
    · exact hk hk0

private theorem polyEvalMod_suffix_injective (P k h1 h2 : Nat) (suf : List Nat)
    (hPrime : isPrimeMod P)
    (hk : k % P ≠ 0)
    (hNe : h1 % P ≠ h2 % P) :
    polyEvalMod P k h1 suf % P ≠ polyEvalMod P k h2 suf % P := by
  induction suf generalizing h1 h2 with
  | nil =>
    exact hNe
  | cons b rest ih =>
    simp only [polyEvalMod, List.foldl]
    exact ih _ _ (polyEvalMod_step_injective P k h1 h2 b hPrime hk hNe)

/-- Theorem 7: Changing any byte at any position in `pre ++ [b] ++ suf` by any non-zero
    `0 < delta < P` strictly changes the keyed PolyMAC polynomial evaluation modulo prime `P`
    whenever `k % P ≠ 0`. -/
theorem polymac_keyed_byte_tamper_changes_tag
    (P k init b delta : Nat)
    (pre suf : List Nat)
    (hPrime : isPrimeMod P)
    (hk : k % P ≠ 0)
    (hDeltaPos : 0 < delta)
    (hDeltaLt : delta < P) :
    polyEvalMod P k init (pre ++ [b] ++ suf) ≠
    polyEvalMod P k init (pre ++ [b + delta] ++ suf) := by
  intro hEq
  have hPos : P > 0 := by have := hPrime.1; omega
  have hFoldSplit : ∀ (x : Nat),
      polyEvalMod P k init (pre ++ [x] ++ suf) =
      polyEvalMod P k (((polyEvalMod P k init pre) * k + x + 1) % P) suf := by
    intro x
    simp [polyEvalMod, List.foldl_append]
  rw [hFoldSplit b, hFoldSplit (b + delta)] at hEq
  let h0 := polyEvalMod P k init pre
  have hStepNe : ((h0 * k + b + 1) % P) % P ≠ ((h0 * k + (b + delta) + 1) % P) % P := by
    intro hSame
    rw [Nat.mod_mod, Nat.mod_mod] at hSame
    have hBase : (h0 * k + (b + delta) + 1) % P = ((h0 * k + b + 1) % P + delta) % P := by
      have hArith : h0 * k + (b + delta) + 1 = (h0 * k + b + 1) + delta := by omega
      rw [hArith, Nat.add_mod, Nat.mod_eq_of_lt hDeltaLt]
    rw [hBase] at hSame
    let r := (h0 * k + b + 1) % P
    have hrLt : r < P := Nat.mod_lt _ hPos
    by_cases hSum : r + delta < P
    · rw [Nat.mod_eq_of_lt hSum] at hSame
      omega
    · have hGe : P ≤ r + delta := by omega
      have hSubLt : r + delta - P < P := by omega
      rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hSubLt] at hSame
      omega
  have hSufNe := polyEvalMod_suffix_injective P k
    ((h0 * k + b + 1) % P) ((h0 * k + (b + delta) + 1) % P) suf hPrime hk hStepNe
  exact hSufNe (congrArg (fun x => x % P) hEq)

/-! ## Section 8: Strict Monotonic Anti-Replay Protection -/

/-- Anti-replay gate matching `zc_bridge_recv_untrusted`: requires `seq > 0` and `seq > lastSeq`. -/
def antiReplayAccept (lastSeq seq : Nat) : Bool :=
  decide (seq > 0 ∧ seq > lastSeq)

/-- State transition of `last_accepted_seq` on receiving frame with `seq`. -/
def antiReplayStep (lastSeq seq : Nat) : Nat :=
  if antiReplayAccept lastSeq seq then seq else lastSeq

/-- Multi-frame anti-replay trace state transition. -/
def antiReplayTrace (lastSeq : Nat) (seqs : List Nat) : Nat :=
  seqs.foldl antiReplayStep lastSeq

private theorem antiReplayStep_ge (lastSeq seq : Nat) :
    lastSeq ≤ antiReplayStep lastSeq seq := by
  unfold antiReplayStep antiReplayAccept
  by_cases h : seq > 0 ∧ seq > lastSeq
  · simp [h]; omega
  · simp [h]

private theorem antiReplayTrace_ge (lastSeq : Nat) (seqs : List Nat) :
    lastSeq ≤ antiReplayTrace lastSeq seqs := by
  induction seqs generalizing lastSeq with
  | nil => exact Nat.le_refl lastSeq
  | cons s rest ih =>
    simp only [antiReplayTrace, List.foldl]
    exact Nat.le_trans (antiReplayStep_ge lastSeq s) (ih (antiReplayStep lastSeq s))

/-- Theorem 8: Strict monotonic anti-replay rejects every `seq = 0` or `seq ≤ lastSeq`,
    advances strictly on acceptance, and preserves monotonicity across arbitrary traces
    so no previously accepted sequence number can EVER be replayed. -/
theorem anti_replay_strict_monotonic_rejects_old
    (lastSeq seq oldSeq : Nat) (trace : List Nat) :
    ((seq = 0 ∨ seq ≤ lastSeq) →
      antiReplayAccept lastSeq seq = false ∧ antiReplayStep lastSeq seq = lastSeq) ∧
    (antiReplayAccept lastSeq seq = true → antiReplayStep lastSeq seq > lastSeq) ∧
    (oldSeq ≤ lastSeq →
      antiReplayTrace lastSeq trace ≥ lastSeq ∧
      antiReplayAccept (antiReplayTrace lastSeq trace) oldSeq = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hOld
    have hNot : ¬(seq > 0 ∧ seq > lastSeq) := by omega
    simp [antiReplayAccept, antiReplayStep, hNot]
  · intro hAcc
    unfold antiReplayStep
    simp only [hAcc, ite_true]
    unfold antiReplayAccept at hAcc
    have hCond : seq > 0 ∧ seq > lastSeq := of_decide_eq_true hAcc
    exact hCond.2
  · intro hOld
    have hGe : lastSeq ≤ antiReplayTrace lastSeq trace := antiReplayTrace_ge lastSeq trace
    refine ⟨hGe, ?_⟩
    have hNot : ¬(oldSeq > 0 ∧ oldSeq > antiReplayTrace lastSeq trace) := by omega
    simp [antiReplayAccept, hNot]

/-! ## Section 9: Constant-Time 64-Bit Equality Proof -/

/-- Theorem 9: Branchless XOR equality `(a ^^^ b) == 0` holds iff `a = b`. -/
theorem ct_eq_u64_iff_eq (a b : UInt64) :
    ((a ^^^ b) == (0 : UInt64)) = true ↔ a = b := by
  constructor
  · intro h
    have hZero : a ^^^ b = 0 := beq_iff_eq.mp h
    have hBv : a.toBitVec ^^^ b.toBitVec = 0#64 := congrArg UInt64.toBitVec hZero
    have hEqBv : a.toBitVec = b.toBitVec := BitVec.xor_eq_zero_iff.mp hBv
    exact UInt64.toBitVec_inj.mp hEqBv
  · intro h
    subst h
    have hBv : a.toBitVec ^^^ a.toBitVec = 0#64 := BitVec.xor_self
    have hZero : a ^^^ a = (0 : UInt64) := UInt64.toBitVec_inj.mp hBv
    exact beq_iff_eq.mpr hZero

/-! ## Section 10: Batched SPSC Ring Index Bounds (Zero OOB) -/

/-- Theorem 10: For any batched access of `batchReq` frames on a power-of-two ring `cap`,
    clamping `avail = min (prodHead - consTail) cap` and `batchCount = min batchReq avail`
    guarantees `batchCount ≤ avail ≤ cap` and every slot index `k < batchCount` is `< cap`. -/
theorem batch_ring_indices_no_oob
    (prodHead consTail cap batchReq : Nat)
    (hCap : isPow2Cap cap) :
    let avail := sanitizedAvail prodHead consTail cap
    let batchCount := min batchReq avail
    batchCount ≤ avail ∧ avail ≤ cap ∧
    ∀ k : Nat, k < batchCount → sanitizedSlot consTail k cap < cap := by
  have hPos : cap > 0 := pow2_cap_pos hCap
  refine ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, ?_⟩
  intro k _hk
  exact Nat.mod_lt (consTail + k) hPos

/-! ## Section 11: Full-Duplex Bidirectional Split-Page Isolation -/

/-- Full-duplex bridge channel pairing two independent split-page rings:
    - `c2r`: Client (producer) -> Responder (consumer)
    - `r2c`: Responder (producer) -> Client (consumer) -/
structure DuplexMem where
  c2r : SplitPageMem
  r2c : SplitPageMem

/-- Duplex channel direction selector. -/
inductive DuplexDir where
  | c2rDir
  | r2cDir
  deriving DecidableEq, Repr

/-- Duplex endpoint identity. -/
inductive DuplexParty where
  | client
  | responder
  deriving DecidableEq, Repr

/-- Role mapping for each party on each direction ring. -/
def duplexRole (party : DuplexParty) (dir : DuplexDir) : EndpointRole :=
  match party, dir with
  | .client, .c2rDir    => .producer
  | .client, .r2cDir    => .consumer
  | .responder, .c2rDir => .consumer
  | .responder, .r2cDir => .producer

/-- MMU-enforced write by a duplex party targeting either ring and either page. -/
def duplexWrite (party : DuplexParty) (dir : DuplexDir) (page : PageId)
    (off : Nat) (val : UInt8) (d : DuplexMem) : DuplexMem :=
  match dir with
  | .c2rDir => { d with c2r := mmuWrite (duplexRole party .c2rDir) page off val d.c2r }
  | .r2cDir => { d with r2c := mmuWrite (duplexRole party .r2cDir) page off val d.r2c }

/-- Multi-step sequence of MMU-enforced duplex writes by a party. -/
def applyDuplexWrites (party : DuplexParty)
    (ops : List (DuplexDir × PageId × Nat × UInt8)) (d : DuplexMem) : DuplexMem :=
  match ops with
  | [] => d
  | (dir, page, off, val) :: rest =>
    applyDuplexWrites party rest (duplexWrite party dir page off val d)

/-- Theorem 11: Full-Duplex Disjoint Isolation.
    - Arbitrary client writes leave BOTH responder-owned pages (`c2r.consPage`, `r2c.prodPage`) untouched.
    - Arbitrary responder writes leave BOTH client-owned pages (`c2r.prodPage`, `r2c.consPage`) untouched. -/
theorem duplex_channels_disjoint_isolation (d : DuplexMem)
    (clientOps responderOps : List (DuplexDir × PageId × Nat × UInt8)) :
    ((applyDuplexWrites .client clientOps d).c2r.consPage = d.c2r.consPage ∧
     (applyDuplexWrites .client clientOps d).r2c.prodPage = d.r2c.prodPage) ∧
    ((applyDuplexWrites .responder responderOps d).c2r.prodPage = d.c2r.prodPage ∧
     (applyDuplexWrites .responder responderOps d).r2c.consPage = d.r2c.consPage) := by
  constructor
  · induction clientOps generalizing d with
    | nil => exact ⟨rfl, rfl⟩
    | cons op rest ih =>
      rcases op with ⟨dir, page, off, val⟩
      simp only [applyDuplexWrites]
      have hStep := ih (duplexWrite .client dir page off val d)
      cases dir with
      | c2rDir =>
        have h1 : (duplexWrite .client .c2rDir page off val d).c2r.consPage = d.c2r.consPage :=
          producer_mmu_write_preserves_consPage page off val d.c2r
        exact ⟨hStep.1.trans h1, hStep.2⟩
      | r2cDir =>
        have h2 : (duplexWrite .client .r2cDir page off val d).r2c.prodPage = d.r2c.prodPage :=
          consumer_mmu_write_preserves_prodPage page off val d.r2c
        exact ⟨hStep.1, hStep.2.trans h2⟩
  · induction responderOps generalizing d with
    | nil => exact ⟨rfl, rfl⟩
    | cons op rest ih =>
      rcases op with ⟨dir, page, off, val⟩
      simp only [applyDuplexWrites]
      have hStep := ih (duplexWrite .responder dir page off val d)
      cases dir with
      | c2rDir =>
        have h1 : (duplexWrite .responder .c2rDir page off val d).c2r.prodPage = d.c2r.prodPage :=
          consumer_mmu_write_preserves_prodPage page off val d.c2r
        exact ⟨hStep.1.trans h1, hStep.2⟩
      | r2cDir =>
        have h2 : (duplexWrite .responder .r2cDir page off val d).r2c.consPage = d.r2c.consPage :=
          producer_mmu_write_preserves_consPage page off val d.r2c
        exact ⟨hStep.1, hStep.2.trans h2⟩

end ZcvidBridgeAntiToctou

-- Axiom audit (every theorem must depend strictly on ⊆ {propext, Classical.choice, Quot.sound})
#print axioms ZcvidBridgeAntiToctou.split_page_mm_isolation
#print axioms ZcvidBridgeAntiToctou.split_page_mm_isolation_trace
#print axioms ZcvidBridgeAntiToctou.copy_once_immune_to_toctou
#print axioms ZcvidBridgeAntiToctou.copy_once_immune_to_toctou_trace
#print axioms ZcvidBridgeAntiToctou.sealed_memfd_immutable_zero_copy
#print axioms ZcvidBridgeAntiToctou.sealed_memfd_trace_immutable
#print axioms ZcvidBridgeAntiToctou.untrusted_ring_index_sanitized_no_oob
#print axioms ZcvidBridgeAntiToctou.untrusted_u64_wrap_sanitized_no_oob
#print axioms ZcvidBridgeAntiToctou.frame_encode_validate_roundtrip
#print axioms ZcvidBridgeAntiToctou.tampered_frame_rejected
#print axioms ZcvidBridgeAntiToctou.concrete_payload_bitflip_rejected
#print axioms ZcvidBridgeAntiToctou.fused_read_once_tag_equiv_two_pass
#print axioms ZcvidBridgeAntiToctou.polymac_keyed_byte_tamper_changes_tag
#print axioms ZcvidBridgeAntiToctou.anti_replay_strict_monotonic_rejects_old
#print axioms ZcvidBridgeAntiToctou.ct_eq_u64_iff_eq
#print axioms ZcvidBridgeAntiToctou.batch_ring_indices_no_oob
#print axioms ZcvidBridgeAntiToctou.duplex_channels_disjoint_isolation
#print axioms ZcvidBridgeAntiToctou.mmu_cross_page_write_denied
#print axioms ZcvidBridgeAntiToctou.consumer_mmu_write_preserves_prodPage
#print axioms ZcvidBridgeAntiToctou.producer_mmu_write_preserves_consPage
#print axioms ZcvidBridgeAntiToctou.pow2_cap_pos
