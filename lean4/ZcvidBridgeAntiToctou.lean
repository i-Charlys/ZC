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
