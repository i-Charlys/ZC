/-!
# ZcvidBridgeV3Cert.lean — ZC Bridge v3 Formal Certification Proofs
# Pure Lean 4.36.0 Core (zero imports, zero Mathlib, zero `sorry`, standard axioms only).

Formally certifies the core invariants of ZC Bridge v3 across:
  - `zclang/bridge_planner.py` (Auto-Strategy FFI Planner & Contract-Carrying Directives)
  - `zclang/bridge.py` (`ByteAtomic` Rust untrusted reader & Multi-Lang emitters)
  - `csrc/zcvid_bridge_shm.h` (Lazy Value Handles & Apache Arrow C/Device Data Interface)

Theorems proved (12 audited theorems, 0 warnings, 0 sorry, axioms ⊆ {propext, Classical.choice, Quot.sound}):
  1. `thinlto_requires_llvm_and_cpu_match`
  2. `thinlto_cpu_mismatch_rejected`
  3. `auto_strategy_untrusted_never_inproc`
  4. `untrusted_forces_halt_aead_or_sealed_lazy`
  5. `auto_strategy_deterministic`
  6. `lazy_handle_field_bounds_no_overflow`
  7. `lazy_handle_unread_bytes_conservation`
  8. `lazy_handle_skips_strictly_less_than_eager`
  9. `contract_directive_safe_iff_no_upcall_and_bounded`
 10. `critical_heap_and_noescape_rejects_escaping`
 11. `arrow_device_reserved_24b_zero`
 12. `arrow_explicit_validity_buffer_invariant`
-/

namespace ZcvidBridgeV3Cert

/-! ## Section 1: Auto-Strategy FFI Planner & ThinLTO CPU/LLVM Alignment -/

inductive TrustDomain where
  | sameProcessTrusted
  | crossProcessTrusted
  | untrusted
  deriving DecidableEq, Repr

inductive TargetLang where
  | llvmNative   -- Rust / C / ZC (LLVM bitcode compatible)
  | managedHost  -- Java FFM / .NET / Go / Python
  deriving DecidableEq, Repr

inductive BridgeStrategy where
  | inprocThinLTO
  | arrowZeroCopy
  | lazyMemfdHandle
  | shmTrustedBatch32
  | shmHaltAead
  deriving DecidableEq, Repr

structure BridgeSpec where
  payloadBytes      : Nat
  readBytes         : Nat
  hasSparseRead     : Bool
  trust             : TrustDomain
  escaping          : Bool
  noUpcall          : Bool
  boundedNs         : Nat
  sameLlvmVer       : Bool
  lang              : TargetLang
  hostCpu           : Nat  -- non-zero canonical target-cpu ID
  targetCpu         : Nat  -- non-zero canonical target-cpu ID
  isColumnar        : Bool
  onDevice          : Bool
  requiresIsolation : Bool
  deriving DecidableEq, Repr

/-- Exact ThinLTO eligibility predicate matching `check_thinlto_compatibility` in `bridge_planner.py`. -/
def canUseThinLTO (s : BridgeSpec) : Bool :=
  (s.trust == .sameProcessTrusted) &&
  (!s.requiresIsolation) &&
  (s.lang == .llvmNative) &&
  s.sameLlvmVer &&
  (s.targetCpu != 0) &&
  (s.hostCpu == s.targetCpu)

/-- Exact deterministic Auto-Strategy planner matching `plan_bridge_strategy` in `bridge_planner.py`. -/
def planStrategy (s : BridgeSpec) : BridgeStrategy :=
  let sparseLarge :=
    (Nat.ble 4096 s.payloadBytes) &&
    s.hasSparseRead &&
    (Nat.ble (s.readBytes * 2) s.payloadBytes) &&
    (!s.onDevice)
  if sparseLarge then
    .lazyMemfdHandle
  else if s.trust == .untrusted then
    .shmHaltAead
  else if s.isColumnar || s.onDevice then
    .arrowZeroCopy
  else if canUseThinLTO s then
    .inprocThinLTO
  else if (s.lang == .managedHost) && (Nat.ble 4096 s.payloadBytes) &&
          (s.trust == .sameProcessTrusted) && (!s.requiresIsolation) then
    .arrowZeroCopy
  else
    .shmTrustedBatch32

/-- Theorem 1: ThinLTO is permitted ONLY when trust is same-process, isolation is off,
    language is LLVM-native, LLVM versions match, target CPU is non-empty, AND hostCpu == targetCpu. -/
theorem thinlto_requires_llvm_and_cpu_match (s : BridgeSpec)
    (h : canUseThinLTO s = true) :
    s.trust = .sameProcessTrusted ∧
    s.requiresIsolation = false ∧
    s.lang = .llvmNative ∧
    s.sameLlvmVer = true ∧
    s.targetCpu > 0 ∧
    s.hostCpu = s.targetCpu := by
  unfold canUseThinLTO at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨hTrust, hIso⟩, hLang⟩, hLlvm⟩, hCpuNe⟩, hCpuEq⟩
  refine ⟨hTrust, hIso, hLang, hLlvm, ?_, hCpuEq⟩
  omega

/-- Theorem 2: Any `-Ctarget-cpu` / `-march=` mismatch deterministically rejects ThinLTO
    so cross-language bitcode inlining is NEVER silently broken. -/
theorem thinlto_cpu_mismatch_rejected (s : BridgeSpec) (hNe : s.hostCpu ≠ s.targetCpu) :
    canUseThinLTO s = false ∧ planStrategy s ≠ .inprocThinLTO := by
  have hCan : canUseThinLTO s = false := by
    unfold canUseThinLTO
    have hBeq : (s.hostCpu == s.targetCpu) = false := beq_false_of_ne hNe
    simp [hBeq]
  refine ⟨hCan, ?_⟩
  unfold planStrategy
  simp only [hCan]
  split
  · decide
  · split
    · decide
    · split
      · decide
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · decide
        · decide

/-- Theorem 3: An untrusted peer is NEVER assigned `inprocThinLTO` or `shmTrustedBatch32`. -/
theorem auto_strategy_untrusted_never_inproc (s : BridgeSpec)
    (hUntrusted : s.trust = .untrusted) :
    planStrategy s ≠ .inprocThinLTO ∧ planStrategy s ≠ .shmTrustedBatch32 := by
  unfold planStrategy
  simp only [hUntrusted, beq_self_eq_true, ↓reduceIte]
  split
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-- Theorem 4: Untrusted peers are strictly forced onto either `shmHaltAead` or
    kernel-sealed `lazyMemfdHandle` (never raw trusted memory sharing). -/
theorem untrusted_forces_halt_aead_or_sealed_lazy (s : BridgeSpec)
    (hUntrusted : s.trust = .untrusted) :
    planStrategy s = .shmHaltAead ∨ planStrategy s = .lazyMemfdHandle := by
  unfold planStrategy
  simp only [hUntrusted, beq_self_eq_true, ↓reduceIte]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Theorem 5: Equal specs always produce identical certified strategies (determinism). -/
theorem auto_strategy_deterministic (s1 s2 : BridgeSpec) (hEq : s1 = s2) :
    planStrategy s1 = planStrategy s2 := by
  rw [hEq]

/-! ## Section 2: Lazy Value Handles (Bounds Safety & Unread-Byte-Skipping Conservation) -/

structure LazyField where
  offset : Nat
  length : Nat
  read   : Bool
  deriving DecidableEq, Repr

/-- Exact bytes copied when lowering only the fields marked `read = true`. -/
def lazyBytesCopied : List LazyField → Nat
  | [] => 0
  | f :: rest => (if f.read then f.length else 0) + lazyBytesCopied rest

/-- Exact bytes skipped for fields left unread (`read = false`). -/
def lazyBytesSkipped : List LazyField → Nat
  | [] => 0
  | f :: rest => (if f.read then 0 else f.length) + lazyBytesSkipped rest

/-- Total byte footprint across all fields in a lazy table. -/
def lazyTotalFieldBytes : List LazyField → Nat
  | [] => 0
  | f :: rest => f.length + lazyTotalFieldBytes rest

/-- Field bounds check matching `zc_bridge_lazy_publish` / `zc_bridge_lazy_lower_field`. -/
def fieldInBounds (totalPayload : Nat) (f : LazyField) : Prop :=
  f.offset ≤ totalPayload ∧ f.length ≤ totalPayload - f.offset

/-- Theorem 6: Overflow-safe field validation guarantees every byte read at `f.offset + k`
    for `k < f.length` lies strictly inside `[0, totalPayload)`. -/
theorem lazy_handle_field_bounds_no_overflow (totalPayload k : Nat) (f : LazyField)
    (hBounds : fieldInBounds totalPayload f) (hK : k < f.length) :
    f.offset + f.length ≤ totalPayload ∧ f.offset + k < totalPayload := by
  rcases hBounds with ⟨hOff, hLen⟩
  omega

/-- Theorem 7: Exact conservation law — `copied + skipped = totalFieldBytes`, and unread
    fields contribute strictly `0` bytes to `lazyBytesCopied`. -/
theorem lazy_handle_unread_bytes_conservation (fields : List LazyField) :
    lazyBytesCopied fields + lazyBytesSkipped fields = lazyTotalFieldBytes fields := by
  induction fields with
  | nil => rfl
  | cons f rest ih =>
    cases hRead : f.read <;> simp [lazyBytesCopied, lazyBytesSkipped, lazyTotalFieldBytes, hRead] <;> omega

/-- Theorem 8: If at least one unread field has positive length, lazy lowering copies
    strictly fewer bytes than eager full-payload copying (`copied < totalFieldBytes`). -/
theorem lazy_handle_skips_strictly_less_than_eager (fields : List LazyField)
    (hUnreadPos : ∃ f ∈ fields, f.read = false ∧ f.length > 0) :
    lazyBytesCopied fields < lazyTotalFieldBytes fields := by
  have hSkipPos : lazyBytesSkipped fields > 0 := by
    induction fields with
    | nil =>
      rcases hUnreadPos with ⟨f, hMem, _⟩
      cases hMem
    | cons x rest ih =>
      rcases hUnreadPos with ⟨f, hMem, hFalse, hPos⟩
      simp only [List.mem_cons] at hMem
      cases hMem with
      | inl hEq =>
        subst hEq
        simp only [lazyBytesSkipped, hFalse, Bool.false_eq_true, ↓reduceIte]
        omega
      | inr hInRest =>
        have hRest : lazyBytesSkipped rest > 0 := ih ⟨f, hInRest, hFalse, hPos⟩
        cases hX : x.read <;> simp [lazyBytesSkipped, hX] <;> omega
  have hCons := lazy_handle_unread_bytes_conservation fields
  omega

/-! ## Section 3: Contract-Carrying Multi-Lang Directives Soundness -/

/-- Fast-transition safety predicate for Java `critical`, .NET `SuppressGCTransition`,
    Go `#cgo nocallback`, and Python `#[pymodule(gil_used = false)]`. -/
def fastTransitionSafe (noUpcall : Bool) (boundedNs : Nat) : Bool :=
  noUpcall && Nat.blt boundedNs 1000

/-- Java FFM `Linker.Option.critical(true)` (on-heap zero-copy) requires non-escaping too. -/
def javaCriticalHeapSafe (noUpcall escaping : Bool) (boundedNs : Nat) : Bool :=
  fastTransitionSafe noUpcall boundedNs && (!escaping)

/-- Go 1.24 `#cgo noescape` requires pointer non-escape. -/
def goNoEscapeSafe (escaping : Bool) : Bool :=
  !escaping

/-- Theorem 9: Fast-transition directive certification holds iff `noUpcall = true ∧ boundedNs < 1000`. -/
theorem contract_directive_safe_iff_no_upcall_and_bounded (noUpcall : Bool) (boundedNs : Nat) :
    fastTransitionSafe noUpcall boundedNs = true ↔ (noUpcall = true ∧ boundedNs < 1000) := by
  unfold fastTransitionSafe
  simp only [Bool.and_eq_true]
  constructor
  · intro h
    rcases h with ⟨hNo, hBlt⟩
    unfold Nat.blt at hBlt
    have hLt : boundedNs < 1000 := Nat.le_of_ble_eq_true hBlt
    exact ⟨hNo, hLt⟩
  · intro h
    rcases h with ⟨hNo, hLt⟩
    have hBlt : Nat.blt boundedNs 1000 = true := by
      unfold Nat.blt
      exact Nat.ble_eq_true_of_le hLt
    exact ⟨hNo, hBlt⟩

/-- Theorem 10: If a pointer escapes (`escaping = true`), BOTH Java FFM `critical(true)`
    and Go `#cgo noescape` are strictly rejected fail-closed. -/
theorem critical_heap_and_noescape_rejects_escaping (noUpcall : Bool) (boundedNs : Nat) :
    javaCriticalHeapSafe noUpcall true boundedNs = false ∧
    goNoEscapeSafe true = false := by
  simp [javaCriticalHeapSafe, goNoEscapeSafe]

/-! ## Section 4: Apache Arrow C Data & C Device Data ABI Invariants -/

/-- Formal model of `ZcArrowDeviceArray` ABI metadata (`csrc/zcvid_bridge_shm.h`). -/
structure ArrowDeviceArrayMeta where
  length            : Nat
  nullCount         : Nat
  nBuffers          : Nat
  hasValidityBitmap : Bool
  deviceType        : Nat
  reservedWords     : Fin 3 → Int

def arrowWordBytes : Nat := 8

/-- Exact byte size of `int64_t reserved[3]` in `ZcArrowDeviceArray`. -/
def arrowReservedByteSize : Nat := 3 * arrowWordBytes

/-- Arrow C Data & C Device Data ABI validity predicate. -/
def arrowDeviceValid (a : ArrowDeviceArrayMeta) : Prop :=
  a.deviceType ≥ 1 ∧
  a.nullCount ≤ a.length ∧
  a.nBuffers ≥ 2 ∧
  (a.nullCount > 0 → a.hasValidityBitmap = true) ∧
  (∀ i : Fin 3, a.reservedWords i = 0)

/-- Canonical exporter constructor matching `zc_bridge_arrow_device_export_i64`. -/
def exportArrowI64Device (length nullCount deviceType : Nat) (hasValidity : Bool) :
    ArrowDeviceArrayMeta :=
  { length := length
    nullCount := nullCount
    nBuffers := 2
    hasValidityBitmap := hasValidity
    deviceType := deviceType
    reservedWords := fun _ => 0 }

/-- Theorem 11a: Arrow C Device Data `reserved[3]` is strictly 24 bytes and zero-initialized
    at every word by `exportArrowI64Device`. -/
theorem arrow_device_reserved_24b_zero (length nullCount deviceType : Nat) (hasValidity : Bool) :
    arrowReservedByteSize = 24 ∧
    ∀ i : Fin 3, (exportArrowI64Device length nullCount deviceType hasValidity).reservedWords i = 0 := by
  exact ⟨rfl, fun _ => rfl⟩

/-- Theorem 11b: Explicit `buffers[0]` validity buffer & `nBuffers = 2` invariant:
    when exported with valid device type, `nullCount ≤ length`, and non-null validity bitmap
    whenever `nullCount > 0`, the resulting `ZcArrowDeviceArray` satisfies `arrowDeviceValid`. -/
theorem arrow_explicit_validity_buffer_invariant
    (length nullCount deviceType : Nat)
    (hasValidity : Bool)
    (hDev : deviceType ≥ 1)
    (hNull : nullCount ≤ length)
    (hBitmap : nullCount > 0 → hasValidity = true) :
    arrowDeviceValid (exportArrowI64Device length nullCount deviceType hasValidity) := by
  exact ⟨hDev, hNull, Nat.le_refl 2, hBitmap, fun _ => rfl⟩

end ZcvidBridgeV3Cert

#print axioms ZcvidBridgeV3Cert.thinlto_requires_llvm_and_cpu_match
#print axioms ZcvidBridgeV3Cert.thinlto_cpu_mismatch_rejected
#print axioms ZcvidBridgeV3Cert.auto_strategy_untrusted_never_inproc
#print axioms ZcvidBridgeV3Cert.untrusted_forces_halt_aead_or_sealed_lazy
#print axioms ZcvidBridgeV3Cert.auto_strategy_deterministic
#print axioms ZcvidBridgeV3Cert.lazy_handle_field_bounds_no_overflow
#print axioms ZcvidBridgeV3Cert.lazy_handle_unread_bytes_conservation
#print axioms ZcvidBridgeV3Cert.lazy_handle_skips_strictly_less_than_eager
#print axioms ZcvidBridgeV3Cert.contract_directive_safe_iff_no_upcall_and_bounded
#print axioms ZcvidBridgeV3Cert.critical_heap_and_noescape_rejects_escaping
#print axioms ZcvidBridgeV3Cert.arrow_device_reserved_24b_zero
#print axioms ZcvidBridgeV3Cert.arrow_explicit_validity_buffer_invariant
