"""`zclang/bridge_planner.py` — ZC Bridge v3 Auto-Strategy FFI Planner,
Contract-Carrying Multi-Language Directive Certifier, and Binary ABI Layout Checker.

Stdlib-only Python 3. Strictly ZERO binary floating-point literals or `float()` calls
(exact `int` and `fractions.Fraction` arithmetic only).

Formally backed by `lean4/ZcvidBridgeV3Cert.lean`:
  1. Deterministic Auto-Strategy FFI Planner (`plan_bridge_strategy`):
     - `inproc_thinlto`      (0 ns; requires trusted same-process, native LLVM lang,
                              matching LLVM version AND matching `-Ctarget-cpu`/`-march=`)
     - `arrow_zero_copy`     (Arrow C Data / C Device Data zero-copy columnar/device exchange)
     - `lazy_memfd_handle`   (Wasm-1.0 style unread-field skipping over kernel-sealed memfd)
     - `shm_trusted_batch32` (~6.7 ns amortized; split-page MMU RO/RW ring, batch-32)
     - `shm_halt_aead`       (ZC-HALT Tower-Field + ChaCha20 OTP AEAD untrusted SHM)
  2. Contract-Carrying Per-Language Directive Certifier (`certify_lang_directives`):
     - Java FFM `Linker.Option.critical(true)` (ONLY when `no_upcall ∧ bounded_ns < 1000 ∧ ¬escaping`)
     - .NET `[SuppressGCTransition]` + `[DisableRuntimeMarshalling]`
     - Go 1.24 `#cgo noescape` / `#cgo nocallback`
     - Python 3.13+ `#[pymodule(gil_used = false)]` + Arrow `PyCapsule`
       (`__arrow_c_array__` / `__arrow_c_device_array__`)
     - Fail-closed rejection of unsafe directives (`validate_requested_directives`).
  3. Binary ABI Layout Checker (`check_binary_abi_layout`, `inspect_elf_abi_info`,
     `parse_btf_structs`):
     - Verifies ZC `extern struct` layouts against ELF/DWARF/BTF struct metadata,
       detecting size/alignment/offset mismatches and exact `[start, end)` padding holes.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import struct
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Tuple, Union


# ---------------------------------------------------------------------------
# Strategy & Domain Constants (exact integer/Fraction, 0 floats)
# ---------------------------------------------------------------------------

STRATEGY_INPROC_THINLTO = "inproc_thinlto"
STRATEGY_ARROW_ZERO_COPY = "arrow_zero_copy"
STRATEGY_LAZY_MEMFD_HANDLE = "lazy_memfd_handle"
STRATEGY_SHM_TRUSTED_BATCH32 = "shm_trusted_batch32"
STRATEGY_SHM_HALT_AEAD = "shm_halt_aead"

ALL_STRATEGIES: Tuple[str, ...] = (
    STRATEGY_INPROC_THINLTO,
    STRATEGY_ARROW_ZERO_COPY,
    STRATEGY_LAZY_MEMFD_HANDLE,
    STRATEGY_SHM_TRUSTED_BATCH32,
    STRATEGY_SHM_HALT_AEAD,
)

TRUST_SAME_PROCESS = "same_process"
TRUST_TRUSTED = "trusted"
TRUST_CROSS_PROCESS_TRUSTED = "cross_process_trusted"
TRUST_UNTRUSTED = "untrusted"
TRUST_ADVERSARIAL = "adversarial"

VALID_TRUST_DOMAINS: FrozenSet[str] = frozenset({
    TRUST_SAME_PROCESS,
    TRUST_TRUSTED,
    TRUST_CROSS_PROCESS_TRUSTED,
    TRUST_UNTRUSTED,
    TRUST_ADVERSARIAL,
})

UNTRUSTED_DOMAINS: FrozenSet[str] = frozenset({
    TRUST_UNTRUSTED,
    TRUST_ADVERSARIAL,
})

LLVM_THINLTO_LANGS: FrozenSet[str] = frozenset({"rust", "c", "zc"})
SUPPORTED_TARGET_LANGS: FrozenSet[str] = frozenset({
    "rust", "c", "zc", "java", "csharp", "dotnet", "go", "python",
})

# Static upper bound (nanoseconds) required for GC-transition suppression / critical FFM / nocallback.
CRITICAL_BOUNDED_NS_LIMIT = 1000
# Threshold (bytes) above which sealed memfd lazy skipping / Arrow zero-copy dominates copy cost.
LARGE_PAYLOAD_THRESHOLD_BYTES = 4096

# Exact rational latency baselines (ns/op, zero floats).
EST_NS_INPROC_THINLTO = Fraction(0, 1)
EST_NS_SHM_TRUSTED_BATCH32 = Fraction(67, 10)  # 6.7 ns/op amortized
EST_NS_ARROW_ZERO_COPY = Fraction(15, 1)       # 15 ns C Data struct handoff (0 payload copies)
EST_NS_LAZY_MEMFD_HANDLE = Fraction(40, 1)     # 40 ns lazy table lower (0 unread bytes copied)
EST_NS_SHM_HALT_AEAD = Fraction(95, 1)         # ~95 ns ZC-HALT AEAD authenticated copy-once


class BridgePlannerError(ValueError):
    """Raised when an invalid bridge specification or unsafe FFI directive is requested."""


# ---------------------------------------------------------------------------
# Input Spec & Certified Plan Data Structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BridgeCallSpec:
    """Complete static specification of a cross-language FFI / IPC boundary call."""

    call_freq_hz: int
    payload_bytes: int
    trust_domain: str
    escaping: bool
    no_upcall: bool
    bounded_ns: int
    same_llvm_ver: bool
    target_lang: str
    target_cpu: str
    host_cpu: Optional[str] = None
    is_columnar: bool = False
    on_device: bool = False
    read_bytes: Optional[int] = None
    batch_size: int = 1
    requires_isolation: bool = False

    def normalized_lang(self) -> str:
        lang = self.target_lang.strip().lower()
        if lang == "c#":
            return "csharp"
        if lang == "py":
            return "python"
        return lang

    def normalized_trust(self) -> str:
        return self.trust_domain.strip().lower()

    def effective_host_cpu(self) -> str:
        if self.host_cpu is None:
            return self.target_cpu.strip()
        return self.host_cpu.strip()

    def validate(self) -> None:
        if not isinstance(self.call_freq_hz, int) or isinstance(self.call_freq_hz, bool) or self.call_freq_hz < 0:
            raise BridgePlannerError(f"call_freq_hz must be a non-negative int, got {self.call_freq_hz!r}")
        if not isinstance(self.payload_bytes, int) or isinstance(self.payload_bytes, bool) or self.payload_bytes < 0:
            raise BridgePlannerError(f"payload_bytes must be a non-negative int, got {self.payload_bytes!r}")
        if not isinstance(self.bounded_ns, int) or isinstance(self.bounded_ns, bool) or self.bounded_ns < 0:
            raise BridgePlannerError(f"bounded_ns must be a non-negative int, got {self.bounded_ns!r}")
        if not isinstance(self.batch_size, int) or isinstance(self.batch_size, bool) or self.batch_size < 1:
            raise BridgePlannerError(f"batch_size must be a positive int, got {self.batch_size!r}")
        if self.read_bytes is not None:
            if not isinstance(self.read_bytes, int) or isinstance(self.read_bytes, bool) or self.read_bytes < 0:
                raise BridgePlannerError(f"read_bytes must be a non-negative int, got {self.read_bytes!r}")
            if self.read_bytes > self.payload_bytes:
                raise BridgePlannerError(
                    f"read_bytes ({self.read_bytes}) cannot exceed payload_bytes ({self.payload_bytes})"
                )
        if self.normalized_trust() not in VALID_TRUST_DOMAINS:
            raise BridgePlannerError(
                f"Unknown trust_domain {self.trust_domain!r}; expected one of {sorted(VALID_TRUST_DOMAINS)}"
            )
        if self.normalized_lang() not in SUPPORTED_TARGET_LANGS:
            raise BridgePlannerError(
                f"Unknown target_lang {self.target_lang!r}; expected one of {sorted(SUPPORTED_TARGET_LANGS)}"
            )


@dataclass(frozen=True)
class DirectiveCertificate:
    """Statically certified per-language FFI optimization directives (fail-closed)."""

    target_lang: str
    fast_transition_proved: bool
    no_escape_proved: bool
    allowed_directives: Tuple[str, ...]
    rejected_directives: Tuple[Tuple[str, str], ...]
    proof_obligations: Tuple[str, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "target_lang": self.target_lang,
            "fast_transition_proved": self.fast_transition_proved,
            "no_escape_proved": self.no_escape_proved,
            "allowed_directives": list(self.allowed_directives),
            "rejected_directives": [
                {"directive": d, "reason": r} for d, r in self.rejected_directives
            ],
            "proof_obligations": list(self.proof_obligations),
        }


@dataclass(frozen=True)
class BridgePlan:
    """Certified Auto-Strategy FFI plan returned by `plan_bridge_strategy`."""

    strategy: str
    trust_domain: str
    target_lang: str
    thinlto_eligible: bool
    thinlto_reject_reason: Optional[str]
    thinlto_flags: Tuple[str, ...]
    estimated_fixed_ns: Fraction
    estimated_copy_bytes: int
    estimated_skipped_bytes: int
    estimated_cpu_ns_per_sec: Fraction
    directives: DirectiveCertificate
    reasons: Tuple[str, ...]
    lean_cert_theorems: Tuple[str, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "strategy": self.strategy,
            "trust_domain": self.trust_domain,
            "target_lang": self.target_lang,
            "thinlto_eligible": self.thinlto_eligible,
            "thinlto_reject_reason": self.thinlto_reject_reason,
            "thinlto_flags": list(self.thinlto_flags),
            "estimated_fixed_ns": str(self.estimated_fixed_ns),
            "estimated_copy_bytes": self.estimated_copy_bytes,
            "estimated_skipped_bytes": self.estimated_skipped_bytes,
            "estimated_cpu_ns_per_sec": str(self.estimated_cpu_ns_per_sec),
            "directives": self.directives.to_dict(),
            "reasons": list(self.reasons),
            "lean_cert_theorems": list(self.lean_cert_theorems),
        }


# ---------------------------------------------------------------------------
# ThinLTO Compatibility Checker (LLVM Version + `-Ctarget-cpu` / `-march=`)
# ---------------------------------------------------------------------------


def check_thinlto_compatibility(spec: BridgeCallSpec) -> Tuple[bool, Optional[str], Tuple[str, ...]]:
    """Verify every precondition required so LLVM ThinLTO never silently rejects inlining.

    ThinLTO cross-language inlining (Clang <-> rustc) silently fails or emits illegal
    instructions if:
      - Trust domain is untrusted/adversarial or requires process isolation.
      - Target language is not LLVM-native (`rust`, `c`, `zc`).
      - LLVM major/minor bitcode versions differ (`same_llvm_ver == False`).
      - `-Ctarget-cpu` / `-march=` is empty or differs between host and target!
    """
    trust = spec.normalized_trust()
    lang = spec.normalized_lang()
    tcpu = spec.target_cpu.strip()
    hcpu = spec.effective_host_cpu()

    if trust in UNTRUSTED_DOMAINS:
        return (False, "untrusted_domain_forbids_inproc_thinlto", ())
    if trust == TRUST_CROSS_PROCESS_TRUSTED or spec.requires_isolation:
        return (False, "cross_process_isolation_forbids_inproc_thinlto", ())
    if lang not in LLVM_THINLTO_LANGS:
        return (False, f"target_lang_{lang}_not_llvm_bitcode_native", ())
    if not spec.same_llvm_ver:
        return (False, "llvm_version_mismatch_rejects_thinlto_bitcode", ())
    if not tcpu or not hcpu:
        return (False, "missing_target_cpu_for_thinlto_alignment", ())
    if tcpu != hcpu:
        return (False, f"target_cpu_mismatch:{hcpu}!={tcpu}", ())

    flags = (
        f"clang -flto=thin -march={tcpu}",
        f"rustc -Clinker-plugin-lto -Ctarget-cpu={tcpu}",
    )
    return (True, None, flags)


# ---------------------------------------------------------------------------
# Certified Per-Language Directive Emitter & Fail-Closed Validator
# ---------------------------------------------------------------------------


def certify_lang_directives(spec: BridgeCallSpec) -> DirectiveCertificate:
    """Emit certified per-language FFI directives ONLY when statically proved safe.

    Static safety contract (proved in `lean4/ZcvidBridgeV3Cert.lean`):
      - `fast_transition_proved` <=> `spec.no_upcall and spec.bounded_ns < 1000`
      - `no_escape_proved`       <=> `not spec.escaping`
    """
    spec.validate()
    lang = spec.normalized_lang()
    trust = spec.normalized_trust()
    fast_ok = bool(spec.no_upcall and spec.bounded_ns < CRITICAL_BOUNDED_NS_LIMIT)
    no_escape_ok = bool(not spec.escaping)
    inproc_trusted = trust not in UNTRUSTED_DOMAINS and not spec.requires_isolation

    allowed: List[str] = []
    rejected: List[Tuple[str, str]] = []
    obligations: List[str] = [
        f"no_upcall={spec.no_upcall}",
        f"bounded_ns={spec.bounded_ns}<{CRITICAL_BOUNDED_NS_LIMIT}",
        f"escaping={spec.escaping}",
        f"trust_domain={trust}",
    ]

    if lang == "java":
        if fast_ok and no_escape_ok and inproc_trusted:
            allowed.append("Linker.Option.critical(true)")
        else:
            reasons: List[str] = []
            if not spec.no_upcall:
                reasons.append("upcall_possible")
            if spec.bounded_ns >= CRITICAL_BOUNDED_NS_LIMIT:
                reasons.append(f"bounded_ns={spec.bounded_ns}>={CRITICAL_BOUNDED_NS_LIMIT}")
            if spec.escaping:
                reasons.append("heap_segment_pointer_escapes")
            if not inproc_trusted:
                reasons.append(f"trust_domain={trust}")
            rejected.append(("Linker.Option.critical(true)", ",".join(reasons)))
        if spec.is_columnar or spec.on_device:
            allowed.append("ArrowCDataInterface.importArray")

    elif lang in ("csharp", "dotnet"):
        allowed.append("[DisableRuntimeMarshalling]")
        if fast_ok and inproc_trusted:
            allowed.append("[SuppressGCTransition]")
        else:
            reasons = []
            if not spec.no_upcall:
                reasons.append("managed_upcall_possible")
            if spec.bounded_ns >= CRITICAL_BOUNDED_NS_LIMIT:
                reasons.append(f"bounded_ns={spec.bounded_ns}>={CRITICAL_BOUNDED_NS_LIMIT}")
            if not inproc_trusted:
                reasons.append(f"trust_domain={trust}")
            rejected.append(("[SuppressGCTransition]", ",".join(reasons)))

    elif lang == "go":
        if no_escape_ok:
            allowed.append("#cgo noescape")
        else:
            rejected.append(("#cgo noescape", "pointer_escapes_callee_lifetime"))
        if fast_ok and inproc_trusted:
            allowed.append("#cgo nocallback")
        else:
            reasons = []
            if not spec.no_upcall:
                reasons.append("go_callback_possible")
            if spec.bounded_ns >= CRITICAL_BOUNDED_NS_LIMIT:
                reasons.append(f"bounded_ns={spec.bounded_ns}>={CRITICAL_BOUNDED_NS_LIMIT}")
            if not inproc_trusted:
                reasons.append(f"trust_domain={trust}")
            rejected.append(("#cgo nocallback", ",".join(reasons)))

    elif lang == "python":
        if fast_ok and inproc_trusted:
            allowed.append("#[pymodule(gil_used = false)]")
        else:
            reasons = []
            if not spec.no_upcall:
                reasons.append("python_capi_upcall_possible")
            if spec.bounded_ns >= CRITICAL_BOUNDED_NS_LIMIT:
                reasons.append(f"bounded_ns={spec.bounded_ns}>={CRITICAL_BOUNDED_NS_LIMIT}")
            if not inproc_trusted:
                reasons.append(f"trust_domain={trust}")
            rejected.append(("#[pymodule(gil_used = false)]", ",".join(reasons)))

        if spec.on_device:
            allowed.append("PyCapsule(__arrow_c_device_array__)")
            allowed.append("PyCapsule(__arrow_c_schema__)")
        elif spec.is_columnar or spec.payload_bytes >= LARGE_PAYLOAD_THRESHOLD_BYTES:
            allowed.append("PyCapsule(__arrow_c_array__)")
            allowed.append("PyCapsule(__arrow_c_schema__)")

    elif lang in LLVM_THINLTO_LANGS:
        tlto_ok, tlto_reason, tlto_flags = check_thinlto_compatibility(spec)
        if tlto_ok:
            allowed.extend(tlto_flags)
        elif tlto_reason is not None:
            rejected.append(("thinlto_cross_lang_inline", tlto_reason))
        if trust in UNTRUSTED_DOMAINS:
            allowed.append("ByteAtomic(AtomicU8::load(Ordering::Relaxed))")
            allowed.append("ZC_BRIDGE_FLAG_HALT_AEAD")

    return DirectiveCertificate(
        target_lang=lang,
        fast_transition_proved=fast_ok,
        no_escape_proved=no_escape_ok,
        allowed_directives=tuple(allowed),
        rejected_directives=tuple(rejected),
        proof_obligations=tuple(obligations),
    )


def validate_requested_directives(
    spec: BridgeCallSpec,
    requested: Sequence[str],
) -> Tuple[bool, List[str]]:
    """Fail-closed gate checking user-requested FFI directives against static proof certificate.

    Returns `(True, [])` iff EVERY requested directive is statically certified safe;
    otherwise returns `(False, violations)` and never silently permits unsafe directives.
    """
    cert = certify_lang_directives(spec)
    allowed_set = set(cert.allowed_directives)
    rejected_map = dict(cert.rejected_directives)
    violations: List[str] = []

    for req in requested:
        req_s = req.strip()
        if req_s in allowed_set:
            continue
        if req_s in rejected_map:
            violations.append(f"unsafe directive `{req_s}` rejected: {rejected_map[req_s]}")
        else:
            violations.append(
                f"uncertified directive `{req_s}` rejected fail-closed for target_lang={cert.target_lang}"
            )
    return (len(violations) == 0, violations)


# ---------------------------------------------------------------------------
# Deterministic Auto-Strategy FFI Planner (`plan_bridge_strategy`)
# ---------------------------------------------------------------------------


def _coerce_spec(spec: Union[BridgeCallSpec, Mapping[str, Any]]) -> BridgeCallSpec:
    if isinstance(spec, BridgeCallSpec):
        return spec
    if isinstance(spec, Mapping):
        return BridgeCallSpec(
            call_freq_hz=spec["call_freq_hz"],
            payload_bytes=spec["payload_bytes"],
            trust_domain=spec["trust_domain"],
            escaping=bool(spec["escaping"]),
            no_upcall=bool(spec["no_upcall"]),
            bounded_ns=spec["bounded_ns"],
            same_llvm_ver=bool(spec["same_llvm_ver"]),
            target_lang=str(spec["target_lang"]),
            target_cpu=str(spec["target_cpu"]),
            host_cpu=spec.get("host_cpu"),
            is_columnar=bool(spec.get("is_columnar", False)),
            on_device=bool(spec.get("on_device", False)),
            read_bytes=spec.get("read_bytes"),
            batch_size=int(spec.get("batch_size", 1)),
            requires_isolation=bool(spec.get("requires_isolation", False)),
        )
    raise BridgePlannerError(f"Expected BridgeCallSpec or mapping, got {type(spec).__name__}")


def plan_bridge_strategy(spec_in: Union[BridgeCallSpec, Mapping[str, Any]]) -> BridgePlan:
    """Deterministically select & certify the optimal ZC Bridge v3 transport strategy.

    Selection priority (matching formal soundness theorems in `lean4/ZcvidBridgeV3Cert.lean`):
      1. Sparse large payload (`payload_bytes >= 4096` and `read_bytes * 2 <= payload_bytes`)
         -> `lazy_memfd_handle` (kernel-sealed memfd, 0 bytes copied for unread fields;
            safe for BOTH trusted and untrusted cross-process peers!).
      2. Untrusted / adversarial peer -> `shm_halt_aead` (mandatory fail-closed ZC-HALT AEAD;
         NEVER permits `inproc_thinlto` or `shm_trusted_batch32`).
      3. Columnar or device-resident buffer (`is_columnar` or `on_device`) in trusted domain
         -> `arrow_zero_copy` (Apache Arrow C Data / C Device Data Interface, 0 payload copies).
      4. Same-process trusted native LLVM peer with matching LLVM version AND matching
         `-Ctarget-cpu` / `-march=` -> `inproc_thinlto` (0 ns cross-language inlining).
      5. Large non-sparse payload for Python/Java/C# trusted host (`payload_bytes >= 4096`
         and `!requires_isolation`) -> `arrow_zero_copy` (Arrow PyCapsule / C Data zero-copy).
      6. Fallback for trusted cross-process / mismatched-LLVM / mismatched-CPU / batched peers
         -> `shm_trusted_batch32` (~6.7 ns/op amortized split-page MMU RO/RW ring).
    """
    spec = _coerce_spec(spec_in)
    spec.validate()

    trust = spec.normalized_trust()
    lang = spec.normalized_lang()
    tlto_ok, tlto_reason, tlto_flags = check_thinlto_compatibility(spec)
    directives = certify_lang_directives(spec)

    reasons: List[str] = []
    theorems: List[str] = [
        "ZcvidBridgeV3Cert.auto_strategy_untrusted_never_inproc",
        "ZcvidBridgeV3Cert.auto_strategy_deterministic",
    ]

    is_sparse_large = (
        spec.payload_bytes >= LARGE_PAYLOAD_THRESHOLD_BYTES
        and spec.read_bytes is not None
        and (spec.read_bytes * 2 <= spec.payload_bytes)
    )

    if is_sparse_large and not spec.on_device:
        assert spec.read_bytes is not None
        strategy = STRATEGY_LAZY_MEMFD_HANDLE
        est_ns = EST_NS_LAZY_MEMFD_HANDLE
        copy_bytes = spec.read_bytes
        skipped_bytes = spec.payload_bytes - spec.read_bytes
        reasons.append(
            f"sparse_read:{spec.read_bytes}/{spec.payload_bytes}B_skips_{skipped_bytes}B_via_sealed_memfd"
        )
        theorems.extend([
            "ZcvidBridgeV3Cert.lazy_handle_unread_bytes_conservation",
            "ZcvidBridgeV3Cert.lazy_handle_field_bounds_no_overflow",
        ])

    elif trust in UNTRUSTED_DOMAINS:
        strategy = STRATEGY_SHM_HALT_AEAD
        est_ns = EST_NS_SHM_HALT_AEAD
        copy_bytes = spec.payload_bytes
        skipped_bytes = 0
        reasons.append(f"untrusted_domain:{trust}_requires_zc_halt_aead_copy_once")
        theorems.append("ZcvidBridgeV3Cert.untrusted_forces_halt_aead_or_sealed_lazy")

    elif spec.is_columnar or spec.on_device:
        strategy = STRATEGY_ARROW_ZERO_COPY
        est_ns = EST_NS_ARROW_ZERO_COPY
        copy_bytes = 0
        skipped_bytes = 0
        reasons.append("device_buffer_arrow_c_device_data" if spec.on_device else "columnar_arrow_c_data")
        theorems.extend([
            "ZcvidBridgeV3Cert.arrow_device_reserved_24b_zero",
            "ZcvidBridgeV3Cert.arrow_explicit_validity_buffer_invariant",
        ])

    elif tlto_ok and (spec.batch_size == 1 or spec.call_freq_hz >= 100000):
        strategy = STRATEGY_INPROC_THINLTO
        est_ns = EST_NS_INPROC_THINLTO
        copy_bytes = 0
        skipped_bytes = 0
        reasons.append(f"thinlto_verified:same_llvm_ver=true,cpu={spec.target_cpu.strip()}")
        theorems.append("ZcvidBridgeV3Cert.thinlto_requires_llvm_and_cpu_match")

    elif (
        lang in ("python", "java", "csharp", "dotnet")
        and spec.payload_bytes >= LARGE_PAYLOAD_THRESHOLD_BYTES
        and trust != TRUST_CROSS_PROCESS_TRUSTED
        and not spec.requires_isolation
    ):
        strategy = STRATEGY_ARROW_ZERO_COPY
        est_ns = EST_NS_ARROW_ZERO_COPY
        copy_bytes = 0
        skipped_bytes = 0
        reasons.append(f"large_host_payload_{spec.payload_bytes}B_for_{lang}_arrow_zero_copy")
        theorems.append("ZcvidBridgeV3Cert.arrow_explicit_validity_buffer_invariant")

    else:
        strategy = STRATEGY_SHM_TRUSTED_BATCH32
        est_ns = EST_NS_SHM_TRUSTED_BATCH32
        copy_bytes = 0
        skipped_bytes = 0
        if tlto_reason is not None:
            reasons.append(f"thinlto_ineligible:{tlto_reason}")
        reasons.append("trusted_split_page_shm_batch32_zero_copy")

    if directives.fast_transition_proved:
        theorems.append("ZcvidBridgeV3Cert.contract_directive_safe_iff_no_upcall_and_bounded")

    cpu_ns_per_sec = est_ns * Fraction(spec.call_freq_hz, 1)

    return BridgePlan(
        strategy=strategy,
        trust_domain=trust,
        target_lang=lang,
        thinlto_eligible=tlto_ok,
        thinlto_reject_reason=tlto_reason,
        thinlto_flags=tlto_flags,
        estimated_fixed_ns=est_ns,
        estimated_copy_bytes=copy_bytes,
        estimated_skipped_bytes=skipped_bytes,
        estimated_cpu_ns_per_sec=cpu_ns_per_sec,
        directives=directives,
        reasons=tuple(reasons),
        lean_cert_theorems=tuple(theorems),
    )


# ---------------------------------------------------------------------------
# Binary ABI Layout Checker (ELF Header + BTF Section + DWARF/Struct Layout)
# ---------------------------------------------------------------------------

ELF_MAGIC = b"\x7fELF"
BTF_MAGIC_LE = 0xEB9F
BTF_KIND_STRUCT = 4

_ELF_MACHINES: Dict[int, str] = {
    3: "x86",
    40: "arm",
    62: "x86_64",
    183: "aarch64",
    243: "riscv",
}


@dataclass(frozen=True)
class AbiFieldLayout:
    name: str
    offset: int
    size: int
    align: int = 1


@dataclass(frozen=True)
class AbiStructLayout:
    name: str
    size: int
    align: int
    fields: Tuple[AbiFieldLayout, ...]


@dataclass(frozen=True)
class PaddingHole:
    start: int
    end: int
    kind: str  # "interior" | "trailing"

    @property
    def length(self) -> int:
        return self.end - self.start

    def to_dict(self) -> Dict[str, Any]:
        return {"start": self.start, "end": self.end, "length": self.length, "kind": self.kind}


@dataclass(frozen=True)
class ElfAbiInfo:
    bits: int
    endian: str  # "little" | "big"
    machine: str
    machine_id: int
    elf_type: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "bits": self.bits,
            "endian": self.endian,
            "machine": self.machine,
            "machine_id": self.machine_id,
            "elf_type": self.elf_type,
        }


@dataclass(frozen=True)
class AbiStructCheckResult:
    struct_name: str
    compatible: bool
    mismatches: Tuple[str, ...]
    zc_padding_holes: Tuple[PaddingHole, ...]
    binary_padding_holes: Tuple[PaddingHole, ...]
    zc_padding_bytes: int
    binary_padding_bytes: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "struct_name": self.struct_name,
            "compatible": self.compatible,
            "mismatches": list(self.mismatches),
            "zc_padding_holes": [h.to_dict() for h in self.zc_padding_holes],
            "binary_padding_holes": [h.to_dict() for h in self.binary_padding_holes],
            "zc_padding_bytes": self.zc_padding_bytes,
            "binary_padding_bytes": self.binary_padding_bytes,
        }


@dataclass(frozen=True)
class AbiCheckReport:
    compatible: bool
    results: Tuple[AbiStructCheckResult, ...]
    elf_info: Optional[ElfAbiInfo] = None

    def to_dict(self) -> Dict[str, Any]:
        return {
            "compatible": self.compatible,
            "elf_info": self.elf_info.to_dict() if self.elf_info is not None else None,
            "results": [r.to_dict() for r in self.results],
        }


def inspect_elf_abi_info(elf_bytes: bytes) -> ElfAbiInfo:
    """Inspect a raw ELF header (`>= 20` bytes) to verify pointer width, endianness, and arch."""
    if len(elf_bytes) < 20 or elf_bytes[:4] != ELF_MAGIC:
        raise BridgePlannerError("Invalid ELF binary: missing \\x7fELF magic or truncated header")
    ei_class = elf_bytes[4]
    ei_data = elf_bytes[5]
    if ei_class == 1:
        bits = 32
    elif ei_class == 2:
        bits = 64
    else:
        raise BridgePlannerError(f"Unsupported ELF class {ei_class}")
    if ei_data == 1:
        endian = "little"
        fmt = "<HH"
    elif ei_data == 2:
        endian = "big"
        fmt = ">HH"
    else:
        raise BridgePlannerError(f"Unsupported ELF data encoding {ei_data}")
    e_type, e_machine = struct.unpack_from(fmt, elf_bytes, 16)
    machine = _ELF_MACHINES.get(e_machine, f"unknown_{e_machine}")
    return ElfAbiInfo(
        bits=bits,
        endian=endian,
        machine=machine,
        machine_id=e_machine,
        elf_type=e_type,
    )


def _read_cstr(blob: bytes, off: int) -> str:
    if off < 0 or off >= len(blob):
        return ""
    end = blob.find(b"\x00", off)
    if end == -1:
        end = len(blob)
    return blob[off:end].decode("utf-8", errors="replace")


def parse_btf_structs(btf_bytes: bytes) -> Dict[str, AbiStructLayout]:
    """Parse Linux BTF (`.BTF` section, magic `0xEB9F`) struct definitions into `AbiStructLayout`.

    Supports `BTF_KIND_INT` (kind 1), `BTF_KIND_PTR` (kind 2), `BTF_KIND_ARRAY` (kind 3),
    and `BTF_KIND_STRUCT` (kind 4) for exact binary ABI cross-verification without external tools.
    """
    if len(btf_bytes) < 24:
        raise BridgePlannerError("Truncated BTF header (< 24 bytes)")
    magic, version, _flags, hdr_len, type_off, type_len, str_off, str_len = struct.unpack_from(
        "<HBBIIIII", btf_bytes, 0
    )
    if magic != BTF_MAGIC_LE:
        raise BridgePlannerError(f"Invalid BTF magic 0x{magic:04X} (expected 0xEB9F)")
    if version != 1:
        raise BridgePlannerError(f"Unsupported BTF version {version}")
    t_start = hdr_len + type_off
    t_end = t_start + type_len
    s_start = hdr_len + str_off
    s_end = s_start + str_len
    if t_end > len(btf_bytes) or s_end > len(btf_bytes):
        raise BridgePlannerError("BTF type/string section extends past end of buffer")

    str_sec = btf_bytes[s_start:s_end]

    # Pass 1: decode type table to map type_id -> (size, align) and raw struct descriptors
    type_sizes: Dict[int, Tuple[int, int]] = {}
    raw_structs: List[Tuple[str, int, List[Tuple[str, int, int]]]] = []
    pos = t_start
    type_id = 1
    while pos + 12 <= t_end:
        name_off, info, size_or_type = struct.unpack_from("<III", btf_bytes, pos)
        pos += 12
        vlen = info & 0xFFFF
        kind = (info >> 24) & 0x1F
        kflag = (info >> 31) & 1
        tname = _read_cstr(str_sec, name_off)

        if kind == 1:  # BTF_KIND_INT
            if pos + 4 > t_end:
                break
            pos += 4
            sz = size_or_type
            al = sz if sz in (1, 2, 4, 8) else 1
            type_sizes[type_id] = (sz, al)
        elif kind == 2:  # BTF_KIND_PTR
            type_sizes[type_id] = (8, 8)
        elif kind == 3:  # BTF_KIND_ARRAY
            if pos + 12 > t_end:
                break
            elem_tid, _idx_tid, nelems = struct.unpack_from("<III", btf_bytes, pos)
            pos += 12
            esz, eal = type_sizes.get(elem_tid, (1, 1))
            type_sizes[type_id] = (esz * nelems, eal)
        elif kind == BTF_KIND_STRUCT:
            members: List[Tuple[str, int, int]] = []
            for _ in range(vlen):
                if pos + 12 > t_end:
                    break
                m_name_off, m_type, m_off_raw = struct.unpack_from("<III", btf_bytes, pos)
                pos += 12
                bit_off = (m_off_raw & 0x00FFFFFF) if kflag else m_off_raw
                byte_off = bit_off // 8
                members.append((_read_cstr(str_sec, m_name_off), m_type, byte_off))
            type_sizes[type_id] = (size_or_type, 1)
            raw_structs.append((tname, size_or_type, members))
        else:
            # Skip simple typedef/const/volatile/restrict (no trailing payload)
            if kind in (8, 9, 10, 11):
                type_sizes[type_id] = type_sizes.get(size_or_type, (0, 1))
            else:
                break
        type_id += 1

    out: Dict[str, AbiStructLayout] = {}
    for sname, ssize, members in raw_structs:
        fields: List[AbiFieldLayout] = []
        max_align = 1
        for mname, mtype, moff in members:
            msz, mal = type_sizes.get(mtype, (1, 1))
            if mal > max_align:
                max_align = mal
            fields.append(AbiFieldLayout(name=mname, offset=moff, size=msz, align=mal))
        out[sname] = AbiStructLayout(
            name=sname,
            size=ssize,
            align=max_align,
            fields=tuple(fields),
        )
    return out


def compute_padding_holes(layout: AbiStructLayout) -> Tuple[PaddingHole, ...]:
    """Compute exact `[start, end)` interior and trailing padding holes of a struct layout."""
    holes: List[PaddingHole] = []
    ordered = sorted(layout.fields, key=lambda f: f.offset)
    cursor = 0
    for fld in ordered:
        if fld.offset > cursor:
            holes.append(PaddingHole(start=cursor, end=fld.offset, kind="interior"))
        end = fld.offset + fld.size
        if end > cursor:
            cursor = end
    if layout.size > cursor:
        holes.append(PaddingHole(start=cursor, end=layout.size, kind="trailing"))
    return tuple(holes)


def _coerce_struct_layout(obj: Union[AbiStructLayout, Mapping[str, Any]]) -> AbiStructLayout:
    if isinstance(obj, AbiStructLayout):
        return obj
    if isinstance(obj, Mapping):
        raw_fields = obj.get("fields", ())
        flds: List[AbiFieldLayout] = []
        for rf in raw_fields:
            if isinstance(rf, AbiFieldLayout):
                flds.append(rf)
            else:
                flds.append(
                    AbiFieldLayout(
                        name=str(rf["name"]),
                        offset=int(rf["offset"]),
                        size=int(rf["size"]),
                        align=int(rf.get("align", 1)),
                    )
                )
        return AbiStructLayout(
            name=str(obj["name"]),
            size=int(obj["size"]),
            align=int(obj["align"]),
            fields=tuple(flds),
        )
    raise BridgePlannerError(f"Expected AbiStructLayout or dict, got {type(obj).__name__}")


def check_binary_abi_layout(
    zc_structs: Sequence[Union[AbiStructLayout, Mapping[str, Any]]],
    binary_layouts: Mapping[str, Union[AbiStructLayout, Mapping[str, Any]]],
    *,
    forbid_padding_holes: bool = False,
    elf_bytes: Optional[bytes] = None,
) -> AbiCheckReport:
    """Verify ZC `extern struct` specs against ELF/DWARF/BTF binary ABI layouts.

    Detects:
      - Missing struct in binary ABI table
      - Total byte size mismatch
      - Alignment mismatch (or unaligned field offset)
      - Field count, field name, byte offset, or field size mismatch
      - Optional strict rejection of interior/trailing padding holes (important for
        deterministic hashing / zero-copy SHM / crypto MAC wire structs!)
    """
    elf_info = inspect_elf_abi_info(elf_bytes) if elf_bytes is not None else None
    results: List[AbiStructCheckResult] = []
    all_ok = True

    for raw_zc in zc_structs:
        zc_st = _coerce_struct_layout(raw_zc)
        zc_holes = compute_padding_holes(zc_st)
        zc_pad = sum(h.length for h in zc_holes)
        mismatches: List[str] = []

        if zc_st.name not in binary_layouts:
            mismatches.append(f"missing_binary_layout:{zc_st.name}")
            results.append(
                AbiStructCheckResult(
                    struct_name=zc_st.name,
                    compatible=False,
                    mismatches=tuple(mismatches),
                    zc_padding_holes=zc_holes,
                    binary_padding_holes=(),
                    zc_padding_bytes=zc_pad,
                    binary_padding_bytes=0,
                )
            )
            all_ok = False
            continue

        bin_st = _coerce_struct_layout(binary_layouts[zc_st.name])
        bin_holes = compute_padding_holes(bin_st)
        bin_pad = sum(h.length for h in bin_holes)

        if zc_st.size != bin_st.size:
            mismatches.append(f"size_mismatch:zc={zc_st.size}!=bin={bin_st.size}")
        if zc_st.align != bin_st.align:
            mismatches.append(f"align_mismatch:zc={zc_st.align}!=bin={bin_st.align}")
        if zc_st.align > 0 and (zc_st.size % zc_st.align) != 0:
            mismatches.append(f"zc_size_not_aligned:size={zc_st.size},align={zc_st.align}")
        if bin_st.align > 0 and (bin_st.size % bin_st.align) != 0:
            mismatches.append(f"bin_size_not_aligned:size={bin_st.size},align={bin_st.align}")

        if len(zc_st.fields) != len(bin_st.fields):
            mismatches.append(
                f"field_count_mismatch:zc={len(zc_st.fields)}!=bin={len(bin_st.fields)}"
            )
        else:
            for zf, bf in zip(zc_st.fields, bin_st.fields):
                if zf.name != bf.name:
                    mismatches.append(f"field_name_mismatch:zc={zf.name}!=bin={bf.name}")
                if zf.offset != bf.offset:
                    mismatches.append(
                        f"field_offset_mismatch:{zf.name}:zc={zf.offset}!=bin={bf.offset}"
                    )
                if zf.size != bf.size:
                    mismatches.append(
                        f"field_size_mismatch:{zf.name}:zc={zf.size}!=bin={bf.size}"
                    )
                if bf.align > 0 and (bf.offset % bf.align) != 0:
                    mismatches.append(
                        f"field_misaligned:{bf.name}:offset={bf.offset},align={bf.align}"
                    )

        if forbid_padding_holes and (zc_pad > 0 or bin_pad > 0):
            mismatches.append(f"padding_holes_forbidden:zc_pad={zc_pad},bin_pad={bin_pad}")

        ok = len(mismatches) == 0
        if not ok:
            all_ok = False
        results.append(
            AbiStructCheckResult(
                struct_name=zc_st.name,
                compatible=ok,
                mismatches=tuple(mismatches),
                zc_padding_holes=zc_holes,
                binary_padding_holes=bin_holes,
                zc_padding_bytes=zc_pad,
                binary_padding_bytes=bin_pad,
            )
        )

    return AbiCheckReport(
        compatible=all_ok,
        results=tuple(results),
        elf_info=elf_info,
    )
