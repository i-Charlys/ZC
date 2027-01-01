"""Open Silicon & GNU Dialect Registry (zero-float stdlib Python).

Loads declarative JSON packs (`zclang/dialects/*.json` plus any user-supplied
dialect files) so ZC stays extensible to brand-new CPU instructions, NPU ops,
and GNU C / Linux builtins WITHOUT hardcoding them into the compiler core.

Computes exact FNV-1a 32-bit seals matching the Lean 4.36.0 generated header
`csrc/zcvid_silicon_dialect_gen.h` byte-for-byte.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Pattern, Sequence, Tuple

SILICON_MAGIC = 0x5A43534F  # "ZCSO"
SILICON_VERSION = 1

EFFECT_BITS: Dict[str, int] = {
    "pure": 0,
    "mmio": 1 << 0,
    "dma": 1 << 1,
    "irq": 1 << 2,
    "pagetable": 1 << 3,
    "barrier": 1 << 4,
    "atomic": 1 << 5,
    "opaque_asm": 1 << 6,
}

IMPURE_EFFECT_MASK = (
    EFFECT_BITS["mmio"]
    | EFFECT_BITS["dma"]
    | EFFECT_BITS["irq"]
    | EFFECT_BITS["pagetable"]
    | EFFECT_BITS["opaque_asm"]
)

LAW_BITS: Dict[str, int] = {
    "pure": 1 << 0,
    "assoc": 1 << 1,
    "comm": 1 << 2,
    "distrib": 1 << 3,
    "abelian": 1 << 4,
    "linear": 1 << 5,
    "idempotent": 1 << 6,
}

ARCH_IDS: Dict[str, int] = {
    "any": 0,
    "x86_64": 1,
    "aarch64": 2,
    "riscv64": 3,
}

DEFAULT_DIALECT_DIR = Path(__file__).resolve().parent.joinpath("dialects")


def _fnv1a32_u32(h: int, v: int) -> int:
    u = v & 0xFFFFFFFF
    for i in range(4):
        h ^= (u >> (i * 8)) & 0xFF
        h = (h * 16777619) & 0xFFFFFFFF
    return h


def compute_silicon_op_seal(
    op_id: int,
    arch_id: int,
    effect_mask: int,
    law_mask: int,
    reads_bytes: int,
    writes_bytes: int,
    aara_pages: int,
    priv_required: int = 0,
    flags: int = 0,
) -> int:
    """Exact FNV-1a 32-bit seal matching `zc_silicon_op_seal` in Lean-generated C11 header."""
    h = 2166136261
    for word in (
        SILICON_MAGIC,
        SILICON_VERSION,
        op_id,
        arch_id,
        effect_mask,
        law_mask,
        reads_bytes,
        writes_bytes,
        aara_pages,
        priv_required,
        flags,
    ):
        h = _fnv1a32_u32(h, word)
    return h


def parse_effect_mask(items: Sequence[str]) -> int:
    mask = 0
    for raw in items:
        key = raw.strip().lower()
        if not key:
            continue
        if key not in EFFECT_BITS:
            raise ValueError(f"unknown silicon effect `{raw}`")
        mask |= EFFECT_BITS[key]
    return mask


def parse_law_mask(items: Sequence[str]) -> int:
    mask = 0
    for raw in items:
        key = raw.strip().lower()
        if not key:
            continue
        if key not in LAW_BITS:
            raise ValueError(f"unknown algebraic law `{raw}`")
        mask |= LAW_BITS[key]
    return mask


_VALID_OP_KINDS = ("known_silicon_op", "alt_metadata", "compiler_barrier")

_ASM_DIRECTIVE_PREFIXES = (
    ".long",
    ".quad",
    ".byte",
    ".word",
    ".short",
    ".2byte",
    ".4byte",
    ".8byte",
    ".balign",
    ".align",
    ".p2align",
    ".type",
    ".size",
    ".globl",
    ".global",
    ".ascii",
    ".asciz",
    ".string",
    ".section",
    ".previous",
    ".pushsection",
    ".popsection",
    ".if",
    ".ifdef",
    ".ifndef",
    ".else",
    ".endif",
    ".rept",
    ".irp",
    ".endr",
    ".fill",
    ".skip",
    ".space",
    ".zero",
    ".equiv",
    ".set",
    ".cfi_",
    "_asm_extable",
)

_LOCAL_LABEL_RE = re.compile(r"^(?:[0-9]+|\.[a-z_][a-z0-9_]*|[a-z_][a-z0-9_]*)\s*:")
_JUMP_BRANCH_RE = re.compile(r"^(?:jmp|b|nop|nopw|nopl|data16\s+nop)\b")


def _normalize_asm_text(template: str) -> str:
    """Normalize GCC inline asm template string (handles escaped and literal newlines/tabs/quotes)."""
    return (
        template.replace("\\r\\n", "\n")
        .replace("\\n", "\n")
        .replace("\\t", " ")
        .replace('\\"', '"')
        .replace("\r\n", "\n")
        .replace("\r", "\n")
        .replace("\t", " ")
        .lower()
    )


def _normalize_asm_for_match(text: str) -> str:
    """Collapse whitespace, unescape GCC `%%` register prefixes, and normalize `lock;`/`rep;` prefixes."""
    s = " ".join(text.replace(";", " ; ").split()).lower()
    s = s.replace("%%", "%")
    s = re.sub(r"\block\s*;\s*", "lock ", s)
    s = re.sub(r"\brep\s*;\s*", "rep ", s)
    return " ".join(s.split())


def _compile_asm_pattern(pat: str) -> Pattern[str]:
    """Compile a boundary-safe regex for an asm pattern (prevents `dc` matching `rdtsc`, `ic` matching `static`)."""
    norm_pat = _normalize_asm_for_match(_normalize_asm_text(pat))
    if not norm_pat:
        return re.compile(r"(?!)")
    escaped = re.escape(norm_pat)
    prefix = r"(?<![a-z0-9_])" if (norm_pat[0].isalnum() or norm_pat[0] == "_") else ""
    suffix = r"(?![a-z0-9_])" if (norm_pat[-1].isalnum() or norm_pat[-1] == "_") else ""
    return re.compile(prefix + escaped + suffix)


def _split_asm_statements(norm_text: str) -> List[str]:
    """Split normalized asm text into individual statements on newlines and semicolons outside quotes."""
    stmts: List[str] = []
    cur: List[str] = []
    in_quote = False
    for ch in norm_text:
        if ch == '"':
            in_quote = not in_quote
            cur.append(ch)
        elif not in_quote and ch in ("\n", ";"):
            piece = " ".join("".join(cur).split())
            if piece:
                stmts.append(piece)
            cur = []
        else:
            cur.append(ch)
    piece = " ".join("".join(cur).split())
    if piece:
        stmts.append(piece)
    return stmts


def _split_pushsection_blocks(norm_text: str) -> Tuple[List[str], List[str]]:
    """Separate primary-section statements from `.pushsection ... .popsection` metadata blocks."""
    primary: List[str] = []
    meta: List[str] = []
    depth = 0
    for stmt in _split_asm_statements(norm_text):
        if stmt.startswith(".pushsection"):
            depth += 1
            meta.append(stmt)
        elif stmt.startswith(".popsection") or stmt.startswith(".previous"):
            if depth > 0:
                depth -= 1
            meta.append(stmt)
        elif depth > 0:
            meta.append(stmt)
        else:
            primary.append(stmt)
    return primary, meta


def _strip_labels_and_comment(stmt: str) -> str:
    s = stmt.strip()
    if s.startswith("#") or s.startswith("//"):
        return ""
    while True:
        m = _LOCAL_LABEL_RE.match(s)
        if not m:
            break
        s = s[m.end() :].strip()
    return s


def _is_metadata_only_asm(primary_stmts: Sequence[str], *, allow_jump_stub: bool = False) -> bool:
    """Return True only when no non-directive instruction remains in primary text."""
    for raw in primary_stmts:
        s = _strip_labels_and_comment(raw)
        if not s:
            continue
        if any(s.startswith(p) for p in _ASM_DIRECTIVE_PREFIXES):
            continue
        if allow_jump_stub and _JUMP_BRANCH_RE.match(s):
            continue
        return False
    return True


def _effect_severity(spec: "SiliconOpSpec") -> int:
    if (spec.effect_mask & IMPURE_EFFECT_MASK) != 0:
        return 4
    if (spec.effect_mask & EFFECT_BITS["atomic"]) != 0:
        return 3
    if (spec.effect_mask & EFFECT_BITS["barrier"]) != 0 and spec.law_mask == 0:
        return 2
    if (spec.effect_mask & EFFECT_BITS["barrier"]) != 0:
        return 1
    return 0


@dataclass(frozen=True)
class SiliconOpSpec:
    name: str
    op_id: int
    arch: str
    arch_id: int
    effects: Tuple[str, ...]
    effect_mask: int
    laws: Tuple[str, ...]
    law_mask: int
    reads_bytes: int
    writes_bytes: int
    aara_pages: int
    priv_required: int
    asm_patterns: Tuple[str, ...] = ()
    emit_c: str = ""
    zc_hint: str = ""
    seal: int = 0
    kind: str = "known_silicon_op"


@dataclass(frozen=True)
class GnuRewriteRule:
    name: str
    min_args: int
    max_args: int
    template: str
    zc_type: str
    effects: Tuple[str, ...]
    helper: str = ""


@dataclass(frozen=True)
class AsmMatch:
    kind: str  # "compiler_barrier" | "known_silicon_op" | "alt_metadata" | "opaque_asm"
    op_name: str
    effect_mask: int
    law_mask: int
    seal: int
    zc_hint: str
    template: str


# Pure ZC helper snippets emitted on demand when a GNU dialect rule references `helper`
GNU_DIALECT_HELPERS: Dict[str, str] = {
    "ffs32": (
        "fn _zc_dialect_ffs32(x: u32) -> i32 {\n"
        "    if x == 0u32 { return 0i32 }\n"
        "    v: u32 := x\n"
        "    n: i32 := 1i32\n"
        "    for _i in 0u32..32u32 {\n"
        "        if (v & 1u32) != 0u32 { return n }\n"
        "        v = v >> 1u32\n"
        "        n = n + 1i32\n"
        "    }\n"
        "    return 0i32\n"
        "}"
    ),
    "ffs64": (
        "fn _zc_dialect_ffs64(x: u64) -> i32 {\n"
        "    if x == 0u64 { return 0i32 }\n"
        "    v: u64 := x\n"
        "    n: i32 := 1i32\n"
        "    for _i in 0u32..64u32 {\n"
        "        if (v & 1u64) != 0u64 { return n }\n"
        "        v = v >> 1u64\n"
        "        n = n + 1i32\n"
        "    }\n"
        "    return 0i32\n"
        "}"
    ),
    "parity64": (
        "fn _zc_dialect_parity64(x: u64) -> i32 {\n"
        "    v: u64 := x\n"
        "    v = v ^ (v >> 32u64)\n"
        "    v = v ^ (v >> 16u64)\n"
        "    v = v ^ (v >> 8u64)\n"
        "    v = v ^ (v >> 4u64)\n"
        "    v = v ^ (v >> 2u64)\n"
        "    v = v ^ (v >> 1u64)\n"
        "    return i32(v & 1u64)\n"
        "}"
    ),
    "clrsb32": (
        "fn _zc_dialect_clrsb32(x: i32) -> i32 {\n"
        "    u: u32 := u32(x)\n"
        "    if x < 0i32 { u = ~u }\n"
        "    n: i32 := 0i32\n"
        "    bit: u32 := 0x40000000u32\n"
        "    for _i in 0u32..31u32 {\n"
        "        if (u & bit) != 0u32 { return n }\n"
        "        bit = bit >> 1u32\n"
        "        n = n + 1i32\n"
        "    }\n"
        "    return n\n"
        "}"
    ),
    "clrsb64": (
        "fn _zc_dialect_clrsb64(x: i64) -> i32 {\n"
        "    u: u64 := u64(x)\n"
        "    if x < 0i64 { u = ~u }\n"
        "    n: i32 := 0i32\n"
        "    bit: u64 := 0x4000000000000000u64\n"
        "    for _i in 0u32..63u32 {\n"
        "        if (u & bit) != 0u64 { return n }\n"
        "        bit = bit >> 1u64\n"
        "        n = n + 1i32\n"
        "    }\n"
        "    return n\n"
        "}"
    ),
}


@dataclass
class DialectRegistry:
    silicon_ops: Dict[str, SiliconOpSpec] = field(default_factory=dict)
    asm_index: List[Tuple[str, SiliconOpSpec]] = field(default_factory=list)
    _asm_compiled: List[Tuple[str, Pattern[str], SiliconOpSpec]] = field(default_factory=list)
    gnu_rewrites: Dict[str, GnuRewriteRule] = field(default_factory=dict)
    loaded_files: List[str] = field(default_factory=list)

    def load_file(self, path: Path) -> None:
        data = json.loads(path.read_text(encoding="utf-8"))
        default_arch = str(data.get("arch", "any")).lower()
        for entry in data.get("silicon_ops", []):
            name = str(entry["name"])
            op_id = int(entry.get("op_id", 0))
            arch = str(entry.get("arch", default_arch)).lower()
            if arch not in ARCH_IDS:
                raise ValueError(f"unknown arch `{arch}` in {path}")
            arch_id = ARCH_IDS[arch]
            kind = str(entry.get("kind", "known_silicon_op"))
            if kind not in _VALID_OP_KINDS:
                raise ValueError(f"unknown silicon op kind `{kind}` for `{name}` in {path}")
            effects = tuple(str(x).lower() for x in entry.get("effects", ["pure"]))
            laws = tuple(str(x).lower() for x in entry.get("laws", []))
            eff_mask = parse_effect_mask(effects)
            law_mask = parse_law_mask(laws)
            if law_mask != 0 and (eff_mask & IMPURE_EFFECT_MASK) != 0:
                raise ValueError(
                    f"algebraic law contradiction for `{name}` in {path}: "
                    f"effects={effects} cannot claim laws={laws}"
                )
            reads_b = int(entry.get("reads_bytes", 0))
            writes_b = int(entry.get("writes_bytes", 0))
            aara_p = int(entry.get("aara_pages", 0))
            priv_r = int(entry.get("priv_required", 0))
            pats = tuple(str(p).lower() for p in entry.get("asm_patterns", []))
            seal = compute_silicon_op_seal(
                op_id, arch_id, eff_mask, law_mask, reads_b, writes_b, aara_p, priv_r, 0
            )
            spec = SiliconOpSpec(
                name=name,
                op_id=op_id,
                arch=arch,
                arch_id=arch_id,
                effects=effects,
                effect_mask=eff_mask,
                laws=laws,
                law_mask=law_mask,
                reads_bytes=reads_b,
                writes_bytes=writes_b,
                aara_pages=aara_p,
                priv_required=priv_r,
                asm_patterns=pats,
                emit_c=str(entry.get("emit_c", "")),
                zc_hint=str(entry.get("zc_hint", "")),
                seal=seal,
                kind=kind,
            )
            key = f"{arch}:{name}"
            self.silicon_ops[key] = spec
            self.silicon_ops[name] = spec
            for pat in pats:
                if pat:
                    self.asm_index.append((pat, spec))
                    self._asm_compiled.append((pat, _compile_asm_pattern(pat), spec))

        for entry in data.get("gnu_rewrites", []):
            rule = GnuRewriteRule(
                name=str(entry["name"]),
                min_args=int(entry.get("min_args", 0)),
                max_args=int(entry.get("max_args", 0)),
                template=str(entry["template"]),
                zc_type=str(entry.get("zc_type", "i32")),
                effects=tuple(str(x).lower() for x in entry.get("effects", ["pure"])),
                helper=str(entry.get("helper", "")),
            )
            self.gnu_rewrites[rule.name] = rule

        # Keep most-specific / highest-severity patterns first for deterministic matching
        self.asm_index.sort(key=lambda pair: (-len(pair[0]), pair[1].op_id))
        self._asm_compiled.sort(key=lambda tri: (-_effect_severity(tri[2]), -len(tri[0]), tri[2].op_id))
        self.loaded_files.append(str(path))

    def match_asm_template(
        self, template: str, is_volatile: bool = False, is_goto: bool = False
    ) -> AsmMatch:
        norm_text = _normalize_asm_text(template)
        compact = " ".join(norm_text.split())
        if compact == "" or compact == '""':
            return AsmMatch(
                kind="compiler_barrier",
                op_name="compiler_barrier",
                effect_mask=EFFECT_BITS["barrier"],
                law_mask=LAW_BITS["idempotent"],
                seal=compute_silicon_op_seal(1, 0, EFFECT_BITS["barrier"], LAW_BITS["idempotent"], 0, 0, 0),
                zc_hint="compiler_barrier",
                template=template,
            )

        primary_stmts, meta_stmts = _split_pushsection_blocks(norm_text)
        primary_norm = _normalize_asm_for_match("\n".join(primary_stmts))
        full_norm = _normalize_asm_for_match(norm_text)

        meta_match: Optional[SiliconOpSpec] = None
        if meta_stmts or any(p in full_norm for p in (".altinstructions", ".smp_locks", "__jump_table", "__ex_table", "__bug_table", "_asm_extable")):
            for _pat, rx, spec in self._asm_compiled:
                if spec.kind == "alt_metadata" and rx.search(full_norm):
                    meta_match = spec
                    break

        if meta_match is not None and _is_metadata_only_asm(primary_stmts, allow_jump_stub=is_goto):
            return AsmMatch(
                kind="alt_metadata",
                op_name=f"{meta_match.arch}:{meta_match.name}",
                effect_mask=meta_match.effect_mask,
                law_mask=meta_match.law_mask,
                seal=meta_match.seal,
                zc_hint=meta_match.zc_hint or meta_match.name,
                template=template,
            )

        if not is_goto and primary_norm:
            for _pat, rx, spec in self._asm_compiled:
                if spec.kind == "known_silicon_op" and rx.search(primary_norm):
                    return AsmMatch(
                        kind="known_silicon_op",
                        op_name=f"{spec.arch}:{spec.name}",
                        effect_mask=spec.effect_mask,
                        law_mask=spec.law_mask,
                        seal=spec.seal,
                        zc_hint=spec.zc_hint or spec.name,
                        template=template,
                    )

        opaque_eff = EFFECT_BITS["opaque_asm"] | (EFFECT_BITS["barrier"] if is_volatile else 0)
        return AsmMatch(
            kind="opaque_asm",
            op_name="opaque_asm_goto" if is_goto else "opaque_asm",
            effect_mask=opaque_eff,
            law_mask=0,
            seal=compute_silicon_op_seal(9999 if is_goto else 9998, 0, opaque_eff, 0, 0, 0, 1),
            zc_hint="mmu_frame_boundary",
            template=template,
        )

    def match_gnu_call(self, name: str, args_zc: Sequence[str]) -> Optional[Tuple[str, str, str]]:
        rule = self.gnu_rewrites.get(name)
        if rule is None:
            return None
        if not (rule.min_args <= len(args_zc) <= rule.max_args):
            return None
        rendered = rule.template
        for idx, arg in enumerate(args_zc):
            rendered = rendered.replace("{" + str(idx) + "}", arg)
        return rendered, rule.zc_type, rule.helper


_DEFAULT_CACHE: Optional[DialectRegistry] = None


def load_default_dialects(extra_paths: Optional[Sequence[Path | str]] = None) -> DialectRegistry:
    global _DEFAULT_CACHE
    if extra_paths is None and _DEFAULT_CACHE is not None:
        return _DEFAULT_CACHE
    reg = DialectRegistry()
    if DEFAULT_DIALECT_DIR.is_dir():
        for jp in sorted(DEFAULT_DIALECT_DIR.glob("*.json")):
            reg.load_file(jp)
    if extra_paths:
        for ep in extra_paths:
            reg.load_file(Path(ep))
    else:
        _DEFAULT_CACHE = reg
    return reg


# Complete 81/81 capability registry mapping every `csrc/*.h` header to
# `(tier, capability_group, owner_module)` so zero runtime headers are unindexed.
SOVEREIGN_CSRC_CATALOG: Dict[str, Tuple[str, str, str]] = {
    "zc_boot_arena.h": ("L0_SILICON", "boot_arena", "sovereign_mmu"),
    "zc_dma_uma.h": ("L0_SILICON", "dma_uma_coherency", "stdlib/uma"),
    "zc_io_uring.h": ("L0_SILICON", "async_uring", "stdlib/io_uring"),
    "zc_nvme_ring.h": ("L0_SILICON", "nvme_direct_ring", "stdlib/nvme"),
    "zc_silicon_cage.h": ("L0_SILICON", "mmu_u32_cage", "silicon_dialect"),
    "zc_sovereign_mmu.h": ("L0_SILICON", "region64_dualmap_cardtable", "stdlib/sovereign"),
    "zc_cold_cage.h": ("L0_SILICON", "cold_mmu_iommu_cage", "codegen_c11"),
    "zc_syscall_batch.h": ("L0_SILICON", "syscall_batching", "csrc_runtime"),
    "zc_syscall_math.h": ("L0_SILICON", "syscall_math", "csrc_runtime"),
    "zc_supercore.h": ("L0_SILICON", "supercore_pinning", "csrc_runtime"),
    "zclang_rt.h": ("L0_SILICON", "core_c11_runtime", "codegen_c11"),
    "zclang_std_shim_inline.h": ("L0_SILICON", "std_shim_inline", "csrc_runtime"),
    "zc_aara_stack.h": ("L1_MEMORY", "aara_linear_stack", "aara_verifier"),
    "zc_bipolar_zipper_logaara.h": ("L1_MEMORY", "bipolar_zipper_arena", "storage_coloring"),
    "zc_fiber_dyn.h": ("L1_MEMORY", "soa_dyn_fiber", "codegen_c11"),
    "zc_inplace_mutation.h": ("L1_MEMORY", "fbip_inplace_reuse", "storage_coloring"),
    "zc_living_fiber.h": ("L1_MEMORY", "mmap_living_fiber", "stdlib/sovereign"),
    "zc_mmu_arena.h": ("L1_MEMORY", "mmu_bump_arena", "codegen_c11"),
    "zc_multi_bipolar.h": ("L1_MEMORY", "multi_lane_bipolar", "storage_coloring"),
    "zc_numa_pool.h": ("L1_MEMORY", "numa_page_pool", "csrc_runtime"),
    "zc_packed_compact.h": ("L1_MEMORY", "packed_reloc_compact", "codegen_c11"),
    "zc_region_dps.h": ("L1_MEMORY", "region_dps_alloc", "qtt_regions"),
    "zc_ultra_mem.h": ("L1_MEMORY", "ultra_mem_tiering", "stdlib/ultra_mem"),
    "zc_vmem.h": ("L1_MEMORY", "virtual_mem_region", "stdlib/vmem"),
    "zc_bridge_shm.h": ("L2_DATAPLANE", "shm_ring_bridge", "stdlib/bridge"),
    "zc_dataplane.h": ("L2_DATAPLANE", "zero_copy_dataplane", "stdlib/dataplane"),
    "zc_dbsp.h": ("L2_DATAPLANE", "dbsp_incremental_zset", "codegen_c11"),
    "zc_frame_sync_v1.h": ("L2_DATAPLANE", "frame_sync_protocol", "csrc_runtime"),
    "zc_holographic_eval.h": ("L2_DATAPLANE", "holographic_lazy_semigroup_eval", "stdlib/holographic"),
    "zc_interaction_swarm.h": ("L2_DATAPLANE", "interaction_swarm_sovereign_ipc", "stdlib/swarm"),
    "zc_module_cjo.h": ("L3_COMPILER", "chir_zcm_zero_copy_module_cache", "zclang/cangjie_chir_opt"),
    "zc_posix_fastfork.h": ("L2_DATAPLANE", "posix_isolated_zero_syscall_fork", "zclang/posix_escape_lowering"),
    "zc_posix_fastipc.h": ("L2_DATAPLANE", "posix_zero_syscall_sockpair_anon_mmap", "zclang/posix_escape_lowering"),
    "zc_posix_fastpipe.h": ("L2_DATAPLANE", "posix_escape_zero_syscall_pipe", "zclang/posix_escape_lowering"),
    "zc_posix_fastsync.h": ("L2_DATAPLANE", "posix_zero_syscall_mutex_sem_idcache", "zclang/posix_escape_lowering"),
    "zc_posix_fasttmp.h": ("L2_DATAPLANE", "posix_zero_syscall_ram_tmpfile", "zclang/posix_escape_lowering"),
    "zc_runara_2d.h": ("L2_DATAPLANE", "runara_leif_2d_instanced_batch_atlas", "csrc_runtime"),
    "zc_virtio_vrooom.h": ("L2_DATAPLANE", "virtio14_vrooom_wuffs_minimalloc", "stdlib/virtio_vrooom"),
    "zc_zword_store.h": ("L3_COMPILER", "zword_zero_copy_provenance_store", "zclang/zword_harvest"),
    "zc_qr_oracle.h": ("L3_COMPILER", "qr_40l_bitnet_gf256_micro_oracle", "zclang/backend_tournament"),
    "zc_layered_2d.h": ("L3_ALGEBRA", "layered_2d_morton_triplane_dbsp", "csrc_runtime"),
    "zc_slice_qr.h": ("L3_ALGEBRA", "slice_qr_triplane_ternary_lean_cert", "lean4/ZcvidSliceQrProof"),
    "zc_word_cert_tcb.h": ("L3_COMPILER", "word_packed_tcb_egraph_expl_cert", "lean4/ZcvidBootstrapGateProof"),
    "zc_qr_int_transformer_w7.h": ("L3_ALGEBRA", "qr_v40l_zerofloat_int_transformer_zci7", "lean4/ZcvidSubBitVqIntTransformer"),
    "zc_scx_biglittle.h": ("L2_DATAPLANE", "scx_biglittle_pe_cluster_uma_sched", "lean4/ZcvidPreemptEvacBigLittle"),
    "zc_scx_multirate_4party.h": ("L2_DATAPLANE", "scx_multirate_4party_sched", "csrc_runtime"),
    "zc_scx_dvfs_conformal.h": ("L2_DATAPLANE", "scx_dvfs_conformal_sched", "csrc_runtime"),
    "zc_scx_uma_robust.h": ("L2_DATAPLANE", "scx_uma_robust_sched", "csrc_runtime"),
    "zc_uma_3party_mpam.h": ("L2_DATAPLANE", "uma_3party_mpam_qos", "csrc_runtime"),
    "zc_real_ebpf_vm.h": ("L2_DATAPLANE", "real_elf64_ebpf_verifier_and_vm", "lean4/ZcvidRealEbpfIsa"),
    "zc_hetero_mda.h": ("L2_DATAPLANE", "hetero_mda_sfr_cpu_simplifier_gate", "lean4/ZcvidHeteroMdaProof"),
    "zc_mm333_worldrec.h": ("L3_ALGEBRA", "mm333_ks51_w1_55_world_record_matmul", "lean4/ZcvidMm333WorldRec"),
    "zc_par_for.h": ("L2_DATAPLANE", "fork_join_par_for", "phase_scheduler"),
    "zc_plat_state.h": ("L2_DATAPLANE", "platform_state", "csrc_runtime"),
    "zc_sim_dst.h": ("L2_DATAPLANE", "deterministic_sim_dst", "stdlib/sim"),
    "zc_structured_concurrency.h": ("L2_DATAPLANE", "structured_concurrency", "phase_scheduler"),
    "zc_table_state.h": ("L2_DATAPLANE", "state_partitioned_tables", "codegen_c11"),
    "zc_algebraic_layout.h": ("L3_ALGEBRA", "algebraic_soa_layout", "storage_coloring"),
    "zc_amac.h": ("L3_ALGEBRA", "amac_lookup_pipeline", "csrc_runtime"),
    "zc_blackbox_accel.h": ("L3_ALGEBRA", "blackbox_affine_accel", "agnostic_complexity"),
    "zc_blackbox_wfa.h": ("L3_ALGEBRA", "weighted_finite_automata", "agnostic_complexity"),
    "zc_cldms.h": ("L3_ALGEBRA", "cldms_ring_algebra", "stdlib/ring_algebra"),
    "zc_gf256_simd.h": ("L3_ALGEBRA", "gf256_simd_ec", "stdlib/zcrudp"),
    "zc_magic_div_gen.h": ("L3_ALGEBRA", "magic_div_lean_gen", "codegen_c11"),
    "zc_magic_div_simd.h": ("L3_ALGEBRA", "magic_div_simd", "codegen_c11"),
    "zc_morton_tile.h": ("L3_ALGEBRA", "morton_zorder_tiling", "loop_fusion"),
    "zc_ntt_conv.h": ("L3_ALGEBRA", "ntt_convolution_mod_p", "agnostic_complexity"),
    "zc_recursion_closures.h": ("L3_ALGEBRA", "apa_recursion_closures", "apa_recursion"),
    "zc_tree_monoid.h": ("L3_ALGEBRA", "tree_monoid_fold", "agnostic_complexity"),
    "zc_trop_lens.h": ("L3_ALGEBRA", "tropical_lens_opt", "egraph_opt"),
    "zc_walsh_delsarte.h": ("L3_ALGEBRA", "walsh_delsarte_transform", "csrc_runtime"),
    "zc_capsule.h": ("L4_CAPSULE", "capsule_v2_runtime", "capsule_border"),
    "zc_capsule_v3.h": ("L4_CAPSULE", "capsule_v3_rvsdg_eval", "codegen_c11"),
    "zc_capsule_v3_native.h": ("L4_CAPSULE", "capsule_v3_dualmap_native", "codegen_c11"),
    "zc_certified_flat_comp.h": ("L4_CAPSULE", "certified_flat_compiler", "csrc_runtime"),
    "zc_ebpf_gen.h": ("L4_CAPSULE", "ebpf_safe_emitter", "csrc_runtime"),
    "zc_late_reproj_v2.h": ("L4_CAPSULE", "late_reprojection_v2", "csrc_runtime"),
    "zc_vm_graph.h": ("L4_CAPSULE", "vm_graph_runtime", "codegen_c11"),
    "zc_ai_fabric.h": ("L5_AI_GFX", "ai_interconnect_fabric", "stdlib/interconnect"),
    "zc_ai_infer.h": ("L5_AI_GFX", "ai_inference_runtime", "stdlib/ai_infer"),
    "zc_clifford_vq.h": ("L5_AI_GFX", "clifford_vector_quant", "stdlib/codec"),
    "zc_gguf.h": ("L5_AI_GFX", "gguf_zero_copy_loader", "stdlib/ai_infer"),
    "zc_gpu_runtime.h": ("L5_AI_GFX", "gpu_compute_runtime", "codegen_c11"),
    "zc_jev_mor.h": ("L5_AI_GFX", "jev_mor_kernel", "csrc_runtime"),
    "zc_leech_vq.h": ("L5_AI_GFX", "leech_lattice_vq", "stdlib/codec"),
    "zc_nnue_q20.h": ("L5_AI_GFX", "nnue_q20_exact_int", "nnue_q20"),
    "zc_sparse_sdf.h": ("L5_AI_GFX", "sparse_sdf_geometry", "csrc_runtime"),
    "zc_subbit_codec.h": ("L5_AI_GFX", "subbit_entropy_codec", "stdlib/codec"),
    "zc_crypto.h": ("L6_NET_DIST", "constant_time_crypto", "csrc_runtime"),
    "zc_quorum_spectral.h": ("L6_NET_DIST", "quorum_spectral_sync", "stdlib/quorum"),
    "zcrudp_dma_wrap.h": ("L6_NET_DIST", "zcrudp_dma_wrap", "stdlib/zcrudp"),
    "zcrudp_fec_ge.h": ("L6_NET_DIST", "zcrudp_gilbert_elliott_fec", "stdlib/zcrudp"),
    "zcrudp_mixed_scheduler.h": ("L6_NET_DIST", "zcrudp_mixed_scheduler", "stdlib/zcrudp"),
    "zcrudp_multipath_fec.h": ("L6_NET_DIST", "zcrudp_multipath_fec", "stdlib/zcrudp"),
    "zcrudp_pacer_hull.h": ("L6_NET_DIST", "zcrudp_convex_hull_pacer", "stdlib/zcrudp"),
    "zc_farkas_cert.h": ("L7_CERT_VERIF", "farkas_runtime_cert", "contract_verifier"),
    "zc_farkas_cert_gen.h": ("L7_CERT_VERIF", "farkas_lean_gen", "contract_verifier"),
    "zc_memcheck.h": ("L7_CERT_VERIF", "memcheck_shadow", "driver"),
    "zc_memcheck_cpu.h": ("L7_CERT_VERIF", "memcheck_cpu_vex_vbits", "driver"),
    "zc_spectral_cert.h": ("L7_CERT_VERIF", "spectral_certificate", "contract_verifier"),
    "zc_zerocopy_validator_gen.h": ("L7_CERT_VERIF", "dag_wire_lean_gen", "codegen_c11"),
    "zcvid_blackbox_core_gen.h": ("L7_CERT_VERIF", "blackbox_lean_gen", "agnostic_complexity"),
    "zcvid_capsule_v3_gen.h": ("L7_CERT_VERIF", "capsule_v3_lean_gen", "codegen_c11"),
    "zcvid_capsule_validator_gen.h": ("L7_CERT_VERIF", "capsule_v2_lean_gen", "capsule_border"),
    "zcvid_silicon_dialect_gen.h": ("L7_CERT_VERIF", "silicon_dialect_lean_gen", "silicon_dialect"),
}
