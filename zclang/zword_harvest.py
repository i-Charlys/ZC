"""Harvested Binary Reverse-Engineering & Execution-Verification Engines (`zclang/zword_harvest.py`).

Pure stdlib Python, zero floats, zero `ast.Div` (`/`), built directly on
`zclang/binary_tap.py`'s ELF64, AArch64, and x86-64 decoders:

  1. `sweep_elf64_provenance(data)`        — executable symbol inventory + SHA-256 provenance
  2. `analyze_callee_effects(sweep)`       — call-graph fixed-point effect bitmask inference
  3. `recover_jump_tables(insns, arch)`    — bounded switch jump-table pattern recovery
  4. `diff_elf64_binaries(data_a, data_b)` — structural function diff (name + sig_hash64)
  5. `emulate_fn_concrete(insns, arch, args, max_steps=10000)` — bounded 64-bit micro-emulator
  6. `index_strings_and_sigs(data, min_len=4)` — `.rodata` ASCII strings + function fingerprints
"""

from __future__ import annotations

import hashlib
import struct
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from zclang.binary_tap import (
    A64Insn,
    Elf64Image,
    ElfSection,
    ElfSymbol,
    HEURISTIC_INFERRED,
    STT_FUNC,
    X64Insn,
    decode_a64_stream,
    decode_x86_64_stream,
    extract_elf64_function,
    parse_elf64,
)

# ---------------------------------------------------------------------------
# Constants (pure integers, zero floats)
# ---------------------------------------------------------------------------

_U64_MASK = 0xFFFFFFFFFFFFFFFF
_I64_SIGN = 0x8000000000000000
_U64_MOD = 0x10000000000000000

_SHF_EXECINSTR = 0x4

_FNV64_OFFSET = 0xCBF29CE484222325
_FNV64_PRIME = 0x100000001B3

# Callee effect bitmasks
EFF_PURE = 0
EFF_READS_MEM = 1 << 0
EFF_WRITES_MEM = 1 << 1
EFF_VOID_RET = 1 << 2
EFF_NORETURN = 1 << 3

_EFF_NAMES: Tuple[Tuple[int, str], ...] = (
    (EFF_READS_MEM, "READS_MEM"),
    (EFF_WRITES_MEM, "WRITES_MEM"),
    (EFF_VOID_RET, "VOID_RET"),
    (EFF_NORETURN, "NORETURN"),
)

_X64_SYSV_ARG_REGS: Tuple[int, ...] = (7, 6, 2, 1, 8, 9)  # rdi, rsi, rdx, rcx, r8, r9
_X64_RSP = 4
_X64_RAX = 0
_A64_SP_INIT = 0x7FFF0000


def _to_u64(val: int) -> int:
    return val & _U64_MASK


def _to_s64(val: int) -> int:
    u = val & _U64_MASK
    return u - _U64_MOD if (u & _I64_SIGN) else u


def _hex64(val: int) -> str:
    return f"0x{_to_u64(val):016x}"


def _fnv1a_64_tokens(tokens: Sequence[str]) -> str:
    h = _FNV64_OFFSET
    for tok in tokens:
        for b in tok.encode("ascii", errors="replace"):
            h = ((h ^ b) * _FNV64_PRIME) & _U64_MASK
        h = ((h ^ 0xFF) * _FNV64_PRIME) & _U64_MASK
    return _hex64(h)


def _compute_sig_hash64(insns: Sequence[Any], arch: str) -> str:
    """Compute a normalized opcode-mask 64-bit fingerprint invariant to addresses/offsets."""
    tokens: List[str] = [arch]
    for ins in insns:
        m = ins.mnemonic
        if arch == "aarch64":
            sf = "F" if getattr(ins, "set_flags", False) else "-"
            sk = getattr(ins, "shift_kind", "")
            tokens.append(f"{m}:{sf}:{sk}")
        else:
            sz = "64" if getattr(ins, "is_64", True) else "32"
            hi = "I" if getattr(ins, "has_imm", False) else "-"
            tokens.append(f"{m}:{sz}:{hi}")
    return _fnv1a_64_tokens(tokens)


def _symbol_file_off(img: Elf64Image, sym: ElfSymbol, data_len: int) -> Optional[int]:
    if 0 < sym.st_shndx < len(img.sections):
        sec = img.sections[sym.st_shndx]
        if sec.sh_addr > 0 and sym.st_value >= sec.sh_addr:
            foff = sec.sh_offset + (sym.st_value - sec.sh_addr)
            if 0 <= foff and foff + sym.st_size <= data_len:
                return foff
        if sec.sh_offset + sym.st_value + sym.st_size <= data_len:
            return sec.sh_offset + sym.st_value
    for sec in img.sections:
        if sec.sh_addr > 0 and sec.sh_addr <= sym.st_value and sym.st_value + sym.st_size <= sec.sh_addr + sec.sh_size:
            foff = sec.sh_offset + (sym.st_value - sec.sh_addr)
            if 0 <= foff and foff + sym.st_size <= data_len:
                return foff
    return None


def _is_exec_symbol(img: Elf64Image, sym: ElfSymbol) -> bool:
    if (sym.st_info & 0xF) != STT_FUNC or sym.st_size <= 0:
        return False
    if 0 < sym.st_shndx < len(img.sections):
        sec = img.sections[sym.st_shndx]
        if sec.sh_flags != 0:
            return (sec.sh_flags & _SHF_EXECINSTR) != 0
        return sec.name in (".text", ".plt", ".init", ".fini") or sec.name.startswith(".text.")
    return False


def _decode_stream(raw: bytes, arch: str, file_off: int, vaddr: int) -> List[Any]:
    if arch == "aarch64":
        return decode_a64_stream(raw, base_file_off=file_off, base_vaddr=vaddr)
    if arch == "x86_64":
        return decode_x86_64_stream(raw, base_file_off=file_off, base_vaddr=vaddr)
    return []


def _local_effect_hints(insns: Sequence[Any], arch: str, fn_vaddr: int, fn_size: int) -> Dict[str, Any]:
    reads_mem = False
    writes_mem = False
    writes_ret_reg = False
    uses_arg0_as_base = False
    has_ret = False
    has_external_call = False
    has_loop_or_jmp = False
    fn_end = fn_vaddr + fn_size

    if arch == "aarch64":
        for ins in insns:
            m = ins.mnemonic
            if m == "ret":
                has_ret = True
            elif m == "ldr_imm":
                if ins.rn != 31:
                    reads_mem = True
                    if ins.rn == 0:
                        uses_arg0_as_base = True
            elif m == "ldp":
                if ins.rn != 31:
                    reads_mem = True
                    if ins.rn == 0:
                        uses_arg0_as_base = True
            elif m == "str_imm":
                if ins.rn != 31:
                    writes_mem = True
                    if ins.rn == 0:
                        uses_arg0_as_base = True
            elif m == "stp":
                if ins.rn != 31:
                    writes_mem = True
                    if ins.rn == 0:
                        uses_arg0_as_base = True
            elif m in ("bl", "blr"):
                has_external_call = True
            elif m in ("b", "b.cond", "cbz", "cbnz"):
                if ins.target_vaddr >= 0 and fn_vaddr <= ins.target_vaddr < fn_end:
                    has_loop_or_jmp = True
            if (
                ins.rd == 0
                and m not in ("str_imm", "stp", "ret", "nop", "dmb_ish", "b", "b.cond", "cbz", "cbnz", "bl", "br", "blr", "OPAQUE_ASM")
                and not ins.set_flags
            ):
                writes_ret_reg = True
    elif arch == "x86_64":
        for ins in insns:
            m = ins.mnemonic
            if m == "ret":
                has_ret = True
            elif m == "call":
                has_external_call = True
            elif m in ("jmp", "jcc"):
                if ins.target_vaddr >= 0 and fn_vaddr <= ins.target_vaddr < fn_end:
                    has_loop_or_jmp = True
            if (
                ins.dst == _X64_RAX
                and m not in ("cmp", "test", "push", "ret", "nop", "jmp", "jcc", "call", "OPAQUE_ASM")
            ):
                writes_ret_reg = True

    return {
        "reads_mem": reads_mem,
        "writes_mem": writes_mem,
        "writes_ret_reg": writes_ret_reg,
        "uses_arg0_as_base": uses_arg0_as_base,
        "has_ret": has_ret,
        "has_external_call": has_external_call,
        "has_loop_or_jmp": has_loop_or_jmp,
    }


# ---------------------------------------------------------------------------
# Engine 1: sweep_elf64_provenance
# ---------------------------------------------------------------------------

def sweep_elf64_provenance(data: bytes) -> Dict[str, Any]:
    """Parse ELF64 symbols and disassemble every executable function with SHA-256 provenance."""
    img = parse_elf64(data)
    arch = img.arch

    # Deduplicate by (name, vaddr), preferring .symtab over .dynsym
    chosen: Dict[Tuple[str, int], ElfSymbol] = {}
    for sym in img.symbols:
        if not _is_exec_symbol(img, sym):
            continue
        key = (sym.name, sym.st_value)
        prev = chosen.get(key)
        if prev is None or (prev.is_dynsym and not sym.is_dynsym):
            chosen[key] = sym

    sym_by_vaddr: Dict[int, str] = {}
    for sym in chosen.values():
        sym_by_vaddr.setdefault(sym.st_value, sym.name)

    functions: List[Dict[str, Any]] = []
    for sym in sorted(chosen.values(), key=lambda s: (s.st_value, s.name)):
        foff = _symbol_file_off(img, sym, len(data))
        if foff is None:
            continue
        raw = data[foff : foff + sym.st_size]
        raw_sha256 = hashlib.sha256(raw).hexdigest()
        insns = _decode_stream(raw, arch, foff, sym.st_value)

        if arch == "aarch64":
            decoded_bytes = len(insns) * 4
        elif arch == "x86_64":
            decoded_bytes = sum(ins.length for ins in insns)
        else:
            decoded_bytes = 0

        opaque_count = sum(1 for ins in insns if ins.mnemonic == "OPAQUE_ASM")
        complete = (
            arch in ("aarch64", "x86_64")
            and opaque_count == 0
            and decoded_bytes == sym.st_size
            and len(insns) > 0
        )
        status = "COMPLETE" if complete else "PARTIAL"
        evidence = "DIRECT_READ" if complete else "INFERRED"
        sig_hash64 = _compute_sig_hash64(insns, arch)

        fn_end = sym.st_value + sym.st_size
        call_set: Set[str] = set()
        ref_set: Set[str] = set()

        for ins in insns:
            m = ins.mnemonic
            tv = getattr(ins, "target_vaddr", -1)
            if arch == "aarch64":
                if m == "bl" and tv >= 0:
                    call_set.add(sym_by_vaddr.get(tv, _hex64(tv)))
                elif m == "b" and tv >= 0 and not (sym.st_value <= tv < fn_end):
                    call_set.add(sym_by_vaddr.get(tv, _hex64(tv)))
                elif m in ("adr", "adrp") and tv >= 0:
                    ref_set.add(_hex64(tv))
                elif m == "b.cond" and tv >= 0 and not (sym.st_value <= tv < fn_end):
                    ref_set.add(_hex64(tv))
            elif arch == "x86_64":
                if m == "call" and tv >= 0:
                    call_set.add(sym_by_vaddr.get(tv, _hex64(tv)))
                elif m == "jmp" and tv >= 0 and not (sym.st_value <= tv < fn_end):
                    call_set.add(sym_by_vaddr.get(tv, _hex64(tv)))
                elif m == "jcc" and tv >= 0 and not (sym.st_value <= tv < fn_end):
                    ref_set.add(_hex64(tv))

        local_hints = _local_effect_hints(insns, arch, sym.st_value, sym.st_size)

        functions.append(
            {
                "calls": sorted(call_set),
                "evidence": evidence,
                "file_off": foff,
                "insn_count": len(insns),
                "local_effects": local_hints,
                "name": sym.name,
                "opaque_count": opaque_count,
                "raw_bytes_sha256": raw_sha256,
                "raw_refs": sorted(ref_set),
                "sig_hash64": sig_hash64,
                "size_bytes": sym.st_size,
                "status": status,
                "vaddr": sym.st_value,
            }
        )

    return {
        "arch": arch,
        "function_count": len(functions),
        "functions": functions,
        "machine": img.machine,
    }


# ---------------------------------------------------------------------------
# Engine 2: analyze_callee_effects
# ---------------------------------------------------------------------------

def _effect_flags(mask: int) -> List[str]:
    if mask == EFF_PURE:
        return ["PURE"]
    flags: List[str] = []
    for bit, label in _EFF_NAMES:
        if mask & bit:
            flags.append(label)
    return flags


def analyze_callee_effects(sweep: Dict[str, Any]) -> Dict[str, Any]:
    """Fixed-point call-graph pass inferring per-function effect bitmasks."""
    funcs: List[Dict[str, Any]] = list(sweep.get("functions", []))
    by_name: Dict[str, Dict[str, Any]] = {f["name"]: f for f in funcs}
    masks: Dict[str, int] = {}

    for f in funcs:
        name = f["name"]
        hints = f.get("local_effects", {})
        mask = EFF_PURE
        reads_mem = bool(hints.get("reads_mem", False))
        writes_mem = bool(hints.get("writes_mem", False))
        writes_ret = bool(hints.get("writes_ret_reg", False))
        uses_arg0_base = bool(hints.get("uses_arg0_as_base", False))
        has_ret = bool(hints.get("has_ret", False))
        has_loop_or_jmp = bool(hints.get("has_loop_or_jmp", False))
        if reads_mem:
            mask |= EFF_READS_MEM
        if writes_mem:
            mask |= EFF_WRITES_MEM
        if has_ret and writes_mem and not writes_ret and uses_arg0_base:
            mask |= EFF_VOID_RET
        if not has_ret and has_loop_or_jmp and not f.get("calls"):
            mask |= EFF_NORETURN
        masks[name] = mask

    max_iters = len(funcs) + 2
    iters = 0
    converged = False
    for _ in range(max_iters):
        iters += 1
        changed = False
        for f in funcs:
            name = f["name"]
            cur = masks[name]
            nxt = cur
            callees = f.get("calls", [])
            for callee in callees:
                if callee in masks:
                    nxt |= masks[callee] & (EFF_READS_MEM | EFF_WRITES_MEM)
            if callees and all(c in masks and (masks[c] & EFF_NORETURN) for c in callees):
                if not f.get("local_effects", {}).get("has_ret", False):
                    nxt |= EFF_NORETURN
            if nxt != cur:
                masks[name] = nxt
                changed = True
        if not changed:
            converged = True
            break

    effects: Dict[str, Dict[str, Any]] = {}
    for name in sorted(by_name.keys()):
        mask = masks[name]
        effects[name] = {
            "bitmask": mask,
            "evidence": "INFERRED",
            "flags": _effect_flags(mask),
        }

    return {
        "converged": converged,
        "effects": effects,
        "iterations": iters,
    }


# ---------------------------------------------------------------------------
# Engine 3: recover_jump_tables
# ---------------------------------------------------------------------------

def recover_jump_tables(insns: Sequence[Any], arch: str) -> List[Dict[str, Any]]:
    """Detect bounded switch jump-table patterns (`cmp reg, N` + unsigned `hi`/`a` + indexed dispatch)."""
    tables: List[Dict[str, Any]] = []
    n = len(insns)

    if arch == "aarch64":
        for i in range(n):
            cmp_ins = insns[i]
            if not (cmp_ins.mnemonic == "sub_imm" and cmp_ins.set_flags and cmp_ins.rd == 31 and cmp_ins.imm >= 0):
                continue
            # Look for unsigned `b.hi` within next 4 instructions
            bhi_idx = -1
            bhi_end = min(n, i + 5)
            for j in range(i + 1, bhi_end):
                cand = insns[j]
                if cand.mnemonic == "b.cond" and cand.cond == "hi":
                    bhi_idx = j
                    break
            if bhi_idx < 0:
                continue
            # Look for table base/load/indirect branch within next 8 instructions
            has_table_addr = False
            br_ins: Optional[A64Insn] = None
            disp_end = min(n, bhi_idx + 9)
            for k in range(bhi_idx + 1, disp_end):
                c = insns[k]
                if c.mnemonic in ("adr", "adrp", "ldr_imm"):
                    has_table_addr = True
                if c.mnemonic == "br":
                    br_ins = c
                    break
            if br_ins is not None or has_table_addr:
                default_target = insns[bhi_idx].target_vaddr
                tables.append(
                    {
                        "arch": arch,
                        "bound_imm": cmp_ins.imm,
                        "branch_vaddr": br_ins.vaddr if br_ins is not None else insns[bhi_idx].vaddr,
                        "case_count": cmp_ins.imm + 1,
                        "cmp_vaddr": cmp_ins.vaddr,
                        "default_target": default_target,
                        "evidence": "INFERRED",
                        "index_reg": f"x{cmp_ins.rn}",
                    }
                )
    elif arch == "x86_64":
        for i in range(n):
            cmp_ins = insns[i]
            if not (cmp_ins.mnemonic == "cmp" and cmp_ins.has_imm and cmp_ins.imm >= 0):
                continue
            ja_idx = -1
            ja_end = min(n, i + 5)
            for j in range(i + 1, ja_end):
                cand = insns[j]
                if cand.mnemonic == "jcc" and cand.cond == "a":
                    ja_idx = j
                    break
            if ja_idx < 0:
                continue
            has_indexed = False
            disp_vaddr = insns[ja_idx].vaddr
            disp_end = min(n, ja_idx + 9)
            for k in range(ja_idx + 1, disp_end):
                c = insns[k]
                if c.mnemonic == "lea" and c.index >= 0:
                    has_indexed = True
                    disp_vaddr = c.vaddr
                if c.mnemonic == "jmp" and c.target_vaddr < 0:
                    has_indexed = True
                    disp_vaddr = c.vaddr
                    break
                if c.mnemonic == "OPAQUE_ASM" and has_indexed:
                    disp_vaddr = c.vaddr
                    break
            if has_indexed:
                tables.append(
                    {
                        "arch": arch,
                        "bound_imm": cmp_ins.imm,
                        "branch_vaddr": disp_vaddr,
                        "case_count": cmp_ins.imm + 1,
                        "cmp_vaddr": cmp_ins.vaddr,
                        "default_target": insns[ja_idx].target_vaddr,
                        "evidence": "INFERRED",
                        "index_reg": f"r{cmp_ins.dst}",
                    }
                )

    return tables


# ---------------------------------------------------------------------------
# Engine 4: diff_elf64_binaries
# ---------------------------------------------------------------------------

def diff_elf64_binaries(data_a: bytes, data_b: bytes) -> Dict[str, Any]:
    """Structural function diff comparing two ELF64 binaries by name with sig_hash64 fallback."""
    sweep_a = sweep_elf64_provenance(data_a)
    sweep_b = sweep_elf64_provenance(data_b)

    funcs_a: Dict[str, Dict[str, Any]] = {f["name"]: f for f in sweep_a["functions"]}
    funcs_b: Dict[str, Dict[str, Any]] = {f["name"]: f for f in sweep_b["functions"]}

    matched_a: Set[str] = set()
    matched_b: Set[str] = set()
    entries: List[Dict[str, Any]] = []

    # Pass 1: exact symbol name match
    for name in sorted(funcs_a.keys()):
        if name not in funcs_b:
            continue
        fa = funcs_a[name]
        fb = funcs_b[name]
        matched_a.add(name)
        matched_b.add(name)
        if fa["raw_bytes_sha256"] == fb["raw_bytes_sha256"]:
            entries.append(
                {
                    "insn_count_delta": 0,
                    "matched_by": "name",
                    "name": name,
                    "sha256_a": fa["raw_bytes_sha256"],
                    "sha256_b": fb["raw_bytes_sha256"],
                    "sig_match": True,
                    "size_delta": 0,
                    "status": "UNCHANGED",
                    "vaddr_delta": fb["vaddr"] - fa["vaddr"],
                }
            )
        else:
            entries.append(
                {
                    "insn_count_delta": fb["insn_count"] - fa["insn_count"],
                    "matched_by": "name",
                    "name": name,
                    "sha256_a": fa["raw_bytes_sha256"],
                    "sha256_b": fb["raw_bytes_sha256"],
                    "sig_match": fa["sig_hash64"] == fb["sig_hash64"],
                    "size_delta": fb["size_bytes"] - fa["size_bytes"],
                    "status": "MODIFIED",
                    "vaddr_delta": fb["vaddr"] - fa["vaddr"],
                }
            )

    # Pass 2: unique sig_hash64 fallback for unmatched / stripped symbols
    unmatched_a = [funcs_a[k] for k in sorted(funcs_a.keys()) if k not in matched_a]
    unmatched_b = [funcs_b[k] for k in sorted(funcs_b.keys()) if k not in matched_b]

    sig_map_a: Dict[str, List[Dict[str, Any]]] = {}
    for fa in unmatched_a:
        sig_map_a.setdefault(fa["sig_hash64"], []).append(fa)
    sig_map_b: Dict[str, List[Dict[str, Any]]] = {}
    for fb in unmatched_b:
        sig_map_b.setdefault(fb["sig_hash64"], []).append(fb)

    for sig in sorted(sig_map_a.keys()):
        if len(sig_map_a[sig]) == 1 and len(sig_map_b.get(sig, [])) == 1:
            fa = sig_map_a[sig][0]
            fb = sig_map_b[sig][0]
            matched_a.add(fa["name"])
            matched_b.add(fb["name"])
            same = fa["raw_bytes_sha256"] == fb["raw_bytes_sha256"]
            entries.append(
                {
                    "insn_count_delta": fb["insn_count"] - fa["insn_count"],
                    "matched_by": "sig_hash64",
                    "name": fa["name"],
                    "name_b": fb["name"],
                    "sha256_a": fa["raw_bytes_sha256"],
                    "sha256_b": fb["raw_bytes_sha256"],
                    "sig_match": True,
                    "size_delta": fb["size_bytes"] - fa["size_bytes"],
                    "status": "UNCHANGED" if same else "MODIFIED",
                    "vaddr_delta": fb["vaddr"] - fa["vaddr"],
                }
            )

    for name in sorted(funcs_a.keys()):
        if name not in matched_a:
            fa = funcs_a[name]
            entries.append(
                {
                    "name": name,
                    "sha256_a": fa["raw_bytes_sha256"],
                    "size_bytes": fa["size_bytes"],
                    "status": "REMOVED",
                    "vaddr": fa["vaddr"],
                }
            )

    for name in sorted(funcs_b.keys()):
        if name not in matched_b:
            fb = funcs_b[name]
            entries.append(
                {
                    "name": name,
                    "sha256_b": fb["raw_bytes_sha256"],
                    "size_bytes": fb["size_bytes"],
                    "status": "ADDED",
                    "vaddr": fb["vaddr"],
                }
            )

    entries.sort(key=lambda e: (e["status"], e["name"]))
    counts = {"ADDED": 0, "MODIFIED": 0, "REMOVED": 0, "UNCHANGED": 0}
    for e in entries:
        counts[e["status"]] += 1

    return {
        "arch_a": sweep_a["arch"],
        "arch_b": sweep_b["arch"],
        "counts": counts,
        "functions": entries,
    }


# ---------------------------------------------------------------------------
# Engine 5: emulate_fn_concrete
# ---------------------------------------------------------------------------

def _apply_a64_shift(val: int, kind: str, amt: int) -> int:
    sh = amt & 63
    if sh == 0:
        return _to_u64(val)
    u = _to_u64(val)
    if kind == "lsl":
        return _to_u64(u << sh)
    if kind == "lsr":
        return _to_u64(u >> sh)
    if kind == "asr":
        return _to_u64(_to_s64(u) >> sh)
    if kind == "ror":
        return _to_u64((u >> sh) | (u << (64 - sh)))
    return u


def _eval_flags_sub(a: int, b: int) -> Tuple[bool, bool, bool, bool]:
    """Compute (N, Z, C, V) for 64-bit subtraction `a - b`."""
    ua = _to_u64(a)
    ub = _to_u64(b)
    ur = _to_u64(ua - ub)
    sa = _to_s64(ua)
    sb = _to_s64(ub)
    sr = _to_s64(ur)
    n_flag = (ur & _I64_SIGN) != 0
    z_flag = ur == 0
    c_flag = ua >= ub
    v_flag = ((sa < 0) != (sb < 0)) and ((sr < 0) != (sa < 0))
    return (n_flag, z_flag, c_flag, v_flag)


def _eval_flags_add(a: int, b: int) -> Tuple[bool, bool, bool, bool]:
    """Compute (N, Z, C, V) for 64-bit addition `a + b`."""
    ua = _to_u64(a)
    ub = _to_u64(b)
    total = ua + ub
    ur = _to_u64(total)
    sa = _to_s64(ua)
    sb = _to_s64(ub)
    sr = _to_s64(ur)
    n_flag = (ur & _I64_SIGN) != 0
    z_flag = ur == 0
    c_flag = total >= _U64_MOD
    v_flag = ((sa < 0) == (sb < 0)) and ((sr < 0) != (sa < 0))
    return (n_flag, z_flag, c_flag, v_flag)


def _eval_flags_logic(r: int) -> Tuple[bool, bool, bool, bool]:
    ur = _to_u64(r)
    return ((ur & _I64_SIGN) != 0, ur == 0, False, False)


def _check_a64_cond(cond: str, nzcv: Tuple[bool, bool, bool, bool]) -> bool:
    n_f, z_f, c_f, v_f = nzcv
    if cond == "eq":
        return z_f
    if cond == "ne":
        return not z_f
    if cond == "cs":
        return c_f
    if cond == "cc":
        return not c_f
    if cond == "mi":
        return n_f
    if cond == "pl":
        return not n_f
    if cond == "vs":
        return v_f
    if cond == "vc":
        return not v_f
    if cond == "hi":
        return c_f and not z_f
    if cond == "ls":
        return (not c_f) or z_f
    if cond == "ge":
        return n_f == v_f
    if cond == "lt":
        return n_f != v_f
    if cond == "gt":
        return (not z_f) and (n_f == v_f)
    if cond == "le":
        return z_f or (n_f != v_f)
    return True  # al / nv


def _check_x64_cond(cond: str, nzcv: Tuple[bool, bool, bool, bool]) -> bool:
    # Note: for x86-64 sub `a - b`, CF (borrow) = not C_arm
    n_f, z_f, c_arm, v_f = nzcv
    cf = not c_arm
    if cond == "o":
        return v_f
    if cond == "no":
        return not v_f
    if cond == "b":
        return cf
    if cond == "ae":
        return not cf
    if cond == "e":
        return z_f
    if cond == "ne":
        return not z_f
    if cond == "be":
        return cf or z_f
    if cond == "a":
        return (not cf) and (not z_f)
    if cond == "s":
        return n_f
    if cond == "ns":
        return not n_f
    if cond == "l":
        return n_f != v_f
    if cond == "ge":
        return n_f == v_f
    if cond == "le":
        return z_f or (n_f != v_f)
    if cond == "g":
        return (not z_f) and (n_f == v_f)
    return False


def _emulate_a64(insns: Sequence[A64Insn], args: Sequence[int], max_steps: int) -> Dict[str, Any]:
    regs: List[int] = [0] * 31
    for i, a in enumerate(args[:8]):
        regs[i] = _to_u64(a)
    sp = _A64_SP_INIT
    mem: Dict[int, int] = {}
    nzcv: Tuple[bool, bool, bool, bool] = (False, False, False, False)
    vaddr_to_idx: Dict[int, int] = {ins.vaddr: idx for idx, ins in enumerate(insns)}
    call_stack: List[int] = []

    def _rd(r: int) -> int:
        if r == 31:
            return 0
        return regs[r] if 0 <= r < 31 else 0

    def _wr(r: int, val: int) -> None:
        if 0 <= r < 31:
            regs[r] = _to_u64(val)

    pc_idx = 0
    steps = 0
    reason = "END_OF_STREAM"

    while 0 <= pc_idx < len(insns):
        if steps >= max_steps:
            reason = "MAX_STEPS"
            break
        steps += 1
        ins = insns[pc_idx]
        m = ins.mnemonic
        next_idx = pc_idx + 1

        if m in ("nop", "dmb_ish"):
            pass
        elif m == "ret":
            if call_stack:
                next_idx = call_stack.pop()
            else:
                reason = "RET"
                break
        elif m == "movz":
            _wr(ins.rd, ins.imm << ins.shift)
        elif m == "movn":
            _wr(ins.rd, ~(ins.imm << ins.shift))
        elif m == "movk":
            mask = (~(0xFFFF << ins.shift)) & _U64_MASK
            _wr(ins.rd, (_rd(ins.rd) & mask) | ((ins.imm << ins.shift) & _U64_MASK))
        elif m == "add_imm":
            a = sp if ins.rn == 31 else _rd(ins.rn)
            b = _to_u64(ins.imm)
            res = _to_u64(a + b)
            if ins.set_flags:
                nzcv = _eval_flags_add(a, b)
            if ins.rd == 31:
                if not ins.set_flags:
                    sp = res
            else:
                _wr(ins.rd, res)
        elif m == "sub_imm":
            a = sp if ins.rn == 31 else _rd(ins.rn)
            b = _to_u64(ins.imm)
            res = _to_u64(a - b)
            if ins.set_flags:
                nzcv = _eval_flags_sub(a, b)
            if ins.rd == 31:
                if not ins.set_flags:
                    sp = res
            else:
                _wr(ins.rd, res)
        elif m == "add_reg":
            a = _rd(ins.rn)
            b = _apply_a64_shift(_rd(ins.rm), ins.shift_kind, ins.shift)
            res = _to_u64(a + b)
            if ins.set_flags:
                nzcv = _eval_flags_add(a, b)
            _wr(ins.rd, res)
        elif m == "sub_reg":
            a = _rd(ins.rn)
            b = _apply_a64_shift(_rd(ins.rm), ins.shift_kind, ins.shift)
            res = _to_u64(a - b)
            if ins.set_flags:
                nzcv = _eval_flags_sub(a, b)
            _wr(ins.rd, res)
        elif m == "and_reg":
            res = _to_u64(_rd(ins.rn) & _apply_a64_shift(_rd(ins.rm), ins.shift_kind, ins.shift))
            if ins.set_flags:
                nzcv = _eval_flags_logic(res)
            _wr(ins.rd, res)
        elif m == "orr_reg":
            _wr(ins.rd, _rd(ins.rn) | _apply_a64_shift(_rd(ins.rm), ins.shift_kind, ins.shift))
        elif m == "eor_reg":
            _wr(ins.rd, _rd(ins.rn) ^ _apply_a64_shift(_rd(ins.rm), ins.shift_kind, ins.shift))
        elif m == "mul":
            _wr(ins.rd, _rd(ins.rn) * _rd(ins.rm))
        elif m == "madd":
            _wr(ins.rd, _rd(ins.ra) + _rd(ins.rn) * _rd(ins.rm))
        elif m == "msub":
            _wr(ins.rd, _rd(ins.ra) - _rd(ins.rn) * _rd(ins.rm))
        elif m == "lslv":
            _wr(ins.rd, _rd(ins.rn) << (_rd(ins.rm) & 63))
        elif m == "lsrv":
            _wr(ins.rd, _rd(ins.rn) >> (_rd(ins.rm) & 63))
        elif m == "asrv":
            _wr(ins.rd, _to_s64(_rd(ins.rn)) >> (_rd(ins.rm) & 63))
        elif m == "lsl_imm":
            _wr(ins.rd, _rd(ins.rn) << (ins.imm & 63))
        elif m == "lsr_imm":
            _wr(ins.rd, _rd(ins.rn) >> (ins.imm & 63))
        elif m == "csel":
            _wr(ins.rd, _rd(ins.rn) if _check_a64_cond(ins.cond, nzcv) else _rd(ins.rm))
        elif m == "csinc":
            _wr(ins.rd, _rd(ins.rn) if _check_a64_cond(ins.cond, nzcv) else (_rd(ins.rm) + 1))
        elif m == "str_imm":
            base = sp if ins.rn == 31 else _rd(ins.rn)
            mem[_to_u64(base + ins.imm)] = _rd(ins.rd)
        elif m == "ldr_imm":
            base = sp if ins.rn == 31 else _rd(ins.rn)
            _wr(ins.rd, mem.get(_to_u64(base + ins.imm), 0))
        elif m == "stp":
            base = sp if ins.rn == 31 else _rd(ins.rn)
            mem[_to_u64(base)] = _rd(ins.rd)
            mem[_to_u64(base + 8)] = _rd(ins.rm)
        elif m == "ldp":
            base = sp if ins.rn == 31 else _rd(ins.rn)
            _wr(ins.rd, mem.get(_to_u64(base), 0))
            _wr(ins.rm, mem.get(_to_u64(base + 8), 0))
        elif m == "b":
            tgt = vaddr_to_idx.get(ins.target_vaddr)
            if tgt is None:
                reason = "BAD_TARGET"
                break
            next_idx = tgt
        elif m == "b.cond":
            if _check_a64_cond(ins.cond, nzcv):
                tgt = vaddr_to_idx.get(ins.target_vaddr)
                if tgt is None:
                    reason = "BAD_TARGET"
                    break
                next_idx = tgt
        elif m == "cbz":
            if _rd(ins.rn) == 0:
                tgt = vaddr_to_idx.get(ins.target_vaddr)
                if tgt is None:
                    reason = "BAD_TARGET"
                    break
                next_idx = tgt
        elif m == "cbnz":
            if _rd(ins.rn) != 0:
                tgt = vaddr_to_idx.get(ins.target_vaddr)
                if tgt is None:
                    reason = "BAD_TARGET"
                    break
                next_idx = tgt
        elif m == "bl":
            tgt = vaddr_to_idx.get(ins.target_vaddr)
            if tgt is None:
                reason = "EXTERNAL_CALL"
                break
            call_stack.append(next_idx)
            next_idx = tgt
        else:
            reason = "OPAQUE_ASM"
            break

        pc_idx = next_idx

    return {
        "arch": "aarch64",
        "halted_reason": reason,
        "registers": {f"x{i}": regs[i] for i in range(8)},
        "result": regs[0],
        "steps": steps,
    }


def _emulate_x64(insns: Sequence[X64Insn], args: Sequence[int], max_steps: int) -> Dict[str, Any]:
    regs: List[int] = [0] * 16
    regs[_X64_RSP] = _A64_SP_INIT
    for i, a in enumerate(args[: len(_X64_SYSV_ARG_REGS)]):
        regs[_X64_SYSV_ARG_REGS[i]] = _to_u64(a)
    mem: Dict[int, int] = {}
    nzcv: Tuple[bool, bool, bool, bool] = (False, False, False, False)
    vaddr_to_idx: Dict[int, int] = {ins.vaddr: idx for idx, ins in enumerate(insns)}

    def _mask_val(val: int, is_64: bool) -> int:
        return _to_u64(val) if is_64 else (val & 0xFFFFFFFF)

    def _rd(r: int, is_64: bool = True) -> int:
        v = regs[r] if 0 <= r < 16 else 0
        return _mask_val(v, is_64)

    def _wr(r: int, val: int, is_64: bool = True) -> None:
        if 0 <= r < 16:
            # 32-bit writes zero-extend to 64 bits on x86-64
            regs[r] = _to_u64(val) if is_64 else (val & 0xFFFFFFFF)

    pc_idx = 0
    steps = 0
    reason = "END_OF_STREAM"

    while 0 <= pc_idx < len(insns):
        if steps >= max_steps:
            reason = "MAX_STEPS"
            break
        steps += 1
        ins = insns[pc_idx]
        m = ins.mnemonic
        is64 = ins.is_64
        next_idx = pc_idx + 1

        if m == "nop":
            pass
        elif m == "ret":
            reason = "RET"
            break
        elif m == "push":
            regs[_X64_RSP] = _to_u64(regs[_X64_RSP] - 8)
            mem[regs[_X64_RSP]] = _rd(ins.src, True)
        elif m == "pop":
            _wr(ins.dst, mem.get(regs[_X64_RSP], 0), True)
            regs[_X64_RSP] = _to_u64(regs[_X64_RSP] + 8)
        elif m == "mov_imm":
            _wr(ins.dst, ins.imm, is64)
        elif m == "mov":
            _wr(ins.dst, _rd(ins.src, is64), is64)
        elif m == "add":
            a = _rd(ins.dst, is64)
            b = _mask_val(ins.imm, is64) if ins.has_imm else _rd(ins.src, is64)
            res = _mask_val(a + b, is64)
            nzcv = _eval_flags_add(a, b)
            _wr(ins.dst, res, is64)
        elif m == "sub":
            a = _rd(ins.dst, is64)
            b = _mask_val(ins.imm, is64) if ins.has_imm else _rd(ins.src, is64)
            res = _mask_val(a - b, is64)
            nzcv = _eval_flags_sub(a, b)
            _wr(ins.dst, res, is64)
        elif m == "imul":
            a = _mask_val(ins.imm, is64) if ins.has_imm else _rd(ins.dst, is64)
            b = _rd(ins.src, is64)
            _wr(ins.dst, a * b, is64)
        elif m == "and":
            a = _rd(ins.dst, is64)
            b = _mask_val(ins.imm, is64) if ins.has_imm else _rd(ins.src, is64)
            res = _mask_val(a & b, is64)
            nzcv = _eval_flags_logic(res)
            _wr(ins.dst, res, is64)
        elif m == "or":
            a = _rd(ins.dst, is64)
            b = _mask_val(ins.imm, is64) if ins.has_imm else _rd(ins.src, is64)
            res = _mask_val(a | b, is64)
            nzcv = _eval_flags_logic(res)
            _wr(ins.dst, res, is64)
        elif m == "xor":
            a = _rd(ins.dst, is64)
            b = _mask_val(ins.imm, is64) if ins.has_imm else _rd(ins.src, is64)
            res = _mask_val(a ^ b, is64)
            nzcv = _eval_flags_logic(res)
            _wr(ins.dst, res, is64)
        elif m == "neg":
            a = _rd(ins.dst, is64)
            res = _mask_val(-a, is64)
            nzcv = _eval_flags_sub(0, a)
            _wr(ins.dst, res, is64)
        elif m == "shl":
            sh = (ins.imm if ins.has_imm else _rd(ins.src, True)) & 63
            _wr(ins.dst, _rd(ins.dst, is64) << sh, is64)
        elif m == "shr":
            sh = (ins.imm if ins.has_imm else _rd(ins.src, True)) & 63
            _wr(ins.dst, _rd(ins.dst, is64) >> sh, is64)
        elif m == "sar":
            sh = (ins.imm if ins.has_imm else _rd(ins.src, True)) & 63
            _wr(ins.dst, _to_s64(_rd(ins.dst, is64)) >> sh, is64)
        elif m == "lea":
            addr = ins.imm
            if ins.base >= 0:
                addr += _rd(ins.base, True)
            if ins.index >= 0:
                addr += _rd(ins.index, True) * (1 << ins.scale)
            _wr(ins.dst, addr, is64)
        elif m == "cmp":
            a = _rd(ins.dst, is64)
            b = _mask_val(ins.imm, is64) if ins.has_imm else _rd(ins.src, is64)
            nzcv = _eval_flags_sub(a, b)
        elif m == "test":
            res = _mask_val(_rd(ins.dst, is64) & _rd(ins.src, is64), is64)
            nzcv = _eval_flags_logic(res)
        elif m == "cmov":
            if _check_x64_cond(ins.cond, nzcv):
                _wr(ins.dst, _rd(ins.src, is64), is64)
        elif m == "jmp":
            tgt = vaddr_to_idx.get(ins.target_vaddr)
            if tgt is None:
                reason = "BAD_TARGET"
                break
            next_idx = tgt
        elif m == "jcc":
            if _check_x64_cond(ins.cond, nzcv):
                tgt = vaddr_to_idx.get(ins.target_vaddr)
                if tgt is None:
                    reason = "BAD_TARGET"
                    break
                next_idx = tgt
        else:
            reason = "OPAQUE_ASM"
            break

        pc_idx = next_idx

    return {
        "arch": "x86_64",
        "halted_reason": reason,
        "registers": {
            "rax": regs[0],
            "rcx": regs[1],
            "rdx": regs[2],
            "rdi": regs[7],
            "rsi": regs[6],
        },
        "result": regs[_X64_RAX],
        "steps": steps,
    }


def emulate_fn_concrete(
    insns: Sequence[Any],
    arch: str,
    args: Sequence[int],
    max_steps: int = 10000,
) -> Dict[str, Any]:
    """Bounded concrete 64-bit register micro-emulator for AArch64 and x86-64 code."""
    if arch == "aarch64":
        return _emulate_a64(insns, args, max_steps)
    if arch == "x86_64":
        return _emulate_x64(insns, args, max_steps)
    raise ValueError(f"unsupported architecture for emulation: `{arch}`")


# ---------------------------------------------------------------------------
# Engine 6: index_strings_and_sigs
# ---------------------------------------------------------------------------

def index_strings_and_sigs(data: bytes, min_len: int = 4) -> Dict[str, Any]:
    """Extract printable ASCII strings from `.rodata` and compute opcode-mask function fingerprints."""
    img = parse_elf64(data)
    strings: List[Dict[str, Any]] = []

    for sec in img.sections:
        if sec.name != ".rodata" and not sec.name.startswith(".rodata."):
            continue
        if sec.sh_offset + sec.sh_size > len(data):
            continue
        buf = data[sec.sh_offset : sec.sh_offset + sec.sh_size]
        run_start = -1
        for i, b in enumerate(buf):
            if 0x20 <= b <= 0x7E:
                if run_start < 0:
                    run_start = i
            else:
                if run_start >= 0 and (i - run_start) >= min_len:
                    text = buf[run_start:i].decode("ascii")
                    strings.append(
                        {
                            "file_off": sec.sh_offset + run_start,
                            "length": i - run_start,
                            "section": sec.name,
                            "vaddr": sec.sh_addr + run_start,
                            "value": text,
                        }
                    )
                run_start = -1
        if run_start >= 0 and (len(buf) - run_start) >= min_len:
            text = buf[run_start:].decode("ascii")
            strings.append(
                {
                    "file_off": sec.sh_offset + run_start,
                    "length": len(buf) - run_start,
                    "section": sec.name,
                    "vaddr": sec.sh_addr + run_start,
                    "value": text,
                }
            )

    strings.sort(key=lambda s: s["file_off"])
    sweep = sweep_elf64_provenance(data)
    sigs = [
        {
            "insn_count": fn["insn_count"],
            "name": fn["name"],
            "sig_hash64": fn["sig_hash64"],
            "size_bytes": fn["size_bytes"],
            "vaddr": fn["vaddr"],
        }
        for fn in sweep["functions"]
    ]

    return {
        "arch": img.arch,
        "sig_count": len(sigs),
        "sigs": sigs,
        "string_count": len(strings),
        "strings": strings,
    }


def emulate_elf64_function(
    data: bytes,
    fn_name: str,
    args: Sequence[int],
    max_steps: int = 10000,
) -> Dict[str, Any]:
    """Convenience helper: extract an ELF64 function, decode, and emulate it concretely."""
    resolved, vaddr, foff, raw, arch = extract_elf64_function(data, fn_name)
    insns = _decode_stream(raw, arch, foff, vaddr)
    res = emulate_fn_concrete(insns, arch, args, max_steps=max_steps)
    res["args"] = [int(a) for a in args]
    res["file_off"] = foff
    res["function"] = resolved
    res["insn_count"] = len(insns)
    res["vaddr"] = vaddr
    return res


__all__ = [
    "EFF_NORETURN",
    "EFF_PURE",
    "EFF_READS_MEM",
    "EFF_VOID_RET",
    "EFF_WRITES_MEM",
    "analyze_callee_effects",
    "diff_elf64_binaries",
    "emulate_elf64_function",
    "emulate_fn_concrete",
    "index_strings_and_sigs",
    "recover_jump_tables",
    "sweep_elf64_provenance",
]
