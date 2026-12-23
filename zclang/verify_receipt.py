"""Anneal-style Auditable Verification Receipts & Zerocopy-style ABI Layout Checker.

Pure Python standard library, zero floats, zero true division, deterministic
canonical JSON + Markdown.

Components:
1. Auditable Verification Receipts (`build_receipt`, `verify_receipt_digest`,
   `verify_receipt_hmac`, `verify_receipt_file`, `render_receipt_markdown`):
   Separates every compilation/verification artifact into three trust buckets:
     - `proven`:     Lean 4 Core proofs whose `#print axioms` audit is strictly
                     within `{propext, Classical.choice, Quot.sound}`.
                     Live Lean 4 compiler runs record `source_mode: "live_lean_verified"`,
                     `.lean` SHA-256, and `lean --version`. Prechecked logs
                     (opt-in via `--trust-prechecked-log`) record
                     `source_mode: "prechecked_log"` and are NEVER counted in
                     `live_lean_verified_count`.
     - `assumed`:    Explicit hardware/FFI trust boundaries (`#[silicon_op]`,
                     `extern` / FFI declarations, `opaque_asm` / inline asm),
                     scanned after stripping C/ZC comments (`//`, `/* ... */`).
     - `unverified`: Fallback `.o` translation units from `ZC_KBUILD_LOG` JSONL,
                     malformed/non-dict JSONL lines, and rejected/failed proofs.
   Binds SHA-256 digests of all source inputs, compiler flags, target triple,
   computes a canonical `receipt_sha256` over the payload, and supports optional
   HMAC-SHA256 signing & verification (`--hmac-key-env VAR_NAME`).

2. Zerocopy-style ABI layout/padding/alignment checker (`check_zerocopy_abi`):
   Computes exact field offsets, internal & trailing padding holes, natural
   power-of-2 alignment checks, and soundness verdicts for raw zero-copy
   `as_bytes` / `from_bytes` transmutes. `from_bytes_sound` fails closed unless
   every field has `all_bit_patterns_valid=True` (default `False` for `bool`,
   `enum`, pointers, `char`/UTF-8, and untyped descriptors; allowed for
   fixed-width integer types when there is no padding).
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple, Union

RECEIPT_SCHEMA = "zc.verify_receipt.v1"

ALLOWED_LEAN_AXIOMS = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

_DISALLOWED_KNOWN_AXIOMS = frozenset({
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
})

_FIXED_WIDTH_INT_TYPES = frozenset({
    "u8", "u16", "u32", "u64", "u128",
    "i8", "i16", "i32", "i64", "i128",
    "uint8_t", "uint16_t", "uint32_t", "uint64_t",
    "int8_t", "int16_t", "int32_t", "int64_t",
    "unsigned char", "signed char",
    "usize", "isize", "size_t", "ptrdiff_t",
})

_RE_SILICON_OP = re.compile(r"#\[\s*silicon_op\b[^\]]*\]")
_RE_OPAQUE_ASM = re.compile(r"\bopaque_asm\b|\b__asm__\b|\b__asm\b|\basm\s+volatile\b|\basm\s*\(")
_RE_EXTERN_FFI = re.compile(r"\bextern\s+(?:\"C\"\s+)?(?:fn\s+)?([A-Za-z_][A-Za-z0-9_]*)")
_RE_LEAN_AXIOM_LINE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
_RE_LEAN_NO_AXIOMS_LINE = re.compile(r"'([^']+)'\s+does not depend on any axioms")

FieldSpec = Union[
    Tuple[str, int],
    Tuple[str, int, int],
    Mapping[str, Any],
]


def _is_power_of_two(n: int) -> bool:
    return isinstance(n, int) and not isinstance(n, bool) and n > 0 and (n & (n - 1)) == 0


def _align_up(value: int, align: int) -> int:
    rem = value % align
    return value if rem == 0 else value + (align - rem)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_text(text: str) -> str:
    return _sha256_bytes(text.encode("utf-8"))


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _default_all_bit_patterns_valid(field_type: Optional[str]) -> bool:
    """Return True only for known fixed-width integer types."""
    if not field_type:
        return False
    norm = field_type.strip().lower()
    return norm in _FIXED_WIDTH_INT_TYPES


def _normalize_field_spec(spec: FieldSpec, index: int) -> Tuple[str, int, int, Optional[str], bool]:
    if isinstance(spec, Mapping):
        name = str(spec.get("name", f"field_{index}"))
        size = int(spec["size"])
        raw_align = spec.get("align", None)
        if raw_align is None:
            align = size if _is_power_of_two(size) else 1
        else:
            align = int(raw_align)
        raw_type = spec.get("type", None)
        field_type = str(raw_type) if raw_type is not None else None
        if "all_bit_patterns_valid" in spec:
            all_bits_valid = bool(spec["all_bit_patterns_valid"])
        else:
            all_bits_valid = _default_all_bit_patterns_valid(field_type)
        return name, size, align, field_type, all_bits_valid
    if len(spec) == 2:
        name = str(spec[0])
        size = int(spec[1])
        align = size if _is_power_of_two(size) else 1
        return name, size, align, None, False
    if len(spec) == 3:
        name = str(spec[0])
        size = int(spec[1])
        align = int(spec[2])
        return name, size, align, None, False
    raise ValueError(f"invalid field spec at index {index}: expected 2/3-tuple or mapping")


def check_zerocopy_abi(
    struct_fields: Sequence[FieldSpec],
    *,
    align: int = 1,
    packed: bool = False,
) -> Dict[str, Any]:
    """Compute exact C-ABI layout and zerocopy soundness verdict for a struct.

    Parameters
    ----------
    struct_fields:
        Sequence of `(name, size, align)`, `(name, size)`, or
        `{"name": str, "size": int, "align": int, "type": str, "all_bit_patterns_valid": bool}`
        descriptors.
    align:
        Requested minimum struct alignment (must be a power of 2).
    packed:
        If True, fields are placed consecutively with alignment 1 (no padding
        bytes inserted), and any field whose offset violates its natural
        alignment is reported in `misaligned_fields`.
    """
    align_errors: List[str] = []
    if not _is_power_of_two(align):
        align_errors.append(f"struct align {align} is not a positive power of 2")
        effective_req_align = 1
    else:
        effective_req_align = align

    offset = 0
    max_natural_align = 1
    fields_out: List[Dict[str, Any]] = []
    padding_holes: List[Dict[str, Any]] = []
    misaligned_fields: List[Dict[str, Any]] = []
    invalid_bit_pattern_fields: List[str] = []
    internal_padding = 0
    prev_name: Optional[str] = None

    for idx, raw in enumerate(struct_fields):
        name, size, field_align, field_type, all_bits_valid = _normalize_field_spec(raw, idx)
        if size < 0:
            align_errors.append(f"field `{name}` has negative size {size}")
            continue
        if not _is_power_of_two(field_align):
            align_errors.append(
                f"field `{name}` align {field_align} is not a positive power of 2"
            )
            natural_align = 1
        else:
            natural_align = field_align

        if natural_align > max_natural_align:
            max_natural_align = natural_align

        placement_align = 1 if packed else natural_align
        aligned_offset = _align_up(offset, placement_align)
        pad = aligned_offset - offset
        if pad > 0:
            internal_padding += pad
            padding_holes.append({
                "kind": "internal",
                "offset": offset,
                "size": pad,
                "before_field": prev_name,
                "after_field": name,
            })

        is_naturally_aligned = (aligned_offset % natural_align) == 0
        if not is_naturally_aligned:
            misaligned_fields.append({
                "name": name,
                "offset": aligned_offset,
                "required_align": natural_align,
                "packed": packed,
            })

        if not all_bits_valid:
            invalid_bit_pattern_fields.append(name)

        field_entry: Dict[str, Any] = {
            "name": name,
            "offset": aligned_offset,
            "size": size,
            "natural_align": natural_align,
            "placement_align": placement_align,
            "naturally_aligned": is_naturally_aligned,
            "all_bit_patterns_valid": all_bits_valid,
        }
        if field_type is not None:
            field_entry["type"] = field_type
        fields_out.append(field_entry)
        offset = aligned_offset + size
        prev_name = name

    struct_align = effective_req_align if packed else max(effective_req_align, max_natural_align)
    total_size = _align_up(offset, struct_align)
    trailing_padding = total_size - offset
    if trailing_padding > 0:
        padding_holes.append({
            "kind": "trailing",
            "offset": offset,
            "size": trailing_padding,
            "before_field": prev_name,
            "after_field": None,
        })

    total_padding = internal_padding + trailing_padding
    has_padding = total_padding > 0

    as_bytes_sound = (not has_padding) and (not align_errors)
    from_bytes_sound = (
        (not align_errors)
        and (not misaligned_fields)
        and (not has_padding)
        and (len(invalid_bit_pattern_fields) == 0)
    )
    sound = as_bytes_sound and from_bytes_sound

    issues: List[str] = list(align_errors)
    if internal_padding > 0:
        issues.append(f"internal padding of {internal_padding} byte(s) makes as_bytes unsound")
    if trailing_padding > 0:
        issues.append(f"trailing padding of {trailing_padding} byte(s) makes as_bytes unsound")
    if misaligned_fields:
        names = ", ".join(m["name"] for m in misaligned_fields)
        issues.append(f"misaligned field(s): {names}")
    if invalid_bit_pattern_fields:
        names = ", ".join(invalid_bit_pattern_fields)
        issues.append(f"field(s) without all_bit_patterns_valid=True make from_bytes unsound: {names}")

    return {
        "packed": packed,
        "size": total_size,
        "align": struct_align,
        "fields": fields_out,
        "internal_padding_bytes": internal_padding,
        "trailing_padding_bytes": trailing_padding,
        "total_padding_bytes": total_padding,
        "has_padding": has_padding,
        "padding_holes": padding_holes,
        "misaligned_fields": misaligned_fields,
        "invalid_bit_pattern_fields": invalid_bit_pattern_fields,
        "align_errors": align_errors,
        "as_bytes_sound": as_bytes_sound,
        "from_bytes_sound": from_bytes_sound,
        "sound": sound,
        "issues": issues,
    }


def audit_lean_axioms(
    theorem: str,
    axioms: Sequence[str],
    *,
    source: str = "",
) -> Dict[str, Any]:
    """Audit a Lean 4 theorem's axiom list strictly against Core axioms."""
    cleaned = sorted({a.strip() for a in axioms if a.strip()})
    disallowed = [
        a for a in cleaned
        if (a not in ALLOWED_LEAN_AXIOMS) or (a in _DISALLOWED_KNOWN_AXIOMS)
    ]
    return {
        "theorem": theorem,
        "source": source,
        "axioms": cleaned,
        "disallowed_axioms": disallowed,
        "ok": len(disallowed) == 0,
    }


def parse_lean_axiom_output(text: str, *, source: str = "") -> List[Dict[str, Any]]:
    """Parse Lean 4 `#print axioms` output lines into audit entries (in source order)."""
    matches: List[Tuple[int, Dict[str, Any]]] = []
    for match in _RE_LEAN_AXIOM_LINE.finditer(text):
        thm = match.group(1).strip()
        raw_axioms = match.group(2).strip()
        axioms = [a.strip() for a in raw_axioms.split(",") if a.strip()] if raw_axioms else []
        matches.append((match.start(), audit_lean_axioms(thm, axioms, source=source)))
    for match in _RE_LEAN_NO_AXIOMS_LINE.finditer(text):
        thm = match.group(1).strip()
        matches.append((match.start(), audit_lean_axioms(thm, [], source=source)))
    matches.sort(key=lambda pair: pair[0])
    return [entry for _, entry in matches]


def _strip_c_comments(source_text: str) -> str:
    """Strip C/ZC `//` and `/* ... */` comments while preserving line numbers."""
    out: List[str] = []
    i = 0
    n = len(source_text)
    in_line_comment = False
    in_block_comment = False
    in_string = False
    in_char = False

    while i < n:
        ch = source_text[i]
        nxt = source_text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if in_block_comment:
            if ch == "*" and nxt == "/":
                in_block_comment = False
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if in_char:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == "'":
                in_char = False
            i += 1
            continue

        if ch == "/" and nxt == "/":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == "/" and nxt == "*":
            in_block_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if ch == "'":
            in_char = True
            out.append(ch)
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def scan_assumed_boundaries(source_text: str, *, path: str = "") -> List[Dict[str, Any]]:
    """Scan a ZC/C source file for explicit `#[silicon_op]`, FFI, and `opaque_asm` boundaries."""
    found: List[Dict[str, Any]] = []
    cleaned = _strip_c_comments(source_text)
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        for m in _RE_SILICON_OP.finditer(line):
            found.append({
                "kind": "silicon_op",
                "symbol": m.group(0).strip(),
                "path": path,
                "line": lineno,
            })
        for m in _RE_OPAQUE_ASM.finditer(line):
            found.append({
                "kind": "opaque_asm",
                "symbol": m.group(0).strip(),
                "path": path,
                "line": lineno,
            })
        for m in _RE_EXTERN_FFI.finditer(line):
            sym = m.group(1)
            found.append({
                "kind": "ffi",
                "symbol": sym,
                "path": path,
                "line": lineno,
            })
    return found


def load_kbuild_log(log_path: Union[str, Path]) -> Dict[str, Any]:
    """Ingest `ZC_KBUILD_LOG` JSONL and separate lifted vs fallback/unverified units."""
    p = Path(log_path)
    lifted: List[Dict[str, Any]] = []
    unverified: List[Dict[str, Any]] = []
    malformed = 0

    for lineno, raw in enumerate(p.read_text(encoding="utf-8").splitlines(), start=1):
        line = raw.strip()
        if not line:
            continue
        try:
            rec = json.loads(line)
        except json.JSONDecodeError:
            malformed += 1
            unverified.append({
                "kind": "malformed_log_line",
                "tu": f"{p.name}:{lineno}",
                "status": "unverified",
                "reason": "json_decode_error",
            })
            continue
        if not isinstance(rec, dict):
            malformed += 1
            unverified.append({
                "kind": "malformed_log_line",
                "tu": f"{p.name}:{lineno}",
                "status": "unverified",
                "reason": f"expected_json_object_got_{type(rec).__name__}",
            })
            continue
        status = str(rec.get("status", "unknown"))
        entry = {
            "kind": "kbuild_tu",
            "tu": str(rec.get("tu", rec.get("input", ""))),
            "input": str(rec.get("input", "")),
            "output": str(rec.get("output", "")),
            "status": status,
            "reason": str(rec.get("reason", "")),
            "mode": str(rec.get("mode", "")),
        }
        if status == "lifted":
            lifted.append(entry)
        else:
            unverified.append(entry)

    return {
        "log_path": str(p),
        "log_sha256": _sha256_file(p),
        "lifted_units": lifted,
        "unverified_units": unverified,
        "malformed_lines": malformed,
    }


def compute_receipt_digest(receipt: Mapping[str, Any]) -> str:
    """Compute canonical SHA-256 digest of a receipt dict (excluding digest/HMAC fields)."""
    body = {
        k: v for k, v in receipt.items()
        if k not in ("receipt_sha256", "receipt_hmac_sha256")
    }
    return _sha256_text(_canonical_json(body))


def verify_receipt_digest(receipt: Mapping[str, Any]) -> bool:
    """Return True iff `receipt['receipt_sha256']` matches the canonical payload digest."""
    recorded = receipt.get("receipt_sha256")
    if not isinstance(recorded, str) or len(recorded) != 64:
        return False
    return recorded == compute_receipt_digest(receipt)


def compute_receipt_hmac(receipt_sha256: str, key: bytes) -> str:
    """Compute HMAC-SHA256 hex tag over the canonical `receipt_sha256`."""
    return hmac.new(key, receipt_sha256.encode("ascii"), hashlib.sha256).hexdigest()


def verify_receipt_hmac(receipt: Mapping[str, Any], key: bytes) -> bool:
    """Constant-time verification of `receipt['receipt_hmac_sha256']`."""
    digest = receipt.get("receipt_sha256")
    recorded_mac = receipt.get("receipt_hmac_sha256")
    if not isinstance(digest, str) or len(digest) != 64:
        return False
    if not isinstance(recorded_mac, str) or len(recorded_mac) != 64:
        return False
    expected = compute_receipt_hmac(digest, key)
    return hmac.compare_digest(recorded_mac, expected)


MERKLE_ALGO = "sha256-rfc6962-odd-promote"
_MERKLE_LEAF_PREFIX = b"\x00"
_MERKLE_NODE_PREFIX = b"\x01"


def _merkle_leaf_digest(payload: bytes) -> bytes:
    return hashlib.sha256(_MERKLE_LEAF_PREFIX + payload).digest()


def _merkle_node_digest(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(_MERKLE_NODE_PREFIX + left + right).digest()


def build_merkle_tree(leaves: Sequence[bytes]) -> Dict[str, Any]:
    """Build a domain-separated RFC 6962-style binary SHA-256 Merkle tree.

    - Empty tree root is `SHA-256(b"")`.
    - Leaf hash is `SHA-256(0x00 || payload)` (second-preimage safe).
    - Internal node hash is `SHA-256(0x01 || left || right)`.
    - Odd trailing nodes are promoted unchanged (no duplicate-leaf malleability).
    """
    if not leaves:
        return {
            "algorithm": MERKLE_ALGO,
            "leaf_count": 0,
            "root": hashlib.sha256(b"").hexdigest(),
            "leaf_hashes": [],
            "levels": [],
        }

    level0 = [_merkle_leaf_digest(bytes(item)) for item in leaves]
    levels: List[List[bytes]] = [level0]
    cur = level0
    while len(cur) > 1:
        nxt: List[bytes] = []
        i = 0
        n = len(cur)
        while i < n:
            if i + 1 < n:
                nxt.append(_merkle_node_digest(cur[i], cur[i + 1]))
            else:
                nxt.append(cur[i])
            i += 2
        levels.append(nxt)
        cur = nxt

    return {
        "algorithm": MERKLE_ALGO,
        "leaf_count": len(level0),
        "root": cur[0].hex(),
        "leaf_hashes": [h.hex() for h in level0],
        "levels": levels,
    }


def compute_merkle_root(leaves: Sequence[bytes]) -> str:
    """Return the canonical hex Merkle root for `leaves`."""
    return str(build_merkle_tree(leaves)["root"])


def generate_merkle_inclusion_proof(
    leaves: Sequence[bytes],
    index: int,
) -> List[Dict[str, str]]:
    """Generate a Merkle inclusion proof for leaf `index` in `leaves`."""
    if index < 0 or index >= len(leaves):
        raise IndexError(f"leaf index {index} out of range for {len(leaves)} leaf/leaves")
    tree = build_merkle_tree(leaves)
    levels: List[List[bytes]] = tree["levels"]
    proof: List[Dict[str, str]] = []
    idx = index
    for lvl_idx in range(len(levels) - 1):
        level = levels[lvl_idx]
        if idx % 2 == 0:
            if idx + 1 < len(level):
                proof.append({"sibling": level[idx + 1].hex(), "side": "right"})
        else:
            proof.append({"sibling": level[idx - 1].hex(), "side": "left"})
        idx = idx >> 1
    return proof


def verify_merkle_inclusion_proof(
    leaf_payload: bytes,
    proof: Sequence[Mapping[str, str]],
    expected_root: str,
) -> bool:
    """Verify a Merkle inclusion proof in constant time against `expected_root`."""
    if not isinstance(expected_root, str) or len(expected_root) != 64:
        return False
    cur = _merkle_leaf_digest(bytes(leaf_payload))
    for step in proof:
        sib_hex = step.get("sibling")
        side = step.get("side")
        if not isinstance(sib_hex, str) or len(sib_hex) != 64:
            return False
        if side not in ("left", "right"):
            return False
        try:
            sib = bytes.fromhex(sib_hex)
        except ValueError:
            return False
        if side == "left":
            cur = _merkle_node_digest(sib, cur)
        else:
            cur = _merkle_node_digest(cur, sib)
    return hmac.compare_digest(cur.hex(), expected_root)


def build_receipt_merkle_leaves(receipt: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Extract canonical sorted attestation leaves from a receipt dict."""
    leaves: List[Dict[str, Any]] = []
    for inp in receipt.get("inputs", []):
        if isinstance(inp, Mapping):
            leaf_id = str(inp.get("path", ""))
            payload = _canonical_json({"kind": "input", "entry": dict(inp)}).encode("utf-8")
            leaves.append({"kind": "input", "id": leaf_id, "payload": payload})
    for pr in receipt.get("proven", []):
        if isinstance(pr, Mapping):
            leaf_id = str(pr.get("theorem", ""))
            payload = _canonical_json({"kind": "proven", "entry": dict(pr)}).encode("utf-8")
            leaves.append({"kind": "proven", "id": leaf_id, "payload": payload})
    for asm in receipt.get("assumed", []):
        if isinstance(asm, Mapping):
            leaf_id = f"{asm.get('path', '')}:{asm.get('line', 0)}:{asm.get('symbol', '')}"
            payload = _canonical_json({"kind": "assumed", "entry": dict(asm)}).encode("utf-8")
            leaves.append({"kind": "assumed", "id": leaf_id, "payload": payload})
    for unv in receipt.get("unverified", []):
        if isinstance(unv, Mapping):
            leaf_id = str(unv.get("tu") or unv.get("theorem") or unv.get("kind", ""))
            payload = _canonical_json({"kind": "unverified", "entry": dict(unv)}).encode("utf-8")
            leaves.append({"kind": "unverified", "id": leaf_id, "payload": payload})
    leaves.sort(key=lambda item: (item["kind"], item["id"], item["payload"]))
    return leaves


def _find_lean_compiler() -> Optional[str]:
    pinned = Path.home().joinpath(
        ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin", "lean"
    )
    if pinned.is_file() and os.access(str(pinned), os.X_OK):
        return str(pinned)
    return shutil.which("lean")


def _get_lean_version(lean_bin: str) -> str:
    try:
        proc = subprocess.run(
            [lean_bin, "--version"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        first = (proc.stdout or proc.stderr).strip().splitlines()
        return first[0] if first else "unknown"
    except (OSError, subprocess.SubprocessError):
        return "unknown"


def verify_lean_file(lean_path: Union[str, Path]) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Run the real Lean 4 compiler on a `.lean` file and audit `#print axioms` output.

    Returns `(proven_entries, unverified_entries)`.
    """
    p = Path(lean_path)
    if not p.is_file():
        raise FileNotFoundError(f"Lean proof file not found: {p}")
    if p.suffix.lower() != ".lean":
        raise ValueError(f"Expected a .lean file for live verification, got: {p}")

    source_sha = _sha256_file(p)
    lean_bin = _find_lean_compiler()
    if lean_bin is None:
        return [], [{
            "kind": "rejected_proof",
            "theorem": str(p.name),
            "source": str(p),
            "source_sha256": source_sha,
            "source_mode": "live_lean_verified",
            "status": "lean_compiler_missing",
            "reason": "Lean 4 compiler not found on PATH or elan toolchain",
        }]

    lean_ver = _get_lean_version(lean_bin)
    proc = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(p)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    combined_out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        reason_snippet = combined_out.strip().replace("\n", " | ")[:400]
        return [], [{
            "kind": "rejected_proof",
            "theorem": str(p.name),
            "source": str(p),
            "source_sha256": source_sha,
            "source_mode": "live_lean_verified",
            "lean_version": lean_ver,
            "status": "lean_compile_failed",
            "reason": reason_snippet or f"exit_code_{proc.returncode}",
        }]

    parsed = parse_lean_axiom_output(combined_out, source=str(p))
    if not parsed:
        return [], [{
            "kind": "rejected_proof",
            "theorem": str(p.name),
            "source": str(p),
            "source_sha256": source_sha,
            "source_mode": "live_lean_verified",
            "lean_version": lean_ver,
            "status": "missing_axiom_audit",
            "reason": "Lean file compiled with 0 #print axioms outputs",
        }]

    proven_out: List[Dict[str, Any]] = []
    unverified_out: List[Dict[str, Any]] = []
    for entry in parsed:
        if entry["ok"]:
            proven_out.append({
                "kind": "lean4_core",
                "theorem": entry["theorem"],
                "source": str(p),
                "source_sha256": source_sha,
                "source_mode": "live_lean_verified",
                "live_lean_verified": True,
                "lean_version": lean_ver,
                "axioms": entry["axioms"],
            })
        else:
            unverified_out.append({
                "kind": "rejected_proof",
                "theorem": entry["theorem"],
                "source": str(p),
                "source_sha256": source_sha,
                "source_mode": "live_lean_verified",
                "live_lean_verified": False,
                "lean_version": lean_ver,
                "status": "disallowed_axioms",
                "reason": ",".join(entry["disallowed_axioms"]),
            })
    return proven_out, unverified_out


def build_receipt(
    *,
    inputs: Sequence[Union[str, Path]] = (),
    target: str = "unspecified",
    flags: str = "",
    proven: Sequence[Mapping[str, Any]] = (),
    assumed: Sequence[Mapping[str, Any]] = (),
    unverified: Sequence[Mapping[str, Any]] = (),
    kbuild_log: Optional[Union[str, Path]] = None,
    abi_checks: Sequence[Mapping[str, Any]] = (),
    hmac_key: Optional[bytes] = None,
) -> Dict[str, Any]:
    """Build an Anneal-style auditable verification receipt binding all digests."""
    input_digests: List[Dict[str, str]] = []
    scanned_assumed: List[Dict[str, Any]] = [dict(a) for a in assumed]

    for raw_path in inputs:
        p = Path(raw_path)
        digest = _sha256_file(p)
        input_digests.append({"path": str(p), "sha256": digest})
        try:
            text = p.read_text(encoding="utf-8", errors="replace")
            scanned_assumed.extend(scan_assumed_boundaries(text, path=str(p)))
        except OSError:
            pass

    input_digests.sort(key=lambda item: item["path"])

    proven_list: List[Dict[str, Any]] = []
    unverified_list: List[Dict[str, Any]] = [dict(u) for u in unverified]

    for item in proven:
        thm = str(item.get("theorem", ""))
        axioms = item.get("axioms", [])
        src = str(item.get("source", ""))
        source_mode = str(item.get("source_mode", ""))
        is_live = bool(item.get("live_lean_verified", False)) and source_mode == "live_lean_verified"
        audit = audit_lean_axioms(thm, list(axioms), source=src)
        if audit["ok"]:
            rec: Dict[str, Any] = {
                "kind": "lean4_core",
                "theorem": audit["theorem"],
                "source": audit["source"],
                "axioms": audit["axioms"],
            }
            if source_mode:
                rec["source_mode"] = source_mode
            rec["live_lean_verified"] = is_live
            if item.get("source_sha256"):
                rec["source_sha256"] = str(item["source_sha256"])
            if item.get("lean_version"):
                rec["lean_version"] = str(item["lean_version"])
            proven_list.append(rec)
        else:
            unverified_list.append({
                "kind": "rejected_proof",
                "theorem": audit["theorem"],
                "source": audit["source"],
                "status": "disallowed_axioms",
                "reason": ",".join(audit["disallowed_axioms"]),
            })

    kbuild_summary: Optional[Dict[str, Any]] = None
    malformed_kbuild_lines = 0
    if kbuild_log is not None:
        kb = load_kbuild_log(kbuild_log)
        malformed_kbuild_lines = int(kb["malformed_lines"])
        kbuild_summary = {
            "log_path": kb["log_path"],
            "log_sha256": kb["log_sha256"],
            "lifted_count": len(kb["lifted_units"]),
            "unverified_count": len(kb["unverified_units"]),
            "malformed_lines": malformed_kbuild_lines,
        }
        unverified_list.extend(kb["unverified_units"])

    abi_list = [dict(c) for c in abi_checks]
    abi_unsound_count = sum(1 for c in abi_list if not bool(c.get("sound", False)))
    live_lean_verified_count = sum(1 for p in proven_list if bool(p.get("live_lean_verified", False)))
    prechecked_log_count = sum(1 for p in proven_list if p.get("source_mode") == "prechecked_log")

    all_verified = (
        len(proven_list) > 0
        and len(unverified_list) == 0
        and abi_unsound_count == 0
        and malformed_kbuild_lines == 0
    )

    receipt: Dict[str, Any] = {
        "schema": RECEIPT_SCHEMA,
        "target": target,
        "flags": flags,
        "flags_sha256": _sha256_text(flags),
        "target_sha256": _sha256_text(target),
        "inputs": input_digests,
        "allowed_lean_axioms": sorted(ALLOWED_LEAN_AXIOMS),
        "proven": proven_list,
        "assumed": scanned_assumed,
        "unverified": unverified_list,
        "abi_checks": abi_list,
        "kbuild": kbuild_summary,
        "summary": {
            "proven_count": len(proven_list),
            "live_lean_verified_count": live_lean_verified_count,
            "prechecked_log_count": prechecked_log_count,
            "assumed_count": len(scanned_assumed),
            "unverified_count": len(unverified_list),
            "abi_check_count": len(abi_list),
            "abi_unsound_count": abi_unsound_count,
            "malformed_kbuild_lines": malformed_kbuild_lines,
            "all_verified": all_verified,
        },
    }
    merkle_leaves = build_receipt_merkle_leaves(receipt)
    merkle_tree = build_merkle_tree([lf["payload"] for lf in merkle_leaves])
    receipt["merkle"] = {
        "algorithm": MERKLE_ALGO,
        "leaf_count": merkle_tree["leaf_count"],
        "root": merkle_tree["root"],
        "leaves": [
            {
                "index": idx,
                "kind": lf["kind"],
                "id": lf["id"],
                "leaf_sha256": lh,
            }
            for idx, (lf, lh) in enumerate(zip(merkle_leaves, merkle_tree["leaf_hashes"]))
        ],
    }
    digest = compute_receipt_digest(receipt)
    receipt["receipt_sha256"] = digest
    if hmac_key is not None:
        receipt["receipt_hmac_sha256"] = compute_receipt_hmac(digest, hmac_key)
    return receipt


def verify_receipt_file(
    receipt_path: Union[str, Path],
    *,
    hmac_key: Optional[bytes] = None,
) -> Dict[str, Any]:
    """Re-verify a saved receipt JSON: digest, HMAC (if key given), input hashes, summary."""
    p = Path(receipt_path)
    errors: List[str] = []
    if not p.is_file():
        return {"ok": False, "path": str(p), "errors": [f"receipt file not found: {p}"]}

    try:
        receipt = json.loads(p.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return {"ok": False, "path": str(p), "errors": [f"invalid receipt JSON: {exc}"]}

    if not isinstance(receipt, dict):
        return {"ok": False, "path": str(p), "errors": ["receipt JSON root must be an object"]}

    if not verify_receipt_digest(receipt):
        errors.append("receipt_sha256 mismatch")

    if hmac_key is not None:
        if not verify_receipt_hmac(receipt, hmac_key):
            errors.append("receipt_hmac_sha256 missing or mismatch")

    inputs = receipt.get("inputs", [])
    if not isinstance(inputs, list):
        errors.append("inputs must be a list")
    else:
        for inp in inputs:
            if not isinstance(inp, dict):
                errors.append("input entry must be an object")
                continue
            ip = Path(str(inp.get("path", "")))
            expected_sha = str(inp.get("sha256", ""))
            if not ip.is_file():
                errors.append(f"input file missing: {ip}")
                continue
            actual_sha = _sha256_file(ip)
            if actual_sha != expected_sha:
                errors.append(f"input sha256 mismatch: {ip}")

    proven = receipt.get("proven", [])
    assumed = receipt.get("assumed", [])
    unverified = receipt.get("unverified", [])
    abi_checks = receipt.get("abi_checks", [])
    kbuild = receipt.get("kbuild")
    summary = receipt.get("summary", {})

    if not isinstance(summary, dict):
        errors.append("summary must be an object")
    else:
        malformed_kb = int(kbuild.get("malformed_lines", 0)) if isinstance(kbuild, dict) else 0
        abi_unsound = sum(1 for c in abi_checks if not bool(c.get("sound", False)))
        live_count = sum(1 for pr in proven if bool(pr.get("live_lean_verified", False)))
        prechecked_count = sum(1 for pr in proven if pr.get("source_mode") == "prechecked_log")
        expected_summary = {
            "proven_count": len(proven),
            "live_lean_verified_count": live_count,
            "prechecked_log_count": prechecked_count,
            "assumed_count": len(assumed),
            "unverified_count": len(unverified),
            "abi_check_count": len(abi_checks),
            "abi_unsound_count": abi_unsound,
            "malformed_kbuild_lines": malformed_kb,
            "all_verified": (
                len(proven) > 0
                and len(unverified) == 0
                and abi_unsound == 0
                and malformed_kb == 0
            ),
        }
        for k, exp_v in expected_summary.items():
            if summary.get(k) != exp_v:
                errors.append(f"summary.{k} mismatch: recorded={summary.get(k)!r}, expected={exp_v!r}")

    merkle_block = receipt.get("merkle")
    if isinstance(merkle_block, dict):
        expected_leaves = build_receipt_merkle_leaves(receipt)
        expected_tree = build_merkle_tree([lf["payload"] for lf in expected_leaves])
        if merkle_block.get("algorithm") != MERKLE_ALGO:
            errors.append(f"merkle.algorithm mismatch: {merkle_block.get('algorithm')!r}")
        if merkle_block.get("leaf_count") != expected_tree["leaf_count"]:
            errors.append(
                f"merkle.leaf_count mismatch: recorded={merkle_block.get('leaf_count')!r}, "
                f"expected={expected_tree['leaf_count']!r}"
            )
        recorded_root = str(merkle_block.get("root", ""))
        if not hmac.compare_digest(recorded_root, str(expected_tree["root"])):
            errors.append("merkle.root mismatch")
    elif merkle_block is not None:
        errors.append("merkle must be an object")

    return {
        "ok": len(errors) == 0,
        "path": str(p),
        "receipt_sha256": receipt.get("receipt_sha256", ""),
        "errors": errors,
    }


def render_receipt_markdown(receipt: Mapping[str, Any]) -> str:
    """Render a verification receipt dict into concise human-readable Markdown."""
    s = receipt.get("summary", {})
    merkle_block = receipt.get("merkle")
    merkle_line = (
        f"- **Merkle Root**: `{merkle_block.get('root', '')}` "
        f"(`{merkle_block.get('leaf_count', 0)}` leaves, `{merkle_block.get('algorithm', '')}`)"
        if isinstance(merkle_block, dict)
        else ""
    )
    lines: List[str] = [
        "# ZC Verification Receipt",
        "",
        f"- **Schema**: `{receipt.get('schema', RECEIPT_SCHEMA)}`",
        f"- **Receipt SHA-256**: `{receipt.get('receipt_sha256', '')}`",
        *([merkle_line] if merkle_line else []),
        f"- **Target**: `{receipt.get('target', '')}` (`{receipt.get('target_sha256', '')[:12]}`)",
        f"- **Flags**: `{receipt.get('flags', '')}` (`{receipt.get('flags_sha256', '')[:12]}`)",
        f"- **All Verified**: `{s.get('all_verified', False)}`",
        "",
        "## Summary",
        "",
        "| Bucket | Count |",
        "| --- | ---: |",
        f"| Proven (Lean 4 Core) | {s.get('proven_count', 0)} |",
        f"| Live Lean 4 verified | {s.get('live_lean_verified_count', 0)} |",
        f"| Prechecked log entries | {s.get('prechecked_log_count', 0)} |",
        f"| Assumed (`silicon_op` / FFI / `opaque_asm`) | {s.get('assumed_count', 0)} |",
        f"| Unverified (fallback `.o` / rejected proofs) | {s.get('unverified_count', 0)} |",
        f"| Malformed `kbuild` lines | {s.get('malformed_kbuild_lines', 0)} |",
        f"| ABI checks unsound | {s.get('abi_unsound_count', 0)} |",
        "",
    ]

    inputs = receipt.get("inputs", [])
    if inputs:
        lines.extend(["## Inputs", ""])
        for inp in inputs:
            lines.append(f"- `{inp.get('path', '')}` — `{inp.get('sha256', '')}`")
        lines.append("")

    proven = receipt.get("proven", [])
    if proven:
        lines.extend(["## Proven", ""])
        for item in proven:
            axs = ", ".join(item.get("axioms", [])) or "(no axioms)"
            mode = item.get("source_mode", "")
            mode_tag = f" [{mode}]" if mode else ""
            lines.append(f"- `{item.get('theorem', '')}`{mode_tag} — axioms: `{axs}`")
        lines.append("")

    assumed = receipt.get("assumed", [])
    if assumed:
        lines.extend(["## Assumed Boundaries", ""])
        for item in assumed:
            loc = item.get("path", "")
            if item.get("line"):
                loc = f"{loc}:{item['line']}"
            lines.append(
                f"- `{item.get('kind', '')}` `{item.get('symbol', '')}`"
                + (f" ({loc})" if loc else "")
            )
        lines.append("")

    unverified = receipt.get("unverified", [])
    if unverified:
        lines.extend(["## Unverified", ""])
        for item in unverified:
            label = item.get("tu") or item.get("theorem") or item.get("kind", "")
            reason = item.get("reason", "")
            status = item.get("status", "")
            lines.append(
                f"- `{label}` — status: `{status}`"
                + (f", reason: `{reason}`" if reason else "")
            )
        lines.append("")

    abi_checks = receipt.get("abi_checks", [])
    if abi_checks:
        lines.extend(["## Zerocopy ABI Checks", ""])
        for chk in abi_checks:
            name = chk.get("name", "struct")
            lines.append(
                f"- `{name}`: size={chk.get('size')} align={chk.get('align')} "
                f"pad={chk.get('total_padding_bytes')} "
                f"as_bytes_sound={chk.get('as_bytes_sound')} "
                f"from_bytes_sound={chk.get('from_bytes_sound')} "
                f"sound={chk.get('sound')}"
            )
        lines.append("")

    return "\n".join(lines)


def _load_proof_entries(
    specs: Iterable[str],
    *,
    trust_prechecked_log: bool = False,
) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Load proof entries strictly.

    - Without `trust_prechecked_log`: every spec MUST be an existing `.lean` file
      on disk and is verified live by invoking the Lean 4 compiler.
    - With `trust_prechecked_log`: reads pre-existing axiom log / JSON files and
      tags every entry with `source_mode: "prechecked_log"` and
      `live_lean_verified: False`. Raw theorem strings are always rejected.
    """
    proven: List[Dict[str, Any]] = []
    unverified: List[Dict[str, Any]] = []
    for raw in specs:
        p = Path(raw)
        if not p.is_file():
            raise ValueError(
                f"Invalid --lean-proof argument `{raw}`: must be an existing .lean file on disk"
            )
        if trust_prechecked_log:
            text = p.read_text(encoding="utf-8", errors="replace")
            raw_entries: List[Dict[str, Any]] = []
            if p.suffix.lower() == ".json":
                data = json.loads(text)
                if isinstance(data, list):
                    raw_entries.extend(d for d in data if isinstance(d, dict))
                elif isinstance(data, dict):
                    raw_entries.append(data)
            else:
                raw_entries.extend(parse_lean_axiom_output(text, source=str(p)))
            for entry in raw_entries:
                tagged = dict(entry)
                tagged["source"] = str(p)
                tagged["source_mode"] = "prechecked_log"
                tagged["live_lean_verified"] = False
                proven.append(tagged)
        else:
            if p.suffix.lower() != ".lean":
                raise ValueError(
                    f"Invalid --lean-proof argument `{raw}`: expected a .lean file "
                    f"(use --trust-prechecked-log to ingest an existing log/JSON)"
                )
            p_ok, p_bad = verify_lean_file(p)
            proven.extend(p_ok)
            unverified.extend(p_bad)
    return proven, unverified


def _read_hmac_key_from_env(var_name: Optional[str]) -> Optional[bytes]:
    if not var_name:
        return None
    val = os.environ.get(var_name)
    if not val:
        raise ValueError(f"HMAC key environment variable `{var_name}` is unset or empty")
    return val.encode("utf-8")


def _normalize_flags_argv(raw_argv: Sequence[str]) -> List[str]:
    """Rewrite `--flags <val>` to `--flags=<val>` so values starting with `-` parse cleanly."""
    out: List[str] = []
    i = 0
    n = len(raw_argv)
    while i < n:
        tok = raw_argv[i]
        if tok == "--flags" and i + 1 < n:
            out.append(f"--flags={raw_argv[i + 1]}")
            i += 2
            continue
        out.append(tok)
        i += 1
    return out


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="zc verify --receipt",
        description="Generate or verify Anneal-style auditable verification receipts (JSON + Markdown).",
    )
    parser.add_argument("--out", default=None, help="Output JSON receipt path (generation mode).")
    parser.add_argument("--verify", default=None, dest="verify_path", help="Verify an existing receipt JSON file.")
    parser.add_argument("--md-out", default=None, help="Output Markdown receipt path (default: <out>.md).")
    parser.add_argument("--kbuild-log", default=None, help="Path to ZC_KBUILD_LOG JSONL file.")
    parser.add_argument("--target", default="unspecified", help="Target triple.")
    parser.add_argument("--flags", default="", help="Compiler flags string.")
    parser.add_argument("--input", action="append", default=[], dest="inputs", help="Source input file path (repeatable).")
    parser.add_argument(
        "--lean-proof",
        action="append",
        default=[],
        dest="lean_proofs",
        help="Path to an existing .lean proof file to compile & axiom-audit live (repeatable).",
    )
    parser.add_argument(
        "--trust-prechecked-log",
        action="store_true",
        help="Opt in to parsing existing axiom log/JSON files (tagged prechecked_log, never live_lean_verified).",
    )
    parser.add_argument(
        "--hmac-key-env",
        default=None,
        help="Environment variable holding the HMAC-SHA256 signing/verification key.",
    )
    parser.add_argument("--strict", action="store_true", help="Exit nonzero if any unverified units or unsound ABI checks exist.")
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    args = parser.parse_args(_normalize_flags_argv(raw_argv))

    try:
        hmac_key = _read_hmac_key_from_env(args.hmac_key_env)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if args.verify_path is not None:
        report = verify_receipt_file(args.verify_path, hmac_key=hmac_key)
        print(json.dumps(report, indent=2, sort_keys=True))
        return 0 if report["ok"] else 1

    if not args.out:
        print("error: either --out or --verify is required", file=sys.stderr)
        return 2

    try:
        proven_entries, proof_unverified = _load_proof_entries(
            args.lean_proofs,
            trust_prechecked_log=args.trust_prechecked_log,
        )
    except (ValueError, FileNotFoundError, json.JSONDecodeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    receipt = build_receipt(
        inputs=args.inputs,
        target=args.target,
        flags=args.flags,
        proven=proven_entries,
        unverified=proof_unverified,
        kbuild_log=args.kbuild_log,
        hmac_key=hmac_key,
    )

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    if args.md_out is not None:
        md_path = Path(args.md_out)
    elif out_path.suffix.lower() == ".json":
        md_path = out_path.with_suffix(".md")
    else:
        md_path = Path(str(out_path) + ".md")
    md_path.parent.mkdir(parents=True, exist_ok=True)
    md_path.write_text(render_receipt_markdown(receipt), encoding="utf-8")

    if args.strict and not receipt["summary"]["all_verified"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
