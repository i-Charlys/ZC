"""Anneal-style Auditable Verification Receipts & Zerocopy-style ABI Layout Checker.

Pure Python standard library, zero floats, deterministic canonical JSON + Markdown.

Components:
1. Auditable Verification Receipts (`build_receipt`, `verify_receipt_digest`,
   `render_receipt_markdown`):
   Separates every compilation/verification artifact into three trust buckets:
     - `proven`:     Lean 4 Core proofs whose `#print axioms` audit is strictly
                     within `{propext, Classical.choice, Quot.sound}`.
     - `assumed`:    Explicit hardware/FFI trust boundaries (`#[silicon_op]`,
                     `extern` / FFI declarations, `opaque_asm` / inline asm).
     - `unverified`: Fallback `.o` translation units from `ZC_KBUILD_LOG` JSONL
                     and any rejected proofs with disallowed axioms.
   Binds SHA-256 digests of all source inputs, compiler flags, target triple,
   and computes a canonical `receipt_sha256` over the entire payload.

2. Zerocopy-style ABI layout/padding/alignment checker (`check_zerocopy_abi`):
   Computes exact field offsets, internal & trailing padding holes, natural
   power-of-2 alignment checks, and soundness verdicts for raw zero-copy
   `as_bytes` / `from_bytes` transmutes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple, Union

RECEIPT_SCHEMA = "zc.verify_receipt.v1"

ALLOWED_LEAN_AXIOMS = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

_RE_SILICON_OP = re.compile(r"#\[\s*silicon_op\b[^\]]*\]")
_RE_OPAQUE_ASM = re.compile(r"\bopaque_asm\b|\b__asm__\b|\b__asm\b|\basm\s+volatile\b")
_RE_EXTERN_FFI = re.compile(r"\bextern\s+(?:\"C\"\s+)?(?:fn\s+)?([A-Za-z_][A-Za-z0-9_]*)")
_RE_LEAN_AXIOM_LINE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")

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


def _normalize_field_spec(spec: FieldSpec, index: int) -> Tuple[str, int, int]:
    if isinstance(spec, Mapping):
        name = str(spec.get("name", f"field_{index}"))
        size = int(spec["size"])
        raw_align = spec.get("align", None)
        if raw_align is None:
            align = size if _is_power_of_two(size) else 1
        else:
            align = int(raw_align)
        return name, size, align
    if len(spec) == 2:
        name = str(spec[0])
        size = int(spec[1])
        align = size if _is_power_of_two(size) else 1
        return name, size, align
    if len(spec) == 3:
        name = str(spec[0])
        size = int(spec[1])
        align = int(spec[2])
        return name, size, align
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
        `{"name": str, "size": int, "align": int}` descriptors.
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
    internal_padding = 0
    prev_name: Optional[str] = None

    for idx, raw in enumerate(struct_fields):
        name, size, field_align = _normalize_field_spec(raw, idx)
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

        fields_out.append({
            "name": name,
            "offset": aligned_offset,
            "size": size,
            "natural_align": natural_align,
            "placement_align": placement_align,
            "naturally_aligned": is_naturally_aligned,
        })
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
    from_bytes_sound = (not align_errors) and (not misaligned_fields)
    sound = as_bytes_sound and from_bytes_sound

    issues: List[str] = list(align_errors)
    if internal_padding > 0:
        issues.append(f"internal padding of {internal_padding} byte(s) makes as_bytes unsound")
    if trailing_padding > 0:
        issues.append(f"trailing padding of {trailing_padding} byte(s) makes as_bytes unsound")
    if misaligned_fields:
        names = ", ".join(m["name"] for m in misaligned_fields)
        issues.append(f"misaligned field(s): {names}")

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
    disallowed = [a for a in cleaned if a not in ALLOWED_LEAN_AXIOMS]
    return {
        "theorem": theorem,
        "source": source,
        "axioms": cleaned,
        "disallowed_axioms": disallowed,
        "ok": len(disallowed) == 0,
    }


def parse_lean_axiom_output(text: str, *, source: str = "") -> List[Dict[str, Any]]:
    """Parse Lean 4 `#print axioms` output lines into audit entries."""
    entries: List[Dict[str, Any]] = []
    for match in _RE_LEAN_AXIOM_LINE.finditer(text):
        thm = match.group(1).strip()
        raw_axioms = match.group(2).strip()
        axioms = [a.strip() for a in raw_axioms.split(",") if a.strip()] if raw_axioms else []
        entries.append(audit_lean_axioms(thm, axioms, source=source))
    return entries


def scan_assumed_boundaries(source_text: str, *, path: str = "") -> List[Dict[str, Any]]:
    """Scan a ZC/C source file for explicit `#[silicon_op]`, FFI, and `opaque_asm` boundaries."""
    found: List[Dict[str, Any]] = []
    for lineno, line in enumerate(source_text.splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith("//") or stripped.startswith("/*"):
            continue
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
    """Compute canonical SHA-256 digest of a receipt dict (excluding `receipt_sha256`)."""
    body = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    return _sha256_text(_canonical_json(body))


def verify_receipt_digest(receipt: Mapping[str, Any]) -> bool:
    """Return True iff `receipt['receipt_sha256']` matches the canonical payload digest."""
    recorded = receipt.get("receipt_sha256")
    if not isinstance(recorded, str) or len(recorded) != 64:
        return False
    return recorded == compute_receipt_digest(receipt)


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
        audit = audit_lean_axioms(thm, list(axioms), source=src)
        if audit["ok"]:
            proven_list.append({
                "kind": "lean4_core",
                "theorem": audit["theorem"],
                "source": audit["source"],
                "axioms": audit["axioms"],
            })
        else:
            unverified_list.append({
                "kind": "rejected_proof",
                "theorem": audit["theorem"],
                "source": audit["source"],
                "status": "disallowed_axioms",
                "reason": ",".join(audit["disallowed_axioms"]),
            })

    kbuild_summary: Optional[Dict[str, Any]] = None
    if kbuild_log is not None:
        kb = load_kbuild_log(kbuild_log)
        kbuild_summary = {
            "log_path": kb["log_path"],
            "log_sha256": kb["log_sha256"],
            "lifted_count": len(kb["lifted_units"]),
            "unverified_count": len(kb["unverified_units"]),
            "malformed_lines": kb["malformed_lines"],
        }
        unverified_list.extend(kb["unverified_units"])

    abi_list = [dict(c) for c in abi_checks]
    abi_unsound_count = sum(1 for c in abi_list if not bool(c.get("sound", False)))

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
            "assumed_count": len(scanned_assumed),
            "unverified_count": len(unverified_list),
            "abi_check_count": len(abi_list),
            "abi_unsound_count": abi_unsound_count,
            "all_verified": len(unverified_list) == 0 and abi_unsound_count == 0,
        },
    }
    receipt["receipt_sha256"] = compute_receipt_digest(receipt)
    return receipt


def render_receipt_markdown(receipt: Mapping[str, Any]) -> str:
    """Render a verification receipt dict into concise human-readable Markdown."""
    s = receipt.get("summary", {})
    lines: List[str] = [
        "# ZC Verification Receipt",
        "",
        f"- **Schema**: `{receipt.get('schema', RECEIPT_SCHEMA)}`",
        f"- **Receipt SHA-256**: `{receipt.get('receipt_sha256', '')}`",
        f"- **Target**: `{receipt.get('target', '')}` (`{receipt.get('target_sha256', '')[:12]}`)",
        f"- **Flags**: `{receipt.get('flags', '')}` (`{receipt.get('flags_sha256', '')[:12]}`)",
        f"- **All Verified**: `{s.get('all_verified', False)}`",
        "",
        "## Summary",
        "",
        "| Bucket | Count |",
        "| --- | ---: |",
        f"| Proven (Lean 4 Core) | {s.get('proven_count', 0)} |",
        f"| Assumed (`silicon_op` / FFI / `opaque_asm`) | {s.get('assumed_count', 0)} |",
        f"| Unverified (fallback `.o` / rejected proofs) | {s.get('unverified_count', 0)} |",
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
            lines.append(f"- `{item.get('theorem', '')}` — axioms: `{axs}`")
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
                f"sound={chk.get('sound')}"
            )
        lines.append("")

    return "\n".join(lines)


def _load_proof_entries(specs: Iterable[str]) -> List[Dict[str, Any]]:
    entries: List[Dict[str, Any]] = []
    for raw in specs:
        p = Path(raw)
        if p.is_file():
            text = p.read_text(encoding="utf-8", errors="replace")
            if p.suffix.lower() == ".json":
                data = json.loads(text)
                if isinstance(data, list):
                    entries.extend(data)
                elif isinstance(data, dict):
                    entries.append(data)
            else:
                entries.extend(parse_lean_axiom_output(text, source=str(p)))
        else:
            entries.append({"theorem": raw, "axioms": [], "source": "cli"})
    return entries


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
        description="Generate Anneal-style auditable verification receipts (JSON + Markdown).",
    )
    parser.add_argument("--out", required=True, help="Output JSON receipt path.")
    parser.add_argument("--md-out", default=None, help="Output Markdown receipt path (default: <out>.md).")
    parser.add_argument("--kbuild-log", default=None, help="Path to ZC_KBUILD_LOG JSONL file.")
    parser.add_argument("--target", default="unspecified", help="Target triple.")
    parser.add_argument("--flags", default="", help="Compiler flags string.")
    parser.add_argument("--input", action="append", default=[], dest="inputs", help="Source input file path (repeatable).")
    parser.add_argument("--lean-proof", action="append", default=[], dest="lean_proofs", help="Lean axiom log/JSON or theorem name (repeatable).")
    parser.add_argument("--strict", action="store_true", help="Exit nonzero if any unverified units or unsound ABI checks exist.")
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    args = parser.parse_args(_normalize_flags_argv(raw_argv))

    proven_entries = _load_proof_entries(args.lean_proofs)
    receipt = build_receipt(
        inputs=args.inputs,
        target=args.target,
        flags=args.flags,
        proven=proven_entries,
        kbuild_log=args.kbuild_log,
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
